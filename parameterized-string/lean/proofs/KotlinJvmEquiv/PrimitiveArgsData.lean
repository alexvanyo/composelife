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

import proofs.KotlinJvmEquiv.Common

namespace ParameterizedString.KotlinJvmVerification

open ParameterizedString.JvmVerification
open ParameterizedString.KotlinJvmBytecode
open ParameterizedString.Model

set_option maxRecDepth 4000

local macro "step_rfl" : tactic => `(tactic| rw [runJvmRes_step_inl rfl rfl rfl])

private theorem u16_toUInt32_and_ffff (c : UInt16) : c.toUInt32 &&& 0xFFFF = c.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (c.toUInt32 &&& 0xFFFF).toNat = c.toUInt32.toNat
  rw [UInt32.toNat_and]
  have h1 : c.toUInt32.toNat = c.toNat := by simp
  have h2 : (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 := by decide
  rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt c.toBitVec.isLt

/-! ### `ParameterizedStringArgument$IntArg` (11 methods) -/

theorem intArg_init_equiv
    (v : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsIntArg [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_IntArg_init_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 v)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsIntArg [("value", .i32 v)]) := by
  intro selfAddr jh0
  have hget0 : jh0.get? selfAddr = some (.instance clsIntArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 v)] hp jh0).locals
  have hput := Jvm.stepInstr_putfield_instance psBaseHooks (pc := 4) (cls := clsIntArg)
    (field := "value") (desc := "I") (v := .i32 v) (rest := []) (locs := locs) (hp := hp) hget0 (by simp)
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh0, hp⟩ = _ ∧ _
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_object_init hget0)]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 6 _ ⟨4, [.i32 v, .heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hput]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget0⟩

theorem intArg_getValue_equiv
    (selfAddr : Nat) (v : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsIntArg [("value", .i32 v)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_IntArg_getValue_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.i32 v) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero (endSt := ⟨2, [.i32 v], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem intArg_component1_equiv
    (selfAddr : Nat) (v : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsIntArg [("value", .i32 v)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_IntArg_component1_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.i32 v) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero (endSt := ⟨2, [.i32 v], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem intArg_copy_equiv
    (selfVal : PsVal) (v : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_IntArg_copy_prog
        (initPsJvmState [(0, selfVal), (1, .i32 v)] hp jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsIntArg [("value", .i32 v)]) := by
  intro newAddr
  let locs := (initPsJvmState [(0, selfVal), (1, .i32 v)] hp jh).locals
  let jh1 := (jh.alloc (.instance clsIntArg [])).2
  have hget1 : jh1.get? newAddr = some (.instance clsIntArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  have hinit : Jvm.stepInstr psBaseHooks (.invokespecial clsIntArg "<init>" "(I)V")
      ⟨3, [.i32 v, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ =
      .inl (some ⟨4, [.heapRef newAddr], locs, jh1.set newAddr (.instance clsIntArg [("value", .i32 v)]), hp⟩) := by
    change (match jh1.get? newAddr, some v with
      | some (.instance objCls _), some iv =>
        if objCls == clsIntArg then
          Sum.inl (some (⟨4, [.heapRef newAddr], locs,
            jh1.set newAddr (.instance clsIntArg [("value", .i32 iv)]), hp⟩ : PsState))
        else Sum.inr none
      | _, _ => Sum.inr none) = _
    rw [hget1]; rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 30 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 27 _ ⟨3, [.i32 v, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hinit]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget1⟩

theorem intArg_copy_default_equiv
    (selfAddr : Nat) (origV newV mask : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsIntArg [("value", .i32 origV)])) :
    let expV := if (mask &&& 1) == 0 then newV else origV
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psCopyHooks 20 ParameterizedStringArgument_IntArg_copy_default_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 newV), (2, .i32 mask)] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsIntArg [("value", .i32 expV)]) := by
  intro expV newAddr
  have finish : ∀ (f : Nat) (locs' : Nat → PsVal), locs' 0 = .heapRef selfAddr → locs' 1 = .i32 expV →
      ∃ endSt,
        Jvm.runJvmRes psCopyHooks (f + 4) ParameterizedStringArgument_IntArg_copy_default_prog
          ⟨7, [], locs', jh, hp⟩ = some (.heapRef newAddr, endSt) ∧
        endSt.jvmHeap.get? newAddr = some (.instance clsIntArg [("value", .i32 expV)]) := by
    intro f locs' h0 h1
    rcases intArg_copy_equiv (.heapRef selfAddr) expV hp jh with ⟨cEnd, hcrun, hcget⟩
    step_rfl; dsimp only; rw [h0]
    step_rfl; dsimp only; rw [h1]
    rw [runJvmRes_step_inl rfl rfl (step_psCopyHooks_copy1 (by decide) hobj rfl hcrun)]
    exact ⟨_, runJvmRes_step_inr rfl rfl rfl, hcget⟩
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 newV), (2, .i32 mask)] hp jh).locals
  change ∃ endSt, Jvm.runJvmRes psCopyHooks 20 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psCopyHooks 19 _ ⟨1, [.i32 mask], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl
  rw [runJvmRes_ifeq (b := ((mask &&& 1) == 0)) rfl rfl]
  cases hm : ((mask &&& 1) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step_rfl
    change ∃ endSt, Jvm.runJvmRes psCopyHooks 15 _ ⟨5, [.heapRef selfAddr], locs, jh, hp⟩ = _ ∧ _
    rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
    step_rfl
    exact finish 9 _ (by rfl) (by simp [setLocal, expV, hm])
  · simp only [↓reduceIte]
    exact finish 12 locs (by rfl) (by simp [locs, initPsJvmState, Jvm.initJvmState, setLocal, expV, hm])

theorem intArg_toString_equiv
    (selfAddr : Nat) (v : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsIntArg [("value", .i32 v)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_IntArg_toString_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) =
      some (.str ("IntArg(value=" ++ Jvm.i32ToDecimalString v ++ ")")) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  have hcat : Jvm.stepInstr psBaseHooks
      (.invokedynamic "makeConcatWithConstants" "IntArg(value=\x01)" "(I)Ljava/lang/String;")
      ⟨2, [.i32 v], locs, jh, hp⟩ =
      .inl (some ⟨3, [.str ("IntArg(value=" ++ Jvm.i32ToDecimalString v ++ ")")], locs, jh, hp⟩) := by
    have hev : Jvm.evalMakeConcatWithConstants "IntArg(value=\x01)" "(I)Ljava/lang/String;" [.i32 v]
        (psBaseHooks.formatConcatArgExt jh hp) = some ("IntArg(value=" ++ Jvm.i32ToDecimalString v ++ ")", []) := by
      have hraw : Jvm.evalMakeConcatWithConstants "IntArg(value=\x01)" "(I)Ljava/lang/String;" [.i32 v]
          (psBaseHooks.formatConcatArgExt jh hp) =
          some (foldCharsAppend "IntArg(value=".toList (Jvm.i32ToDecimalString v ++ foldCharsAppend ")".toList ""), []) := rfl
      rw [hraw, foldCharsAppend_eq, foldCharsAppend_eq]
      simp only [String.append_empty, String.append_assoc]
    unfold Jvm.stepInstr
    simp only [beq_self_eq_true, ↓reduceIte, hev]
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero
    (endSt := ⟨3, [.str ("IntArg(value=" ++ Jvm.i32ToDecimalString v ++ ")")], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  rw [runJvmRes_step_inl rfl rfl hcat]
  exact runJvmRes_step_inr rfl rfl rfl

theorem intArg_hashCode_equiv
    (selfAddr : Nat) (v : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsIntArg [("value", .i32 v)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_IntArg_hashCode_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.i32 v) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero (endSt := ⟨3, [.i32 v], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  step_rfl
  exact runJvmRes_step_inr rfl rfl rfl

theorem intArg_equals_equiv
    (aAddr bAddr : Nat) (va vb : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) (hne : aAddr ≠ bAddr)
    (ha : jh.get? aAddr = some (.instance clsIntArg [("value", .i32 va)]))
    (hb : jh.get? bAddr = some (.instance clsIntArg [("value", .i32 vb)])) :
    Jvm.runJvm psBaseHooks 30 ParameterizedStringArgument_IntArg_equals_prog
      (initPsJvmState [(0, .heapRef aAddr), (1, .heapRef bAddr)] hp jh) =
      some (.i32 (if va == vb then 1 else 0)) := by
  have hne_beq : (aAddr == bAddr) = false := beq_false_of_ne hne
  let locs := (initPsJvmState [(0, .heapRef aAddr), (1, .heapRef bAddr)] hp jh).locals
  let locs2 := setLocal locs 2 (.heapRef bAddr)
  suffices h : ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_IntArg_equals_prog ⟨0, [], locs, jh, hp⟩ =
        some (.i32 (if va == vb then 1 else 0), endSt) by
    rcases h with ⟨_, hrun⟩; exact runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero hrun
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 28 _ ⟨2, [.heapRef bAddr, .heapRef aAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_if_acmpne (eqb := false) rfl (by simp [Jvm.JvmVal.refEq?, hne_beq])]
  simp only [Bool.false_eq_true, ↓reduceIte]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 26 _ ⟨6, [.heapRef bAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_instanceof_instance hb)]
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
  rw [runJvmRes_ifne (b := false) rfl rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 23 _ ⟨11, [.heapRef bAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hb (by simp))]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 20 _ ⟨14, [.heapRef aAddr], locs2, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact ha rfl)]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 18 _ ⟨16, [.heapRef bAddr, .i32 va], locs2, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hb rfl)]
  rw [runJvmRes_if_icmpeq rfl]
  cases hv : (va == vb)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step_rfl; exact ⟨_, runJvmRes_step_inr rfl rfl rfl⟩
  · simp only [↓reduceIte]
    step_rfl; exact ⟨_, runJvmRes_step_inr rfl rfl rfl⟩

theorem intArg_writeSelf_equiv
    (selfAddr encId : Nat) (v : UInt32) (descName : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsIntArg [("value", .i32 v)])) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedStringArgument_IntArg_write_Self_ComposeLife_parameterized_string_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems = .int 0 v :: hp.encodedElems := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))] hp jh).locals
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 15 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 11 _
    ⟨4, [.heapRef selfAddr, .i32 0, .ext (.serialDescriptor descName), .ext (.compositeEncoder encId)], locs, jh, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  step_rfl
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, rfl⟩

theorem intArg_init_1_equiv
    (seen v : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) (hseen : (1 &&& seen) = 1) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsIntArg [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 20 ParameterizedStringArgument_IntArg_init_1_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 seen), (2, .i32 v), (3, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsIntArg [("value", .i32 v)]) := by
  intro selfAddr jh0
  have hget0 : jh0.get? selfAddr = some (.instance clsIntArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 seen), (2, .i32 v), (3, .null)] hp jh0).locals
  have hput := Jvm.stepInstr_putfield_instance psBaseHooks (pc := 14) (cls := clsIntArg)
    (field := "value") (desc := "I") (v := .i32 v) (rest := []) (locs := locs) (hp := hp) hget0 (by simp)
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 20 _ ⟨0, [], locs, jh0, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 16 _ ⟨4, [.i32 (1 &&& seen), .i32 1], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_if_icmpeq rfl]
  simp only [hseen, beq_self_eq_true, ↓reduceIte]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 14 _ ⟨11, [.heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_object_init hget0)]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 11 _ ⟨14, [.i32 v, .heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hput]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget0⟩

theorem intArg_clinit_equiv
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let compAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedStringArgument_IntArg_clinit_prog
        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsIntArg "Companion" = some (.heapRef compAddr) := by
  intro compAddr
  let locs := (initPsJvmState [] hp jh).locals
  let jh1 := (jh.alloc (.instance clsIntArgCompanion [])).2
  have hgetComp : jh1.get? compAddr = some (.instance clsIntArgCompanion []) := Jvm.jvmHeap_get?_alloc_self jh _
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 15 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 12 _ ⟨3, [.null, .heapRef compAddr, .heapRef compAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_companion_init (by decide) hgetComp)]
  step_rfl
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, jvmHeap_getStatic_setStatic_same _ _ _ _⟩

/-! ### `ParameterizedStringArgument$FloatArg` (11 methods) -/

theorem floatArg_init_equiv
    (v : Float32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsFloatArg [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_FloatArg_init_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .f32 v)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsFloatArg [("value", .f32 v)]) := by
  intro selfAddr jh0
  have hget0 : jh0.get? selfAddr = some (.instance clsFloatArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .f32 v)] hp jh0).locals
  have hput := Jvm.stepInstr_putfield_instance psBaseHooks (pc := 4) (cls := clsFloatArg)
    (field := "value") (desc := "F") (v := .f32 v) (rest := []) (locs := locs) (hp := hp) hget0 (by simp)
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh0, hp⟩ = _ ∧ _
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_object_init hget0)]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 6 _ ⟨4, [.f32 v, .heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hput]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget0⟩

theorem floatArg_getValue_equiv
    (selfAddr : Nat) (v : Float32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsFloatArg [("value", .f32 v)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_FloatArg_getValue_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.f32 v) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero (endSt := ⟨2, [.f32 v], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem floatArg_component1_equiv
    (selfAddr : Nat) (v : Float32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsFloatArg [("value", .f32 v)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_FloatArg_component1_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.f32 v) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero (endSt := ⟨2, [.f32 v], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem floatArg_copy_equiv
    (selfVal : PsVal) (v : Float32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_FloatArg_copy_prog
        (initPsJvmState [(0, selfVal), (1, .f32 v)] hp jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsFloatArg [("value", .f32 v)]) := by
  intro newAddr
  let locs := (initPsJvmState [(0, selfVal), (1, .f32 v)] hp jh).locals
  let jh1 := (jh.alloc (.instance clsFloatArg [])).2
  have hget1 : jh1.get? newAddr = some (.instance clsFloatArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  have hinit : Jvm.stepInstr psBaseHooks (.invokespecial clsFloatArg "<init>" "(F)V")
      ⟨3, [.f32 v, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ =
      .inl (some ⟨4, [.heapRef newAddr], locs, jh1.set newAddr (.instance clsFloatArg [("value", .f32 v)]), hp⟩) := by
    change (match jh1.get? newAddr, some v with
      | some (.instance objCls _), some fv =>
        if objCls == clsFloatArg then
          Sum.inl (some (⟨4, [.heapRef newAddr], locs,
            jh1.set newAddr (.instance clsFloatArg [("value", .f32 fv)]), hp⟩ : PsState))
        else Sum.inr none
      | _, _ => Sum.inr none) = _
    rw [hget1]; rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 30 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 27 _ ⟨3, [.f32 v, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hinit]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget1⟩

theorem floatArg_copy_default_equiv
    (selfAddr : Nat) (origV newV : Float32) (mask : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsFloatArg [("value", .f32 origV)])) :
    let expV := if (mask &&& 1) == 0 then newV else origV
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psCopyHooks 20 ParameterizedStringArgument_FloatArg_copy_default_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .f32 newV), (2, .i32 mask)] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsFloatArg [("value", .f32 expV)]) := by
  intro expV newAddr
  have finish : ∀ (f : Nat) (locs' : Nat → PsVal), locs' 0 = .heapRef selfAddr → locs' 1 = .f32 expV →
      ∃ endSt,
        Jvm.runJvmRes psCopyHooks (f + 4) ParameterizedStringArgument_FloatArg_copy_default_prog
          ⟨7, [], locs', jh, hp⟩ = some (.heapRef newAddr, endSt) ∧
        endSt.jvmHeap.get? newAddr = some (.instance clsFloatArg [("value", .f32 expV)]) := by
    intro f locs' h0 h1
    rcases floatArg_copy_equiv (.heapRef selfAddr) expV hp jh with ⟨cEnd, hcrun, hcget⟩
    step_rfl; dsimp only; rw [h0]
    step_rfl; dsimp only; rw [h1]
    rw [runJvmRes_step_inl rfl rfl (step_psCopyHooks_copy1 (by decide) hobj rfl hcrun)]
    exact ⟨_, runJvmRes_step_inr rfl rfl rfl, hcget⟩
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .f32 newV), (2, .i32 mask)] hp jh).locals
  change ∃ endSt, Jvm.runJvmRes psCopyHooks 20 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psCopyHooks 19 _ ⟨1, [.i32 mask], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl
  rw [runJvmRes_ifeq (b := ((mask &&& 1) == 0)) rfl rfl]
  cases hm : ((mask &&& 1) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step_rfl
    change ∃ endSt, Jvm.runJvmRes psCopyHooks 15 _ ⟨5, [.heapRef selfAddr], locs, jh, hp⟩ = _ ∧ _
    rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
    step_rfl
    exact finish 9 _ (by rfl) (by simp [setLocal, expV, hm])
  · simp only [↓reduceIte]
    exact finish 12 locs (by rfl) (by simp [locs, initPsJvmState, Jvm.initJvmState, setLocal, expV, hm])

theorem floatArg_toString_equiv
    (selfAddr : Nat) (v : Float32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsFloatArg [("value", .f32 v)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_FloatArg_toString_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) =
      some (.str ("FloatArg(value=" ++ hp.fmtFloat v ++ ")")) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  have hcat : Jvm.stepInstr psBaseHooks
      (.invokedynamic "makeConcatWithConstants" "FloatArg(value=\x01)" "(F)Ljava/lang/String;")
      ⟨2, [.f32 v], locs, jh, hp⟩ =
      .inl (some ⟨3, [.str ("FloatArg(value=" ++ hp.fmtFloat v ++ ")")], locs, jh, hp⟩) := by
    have hev : Jvm.evalMakeConcatWithConstants "FloatArg(value=\x01)" "(F)Ljava/lang/String;" [.f32 v]
        (psBaseHooks.formatConcatArgExt jh hp) = some ("FloatArg(value=" ++ hp.fmtFloat v ++ ")", []) := by
      have hraw : Jvm.evalMakeConcatWithConstants "FloatArg(value=\x01)" "(F)Ljava/lang/String;" [.f32 v]
          (psBaseHooks.formatConcatArgExt jh hp) =
          some (foldCharsAppend "FloatArg(value=".toList (hp.fmtFloat v ++ foldCharsAppend ")".toList ""), []) := rfl
      rw [hraw, foldCharsAppend_eq, foldCharsAppend_eq]
      simp only [String.append_empty, String.append_assoc]
    unfold Jvm.stepInstr
    simp only [beq_self_eq_true, ↓reduceIte, hev]
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero
    (endSt := ⟨3, [.str ("FloatArg(value=" ++ hp.fmtFloat v ++ ")")], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  rw [runJvmRes_step_inl rfl rfl hcat]
  exact runJvmRes_step_inr rfl rfl rfl

theorem floatArg_hashCode_equiv
    (selfAddr : Nat) (v : Float32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsFloatArg [("value", .f32 v)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_FloatArg_hashCode_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.i32 (jvmFloatHashCode v)) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero
    (endSt := ⟨3, [.i32 (jvmFloatHashCode v)], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  step_rfl
  exact runJvmRes_step_inr rfl rfl rfl

theorem floatArg_equals_equiv
    (aAddr bAddr : Nat) (va vb : Float32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) (hne : aAddr ≠ bAddr)
    (ha : jh.get? aAddr = some (.instance clsFloatArg [("value", .f32 va)]))
    (hb : jh.get? bAddr = some (.instance clsFloatArg [("value", .f32 vb)])) :
    Jvm.runJvm psBaseHooks 30 ParameterizedStringArgument_FloatArg_equals_prog
      (initPsJvmState [(0, .heapRef aAddr), (1, .heapRef bAddr)] hp jh) =
      some (.i32 (if float32DataEq va vb then 1 else 0)) := by
  have hne_beq : (aAddr == bAddr) = false := beq_false_of_ne hne
  let locs := (initPsJvmState [(0, .heapRef aAddr), (1, .heapRef bAddr)] hp jh).locals
  let locs2 := setLocal locs 2 (.heapRef bAddr)
  suffices h : ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_FloatArg_equals_prog ⟨0, [], locs, jh, hp⟩ =
        some (.i32 (if float32DataEq va vb then 1 else 0), endSt) by
    rcases h with ⟨_, hrun⟩; exact runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero hrun
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 28 _ ⟨2, [.heapRef bAddr, .heapRef aAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_if_acmpne (eqb := false) rfl (by simp [Jvm.JvmVal.refEq?, hne_beq])]
  simp only [Bool.false_eq_true, ↓reduceIte]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 26 _ ⟨6, [.heapRef bAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_instanceof_instance hb)]
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
  rw [runJvmRes_ifne (b := false) rfl rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 23 _ ⟨11, [.heapRef bAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hb (by simp))]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 20 _ ⟨14, [.heapRef aAddr], locs2, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact ha rfl)]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 18 _ ⟨16, [.heapRef bAddr, .f32 va], locs2, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hb rfl)]
  step_rfl
  rw [runJvmRes_ifeq (b := (jvmFloatCompare va vb == 0)) rfl rfl]
  rw [jvmFloatCompare_eq_zero_iff]
  cases hf : float32DataEq va vb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step_rfl; exact ⟨_, runJvmRes_step_inr rfl rfl rfl⟩
  · simp only [↓reduceIte]
    step_rfl; exact ⟨_, runJvmRes_step_inr rfl rfl rfl⟩

theorem floatArg_writeSelf_equiv
    (selfAddr encId : Nat) (v : Float32) (descName : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsFloatArg [("value", .f32 v)])) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedStringArgument_FloatArg_write_Self_ComposeLife_parameterized_string_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems = .float 0 v :: hp.encodedElems := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))] hp jh).locals
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 15 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 11 _
    ⟨4, [.heapRef selfAddr, .i32 0, .ext (.serialDescriptor descName), .ext (.compositeEncoder encId)], locs, jh, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  step_rfl
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, rfl⟩

theorem floatArg_init_1_equiv
    (seen : UInt32) (v : Float32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) (hseen : (1 &&& seen) = 1) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsFloatArg [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 20 ParameterizedStringArgument_FloatArg_init_1_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 seen), (2, .f32 v), (3, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsFloatArg [("value", .f32 v)]) := by
  intro selfAddr jh0
  have hget0 : jh0.get? selfAddr = some (.instance clsFloatArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 seen), (2, .f32 v), (3, .null)] hp jh0).locals
  have hput := Jvm.stepInstr_putfield_instance psBaseHooks (pc := 14) (cls := clsFloatArg)
    (field := "value") (desc := "F") (v := .f32 v) (rest := []) (locs := locs) (hp := hp) hget0 (by simp)
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 20 _ ⟨0, [], locs, jh0, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 16 _ ⟨4, [.i32 (1 &&& seen), .i32 1], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_if_icmpeq rfl]
  simp only [hseen, beq_self_eq_true, ↓reduceIte]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 14 _ ⟨11, [.heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_object_init hget0)]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 11 _ ⟨14, [.f32 v, .heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hput]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget0⟩

theorem floatArg_clinit_equiv
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let compAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedStringArgument_FloatArg_clinit_prog
        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsFloatArg "Companion" = some (.heapRef compAddr) := by
  intro compAddr
  let locs := (initPsJvmState [] hp jh).locals
  let jh1 := (jh.alloc (.instance clsFloatArgCompanion [])).2
  have hgetComp : jh1.get? compAddr = some (.instance clsFloatArgCompanion []) := Jvm.jvmHeap_get?_alloc_self jh _
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 15 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 12 _ ⟨3, [.null, .heapRef compAddr, .heapRef compAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_companion_init (by decide) hgetComp)]
  step_rfl
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, jvmHeap_getStatic_setStatic_same _ _ _ _⟩

/-! ### `ParameterizedStringArgument$DoubleArg` (11 methods) -/

theorem doubleArg_init_equiv
    (v : Float) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsDoubleArg [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_DoubleArg_init_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .f64 v)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsDoubleArg [("value", .f64 v)]) := by
  intro selfAddr jh0
  have hget0 : jh0.get? selfAddr = some (.instance clsDoubleArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .f64 v)] hp jh0).locals
  have hput := Jvm.stepInstr_putfield_instance psBaseHooks (pc := 4) (cls := clsDoubleArg)
    (field := "value") (desc := "D") (v := .f64 v) (rest := []) (locs := locs) (hp := hp) hget0 (by simp)
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh0, hp⟩ = _ ∧ _
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_object_init hget0)]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 6 _ ⟨4, [.f64 v, .heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hput]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget0⟩

theorem doubleArg_getValue_equiv
    (selfAddr : Nat) (v : Float) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsDoubleArg [("value", .f64 v)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_DoubleArg_getValue_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.f64 v) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero (endSt := ⟨2, [.f64 v], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem doubleArg_component1_equiv
    (selfAddr : Nat) (v : Float) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsDoubleArg [("value", .f64 v)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_DoubleArg_component1_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.f64 v) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero (endSt := ⟨2, [.f64 v], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem doubleArg_copy_equiv
    (selfVal : PsVal) (v : Float) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_DoubleArg_copy_prog
        (initPsJvmState [(0, selfVal), (1, .f64 v)] hp jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsDoubleArg [("value", .f64 v)]) := by
  intro newAddr
  let locs := (initPsJvmState [(0, selfVal), (1, .f64 v)] hp jh).locals
  let jh1 := (jh.alloc (.instance clsDoubleArg [])).2
  have hget1 : jh1.get? newAddr = some (.instance clsDoubleArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  have hinit : Jvm.stepInstr psBaseHooks (.invokespecial clsDoubleArg "<init>" "(D)V")
      ⟨3, [.f64 v, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ =
      .inl (some ⟨4, [.heapRef newAddr], locs, jh1.set newAddr (.instance clsDoubleArg [("value", .f64 v)]), hp⟩) := by
    change (match jh1.get? newAddr, some v with
      | some (.instance objCls _), some dv =>
        if objCls == clsDoubleArg then
          Sum.inl (some (⟨4, [.heapRef newAddr], locs,
            jh1.set newAddr (.instance clsDoubleArg [("value", .f64 dv)]), hp⟩ : PsState))
        else Sum.inr none
      | _, _ => Sum.inr none) = _
    rw [hget1]; rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 30 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 27 _ ⟨3, [.f64 v, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hinit]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget1⟩

theorem doubleArg_copy_default_equiv
    (selfAddr : Nat) (origV newV : Float) (mask : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsDoubleArg [("value", .f64 origV)])) :
    let expV := if (mask &&& 1) == 0 then newV else origV
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psCopyHooks 20 ParameterizedStringArgument_DoubleArg_copy_default_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .f64 newV), (3, .i32 mask)] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsDoubleArg [("value", .f64 expV)]) := by
  intro expV newAddr
  have finish : ∀ (f : Nat) (locs' : Nat → PsVal), locs' 0 = .heapRef selfAddr → locs' 1 = .f64 expV →
      ∃ endSt,
        Jvm.runJvmRes psCopyHooks (f + 4) ParameterizedStringArgument_DoubleArg_copy_default_prog
          ⟨7, [], locs', jh, hp⟩ = some (.heapRef newAddr, endSt) ∧
        endSt.jvmHeap.get? newAddr = some (.instance clsDoubleArg [("value", .f64 expV)]) := by
    intro f locs' h0 h1
    rcases doubleArg_copy_equiv (.heapRef selfAddr) expV hp jh with ⟨cEnd, hcrun, hcget⟩
    step_rfl; dsimp only; rw [h0]
    step_rfl; dsimp only; rw [h1]
    rw [runJvmRes_step_inl rfl rfl (step_psCopyHooks_copy1 (by decide) hobj rfl hcrun)]
    exact ⟨_, runJvmRes_step_inr rfl rfl rfl, hcget⟩
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .f64 newV), (3, .i32 mask)] hp jh).locals
  change ∃ endSt, Jvm.runJvmRes psCopyHooks 20 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psCopyHooks 19 _ ⟨1, [.i32 mask], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl
  rw [runJvmRes_ifeq (b := ((mask &&& 1) == 0)) rfl rfl]
  cases hm : ((mask &&& 1) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step_rfl
    change ∃ endSt, Jvm.runJvmRes psCopyHooks 15 _ ⟨5, [.heapRef selfAddr], locs, jh, hp⟩ = _ ∧ _
    rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
    step_rfl
    exact finish 9 _ (by rfl) (by simp [setLocal, expV, hm])
  · simp only [↓reduceIte]
    exact finish 12 locs (by rfl) (by simp [locs, initPsJvmState, Jvm.initJvmState, setLocal, expV, hm])

theorem doubleArg_toString_equiv
    (selfAddr : Nat) (v : Float) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsDoubleArg [("value", .f64 v)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_DoubleArg_toString_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) =
      some (.str ("DoubleArg(value=" ++ hp.fmtDouble v ++ ")")) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  have hcat : Jvm.stepInstr psBaseHooks
      (.invokedynamic "makeConcatWithConstants" "DoubleArg(value=\x01)" "(D)Ljava/lang/String;")
      ⟨2, [.f64 v], locs, jh, hp⟩ =
      .inl (some ⟨3, [.str ("DoubleArg(value=" ++ hp.fmtDouble v ++ ")")], locs, jh, hp⟩) := by
    have hev : Jvm.evalMakeConcatWithConstants "DoubleArg(value=\x01)" "(D)Ljava/lang/String;" [.f64 v]
        (psBaseHooks.formatConcatArgExt jh hp) = some ("DoubleArg(value=" ++ hp.fmtDouble v ++ ")", []) := by
      have hraw : Jvm.evalMakeConcatWithConstants "DoubleArg(value=\x01)" "(D)Ljava/lang/String;" [.f64 v]
          (psBaseHooks.formatConcatArgExt jh hp) =
          some (foldCharsAppend "DoubleArg(value=".toList (hp.fmtDouble v ++ foldCharsAppend ")".toList ""), []) := rfl
      rw [hraw, foldCharsAppend_eq, foldCharsAppend_eq]
      simp only [String.append_empty, String.append_assoc]
    unfold Jvm.stepInstr
    simp only [beq_self_eq_true, ↓reduceIte, hev]
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero
    (endSt := ⟨3, [.str ("DoubleArg(value=" ++ hp.fmtDouble v ++ ")")], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  rw [runJvmRes_step_inl rfl rfl hcat]
  exact runJvmRes_step_inr rfl rfl rfl

theorem doubleArg_hashCode_equiv
    (selfAddr : Nat) (v : Float) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsDoubleArg [("value", .f64 v)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_DoubleArg_hashCode_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.i32 (jvmDoubleHashCode v)) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero
    (endSt := ⟨3, [.i32 (jvmDoubleHashCode v)], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  step_rfl
  exact runJvmRes_step_inr rfl rfl rfl

theorem doubleArg_equals_equiv
    (aAddr bAddr : Nat) (va vb : Float) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) (hne : aAddr ≠ bAddr)
    (ha : jh.get? aAddr = some (.instance clsDoubleArg [("value", .f64 va)]))
    (hb : jh.get? bAddr = some (.instance clsDoubleArg [("value", .f64 vb)])) :
    Jvm.runJvm psBaseHooks 30 ParameterizedStringArgument_DoubleArg_equals_prog
      (initPsJvmState [(0, .heapRef aAddr), (1, .heapRef bAddr)] hp jh) =
      some (.i32 (if float64DataEq va vb then 1 else 0)) := by
  have hne_beq : (aAddr == bAddr) = false := beq_false_of_ne hne
  let locs := (initPsJvmState [(0, .heapRef aAddr), (1, .heapRef bAddr)] hp jh).locals
  let locs2 := setLocal locs 2 (.heapRef bAddr)
  suffices h : ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_DoubleArg_equals_prog ⟨0, [], locs, jh, hp⟩ =
        some (.i32 (if float64DataEq va vb then 1 else 0), endSt) by
    rcases h with ⟨_, hrun⟩; exact runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero hrun
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 28 _ ⟨2, [.heapRef bAddr, .heapRef aAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_if_acmpne (eqb := false) rfl (by simp [Jvm.JvmVal.refEq?, hne_beq])]
  simp only [Bool.false_eq_true, ↓reduceIte]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 26 _ ⟨6, [.heapRef bAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_instanceof_instance hb)]
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
  rw [runJvmRes_ifne (b := false) rfl rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 23 _ ⟨11, [.heapRef bAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hb (by simp))]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 20 _ ⟨14, [.heapRef aAddr], locs2, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact ha rfl)]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 18 _ ⟨16, [.heapRef bAddr, .f64 va], locs2, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hb rfl)]
  step_rfl
  rw [runJvmRes_ifeq (b := (jvmDoubleCompare va vb == 0)) rfl rfl]
  rw [jvmDoubleCompare_eq_zero_iff]
  cases hd : float64DataEq va vb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step_rfl; exact ⟨_, runJvmRes_step_inr rfl rfl rfl⟩
  · simp only [↓reduceIte]
    step_rfl; exact ⟨_, runJvmRes_step_inr rfl rfl rfl⟩

theorem doubleArg_writeSelf_equiv
    (selfAddr encId : Nat) (v : Float) (descName : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsDoubleArg [("value", .f64 v)])) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedStringArgument_DoubleArg_write_Self_ComposeLife_parameterized_string_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems = .double 0 v :: hp.encodedElems := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))] hp jh).locals
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 15 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 11 _
    ⟨4, [.heapRef selfAddr, .i32 0, .ext (.serialDescriptor descName), .ext (.compositeEncoder encId)], locs, jh, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  step_rfl
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, rfl⟩

theorem doubleArg_init_1_equiv
    (seen : UInt32) (v : Float) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) (hseen : (1 &&& seen) = 1) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsDoubleArg [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 20 ParameterizedStringArgument_DoubleArg_init_1_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 seen), (2, .f64 v), (4, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsDoubleArg [("value", .f64 v)]) := by
  intro selfAddr jh0
  have hget0 : jh0.get? selfAddr = some (.instance clsDoubleArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 seen), (2, .f64 v), (4, .null)] hp jh0).locals
  have hput := Jvm.stepInstr_putfield_instance psBaseHooks (pc := 14) (cls := clsDoubleArg)
    (field := "value") (desc := "D") (v := .f64 v) (rest := []) (locs := locs) (hp := hp) hget0 (by simp)
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 20 _ ⟨0, [], locs, jh0, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 16 _ ⟨4, [.i32 (1 &&& seen), .i32 1], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_if_icmpeq rfl]
  simp only [hseen, beq_self_eq_true, ↓reduceIte]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 14 _ ⟨11, [.heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_object_init hget0)]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 11 _ ⟨14, [.f64 v, .heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hput]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget0⟩

theorem doubleArg_clinit_equiv
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let compAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedStringArgument_DoubleArg_clinit_prog
        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsDoubleArg "Companion" = some (.heapRef compAddr) := by
  intro compAddr
  let locs := (initPsJvmState [] hp jh).locals
  let jh1 := (jh.alloc (.instance clsDoubleArgCompanion [])).2
  have hgetComp : jh1.get? compAddr = some (.instance clsDoubleArgCompanion []) := Jvm.jvmHeap_get?_alloc_self jh _
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 15 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 12 _ ⟨3, [.null, .heapRef compAddr, .heapRef compAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_companion_init (by decide) hgetComp)]
  step_rfl
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, jvmHeap_getStatic_setStatic_same _ _ _ _⟩

/-! ### `ParameterizedStringArgument$CharArg` (11 methods) -/

theorem charArg_init_equiv
    (c : UInt16) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsCharArg [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_CharArg_init_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 c.toUInt32)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsCharArg [("value", .i32 c.toUInt32)]) := by
  intro selfAddr jh0
  have hget0 : jh0.get? selfAddr = some (.instance clsCharArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 c.toUInt32)] hp jh0).locals
  have hput := Jvm.stepInstr_putfield_instance psBaseHooks (pc := 4) (cls := clsCharArg)
    (field := "value") (desc := "C") (v := .i32 c.toUInt32) (rest := []) (locs := locs) (hp := hp) hget0 (by simp)
    (by simp [Jvm.narrowForFieldDesc, u16_toUInt32_and_ffff])
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh0, hp⟩ = _ ∧ _
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_object_init hget0)]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 6 _ ⟨4, [.i32 c.toUInt32, .heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hput]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget0⟩

theorem charArg_getValue_equiv
    (selfAddr : Nat) (c : UInt16) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsCharArg [("value", .i32 c.toUInt32)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_CharArg_getValue_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.i32 c.toUInt32) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero (endSt := ⟨2, [.i32 c.toUInt32], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem charArg_component1_equiv
    (selfAddr : Nat) (c : UInt16) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsCharArg [("value", .i32 c.toUInt32)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_CharArg_component1_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.i32 c.toUInt32) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero (endSt := ⟨2, [.i32 c.toUInt32], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem charArg_copy_equiv
    (selfVal : PsVal) (c : UInt16) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_CharArg_copy_prog
        (initPsJvmState [(0, selfVal), (1, .i32 c.toUInt32)] hp jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsCharArg [("value", .i32 c.toUInt32)]) := by
  intro newAddr
  let locs := (initPsJvmState [(0, selfVal), (1, .i32 c.toUInt32)] hp jh).locals
  let jh1 := (jh.alloc (.instance clsCharArg [])).2
  have hget1 : jh1.get? newAddr = some (.instance clsCharArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  have hinit : Jvm.stepInstr psBaseHooks (.invokespecial clsCharArg "<init>" "(C)V")
      ⟨3, [.i32 c.toUInt32, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ =
      .inl (some ⟨4, [.heapRef newAddr], locs, jh1.set newAddr (.instance clsCharArg [("value", .i32 c.toUInt32)]), hp⟩) := by
    change (match jh1.get? newAddr, some c.toUInt32 with
      | some (.instance objCls _), some cv =>
        if objCls == clsCharArg then
          Sum.inl (some (⟨4, [.heapRef newAddr], locs,
            jh1.set newAddr (.instance clsCharArg [("value", .i32 (cv &&& 0xFFFF))]), hp⟩ : PsState))
        else Sum.inr none
      | _, _ => Sum.inr none) = _
    rw [hget1]; dsimp only; rw [u16_toUInt32_and_ffff]; rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 30 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 27 _ ⟨3, [.i32 c.toUInt32, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hinit]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget1⟩

theorem charArg_copy_default_equiv
    (selfAddr : Nat) (origC newC : UInt16) (mask : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsCharArg [("value", .i32 origC.toUInt32)])) :
    let expC := if (mask &&& 1) == 0 then newC else origC
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psCopyHooks 20 ParameterizedStringArgument_CharArg_copy_default_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 newC.toUInt32), (2, .i32 mask)] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsCharArg [("value", .i32 expC.toUInt32)]) := by
  intro expC newAddr
  have finish : ∀ (f : Nat) (locs' : Nat → PsVal), locs' 0 = .heapRef selfAddr → locs' 1 = .i32 expC.toUInt32 →
      ∃ endSt,
        Jvm.runJvmRes psCopyHooks (f + 4) ParameterizedStringArgument_CharArg_copy_default_prog
          ⟨7, [], locs', jh, hp⟩ = some (.heapRef newAddr, endSt) ∧
        endSt.jvmHeap.get? newAddr = some (.instance clsCharArg [("value", .i32 expC.toUInt32)]) := by
    intro f locs' h0 h1
    rcases charArg_copy_equiv (.heapRef selfAddr) expC hp jh with ⟨cEnd, hcrun, hcget⟩
    step_rfl; dsimp only; rw [h0]
    step_rfl; dsimp only; rw [h1]
    rw [runJvmRes_step_inl rfl rfl (step_psCopyHooks_copy1 (by decide) hobj rfl hcrun)]
    exact ⟨_, runJvmRes_step_inr rfl rfl rfl, hcget⟩
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 newC.toUInt32), (2, .i32 mask)] hp jh).locals
  change ∃ endSt, Jvm.runJvmRes psCopyHooks 20 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psCopyHooks 19 _ ⟨1, [.i32 mask], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl
  rw [runJvmRes_ifeq (b := ((mask &&& 1) == 0)) rfl rfl]
  cases hm : ((mask &&& 1) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step_rfl
    change ∃ endSt, Jvm.runJvmRes psCopyHooks 15 _ ⟨5, [.heapRef selfAddr], locs, jh, hp⟩ = _ ∧ _
    rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
    step_rfl
    exact finish 9 _ (by rfl) (by simp [setLocal, expC, hm])
  · simp only [↓reduceIte]
    exact finish 12 locs (by rfl) (by simp [locs, initPsJvmState, Jvm.initJvmState, setLocal, expC, hm])

theorem charArg_toString_equiv
    (selfAddr : Nat) (c : UInt16) (ch : Char) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsCharArg [("value", .i32 c.toUInt32)]))
    (hch : Jvm.utf16UnitToChar? c.toUInt32 = some ch) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_CharArg_toString_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) =
      some (.str ("CharArg(value=" ++ String.singleton ch ++ ")")) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  have hcat : Jvm.stepInstr psBaseHooks
      (.invokedynamic "makeConcatWithConstants" "CharArg(value=\x01)" "(C)Ljava/lang/String;")
      ⟨2, [.i32 c.toUInt32], locs, jh, hp⟩ =
      .inl (some ⟨3, [.str ("CharArg(value=" ++ String.singleton ch ++ ")")], locs, jh, hp⟩) := by
    have hev : Jvm.evalMakeConcatWithConstants "CharArg(value=\x01)" "(C)Ljava/lang/String;" [.i32 c.toUInt32]
        (psBaseHooks.formatConcatArgExt jh hp) = some ("CharArg(value=" ++ String.singleton ch ++ ")", []) := by
      have hraw : Jvm.evalMakeConcatWithConstants "CharArg(value=\x01)" "(C)Ljava/lang/String;" [.i32 c.toUInt32]
          (psBaseHooks.formatConcatArgExt jh hp) =
          (match foldCharsOpt "CharArg(value=".toList
              (match (Jvm.utf16UnitToChar? c.toUInt32).map String.singleton, some (foldCharsAppend ")".toList "") with
                | some s1, some s2 => some (s1 ++ s2)
                | _, _ => none) with
            | some s => some (s, [])
            | none => none) := rfl
      rw [hraw, hch]
      dsimp only [Option.map_some]
      rw [foldCharsOpt_some, foldCharsAppend_eq, foldCharsAppend_eq]
      simp only [String.append_empty, String.append_assoc]
    unfold Jvm.stepInstr
    simp only [beq_self_eq_true, ↓reduceIte, hev]
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero
    (endSt := ⟨3, [.str ("CharArg(value=" ++ String.singleton ch ++ ")")], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  rw [runJvmRes_step_inl rfl rfl hcat]
  exact runJvmRes_step_inr rfl rfl rfl

theorem charArg_hashCode_equiv
    (selfAddr : Nat) (c : UInt16) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsCharArg [("value", .i32 c.toUInt32)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_CharArg_hashCode_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.i32 c.toUInt32) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  have hhc : Jvm.stepInstr psBaseHooks (.invokestatic "java/lang/Character" "hashCode" "(C)I")
      ⟨2, [.i32 c.toUInt32], locs, jh, hp⟩ = .inl (some ⟨3, [.i32 c.toUInt32], locs, jh, hp⟩) := by
    change Sum.inl (some (⟨3, [.i32 (c.toUInt32 &&& 0xFFFF)], locs, jh, hp⟩ : PsState)) = _
    rw [u16_toUInt32_and_ffff]
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero (endSt := ⟨3, [.i32 c.toUInt32], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  rw [runJvmRes_step_inl rfl rfl hhc]
  exact runJvmRes_step_inr rfl rfl rfl

theorem charArg_equals_equiv
    (aAddr bAddr : Nat) (ca cb : UInt16) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) (hne : aAddr ≠ bAddr)
    (ha : jh.get? aAddr = some (.instance clsCharArg [("value", .i32 ca.toUInt32)]))
    (hb : jh.get? bAddr = some (.instance clsCharArg [("value", .i32 cb.toUInt32)])) :
    Jvm.runJvm psBaseHooks 30 ParameterizedStringArgument_CharArg_equals_prog
      (initPsJvmState [(0, .heapRef aAddr), (1, .heapRef bAddr)] hp jh) =
      some (.i32 (if ca == cb then 1 else 0)) := by
  have hne_beq : (aAddr == bAddr) = false := beq_false_of_ne hne
  have hceq : (ca.toUInt32 == cb.toUInt32) = (ca == cb) := by
    by_cases h : ca = cb
    · subst h; simp
    · have hne32 : ca.toUInt32 ≠ cb.toUInt32 := by
        intro heq; apply h
        apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        have h1 : ca.toUInt32.toNat = ca.toNat := by simp
        have h2 : cb.toUInt32.toNat = cb.toNat := by simp
        have h3 : ca.toUInt32.toNat = cb.toUInt32.toNat := congrArg UInt32.toNat heq
        change ca.toNat = cb.toNat
        omega
      rw [beq_false_of_ne hne32, beq_false_of_ne h]
  let locs := (initPsJvmState [(0, .heapRef aAddr), (1, .heapRef bAddr)] hp jh).locals
  let locs2 := setLocal locs 2 (.heapRef bAddr)
  suffices h : ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_CharArg_equals_prog ⟨0, [], locs, jh, hp⟩ =
        some (.i32 (if ca == cb then 1 else 0), endSt) by
    rcases h with ⟨_, hrun⟩; exact runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero hrun
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 28 _ ⟨2, [.heapRef bAddr, .heapRef aAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_if_acmpne (eqb := false) rfl (by simp [Jvm.JvmVal.refEq?, hne_beq])]
  simp only [Bool.false_eq_true, ↓reduceIte]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 26 _ ⟨6, [.heapRef bAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_instanceof_instance hb)]
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
  rw [runJvmRes_ifne (b := false) rfl rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 23 _ ⟨11, [.heapRef bAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hb (by simp))]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 20 _ ⟨14, [.heapRef aAddr], locs2, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact ha rfl)]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 18 _ ⟨16, [.heapRef bAddr, .i32 ca.toUInt32], locs2, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hb rfl)]
  rw [runJvmRes_if_icmpeq rfl, hceq]
  cases hc : (ca == cb)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step_rfl; exact ⟨_, runJvmRes_step_inr rfl rfl rfl⟩
  · simp only [↓reduceIte]
    step_rfl; exact ⟨_, runJvmRes_step_inr rfl rfl rfl⟩

theorem charArg_writeSelf_equiv
    (selfAddr encId : Nat) (c : UInt16) (descName : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsCharArg [("value", .i32 c.toUInt32)])) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedStringArgument_CharArg_write_Self_ComposeLife_parameterized_string_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems = .char 0 c :: hp.encodedElems := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))] hp jh).locals
  have henc : Jvm.stepInstr psBaseHooks
      (.invokeinterface "kotlinx/serialization/encoding/CompositeEncoder" "encodeCharElement"
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;IC)V")
      ⟨5, [.i32 c.toUInt32, .i32 0, .ext (.serialDescriptor descName), .ext (.compositeEncoder encId)], locs, jh, hp⟩ =
      .inl (some ⟨6, [], locs, jh, { hp with encodedElems := .char 0 c :: hp.encodedElems }⟩) := by
    have hto16 : (c.toUInt32 &&& 0xFFFF).toUInt16 = c := by
      rw [u16_toUInt32_and_ffff]
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change c.toUInt32.toNat % 65536 = c.toNat
      have h1 : c.toUInt32.toNat = c.toNat := by simp
      rw [h1]; exact Nat.mod_eq_of_lt c.toBitVec.isLt
    change Sum.inl (some (⟨6, [], locs, jh,
      { hp with encodedElems := .char 0 (c.toUInt32 &&& 0xFFFF).toUInt16 :: hp.encodedElems }⟩ : PsState)) = _
    rw [hto16]
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 15 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 11 _
    ⟨4, [.heapRef selfAddr, .i32 0, .ext (.serialDescriptor descName), .ext (.compositeEncoder encId)], locs, jh, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  rw [runJvmRes_step_inl rfl rfl henc]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, rfl⟩

theorem charArg_init_1_equiv
    (seen : UInt32) (c : UInt16) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) (hseen : (1 &&& seen) = 1) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsCharArg [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 20 ParameterizedStringArgument_CharArg_init_1_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 seen), (2, .i32 c.toUInt32), (3, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsCharArg [("value", .i32 c.toUInt32)]) := by
  intro selfAddr jh0
  have hget0 : jh0.get? selfAddr = some (.instance clsCharArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 seen), (2, .i32 c.toUInt32), (3, .null)] hp jh0).locals
  have hput := Jvm.stepInstr_putfield_instance psBaseHooks (pc := 14) (cls := clsCharArg)
    (field := "value") (desc := "C") (v := .i32 c.toUInt32) (rest := []) (locs := locs) (hp := hp) hget0 (by simp)
    (by simp [Jvm.narrowForFieldDesc, u16_toUInt32_and_ffff])
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 20 _ ⟨0, [], locs, jh0, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 16 _ ⟨4, [.i32 (1 &&& seen), .i32 1], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_if_icmpeq rfl]
  simp only [hseen, beq_self_eq_true, ↓reduceIte]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 14 _ ⟨11, [.heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_object_init hget0)]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 11 _ ⟨14, [.i32 c.toUInt32, .heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hput]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget0⟩

theorem charArg_clinit_equiv
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let compAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedStringArgument_CharArg_clinit_prog
        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsCharArg "Companion" = some (.heapRef compAddr) := by
  intro compAddr
  let locs := (initPsJvmState [] hp jh).locals
  let jh1 := (jh.alloc (.instance clsCharArgCompanion [])).2
  have hgetComp : jh1.get? compAddr = some (.instance clsCharArgCompanion []) := Jvm.jvmHeap_get?_alloc_self jh _
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 15 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 12 _ ⟨3, [.null, .heapRef compAddr, .heapRef compAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_companion_init (by decide) hgetComp)]
  step_rfl
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, jvmHeap_getStatic_setStatic_same _ _ _ _⟩

end ParameterizedString.KotlinJvmVerification

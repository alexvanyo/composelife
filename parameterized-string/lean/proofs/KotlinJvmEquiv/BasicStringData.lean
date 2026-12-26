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

local macro "norm_st" : tactic => `(tactic| simp only [setLocal, ↓reduceIte, Nat.reduceEqDiff])

/-! ### `ParameterizedString$BasicString` (15 methods) -/

theorem basicString_init_equiv
    (valStr : String) (argsAddr : Nat) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsBasicString [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 20 ParameterizedString_BasicString_init_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .str valStr), (2, .heapRef argsAddr)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance clsBasicString [("args", .heapRef argsAddr), ("value", .str valStr)]) := by
  intro selfAddr jh0
  have hget0 : jh0.get? selfAddr = some (.instance clsBasicString []) :=
    Jvm.jvmHeap_get?_alloc_self jh (.instance clsBasicString [])
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .str valStr), (2, .heapRef argsAddr)] hp jh0).locals
  have hsup : Jvm.stepInstr psBaseHooks
      (.invokespecial clsParameterizedString "<init>" "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V")
      ⟨8, [.null, .heapRef selfAddr], locs, jh0, hp⟩ = .inl (some ⟨9, [], locs, jh0, hp⟩) := by
    change (match jh0.get? selfAddr with
      | some (.instance objCls _) =>
        if objCls == clsParameterizedString || psIsSubtypeOf objCls clsParameterizedString then
          Sum.inl (some (⟨9, [], locs, jh0, hp⟩ : PsState))
        else Sum.inr none
      | _ => Sum.inr none) = _
    rw [hget0]; rfl
  have hput1 := Jvm.stepInstr_putfield_instance psBaseHooks (pc := 11) (cls := clsBasicString)
    (field := "value") (desc := "Ljava/lang/String;") (v := .str valStr) (rest := [])
    (locs := locs) (hp := hp) hget0 (by simp)
  let jh1 := jh0.set selfAddr (.instance clsBasicString [("value", .str valStr)])
  have hget1 : jh1.get? selfAddr = some (.instance clsBasicString [("value", .str valStr)]) :=
    Jvm.jvmHeap_get?_set_self hget0
  have hput2 := Jvm.stepInstr_putfield_instance psBaseHooks (pc := 14) (cls := clsBasicString)
    (field := "args") (desc := "Ljava/util/List;") (v := .heapRef argsAddr) (rest := [])
    (locs := locs) (hp := hp) hget1 (by simp)
  have hrun : Jvm.runJvmRes psBaseHooks 20 ParameterizedString_BasicString_init_prog ⟨0, [], locs, jh0, hp⟩ =
      some (.unit, ⟨15, [], locs,
        jh1.set selfAddr (.instance clsBasicString [("args", .heapRef argsAddr), ("value", .str valStr)]), hp⟩) := by
    step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
    change Jvm.runJvmRes psBaseHooks 12 _ ⟨8, [.null, .heapRef selfAddr], locs, jh0, hp⟩ = _
    rw [runJvmRes_step_inl rfl rfl hsup]
    step_rfl; step_rfl
    change Jvm.runJvmRes psBaseHooks 9 _ ⟨11, [.str valStr, .heapRef selfAddr], locs, jh0, hp⟩ = _
    rw [runJvmRes_step_inl rfl rfl hput1]
    step_rfl; step_rfl
    change Jvm.runJvmRes psBaseHooks 6 _ ⟨14, [.heapRef argsAddr, .heapRef selfAddr], locs, jh1, hp⟩ = _
    rw [runJvmRes_step_inl rfl rfl hput2]
    exact runJvmRes_step_inr rfl rfl rfl
  exact ⟨_, hrun, Jvm.jvmHeap_get?_set_self hget1⟩

theorem basicString_getValue_equiv
    (selfAddr : Nat) (valStr : String) (argsVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsBasicString [("args", argsVal), ("value", .str valStr)])) :
    Jvm.runJvmRes psBaseHooks 10 ParameterizedString_BasicString_getValue_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) =
      some (.str valStr, ⟨2, [.str valStr], (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals, jh, hp⟩) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem basicString_getArgs_equiv
    (selfAddr : Nat) (valStr : String) (argsVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsBasicString [("args", argsVal), ("value", .str valStr)])) :
    Jvm.runJvmRes psBaseHooks 10 ParameterizedString_BasicString_getArgs_ComposeLife_parameterized_string_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) =
      some (argsVal, ⟨2, [argsVal], (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals, jh, hp⟩) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem basicString_component1_equiv
    (selfAddr : Nat) (valStr : String) (argsVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsBasicString [("args", argsVal), ("value", .str valStr)])) :
    Jvm.runJvmRes psBaseHooks 10 ParameterizedString_BasicString_component1_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) =
      some (.str valStr, ⟨2, [.str valStr], (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals, jh, hp⟩) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem basicString_component2_equiv
    (selfAddr : Nat) (valStr : String) (argsVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsBasicString [("args", argsVal), ("value", .str valStr)])) :
    Jvm.runJvmRes psBaseHooks 10 ParameterizedString_BasicString_component2_ComposeLife_parameterized_string_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) =
      some (argsVal, ⟨2, [argsVal], (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals, jh, hp⟩) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem basicString_copy_equiv
    (selfVal : PsVal) (valStr : String) (argsAddr : Nat) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedString_BasicString_copy_prog
        (initPsJvmState [(0, selfVal), (1, .str valStr), (2, .heapRef argsAddr)] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance clsBasicString [("args", .heapRef argsAddr), ("value", .str valStr)]) := by
  intro newAddr
  let jh1 := (jh.alloc (.instance clsBasicString [])).2
  have hget1 : jh1.get? newAddr = some (.instance clsBasicString []) :=
    Jvm.jvmHeap_get?_alloc_self jh (.instance clsBasicString [])
  let locs := (initPsJvmState [(0, selfVal), (1, .str valStr), (2, .heapRef argsAddr)] hp jh).locals
  have hinit : Jvm.stepInstr psBaseHooks
      (.invokespecial clsBasicString "<init>" "(Ljava/lang/String;Ljava/util/List;)V")
      ⟨10, [.heapRef argsAddr, .str valStr, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ =
      .inl (some ⟨11, [.heapRef newAddr], locs,
        jh1.set newAddr (.instance clsBasicString [("args", .heapRef argsAddr), ("value", .str valStr)]), hp⟩) := by
    change (match jh1.get? newAddr with
      | some (.instance objCls _) =>
        if objCls == clsBasicString then
          Sum.inl (some (⟨11, [.heapRef newAddr], locs,
            jh1.set newAddr (.instance clsBasicString [("args", .heapRef argsAddr), ("value", .str valStr)]), hp⟩ : PsState))
        else Sum.inr none
      | _ => Sum.inr none) = _
    rw [hget1]; rfl
  have hrun : Jvm.runJvmRes psBaseHooks 30 ParameterizedString_BasicString_copy_prog ⟨0, [], locs, jh, hp⟩ =
      some (.heapRef newAddr, ⟨11, [.heapRef newAddr], locs,
        jh1.set newAddr (.instance clsBasicString [("args", .heapRef argsAddr), ("value", .str valStr)]), hp⟩) := by
    step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
    change Jvm.runJvmRes psBaseHooks 20 _ ⟨10, [.heapRef argsAddr, .str valStr, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ = _
    rw [runJvmRes_step_inl rfl rfl hinit]
    exact runJvmRes_step_inr rfl rfl rfl
  exact ⟨_, hrun, Jvm.jvmHeap_get?_set_self hget1⟩

theorem basicString_copy_default_equiv
    (selfAddr : Nat) (origVal newVal : String) (origArgs newArgs : Nat) (mask : UInt32)
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr =
      some (.instance clsBasicString [("args", .heapRef origArgs), ("value", .str origVal)])) :
    let expVal := if (mask &&& 1) == 0 then newVal else origVal
    let expArgs := if (mask &&& 2) == 0 then newArgs else origArgs
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psCopyHooks 30 ParameterizedString_BasicString_copy_default_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .str newVal), (2, .heapRef newArgs), (3, .i32 mask)] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance clsBasicString [("args", .heapRef expArgs), ("value", .str expVal)]) := by
  intro expVal expArgs newAddr
  have finish : ∀ (f : Nat) (locs' : Nat → PsVal),
      locs' 0 = .heapRef selfAddr → locs' 1 = .str expVal → locs' 2 = .heapRef expArgs →
      ∃ endSt,
        Jvm.runJvmRes psCopyHooks (f + 5) ParameterizedString_BasicString_copy_default_prog
          ⟨14, [], locs', jh, hp⟩ = some (.heapRef newAddr, endSt) ∧
        endSt.jvmHeap.get? newAddr =
          some (.instance clsBasicString [("args", .heapRef expArgs), ("value", .str expVal)]) := by
    intro f locs' h0 h1 h2
    rcases basicString_copy_equiv (.heapRef selfAddr) expVal expArgs hp jh with ⟨cEnd, hcrun, hcget⟩
    have hrun : Jvm.runJvmRes psCopyHooks (f + 5) ParameterizedString_BasicString_copy_default_prog
        ⟨14, [], locs', jh, hp⟩ =
        some (.heapRef newAddr, ⟨18, [.heapRef newAddr], locs', cEnd.jvmHeap, cEnd.heap⟩) := by
      step_rfl; dsimp only; rw [h0]
      step_rfl; dsimp only; rw [h1]
      step_rfl; dsimp only; rw [h2]
      rw [runJvmRes_step_inl rfl rfl (step_psCopyHooks_copy2 hobj rfl hcrun)]
      exact runJvmRes_step_inr rfl rfl rfl
    exact ⟨_, hrun, hcget⟩
  have after1 : ∀ (f : Nat) (locs1 : Nat → PsVal),
      locs1 0 = .heapRef selfAddr → locs1 1 = .str expVal → locs1 2 = .heapRef newArgs → locs1 3 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes psCopyHooks (f + 12) ParameterizedString_BasicString_copy_default_prog
          ⟨7, [], locs1, jh, hp⟩ = some (.heapRef newAddr, endSt) ∧
        endSt.jvmHeap.get? newAddr =
          some (.instance clsBasicString [("args", .heapRef expArgs), ("value", .str expVal)]) := by
    intro f locs1 h0 h1 h2 h3
    step_rfl; dsimp only; rw [h3]; step_rfl; step_rfl
    rw [runJvmRes_ifeq (b := ((mask &&& 2) == 0)) rfl rfl]
    cases hm2 : ((mask &&& 2) == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step_rfl; dsimp only; rw [h0]
      rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
      step_rfl
      exact finish f _ (by simp [setLocal, h0]) (by simp [setLocal, h1])
        (by simp [setLocal, expArgs, hm2])
    · simp only [↓reduceIte]
      exact finish (f + 3) locs1 h0 h1 (by simp [h2, expArgs, hm2])
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .str newVal), (2, .heapRef newArgs), (3, .i32 mask)] hp jh).locals
  change ∃ endSt, Jvm.runJvmRes psCopyHooks 30 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psCopyHooks 29 _ ⟨1, [.i32 mask], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl
  rw [runJvmRes_ifeq (b := ((mask &&& 1) == 0)) rfl rfl]
  cases hm1 : ((mask &&& 1) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step_rfl
    change ∃ endSt, Jvm.runJvmRes psCopyHooks 25 _ ⟨5, [.heapRef selfAddr], locs, jh, hp⟩ = _ ∧ _
    rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
    step_rfl
    exact after1 11 _ (by rfl) (by simp [setLocal, expVal, hm1]) (by rfl) (by rfl)
  · simp only [↓reduceIte]
    exact after1 14 locs (by rfl) (by simp [locs, initPsJvmState, Jvm.initJvmState, setLocal, expVal, hm1])
      (by rfl) (by rfl)

theorem basicString_toString_equiv
    (selfAddr argsAddr : Nat) (valStr : String) (argsObj : Jvm.HeapObj PsExt)
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsBasicString [("args", .heapRef argsAddr), ("value", .str valStr)]))
    (hargs : jh.get? argsAddr = some argsObj) :
    Jvm.runJvm psBaseHooks 15 ParameterizedString_BasicString_toString_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) =
      some (.str ("BasicString(value=" ++ valStr ++ ", args=" ++ hp.fmtHeapRef argsAddr ++ ")")) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  have hcat : Jvm.stepInstr psBaseHooks
      (.invokedynamic "makeConcatWithConstants" "BasicString(value=\x01, args=\x01)" "(Ljava/lang/String;Ljava/util/List;)Ljava/lang/String;")
      ⟨4, [.heapRef argsAddr, .str valStr], locs, jh, hp⟩ =
      .inl (some ⟨5, [.str ("BasicString(value=" ++ valStr ++ ", args=" ++ hp.fmtHeapRef argsAddr ++ ")")], locs, jh, hp⟩) := by
    have hfmt : psBaseHooks.formatConcatArgExt jh hp (.heapRef argsAddr) = some (hp.fmtHeapRef argsAddr) := by
      change (if (jh.get? argsAddr).isSome then some (hp.fmtHeapRef argsAddr) else none) = _
      rw [hargs]; rfl
    have hev_gen : ∀ (f : PsVal → Option String) (s2 : String), f (.heapRef argsAddr) = some s2 →
        Jvm.evalMakeConcatWithConstants "BasicString(value=\x01, args=\x01)"
          "(Ljava/lang/String;Ljava/util/List;)Ljava/lang/String;" [.heapRef argsAddr, .str valStr] f =
          some ("BasicString(value=" ++ valStr ++ ", args=" ++ s2 ++ ")", []) := by
      intro f s2 hf
      have hraw : Jvm.evalMakeConcatWithConstants "BasicString(value=\x01, args=\x01)"
          "(Ljava/lang/String;Ljava/util/List;)Ljava/lang/String;" [.heapRef argsAddr, .str valStr] f =
          (match foldCharsOpt "BasicString(value=".toList
              (match some valStr, foldCharsOpt ", args=".toList
                (match f (.heapRef argsAddr), some (foldCharsAppend ")".toList "") with
                  | some x, some y => some (x ++ y)
                  | _, _ => none) with
                | some s1, some s2 => some (s1 ++ s2)
                | _, _ => none) with
            | some s => some (s, [])
            | none => none) := rfl
      rw [hraw, hf]
      dsimp only
      rw [foldCharsOpt_some, foldCharsOpt_some, foldCharsAppend_eq, foldCharsAppend_eq, foldCharsAppend_eq]
      simp only [String.append_empty, String.append_assoc]
    have hev := hev_gen (psBaseHooks.formatConcatArgExt jh hp) (hp.fmtHeapRef argsAddr) hfmt
    unfold Jvm.stepInstr
    simp only [beq_self_eq_true, ↓reduceIte, hev]
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero
    (endSt := ⟨5, [.str ("BasicString(value=" ++ valStr ++ ", args=" ++ hp.fmtHeapRef argsAddr ++ ")")], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 15 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 14 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  step_rfl
  change Jvm.runJvmRes psBaseHooks 12 _ ⟨3, [.heapRef selfAddr, .str valStr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  rw [runJvmRes_step_inl rfl rfl hcat]
  exact runJvmRes_step_inr rfl rfl rfl

theorem basicString_hashCode_equiv
    (selfAddr argsAddr : Nat) (valStr : String) (argsObj : Jvm.HeapObj PsExt)
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsBasicString [("args", .heapRef argsAddr), ("value", .str valStr)]))
    (hargs : jh.get? argsAddr = some argsObj) :
    Jvm.runJvm psBaseHooks 20 ParameterizedString_BasicString_hashCode_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) =
      some (.i32 (Jvm.javaStringHashCode valStr * 31 + hp.objHashCode argsAddr)) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  let locs1 := setLocal locs 1 (.i32 (Jvm.javaStringHashCode valStr))
  let locs2 := setLocal locs1 1 (.i32 (Jvm.javaStringHashCode valStr * 31 + hp.objHashCode argsAddr))
  have hoh : Jvm.stepInstr psBaseHooks (.invokevirtual "java/lang/Object" "hashCode" "()I")
      ⟨9, [.heapRef argsAddr, .i32 (Jvm.javaStringHashCode valStr * 31)], locs1, jh, hp⟩ =
      .inl (some ⟨10, [.i32 (hp.objHashCode argsAddr), .i32 (Jvm.javaStringHashCode valStr * 31)], locs1, jh, hp⟩) := by
    change (if (jh.get? argsAddr).isSome then
      Sum.inl (some (⟨10, [.i32 (hp.objHashCode argsAddr), .i32 (Jvm.javaStringHashCode valStr * 31)], locs1, jh, hp⟩ : PsState))
      else Sum.inr none) = _
    rw [hargs]; rfl
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero
    (endSt := ⟨13, [.i32 (Jvm.javaStringHashCode valStr * 31 + hp.objHashCode argsAddr)], locs2, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 20 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 19 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
  change Jvm.runJvmRes psBaseHooks 12 _ ⟨8, [.heapRef selfAddr, .i32 (Jvm.javaStringHashCode valStr * 31)], locs1, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  rw [runJvmRes_step_inl rfl rfl hoh]
  step_rfl; step_rfl; step_rfl
  exact runJvmRes_step_inr rfl rfl rfl

theorem basicString_equals_refl_equiv
    (selfAddr : Nat) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    Jvm.runJvm psBaseHooks 10 ParameterizedString_BasicString_equals_prog
      (initPsJvmState [(0, .heapRef selfAddr), (1, .heapRef selfAddr)] hp jh) =
      some (.i32 1) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero
    (endSt := ⟨4, [.i32 1], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl; step_rfl
  change Jvm.runJvmRes psBaseHooks 8 _ ⟨2, [.heapRef selfAddr, .heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_if_acmpne (eqb := true) rfl (by simp [Jvm.JvmVal.refEq?])]
  simp only [↓reduceIte]
  step_rfl
  exact runJvmRes_step_inr rfl rfl rfl

theorem basicString_equals_equiv
    (aAddr bAddr aArgs bArgs : Nat) (aVal bVal : String)
    (aArgsCls bArgsCls : String) (aArgsFields bArgsFields : List (String × PsVal))
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) (hne : aAddr ≠ bAddr)
    (ha : jh.get? aAddr = some (.instance clsBasicString [("args", .heapRef aArgs), ("value", .str aVal)]))
    (hb : jh.get? bAddr = some (.instance clsBasicString [("args", .heapRef bArgs), ("value", .str bVal)]))
    (haArgs : jh.get? aArgs = some (.instance aArgsCls aArgsFields))
    (hbArgs : jh.get? bArgs = some (.instance bArgsCls bArgsFields)) :
    Jvm.runJvm psBaseHooks 35 ParameterizedString_BasicString_equals_prog
      (initPsJvmState [(0, .heapRef aAddr), (1, .heapRef bAddr)] hp jh) =
      some (.i32 (if (aVal == bVal) && hp.refAreEqual aArgs bArgs then 1 else 0)) := by
  have hne_beq : (aAddr == bAddr) = false := beq_false_of_ne hne
  let locs := (initPsJvmState [(0, .heapRef aAddr), (1, .heapRef bAddr)] hp jh).locals
  let locs2 := setLocal locs 2 (.heapRef bAddr)
  have hareArgs : Jvm.stepInstr psBaseHooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨25, [.heapRef bArgs, .heapRef aArgs], locs2, jh, hp⟩ =
      .inl (some ⟨26, [.bool (hp.refAreEqual aArgs bArgs)], locs2, jh, hp⟩) := by
    have hma : (Jvm.JvmVal.heapRef aArgs : PsVal).equalsModeled jh (fun e => psBaseHooks.beqExt e e) = false := by
      simp [Jvm.JvmVal.equalsModeled, haArgs]
    change (if ((Jvm.JvmVal.heapRef aArgs : PsVal).equalsModeled jh (fun e => psBaseHooks.beqExt e e) &&
        (Jvm.JvmVal.heapRef bArgs : PsVal).equalsModeled jh (fun e => psBaseHooks.beqExt e e)) = true then
      Sum.inl (some (⟨26, [.bool (Jvm.JvmVal.beqVal psBaseHooks.beqExt (.heapRef aArgs) (.heapRef bArgs))], locs2, jh, hp⟩ : PsState))
      else if (jh.get? aArgs).isSome && (jh.get? bArgs).isSome then
        Sum.inl (some (⟨26, [.bool (hp.refAreEqual aArgs bArgs)], locs2, jh, hp⟩ : PsState))
      else Sum.inr none) = _
    rw [hma, haArgs, hbArgs]; rfl
  suffices h : ∃ endSt,
      Jvm.runJvmRes psBaseHooks 35 ParameterizedString_BasicString_equals_prog ⟨0, [], locs, jh, hp⟩ =
        some (.i32 (if (aVal == bVal) && hp.refAreEqual aArgs bArgs then 1 else 0), endSt) by
    rcases h with ⟨_, hrun⟩; exact runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero hrun
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 33 _ ⟨2, [.heapRef bAddr, .heapRef aAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_if_acmpne (eqb := false) rfl (by simp [Jvm.JvmVal.refEq?, hne_beq])]
  simp only [Bool.false_eq_true, ↓reduceIte]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 31 _ ⟨6, [.heapRef bAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_instanceof_instance hb)]
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
  rw [runJvmRes_ifne (b := false) rfl rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 28 _ ⟨11, [.heapRef bAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hb (by simp))]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 25 _ ⟨14, [.heapRef aAddr], locs2, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact ha rfl)]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 23 _ ⟨16, [.heapRef bAddr, .str aVal], locs2, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hb rfl)]
  rw [runJvmRes_step_inl rfl rfl (Jvm.stepInstr_areEqual psBaseHooks rfl rfl)]
  rw [runJvmRes_ifne (b := !(aVal == bVal)) rfl (by change psBaseHooks.isZero? (.bool (aVal == bVal)) = _; cases (aVal == bVal) <;> rfl)]
  cases hv : (aVal == bVal)
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_and]
    step_rfl; exact ⟨_, runJvmRes_step_inr rfl rfl rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    step_rfl
    change ∃ endSt, Jvm.runJvmRes psBaseHooks 19 _ ⟨22, [.heapRef aAddr], locs2, jh, hp⟩ = _
    rw [runJvmRes_step_inl rfl rfl (step_getfield_exact ha rfl)]
    step_rfl
    change ∃ endSt, Jvm.runJvmRes psBaseHooks 17 _ ⟨24, [.heapRef bAddr, .heapRef aArgs], locs2, jh, hp⟩ = _
    rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hb rfl)]
    rw [runJvmRes_step_inl rfl rfl hareArgs]
    rw [runJvmRes_ifne (b := !(hp.refAreEqual aArgs bArgs)) rfl (by cases (hp.refAreEqual aArgs bArgs) <;> rfl)]
    cases hae : hp.refAreEqual aArgs bArgs
    · simp only [Bool.not_false, ↓reduceIte]
      step_rfl; exact ⟨_, runJvmRes_step_inr rfl rfl rfl⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      step_rfl; exact ⟨_, runJvmRes_step_inr rfl rfl rfl⟩

theorem basicString_writeSelf_equiv
    (selfAddr argsAddr childArrAddr encId : Nat) (valStr descName lazyTarget : String)
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsBasicString [("args", .heapRef argsAddr), ("value", .str valStr)]))
    (hcs : jh.getStatic? clsBasicString "$childSerializers" = some (.heapRef childArrAddr))
    (harr : jh.get? childArrAddr =
      some (.objArray "kotlin/Lazy" #[.null, .ext (.lazyObj "PUBLICATION" lazyTarget)])) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedString_BasicString_write_Self_ComposeLife_parameterized_string_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .serializable 1 (hp.lazyVal lazyTarget) argsAddr :: .str 0 valStr :: .superWriteSelf :: hp.encodedElems := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))] hp jh).locals
  let locs3 := setLocal locs 3 (.heapRef childArrAddr)
  let hp1 := { hp with encodedElems := .superWriteSelf :: hp.encodedElems }
  let hp2 := { hp1 with encodedElems := .str 0 valStr :: hp1.encodedElems }
  have hws : Jvm.stepInstr psBaseHooks
      (.invokestatic clsParameterizedString "write$Self"
        "(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;)V")
      ⟨4, [.ext (.serialDescriptor descName), .ext (.compositeEncoder encId), .heapRef selfAddr], locs, jh, hp⟩ =
      .inl (some ⟨5, [], locs, jh, hp1⟩) := by
    change (match jh.get? selfAddr with
      | some (.instance objCls _) =>
        if objCls == clsParameterizedString || psIsSubtypeOf objCls clsParameterizedString then
          Sum.inl (some (⟨5, [], locs, jh, hp1⟩ : PsState))
        else Sum.inr none
      | _ => Sum.inr none) = _
    rw [hobj]; rfl
  have hga : Jvm.stepInstr psBaseHooks
      (.invokevirtual clsBasicString "getArgs$ComposeLife_parameterized_string" "()Ljava/util/List;")
      ⟨22, [.heapRef selfAddr, .ext (.serializerObj (hp.lazyVal lazyTarget)), .i32 1,
            .ext (.serialDescriptor descName), .ext (.compositeEncoder encId)], locs3, jh, hp2⟩ =
      .inl (some ⟨23, [.heapRef argsAddr, .ext (.serializerObj (hp.lazyVal lazyTarget)), .i32 1,
            .ext (.serialDescriptor descName), .ext (.compositeEncoder encId)], locs3, jh, hp2⟩) := by
    change (match jh.get? selfAddr with
      | some (.instance objCls fields) =>
        if objCls == clsBasicString then
          match (fields.find? (fun (p : String × PsVal) => p.1 == "args")).map Prod.snd with
          | some v =>
            Sum.inl (some (⟨23, [v, .ext (.serializerObj (hp.lazyVal lazyTarget)), .i32 1,
              .ext (.serialDescriptor descName), .ext (.compositeEncoder encId)], locs3, jh, hp2⟩ : PsState))
          | none => Sum.inr none
        else Sum.inr none
      | _ => Sum.inr none) = _
    rw [hobj]; rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 30 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 29 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hobj (by decide))]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 26 _
    ⟨4, [.ext (.serialDescriptor descName), .ext (.compositeEncoder encId), .heapRef selfAddr], locs, jh, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hws]
  rw [runJvmRes_step_inl rfl rfl (step_getstatic_some hcs)]
  step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 19 _
    ⟨11, [.heapRef selfAddr, .i32 0, .ext (.serialDescriptor descName), .ext (.compositeEncoder encId)], locs3, jh, hp1⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 12 _
    ⟨18, [.i32 1, .heapRef childArrAddr, .i32 1, .ext (.serialDescriptor descName), .ext (.compositeEncoder encId)], locs3, jh, hp2⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (Jvm.stepInstr_aaload psBaseHooks harr (by decide) (by simp))]
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 8 _
    ⟨22, [.heapRef selfAddr, .ext (.serializerObj (hp.lazyVal lazyTarget)), .i32 1,
          .ext (.serialDescriptor descName), .ext (.compositeEncoder encId)], locs3, jh, hp2⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hga]
  step_rfl
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, rfl⟩

theorem basicString_init_1_equiv
    (seen : UInt32) (valStr : String) (argsAddr : Nat) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hseen : (3 &&& seen) = 3) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsBasicString [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 25 ParameterizedString_BasicString_init_1_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 seen), (2, .str valStr), (3, .heapRef argsAddr), (4, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance clsBasicString [("args", .heapRef argsAddr), ("value", .str valStr)]) := by
  intro selfAddr jh0
  have hget0 : jh0.get? selfAddr = some (.instance clsBasicString []) := Jvm.jvmHeap_get?_alloc_self jh _
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 seen), (2, .str valStr), (3, .heapRef argsAddr), (4, .null)] hp jh0).locals
  have hsup : Jvm.stepInstr psBaseHooks
      (.invokespecial clsParameterizedString "<init>" "(ILkotlinx/serialization/internal/SerializationConstructorMarker;)V")
      ⟨13, [.null, .i32 seen, .heapRef selfAddr], locs, jh0, hp⟩ = .inl (some ⟨14, [], locs, jh0, hp⟩) := by
    change (match jh0.get? selfAddr with
      | some (.instance objCls _) =>
        if objCls == clsParameterizedString || psIsSubtypeOf objCls clsParameterizedString then
          Sum.inl (some (⟨14, [], locs, jh0, hp⟩ : PsState))
        else Sum.inr none
      | _ => Sum.inr none) = _
    rw [hget0]; rfl
  have hput1 := Jvm.stepInstr_putfield_instance psBaseHooks (pc := 16) (cls := clsBasicString)
    (field := "value") (desc := "Ljava/lang/String;") (v := .str valStr) (rest := []) (locs := locs) (hp := hp) hget0 (by simp)
  let jh1 := jh0.set selfAddr (.instance clsBasicString [("value", .str valStr)])
  have hget1 : jh1.get? selfAddr = some (.instance clsBasicString [("value", .str valStr)]) := Jvm.jvmHeap_get?_set_self hget0
  have hput2 := Jvm.stepInstr_putfield_instance psBaseHooks (pc := 19) (cls := clsBasicString)
    (field := "args") (desc := "Ljava/util/List;") (v := .heapRef argsAddr) (rest := []) (locs := locs) (hp := hp) hget1 (by simp)
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 25 _ ⟨0, [], locs, jh0, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 21 _ ⟨4, [.i32 (3 &&& seen), .i32 3], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_if_icmpeq rfl]
  simp only [hseen, beq_self_eq_true, ↓reduceIte]
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 17 _ ⟨13, [.null, .i32 seen, .heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hsup]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 14 _ ⟨16, [.str valStr, .heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hput1]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 11 _ ⟨19, [.heapRef argsAddr, .heapRef selfAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hput2]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget1⟩

theorem basicString_childSerializers_anon_equiv
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) (hclean : HasPsCleanStatics jh) :
    let arrSerAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedString_BasicString__childSerializers__anonymous__prog
        (initPsJvmState [] hp jh) = some (.heapRef arrSerAddr, endSt) ∧
      endSt.jvmHeap.get? arrSerAddr =
        some (.instance "kotlinx/serialization/internal/ArrayListSerializer"
          [("elementSerializer", .ext (.serializerObj clsParameterizedStringArg))]) := by
  intro arrSerAddr
  let locs := (initPsJvmState [] hp jh).locals
  let jh1 := (jh.alloc (.instance "kotlinx/serialization/internal/ArrayListSerializer" [])).2
  have hget1 : jh1.get? arrSerAddr = some (.instance "kotlinx/serialization/internal/ArrayListSerializer" []) :=
    Jvm.jvmHeap_get?_alloc_self jh _
  have hcomp : jh1.getStatic? clsParameterizedStringArg "Companion" = none := hclean.2.2.2.2.1
  have hinit : Jvm.stepInstr psBaseHooks
      (.invokespecial "kotlinx/serialization/internal/ArrayListSerializer" "<init>" "(Lkotlinx/serialization/KSerializer;)V")
      ⟨4, [.ext (.serializerObj clsParameterizedStringArg), .heapRef arrSerAddr, .heapRef arrSerAddr], locs, jh1, hp⟩ =
      .inl (some ⟨5, [.heapRef arrSerAddr], locs,
        jh1.set arrSerAddr (.instance "kotlinx/serialization/internal/ArrayListSerializer"
          [("elementSerializer", .ext (.serializerObj clsParameterizedStringArg))]), hp⟩) := by
    change (match jh1.get? arrSerAddr with
      | some (.instance "kotlinx/serialization/internal/ArrayListSerializer" _) =>
        Sum.inl (some (⟨5, [.heapRef arrSerAddr], locs,
          jh1.set arrSerAddr (.instance "kotlinx/serialization/internal/ArrayListSerializer"
            [("elementSerializer", .ext (.serializerObj clsParameterizedStringArg))]), hp⟩ : PsState))
      | _ => Sum.inr none) = _
    rw [hget1]; rfl
  have hget2 := Jvm.jvmHeap_get?_set_self (w := .instance "kotlinx/serialization/internal/ArrayListSerializer"
    [("elementSerializer", .ext (.serializerObj clsParameterizedStringArg))]) hget1
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 15 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 13 _ ⟨2, [.heapRef arrSerAddr, .heapRef arrSerAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_getstatic_resolve hcomp rfl)]
  step_rfl
  rw [runJvmRes_step_inl rfl rfl hinit]
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hget2 (by decide))]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, hget2⟩

theorem basicString_access_get_childSerializers_equiv
    (v : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hstat : jh.getStatic? clsBasicString "$childSerializers" = some v) :
    Jvm.runJvm psBaseHooks 5 ParameterizedString_BasicString_access_get_childSerializers_cp_prog
      (initPsJvmState [] hp jh) = some v := by
  let locs := (initPsJvmState [] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero (endSt := ⟨1, [v], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 5 _ ⟨0, [], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getstatic_some hstat)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem basicString_clinit_equiv
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) (hclean : HasPsCleanStatics jh) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedString_BasicString_clinit_prog
        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsBasicString "$stable" = some (.i32 8) ∧
      (∃ arrAddr, endSt.jvmHeap.getStatic? clsBasicString "$childSerializers" = some (.heapRef arrAddr) ∧
        endSt.jvmHeap.get? arrAddr =
          some (.objArray "kotlin/Lazy"
            #[.null, .ext (.lazyObj "PUBLICATION"
              "REF_invokeStatic com/alexvanyo/composelife/parameterizedstring/ParameterizedString$BasicString._childSerializers$_anonymous_:()Lkotlinx/serialization/KSerializer;")])) := by
  let locs := (initPsJvmState [] hp jh).locals
  let compAddr := jh.objects.size
  let jh1 := (jh.alloc (.instance clsBasicStringCompanion [])).2
  have hgetComp : jh1.get? compAddr = some (.instance clsBasicStringCompanion []) := Jvm.jvmHeap_get?_alloc_self jh _
  let jh2 := jh1.setStatic clsBasicString "Companion" (.heapRef compAddr)
  let arrAddr := jh2.objects.size
  let jh3 := (jh2.alloc (.objArray "kotlin/Lazy" (Array.replicate 2 .null))).2
  let locs0 := setLocal locs 0 (.heapRef arrAddr)
  have hgetArr0 : jh3.get? arrAddr = some (.objArray "kotlin/Lazy" (Array.replicate 2 .null)) :=
    Jvm.jvmHeap_get?_alloc_self jh2 _
  let jh4 := jh3.set arrAddr (.objArray "kotlin/Lazy" ((Array.replicate 2 .null).set 0 .null (by decide)))
  have hgetArr1 : jh4.get? arrAddr = some (.objArray "kotlin/Lazy" ((Array.replicate 2 .null).set 0 .null (by decide))) :=
    Jvm.jvmHeap_get?_set_self hgetArr0
  have hpub : jh4.getStatic? "kotlin/LazyThreadSafetyMode" "PUBLICATION" = none := by
    rw [jvmHeap_getStatic_set]
    change jh2.getStatic? "kotlin/LazyThreadSafetyMode" "PUBLICATION" = none
    rw [jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide)]
    exact hclean.1
  let lazyVal : PsVal := .ext (.lazyObj "PUBLICATION"
    "REF_invokeStatic com/alexvanyo/composelife/parameterizedstring/ParameterizedString$BasicString._childSerializers$_anonymous_:()Lkotlinx/serialization/KSerializer;")
  have hrepl2 : ((Array.replicate 2 (.null : PsVal)).set 0 .null (by decide)).set 1 lazyVal (by decide) =
      #[.null, lazyVal] := rfl
  let jh5 := jh4.set arrAddr (.objArray "kotlin/Lazy" (((Array.replicate 2 .null).set 0 .null (by decide)).set 1 lazyVal (by decide)))
  have hgetArr2 : jh5.get? arrAddr = some (.objArray "kotlin/Lazy" #[.null, lazyVal]) := by
    rw [← hrepl2]
    exact Jvm.jvmHeap_get?_set_self hgetArr1
  let jh6 := (jh5.setStatic clsBasicString "$childSerializers" (.heapRef arrAddr)).setStatic clsBasicString "$stable" (.i32 8)
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 30 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 27 _ ⟨3, [.null, .heapRef compAddr, .heapRef compAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_companion_init (by decide) hgetComp)]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 24 _ ⟨6, [.i32 2], locs, jh2, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (Jvm.stepInstr_anewarray psBaseHooks "kotlin/Lazy" (by decide))]
  step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 19 _ ⟨11, [.null, .i32 0, .heapRef arrAddr], locs0, jh3, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (Jvm.stepInstr_aastore psBaseHooks (by rfl) hgetArr0 (by decide) (by decide))]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 16 _ ⟨14, [.i32 1, .heapRef arrAddr], locs0, jh4, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_getstatic_resolve hpub rfl)]
  step_rfl; step_rfl
  rw [runJvmRes_step_inl rfl rfl (Jvm.stepInstr_aastore psBaseHooks (by rfl) hgetArr1 (by decide) (by decide))]
  step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 8 _ ⟨22, [], locs0, jh6, hp⟩ = _ ∧ _
  refine ⟨_, runJvmRes_step_inr rfl rfl rfl, ?_, arrAddr, ?_, hgetArr2⟩
  · exact jvmHeap_getStatic_setStatic_same _ _ _ _
  · change jh6.getStatic? clsBasicString "$childSerializers" = some (.heapRef arrAddr)
    rw [jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide)]
    exact jvmHeap_getStatic_setStatic_same _ _ _ _

/-! ### `ParameterizedStringArgument$ParameterizedStringArg` (13 methods) -/

theorem paramStrArg_init_equiv
    (psAddr : Nat) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsParamStrArg [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedStringArgument_ParameterizedStringArg_init_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .heapRef psAddr)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsParamStrArg [("value", .heapRef psAddr)]) := by
  intro selfAddr jh0
  have hget0 : jh0.get? selfAddr = some (.instance clsParamStrArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .heapRef psAddr)] hp jh0).locals
  have hput := Jvm.stepInstr_putfield_instance psBaseHooks (pc := 7) (cls := clsParamStrArg)
    (field := "value") (desc := "Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;")
    (v := .heapRef psAddr) (rest := []) (locs := locs) (hp := hp) hget0 (by simp)
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 15 _ ⟨0, [], locs, jh0, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 11 _ ⟨4, [.heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_object_init hget0)]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 8 _ ⟨7, [.heapRef psAddr, .heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hput]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget0⟩

theorem paramStrArg_getValue_equiv
    (selfAddr : Nat) (psVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsParamStrArg [("value", psVal)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_ParameterizedStringArg_getValue_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some psVal := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero (endSt := ⟨2, [psVal], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem paramStrArg_component1_equiv
    (selfAddr : Nat) (psVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsParamStrArg [("value", psVal)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_ParameterizedStringArg_component1_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some psVal := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero (endSt := ⟨2, [psVal], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem paramStrArg_copy_equiv
    (selfVal : PsVal) (psAddr : Nat) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_ParameterizedStringArg_copy_prog
        (initPsJvmState [(0, selfVal), (1, .heapRef psAddr)] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsParamStrArg [("value", .heapRef psAddr)]) := by
  intro newAddr
  let locs := (initPsJvmState [(0, selfVal), (1, .heapRef psAddr)] hp jh).locals
  let jh1 := (jh.alloc (.instance clsParamStrArg [])).2
  have hget1 : jh1.get? newAddr = some (.instance clsParamStrArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  have hinit : Jvm.stepInstr psBaseHooks
      (.invokespecial clsParamStrArg "<init>" "(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;)V")
      ⟨6, [.heapRef psAddr, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ =
      .inl (some ⟨7, [.heapRef newAddr], locs, jh1.set newAddr (.instance clsParamStrArg [("value", .heapRef psAddr)]), hp⟩) := by
    change (match jh1.get? newAddr with
      | some (.instance objCls _) =>
        if objCls == clsParamStrArg then
          Sum.inl (some (⟨7, [.heapRef newAddr], locs,
            jh1.set newAddr (.instance clsParamStrArg [("value", .heapRef psAddr)]), hp⟩ : PsState))
        else Sum.inr none
      | _ => Sum.inr none) = _
    rw [hget1]; rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 30 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 24 _ ⟨6, [.heapRef psAddr, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hinit]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget1⟩

theorem paramStrArg_copy_default_equiv
    (selfAddr origPs newPs : Nat) (mask : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsParamStrArg [("value", .heapRef origPs)])) :
    let expPs := if (mask &&& 1) == 0 then newPs else origPs
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psCopyHooks 20 ParameterizedStringArgument_ParameterizedStringArg_copy_default_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .heapRef newPs), (2, .i32 mask)] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsParamStrArg [("value", .heapRef expPs)]) := by
  intro expPs newAddr
  have finish : ∀ (f : Nat) (locs' : Nat → PsVal), locs' 0 = .heapRef selfAddr → locs' 1 = .heapRef expPs →
      ∃ endSt,
        Jvm.runJvmRes psCopyHooks (f + 4) ParameterizedStringArgument_ParameterizedStringArg_copy_default_prog
          ⟨7, [], locs', jh, hp⟩ = some (.heapRef newAddr, endSt) ∧
        endSt.jvmHeap.get? newAddr = some (.instance clsParamStrArg [("value", .heapRef expPs)]) := by
    intro f locs' h0 h1
    rcases paramStrArg_copy_equiv (.heapRef selfAddr) expPs hp jh with ⟨cEnd, hcrun, hcget⟩
    step_rfl; dsimp only; rw [h0]
    step_rfl; dsimp only; rw [h1]
    rw [runJvmRes_step_inl rfl rfl (step_psCopyHooks_copy1 (by decide) hobj rfl hcrun)]
    exact ⟨_, runJvmRes_step_inr rfl rfl rfl, hcget⟩
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .heapRef newPs), (2, .i32 mask)] hp jh).locals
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
    exact finish 9 _ (by rfl) (by simp [setLocal, expPs, hm])
  · simp only [↓reduceIte]
    exact finish 12 locs (by rfl) (by simp [locs, initPsJvmState, Jvm.initJvmState, setLocal, expPs, hm])

theorem paramStrArg_toString_equiv
    (selfAddr psAddr : Nat) (psObj : Jvm.HeapObj PsExt) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsParamStrArg [("value", .heapRef psAddr)]))
    (hps : jh.get? psAddr = some psObj) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_ParameterizedStringArg_toString_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) =
      some (.str ("ParameterizedStringArg(value=" ++ hp.fmtHeapRef psAddr ++ ")")) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  have hcat : Jvm.stepInstr psBaseHooks
      (.invokedynamic "makeConcatWithConstants" "ParameterizedStringArg(value=\x01)"
        "(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;)Ljava/lang/String;")
      ⟨2, [.heapRef psAddr], locs, jh, hp⟩ =
      .inl (some ⟨3, [.str ("ParameterizedStringArg(value=" ++ hp.fmtHeapRef psAddr ++ ")")], locs, jh, hp⟩) := by
    have hfmt : psBaseHooks.formatConcatArgExt jh hp (.heapRef psAddr) = some (hp.fmtHeapRef psAddr) := by
      change (if (jh.get? psAddr).isSome then some (hp.fmtHeapRef psAddr) else none) = _
      rw [hps]; rfl
    have hev_gen : ∀ (f : PsVal → Option String) (s1 : String), f (.heapRef psAddr) = some s1 →
        Jvm.evalMakeConcatWithConstants "ParameterizedStringArg(value=\x01)"
          "(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;)Ljava/lang/String;" [.heapRef psAddr] f =
          some ("ParameterizedStringArg(value=" ++ s1 ++ ")", []) := by
      intro f s1 hf
      have hraw : Jvm.evalMakeConcatWithConstants "ParameterizedStringArg(value=\x01)"
          "(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;)Ljava/lang/String;" [.heapRef psAddr] f =
          (match foldCharsOpt "ParameterizedStringArg(value=".toList
              (match f (.heapRef psAddr), some (foldCharsAppend ")".toList "") with
                | some x, some y => some (x ++ y)
                | _, _ => none) with
            | some s => some (s, [])
            | none => none) := rfl
      rw [hraw, hf]
      dsimp only
      rw [foldCharsOpt_some, foldCharsAppend_eq, foldCharsAppend_eq]
      simp only [String.append_empty, String.append_assoc]
    have hev := hev_gen (psBaseHooks.formatConcatArgExt jh hp) (hp.fmtHeapRef psAddr) hfmt
    unfold Jvm.stepInstr
    simp only [beq_self_eq_true, ↓reduceIte, hev]
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero
    (endSt := ⟨3, [.str ("ParameterizedStringArg(value=" ++ hp.fmtHeapRef psAddr ++ ")")], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  rw [runJvmRes_step_inl rfl rfl hcat]
  exact runJvmRes_step_inr rfl rfl rfl

theorem paramStrArg_hashCode_equiv
    (selfAddr psAddr : Nat) (psFields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsParamStrArg [("value", .heapRef psAddr)]))
    (hps : jh.get? psAddr = some (.instance clsBasicString psFields)) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_ParameterizedStringArg_hashCode_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) =
      some (.i32 (hp.objHashCode psAddr)) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  have hhc : Jvm.stepInstr psBaseHooks (.invokevirtual clsParameterizedString "hashCode" "()I")
      ⟨2, [.heapRef psAddr], locs, jh, hp⟩ =
      .inl (some ⟨3, [.i32 (hp.objHashCode psAddr)], locs, jh, hp⟩) := by
    change (match jh.get? psAddr with
      | some (.instance objCls _) =>
        if objCls == clsParameterizedString || psIsSubtypeOf objCls clsParameterizedString then
          Sum.inl (some (⟨3, [.i32 (hp.objHashCode psAddr)], locs, jh, hp⟩ : PsState))
        else Sum.inr none
      | _ => Sum.inr none) = _
    rw [hps]; rfl
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero
    (endSt := ⟨3, [.i32 (hp.objHashCode psAddr)], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  rw [runJvmRes_step_inl rfl rfl hhc]
  exact runJvmRes_step_inr rfl rfl rfl

theorem paramStrArg_equals_equiv
    (aAddr bAddr aPs bPs : Nat) (aPsFields bPsFields : List (String × PsVal))
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) (hne : aAddr ≠ bAddr)
    (ha : jh.get? aAddr = some (.instance clsParamStrArg [("value", .heapRef aPs)]))
    (hb : jh.get? bAddr = some (.instance clsParamStrArg [("value", .heapRef bPs)]))
    (haPs : jh.get? aPs = some (.instance clsBasicString aPsFields))
    (hbPs : jh.get? bPs = some (.instance clsBasicString bPsFields)) :
    Jvm.runJvm psBaseHooks 30 ParameterizedStringArgument_ParameterizedStringArg_equals_prog
      (initPsJvmState [(0, .heapRef aAddr), (1, .heapRef bAddr)] hp jh) =
      some (.i32 (if hp.refAreEqual aPs bPs then 1 else 0)) := by
  have hne_beq : (aAddr == bAddr) = false := beq_false_of_ne hne
  let locs := (initPsJvmState [(0, .heapRef aAddr), (1, .heapRef bAddr)] hp jh).locals
  let locs2 := setLocal locs 2 (.heapRef bAddr)
  have hare : Jvm.stepInstr psBaseHooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨17, [.heapRef bPs, .heapRef aPs], locs2, jh, hp⟩ =
      .inl (some ⟨18, [.bool (hp.refAreEqual aPs bPs)], locs2, jh, hp⟩) := by
    have hma : (Jvm.JvmVal.heapRef aPs : PsVal).equalsModeled jh (fun e => psBaseHooks.beqExt e e) = false := by
      simp [Jvm.JvmVal.equalsModeled, haPs]
    change (if ((Jvm.JvmVal.heapRef aPs : PsVal).equalsModeled jh (fun e => psBaseHooks.beqExt e e) &&
        (Jvm.JvmVal.heapRef bPs : PsVal).equalsModeled jh (fun e => psBaseHooks.beqExt e e)) = true then
      Sum.inl (some (⟨18, [.bool (Jvm.JvmVal.beqVal psBaseHooks.beqExt (.heapRef aPs) (.heapRef bPs))], locs2, jh, hp⟩ : PsState))
      else if (jh.get? aPs).isSome && (jh.get? bPs).isSome then
        Sum.inl (some (⟨18, [.bool (hp.refAreEqual aPs bPs)], locs2, jh, hp⟩ : PsState))
      else Sum.inr none) = _
    rw [hma, haPs, hbPs]; rfl
  suffices h : ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_ParameterizedStringArg_equals_prog ⟨0, [], locs, jh, hp⟩ =
        some (.i32 (if hp.refAreEqual aPs bPs then 1 else 0), endSt) by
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
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 18 _ ⟨16, [.heapRef bAddr, .heapRef aPs], locs2, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hb rfl)]
  rw [runJvmRes_step_inl rfl rfl hare]
  rw [runJvmRes_ifne (b := !(hp.refAreEqual aPs bPs)) rfl (by cases (hp.refAreEqual aPs bPs) <;> rfl)]
  cases heq : hp.refAreEqual aPs bPs
  · simp only [Bool.not_false, ↓reduceIte]
    step_rfl; exact ⟨_, runJvmRes_step_inr rfl rfl rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    step_rfl; exact ⟨_, runJvmRes_step_inr rfl rfl rfl⟩

theorem paramStrArg_writeSelf_equiv
    (selfAddr psAddr childArrAddr encId : Nat) (descName lazyTarget : String)
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsParamStrArg [("value", .heapRef psAddr)]))
    (hcs : jh.getStatic? clsParamStrArg "$childSerializers" = some (.heapRef childArrAddr))
    (harr : jh.get? childArrAddr = some (.objArray "kotlin/Lazy" #[.ext (.lazyObj "PUBLICATION" lazyTarget)])) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 20 ParameterizedStringArgument_ParameterizedStringArg_write_Self_ComposeLife_parameterized_string_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems = .serializable 0 (hp.lazyVal lazyTarget) psAddr :: hp.encodedElems := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))] hp jh).locals
  let locs3 := setLocal locs 3 (.heapRef childArrAddr)
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 20 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_getstatic_some hcs)]
  step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 13 _
    ⟨7, [.i32 0, .heapRef childArrAddr, .i32 0, .ext (.serialDescriptor descName), .ext (.compositeEncoder encId)], locs3, jh, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (Jvm.stepInstr_aaload psBaseHooks harr (by decide) (by simp))]
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 9 _
    ⟨11, [.heapRef selfAddr, .ext (.serializerObj (hp.lazyVal lazyTarget)), .i32 0,
          .ext (.serialDescriptor descName), .ext (.compositeEncoder encId)], locs3, jh, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  step_rfl
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, rfl⟩

theorem paramStrArg_init_1_equiv
    (seen : UInt32) (psAddr : Nat) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hseen : (1 &&& seen) = 1) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsParamStrArg [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 20 ParameterizedStringArgument_ParameterizedStringArg_init_1_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 seen), (2, .heapRef psAddr), (3, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsParamStrArg [("value", .heapRef psAddr)]) := by
  intro selfAddr jh0
  have hget0 : jh0.get? selfAddr = some (.instance clsParamStrArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 seen), (2, .heapRef psAddr), (3, .null)] hp jh0).locals
  have hput := Jvm.stepInstr_putfield_instance psBaseHooks (pc := 14) (cls := clsParamStrArg)
    (field := "value") (desc := "Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;")
    (v := .heapRef psAddr) (rest := []) (locs := locs) (hp := hp) hget0 (by simp)
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 20 _ ⟨0, [], locs, jh0, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 16 _ ⟨4, [.i32 (1 &&& seen), .i32 1], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_if_icmpeq rfl]
  simp only [hseen, beq_self_eq_true, ↓reduceIte]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 14 _ ⟨11, [.heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_object_init hget0)]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 11 _ ⟨14, [.heapRef psAddr, .heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hput]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget0⟩

theorem paramStrArg_childSerializers_anon_equiv
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) (hclean : HasPsCleanStatics jh) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_ParameterizedStringArg__childSerializers__anonymous__prog
      (initPsJvmState [] hp jh) = some (.ext (.serializerObj clsParameterizedString)) := by
  let locs := (initPsJvmState [] hp jh).locals
  have hcomp : jh.getStatic? clsParameterizedString "Companion" = none := hclean.2.2.1
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero
    (endSt := ⟨2, [.ext (.serializerObj clsParameterizedString)], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getstatic_resolve hcomp rfl)]
  step_rfl
  exact runJvmRes_step_inr rfl rfl rfl

theorem paramStrArg_access_get_childSerializers_equiv
    (v : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hstat : jh.getStatic? clsParamStrArg "$childSerializers" = some v) :
    Jvm.runJvm psBaseHooks 5 ParameterizedStringArgument_ParameterizedStringArg_access_get_childSerializers_cp_prog
      (initPsJvmState [] hp jh) = some v := by
  let locs := (initPsJvmState [] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero (endSt := ⟨1, [v], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 5 _ ⟨0, [], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getstatic_some hstat)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem paramStrArg_clinit_equiv
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) (hclean : HasPsCleanStatics jh) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 25 ParameterizedStringArgument_ParameterizedStringArg_clinit_prog
        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsParamStrArg "$stable" = some (.i32 8) ∧
      (∃ arrAddr, endSt.jvmHeap.getStatic? clsParamStrArg "$childSerializers" = some (.heapRef arrAddr) ∧
        endSt.jvmHeap.get? arrAddr =
          some (.objArray "kotlin/Lazy"
            #[.ext (.lazyObj "PUBLICATION"
              "REF_invokeStatic com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$ParameterizedStringArg._childSerializers$_anonymous_:()Lkotlinx/serialization/KSerializer;")])) := by
  let locs := (initPsJvmState [] hp jh).locals
  let compAddr := jh.objects.size
  let jh1 := (jh.alloc (.instance clsParamStrArgCompanion [])).2
  have hgetComp : jh1.get? compAddr = some (.instance clsParamStrArgCompanion []) := Jvm.jvmHeap_get?_alloc_self jh _
  let jh2 := jh1.setStatic clsParamStrArg "Companion" (.heapRef compAddr)
  let arrAddr := jh2.objects.size
  let jh3 := (jh2.alloc (.objArray "kotlin/Lazy" (Array.replicate 1 .null))).2
  let locs0 := setLocal locs 0 (.heapRef arrAddr)
  have hgetArr0 : jh3.get? arrAddr = some (.objArray "kotlin/Lazy" (Array.replicate 1 .null)) :=
    Jvm.jvmHeap_get?_alloc_self jh2 _
  have hpub : jh3.getStatic? "kotlin/LazyThreadSafetyMode" "PUBLICATION" = none := by
    change jh2.getStatic? "kotlin/LazyThreadSafetyMode" "PUBLICATION" = none
    rw [jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide)]
    exact hclean.1
  let lazyVal : PsVal := .ext (.lazyObj "PUBLICATION"
    "REF_invokeStatic com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$ParameterizedStringArg._childSerializers$_anonymous_:()Lkotlinx/serialization/KSerializer;")
  have hrepl1 : (Array.replicate 1 (.null : PsVal)).set 0 lazyVal (by decide) = #[lazyVal] := rfl
  let jh4 := jh3.set arrAddr (.objArray "kotlin/Lazy" ((Array.replicate 1 .null).set 0 lazyVal (by decide)))
  have hgetArr1 : jh4.get? arrAddr = some (.objArray "kotlin/Lazy" #[lazyVal]) := by
    rw [← hrepl1]
    exact Jvm.jvmHeap_get?_set_self hgetArr0
  let jh4s := jh4.setStatic clsParamStrArg "$childSerializers" (.heapRef arrAddr)
  have hst0 : jh4s.getStatic? clsParameterizedString "$stable" = none := by
    rw [jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide), jvmHeap_getStatic_set]
    change jh2.getStatic? clsParameterizedString "$stable" = none
    rw [jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide)]
    exact hclean.2.2.2.1
  let jh5 := jh4s.setStatic clsParamStrArg "$stable" (.i32 8)
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 25 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 22 _ ⟨3, [.null, .heapRef compAddr, .heapRef compAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_companion_init (by decide) hgetComp)]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 19 _ ⟨6, [.i32 1], locs, jh2, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (Jvm.stepInstr_anewarray psBaseHooks "kotlin/Lazy" (by decide))]
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 15 _ ⟨10, [.i32 0, .heapRef arrAddr], locs0, jh3, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_getstatic_resolve hpub rfl)]
  step_rfl; step_rfl
  rw [runJvmRes_step_inl rfl rfl (Jvm.stepInstr_aastore psBaseHooks (by rfl) hgetArr0 (by decide) (by decide))]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 9 _ ⟨16, [], locs0, jh4s, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_getstatic_resolve hst0 rfl)]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 7 _ ⟨18, [], locs0, jh5, hp⟩ = _ ∧ _
  refine ⟨_, runJvmRes_step_inr rfl rfl rfl, ?_, arrAddr, ?_, hgetArr1⟩
  · exact jvmHeap_getStatic_setStatic_same _ _ _ _
  · change jh5.getStatic? clsParamStrArg "$childSerializers" = some (.heapRef arrAddr)
    rw [jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide)]
    exact jvmHeap_getStatic_setStatic_same _ _ _ _

/-! ### `ParameterizedStringArgument$StringArg` (11 methods) -/

theorem stringArg_init_equiv
    (s : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsStringArg [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedStringArgument_StringArg_init_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .str s)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsStringArg [("value", .str s)]) := by
  intro selfAddr jh0
  have hget0 : jh0.get? selfAddr = some (.instance clsStringArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .str s)] hp jh0).locals
  have hput := Jvm.stepInstr_putfield_instance psBaseHooks (pc := 7) (cls := clsStringArg)
    (field := "value") (desc := "Ljava/lang/String;") (v := .str s) (rest := []) (locs := locs) (hp := hp) hget0 (by simp)
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 15 _ ⟨0, [], locs, jh0, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 11 _ ⟨4, [.heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_object_init hget0)]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 8 _ ⟨7, [.str s, .heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hput]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget0⟩

theorem stringArg_getValue_equiv
    (selfAddr : Nat) (s : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsStringArg [("value", .str s)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_StringArg_getValue_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.str s) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero (endSt := ⟨2, [.str s], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem stringArg_component1_equiv
    (selfAddr : Nat) (s : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsStringArg [("value", .str s)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_StringArg_component1_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.str s) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero (endSt := ⟨2, [.str s], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  exact runJvmRes_step_inr rfl rfl rfl

theorem stringArg_copy_equiv
    (selfVal : PsVal) (s : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_StringArg_copy_prog
        (initPsJvmState [(0, selfVal), (1, .str s)] hp jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsStringArg [("value", .str s)]) := by
  intro newAddr
  let locs := (initPsJvmState [(0, selfVal), (1, .str s)] hp jh).locals
  let jh1 := (jh.alloc (.instance clsStringArg [])).2
  have hget1 : jh1.get? newAddr = some (.instance clsStringArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  have hinit : Jvm.stepInstr psBaseHooks (.invokespecial clsStringArg "<init>" "(Ljava/lang/String;)V")
      ⟨6, [.str s, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ =
      .inl (some ⟨7, [.heapRef newAddr], locs, jh1.set newAddr (.instance clsStringArg [("value", .str s)]), hp⟩) := by
    change (match jh1.get? newAddr with
      | some (.instance objCls _) =>
        if objCls == clsStringArg then
          Sum.inl (some (⟨7, [.heapRef newAddr], locs,
            jh1.set newAddr (.instance clsStringArg [("value", .str s)]), hp⟩ : PsState))
        else Sum.inr none
      | _ => Sum.inr none) = _
    rw [hget1]; rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 30 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 24 _ ⟨6, [.str s, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hinit]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget1⟩

theorem stringArg_copy_default_equiv
    (selfAddr : Nat) (origS newS : String) (mask : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsStringArg [("value", .str origS)])) :
    let expS := if (mask &&& 1) == 0 then newS else origS
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psCopyHooks 20 ParameterizedStringArgument_StringArg_copy_default_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .str newS), (2, .i32 mask)] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsStringArg [("value", .str expS)]) := by
  intro expS newAddr
  have finish : ∀ (f : Nat) (locs' : Nat → PsVal), locs' 0 = .heapRef selfAddr → locs' 1 = .str expS →
      ∃ endSt,
        Jvm.runJvmRes psCopyHooks (f + 4) ParameterizedStringArgument_StringArg_copy_default_prog
          ⟨7, [], locs', jh, hp⟩ = some (.heapRef newAddr, endSt) ∧
        endSt.jvmHeap.get? newAddr = some (.instance clsStringArg [("value", .str expS)]) := by
    intro f locs' h0 h1
    rcases stringArg_copy_equiv (.heapRef selfAddr) expS hp jh with ⟨cEnd, hcrun, hcget⟩
    step_rfl; dsimp only; rw [h0]
    step_rfl; dsimp only; rw [h1]
    rw [runJvmRes_step_inl rfl rfl (step_psCopyHooks_copy1 (by decide) hobj rfl hcrun)]
    exact ⟨_, runJvmRes_step_inr rfl rfl rfl, hcget⟩
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .str newS), (2, .i32 mask)] hp jh).locals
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
    exact finish 9 _ (by rfl) (by simp [setLocal, expS, hm])
  · simp only [↓reduceIte]
    exact finish 12 locs (by rfl) (by simp [locs, initPsJvmState, Jvm.initJvmState, setLocal, expS, hm])

theorem stringArg_toString_equiv
    (selfAddr : Nat) (s : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsStringArg [("value", .str s)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_StringArg_toString_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) =
      some (.str ("StringArg(value=" ++ s ++ ")")) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  have hcat : Jvm.stepInstr psBaseHooks
      (.invokedynamic "makeConcatWithConstants" "StringArg(value=\x01)" "(Ljava/lang/String;)Ljava/lang/String;")
      ⟨2, [.str s], locs, jh, hp⟩ =
      .inl (some ⟨3, [.str ("StringArg(value=" ++ s ++ ")")], locs, jh, hp⟩) := by
    have hev : Jvm.evalMakeConcatWithConstants "StringArg(value=\x01)" "(Ljava/lang/String;)Ljava/lang/String;" [.str s]
        (psBaseHooks.formatConcatArgExt jh hp) = some ("StringArg(value=" ++ s ++ ")", []) := by
      have hraw : Jvm.evalMakeConcatWithConstants "StringArg(value=\x01)" "(Ljava/lang/String;)Ljava/lang/String;" [.str s]
          (psBaseHooks.formatConcatArgExt jh hp) =
          some (foldCharsAppend "StringArg(value=".toList (s ++ foldCharsAppend ")".toList ""), []) := rfl
      rw [hraw, foldCharsAppend_eq, foldCharsAppend_eq]
      simp only [String.append_empty, String.append_assoc]
    unfold Jvm.stepInstr
    simp only [beq_self_eq_true, ↓reduceIte, hev]
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero
    (endSt := ⟨3, [.str ("StringArg(value=" ++ s ++ ")")], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  rw [runJvmRes_step_inl rfl rfl hcat]
  exact runJvmRes_step_inr rfl rfl rfl

theorem stringArg_hashCode_equiv
    (selfAddr : Nat) (s : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsStringArg [("value", .str s)])) :
    Jvm.runJvm psBaseHooks 10 ParameterizedStringArgument_StringArg_hashCode_prog
      (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.i32 (Jvm.javaStringHashCode s)) := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr)] hp jh).locals
  apply runJvm_eq_of_runJvmRes psBaseHooks_iteZero psBaseHooks_iteNonZero
    (endSt := ⟨3, [.i32 (Jvm.javaStringHashCode s)], locs, jh, hp⟩)
  change Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _
  step_rfl
  change Jvm.runJvmRes psBaseHooks 9 _ ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  step_rfl
  exact runJvmRes_step_inr rfl rfl rfl

theorem stringArg_equals_equiv
    (aAddr bAddr : Nat) (sa sb : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) (hne : aAddr ≠ bAddr)
    (ha : jh.get? aAddr = some (.instance clsStringArg [("value", .str sa)]))
    (hb : jh.get? bAddr = some (.instance clsStringArg [("value", .str sb)])) :
    Jvm.runJvm psBaseHooks 30 ParameterizedStringArgument_StringArg_equals_prog
      (initPsJvmState [(0, .heapRef aAddr), (1, .heapRef bAddr)] hp jh) =
      some (.i32 (if sa == sb then 1 else 0)) := by
  have hne_beq : (aAddr == bAddr) = false := beq_false_of_ne hne
  let locs := (initPsJvmState [(0, .heapRef aAddr), (1, .heapRef bAddr)] hp jh).locals
  let locs2 := setLocal locs 2 (.heapRef bAddr)
  suffices h : ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_StringArg_equals_prog ⟨0, [], locs, jh, hp⟩ =
        some (.i32 (if sa == sb then 1 else 0), endSt) by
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
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 18 _ ⟨16, [.heapRef bAddr, .str sa], locs2, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hb rfl)]
  rw [runJvmRes_step_inl rfl rfl (Jvm.stepInstr_areEqual psBaseHooks rfl rfl)]
  rw [runJvmRes_ifne (b := !(sa == sb)) rfl (by change psBaseHooks.isZero? (.bool (sa == sb)) = _; cases (sa == sb) <;> rfl)]
  cases hs : (sa == sb)
  · simp only [Bool.not_false, ↓reduceIte]
    step_rfl; exact ⟨_, runJvmRes_step_inr rfl rfl rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    step_rfl; exact ⟨_, runJvmRes_step_inr rfl rfl rfl⟩

theorem stringArg_writeSelf_equiv
    (selfAddr encId : Nat) (s descName : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsStringArg [("value", .str s)])) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedStringArgument_StringArg_write_Self_ComposeLife_parameterized_string_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems = .str 0 s :: hp.encodedElems := by
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))] hp jh).locals
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 15 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 11 _
    ⟨4, [.heapRef selfAddr, .i32 0, .ext (.serialDescriptor descName), .ext (.compositeEncoder encId)], locs, jh, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_getfield_exact hobj rfl)]
  step_rfl
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, rfl⟩

theorem stringArg_init_1_equiv
    (seen : UInt32) (s : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hseen : (1 &&& seen) = 1) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsStringArg [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 20 ParameterizedStringArgument_StringArg_init_1_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 seen), (2, .str s), (3, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsStringArg [("value", .str s)]) := by
  intro selfAddr jh0
  have hget0 : jh0.get? selfAddr = some (.instance clsStringArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  let locs := (initPsJvmState [(0, .heapRef selfAddr), (1, .i32 seen), (2, .str s), (3, .null)] hp jh0).locals
  have hput := Jvm.stepInstr_putfield_instance psBaseHooks (pc := 14) (cls := clsStringArg)
    (field := "value") (desc := "Ljava/lang/String;") (v := .str s) (rest := []) (locs := locs) (hp := hp) hget0 (by simp)
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 20 _ ⟨0, [], locs, jh0, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 16 _ ⟨4, [.i32 (1 &&& seen), .i32 1], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_if_icmpeq rfl]
  simp only [hseen, beq_self_eq_true, ↓reduceIte]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 14 _ ⟨11, [.heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_object_init hget0)]
  step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 11 _ ⟨14, [.str s, .heapRef selfAddr], locs, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hput]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, Jvm.jvmHeap_get?_set_self hget0⟩

theorem stringArg_clinit_equiv
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let compAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedStringArgument_StringArg_clinit_prog
        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsStringArg "Companion" = some (.heapRef compAddr) := by
  intro compAddr
  let locs := (initPsJvmState [] hp jh).locals
  let jh1 := (jh.alloc (.instance clsStringArgCompanion [])).2
  have hgetComp : jh1.get? compAddr = some (.instance clsStringArgCompanion []) := Jvm.jvmHeap_get?_alloc_self jh _
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 15 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 12 _ ⟨3, [.null, .heapRef compAddr, .heapRef compAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (step_companion_init (by decide) hgetComp)]
  step_rfl
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, jvmHeap_getStatic_setStatic_same _ _ _ _⟩

end ParameterizedString.KotlinJvmVerification

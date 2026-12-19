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

private theorem u16_toUInt32_and_ffff_f (c : UInt16) : c.toUInt32 &&& 0xFFFF = c.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (c.toUInt32 &&& 0xFFFF).toNat = c.toUInt32.toNat
  rw [UInt32.toNat_and]
  have h1 : c.toUInt32.toNat = c.toNat := by simp
  have h2 : (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 := by decide
  rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt c.toBitVec.isLt

/-! ### `ParameterizedString_jbKt` Factory Functions (6 methods) -/

theorem jbKt_paramStrArg_equiv
    (psAddr : Nat) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedString_jbKt_ParameterizedStringArgument_prog
        (initPsJvmState [(0, .heapRef psAddr)] hp jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsParamStrArg [("value", .heapRef psAddr)]) := by
  intro newAddr
  let locs := (initPsJvmState [(0, .heapRef psAddr)] hp jh).locals
  let jh1 := (jh.alloc (.instance clsParamStrArg [])).2
  have hget1 : jh1.get? newAddr = some (.instance clsParamStrArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  have hinit : Jvm.stepInstr psBaseHooks
      (.invokespecial clsParamStrArg "<init>" "(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;)V")
      ⟨6, [.heapRef psAddr, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ =
      .inl (some ⟨7, [.heapRef newAddr], locs,
        jh1.set newAddr (.instance clsParamStrArg [("value", .heapRef psAddr)]), hp⟩) := by
    change (match jh1.get? newAddr with
      | some (.instance objCls _) =>
        if objCls == clsParamStrArg then
          Sum.inl (some (⟨7, [.heapRef newAddr], locs,
            jh1.set newAddr (.instance clsParamStrArg [("value", .heapRef psAddr)]), hp⟩ : PsState))
        else Sum.inr none
      | _ => Sum.inr none) = _
    rw [hget1]; rfl
  have hget2 := Jvm.jvmHeap_get?_set_self (w := .instance clsParamStrArg [("value", .heapRef psAddr)]) hget1
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 15 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 9 _ ⟨6, [.heapRef psAddr, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hinit]
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hget2 (by decide))]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, hget2⟩

theorem jbKt_stringArg_equiv
    (s : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedString_jbKt_ParameterizedStringArgument_1_prog
        (initPsJvmState [(0, .str s)] hp jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsStringArg [("value", .str s)]) := by
  intro newAddr
  let locs := (initPsJvmState [(0, .str s)] hp jh).locals
  let jh1 := (jh.alloc (.instance clsStringArg [])).2
  have hget1 : jh1.get? newAddr = some (.instance clsStringArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  have hinit : Jvm.stepInstr psBaseHooks (.invokespecial clsStringArg "<init>" "(Ljava/lang/String;)V")
      ⟨6, [.str s, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ =
      .inl (some ⟨7, [.heapRef newAddr], locs,
        jh1.set newAddr (.instance clsStringArg [("value", .str s)]), hp⟩) := by
    change (match jh1.get? newAddr with
      | some (.instance objCls _) =>
        if objCls == clsStringArg then
          Sum.inl (some (⟨7, [.heapRef newAddr], locs,
            jh1.set newAddr (.instance clsStringArg [("value", .str s)]), hp⟩ : PsState))
        else Sum.inr none
      | _ => Sum.inr none) = _
    rw [hget1]; rfl
  have hget2 := Jvm.jvmHeap_get?_set_self (w := .instance clsStringArg [("value", .str s)]) hget1
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 15 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 9 _ ⟨6, [.str s, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hinit]
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hget2 (by decide))]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, hget2⟩

theorem jbKt_intArg_equiv
    (v : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedString_jbKt_ParameterizedStringArgument_2_prog
        (initPsJvmState [(0, .i32 v)] hp jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsIntArg [("value", .i32 v)]) := by
  intro newAddr
  let locs := (initPsJvmState [(0, .i32 v)] hp jh).locals
  let jh1 := (jh.alloc (.instance clsIntArg [])).2
  have hget1 : jh1.get? newAddr = some (.instance clsIntArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  have hinit : Jvm.stepInstr psBaseHooks (.invokespecial clsIntArg "<init>" "(I)V")
      ⟨3, [.i32 v, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ =
      .inl (some ⟨4, [.heapRef newAddr], locs,
        jh1.set newAddr (.instance clsIntArg [("value", .i32 v)]), hp⟩) := by
    change (match jh1.get? newAddr, some v with
      | some (.instance objCls _), some iv =>
        if objCls == clsIntArg then
          Sum.inl (some (⟨4, [.heapRef newAddr], locs,
            jh1.set newAddr (.instance clsIntArg [("value", .i32 iv)]), hp⟩ : PsState))
        else Sum.inr none
      | _, _ => Sum.inr none) = _
    rw [hget1]; rfl
  have hget2 := Jvm.jvmHeap_get?_set_self (w := .instance clsIntArg [("value", .i32 v)]) hget1
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 7 _ ⟨3, [.i32 v, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hinit]
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hget2 (by decide))]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, hget2⟩

theorem jbKt_charArg_equiv
    (c : UInt16) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedString_jbKt_ParameterizedStringArgument_3_prog
        (initPsJvmState [(0, .i32 c.toUInt32)] hp jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsCharArg [("value", .i32 c.toUInt32)]) := by
  intro newAddr
  let locs := (initPsJvmState [(0, .i32 c.toUInt32)] hp jh).locals
  let jh1 := (jh.alloc (.instance clsCharArg [])).2
  have hget1 : jh1.get? newAddr = some (.instance clsCharArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  have hinit : Jvm.stepInstr psBaseHooks (.invokespecial clsCharArg "<init>" "(C)V")
      ⟨3, [.i32 c.toUInt32, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ =
      .inl (some ⟨4, [.heapRef newAddr], locs,
        jh1.set newAddr (.instance clsCharArg [("value", .i32 c.toUInt32)]), hp⟩) := by
    change (match jh1.get? newAddr, some c.toUInt32 with
      | some (.instance objCls _), some cv =>
        if objCls == clsCharArg then
          Sum.inl (some (⟨4, [.heapRef newAddr], locs,
            jh1.set newAddr (.instance clsCharArg [("value", .i32 (cv &&& 0xFFFF))]), hp⟩ : PsState))
        else Sum.inr none
      | _, _ => Sum.inr none) = _
    rw [hget1]; dsimp only; rw [u16_toUInt32_and_ffff_f]; rfl
  have hget2 := Jvm.jvmHeap_get?_set_self (w := .instance clsCharArg [("value", .i32 c.toUInt32)]) hget1
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 7 _ ⟨3, [.i32 c.toUInt32, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hinit]
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hget2 (by decide))]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, hget2⟩

theorem jbKt_floatArg_equiv
    (v : Float32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedString_jbKt_ParameterizedStringArgument_4_prog
        (initPsJvmState [(0, .f32 v)] hp jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsFloatArg [("value", .f32 v)]) := by
  intro newAddr
  let locs := (initPsJvmState [(0, .f32 v)] hp jh).locals
  let jh1 := (jh.alloc (.instance clsFloatArg [])).2
  have hget1 : jh1.get? newAddr = some (.instance clsFloatArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  have hinit : Jvm.stepInstr psBaseHooks (.invokespecial clsFloatArg "<init>" "(F)V")
      ⟨3, [.f32 v, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ =
      .inl (some ⟨4, [.heapRef newAddr], locs,
        jh1.set newAddr (.instance clsFloatArg [("value", .f32 v)]), hp⟩) := by
    change (match jh1.get? newAddr, some v with
      | some (.instance objCls _), some fv =>
        if objCls == clsFloatArg then
          Sum.inl (some (⟨4, [.heapRef newAddr], locs,
            jh1.set newAddr (.instance clsFloatArg [("value", .f32 fv)]), hp⟩ : PsState))
        else Sum.inr none
      | _, _ => Sum.inr none) = _
    rw [hget1]; rfl
  have hget2 := Jvm.jvmHeap_get?_set_self (w := .instance clsFloatArg [("value", .f32 v)]) hget1
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 7 _ ⟨3, [.f32 v, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hinit]
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hget2 (by decide))]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, hget2⟩

theorem jbKt_doubleArg_equiv
    (v : Float) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedString_jbKt_ParameterizedStringArgument_5_prog
        (initPsJvmState [(0, .f64 v)] hp jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance clsDoubleArg [("value", .f64 v)]) := by
  intro newAddr
  let locs := (initPsJvmState [(0, .f64 v)] hp jh).locals
  let jh1 := (jh.alloc (.instance clsDoubleArg [])).2
  have hget1 : jh1.get? newAddr = some (.instance clsDoubleArg []) := Jvm.jvmHeap_get?_alloc_self jh _
  have hinit : Jvm.stepInstr psBaseHooks (.invokespecial clsDoubleArg "<init>" "(D)V")
      ⟨3, [.f64 v, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ =
      .inl (some ⟨4, [.heapRef newAddr], locs,
        jh1.set newAddr (.instance clsDoubleArg [("value", .f64 v)]), hp⟩) := by
    change (match jh1.get? newAddr, some v with
      | some (.instance objCls _), some dv =>
        if objCls == clsDoubleArg then
          Sum.inl (some (⟨4, [.heapRef newAddr], locs,
            jh1.set newAddr (.instance clsDoubleArg [("value", .f64 dv)]), hp⟩ : PsState))
        else Sum.inr none
      | _, _ => Sum.inr none) = _
    rw [hget1]; rfl
  have hget2 := Jvm.jvmHeap_get?_set_self (w := .instance clsDoubleArg [("value", .f64 v)]) hget1
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 10 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 7 _ ⟨3, [.f64 v, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl rfl rfl hinit]
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hget2 (by decide))]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, hget2⟩

/-! ### `ParameterizedString_jbNonAndroidKt` Factory Function (1 method) -/

theorem jbNonAndroidKt_parameterizedString_equiv
    (valStr elemCls : String) (arrAddr : Nat) (elems : Array PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (harr : jh.get? arrAddr = some (.objArray elemCls elems)) :
    let newAddr := jh.objects.size
    let listAddr := jh.objects.size + 1
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 20 ParameterizedString_jbNonAndroidKt_ParameterizedString_prog
        (initPsJvmState [(0, .str valStr), (1, .heapRef arrAddr)] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance clsBasicString [("args", .heapRef listAddr), ("value", .str valStr)]) ∧
      endSt.jvmHeap.get? listAddr =
        some (.instance "java/util/List" [("arr", .heapRef arrAddr)]) := by
  intro newAddr listAddr
  let locs := (initPsJvmState [(0, .str valStr), (1, .heapRef arrAddr)] hp jh).locals
  let jh1 := (jh.alloc (.instance clsBasicString [])).2
  have hltArr : arrAddr < jh.objects.size := Jvm.jvmHeap_get?_some_lt harr
  have harr1 : jh1.get? arrAddr = some (.objArray elemCls elems) := by
    rw [Jvm.jvmHeap_get?_alloc_old jh _ hltArr, harr]
  have hget1 : jh1.get? newAddr = some (.instance clsBasicString []) := Jvm.jvmHeap_get?_alloc_self jh _
  have hsz1 : jh1.objects.size = listAddr := by simp [jh1, Jvm.JvmHeap.alloc, listAddr]
  let jh2 := (jh1.alloc (.instance "java/util/List" [("arr", .heapRef arrAddr)])).2
  have hget2_bs : jh2.get? newAddr = some (.instance clsBasicString []) := by
    rw [Jvm.jvmHeap_get?_alloc_old jh1 _ (by omega), hget1]
  have hget2_list : jh2.get? listAddr = some (.instance "java/util/List" [("arr", .heapRef arrAddr)]) := by
    rw [← hsz1]; exact Jvm.jvmHeap_get?_alloc_self jh1 _
  have htoList : Jvm.stepInstr psBaseHooks
      (.invokestatic "kotlin/collections/ArraysKt" "toList" "([Ljava/lang/Object;)Ljava/util/List;")
      ⟨10, [.heapRef arrAddr, .str valStr, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ =
      .inl (some ⟨11, [.heapRef listAddr, .str valStr, .heapRef newAddr, .heapRef newAddr], locs, jh2, hp⟩) := by
    change (match jh1.get? arrAddr with
      | some (.objArray _ _) =>
        let (la, h') := jh1.alloc (.instance "java/util/List" [("arr", .heapRef arrAddr)])
        Sum.inl (some (⟨11, [.heapRef la, .str valStr, .heapRef newAddr, .heapRef newAddr], locs, h', hp⟩ : PsState))
      | _ => Sum.inr none) = _
    rw [harr1]; simp only [Jvm.JvmHeap.alloc, hsz1]; rfl
  have hinit : Jvm.stepInstr psBaseHooks
      (.invokespecial clsBasicString "<init>" "(Ljava/lang/String;Ljava/util/List;)V")
      ⟨11, [.heapRef listAddr, .str valStr, .heapRef newAddr, .heapRef newAddr], locs, jh2, hp⟩ =
      .inl (some ⟨12, [.heapRef newAddr], locs,
        jh2.set newAddr (.instance clsBasicString [("args", .heapRef listAddr), ("value", .str valStr)]), hp⟩) := by
    change (match jh2.get? newAddr with
      | some (.instance objCls _) =>
        if objCls == clsBasicString then
          Sum.inl (some (⟨12, [.heapRef newAddr], locs,
            jh2.set newAddr (.instance clsBasicString [("args", .heapRef listAddr), ("value", .str valStr)]), hp⟩ : PsState))
        else Sum.inr none
      | _ => Sum.inr none) = _
    rw [hget2_bs]; rfl
  let jh3 := jh2.set newAddr (.instance clsBasicString [("args", .heapRef listAddr), ("value", .str valStr)])
  have hget3_bs : jh3.get? newAddr =
      some (.instance clsBasicString [("args", .heapRef listAddr), ("value", .str valStr)]) :=
    Jvm.jvmHeap_get?_set_self hget2_bs
  have hget3_list : jh3.get? listAddr = some (.instance "java/util/List" [("arr", .heapRef arrAddr)]) := by
    rw [Jvm.jvmHeap_get?_set_ne jh2 _ (by omega), hget2_list]
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 20 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 10 _
    ⟨10, [.heapRef arrAddr, .str valStr, .heapRef newAddr, .heapRef newAddr], locs, jh1, hp⟩ = _ ∧ _ ∧ _
  rw [runJvmRes_step_inl rfl rfl htoList]
  rw [runJvmRes_step_inl rfl rfl hinit]
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hget3_bs (by decide))]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, hget3_bs, hget3_list⟩

end ParameterizedString.KotlinJvmVerification

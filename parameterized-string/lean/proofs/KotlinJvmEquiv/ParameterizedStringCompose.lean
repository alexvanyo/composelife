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

import proofs.KotlinJvmEquiv.ParameterizedStringResolve

namespace ParameterizedString.KotlinJvmVerification

open ParameterizedString.JvmVerification
open ParameterizedString.KotlinJvmBytecode
open ParameterizedString.Model

set_option maxRecDepth 4000

local macro "step_rfl" : tactic => `(tactic| rw [runJvmRes_step_inl rfl rfl rfl])

/-! ### `ParameterizedString_desktopKt` `@Composable` Functions (2 methods) -/

theorem parameterizedStringResource_equiv
    (d subFuel psAddr composerId : Nat) (changed : UInt32) (ps : ParameterizedStringModel)
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdepth : psDepth ps ≤ d)
    (hsubFuel : getPsFrameFuel (psMaxArgsLen ps) ≤ subFuel)
    (hrep : RepresentsPs jh psAddr ps) :
    ∃ endSt,
      Jvm.runJvmRes (psHooks subFuel (d + 1)) 60
        ParameterizedString_desktopKt_parameterizedStringResource_prog
        (initPsJvmState [(0, .heapRef psAddr), (1, .ext (.composer composerId)), (2, .i32 changed)] hp jh) =
        some (.str (parameterizedStringResourceModel hp.formatFn hp.currentLocaleTag ps), endSt) ∧
      endSt.heap = hp ∧
      HeapExtends jh endSt.jvmHeap := by
  let locs := (initPsJvmState [(0, .heapRef psAddr), (1, .ext (.composer composerId)), (2, .i32 changed)] hp jh).locals
  rcases getParameterizedString_equiv d subFuel ps psAddr subFuel hp.currentLocaleTag hp jh hdepth hsubFuel hsubFuel hrep with
    ⟨recEnd, hrecRun, hrecHp, hrecExt⟩
  let locs22 := setLocal (setLocal (setLocal (setLocal locs 4 (.ext .localLocale))
    5 (.ext (.composer composerId))) 6 (.i32 0)) 7 (.i32 0)
  let locsMid := setLocal locs22 8 (.ext (.composeLocale hp.currentLocaleTag))
  have h14_22 : ∀ (f : Nat),
      Jvm.runJvmRes (psHooks subFuel (d + 1)) (f + 8)
        ParameterizedString_desktopKt_parameterizedStringResource_prog ⟨14, [], locs, jh, hp⟩ =
      Jvm.runJvmRes (psHooks subFuel (d + 1)) f
        ParameterizedString_desktopKt_parameterizedStringResource_prog ⟨22, [], locs22, jh, hp⟩ := by
    intro f
    step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; rfl
  have h22_35 : ∀ (f : Nat),
      Jvm.runJvmRes (psHooks subFuel (d + 1)) (f + 13)
        ParameterizedString_desktopKt_parameterizedStringResource_prog ⟨22, [], locs22, jh, hp⟩ =
      Jvm.runJvmRes (psHooks subFuel (d + 1)) f
        ParameterizedString_desktopKt_parameterizedStringResource_prog
        ⟨35, [.heapRef psAddr, .ext (.composeLocale hp.currentLocaleTag)], locsMid, jh, hp⟩ := by
    intro f
    step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
    change Jvm.runJvmRes (psHooks subFuel (d + 1)) (f + 5) _ ⟨30, [], locsMid, jh, hp⟩ = _
    step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; rfl
  have finish14 : ∀ (f : Nat),
      ∃ endSt,
        Jvm.runJvmRes (psHooks subFuel (d + 1)) (f + 32)
          ParameterizedString_desktopKt_parameterizedStringResource_prog
          ⟨14, [], locs, jh, hp⟩ =
          some (.str (parameterizedStringResourceModel hp.formatFn hp.currentLocaleTag ps), endSt) ∧
        endSt.heap = hp ∧
        HeapExtends jh endSt.jvmHeap := by
    intro f
    rw [h14_22 (f + 24), h22_35 (f + 11)]
    rw [runJvmRes_step_inl rfl rfl (psHooks_step_rec_getPs hrecRun)]
    rw [hrecHp]
    step_rfl; step_rfl
    rw [runJvmRes_ifeq (b := !hp.traceInProgress) rfl (by cases hp.traceInProgress <;> rfl)]
    cases ht : hp.traceInProgress
    · simp only [Bool.not_false, ↓reduceIte]
      step_rfl; step_rfl; step_rfl
      exact ⟨_, runJvmRes_step_inr rfl rfl rfl, rfl, hrecExt⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      step_rfl; step_rfl; step_rfl; step_rfl
      exact ⟨_, runJvmRes_step_inr rfl rfl rfl, rfl, hrecExt⟩
  change ∃ endSt, Jvm.runJvmRes (psHooks subFuel (d + 1)) 60 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
  rw [runJvmRes_ifeq (b := !hp.traceInProgress) rfl (by cases hp.traceInProgress <;> rfl)]
  cases ht : hp.traceInProgress
  · simp only [Bool.not_false, ↓reduceIte]
    exact finish14 19
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
    exact finish14 14

/-- Shared bounded step lemma for `parameterizedStringResolver` PC 11..50 (39 steps, chunked to avoid term blowup). -/
private theorem resolver_step_11_to_50
    (composerId f : Nat) (changed : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    let locs := (initPsJvmState [(0, .ext (.composer composerId)), (1, .i32 changed)] hp jh).locals
    let locsA := setLocal (setLocal (setLocal (setLocal locs 3 (.ext .localLocale))
      4 (.ext (.composer composerId))) 5 (.i32 0)) 6 (.i32 0)
    let locsB := setLocal locsA 7 (.ext (.composeLocale hp.currentLocaleTag))
    let locsC := setLocal locsB 2 (.ext (.composeLocale hp.currentLocaleTag))
    let locsD := setLocal (setLocal locsC 5 (.ext (.composer composerId)))
      6 (Jvm.JvmVal.bool hp.localeChanged)
    let locsE := setLocal (setLocal (setLocal locsD 7 (.i32 0)) 8 hp.rememberedVal) 9 (.i32 0)
    Jvm.runJvmRes psBaseHooks (f + 39) ParameterizedString_desktopKt_parameterizedStringResolver_prog
      ⟨11, [], locs, jh, hp⟩ =
    Jvm.runJvmRes psBaseHooks f ParameterizedString_desktopKt_parameterizedStringResolver_prog
      ⟨50, [Jvm.JvmVal.bool hp.localeChanged], locsE, jh, hp⟩ := by
  intro locs locsA locsB locsC locsD locsE
  have h1 : Jvm.runJvmRes psBaseHooks (f + 39) ParameterizedString_desktopKt_parameterizedStringResolver_prog
      ⟨11, [], locs, jh, hp⟩ =
      Jvm.runJvmRes psBaseHooks (f + 31) ParameterizedString_desktopKt_parameterizedStringResolver_prog
        ⟨19, [], locsA, jh, hp⟩ := by
    step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; rfl
  have h2 : Jvm.runJvmRes psBaseHooks (f + 31) ParameterizedString_desktopKt_parameterizedStringResolver_prog
      ⟨19, [], locsA, jh, hp⟩ =
      Jvm.runJvmRes psBaseHooks (f + 23) ParameterizedString_desktopKt_parameterizedStringResolver_prog
        ⟨27, [], locsB, jh, hp⟩ := by
    step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
  have h3 : Jvm.runJvmRes psBaseHooks (f + 23) ParameterizedString_desktopKt_parameterizedStringResolver_prog
      ⟨27, [], locsB, jh, hp⟩ =
      Jvm.runJvmRes psBaseHooks (f + 18) ParameterizedString_desktopKt_parameterizedStringResolver_prog
        ⟨32, [], locsC, jh, hp⟩ := by
    step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; rfl
  have h4 : Jvm.runJvmRes psBaseHooks (f + 18) ParameterizedString_desktopKt_parameterizedStringResolver_prog
      ⟨32, [], locsC, jh, hp⟩ =
      Jvm.runJvmRes psBaseHooks (f + 8) ParameterizedString_desktopKt_parameterizedStringResolver_prog
        ⟨42, [], locsD, jh, hp⟩ := by
    step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; rfl
  have h5 : Jvm.runJvmRes psBaseHooks (f + 8) ParameterizedString_desktopKt_parameterizedStringResolver_prog
      ⟨42, [], locsD, jh, hp⟩ =
      Jvm.runJvmRes psBaseHooks f ParameterizedString_desktopKt_parameterizedStringResolver_prog
        ⟨50, [Jvm.JvmVal.bool hp.localeChanged], locsE, jh, hp⟩ := by
    step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; rfl
  rw [h1, h2, h3, h4, h5]

private theorem resolver_finish_66
    {composerId f : Nat} {retTag : String} {locs' : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (h0 : locs' 0 = .ext (.composer composerId)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks (f + 20) ParameterizedString_desktopKt_parameterizedStringResolver_prog
        ⟨66, [.ext (.resolverLambda retTag)], locs', jh, hp⟩ =
        some (.ext (.resolverLambda retTag), endSt) ∧
      endSt.heap = hp := by
  let locs72 := setLocal locs' 4 (.ext (.resolverLambda retTag))
  let locs74 := setLocal locs72 3 (.ext (.resolverLambda retTag))
  have h0_72 : locs72 0 = .ext (.composer composerId) := by simp [locs72, setLocal, h0]
  have h0_74 : locs74 0 = .ext (.composer composerId) := by simp [locs74, setLocal, h0_72]
  have h66_74 : Jvm.runJvmRes psBaseHooks (f + 20) ParameterizedString_desktopKt_parameterizedStringResolver_prog
      ⟨66, [.ext (.resolverLambda retTag)], locs', jh, hp⟩ =
      Jvm.runJvmRes psBaseHooks (f + 12) ParameterizedString_desktopKt_parameterizedStringResolver_prog
        ⟨74, [], locs74, jh, hp⟩ := by
    step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
    change Jvm.runJvmRes psBaseHooks (f + 15) _ ⟨71, [locs72 0], locs72, jh, hp⟩ = _
    rw [h0_72]
    step_rfl; step_rfl; step_rfl; rfl
  rw [h66_74]
  step_rfl
  rw [runJvmRes_ifeq (b := !hp.traceInProgress) rfl (by cases hp.traceInProgress <;> rfl)]
  cases ht : hp.traceInProgress
  · simp only [Bool.not_false, ↓reduceIte]
    step_rfl; dsimp only; rw [h0_74]
    step_rfl; step_rfl
    exact ⟨_, runJvmRes_step_inr rfl rfl rfl, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    step_rfl; step_rfl; dsimp only; rw [h0_74]
    step_rfl; step_rfl
    exact ⟨_, runJvmRes_step_inr rfl rfl rfl, rfl⟩

theorem parameterizedStringResolver_cacheMiss_equiv
    (composerId : Nat) (changed : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hclean : HasPsCleanStatics jh)
    (hmiss : hp.localeChanged = true ∨ hp.rememberedVal = .ext .composerEmpty) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 90 ParameterizedString_desktopKt_parameterizedStringResolver_prog
        (initPsJvmState [(0, .ext (.composer composerId)), (1, .i32 changed)] hp jh) =
        some (.ext (.resolverLambda hp.currentLocaleTag), endSt) ∧
      endSt.heap.updatedRememberedVal = some (.ext (.resolverLambda hp.currentLocaleTag)) := by
  let locs := (initPsJvmState [(0, .ext (.composer composerId)), (1, .i32 changed)] hp jh).locals
  let hpUpd := { hp with updatedRememberedVal := some (.ext (.resolverLambda hp.currentLocaleTag)) }
  have hcomp : jh.getStatic? "androidx/compose/runtime/Composer" "Companion" = none := hclean.2.1
  have from55 : ∀ (f : Nat) (locs' : Nat → PsVal),
      locs' 0 = .ext (.composer composerId) →
      locs' 2 = .ext (.composeLocale hp.currentLocaleTag) →
      locs' 5 = .ext (.composer composerId) →
      ∃ endSt,
        Jvm.runJvmRes psBaseHooks (f + 32) ParameterizedString_desktopKt_parameterizedStringResolver_prog
          ⟨55, [], locs', jh, hp⟩ =
          some (.ext (.resolverLambda hp.currentLocaleTag), endSt) ∧
        endSt.heap.updatedRememberedVal = some (.ext (.resolverLambda hp.currentLocaleTag)) := by
    intro f locs' h0 h2 h5
    let locs60 := setLocal (setLocal locs' 10 (.i32 0)) 11 (.ext (.resolverLambda hp.currentLocaleTag))
    have h2' : setLocal locs' 10 (.i32 0) 2 = .ext (.composeLocale hp.currentLocaleTag) := by
      simp [setLocal, h2]
    have h5' : locs60 5 = .ext (.composer composerId) := by simp [locs60, setLocal, h5]
    have h0' : locs60 0 = .ext (.composer composerId) := by simp [locs60, setLocal, h0]
    step_rfl; step_rfl; step_rfl; dsimp only; rw [h2']
    step_rfl; step_rfl; step_rfl
    change ∃ endSt, Jvm.runJvmRes psBaseHooks (f + 26) _ ⟨61, [locs60 5], locs60, jh, hp⟩ = _ ∧ _
    rw [h5']
    step_rfl; step_rfl; step_rfl
    rw [runJvmRes_goto rfl]
    rcases resolver_finish_66 (f := f + 2) (hp := hpUpd) h0' with ⟨endSt, hrun, hhp⟩
    exact ⟨endSt, hrun, by rw [hhp]⟩
  have from11 : ∀ (f : Nat),
      ∃ endSt,
        Jvm.runJvmRes psBaseHooks (f + 78) ParameterizedString_desktopKt_parameterizedStringResolver_prog
          ⟨11, [], locs, jh, hp⟩ =
          some (.ext (.resolverLambda hp.currentLocaleTag), endSt) ∧
        endSt.heap.updatedRememberedVal = some (.ext (.resolverLambda hp.currentLocaleTag)) := by
    intro f
    rw [resolver_step_11_to_50 composerId (f + 39) changed hp jh]
    rw [runJvmRes_ifne (b := !hp.localeChanged) rfl (by cases hp.localeChanged <;> rfl)]
    cases hch : hp.localeChanged
    · rcases hmiss with hc | hrem
      · rw [hch] at hc; cases hc
      · simp only [Bool.not_false, ↓reduceIte]
        step_rfl
        change ∃ endSt, Jvm.runJvmRes psBaseHooks (f + 37) _ ⟨52, [hp.rememberedVal], _, jh, hp⟩ = _ ∧ _
        rw [hrem]
        rw [runJvmRes_step_inl rfl rfl (step_getstatic_resolve hcomp rfl)]
        step_rfl
        rw [runJvmRes_if_acmpne (eqb := true) rfl (by rfl)]
        simp only [↓reduceIte]
        exact from55 (f + 2) _ (by rfl) (by rfl) (by rfl)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact from55 (f + 6) _ (by rfl) (by rfl) (by rfl)
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 90 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
  rw [runJvmRes_ifeq (b := !hp.traceInProgress) rfl (by cases hp.traceInProgress <;> rfl)]
  cases ht : hp.traceInProgress
  · simp only [Bool.not_false, ↓reduceIte]
    exact from11 6
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
    exact from11 1

theorem parameterizedStringResolver_cacheHit_equiv
    (composerId : Nat) (changed : UInt32) (cachedTag : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hclean : HasPsCleanStatics jh)
    (hunchanged : hp.localeChanged = false)
    (hcached : hp.rememberedVal = .ext (.resolverLambda cachedTag)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 90 ParameterizedString_desktopKt_parameterizedStringResolver_prog
        (initPsJvmState [(0, .ext (.composer composerId)), (1, .i32 changed)] hp jh) =
        some (.ext (.resolverLambda cachedTag), endSt) ∧
      endSt.heap.updatedRememberedVal = hp.updatedRememberedVal := by
  let locs := (initPsJvmState [(0, .ext (.composer composerId)), (1, .i32 changed)] hp jh).locals
  have hcomp : jh.getStatic? "androidx/compose/runtime/Composer" "Companion" = none := hclean.2.1
  have from11 : ∀ (f : Nat),
      ∃ endSt,
        Jvm.runJvmRes psBaseHooks (f + 78) ParameterizedString_desktopKt_parameterizedStringResolver_prog
          ⟨11, [], locs, jh, hp⟩ =
          some (.ext (.resolverLambda cachedTag), endSt) ∧
        endSt.heap.updatedRememberedVal = hp.updatedRememberedVal := by
    intro f
    rw [resolver_step_11_to_50 composerId (f + 39) changed hp jh]
    rw [runJvmRes_ifne (b := true) rfl (by simp [hunchanged]; rfl)]
    simp only [↓reduceIte]
    step_rfl
    change ∃ endSt, Jvm.runJvmRes psBaseHooks (f + 37) _ ⟨52, [hp.rememberedVal], _, jh, hp⟩ = _ ∧ _
    rw [hcached]
    rw [runJvmRes_step_inl rfl rfl (step_getstatic_resolve hcomp rfl)]
    step_rfl
    rw [runJvmRes_if_acmpne (eqb := false) rfl (by rfl)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    step_rfl
    change ∃ endSt, Jvm.runJvmRes psBaseHooks (f + 33) _ ⟨66, [.ext (.resolverLambda cachedTag)], _, jh, hp⟩ = _ ∧ _
    refine (let ⟨endSt, hrun, hhp⟩ := @resolver_finish_66 composerId (f + 13) cachedTag _ jh hp rfl;
      ⟨endSt, hrun, by rw [hhp]⟩)
  change ∃ endSt, Jvm.runJvmRes psBaseHooks 90 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
  rw [runJvmRes_ifeq (b := !hp.traceInProgress) rfl (by cases hp.traceInProgress <;> rfl)]
  cases ht : hp.traceInProgress
  · simp only [Bool.not_false, ↓reduceIte]
    exact from11 6
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
    exact from11 1

end ParameterizedString.KotlinJvmVerification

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
import JvmSemantics
import KotlinJvmBytecode
import ComposeLife.Preferences.Contract
import models.PreferencesModel
import theorems.PreferencesModelTheorems

namespace Preferences.KotlinJvmVerification

open Preferences.JvmVerification
open Preferences.KotlinJvmBytecode
open Preferences.Model

set_option maxRecDepth 16000

def prefResolveProg (key : String) : Option (List JvmInstr) :=
  match key.utf8ByteSize with
  | 138 =>
    if key == "com/alexvanyo/composelife/preferences/UUIDExtensionsKt.toProto:(Lkotlin/uuid/Uuid;)Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;"
    then some UUIDExtensionsKt_toProto_prog else none
  | 141 =>
    if key == "com/alexvanyo/composelife/preferences/UUIDExtensionsKt.toResolved:(Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;)Lkotlin/uuid/Uuid;"
    then some UUIDExtensionsKt_toResolved_prog else none
  | 151 =>
    if key == "com/alexvanyo/composelife/preferences/PreferencesProtoTransform.updateQuickAccessSetting:(ZLcom/alexvanyo/composelife/preferences/QuickAccessSetting;)V"
    then some PreferencesProtoTransform_updateQuickAccessSetting_prog else none
  | 172 =>
    if key == "com/alexvanyo/composelife/preferences/ToolConfigKt.toProto:(Lcom/alexvanyo/composelife/preferences/ToolConfig;)Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;"
    then some ToolConfigKt_toProto_prog else none
  | 173 =>
    if key == "com/alexvanyo/composelife/preferences/DateTimePeriodExtensionsKt.toProto:(Lkotlinx/datetime/DateTimePeriod;)Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;"
    then some DateTimePeriodExtensionsKt_toProto_prog else none
  | 176 =>
    if key == "com/alexvanyo/composelife/preferences/DateTimePeriodExtensionsKt.toResolved:(Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;)Lkotlinx/datetime/DateTimePeriod;"
    then some DateTimePeriodExtensionsKt_toResolved_prog else none
  | 195 =>
    if key == "com/alexvanyo/composelife/preferences/CurrentShapeKt.toProto:(Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle;)Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;"
    then some CurrentShapeKt_toProto_prog else none
  | 198 =>
    if key == "com/alexvanyo/composelife/preferences/CurrentShapeKt.toResolved:(Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;)Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle;"
    then some CurrentShapeKt_toResolved_prog else none
  | 217 =>
    if key == "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.getRoundRectangleSessionValue:(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;"
    then some DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog else none
  | 224 =>
    if key == "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.access$getRoundRectangleSessionValue:(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;"
    then some DefaultComposeLifePreferencesKt_access_getRoundRectangleSessionValue_prog else none
  | 225 =>
    if key == "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.getCellStatePruningPeriodSessionValue:(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;"
    then some DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog else none
  | 232 =>
    if key == "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.access$getCellStatePruningPeriodSessionValue:(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;"
    then some DefaultComposeLifePreferencesKt_access_getCellStatePruningPeriodSessionValue_prog else none
  | 233 =>
    if key == "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.toLoadedComposeLifePreferences:(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;"
    then some DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog else none
  | 240 =>
    if key == "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.access$toLoadedComposeLifePreferences:(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;"
    then some DefaultComposeLifePreferencesKt_access_toLoadedComposeLifePreferences_prog else none
  | 242 =>
    if key == "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.getPatternCollectionsSynchronizationPeriodSessionValue:(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;"
    then some DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog else none
  | 249 =>
    if key == "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.access$getPatternCollectionsSynchronizationPeriodSessionValue:(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;"
    then some DefaultComposeLifePreferencesKt_access_getPatternCollectionsSynchronizationPeriodSessionValue_prog else none
  | _ => none

def prefHooks : Jvm.JvmHooks PrefExt Unit := mkPrefHooks prefResolveProg 120
def prefHooks2 : Jvm.JvmHooks PrefExt Unit := mkPrefHooks2 prefResolveProg 120
def prefHooks3 : Jvm.JvmHooks PrefExt Unit := mkPrefHooks3 prefResolveProg 120

/-! ### Fast stepping helpers (zero `simp [Jvm.stepInstr]`) -/

private theorem runJvmRes_step_invokevirtual (hooks : Jvm.JvmHooks PrefExt Unit)
    (fuel : Nat) (prog : List JvmInstr) (st st' : PState) (cls method desc : String)
    (hinstr : prog[st.pc]? = some (.invokevirtual cls method desc))
    (hstep : Jvm.stepInstr hooks (.invokevirtual cls method desc) st = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes, hinstr]
  dsimp only
  rw [hstep]

theorem runJvmRes_step_invokestatic (hooks : Jvm.JvmHooks PrefExt Unit)
    (fuel : Nat) (prog : List JvmInstr) (st st' : PState) (cls method desc : String)
    (hinstr : prog[st.pc]? = some (.invokestatic cls method desc))
    (hstep : Jvm.stepInstr hooks (.invokestatic cls method desc) st = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes, hinstr]
  dsimp only
  rw [hstep]

private theorem runJvmRes_step_periodParse (fuel : Nat) (prog : List JvmInstr) (st : PState)
    (s : String) (rest : List PVal) (hValid : isCanonicalIsoPeriod s = true)
    (hinstr : prog[st.pc]? =
      some (.invokevirtual "kotlinx/datetime/DateTimePeriod$Companion" "parse"
        "(Ljava/lang/String;)Lkotlinx/datetime/DateTimePeriod;"))
    (hstack : st.stack = .str s :: .ext .periodCompanion :: rest) :
    Jvm.runJvmRes prefBaseHooks (fuel + 1) prog st =
    Jvm.runJvmRes prefBaseHooks fuel prog { st with pc := st.pc + 1, stack := .ext (.period s) :: rest } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack
  subst hstack
  refine runJvmRes_step_invokevirtual prefBaseHooks fuel prog _ _ _ _ _ hinstr ?_
  change (match parseIsoPeriod? s with
    | some canon => Sum.inl (some (⟨pc + 1, .ext (.period canon) :: rest, locs, jh, hp⟩ : PState))
    | none => Sum.inr none) = _
  rw [parseIsoPeriod?_of_isCanonicalIsoPeriod s hValid]

private theorem runJvmRes_step_uuidParse (fuel : Nat) (prog : List JvmInstr) (st : PState)
    (s : String) (rest : List PVal) (hValid : isCanonicalUuid s = true)
    (hinstr : prog[st.pc]? =
      some (.invokevirtual "kotlin/uuid/Uuid$Companion" "parse" "(Ljava/lang/String;)Lkotlin/uuid/Uuid;"))
    (hstack : st.stack = .str s :: .ext .uuidCompanion :: rest) :
    Jvm.runJvmRes prefBaseHooks (fuel + 1) prog st =
    Jvm.runJvmRes prefBaseHooks fuel prog { st with pc := st.pc + 1, stack := .ext (.uuid s) :: rest } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack
  subst hstack
  refine runJvmRes_step_invokevirtual prefBaseHooks fuel prog _ _ _ _ _ hinstr ?_
  change (match parseUuid? s with
    | some canon => Sum.inl (some (⟨pc + 1, .ext (.uuid canon) :: rest, locs, jh, hp⟩ : PState))
    | none => Sum.inr none) = _
  rw [parseUuid?_of_isCanonicalUuid s hValid]

private theorem runJvmRes_step_areEqual_ext (hooks : Jvm.JvmHooks PrefExt Unit)
    (hbeq : hooks.beqExt = prefBeqExt)
    (fuel : Nat) (prog : List JvmInstr) (st : PState) (e1 e2 : PrefExt) (rest : List PVal)
    (hinstr : prog[st.pc]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z"))
    (hstack : st.stack = .ext e2 :: .ext e1 :: rest)
    (hm1 : prefBeqExt e1 e1 = true := by simp [prefBeqExt])
    (hm2 : prefBeqExt e2 e2 = true := by simp [prefBeqExt]) :
    Jvm.runJvmRes hooks (fuel + 1) prog st =
    Jvm.runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := .bool (prefBeqExt e1 e2) :: rest } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack
  subst hstack
  have h1 : (Jvm.JvmVal.ext e1).equalsModeled jh (fun e => hooks.beqExt e e) = true := by
    rw [hbeq]; exact hm1
  have h2 : (Jvm.JvmVal.ext e2).equalsModeled jh (fun e => hooks.beqExt e e) = true := by
    rw [hbeq]; exact hm2
  have hStep := Jvm.stepInstr_areEqual hooks (pc := pc) (a := .ext e1) (b := .ext e2)
    (stkRest := rest) (locs := locs) (jh := jh) (hp := hp) h1 h2
  rw [Jvm.runJvmRes, hinstr]
  dsimp only
  rw [hStep]
  simp only [Jvm.JvmVal.beqVal, hbeq]

private theorem runJvmRes_dateTimePeriod_toResolved_some (fuel : Nat) (hf : 25 ≤ fuel)
    (s : String) (hValid : isCanonicalIsoPeriod s = true) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.statics = [] ∨ jh.statics = prefWhenMappingsHeap.statics := by exact .inl rfl) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks fuel DateTimePeriodExtensionsKt_toResolved_prog
        (initPrefJvmState [(0, .ext (.periodProto s))] jh) =
      some (.ext (.period s), endSt) ∧ endSt.jvmHeap = jh := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rcases jh with ⟨objs, statics⟩
  simp only at hstat
  rcases hstat with rfl | rfl
  · let st0 := initPrefJvmState [(0, .ext (.periodProto s))] ⟨objs, []⟩
    have h0 : Jvm.runJvmRes prefBaseHooks (k + 25) DateTimePeriodExtensionsKt_toResolved_prog st0 =
        Jvm.runJvmRes prefBaseHooks (k + 10) DateTimePeriodExtensionsKt_toResolved_prog
          { st0 with
            pc := 15
            locals := setLocal (setLocal (setLocal (setLocal st0.locals
              1 (.str s)) 2 (.ext .periodCompanion)) 3 (.str s)) 4 (.i32 0)
            stack := [.str s, .ext .periodCompanion] } := rfl
    rw [h0, runJvmRes_step_periodParse (k + 9) _ _ s [] hValid rfl rfl]
    exact ⟨_, rfl, rfl⟩
  · let st0 := initPrefJvmState [(0, .ext (.periodProto s))] ⟨objs, prefWhenMappingsHeap.statics⟩
    have h0 : Jvm.runJvmRes prefBaseHooks (k + 25) DateTimePeriodExtensionsKt_toResolved_prog st0 =
        Jvm.runJvmRes prefBaseHooks (k + 10) DateTimePeriodExtensionsKt_toResolved_prog
          { st0 with
            pc := 15
            locals := setLocal (setLocal (setLocal (setLocal st0.locals
              1 (.str s)) 2 (.ext .periodCompanion)) 3 (.str s)) 4 (.i32 0)
            stack := [.str s, .ext .periodCompanion] } := rfl
    rw [h0, runJvmRes_step_periodParse (k + 9) _ _ s [] hValid rfl rfl]
    exact ⟨_, rfl, rfl⟩

private theorem runJvmRes_uuid_toResolved_some (fuel : Nat) (hf : 25 ≤ fuel)
    (s : String) (hValid : isCanonicalUuid s = true) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.statics = [] ∨ jh.statics = prefWhenMappingsHeap.statics := by exact .inl rfl) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks fuel UUIDExtensionsKt_toResolved_prog
        (initPrefJvmState [(0, .ext (.uuidProto s))] jh) =
      some (.ext (.uuid s), endSt) ∧ endSt.jvmHeap = jh := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rcases jh with ⟨objs, statics⟩
  simp only at hstat
  rcases hstat with rfl | rfl
  · let st0 := initPrefJvmState [(0, .ext (.uuidProto s))] ⟨objs, []⟩
    have h0 : Jvm.runJvmRes prefBaseHooks (k + 25) UUIDExtensionsKt_toResolved_prog st0 =
        Jvm.runJvmRes prefBaseHooks (k + 10) UUIDExtensionsKt_toResolved_prog
          { st0 with
            pc := 15
            locals := setLocal (setLocal (setLocal (setLocal st0.locals
              1 (.str s)) 2 (.ext .uuidCompanion)) 3 (.str s)) 4 (.i32 0)
            stack := [.str s, .ext .uuidCompanion] } := rfl
    rw [h0, runJvmRes_step_uuidParse (k + 9) _ _ s [] hValid rfl rfl]
    exact ⟨_, rfl, rfl⟩
  · let st0 := initPrefJvmState [(0, .ext (.uuidProto s))] ⟨objs, prefWhenMappingsHeap.statics⟩
    have h0 : Jvm.runJvmRes prefBaseHooks (k + 25) UUIDExtensionsKt_toResolved_prog st0 =
        Jvm.runJvmRes prefBaseHooks (k + 10) UUIDExtensionsKt_toResolved_prog
          { st0 with
            pc := 15
            locals := setLocal (setLocal (setLocal (setLocal st0.locals
              1 (.str s)) 2 (.ext .uuidCompanion)) 3 (.str s)) 4 (.i32 0)
            stack := [.str s, .ext .uuidCompanion] } := rfl
    rw [h0, runJvmRes_step_uuidParse (k + 9) _ _ s [] hValid rfl rfl]
    exact ⟨_, rfl, rfl⟩

private theorem runJvm_of_runJvmRes {hooks : Jvm.JvmHooks PrefExt Unit} {fuel : Nat}
    {prog : List JvmInstr} {st : PState} {v : PVal} {endSt : PState}
    (h : Jvm.runJvmRes hooks fuel prog st = some (v, endSt))
    (hiteZ : ∀ v t e, hooks.iteZero? v t e =
      match hooks.isZero? v with | some true => t | some false => e | none => none := by
        intro v t e
        dsimp [prefBaseHooks, prefHooks, prefHooks2, prefHooks3, mkPrefHooks, mkPrefHooks2, mkPrefHooks3,
          Jvm.JvmHooks.iteZero?, Jvm.JvmHooks.isZero?]
        cases hv : Jvm.JvmVal.asI32? v with
        | none => rfl
        | some x => by_cases hx : (x == 0) = true <;> simp [Jvm.defaultIteVal, hx] <;> split <;> rfl)
    (hiteNZ : ∀ v t e, hooks.iteNonZero? v t e =
      match hooks.isZero? v with | some true => e | some false => t | none => none := by
        intro v t e
        dsimp [prefBaseHooks, prefHooks, prefHooks2, prefHooks3, mkPrefHooks, mkPrefHooks2, mkPrefHooks3,
          Jvm.JvmHooks.iteNonZero?, Jvm.JvmHooks.isZero?]
        cases hv : Jvm.JvmVal.asI32? v with
        | none => rfl
        | some x => by_cases hx : (x == 0) = true <;> simp [Jvm.defaultIteVal, hx] <;> split <;> rfl) :
    Jvm.runJvm hooks fuel prog st = some v := by
  have hEq := Jvm.runJvm_eq_runJvmRes hooks hiteZ hiteNZ fuel prog st
  rw [hEq, h]
  rfl

theorem runJvm_none_of_runJvmRes_none {hooks : Jvm.JvmHooks PrefExt Unit} {fuel : Nat}
    {prog : List JvmInstr} {st : PState}
    (h : Jvm.runJvmRes hooks fuel prog st = none)
    (hiteZ : ∀ v t e, hooks.iteZero? v t e =
      match hooks.isZero? v with | some true => t | some false => e | none => none := by
        intro v t e
        dsimp [prefBaseHooks, prefHooks, prefHooks2, prefHooks3, mkPrefHooks, mkPrefHooks2, mkPrefHooks3,
          Jvm.JvmHooks.iteZero?, Jvm.JvmHooks.isZero?]
        cases hv : Jvm.JvmVal.asI32? v with
        | none => rfl
        | some x => by_cases hx : (x == 0) = true <;> simp [Jvm.defaultIteVal, hx] <;> split <;> rfl)
    (hiteNZ : ∀ v t e, hooks.iteNonZero? v t e =
      match hooks.isZero? v with | some true => e | some false => t | none => none := by
        intro v t e
        dsimp [prefBaseHooks, prefHooks, prefHooks2, prefHooks3, mkPrefHooks, mkPrefHooks2, mkPrefHooks3,
          Jvm.JvmHooks.iteNonZero?, Jvm.JvmHooks.isZero?]
        cases hv : Jvm.JvmVal.asI32? v with
        | none => rfl
        | some x => by_cases hx : (x == 0) = true <;> simp [Jvm.defaultIteVal, hx] <;> split <;> rfl) :
    Jvm.runJvm hooks fuel prog st = none := by
  have hEq := Jvm.runJvm_eq_runJvmRes hooks hiteZ hiteNZ fuel prog st
  rw [hEq, h]
  rfl

private theorem runJvmRes_dateTimePeriod_toResolved_invalid (fuel : Nat) (hf : 20 ≤ fuel)
    (s : String) (hInvalid : isValidIsoPeriod s = false) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.statics = [] := by rfl) :
    Jvm.runJvmRes prefBaseHooks fuel DateTimePeriodExtensionsKt_toResolved_prog
      (initPrefJvmState [(0, .ext (.periodProto s))] jh) = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rcases jh with ⟨objs, statics⟩
  simp only at hstat; subst hstat
  let st0 := initPrefJvmState [(0, .ext (.periodProto s))] ⟨objs, []⟩
  have h0 : Jvm.runJvmRes prefBaseHooks (k + 20) DateTimePeriodExtensionsKt_toResolved_prog st0 =
      Jvm.runJvmRes prefBaseHooks (k + 5) DateTimePeriodExtensionsKt_toResolved_prog
        { st0 with
          pc := 15
          locals := setLocal (setLocal (setLocal (setLocal st0.locals
            1 (.str s)) 2 (.ext .periodCompanion)) 3 (.str s)) 4 (.i32 0)
          stack := [.str s, .ext .periodCompanion] } := rfl
  rw [h0, Jvm.runJvmRes_nonbranch prefBaseHooks (k + 4) DateTimePeriodExtensionsKt_toResolved_prog _ _ rfl rfl]
  have hstep :
      Jvm.stepInstr prefBaseHooks
        (.invokevirtual "kotlinx/datetime/DateTimePeriod$Companion" "parse"
          "(Ljava/lang/String;)Lkotlinx/datetime/DateTimePeriod;")
        { st0 with
          pc := 15
          locals := setLocal (setLocal (setLocal (setLocal st0.locals
            1 (.str s)) 2 (.ext .periodCompanion)) 3 (.str s)) 4 (.i32 0)
          stack := [.str s, .ext .periodCompanion] } =
      (match parseIsoPeriod? s with
      | some canon =>
        .inl (some { st0 with
          pc := 16
          locals := setLocal (setLocal (setLocal (setLocal st0.locals
            1 (.str s)) 2 (.ext .periodCompanion)) 3 (.str s)) 4 (.i32 0)
          stack := [.ext (.period canon)] })
      | none => .inr none) := rfl
  rw [hstep, parseIsoPeriod?_eq_none_of_invalid hInvalid]

theorem runJvmRes_uuid_toResolved_invalid (fuel : Nat) (hf : 20 ≤ fuel)
    (s : String) (hInvalid : isValidUuid s = false) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.statics = [] := by rfl) :
    Jvm.runJvmRes prefBaseHooks fuel UUIDExtensionsKt_toResolved_prog
      (initPrefJvmState [(0, .ext (.uuidProto s))] jh) = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rcases jh with ⟨objs, statics⟩
  simp only at hstat; subst hstat
  let st0 := initPrefJvmState [(0, .ext (.uuidProto s))] ⟨objs, []⟩
  have h0 : Jvm.runJvmRes prefBaseHooks (k + 20) UUIDExtensionsKt_toResolved_prog st0 =
      Jvm.runJvmRes prefBaseHooks (k + 5) UUIDExtensionsKt_toResolved_prog
        { st0 with
          pc := 15
          locals := setLocal (setLocal (setLocal (setLocal st0.locals
            1 (.str s)) 2 (.ext .uuidCompanion)) 3 (.str s)) 4 (.i32 0)
          stack := [.str s, .ext .uuidCompanion] } := rfl
  rw [h0, Jvm.runJvmRes_nonbranch prefBaseHooks (k + 4) UUIDExtensionsKt_toResolved_prog _ _ rfl rfl]
  have hstep :
      Jvm.stepInstr prefBaseHooks
        (.invokevirtual "kotlin/uuid/Uuid$Companion" "parse" "(Ljava/lang/String;)Lkotlin/uuid/Uuid;")
        { st0 with
          pc := 15
          locals := setLocal (setLocal (setLocal (setLocal st0.locals
            1 (.str s)) 2 (.ext .uuidCompanion)) 3 (.str s)) 4 (.i32 0)
          stack := [.str s, .ext .uuidCompanion] } =
      (match parseUuid? s with
      | some canon =>
        .inl (some { st0 with
          pc := 16
          locals := setLocal (setLocal (setLocal (setLocal st0.locals
            1 (.str s)) 2 (.ext .uuidCompanion)) 3 (.str s)) 4 (.i32 0)
          stack := [.ext (.uuid canon)] })
      | none => .inr none) := rfl
  rw [hstep, parseUuid?_eq_none_of_invalid hInvalid]

/-! ### Leaf codecs: `CurrentShapeKt`, `ToolConfigKt`, `DateTimePeriodExtensionsKt`, `UUIDExtensionsKt`, `LoadedComposeLifePreferencesKt` -/

theorem currentShape_toResolved_equiv (or : Option RoundRectangleModel) :
    Jvm.runJvm prefBaseHooks 25 CurrentShapeKt_toResolved_prog
      (initPrefJvmState [(0, optRRToVal or)] {}) =
    some (.ext (.rr (resolveRoundRectangle or))) := by
  cases or <;> rfl

theorem currentShape_toProto_equiv (r : RoundRectangleModel) :
    Jvm.runJvm prefBaseHooks 25 CurrentShapeKt_toProto_prog
      (initPrefJvmState [(0, .ext (.rr r))] {}) =
    some (.ext (.rrProto r)) := by
  rfl

theorem toolConfig_toProto_equiv (t : ToolConfigModel) :
    Jvm.runJvm prefBaseHooks 50 ToolConfigKt_toProto_prog
      (initPrefJvmState [(0, .ext (.tool t))] {}) =
    some (.ext (.toolProto t.toProto)) := by
  cases t <;> rfl

theorem dateTimePeriod_toResolved_some_equiv (s : String) (hValid : isCanonicalIsoPeriod s = true) :
    Jvm.runJvm prefBaseHooks 35 DateTimePeriodExtensionsKt_toResolved_prog
      (initPrefJvmState [(0, .ext (.periodProto s))] {}) =
    some (.ext (.period s)) := by
  obtain ⟨_, h, _⟩ := runJvmRes_dateTimePeriod_toResolved_some 35 (by omega) s hValid {}
  exact runJvm_of_runJvmRes h

theorem dateTimePeriod_toResolved_invalid_traps (s : String) (hInvalid : isValidIsoPeriod s = false) :
    Jvm.runJvm prefBaseHooks 35 DateTimePeriodExtensionsKt_toResolved_prog
      (initPrefJvmState [(0, .ext (.periodProto s))] {}) =
    none :=
  runJvm_none_of_runJvmRes_none (runJvmRes_dateTimePeriod_toResolved_invalid 35 (by omega) s hInvalid {})

theorem dateTimePeriod_toResolved_empty_traps :
    Jvm.runJvm prefBaseHooks 35 DateTimePeriodExtensionsKt_toResolved_prog
      (initPrefJvmState [(0, .ext (.periodProto ""))] {}) =
    none :=
  dateTimePeriod_toResolved_invalid_traps "" rfl

theorem dateTimePeriod_toResolved_null_equiv :
    Jvm.runJvm prefBaseHooks 35 DateTimePeriodExtensionsKt_toResolved_prog
      (initPrefJvmState [(0, .null)] {}) =
    some (.ext (.period "PT24H")) := by
  rfl

theorem dateTimePeriod_toProto_equiv (s : String) :
    Jvm.runJvm prefBaseHooks 25 DateTimePeriodExtensionsKt_toProto_prog
      (initPrefJvmState [(0, .ext (.period s))] {}) =
    some (.ext (.periodProto s)) := by
  rfl

theorem uuid_toResolved_some_equiv (s : String) (hValid : isCanonicalUuid s = true) :
    Jvm.runJvm prefBaseHooks 30 UUIDExtensionsKt_toResolved_prog
      (initPrefJvmState [(0, .ext (.uuidProto s))] {}) =
    some (.ext (.uuid s)) := by
  obtain ⟨_, h, _⟩ := runJvmRes_uuid_toResolved_some 30 (by omega) s hValid {}
  exact runJvm_of_runJvmRes h

theorem uuid_toResolved_invalid_traps (s : String) (hInvalid : isValidUuid s = false) :
    Jvm.runJvm prefBaseHooks 30 UUIDExtensionsKt_toResolved_prog
      (initPrefJvmState [(0, .ext (.uuidProto s))] {}) =
    none :=
  runJvm_none_of_runJvmRes_none (runJvmRes_uuid_toResolved_invalid 30 (by omega) s hInvalid {})

theorem uuid_toResolved_empty_traps :
    Jvm.runJvm prefBaseHooks 30 UUIDExtensionsKt_toResolved_prog
      (initPrefJvmState [(0, .ext (.uuidProto ""))] {}) =
    none :=
  uuid_toResolved_invalid_traps "" rfl

theorem uuid_toResolved_null_equiv :
    Jvm.runJvm prefBaseHooks 30 UUIDExtensionsKt_toResolved_prog
      (initPrefJvmState [(0, .null)] {}) =
    some .null := by
  rfl

theorem uuid_toProto_equiv (s : String) :
    Jvm.runJvm prefBaseHooks 25 UUIDExtensionsKt_toProto_prog
      (initPrefJvmState [(0, .ext (.uuid s))] {}) =
    some (.ext (.uuidProto s)) := by
  rfl

theorem loadedPrefs_getCurrentShape_equiv (lp : LoadedPrefsModel) :
    Jvm.runJvm prefBaseHooks 25 LoadedComposeLifePreferencesKt_getCurrentShape_prog
      (initPrefJvmState [(0, .ext (.loadedPrefs lp))] {}) =
    some (.ext (.rr lp.roundRectangleSessionValue.value)) := by
  cases lp with
  | mk _ _ cst _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases cst
    rfl

/-! ### `DefaultComposeLifePreferencesKt` session-value getters & `toLoadedComposeLifePreferences` -/

theorem step_uuid_toResolved_call (hooks : Jvm.JvmHooks PrefExt Unit)
    (hstat : hooks.stepInvokeStatic = prefHooks.stepInvokeStatic)
    (fuel : Nat) (prog : List JvmInstr) (st : PState) (s : String) (rest : List PVal)
    (hValid : isCanonicalUuid s = true)
    (hstatJ : st.jvmHeap.statics = [] ∨ st.jvmHeap.statics = prefWhenMappingsHeap.statics := by exact .inl rfl)
    (hinstr : prog[st.pc]? =
      some (.invokestatic "com/alexvanyo/composelife/preferences/UUIDExtensionsKt" "toResolved"
        "(Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;)Lkotlin/uuid/Uuid;"))
    (hstack : st.stack = .ext (.uuidProto s) :: rest) :
    Jvm.runJvmRes hooks (fuel + 1) prog st =
    Jvm.runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := .ext (.uuid s) :: rest } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack hstatJ
  subst hstack
  obtain ⟨endU, hU, hUHeap⟩ := runJvmRes_uuid_toResolved_some 120 (by omega) s hValid jh hstatJ
  refine runJvmRes_step_invokestatic hooks fuel prog _ _ _ _ _ hinstr ?_
  change hooks.stepInvokeStatic ⟨pc, .ext (.uuidProto s) :: rest, locs, jh, hp⟩ _ _ _ = _
  rw [hstat]
  change (match Jvm.runJvmRes prefBaseHooks 120 UUIDExtensionsKt_toResolved_prog
      (initPrefJvmState [(0, .ext (.uuidProto s))] jh) with
    | some (retVal, endSt) => Sum.inl (some (⟨pc + 1, retVal :: rest, locs, endSt.jvmHeap, hp⟩ : PState))
    | none => Sum.inr none) = _
  rw [hU]; dsimp only; rw [hUHeap]

theorem step_period_toResolved_call (hooks : Jvm.JvmHooks PrefExt Unit)
    (hstat : hooks.stepInvokeStatic = prefHooks.stepInvokeStatic)
    (fuel : Nat) (prog : List JvmInstr) (st : PState) (s : String) (rest : List PVal)
    (hValid : isCanonicalIsoPeriod s = true)
    (hstatJ : st.jvmHeap.statics = [] ∨ st.jvmHeap.statics = prefWhenMappingsHeap.statics := by exact .inl rfl)
    (hinstr : prog[st.pc]? =
      some (.invokestatic "com/alexvanyo/composelife/preferences/DateTimePeriodExtensionsKt" "toResolved"
        "(Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;)Lkotlinx/datetime/DateTimePeriod;"))
    (hstack : st.stack = .ext (.periodProto s) :: rest) :
    Jvm.runJvmRes hooks (fuel + 1) prog st =
    Jvm.runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := .ext (.period s) :: rest } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack hstatJ
  subst hstack
  obtain ⟨endP, hP, hPHeap⟩ := runJvmRes_dateTimePeriod_toResolved_some 120 (by omega) s hValid jh hstatJ
  refine runJvmRes_step_invokestatic hooks fuel prog _ _ _ _ _ hinstr ?_
  change hooks.stepInvokeStatic ⟨pc, .ext (.periodProto s) :: rest, locs, jh, hp⟩ _ _ _ = _
  rw [hstat]
  change (match Jvm.runJvmRes prefBaseHooks 120 DateTimePeriodExtensionsKt_toResolved_prog
      (initPrefJvmState [(0, .ext (.periodProto s))] jh) with
    | some (retVal, endSt) => Sum.inl (some (⟨pc + 1, retVal :: rest, locs, endSt.jvmHeap, hp⟩ : PState))
    | none => Sum.inr none) = _
  rw [hP]; dsimp only; rw [hPHeap]

def pushRoundRectObj (jh : Jvm.JvmHeap PrefExt) : Jvm.JvmHeap PrefExt :=
  { jh with objects := jh.objects.push (.instance "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" []) }

private def pushSessionValueObj (jh : Jvm.JvmHeap PrefExt) : Jvm.JvmHeap PrefExt :=
  { jh with objects := jh.objects.push (.instance "com/alexvanyo/composelife/sessionvalue/SessionValue" []) }

private theorem runJvmRes_currentShape_toResolved_gen (or : Option RoundRectangleModel)
    (jh : Jvm.JvmHeap PrefExt) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 120 CurrentShapeKt_toResolved_prog
        (initPrefJvmState [(0, optRRToVal or)] jh) =
      some (.ext (.rr (resolveRoundRectangle or)), endSt) ∧
      endSt.jvmHeap = pushRoundRectObj jh := by
  have hsz : (jh.objects.size == jh.objects.size) = true := beq_self_eq_true _
  have hget : (pushRoundRectObj jh).get? jh.objects.size =
      some (.instance "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" []) := by
    simp [pushRoundRectObj, Jvm.JvmHeap.get?]
  cases or with
  | none =>
    let st0 := initPrefJvmState [(0, .null)] jh
    have h0 : ∀ k, Jvm.runJvmRes prefBaseHooks (k + 6) CurrentShapeKt_toResolved_prog st0 =
        Jvm.runJvmRes prefBaseHooks k CurrentShapeKt_toResolved_prog
          { st0 with
            pc := 6
            stack := [.f32 (Float32.ofBits 0), .f32 (Float32.ofBits 1065353216),
              .heapRef jh.objects.size, .heapRef jh.objects.size]
            jvmHeap := pushRoundRectObj jh } := fun _ => rfl
    have h6 : ∀ k, Jvm.runJvmRes prefBaseHooks (k + 1) CurrentShapeKt_toResolved_prog
          { st0 with
            pc := 6
            stack := [.f32 (Float32.ofBits 0), .f32 (Float32.ofBits 1065353216),
              .heapRef jh.objects.size, .heapRef jh.objects.size]
            jvmHeap := pushRoundRectObj jh } =
        Jvm.runJvmRes prefBaseHooks k CurrentShapeKt_toResolved_prog
          { st0 with
            pc := 7
            stack := [.ext (.rr defaultRoundRectangle)]
            jvmHeap := pushRoundRectObj jh } := by
      intro k
      have hstep : Jvm.stepInstr prefBaseHooks
          (.invokespecial "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" "<init>" "(FF)V")
          { st0 with
            pc := 6
            stack := [.f32 (Float32.ofBits 0), .f32 (Float32.ofBits 1065353216),
              .heapRef jh.objects.size, .heapRef jh.objects.size]
            jvmHeap := pushRoundRectObj jh } =
          .inl (some { st0 with
            pc := 7
            stack := [if (jh.objects.size == jh.objects.size) = true
              then .ext (.rr defaultRoundRectangle) else .heapRef jh.objects.size]
            jvmHeap := pushRoundRectObj jh }) := by
        change (if (match (pushRoundRectObj jh).get? jh.objects.size with
            | some (.instance c _) => c == "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle"
            | _ => false) = true then _ else _) = _
        rw [hget]; rfl
      have hinstr : CurrentShapeKt_toResolved_prog[6]? =
          some (.invokespecial "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" "<init>" "(FF)V") :=
        rfl
      rw [Jvm.runJvmRes]
      dsimp only
      rw [hinstr]
      dsimp only
      rw [hstep, hsz]; rfl
    refine ⟨{ st0 with pc := 15, stack := [.ext (.rr defaultRoundRectangle)], jvmHeap := pushRoundRectObj jh }, ?_, rfl⟩
    dsimp only [optRRToVal]
    rw [h0 114, h6 113]; rfl
  | some r =>
    let st0 := initPrefJvmState [(0, .ext (.rrProto r))] jh
    have h0 : ∀ k, Jvm.runJvmRes prefBaseHooks (k + 8) CurrentShapeKt_toResolved_prog st0 =
        Jvm.runJvmRes prefBaseHooks k CurrentShapeKt_toResolved_prog
          { st0 with
            pc := 14
            stack := [.f32 r.cornerFraction, .f32 r.sizeFraction,
              .heapRef jh.objects.size, .heapRef jh.objects.size]
            jvmHeap := pushRoundRectObj jh } := fun _ => rfl
    have h14 : ∀ k, Jvm.runJvmRes prefBaseHooks (k + 1) CurrentShapeKt_toResolved_prog
          { st0 with
            pc := 14
            stack := [.f32 r.cornerFraction, .f32 r.sizeFraction,
              .heapRef jh.objects.size, .heapRef jh.objects.size]
            jvmHeap := pushRoundRectObj jh } =
        Jvm.runJvmRes prefBaseHooks k CurrentShapeKt_toResolved_prog
          { st0 with
            pc := 15
            stack := [.ext (.rr r)]
            jvmHeap := pushRoundRectObj jh } := by
      intro k
      have hstep : Jvm.stepInstr prefBaseHooks
          (.invokespecial "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" "<init>" "(FF)V")
          { st0 with
            pc := 14
            stack := [.f32 r.cornerFraction, .f32 r.sizeFraction,
              .heapRef jh.objects.size, .heapRef jh.objects.size]
            jvmHeap := pushRoundRectObj jh } =
          .inl (some { st0 with
            pc := 15
            stack := [if (jh.objects.size == jh.objects.size) = true
              then .ext (.rr r) else .heapRef jh.objects.size]
            jvmHeap := pushRoundRectObj jh }) := by
        change (if (match (pushRoundRectObj jh).get? jh.objects.size with
            | some (.instance c _) => c == "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle"
            | _ => false) = true then _ else _) = _
        rw [hget]; rfl
      have hinstr : CurrentShapeKt_toResolved_prog[14]? =
          some (.invokespecial "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" "<init>" "(FF)V") :=
        rfl
      rw [Jvm.runJvmRes]
      dsimp only
      rw [hinstr]
      dsimp only
      rw [hstep, hsz]; rfl
    refine ⟨{ st0 with pc := 15, stack := [.ext (.rr r)], jvmHeap := pushRoundRectObj jh }, ?_, rfl⟩
    dsimp only [optRRToVal]
    rw [h0 112, h14 111]; rfl

theorem step_currentShape_toResolved_call (hooks : Jvm.JvmHooks PrefExt Unit)
    (hstat : hooks.stepInvokeStatic = prefHooks.stepInvokeStatic)
    (fuel : Nat) (prog : List JvmInstr) (st : PState) (or : Option RoundRectangleModel) (rest : List PVal)
    (hinstr : prog[st.pc]? =
      some (.invokestatic "com/alexvanyo/composelife/preferences/CurrentShapeKt" "toResolved"
        "(Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;)Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle;"))
    (hstack : st.stack = optRRToVal or :: rest) :
    Jvm.runJvmRes hooks (fuel + 1) prog st =
    Jvm.runJvmRes hooks fuel prog
      { st with
        pc := st.pc + 1
        stack := .ext (.rr (resolveRoundRectangle or)) :: rest
        jvmHeap := pushRoundRectObj st.jvmHeap } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack
  subst hstack
  obtain ⟨endR, hR, hRHeap⟩ := runJvmRes_currentShape_toResolved_gen or jh
  refine runJvmRes_step_invokestatic hooks fuel prog _ _ _ _ _ hinstr ?_
  change hooks.stepInvokeStatic ⟨pc, optRRToVal or :: rest, locs, jh, hp⟩ _ _ _ = _
  rw [hstat]
  change (match Jvm.runJvmRes prefBaseHooks 120 CurrentShapeKt_toResolved_prog
      (initPrefJvmState [(0, optRRToVal or)] jh) with
    | some (retVal, endSt) => Sum.inl (some (⟨pc + 1, retVal :: rest, locs, endSt.jvmHeap, hp⟩ : PState))
    | none => Sum.inr none) = _
  rw [hR]; dsimp only; rw [hRHeap]

private theorem step_sessionValue_init_rr (hooks : Jvm.JvmHooks PrefExt Unit)
    (hspec : hooks.stepInvokeSpecial = prefHooks.stepInvokeSpecial)
    (fuel : Nat) (prog : List JvmInstr) (st : PState) (sid vid : String) (r : RoundRectangleModel)
    (hinstr : prog[st.pc]? =
      some (.invokespecial "com/alexvanyo/composelife/sessionvalue/SessionValue" "<init>"
        "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V"))
    (addr : Nat)
    (hstack : st.stack = [.ext (.rr r), .ext (.uuid vid), .ext (.uuid sid), .heapRef addr, .heapRef addr])
    (hinst : st.jvmHeap.get? addr = some (.instance "com/alexvanyo/composelife/sessionvalue/SessionValue" []) :=
      by simp [pushSessionValueObj, Jvm.JvmHeap.get?]) :
    Jvm.runJvmRes hooks (fuel + 1) prog st =
    Jvm.runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := [.ext (.svRR ⟨sid, vid, r⟩)] } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack hinst
  subst hstack
  have hsz : (addr == addr) = true := beq_self_eq_true _
  have hstep : Jvm.stepInstr hooks
      (.invokespecial "com/alexvanyo/composelife/sessionvalue/SessionValue" "<init>"
        "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V")
      ⟨pc, [.ext (.rr r), .ext (.uuid vid), .ext (.uuid sid), .heapRef addr, .heapRef addr], locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, [.ext (.svRR ⟨sid, vid, r⟩)], locs, jh, hp⟩) := by
    change hooks.stepInvokeSpecial _ _ _ _ = _
    rw [hspec]
    change (if (match jh.get? addr with
        | some (.instance c _) => c == "com/alexvanyo/composelife/sessionvalue/SessionValue"
        | _ => false) = true then
      Sum.inl (some (⟨pc + 1,
        [if (addr == addr) = true then .ext (.svRR ⟨sid, vid, r⟩) else .heapRef addr], locs, jh, hp⟩ : PState))
      else Sum.inr none) = _
    rw [hinst, hsz]; rfl
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog _ _ hinstr rfl, hstep]

private theorem step_sessionValue_init_period (hooks : Jvm.JvmHooks PrefExt Unit)
    (hspec : hooks.stepInvokeSpecial = prefHooks.stepInvokeSpecial)
    (fuel : Nat) (prog : List JvmInstr) (st : PState) (sid vid s : String)
    (hinstr : prog[st.pc]? =
      some (.invokespecial "com/alexvanyo/composelife/sessionvalue/SessionValue" "<init>"
        "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V"))
    (addr : Nat)
    (hstack : st.stack = [.ext (.period s), .ext (.uuid vid), .ext (.uuid sid), .heapRef addr, .heapRef addr])
    (hinst : st.jvmHeap.get? addr = some (.instance "com/alexvanyo/composelife/sessionvalue/SessionValue" []) :=
      by simp [pushSessionValueObj, Jvm.JvmHeap.get?]) :
    Jvm.runJvmRes hooks (fuel + 1) prog st =
    Jvm.runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := [.ext (.svPeriod ⟨sid, vid, s⟩)] } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack hinst
  subst hstack
  have hsz : (addr == addr) = true := beq_self_eq_true _
  have hstep : Jvm.stepInstr hooks
      (.invokespecial "com/alexvanyo/composelife/sessionvalue/SessionValue" "<init>"
        "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V")
      ⟨pc, [.ext (.period s), .ext (.uuid vid), .ext (.uuid sid), .heapRef addr, .heapRef addr], locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, [.ext (.svPeriod ⟨sid, vid, s⟩)], locs, jh, hp⟩) := by
    change hooks.stepInvokeSpecial _ _ _ _ = _
    rw [hspec]
    change (if (match jh.get? addr with
        | some (.instance c _) => c == "com/alexvanyo/composelife/sessionvalue/SessionValue"
        | _ => false) = true then
      Sum.inl (some (⟨pc + 1,
        [if (addr == addr) = true then .ext (.svPeriod ⟨sid, vid, s⟩) else .heapRef addr], locs, jh, hp⟩ : PState))
      else Sum.inr none) = _
    rw [hinst, hsz]; rfl
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog _ _ hinstr rfl, hstep]

private theorem runJvmRes_getRoundRectangleSessionValue (p : PreferencesProtoModel) (sid vid : String)
    (hsid : p.roundRectangleSessionId = some sid) (hvid : p.roundRectangleValueId = some vid)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true)
    (jh : Jvm.JvmHeap PrefExt) (fuel : Nat) (hf : 50 ≤ fuel)
    (hstat : jh.statics = [] ∨ jh.statics = prefWhenMappingsHeap.statics := by exact .inl rfl) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks fuel DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] jh) =
      some (.ext (.svRR ⟨sid, vid, resolveRoundRectangle p.roundRectangle⟩), endSt) ∧
      endSt.jvmHeap = pushSessionValueObj (pushRoundRectObj jh) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  have hstatRR : (pushRoundRectObj jh).statics = [] ∨ (pushRoundRectObj jh).statics = prefWhenMappingsHeap.statics := hstat
  cases p with
  | mk alg cst rr rrs rrv darkCfg qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp sps spv b7 pp pps ppv =>
    simp at hsid hvid; subst hsid; subst hvid
    let p0 : PreferencesProtoModel :=
      ⟨alg, cst, rr, some sid, some vid, darkCfg, qa, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, sps, spv, b7, pp, pps, ppv⟩
    let st0 := initPrefJvmState [(0, .ext (.prefsProto p0))] jh
    have h0 : ∀ n, Jvm.runJvmRes prefHooks (n + 2) DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog st0 =
        Jvm.runJvmRes prefHooks n DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
          { st0 with pc := 2, stack := [optRRToVal rr] } := fun _ => rfl
    rw [show k + 50 = (k + 48) + 2 by omega, h0,
        step_currentShape_toResolved_call prefHooks rfl (k + 47) _ _ rr [] rfl rfl]
    let rVal := resolveRoundRectangle rr
    change ∃ endSt,
      Jvm.runJvmRes prefHooks (k + 47) DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
        { st0 with pc := 3, stack := [.ext (.rr rVal)], jvmHeap := pushRoundRectObj jh } =
      some (.ext (.svRR ⟨sid, vid, rVal⟩), endSt) ∧
      endSt.jvmHeap = pushSessionValueObj (pushRoundRectObj jh)
    have h1 : ∀ n, Jvm.runJvmRes prefHooks (n + 3) DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
          { st0 with pc := 3, stack := [.ext (.rr rVal)], jvmHeap := pushRoundRectObj jh } =
        Jvm.runJvmRes prefHooks n DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
          { st0 with
            pc := 6
            locals := setLocal st0.locals 1 (.ext (.rr rVal))
            stack := [.ext (.uuidProto sid)]
            jvmHeap := pushRoundRectObj jh } := fun _ => rfl
    rw [show k + 47 = (k + 44) + 3 by omega, h1,
        step_uuid_toResolved_call prefHooks rfl (k + 43) _ _ sid [] hsidValid hstatRR rfl rfl]
    dsimp only
    have h2 : ∀ n, Jvm.runJvmRes prefHooks (n + 5) DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
        { st0 with
          pc := 7
          locals := setLocal st0.locals 1 (.ext (.rr rVal))
          stack := [.ext (.uuid sid)]
          jvmHeap := pushRoundRectObj jh } =
        Jvm.runJvmRes prefHooks n DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
          { st0 with
            pc := 23
            locals := setLocal (setLocal st0.locals 1 (.ext (.rr rVal))) 2 (.ext (.uuid sid))
            stack := [.ext (.uuidProto vid)]
            jvmHeap := pushRoundRectObj jh } := fun _ => rfl
    rw [show k + 43 = (k + 38) + 5 by omega, h2,
        step_uuid_toResolved_call prefHooks rfl (k + 37) _ _ vid [] hvidValid hstatRR rfl rfl]
    dsimp only
    let locs3 := setLocal (setLocal (setLocal st0.locals 1 (.ext (.rr rVal))) 2 (.ext (.uuid sid))) 3 (.ext (.uuid vid))
    have h3 : ∀ n, Jvm.runJvmRes prefHooks (n + 8) DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
        { st0 with
          pc := 24
          locals := setLocal (setLocal st0.locals 1 (.ext (.rr rVal))) 2 (.ext (.uuid sid))
          stack := [.ext (.uuid vid)]
          jvmHeap := pushRoundRectObj jh } =
        Jvm.runJvmRes prefHooks n DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
          { st0 with
            pc := 43
            locals := locs3
            stack := [.ext (.rr rVal), .ext (.uuid vid), .ext (.uuid sid),
              .heapRef (pushRoundRectObj jh).objects.size, .heapRef (pushRoundRectObj jh).objects.size]
            jvmHeap := pushSessionValueObj (pushRoundRectObj jh) } := fun _ => rfl
    rw [show k + 37 = (k + 29) + 8 by omega, h3,
        step_sessionValue_init_rr prefHooks rfl (k + 28) _ _ sid vid rVal rfl _ rfl]
    exact ⟨_, rfl, rfl⟩

private theorem runJvmRes_getSyncPeriodSessionValue (p : PreferencesProtoModel) (sid vid : String)
    (hsid : p.syncPeriodSessionId = some sid) (hvid : p.syncPeriodValueId = some vid)
    (hspValid : ∀ sp, p.syncPeriod = some sp → isCanonicalIsoPeriod sp = true)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true)
    (jh : Jvm.JvmHeap PrefExt) (fuel : Nat) (hf : 50 ≤ fuel)
    (hstat : jh.statics = [] ∨ jh.statics = prefWhenMappingsHeap.statics := by exact .inl rfl) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks fuel
        DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] jh) =
      some (.ext (.svPeriod ⟨sid, vid, p.syncPeriod.getD "PT24H"⟩), endSt) ∧
      endSt.jvmHeap = pushSessionValueObj jh := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  cases p with
  | mk alg cst rr rrs rrv darkCfg qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp sps spv b7 pp pps ppv =>
    simp at hsid hvid; subst hsid; subst hvid
    let p0 : PreferencesProtoModel :=
      ⟨alg, cst, rr, rrs, rrv, darkCfg, qa, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, some sid, some vid, b7, pp, pps, ppv⟩
    let st0 := initPrefJvmState [(0, .ext (.prefsProto p0))] jh
    have hAfterPeriod : ∀ (spStr : String),
        (match sp with | none => spStr = "PT24H" | some spVal => spStr = spVal) →
        Jvm.runJvmRes prefHooks (k + 44)
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with
              pc := 6
              locals := setLocal st0.locals 1 (.ext (.period spStr))
              stack := [.ext (.uuidProto sid)] } =
          some (.ext (.svPeriod ⟨sid, vid, spStr⟩),
            { st0 with
              pc := 44
              locals := setLocal (setLocal (setLocal st0.locals 1 (.ext (.period spStr))) 2 (.ext (.uuid sid))) 3 (.ext (.uuid vid))
              stack := [.ext (.svPeriod ⟨sid, vid, spStr⟩)]
              jvmHeap := pushSessionValueObj jh }) := by
      intro spStr _
      rw [step_uuid_toResolved_call prefHooks rfl (k + 43) _ _ sid [] hsidValid hstat rfl rfl]
      have h2 : ∀ n, Jvm.runJvmRes prefHooks (n + 5)
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with
              pc := 7
              locals := setLocal st0.locals 1 (.ext (.period spStr))
              stack := [.ext (.uuid sid)] } =
          Jvm.runJvmRes prefHooks n
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with
              pc := 23
              locals := setLocal (setLocal st0.locals 1 (.ext (.period spStr))) 2 (.ext (.uuid sid))
              stack := [.ext (.uuidProto vid)] } := fun _ => rfl
      rw [show k + 43 = (k + 38) + 5 by omega, h2,
          step_uuid_toResolved_call prefHooks rfl (k + 37) _ _ vid [] hvidValid hstat rfl rfl]
      let locs3 := setLocal (setLocal (setLocal st0.locals 1 (.ext (.period spStr))) 2 (.ext (.uuid sid))) 3 (.ext (.uuid vid))
      have h3 : ∀ n, Jvm.runJvmRes prefHooks (n + 8)
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with
              pc := 24
              locals := setLocal (setLocal st0.locals 1 (.ext (.period spStr))) 2 (.ext (.uuid sid))
              stack := [.ext (.uuid vid)] } =
          Jvm.runJvmRes prefHooks n
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with
              pc := 43
              locals := locs3
              stack := [.ext (.period spStr), .ext (.uuid vid), .ext (.uuid sid),
                .heapRef jh.objects.size, .heapRef jh.objects.size]
              jvmHeap := pushSessionValueObj jh } := fun _ => rfl
      rw [show k + 37 = (k + 29) + 8 by omega, h3,
          step_sessionValue_init_period prefHooks rfl (k + 28) _ _ sid vid spStr rfl _ rfl]
      rfl
    cases sp with
    | none =>
      have h1 : ∀ n, Jvm.runJvmRes prefHooks (n + 6)
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks n
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with
              pc := 6
              locals := setLocal st0.locals 1 (.ext (.period "PT24H"))
              stack := [.ext (.uuidProto sid)] } := fun _ => rfl
      rw [show k + 50 = (k + 44) + 6 by omega, h1]
      exact ⟨_, hAfterPeriod "PT24H" rfl, rfl⟩
    | some spVal =>
      have hV : isCanonicalIsoPeriod spVal = true := hspValid spVal rfl
      have h0 : ∀ n, Jvm.runJvmRes prefHooks (n + 2)
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks n
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with pc := 2, stack := [.ext (.periodProto spVal)] } := fun _ => rfl
      rw [show k + 50 = (k + 48) + 2 by omega, h0,
          step_period_toResolved_call prefHooks rfl (k + 47) _ _ spVal [] hV hstat rfl rfl]
      have h1 : ∀ n, Jvm.runJvmRes prefHooks (n + 3)
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with pc := 3, stack := [.ext (.period spVal)] } =
          Jvm.runJvmRes prefHooks n
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with
              pc := 6
              locals := setLocal st0.locals 1 (.ext (.period spVal))
              stack := [.ext (.uuidProto sid)] } := fun _ => rfl
      rw [show k + 47 = (k + 44) + 3 by omega, h1]
      exact ⟨_, hAfterPeriod spVal rfl, rfl⟩

private theorem runJvmRes_getPruningPeriodSessionValue (p : PreferencesProtoModel) (sid vid : String)
    (hsid : p.pruningPeriodSessionId = some sid) (hvid : p.pruningPeriodValueId = some vid)
    (hppValid : ∀ pp, p.pruningPeriod = some pp → isCanonicalIsoPeriod pp = true)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true)
    (jh : Jvm.JvmHeap PrefExt) (fuel : Nat) (hf : 50 ≤ fuel)
    (hstat : jh.statics = [] ∨ jh.statics = prefWhenMappingsHeap.statics := by exact .inl rfl) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks fuel
        DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] jh) =
      some (.ext (.svPeriod ⟨sid, vid, p.pruningPeriod.getD "PT24H"⟩), endSt) ∧
      endSt.jvmHeap = pushSessionValueObj jh := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  cases p with
  | mk alg cst rr rrs rrv darkCfg qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp sps spv b7 pp pps ppv =>
    simp at hsid hvid; subst hsid; subst hvid
    let p0 : PreferencesProtoModel :=
      ⟨alg, cst, rr, rrs, rrv, darkCfg, qa, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, sps, spv, b7, pp, some sid, some vid⟩
    let st0 := initPrefJvmState [(0, .ext (.prefsProto p0))] jh
    have hAfterPeriod : ∀ (ppStr : String),
        Jvm.runJvmRes prefHooks (k + 44)
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with
              pc := 6
              locals := setLocal st0.locals 1 (.ext (.period ppStr))
              stack := [.ext (.uuidProto sid)] } =
          some (.ext (.svPeriod ⟨sid, vid, ppStr⟩),
            { st0 with
              pc := 44
              locals := setLocal (setLocal (setLocal st0.locals 1 (.ext (.period ppStr))) 2 (.ext (.uuid sid))) 3 (.ext (.uuid vid))
              stack := [.ext (.svPeriod ⟨sid, vid, ppStr⟩)]
              jvmHeap := pushSessionValueObj jh }) := by
      intro ppStr
      rw [step_uuid_toResolved_call prefHooks rfl (k + 43) _ _ sid [] hsidValid hstat rfl rfl]
      have h2 : ∀ n, Jvm.runJvmRes prefHooks (n + 5)
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with
              pc := 7
              locals := setLocal st0.locals 1 (.ext (.period ppStr))
              stack := [.ext (.uuid sid)] } =
          Jvm.runJvmRes prefHooks n
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with
              pc := 23
              locals := setLocal (setLocal st0.locals 1 (.ext (.period ppStr))) 2 (.ext (.uuid sid))
              stack := [.ext (.uuidProto vid)] } := fun _ => rfl
      rw [show k + 43 = (k + 38) + 5 by omega, h2,
          step_uuid_toResolved_call prefHooks rfl (k + 37) _ _ vid [] hvidValid hstat rfl rfl]
      let locs3 := setLocal (setLocal (setLocal st0.locals 1 (.ext (.period ppStr))) 2 (.ext (.uuid sid))) 3 (.ext (.uuid vid))
      have h3 : ∀ n, Jvm.runJvmRes prefHooks (n + 8)
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with
              pc := 24
              locals := setLocal (setLocal st0.locals 1 (.ext (.period ppStr))) 2 (.ext (.uuid sid))
              stack := [.ext (.uuid vid)] } =
          Jvm.runJvmRes prefHooks n
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with
              pc := 43
              locals := locs3
              stack := [.ext (.period ppStr), .ext (.uuid vid), .ext (.uuid sid),
                .heapRef jh.objects.size, .heapRef jh.objects.size]
              jvmHeap := pushSessionValueObj jh } := fun _ => rfl
      rw [show k + 37 = (k + 29) + 8 by omega, h3,
          step_sessionValue_init_period prefHooks rfl (k + 28) _ _ sid vid ppStr rfl _ rfl]
      rfl
    cases pp with
    | none =>
      have h1 : ∀ n, Jvm.runJvmRes prefHooks (n + 6)
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks n
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with
              pc := 6
              locals := setLocal st0.locals 1 (.ext (.period "PT24H"))
              stack := [.ext (.uuidProto sid)] } := fun _ => rfl
      rw [show k + 50 = (k + 44) + 6 by omega, h1]
      exact ⟨_, hAfterPeriod "PT24H", rfl⟩
    | some ppVal =>
      have hV : isCanonicalIsoPeriod ppVal = true := hppValid ppVal rfl
      have h0 : ∀ n, Jvm.runJvmRes prefHooks (n + 2)
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks n
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 2, stack := [.ext (.periodProto ppVal)] } := fun _ => rfl
      rw [show k + 50 = (k + 48) + 2 by omega, h0,
          step_period_toResolved_call prefHooks rfl (k + 47) _ _ ppVal [] hV hstat rfl rfl]
      have h1 : ∀ n, Jvm.runJvmRes prefHooks (n + 3)
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 3, stack := [.ext (.period ppVal)] } =
          Jvm.runJvmRes prefHooks n
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with
              pc := 6
              locals := setLocal st0.locals 1 (.ext (.period ppVal))
              stack := [.ext (.uuidProto sid)] } := fun _ => rfl
      rw [show k + 47 = (k + 44) + 3 by omega, h1]
      exact ⟨_, hAfterPeriod ppVal, rfl⟩

theorem getRoundRectangleSessionValue_equiv (p : PreferencesProtoModel) (sid vid : String)
    (hsid : p.roundRectangleSessionId = some sid) (hvid : p.roundRectangleValueId = some vid)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) =
    some (.ext (.svRR ⟨sid, vid, resolveRoundRectangle p.roundRectangle⟩)) := by
  obtain ⟨_, h, _⟩ := runJvmRes_getRoundRectangleSessionValue p sid vid hsid hvid hsidValid hvidValid {} 50 (by omega)
  exact runJvm_of_runJvmRes h

theorem getSyncPeriodSessionValue_equiv (p : PreferencesProtoModel) (sp sid vid : String)
    (hsp : p.syncPeriod = some sp) (hsid : p.syncPeriodSessionId = some sid)
    (hvid : p.syncPeriodValueId = some vid)
    (hspValid : isCanonicalIsoPeriod sp = true)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) =
    some (.ext (.svPeriod ⟨sid, vid, sp⟩)) := by
  obtain ⟨_, h, _⟩ := runJvmRes_getSyncPeriodSessionValue p sid vid hsid hvid
    (fun sp' hEq => by rw [hsp] at hEq; cases hEq; exact hspValid) hsidValid hvidValid {} 50 (by omega)
  simpa [hsp] using runJvm_of_runJvmRes h

theorem getSyncPeriodSessionValue_none_equiv (p : PreferencesProtoModel) (sid vid : String)
    (hsp : p.syncPeriod = none) (hsid : p.syncPeriodSessionId = some sid)
    (hvid : p.syncPeriodValueId = some vid)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) =
    some (.ext (.svPeriod ⟨sid, vid, "PT24H"⟩)) := by
  obtain ⟨_, h, _⟩ := runJvmRes_getSyncPeriodSessionValue p sid vid hsid hvid
    (fun _ hEq => by rw [hsp] at hEq; cases hEq) hsidValid hvidValid {} 50 (by omega)
  simpa [hsp] using runJvm_of_runJvmRes h

theorem getPruningPeriodSessionValue_equiv (p : PreferencesProtoModel) (pp sid vid : String)
    (hpp : p.pruningPeriod = some pp) (hsid : p.pruningPeriodSessionId = some sid)
    (hvid : p.pruningPeriodValueId = some vid)
    (hppValid : isCanonicalIsoPeriod pp = true)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) =
    some (.ext (.svPeriod ⟨sid, vid, pp⟩)) := by
  obtain ⟨_, h, _⟩ := runJvmRes_getPruningPeriodSessionValue p sid vid hsid hvid
    (fun pp' hEq => by rw [hpp] at hEq; cases hEq; exact hppValid) hsidValid hvidValid {} 50 (by omega)
  simpa [hpp] using runJvm_of_runJvmRes h

theorem getPruningPeriodSessionValue_none_equiv (p : PreferencesProtoModel) (sid vid : String)
    (hpp : p.pruningPeriod = none) (hsid : p.pruningPeriodSessionId = some sid)
    (hvid : p.pruningPeriodValueId = some vid)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) =
    some (.ext (.svPeriod ⟨sid, vid, "PT24H"⟩)) := by
  obtain ⟨_, h, _⟩ := runJvmRes_getPruningPeriodSessionValue p sid vid hsid hvid
    (fun _ hEq => by rw [hpp] at hEq; cases hEq) hsidValid hvidValid {} 50 (by omega)
  simpa [hpp] using runJvm_of_runJvmRes h

private theorem runJvmRes_access_getRoundRectangleSessionValue (p : PreferencesProtoModel) (sid vid : String)
    (hsid : p.roundRectangleSessionId = some sid) (hvid : p.roundRectangleValueId = some vid)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true)
    (jh : Jvm.JvmHeap PrefExt) (fuel : Nat) (hf : 10 ≤ fuel)
    (hstat : jh.statics = [] ∨ jh.statics = prefWhenMappingsHeap.statics := by exact .inl rfl) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks2 fuel DefaultComposeLifePreferencesKt_access_getRoundRectangleSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] jh) =
      some (.ext (.svRR ⟨sid, vid, resolveRoundRectangle p.roundRectangle⟩), endSt) ∧
      endSt.jvmHeap = pushSessionValueObj (pushRoundRectObj jh) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  obtain ⟨endInner, hInner, hHeap⟩ :=
    runJvmRes_getRoundRectangleSessionValue p sid vid hsid hvid hsidValid hvidValid jh 120 (by omega) hstat
  let st0 := initPrefJvmState [(0, .ext (.prefsProto p))] jh
  have h0 : Jvm.runJvmRes prefHooks2 (k + 10) DefaultComposeLifePreferencesKt_access_getRoundRectangleSessionValue_prog st0 =
      Jvm.runJvmRes prefHooks2 (k + 9) DefaultComposeLifePreferencesKt_access_getRoundRectangleSessionValue_prog
        { st0 with pc := 1, stack := [.ext (.prefsProto p)] } := rfl
  rw [h0]
  have h1 : Jvm.runJvmRes prefHooks2 (k + 9) DefaultComposeLifePreferencesKt_access_getRoundRectangleSessionValue_prog
      { st0 with pc := 1, stack := [.ext (.prefsProto p)] } =
      Jvm.runJvmRes prefHooks2 (k + 8) DefaultComposeLifePreferencesKt_access_getRoundRectangleSessionValue_prog
        { st0 with pc := 2, stack := [.ext (.svRR ⟨sid, vid, resolveRoundRectangle p.roundRectangle⟩)], jvmHeap := endInner.jvmHeap } := by
    refine runJvmRes_step_invokestatic prefHooks2 (k + 8) _ _ _ _ _ _ rfl ?_
    change (match Jvm.runJvmRes prefHooks 120 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] jh) with
      | some (retVal, endSt) => Sum.inl (some { st0 with pc := 2, stack := [retVal], jvmHeap := endSt.jvmHeap })
      | none => Sum.inr none) = _
    rw [hInner]
  rw [h1]
  exact ⟨_, rfl, hHeap⟩

private theorem runJvmRes_access_getSyncPeriodSessionValue (p : PreferencesProtoModel) (sid vid : String)
    (hsid : p.syncPeriodSessionId = some sid) (hvid : p.syncPeriodValueId = some vid)
    (hspValid : ∀ sp, p.syncPeriod = some sp → isCanonicalIsoPeriod sp = true)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true)
    (jh : Jvm.JvmHeap PrefExt) (fuel : Nat) (hf : 10 ≤ fuel)
    (hstat : jh.statics = [] ∨ jh.statics = prefWhenMappingsHeap.statics := by exact .inl rfl) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks2 fuel
        DefaultComposeLifePreferencesKt_access_getPatternCollectionsSynchronizationPeriodSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] jh) =
      some (.ext (.svPeriod ⟨sid, vid, p.syncPeriod.getD "PT24H"⟩), endSt) ∧
      endSt.jvmHeap = pushSessionValueObj jh := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  obtain ⟨endInner, hInner, hHeap⟩ :=
    runJvmRes_getSyncPeriodSessionValue p sid vid hsid hvid hspValid hsidValid hvidValid jh 120 (by omega) hstat
  let st0 := initPrefJvmState [(0, .ext (.prefsProto p))] jh
  have h0 : Jvm.runJvmRes prefHooks2 (k + 10)
        DefaultComposeLifePreferencesKt_access_getPatternCollectionsSynchronizationPeriodSessionValue_prog st0 =
      Jvm.runJvmRes prefHooks2 (k + 9)
        DefaultComposeLifePreferencesKt_access_getPatternCollectionsSynchronizationPeriodSessionValue_prog
        { st0 with pc := 1, stack := [.ext (.prefsProto p)] } := rfl
  rw [h0]
  have h1 : Jvm.runJvmRes prefHooks2 (k + 9)
      DefaultComposeLifePreferencesKt_access_getPatternCollectionsSynchronizationPeriodSessionValue_prog
      { st0 with pc := 1, stack := [.ext (.prefsProto p)] } =
      Jvm.runJvmRes prefHooks2 (k + 8)
        DefaultComposeLifePreferencesKt_access_getPatternCollectionsSynchronizationPeriodSessionValue_prog
        { st0 with pc := 2, stack := [.ext (.svPeriod ⟨sid, vid, p.syncPeriod.getD "PT24H"⟩)], jvmHeap := endInner.jvmHeap } := by
    refine runJvmRes_step_invokestatic prefHooks2 (k + 8) _ _ _ _ _ _ rfl ?_
    change (match Jvm.runJvmRes prefHooks 120
        DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] jh) with
      | some (retVal, endSt) => Sum.inl (some { st0 with pc := 2, stack := [retVal], jvmHeap := endSt.jvmHeap })
      | none => Sum.inr none) = _
    rw [hInner]
  rw [h1]
  exact ⟨_, rfl, hHeap⟩

private theorem runJvmRes_access_getPruningPeriodSessionValue (p : PreferencesProtoModel) (sid vid : String)
    (hsid : p.pruningPeriodSessionId = some sid) (hvid : p.pruningPeriodValueId = some vid)
    (hppValid : ∀ pp, p.pruningPeriod = some pp → isCanonicalIsoPeriod pp = true)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true)
    (jh : Jvm.JvmHeap PrefExt) (fuel : Nat) (hf : 10 ≤ fuel)
    (hstat : jh.statics = [] ∨ jh.statics = prefWhenMappingsHeap.statics := by exact .inl rfl) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks2 fuel
        DefaultComposeLifePreferencesKt_access_getCellStatePruningPeriodSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] jh) =
      some (.ext (.svPeriod ⟨sid, vid, p.pruningPeriod.getD "PT24H"⟩), endSt) ∧
      endSt.jvmHeap = pushSessionValueObj jh := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  obtain ⟨endInner, hInner, hHeap⟩ :=
    runJvmRes_getPruningPeriodSessionValue p sid vid hsid hvid hppValid hsidValid hvidValid jh 120 (by omega) hstat
  let st0 := initPrefJvmState [(0, .ext (.prefsProto p))] jh
  have h0 : Jvm.runJvmRes prefHooks2 (k + 10)
        DefaultComposeLifePreferencesKt_access_getCellStatePruningPeriodSessionValue_prog st0 =
      Jvm.runJvmRes prefHooks2 (k + 9)
        DefaultComposeLifePreferencesKt_access_getCellStatePruningPeriodSessionValue_prog
        { st0 with pc := 1, stack := [.ext (.prefsProto p)] } := rfl
  rw [h0]
  have h1 : Jvm.runJvmRes prefHooks2 (k + 9)
      DefaultComposeLifePreferencesKt_access_getCellStatePruningPeriodSessionValue_prog
      { st0 with pc := 1, stack := [.ext (.prefsProto p)] } =
      Jvm.runJvmRes prefHooks2 (k + 8)
        DefaultComposeLifePreferencesKt_access_getCellStatePruningPeriodSessionValue_prog
        { st0 with pc := 2, stack := [.ext (.svPeriod ⟨sid, vid, p.pruningPeriod.getD "PT24H"⟩)], jvmHeap := endInner.jvmHeap } := by
    refine runJvmRes_step_invokestatic prefHooks2 (k + 8) _ _ _ _ _ _ rfl ?_
    change (match Jvm.runJvmRes prefHooks 120
        DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] jh) with
      | some (retVal, endSt) => Sum.inl (some { st0 with pc := 2, stack := [retVal], jvmHeap := endSt.jvmHeap })
      | none => Sum.inr none) = _
    rw [hInner]
  rw [h1]
  exact ⟨_, rfl, hHeap⟩

theorem access_getRoundRectangleSessionValue_equiv (p : PreferencesProtoModel) (sid vid : String)
    (hsid : p.roundRectangleSessionId = some sid) (hvid : p.roundRectangleValueId = some vid)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true) :
    Jvm.runJvm prefHooks2 10 DefaultComposeLifePreferencesKt_access_getRoundRectangleSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) =
    some (.ext (.svRR ⟨sid, vid, resolveRoundRectangle p.roundRectangle⟩)) := by
  obtain ⟨_, h, _⟩ :=
    runJvmRes_access_getRoundRectangleSessionValue p sid vid hsid hvid hsidValid hvidValid {} 10 (by omega)
  exact runJvm_of_runJvmRes h

theorem access_getSyncPeriodSessionValue_equiv (p : PreferencesProtoModel) (sp sid vid : String)
    (hsp : p.syncPeriod = some sp) (hsid : p.syncPeriodSessionId = some sid)
    (hvid : p.syncPeriodValueId = some vid)
    (hspValid : isCanonicalIsoPeriod sp = true)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true) :
    Jvm.runJvm prefHooks2 10 DefaultComposeLifePreferencesKt_access_getPatternCollectionsSynchronizationPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) =
    some (.ext (.svPeriod ⟨sid, vid, sp⟩)) := by
  obtain ⟨_, h, _⟩ := runJvmRes_access_getSyncPeriodSessionValue p sid vid hsid hvid
    (fun sp' hEq => by rw [hsp] at hEq; cases hEq; exact hspValid) hsidValid hvidValid {} 10 (by omega)
  simpa [hsp] using runJvm_of_runJvmRes h

theorem access_getPruningPeriodSessionValue_equiv (p : PreferencesProtoModel) (pp sid vid : String)
    (hpp : p.pruningPeriod = some pp) (hsid : p.pruningPeriodSessionId = some sid)
    (hvid : p.pruningPeriodValueId = some vid)
    (hppValid : isCanonicalIsoPeriod pp = true)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true) :
    Jvm.runJvm prefHooks2 10 DefaultComposeLifePreferencesKt_access_getCellStatePruningPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) =
    some (.ext (.svPeriod ⟨sid, vid, pp⟩)) := by
  obtain ⟨_, h, _⟩ := runJvmRes_access_getPruningPeriodSessionValue p sid vid hsid hvid
    (fun pp' hEq => by rw [hpp] at hEq; cases hEq; exact hppValid) hsidValid hvidValid {} 10 (by omega)
  simpa [hpp] using runJvm_of_runJvmRes h

/-! ### Full `toLoadedComposeLifePreferences` equivalence (arbitrary `qa`, independent tools, all 7 booleans, both shape variants) -/

/-- Pure specification of `toLoadedComposeLifePreferences` for a valid proto. -/
def expectedLoadedPrefs (p : PreferencesProtoModel)
    (rrSid rrVid syncSid syncVid pruneSid pruneVid : String) : LoadedPrefsModel :=
  { quickAccessSettings := (p.quickAccessSettings.filterMap resolveQuickAccessSetting).eraseDups
    algorithmChoice := resolveAlgorithm p.algorithm
    currentShapeType := resolveCurrentShapeType p.currentShapeType
    roundRectangleSessionValue := ⟨rrSid, rrVid, resolveRoundRectangle p.roundRectangle⟩
    darkThemeConfig := resolveDarkThemeConfig p.darkThemeConfig
    disableAGSL := p.disableAGSL
    disableOpenGL := p.disableOpenGL
    doNotKeepProcess := p.doNotKeepProcess
    touchToolConfig := resolveTouchToolConfig p.touchToolConfig
    stylusToolConfig := resolveStylusOrMouseToolConfig p.stylusToolConfig
    mouseToolConfig := resolveStylusOrMouseToolConfig p.mouseToolConfig
    completedClipboardWatchingOnboarding := p.completedClipboardWatchingOnboarding
    enableClipboardWatching := p.enableClipboardWatching
    synchronizePatternCollectionsOnMeteredNetwork := p.synchronizePatternCollectionsOnMeteredNetwork
    syncPeriodSessionValue := ⟨syncSid, syncVid, p.syncPeriod.getD "PT24H"⟩
    enableWindowShapeClipping := p.enableWindowShapeClipping
    pruningPeriodSessionValue := ⟨pruneSid, pruneVid, p.pruningPeriod.getD "PT24H"⟩ }

private def qaLoopHeap (acc : List QuickAccessSettingModel) (rem : List QuickAccessSettingProtoModel) :
    Jvm.JvmHeap PrefExt :=
  { prefWhenMappingsHeap with
    objects := prefWhenMappingsHeap.objects
      |>.push (.instance "java/util/ArrayList" [("elems", .ext (.qaModelSet acc))])
      |>.push (.instance "Iter" [("rem", .ext (.qaProtoIter rem))]) }

private def qaLoopLocals (p : PreferencesProtoModel) (origQa : List QuickAccessSettingProtoModel)
    (last10 last11 last13 last15 last16 : PVal) : Nat → PVal :=
  fun i =>
    if i == 0 then .ext (.prefsProto p)
    else if i == 2 then .ext (.qaList origQa)
    else if i == 4 then .ext (.qaList origQa)
    else if i == 5 then .heapRef 5
    else if i == 7 then .ext (.qaList origQa)
    else if i == 9 then .heapRef 6
    else if i == 10 then last10
    else if i == 11 then last11
    else if i == 13 then last13
    else if i == 15 then last15
    else if i == 16 then last16
    else .i32 0

private theorem runJvmRes_step_locals_eq (hooks : Jvm.JvmHooks PrefExt Unit)
    (fuel : Nat) (prog : List JvmInstr) (pc : Nat) (stk : List PVal)
    (l1 l2 : Nat → PVal) (jh : Jvm.JvmHeap PrefExt) (hEq : ∀ i, l1 i = l2 i) :
    Jvm.runJvmRes hooks fuel prog { pc := pc, stack := stk, locals := l1, jvmHeap := jh, heap := () } =
    Jvm.runJvmRes hooks fuel prog { pc := pc, stack := stk, locals := l2, jvmHeap := jh, heap := () } := by
  have hfun : l1 = l2 := funext hEq
  rw [hfun]

/-- Induction lemma proving the `mapNotNull` loop (PC 22..103) over arbitrary `rem : List QuickAccessSettingProtoModel`,
covering all 13 `QuickAccessSettingProto` enum variants without unfolding `Jvm.stepInstr` inside `simp`. -/
private theorem toLoaded_qa_loop
    (rem : List QuickAccessSettingProtoModel) (acc : List QuickAccessSettingModel)
    (p : PreferencesProtoModel) (origQa : List QuickAccessSettingProtoModel)
    (l10 l11 l13 l15 l16 : PVal) (fuel : Nat) (hf : 38 * rem.length + 5 ≤ fuel) :
    ∃ (remFuel : Nat) (l10' l11' l13' l15' l16' : PVal),
      fuel - (38 * rem.length + 5) ≤ remFuel ∧
      Jvm.runJvmRes prefHooks2 fuel DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 22, stack := [], locals := qaLoopLocals p origQa l10 l11 l13 l15 l16,
          jvmHeap := qaLoopHeap acc rem, heap := () } =
      Jvm.runJvmRes prefHooks2 remFuel DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 103, stack := [], locals := qaLoopLocals p origQa l10' l11' l13' l15' l16',
          jvmHeap := qaLoopHeap (acc ++ rem.filterMap resolveQuickAccessSetting) [], heap := () } := by
  induction rem generalizing acc l10 l11 l13 l15 l16 fuel with
  | nil =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
    simp only [List.filterMap_nil, List.append_nil]
    refine ⟨k + 2, l10, l11, l13, l15, l16, by omega, rfl⟩
  | cons x xs ih =>
    have hfStep : (38 * xs.length + 5) + 38 ≤ fuel := by simp at hf; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfStep
    rw [← Nat.add_assoc]
    have hStep_nonUnknown : ∀ (n : Nat) (y : QuickAccessSettingProtoModel) (q : QuickAccessSettingModel),
        resolveQuickAccessSetting y = some q →
        Jvm.runJvmRes prefHooks2 (n + 38)
          DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
          { pc := 22, stack := [], locals := qaLoopLocals p origQa l10 l11 l13 l15 l16,
            jvmHeap := qaLoopHeap acc (y :: xs), heap := () } =
        Jvm.runJvmRes prefHooks2 n
          DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
          { pc := 22, stack := [],
            locals := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
              (qaLoopLocals p origQa l10 l11 l13 l15 l16)
              10 (.ext (.qaProto y))) 11 (.ext (.qaProto y))) 12 (.i32 0))
              13 (.ext (.qaProto y))) 14 (.i32 0)) 15 (.ext (.qaProto y))) 16 (.ext (.qa q))) 17 (.i32 0),
            jvmHeap := qaLoopHeap (acc ++ [q]) xs, heap := () } := by
      intro n y q hy
      cases y <;> simp [resolveQuickAccessSetting] at hy <;> subst hy <;> rfl
    cases hres : resolveQuickAccessSetting x with
    | none =>
      have hxUnk : x = .unknown := by
        cases x <;> simp [resolveQuickAccessSetting] at hres ⊢
      subst hxUnk
      have hStep :
          Jvm.runJvmRes prefHooks2 ((k + (38 * xs.length + 5)) + 38)
            DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
            { pc := 22, stack := [], locals := qaLoopLocals p origQa l10 l11 l13 l15 l16,
              jvmHeap := qaLoopHeap acc (.unknown :: xs), heap := () } =
          Jvm.runJvmRes prefHooks2 ((k + (38 * xs.length + 5)) + 8)
            DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
            { pc := 22, stack := [],
              locals := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (qaLoopLocals p origQa l10 l11 l13 l15 l16)
                10 (.ext (.qaProto .unknown))) 11 (.ext (.qaProto .unknown))) 12 (.i32 0))
                13 (.ext (.qaProto .unknown))) 14 (.i32 0)) 15 (.ext (.qaProto .unknown)),
              jvmHeap := qaLoopHeap acc xs, heap := () } := rfl
      have hLocEq : ∀ i,
          setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (qaLoopLocals p origQa l10 l11 l13 l15 l16)
            10 (.ext (.qaProto .unknown))) 11 (.ext (.qaProto .unknown))) 12 (.i32 0))
            13 (.ext (.qaProto .unknown))) 14 (.i32 0)) 15 (.ext (.qaProto .unknown)) i =
          qaLoopLocals p origQa (.ext (.qaProto .unknown)) (.ext (.qaProto .unknown)) (.ext (.qaProto .unknown)) (.ext (.qaProto .unknown)) l16 i := by
        intro i
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => rfl
        | _ + 18 => rfl
      rw [hStep, runJvmRes_step_locals_eq _ _ _ _ _ _ _ _ hLocEq]
      obtain ⟨remFuel, l10', l11', l13', l15', l16', hRem, hTail⟩ :=
        ih acc (.ext (.qaProto .unknown)) (.ext (.qaProto .unknown)) (.ext (.qaProto .unknown)) (.ext (.qaProto .unknown)) l16
          ((k + (38 * xs.length + 5)) + 8) (by omega)
      refine ⟨remFuel, l10', l11', l13', l15', l16', by simp; omega, ?_⟩
      simpa [List.filterMap, resolveQuickAccessSetting] using hTail
    | some q =>
      have hLocEq : ∀ i,
          setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
            (qaLoopLocals p origQa l10 l11 l13 l15 l16)
            10 (.ext (.qaProto x))) 11 (.ext (.qaProto x))) 12 (.i32 0))
            13 (.ext (.qaProto x))) 14 (.i32 0)) 15 (.ext (.qaProto x))) 16 (.ext (.qa q))) 17 (.i32 0) i =
          qaLoopLocals p origQa (.ext (.qaProto x)) (.ext (.qaProto x)) (.ext (.qaProto x)) (.ext (.qaProto x)) (.ext (.qa q)) i := by
        intro i
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => rfl
        | _ + 18 => rfl
      rw [hStep_nonUnknown _ x q hres, runJvmRes_step_locals_eq _ _ _ _ _ _ _ _ hLocEq]
      obtain ⟨remFuel, l10', l11', l13', l15', l16', hRem, hTail⟩ :=
        ih (acc ++ [q]) (.ext (.qaProto x)) (.ext (.qaProto x)) (.ext (.qaProto x)) (.ext (.qaProto x)) (.ext (.qa q))
          (k + (38 * xs.length + 5)) (by omega)
      refine ⟨remFuel, l10', l11', l13', l15', l16', by simp; omega, ?_⟩
      simpa [List.filterMap, hres, List.append_assoc] using hTail

private def toLoadedLoc10 (p : PreferencesProtoModel) (qas : List QuickAccessSettingModel)
    (origQa : List QuickAccessSettingProtoModel) (l10 l11 l13 l15 l16 : PVal) : Nat → PVal :=
  let loc0 := qaLoopLocals p origQa l10 l11 l13 l15 l16
  let loc1 := setLocal loc0 1 (.ext (.qaModelSet qas.eraseDups))
  let loc2 := setLocal (setLocal loc1 3 (.ext (.algProto p.algorithm))) 2 (.ext (.alg (resolveAlgorithm p.algorithm)))
  let loc3 := setLocal (setLocal loc2 4 (.ext (.shapeTypeProto p.currentShapeType))) 3 (.ext (.shapeType (resolveCurrentShapeType p.currentShapeType)))
  let loc4 := setLocal (setLocal loc3 5 (.ext (.darkProto p.darkThemeConfig))) 4 (.ext (.dark (resolveDarkThemeConfig p.darkThemeConfig)))
  let loc7 := setLocal (setLocal (setLocal loc4 5 (.bool p.disableAGSL)) 6 (.bool p.disableOpenGL)) 7 (.bool p.doNotKeepProcess)
  let loc8 := setLocal (setLocal loc7 9 (.ext (.toolProto p.touchToolConfig))) 8 (.ext (.tool (resolveTouchToolConfig p.touchToolConfig)))
  let loc9 := setLocal (setLocal loc8 10 (.ext (.toolProto p.stylusToolConfig))) 9 (.ext (.tool (resolveStylusOrMouseToolConfig p.stylusToolConfig)))
  setLocal (setLocal loc9 11 (.ext (.toolProto p.mouseToolConfig))) 10 (.ext (.tool (resolveStylusOrMouseToolConfig p.mouseToolConfig)))

private theorem toLoaded_body_enums (p : PreferencesProtoModel)
    (qas : List QuickAccessSettingModel) (origQa : List QuickAccessSettingProtoModel)
    (l10 l11 l13 l15 l16 : PVal) (n : Nat) :
    Jvm.runJvmRes prefHooks2 (n + 87) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      { pc := 103, stack := [], locals := qaLoopLocals p origQa l10 l11 l13 l15 l16,
        jvmHeap := qaLoopHeap qas [], heap := () } =
    Jvm.runJvmRes prefHooks2 n DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      { pc := 283, stack := [], locals := toLoadedLoc10 p qas origQa l10 l11 l13 l15 l16,
        jvmHeap := qaLoopHeap qas [], heap := () } := by
  let loc0 := qaLoopLocals p origQa l10 l11 l13 l15 l16
  let loc1 := setLocal loc0 1 (.ext (.qaModelSet qas.eraseDups))
  have h1 : ∀ m, Jvm.runJvmRes prefHooks2 (m + 7) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      { pc := 103, stack := [], locals := loc0, jvmHeap := qaLoopHeap qas [], heap := () } =
      Jvm.runJvmRes prefHooks2 m DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 110, stack := [], locals := loc1, jvmHeap := qaLoopHeap qas [], heap := () } := fun _ => rfl
  let loc2 := setLocal (setLocal loc1 3 (.ext (.algProto p.algorithm))) 2 (.ext (.alg (resolveAlgorithm p.algorithm)))
  have h2 : ∀ m, Jvm.runJvmRes prefHooks2 (m + 12) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      { pc := 110, stack := [], locals := loc1, jvmHeap := qaLoopHeap qas [], heap := () } =
      Jvm.runJvmRes prefHooks2 m DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 138, stack := [], locals := loc2, jvmHeap := qaLoopHeap qas [], heap := () } := by
    intro m
    cases p with
    | mk alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases alg <;> rfl
  let loc3 := setLocal (setLocal loc2 4 (.ext (.shapeTypeProto p.currentShapeType))) 3 (.ext (.shapeType (resolveCurrentShapeType p.currentShapeType)))
  have h3 : ∀ m, Jvm.runJvmRes prefHooks2 (m + 11) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      { pc := 138, stack := [], locals := loc2, jvmHeap := qaLoopHeap qas [], heap := () } =
      Jvm.runJvmRes prefHooks2 m DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 156, stack := [], locals := loc3, jvmHeap := qaLoopHeap qas [], heap := () } := by
    intro m
    cases p with
    | mk _ cst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases cst <;> rfl
  let loc4 := setLocal (setLocal loc3 5 (.ext (.darkProto p.darkThemeConfig))) 4 (.ext (.dark (resolveDarkThemeConfig p.darkThemeConfig)))
  have h4 : ∀ m, Jvm.runJvmRes prefHooks2 (m + 12) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      { pc := 156, stack := [], locals := loc3, jvmHeap := qaLoopHeap qas [], heap := () } =
      Jvm.runJvmRes prefHooks2 m DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 181, stack := [], locals := loc4, jvmHeap := qaLoopHeap qas [], heap := () } := by
    intro m
    cases p with
    | mk _ _ _ _ _ darkCfg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases darkCfg <;> rfl
  let loc7 := setLocal (setLocal (setLocal loc4 5 (.bool p.disableAGSL)) 6 (.bool p.disableOpenGL)) 7 (.bool p.doNotKeepProcess)
  have h5 : ∀ m, Jvm.runJvmRes prefHooks2 (m + 9) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      { pc := 181, stack := [], locals := loc4, jvmHeap := qaLoopHeap qas [], heap := () } =
      Jvm.runJvmRes prefHooks2 m DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 190, stack := [], locals := loc7, jvmHeap := qaLoopHeap qas [], heap := () } := fun _ => rfl
  let loc8 := setLocal (setLocal loc7 9 (.ext (.toolProto p.touchToolConfig))) 8 (.ext (.tool (resolveTouchToolConfig p.touchToolConfig)))
  have h6 : ∀ m, Jvm.runJvmRes prefHooks2 (m + 12) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      { pc := 190, stack := [], locals := loc7, jvmHeap := qaLoopHeap qas [], heap := () } =
      Jvm.runJvmRes prefHooks2 m DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 221, stack := [], locals := loc8, jvmHeap := qaLoopHeap qas [], heap := () } := by
    intro m
    cases p with
    | mk _ _ _ _ _ _ _ _ _ _ tTouch _ _ _ _ _ _ _ _ _ _ _ _ => cases tTouch <;> rfl
  let loc9 := setLocal (setLocal loc8 10 (.ext (.toolProto p.stylusToolConfig))) 9 (.ext (.tool (resolveStylusOrMouseToolConfig p.stylusToolConfig)))
  have h7 : ∀ m, Jvm.runJvmRes prefHooks2 (m + 12) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      { pc := 221, stack := [], locals := loc8, jvmHeap := qaLoopHeap qas [], heap := () } =
      Jvm.runJvmRes prefHooks2 m DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 252, stack := [], locals := loc9, jvmHeap := qaLoopHeap qas [], heap := () } := by
    intro m
    cases p with
    | mk _ _ _ _ _ _ _ _ _ _ _ tStylus _ _ _ _ _ _ _ _ _ _ _ => cases tStylus <;> rfl
  let loc10 := setLocal (setLocal loc9 11 (.ext (.toolProto p.mouseToolConfig))) 10 (.ext (.tool (resolveStylusOrMouseToolConfig p.mouseToolConfig)))
  have h8 : ∀ m, Jvm.runJvmRes prefHooks2 (m + 12) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      { pc := 252, stack := [], locals := loc9, jvmHeap := qaLoopHeap qas [], heap := () } =
      Jvm.runJvmRes prefHooks2 m DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 283, stack := [], locals := loc10, jvmHeap := qaLoopHeap qas [], heap := () } := by
    intro m
    cases p with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ tMouse _ _ _ _ _ _ _ _ _ _ => cases tMouse <;> rfl
  rw [show n + 87 = (n + 80) + 7 by omega, h1,
      show n + 80 = (n + 68) + 12 by omega, h2,
      show n + 68 = (n + 57) + 11 by omega, h3,
      show n + 57 = (n + 45) + 12 by omega, h4,
      show n + 45 = (n + 36) + 9 by omega, h5,
      show n + 36 = (n + 24) + 12 by omega, h6,
      show n + 24 = (n + 12) + 12 by omega, h7,
      h8]
  rfl

set_option maxHeartbeats 600000 in
/-- Step through the post-loop straight-line body of `toLoadedComposeLifePreferences` (PC 103..end),
quantifying over all enum variants (`alg`, `cst`, `darkCfg`, independent `tTouch`/`tStylus`/`tMouse`)
and all 7 boolean flags simultaneously. -/
private theorem toLoaded_body (p : PreferencesProtoModel)
    (rrSid rrVid syncSid syncVid pruneSid pruneVid : String)
    (hrrSid : p.roundRectangleSessionId = some rrSid) (hrrVid : p.roundRectangleValueId = some rrVid)
    (hsyncSid : p.syncPeriodSessionId = some syncSid) (hsyncVid : p.syncPeriodValueId = some syncVid)
    (hpruneSid : p.pruningPeriodSessionId = some pruneSid) (hpruneVid : p.pruningPeriodValueId = some pruneVid)
    (hspValid : ∀ sp, p.syncPeriod = some sp → isCanonicalIsoPeriod sp = true)
    (hppValid : ∀ pp, p.pruningPeriod = some pp → isCanonicalIsoPeriod pp = true)
    (hrrSidV : isCanonicalUuid rrSid = true) (hrrVidV : isCanonicalUuid rrVid = true)
    (hsyncSidV : isCanonicalUuid syncSid = true) (hsyncVidV : isCanonicalUuid syncVid = true)
    (hpruneSidV : isCanonicalUuid pruneSid = true) (hpruneVidV : isCanonicalUuid pruneVid = true)
    (qas : List QuickAccessSettingModel) (origQa : List QuickAccessSettingProtoModel)
    (l10 l11 l13 l15 l16 : PVal) (fuel : Nat) (hf : 130 ≤ fuel) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks2 fuel DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 103, stack := [], locals := qaLoopLocals p origQa l10 l11 l13 l15 l16,
          jvmHeap := qaLoopHeap qas [], heap := () } =
      some (.ext (.loadedPrefs {
        expectedLoadedPrefs p rrSid rrVid syncSid syncVid pruneSid pruneVid with
        quickAccessSettings := qas.eraseDups }), endSt) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  let loc10 := toLoadedLoc10 p qas origQa l10 l11 l13 l15 l16
  let loc14 := setLocal (setLocal (setLocal (setLocal loc10
    11 (.bool p.completedClipboardWatchingOnboarding))
    12 (.bool p.enableClipboardWatching))
    13 (.bool p.synchronizePatternCollectionsOnMeteredNetwork))
    14 (.bool p.enableWindowShapeClipping)
  let jhA : Jvm.JvmHeap PrefExt := { qaLoopHeap qas [] with
    objects := (qaLoopHeap qas []).objects.push (.instance "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" []) }
  let stkRR : List PVal :=
    [.ext (.shapeType (resolveCurrentShapeType p.currentShapeType)),
     .ext (.alg (resolveAlgorithm p.algorithm)),
     .ext (.qaModelSet qas.eraseDups), .heapRef 7, .heapRef 7]
  have h9 : ∀ n, Jvm.runJvmRes prefHooks2 (n + 19) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      { pc := 283, stack := [], locals := loc10, jvmHeap := qaLoopHeap qas [], heap := () } =
      Jvm.runJvmRes prefHooks2 n DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 302, stack := .ext (.prefsProto p) :: stkRR, locals := loc14, jvmHeap := jhA, heap := () } := fun _ => rfl
  obtain ⟨endRR, hRR, hRRHeap⟩ :=
    runJvmRes_getRoundRectangleSessionValue p rrSid rrVid hrrSid hrrVid hrrSidV hrrVidV jhA 120 (by omega) (.inr rfl)
  let rrSv : PrefSessionValue RoundRectangleModel := ⟨rrSid, rrVid, resolveRoundRectangle p.roundRectangle⟩
  have h10 : Jvm.runJvmRes prefHooks2 (k + 24) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      { pc := 302, stack := .ext (.prefsProto p) :: stkRR, locals := loc14, jvmHeap := jhA, heap := () } =
      Jvm.runJvmRes prefHooks2 (k + 23) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 303, stack := .ext (.svRR rrSv) :: stkRR, locals := loc14, jvmHeap := endRR.jvmHeap, heap := () } := by
    refine runJvmRes_step_invokestatic prefHooks2 (k + 23) _ _ _ _ _ _ rfl ?_
    change (match Jvm.runJvmRes prefHooks 120 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] jhA) with
      | some (retVal, endSt) =>
        Sum.inl (some ({ pc := 303, stack := retVal :: stkRR, locals := loc14, jvmHeap := endSt.jvmHeap, heap := () } : PState))
      | none => Sum.inr none) = _
    rw [hRR]
  let stkSync : List PVal :=
    [.bool p.synchronizePatternCollectionsOnMeteredNetwork,
     .bool p.enableClipboardWatching,
     .bool p.completedClipboardWatchingOnboarding,
     .ext (.tool (resolveStylusOrMouseToolConfig p.mouseToolConfig)),
     .ext (.tool (resolveStylusOrMouseToolConfig p.stylusToolConfig)),
     .ext (.tool (resolveTouchToolConfig p.touchToolConfig)),
     .bool p.doNotKeepProcess, .bool p.disableOpenGL, .bool p.disableAGSL,
     .ext (.dark (resolveDarkThemeConfig p.darkThemeConfig)),
     .ext (.svRR rrSv)] ++ stkRR
  have h11 : ∀ n, Jvm.runJvmRes prefHooks2 (n + 11) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      { pc := 303, stack := .ext (.svRR rrSv) :: stkRR, locals := loc14, jvmHeap := endRR.jvmHeap, heap := () } =
      Jvm.runJvmRes prefHooks2 n DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 314, stack := .ext (.prefsProto p) :: stkSync, locals := loc14, jvmHeap := endRR.jvmHeap, heap := () } := fun _ => rfl
  obtain ⟨endSync, hSync, hSyncHeap⟩ :=
    runJvmRes_getSyncPeriodSessionValue p syncSid syncVid hsyncSid hsyncVid hspValid hsyncSidV hsyncVidV
      endRR.jvmHeap 120 (by omega) (.inr (by rw [hRRHeap]; rfl))
  let syncSv : PrefSessionValue String := ⟨syncSid, syncVid, p.syncPeriod.getD "PT24H"⟩
  have h12 : Jvm.runJvmRes prefHooks2 (k + 12) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      { pc := 314, stack := .ext (.prefsProto p) :: stkSync, locals := loc14, jvmHeap := endRR.jvmHeap, heap := () } =
      Jvm.runJvmRes prefHooks2 (k + 11) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 315, stack := .ext (.svPeriod syncSv) :: stkSync, locals := loc14, jvmHeap := endSync.jvmHeap, heap := () } := by
    refine runJvmRes_step_invokestatic prefHooks2 (k + 11) _ _ _ _ _ _ rfl ?_
    change (match Jvm.runJvmRes prefHooks 120
        DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] endRR.jvmHeap) with
      | some (retVal, endSt) =>
        Sum.inl (some ({ pc := 315, stack := retVal :: stkSync, locals := loc14, jvmHeap := endSt.jvmHeap, heap := () } : PState))
      | none => Sum.inr none) = _
    rw [hSync]
  let stkPrune : List PVal := .bool p.enableWindowShapeClipping :: .ext (.svPeriod syncSv) :: stkSync
  have h13 : ∀ n, Jvm.runJvmRes prefHooks2 (n + 2) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      { pc := 315, stack := .ext (.svPeriod syncSv) :: stkSync, locals := loc14, jvmHeap := endSync.jvmHeap, heap := () } =
      Jvm.runJvmRes prefHooks2 n DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 317, stack := .ext (.prefsProto p) :: stkPrune, locals := loc14, jvmHeap := endSync.jvmHeap, heap := () } := fun _ => rfl
  obtain ⟨endPrune, hPrune, hPruneHeap⟩ :=
    runJvmRes_getPruningPeriodSessionValue p pruneSid pruneVid hpruneSid hpruneVid hppValid hpruneSidV hpruneVidV
      endSync.jvmHeap 120 (by omega) (.inr (by rw [hSyncHeap, hRRHeap]; rfl))
  let pruneSv : PrefSessionValue String := ⟨pruneSid, pruneVid, p.pruningPeriod.getD "PT24H"⟩
  have h14 : Jvm.runJvmRes prefHooks2 (k + 9) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      { pc := 317, stack := .ext (.prefsProto p) :: stkPrune, locals := loc14, jvmHeap := endSync.jvmHeap, heap := () } =
      Jvm.runJvmRes prefHooks2 (k + 8) DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 318, stack := .ext (.svPeriod pruneSv) :: stkPrune, locals := loc14, jvmHeap := endPrune.jvmHeap, heap := () } := by
    refine runJvmRes_step_invokestatic prefHooks2 (k + 8) _ _ _ _ _ _ rfl ?_
    change (match Jvm.runJvmRes prefHooks 120
        DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] endSync.jvmHeap) with
      | some (retVal, endSt) =>
        Sum.inl (some ({ pc := 318, stack := retVal :: stkPrune, locals := loc14, jvmHeap := endSt.jvmHeap, heap := () } : PState))
      | none => Sum.inr none) = _
    rw [hPrune]
  rw [show k + 130 = (k + 43) + 87 by omega, toLoaded_body_enums,
      show k + 43 = (k + 24) + 19 by omega, h9,
      h10,
      show k + 23 = (k + 12) + 11 by omega, h11,
      h12,
      show k + 11 = (k + 9) + 2 by omega, h13,
      h14]
  have hBool : ∀ (b : Bool), ((if b = true then (1 : UInt32) else 0) != 0) = b := fun b => by cases b <;> rfl
  let expectedLp : LoadedPrefsModel := {
    quickAccessSettings := qas.eraseDups
    algorithmChoice := resolveAlgorithm p.algorithm
    currentShapeType := resolveCurrentShapeType p.currentShapeType
    roundRectangleSessionValue := rrSv
    darkThemeConfig := resolveDarkThemeConfig p.darkThemeConfig
    disableAGSL := p.disableAGSL
    disableOpenGL := p.disableOpenGL
    doNotKeepProcess := p.doNotKeepProcess
    touchToolConfig := resolveTouchToolConfig p.touchToolConfig
    stylusToolConfig := resolveStylusOrMouseToolConfig p.stylusToolConfig
    mouseToolConfig := resolveStylusOrMouseToolConfig p.mouseToolConfig
    completedClipboardWatchingOnboarding := p.completedClipboardWatchingOnboarding
    enableClipboardWatching := p.enableClipboardWatching
    synchronizePatternCollectionsOnMeteredNetwork := p.synchronizePatternCollectionsOnMeteredNetwork
    syncPeriodSessionValue := syncSv
    enableWindowShapeClipping := p.enableWindowShapeClipping
    pruningPeriodSessionValue := pruneSv
  }
  have hStep318_gen : ∀ (desc : String), desc = loadedPrefsInitDesc →
      Jvm.stepInstr prefHooks2
        (.invokespecial "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" "<init>" desc)
        { pc := 318, stack := .ext (.svPeriod pruneSv) :: stkPrune, locals := loc14, jvmHeap := endPrune.jvmHeap, heap := () } =
      Sum.inl (some { pc := 319, stack := [.ext (.loadedPrefs expectedLp)], locals := loc14, jvmHeap := endPrune.jvmHeap, heap := () }) := by
    intro desc hDesc
    have hInst7 : endPrune.jvmHeap.get? 7 =
        some (.instance "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" []) := by
      rw [hPruneHeap, hSyncHeap, hRRHeap]; rfl
    have hraw :
        Jvm.stepInstr prefHooks2
          (.invokespecial "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" "<init>" desc)
          { pc := 318, stack := .ext (.svPeriod pruneSv) :: stkPrune, locals := loc14, jvmHeap := endPrune.jvmHeap, heap := () } =
        if ((desc == loadedPrefsInitDesc) && (match endPrune.jvmHeap.get? 7 with
            | some (.instance c _) => c == "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences"
            | _ => false)) = true then
          let lp : LoadedPrefsModel := {
            quickAccessSettings := qas.eraseDups
            algorithmChoice := resolveAlgorithm p.algorithm
            currentShapeType := resolveCurrentShapeType p.currentShapeType
            roundRectangleSessionValue := rrSv
            darkThemeConfig := resolveDarkThemeConfig p.darkThemeConfig
            disableAGSL := (if p.disableAGSL = true then (1 : UInt32) else 0) != 0
            disableOpenGL := (if p.disableOpenGL = true then (1 : UInt32) else 0) != 0
            doNotKeepProcess := (if p.doNotKeepProcess = true then (1 : UInt32) else 0) != 0
            touchToolConfig := resolveTouchToolConfig p.touchToolConfig
            stylusToolConfig := resolveStylusOrMouseToolConfig p.stylusToolConfig
            mouseToolConfig := resolveStylusOrMouseToolConfig p.mouseToolConfig
            completedClipboardWatchingOnboarding := (if p.completedClipboardWatchingOnboarding = true then (1 : UInt32) else 0) != 0
            enableClipboardWatching := (if p.enableClipboardWatching = true then (1 : UInt32) else 0) != 0
            synchronizePatternCollectionsOnMeteredNetwork := (if p.synchronizePatternCollectionsOnMeteredNetwork = true then (1 : UInt32) else 0) != 0
            syncPeriodSessionValue := syncSv
            enableWindowShapeClipping := (if p.enableWindowShapeClipping = true then (1 : UInt32) else 0) != 0
            pruningPeriodSessionValue := pruneSv
          }
          Sum.inl (some { pc := 319, stack := [.ext (.loadedPrefs lp)], locals := loc14, jvmHeap := endPrune.jvmHeap, heap := () })
        else Sum.inr none := rfl
    rw [hraw, hDesc, hInst7]
    simp only [beq_self_eq_true, Bool.and_self, hBool, ↓reduceIte, expectedLp]
  have hDescEq :
      "(Ljava/util/Set;Lcom/alexvanyo/composelife/preferences/AlgorithmType;Lcom/alexvanyo/composelife/preferences/CurrentShapeType;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;ZZZLcom/alexvanyo/composelife/preferences/ToolConfig;Lcom/alexvanyo/composelife/preferences/ToolConfig;Lcom/alexvanyo/composelife/preferences/ToolConfig;ZZZLcom/alexvanyo/composelife/sessionvalue/SessionValue;ZLcom/alexvanyo/composelife/sessionvalue/SessionValue;)V" =
      loadedPrefsInitDesc := rfl
  refine ⟨{ pc := 319, stack := [.ext (.loadedPrefs expectedLp)], locals := loc14, jvmHeap := endPrune.jvmHeap, heap := () }, ?_⟩
  rw [Jvm.runJvmRes_nonbranch prefHooks2 (k + 7) _ _ _ rfl rfl, hStep318_gen _ hDescEq]
  rfl

private theorem runJvmRes_toLoadedComposeLifePreferences (p : PreferencesProtoModel)
    (rrSid rrVid syncSid syncVid pruneSid pruneVid : String)
    (hrrSid : p.roundRectangleSessionId = some rrSid) (hrrVid : p.roundRectangleValueId = some rrVid)
    (hsyncSid : p.syncPeriodSessionId = some syncSid) (hsyncVid : p.syncPeriodValueId = some syncVid)
    (hpruneSid : p.pruningPeriodSessionId = some pruneSid) (hpruneVid : p.pruningPeriodValueId = some pruneVid)
    (hspValid : ∀ sp, p.syncPeriod = some sp → isCanonicalIsoPeriod sp = true)
    (hppValid : ∀ pp, p.pruningPeriod = some pp → isCanonicalIsoPeriod pp = true)
    (hrrSidV : isCanonicalUuid rrSid = true) (hrrVidV : isCanonicalUuid rrVid = true)
    (hsyncSidV : isCanonicalUuid syncSid = true) (hsyncVidV : isCanonicalUuid syncVid = true)
    (hpruneSidV : isCanonicalUuid pruneSid = true) (hpruneVidV : isCanonicalUuid pruneVid = true) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks2 (38 * p.quickAccessSettings.length + 170)
        DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] prefWhenMappingsHeap) =
      some (.ext (.loadedPrefs (expectedLoadedPrefs p rrSid rrVid syncSid syncVid pruneSid pruneVid)), endSt) := by
  let st0 := initPrefJvmState [(0, .ext (.prefsProto p))] prefWhenMappingsHeap
  have hPrologue :
      Jvm.runJvmRes prefHooks2 (38 * p.quickAccessSettings.length + 170)
        DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog st0 =
      Jvm.runJvmRes prefHooks2 (38 * p.quickAccessSettings.length + 148)
        DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
        { pc := 22, stack := [],
          locals := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
            2 (.ext (.qaList p.quickAccessSettings))) 3 (.i32 0)) 4 (.ext (.qaList p.quickAccessSettings)))
            5 (.heapRef 5)) 6 (.i32 0)) 7 (.ext (.qaList p.quickAccessSettings))) 8 (.i32 0)) 9 (.heapRef 6),
          jvmHeap := qaLoopHeap [] p.quickAccessSettings, heap := () } := rfl
  have hLocEq : ∀ i,
      setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
        2 (.ext (.qaList p.quickAccessSettings))) 3 (.i32 0)) 4 (.ext (.qaList p.quickAccessSettings)))
        5 (.heapRef 5)) 6 (.i32 0)) 7 (.ext (.qaList p.quickAccessSettings))) 8 (.i32 0)) 9 (.heapRef 6) i =
      qaLoopLocals p p.quickAccessSettings (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) i := by
    intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => rfl
    | _ + 18 => rfl
  obtain ⟨remFuel, l10', l11', l13', l15', l16', hRem, hLoop⟩ :=
    toLoaded_qa_loop p.quickAccessSettings [] p p.quickAccessSettings (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0)
      (38 * p.quickAccessSettings.length + 148) (by omega)
  obtain ⟨endSt, hBody⟩ :=
    toLoaded_body p rrSid rrVid syncSid syncVid pruneSid pruneVid
      hrrSid hrrVid hsyncSid hsyncVid hpruneSid hpruneVid hspValid hppValid
      hrrSidV hrrVidV hsyncSidV hsyncVidV hpruneSidV hpruneVidV
      (p.quickAccessSettings.filterMap resolveQuickAccessSetting) p.quickAccessSettings
      l10' l11' l13' l15' l16' remFuel (by omega)
  refine ⟨endSt, ?_⟩
  rw [hPrologue, runJvmRes_step_locals_eq _ _ _ _ _ _ _ _ hLocEq, hLoop]
  simpa [expectedLoadedPrefs] using hBody

/-- Master theorem for `toLoadedComposeLifePreferences`: universally quantifies over arbitrary
`p : PreferencesProtoModel` (independent touch/stylus/mouse tools, all 7 booleans, both
`CurrentShapeTypeProto` variants, arbitrary `quickAccessSettings` list covering all 13 enum arms,
and optional `roundRectangle`/`syncPeriod`/`pruningPeriod`). -/
theorem toLoadedComposeLifePreferences_equiv (p : PreferencesProtoModel)
    (rrSid rrVid syncSid syncVid pruneSid pruneVid : String)
    (hrrSid : p.roundRectangleSessionId = some rrSid) (hrrVid : p.roundRectangleValueId = some rrVid)
    (hsyncSid : p.syncPeriodSessionId = some syncSid) (hsyncVid : p.syncPeriodValueId = some syncVid)
    (hpruneSid : p.pruningPeriodSessionId = some pruneSid) (hpruneVid : p.pruningPeriodValueId = some pruneVid)
    (hspValid : ∀ sp, p.syncPeriod = some sp → isCanonicalIsoPeriod sp = true)
    (hppValid : ∀ pp, p.pruningPeriod = some pp → isCanonicalIsoPeriod pp = true)
    (hrrSidV : isCanonicalUuid rrSid = true) (hrrVidV : isCanonicalUuid rrVid = true)
    (hsyncSidV : isCanonicalUuid syncSid = true) (hsyncVidV : isCanonicalUuid syncVid = true)
    (hpruneSidV : isCanonicalUuid pruneSid = true) (hpruneVidV : isCanonicalUuid pruneVid = true) :
    Jvm.runJvm prefHooks2 (38 * p.quickAccessSettings.length + 170)
      DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] prefWhenMappingsHeap) =
    some (.ext (.loadedPrefs (expectedLoadedPrefs p rrSid rrVid syncSid syncVid pruneSid pruneVid))) := by
  obtain ⟨_, hAll⟩ :=
    runJvmRes_toLoadedComposeLifePreferences p rrSid rrVid syncSid syncVid pruneSid pruneVid
      hrrSid hrrVid hsyncSid hsyncVid hpruneSid hpruneVid hspValid hppValid
      hrrSidV hrrVidV hsyncSidV hsyncVidV hpruneSidV hpruneVidV
  exact runJvm_of_runJvmRes hAll

/-- Verifies `access$toLoadedComposeLifePreferences` by dispatching directly to the real lifted
`DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog` bytecode (no stub). -/
theorem access_toLoadedComposeLifePreferences_equiv (p : PreferencesProtoModel)
    (rrSid rrVid syncSid syncVid pruneSid pruneVid : String)
    (hrrSid : p.roundRectangleSessionId = some rrSid) (hrrVid : p.roundRectangleValueId = some rrVid)
    (hsyncSid : p.syncPeriodSessionId = some syncSid) (hsyncVid : p.syncPeriodValueId = some syncVid)
    (hpruneSid : p.pruningPeriodSessionId = some pruneSid) (hpruneVid : p.pruningPeriodValueId = some pruneVid)
    (hspValid : ∀ sp, p.syncPeriod = some sp → isCanonicalIsoPeriod sp = true)
    (hppValid : ∀ pp, p.pruningPeriod = some pp → isCanonicalIsoPeriod pp = true)
    (hrrSidV : isCanonicalUuid rrSid = true) (hrrVidV : isCanonicalUuid rrVid = true)
    (hsyncSidV : isCanonicalUuid syncSid = true) (hsyncVidV : isCanonicalUuid syncVid = true)
    (hpruneSidV : isCanonicalUuid pruneSid = true) (hpruneVidV : isCanonicalUuid pruneVid = true) :
    Jvm.runJvm (mkPrefHooks3 prefResolveProg (38 * p.quickAccessSettings.length + 170) 120) 10
      DefaultComposeLifePreferencesKt_access_toLoadedComposeLifePreferences_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] prefWhenMappingsHeap) =
    some (.ext (.loadedPrefs (expectedLoadedPrefs p rrSid rrVid syncSid syncVid pruneSid pruneVid))) := by
  obtain ⟨endInner, hInner⟩ :=
    runJvmRes_toLoadedComposeLifePreferences p rrSid rrVid syncSid syncVid pruneSid pruneVid
      hrrSid hrrVid hsyncSid hsyncVid hpruneSid hpruneVid hspValid hppValid
      hrrSidV hrrVidV hsyncSidV hsyncVidV hpruneSidV hpruneVidV
  let hooks := mkPrefHooks3 prefResolveProg (38 * p.quickAccessSettings.length + 170) 120
  let st0 := initPrefJvmState [(0, .ext (.prefsProto p))] prefWhenMappingsHeap
  have hRes :
      Jvm.runJvmRes hooks 10 DefaultComposeLifePreferencesKt_access_toLoadedComposeLifePreferences_prog st0 =
      some (.ext (.loadedPrefs (expectedLoadedPrefs p rrSid rrVid syncSid syncVid pruneSid pruneVid)),
        { st0 with
          pc := 2
          stack := [.ext (.loadedPrefs (expectedLoadedPrefs p rrSid rrVid syncSid syncVid pruneSid pruneVid))]
          jvmHeap := endInner.jvmHeap }) := by
    have h0 : Jvm.runJvmRes hooks 10 DefaultComposeLifePreferencesKt_access_toLoadedComposeLifePreferences_prog st0 =
        Jvm.runJvmRes hooks 9 DefaultComposeLifePreferencesKt_access_toLoadedComposeLifePreferences_prog
          { st0 with pc := 1, stack := [.ext (.prefsProto p)] } := rfl
    rw [h0]
    have h1 : Jvm.runJvmRes hooks 9 DefaultComposeLifePreferencesKt_access_toLoadedComposeLifePreferences_prog
        { st0 with pc := 1, stack := [.ext (.prefsProto p)] } =
        Jvm.runJvmRes hooks 8 DefaultComposeLifePreferencesKt_access_toLoadedComposeLifePreferences_prog
          { st0 with
            pc := 2
            stack := [.ext (.loadedPrefs (expectedLoadedPrefs p rrSid rrVid syncSid syncVid pruneSid pruneVid))]
            jvmHeap := endInner.jvmHeap } := by
      refine runJvmRes_step_invokestatic hooks 8 _ _ _ _ _ _ rfl ?_
      change (match Jvm.runJvmRes prefHooks2 (38 * p.quickAccessSettings.length + 170)
            DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog
            (initPrefJvmState [(0, .ext (.prefsProto p))] prefWhenMappingsHeap) with
        | some (retVal, endSt) =>
          Sum.inl (some { st0 with pc := 2, stack := [retVal], jvmHeap := endSt.jvmHeap })
        | none => Sum.inr none) = _
      rw [hInner]
    rw [h1]; rfl
  exact runJvm_of_runJvmRes hRes

/-! ### `PreferencesProtoTransform` -/

def mkTransformHeap (p : PreferencesProtoModel) (lp : Option LoadedPrefsModel := none) :
    Jvm.JvmHeap PrefExt :=
  let baseFields : List (String × PVal) := [("newPreferencesProto", .ext (.prefsProto p))]
  let fields := match lp with
    | some l => ("previousLoadedComposeLifePreferences", .ext (.loadedPrefs l)) :: baseFields
    | none => baseFields
  { objects := #[.instance "com/alexvanyo/composelife/preferences/PreferencesProtoTransform" fields] }

theorem transform_init_equiv (p : PreferencesProtoModel) (f : PreferencesProtoModel → LoadedPrefsModel) :
    let jh : Jvm.JvmHeap PrefExt :=
      { prefWhenMappingsHeap with
        objects := (prefWhenMappingsHeap.objects.push
          (.instance "com/alexvanyo/composelife/preferences/PreferencesProtoTransform" [])) }
    ∃ endSt,
      Jvm.runJvmRes
        { prefBaseHooks with
          stepInvokeStatic := fun st cls method desc =>
            match cls, method, desc, st.stack with
            | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt",
                "access$toLoadedComposeLifePreferences",
                "(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;",
                .ext (.prefsProto arg) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.loadedPrefs (f arg)) :: rest })
            | _, _, _, _ => prefBaseHooks.stepInvokeStatic st cls method desc }
        25 PreferencesProtoTransform_init_prog
        (initPrefJvmState [(0, .heapRef 5), (1, .ext (.prefsProto p))] jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 5 "newPreferencesProto" = some (.ext (.prefsProto p)) ∧
      getField? endSt.jvmHeap 5 "previousLoadedComposeLifePreferences" = some (.ext (.loadedPrefs (f p))) := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem transform_getNew_equiv (p : PreferencesProtoModel) :
    Jvm.runJvm prefBaseHooks 10 PreferencesProtoTransform_getNewPreferencesProto_prog
      (initPrefJvmState [(0, .heapRef 0)] (mkTransformHeap p)) =
    some (.ext (.prefsProto p)) := by
  rfl

theorem transform_setNew_equiv (p p' : PreferencesProtoModel) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 15 PreferencesProtoTransform_setNewPreferencesProto_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p'))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto p')) := by
  exact ⟨_, rfl, rfl⟩

theorem transform_getPrev_equiv (p : PreferencesProtoModel) (lp : LoadedPrefsModel) :
    Jvm.runJvm prefBaseHooks 10 PreferencesProtoTransform_getPreviousLoadedComposeLifePreferences_prog
      (initPrefJvmState [(0, .heapRef 0)] (mkTransformHeap p (some lp))) =
    some (.ext (.loadedPrefs lp)) := by
  rfl

private def copyDefaultStack (p : PreferencesProtoModel) (mask : UInt32)
    (vAlg : PVal := .null) (vShape : PVal := .null) (vRR : PVal := .null)
    (vRRSess : PVal := .null) (vRRVal : PVal := .null) (vDark : PVal := .null)
    (vQA : PVal := .null) (vDisAgsl : PVal := .i32 0) (vDisGl : PVal := .i32 0)
    (vNoKeep : PVal := .i32 0) (vTouch : PVal := .null) (vStylus : PVal := .null)
    (vMouse : PVal := .null) (vOnb : PVal := .i32 0) (vClip : PVal := .i32 0)
    (vSyncMet : PVal := .i32 0) (vSyncP : PVal := .null) (vSyncSess : PVal := .null)
    (vSyncVal : PVal := .null) (vWinClip : PVal := .i32 0) (vPruneP : PVal := .null)
    (vPruneSess : PVal := .null) (vPruneVal : PVal := .null) : List PVal :=
  [.null, .i32 mask, .null, vPruneVal, vPruneSess, vPruneP, vWinClip, vSyncVal, vSyncSess,
    vSyncP, vSyncMet, vClip, vOnb, vMouse, vStylus, vTouch, vNoKeep, vDisGl, vDisAgsl,
    vQA, vDark, vRRVal, vRRSess, vRR, vShape, vAlg, .ext (.prefsProto p), .heapRef 0]

private theorem step_copyDefault_base (desc : String) (hDesc : desc = prefsCopyDefaultDesc)
    (pc : Nat) (locs : Nat → PVal) (jh : Jvm.JvmHeap PrefExt)
    (p p' : PreferencesProtoModel) (mask : UInt32)
    (vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl vDisGl vNoKeep
     vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal
     vWinClip vPruneP vPruneSess vPruneVal : PVal)
    (hApply : applyPrefsCopyDefault p vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl vDisGl
      vNoKeep vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal vWinClip
      vPruneP vPruneSess vPruneVal .null mask = some p') :
    prefBaseHooks.stepInvokeStatic
      ⟨pc, copyDefaultStack p mask vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl vDisGl
        vNoKeep vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal
        vWinClip vPruneP vPruneSess vPruneVal, locs, jh, ()⟩
      "com/alexvanyo/composelife/preferences/proto/PreferencesProto" "copy$default" desc =
    Sum.inl (some ⟨pc + 1, [.ext (.prefsProto p'), .heapRef 0], locs, jh, ()⟩) := by
  have hraw :
      prefBaseHooks.stepInvokeStatic
        ⟨pc, copyDefaultStack p mask vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl vDisGl
          vNoKeep vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal
          vWinClip vPruneP vPruneSess vPruneVal, locs, jh, ()⟩
        "com/alexvanyo/composelife/preferences/proto/PreferencesProto" "copy$default" desc =
      if (desc == prefsCopyDefaultDesc) = true then
        match applyPrefsCopyDefault p vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl vDisGl
          vNoKeep vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal vWinClip
          vPruneP vPruneSess vPruneVal .null mask with
        | some p'' => Sum.inl (some ⟨pc + 1, [.ext (.prefsProto p''), .heapRef 0], locs, jh, ()⟩)
        | none => Sum.inr none
      else Sum.inr none := rfl
  rw [hraw, hDesc, beq_self_eq_true, hApply]
  rfl

private theorem runJvmRes_copyDefault_step (hooks : Jvm.JvmHooks PrefExt Unit)
    (hStatic : ∀ st, hooks.stepInvokeStatic st
      "com/alexvanyo/composelife/preferences/proto/PreferencesProto" "copy$default" prefsCopyDefaultDesc =
      prefBaseHooks.stepInvokeStatic st
      "com/alexvanyo/composelife/preferences/proto/PreferencesProto" "copy$default" prefsCopyDefaultDesc)
    (fuel pc : Nat) (prog : List JvmInstr) (locs : Nat → PVal) (jh : Jvm.JvmHeap PrefExt)
    (p p' : PreferencesProtoModel) (mask : UInt32)
    (vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl vDisGl vNoKeep
     vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal
     vWinClip vPruneP vPruneSess vPruneVal : PVal)
    (hCopy : prog[pc]? = some (.invokestatic "com/alexvanyo/composelife/preferences/proto/PreferencesProto"
      "copy$default" prefsCopyDefaultDesc))
    (hApply : applyPrefsCopyDefault p vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl vDisGl
      vNoKeep vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal vWinClip
      vPruneP vPruneSess vPruneVal .null mask = some p') :
    Jvm.runJvmRes hooks (fuel + 1) prog
      ⟨pc, copyDefaultStack p mask vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl vDisGl
        vNoKeep vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal
        vWinClip vPruneP vPruneSess vPruneVal, locs, jh, ()⟩ =
    Jvm.runJvmRes hooks fuel prog
      ⟨pc + 1, [.ext (.prefsProto p'), .heapRef 0], locs, jh, ()⟩ := by
  refine runJvmRes_step_invokestatic hooks fuel prog _ _ _ _ _ hCopy ?_
  have hst : Jvm.stepInstr hooks (.invokestatic "com/alexvanyo/composelife/preferences/proto/PreferencesProto"
      "copy$default" prefsCopyDefaultDesc)
      ⟨pc, copyDefaultStack p mask vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl vDisGl
        vNoKeep vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal
        vWinClip vPruneP vPruneSess vPruneVal, locs, jh, ()⟩ =
      prefBaseHooks.stepInvokeStatic
      ⟨pc, copyDefaultStack p mask vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl vDisGl
        vNoKeep vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal
        vWinClip vPruneP vPruneSess vPruneVal, locs, jh, ()⟩
      "com/alexvanyo/composelife/preferences/proto/PreferencesProto" "copy$default" prefsCopyDefaultDesc :=
    hStatic _
  rw [hst]
  exact step_copyDefault_base prefsCopyDefaultDesc rfl pc locs jh p p' mask
    vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl vDisGl vNoKeep
    vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal
    vWinClip vPruneP vPruneSess vPruneVal hApply

private theorem hStatic_prefBase : ∀ st, prefBaseHooks.stepInvokeStatic st
    "com/alexvanyo/composelife/preferences/proto/PreferencesProto" "copy$default" prefsCopyDefaultDesc =
    prefBaseHooks.stepInvokeStatic st
    "com/alexvanyo/composelife/preferences/proto/PreferencesProto" "copy$default" prefsCopyDefaultDesc :=
  fun _ => rfl

private theorem hStatic_prefHooks : ∀ st, prefHooks.stepInvokeStatic st
    "com/alexvanyo/composelife/preferences/proto/PreferencesProto" "copy$default" prefsCopyDefaultDesc =
    prefBaseHooks.stepInvokeStatic st
    "com/alexvanyo/composelife/preferences/proto/PreferencesProto" "copy$default" prefsCopyDefaultDesc :=
  fun _ => rfl

private theorem hStatic_prefHooks3 : ∀ st, prefHooks3.stepInvokeStatic st
    "com/alexvanyo/composelife/preferences/proto/PreferencesProto" "copy$default" prefsCopyDefaultDesc =
    prefBaseHooks.stepInvokeStatic st
    "com/alexvanyo/composelife/preferences/proto/PreferencesProto" "copy$default" prefsCopyDefaultDesc :=
  fun _ => rfl

theorem transform_setAlgorithmChoice_equiv (p : PreferencesProtoModel) (a : AlgorithmTypeModel) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 80 PreferencesProtoTransform_setAlgorithmChoice_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.alg a))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with algorithm := a.toProto })) := by
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .ext (.alg a))] (mkTransformHeap p)
  have hPre : ∃ k, (k + 3 ≤ 80) ∧ ∀ n, Jvm.runJvmRes prefBaseHooks (n + (80 - (k + 3))) PreferencesProtoTransform_setAlgorithmChoice_prog st0 =
      Jvm.runJvmRes prefBaseHooks n PreferencesProtoTransform_setAlgorithmChoice_prog
        ⟨64, copyDefaultStack p 16777214 (vAlg := .ext (.algProto a.toProto)),
          setLocal st0.locals 2 (.ext (.alg a)), mkTransformHeap p, ()⟩ := by
    cases a with
    | hashLife => exact ⟨38, by omega, fun _ => rfl⟩
    | leanHashLife => exact ⟨34, by omega, fun _ => rfl⟩
    | flatLeanHashLife => exact ⟨30, by omega, fun _ => rfl⟩
    | naive => exact ⟨26, by omega, fun _ => rfl⟩
  obtain ⟨k, hk, hPre⟩ := hPre
  have hSplit : (80 : Nat) = (k + 3) + (80 - (k + 3)) := by omega
  rw [hSplit, hPre (k + 3), runJvmRes_copyDefault_step prefBaseHooks hStatic_prefBase (k + 2) 64 _ _ _ p
    { p with algorithm := a.toProto } 16777214 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
  exact ⟨_, rfl, rfl⟩

theorem transform_setCurrentShapeType_equiv (p : PreferencesProtoModel) (c : CurrentShapeTypeModel) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setCurrentShapeType_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.shapeType c))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with currentShapeType := c.toProto })) := by
  cases c
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .ext (.shapeType .roundRectangle))] (mkTransformHeap p)
  have hPre : ∀ n, Jvm.runJvmRes prefBaseHooks (n + 39) PreferencesProtoTransform_setCurrentShapeType_prog st0 =
      Jvm.runJvmRes prefBaseHooks n PreferencesProtoTransform_setCurrentShapeType_prog
        ⟨46, copyDefaultStack p 16777213 (vShape := .ext (.shapeTypeProto .roundRectangle)),
          setLocal st0.locals 2 (.ext (.shapeType .roundRectangle)), mkTransformHeap p, ()⟩ := fun _ => rfl
  rw [hPre 21, runJvmRes_copyDefault_step prefBaseHooks hStatic_prefBase 20 46 _ _ _ p
    { p with currentShapeType := .roundRectangle } 16777213 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
  exact ⟨_, rfl, rfl⟩

theorem transform_setDarkThemeConfig_equiv (p : PreferencesProtoModel) (d : DarkThemeConfigModel) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 80 PreferencesProtoTransform_setDarkThemeConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.dark d))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with darkThemeConfig := d.toProto })) := by
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .ext (.dark d))] (mkTransformHeap p)
  have hPre : ∃ k, (k + 3 ≤ 80) ∧ ∀ n, Jvm.runJvmRes prefBaseHooks (n + (80 - (k + 3))) PreferencesProtoTransform_setDarkThemeConfig_prog st0 =
      Jvm.runJvmRes prefBaseHooks n PreferencesProtoTransform_setDarkThemeConfig_prog
        ⟨58, copyDefaultStack p 16777183 (vDark := .ext (.darkProto d.toProto)),
          setLocal st0.locals 2 (.ext (.dark d)), mkTransformHeap p, ()⟩ := by
    cases d with
    | followSystem => exact ⟨38, by omega, fun _ => rfl⟩
    | dark => exact ⟨34, by omega, fun _ => rfl⟩
    | light => exact ⟨30, by omega, fun _ => rfl⟩
  obtain ⟨k, hk, hPre⟩ := hPre
  have hSplit : (80 : Nat) = (k + 3) + (80 - (k + 3)) := by omega
  rw [hSplit, hPre (k + 3), runJvmRes_copyDefault_step prefBaseHooks hStatic_prefBase (k + 2) 58 _ _ _ p
    { p with darkThemeConfig := d.toProto } 16777183 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
  exact ⟨_, rfl, rfl⟩

theorem transform_setDisabledAGSL_equiv (p : PreferencesProtoModel) (b : Bool) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setDisabledAGSL_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with disableAGSL := b })) := by
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)
  have hPre : ∀ n, Jvm.runJvmRes prefBaseHooks (n + 29) PreferencesProtoTransform_setDisabledAGSL_prog st0 =
      Jvm.runJvmRes prefBaseHooks n PreferencesProtoTransform_setDisabledAGSL_prog
        ⟨29, copyDefaultStack p 16777087 (vDisAgsl := .bool b), st0.locals, mkTransformHeap p, ()⟩ := by
    intro n; cases b <;> rfl
  cases b <;> (
    rw [hPre 31, runJvmRes_copyDefault_step prefBaseHooks hStatic_prefBase 30 29 _ _ _ p _ 16777087
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
    exact ⟨_, rfl, rfl⟩)

theorem transform_setDisableOpenGL_equiv (p : PreferencesProtoModel) (b : Bool) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setDisableOpenGL_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with disableOpenGL := b })) := by
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)
  have hPre : ∀ n, Jvm.runJvmRes prefBaseHooks (n + 29) PreferencesProtoTransform_setDisableOpenGL_prog st0 =
      Jvm.runJvmRes prefBaseHooks n PreferencesProtoTransform_setDisableOpenGL_prog
        ⟨29, copyDefaultStack p 16776959 (vDisGl := .bool b), st0.locals, mkTransformHeap p, ()⟩ := by
    intro n; cases b <;> rfl
  cases b <;> (
    rw [hPre 31, runJvmRes_copyDefault_step prefBaseHooks hStatic_prefBase 30 29 _ _ _ p _ 16776959
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
    exact ⟨_, rfl, rfl⟩)

theorem transform_setDoNotKeepProcess_equiv (p : PreferencesProtoModel) (b : Bool) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setDoNotKeepProcess_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with doNotKeepProcess := b })) := by
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)
  have hPre : ∀ n, Jvm.runJvmRes prefBaseHooks (n + 29) PreferencesProtoTransform_setDoNotKeepProcess_prog st0 =
      Jvm.runJvmRes prefBaseHooks n PreferencesProtoTransform_setDoNotKeepProcess_prog
        ⟨29, copyDefaultStack p 16776703 (vNoKeep := .bool b), st0.locals, mkTransformHeap p, ()⟩ := by
    intro n; cases b <;> rfl
  cases b <;> (
    rw [hPre 31, runJvmRes_copyDefault_step prefBaseHooks hStatic_prefBase 30 29 _ _ _ p _ 16776703
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
    exact ⟨_, rfl, rfl⟩)

theorem transform_setTouchToolConfig_equiv (p : PreferencesProtoModel) (t : ToolConfigModel) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks 60 PreferencesProtoTransform_setTouchToolConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.tool t))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with touchToolConfig := t.toProto })) := by
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .ext (.tool t))] (mkTransformHeap p)
  have hPre : ∀ n, Jvm.runJvmRes prefHooks (n + 33) PreferencesProtoTransform_setTouchToolConfig_prog st0 =
      Jvm.runJvmRes prefHooks n PreferencesProtoTransform_setTouchToolConfig_prog
        ⟨33, copyDefaultStack p 16776191 (vTouch := .ext (.toolProto t.toProto)), st0.locals, mkTransformHeap p, ()⟩ := by
    intro n; cases t <;> rfl
  cases t <;> (
    rw [hPre 27, runJvmRes_copyDefault_step prefHooks hStatic_prefHooks 26 33 _ _ _ p _ 16776191
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
    exact ⟨_, rfl, rfl⟩)

theorem transform_setStylusToolConfig_equiv (p : PreferencesProtoModel) (t : ToolConfigModel) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks 60 PreferencesProtoTransform_setStylusToolConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.tool t))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with stylusToolConfig := t.toProto })) := by
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .ext (.tool t))] (mkTransformHeap p)
  have hPre : ∀ n, Jvm.runJvmRes prefHooks (n + 33) PreferencesProtoTransform_setStylusToolConfig_prog st0 =
      Jvm.runJvmRes prefHooks n PreferencesProtoTransform_setStylusToolConfig_prog
        ⟨33, copyDefaultStack p 16775167 (vStylus := .ext (.toolProto t.toProto)), st0.locals, mkTransformHeap p, ()⟩ := by
    intro n; cases t <;> rfl
  cases t <;> (
    rw [hPre 27, runJvmRes_copyDefault_step prefHooks hStatic_prefHooks 26 33 _ _ _ p _ 16775167
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
    exact ⟨_, rfl, rfl⟩)

theorem transform_setMouseToolConfig_equiv (p : PreferencesProtoModel) (t : ToolConfigModel) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks 60 PreferencesProtoTransform_setMouseToolConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.tool t))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto { p with mouseToolConfig := t.toProto })) := by
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .ext (.tool t))] (mkTransformHeap p)
  have hPre : ∀ n, Jvm.runJvmRes prefHooks (n + 33) PreferencesProtoTransform_setMouseToolConfig_prog st0 =
      Jvm.runJvmRes prefHooks n PreferencesProtoTransform_setMouseToolConfig_prog
        ⟨33, copyDefaultStack p 16773119 (vMouse := .ext (.toolProto t.toProto)), st0.locals, mkTransformHeap p, ()⟩ := by
    intro n; cases t <;> rfl
  cases t <;> (
    rw [hPre 27, runJvmRes_copyDefault_step prefHooks hStatic_prefHooks 26 33 _ _ _ p _ 16773119
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
    exact ⟨_, rfl, rfl⟩)

theorem transform_setCompletedOnboarding_equiv (p : PreferencesProtoModel) (b : Bool) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setCompletedClipboardWatchingOnboarding_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with completedClipboardWatchingOnboarding := b })) := by
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)
  have hPre : ∀ n, Jvm.runJvmRes prefBaseHooks (n + 29) PreferencesProtoTransform_setCompletedClipboardWatchingOnboarding_prog st0 =
      Jvm.runJvmRes prefBaseHooks n PreferencesProtoTransform_setCompletedClipboardWatchingOnboarding_prog
        ⟨29, copyDefaultStack p 16769023 (vOnb := .bool b), st0.locals, mkTransformHeap p, ()⟩ := by
    intro n; cases b <;> rfl
  cases b <;> (
    rw [hPre 31, runJvmRes_copyDefault_step prefBaseHooks hStatic_prefBase 30 29 _ _ _ p _ 16769023
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
    exact ⟨_, rfl, rfl⟩)

theorem transform_setEnableClipboardWatching_equiv (p : PreferencesProtoModel) (b : Bool) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setEnableClipboardWatching_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with enableClipboardWatching := b })) := by
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)
  have hPre : ∀ n, Jvm.runJvmRes prefBaseHooks (n + 29) PreferencesProtoTransform_setEnableClipboardWatching_prog st0 =
      Jvm.runJvmRes prefBaseHooks n PreferencesProtoTransform_setEnableClipboardWatching_prog
        ⟨29, copyDefaultStack p 16760831 (vClip := .bool b), st0.locals, mkTransformHeap p, ()⟩ := by
    intro n; cases b <;> rfl
  cases b <;> (
    rw [hPre 31, runJvmRes_copyDefault_step prefBaseHooks hStatic_prefBase 30 29 _ _ _ p _ 16760831
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
    exact ⟨_, rfl, rfl⟩)

theorem transform_setSyncMetered_equiv (p : PreferencesProtoModel) (b : Bool) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setSynchronizePatternCollectionsOnMeteredNetwork_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with synchronizePatternCollectionsOnMeteredNetwork := b })) := by
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)
  have hPre : ∀ n, Jvm.runJvmRes prefBaseHooks (n + 29) PreferencesProtoTransform_setSynchronizePatternCollectionsOnMeteredNetwork_prog st0 =
      Jvm.runJvmRes prefBaseHooks n PreferencesProtoTransform_setSynchronizePatternCollectionsOnMeteredNetwork_prog
        ⟨29, copyDefaultStack p 16744447 (vSyncMet := .bool b), st0.locals, mkTransformHeap p, ()⟩ := by
    intro n; cases b <;> rfl
  cases b <;> (
    rw [hPre 31, runJvmRes_copyDefault_step prefBaseHooks hStatic_prefBase 30 29 _ _ _ p _ 16744447
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
    exact ⟨_, rfl, rfl⟩)

theorem transform_setEnableWindowShapeClipping_equiv (p : PreferencesProtoModel) (b : Bool) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setEnableWindowShapeClipping_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with enableWindowShapeClipping := b })) := by
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p)
  have hPre : ∀ n, Jvm.runJvmRes prefBaseHooks (n + 29) PreferencesProtoTransform_setEnableWindowShapeClipping_prog st0 =
      Jvm.runJvmRes prefBaseHooks n PreferencesProtoTransform_setEnableWindowShapeClipping_prog
        ⟨29, copyDefaultStack p 16252927 (vWinClip := .bool b), st0.locals, mkTransformHeap p, ()⟩ := by
    intro n; cases b <;> rfl
  cases b <;> (
    rw [hPre 31, runJvmRes_copyDefault_step prefBaseHooks hStatic_prefBase 30 29 _ _ _ p _ 16252927
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
    exact ⟨_, rfl, rfl⟩)

set_option maxHeartbeats 600000 in
private theorem runJvmRes_updateQuickAccessSetting_gen (p : PreferencesProtoModel) (inc : Bool)
    (incVal : PVal) (hInc : incVal = .bool inc ∨ incVal = .i32 (if inc then 1 else 0))
    (q : QuickAccessSettingModel) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 140 PreferencesProtoTransform_updateQuickAccessSetting_prog
        (initPrefJvmState [(0, .heapRef 0), (1, incVal), (2, .ext (.qa q))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with quickAccessSettings := updateQuickAccessList p.quickAccessSettings inc q })) := by
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, incVal), (2, .ext (.qa q))] (mkTransformHeap p)
  have hTo81 : ∃ steps, steps ≤ 52 ∧
      ∀ n, Jvm.runJvmRes prefBaseHooks (n + steps) PreferencesProtoTransform_updateQuickAccessSetting_prog st0 =
      Jvm.runJvmRes prefBaseHooks n PreferencesProtoTransform_updateQuickAccessSetting_prog
        ⟨81, [.ext (.qaProto q.toProto)], setLocal st0.locals 4 (.ext (.qa q)), mkTransformHeap p, ()⟩ := by
    cases q with
    | algorithmImplementation => exact ⟨8, by omega, fun _ => rfl⟩
    | cellShapeConfig => exact ⟨12, by omega, fun _ => rfl⟩
    | darkThemeConfig => exact ⟨16, by omega, fun _ => rfl⟩
    | disableAGSL => exact ⟨20, by omega, fun _ => rfl⟩
    | disableOpenGL => exact ⟨24, by omega, fun _ => rfl⟩
    | doNotKeepProcess => exact ⟨28, by omega, fun _ => rfl⟩
    | enableClipboardWatching => exact ⟨32, by omega, fun _ => rfl⟩
    | clipboardWatchingOnboardingCompleted => exact ⟨36, by omega, fun _ => rfl⟩
    | synchronizePatternCollectionsOnMeteredNetwork => exact ⟨40, by omega, fun _ => rfl⟩
    | patternCollectionsSynchronizationPeriod => exact ⟨44, by omega, fun _ => rfl⟩
    | enableWindowShapeClipping => exact ⟨48, by omega, fun _ => rfl⟩
    | cellStatePruningPeriod => exact ⟨52, by omega, fun _ => rfl⟩
  obtain ⟨steps, hSteps, hTo81⟩ := hTo81
  let newList := updateQuickAccessList p.quickAccessSettings inc q
  let locs129 := setLocal (setLocal (setLocal (setLocal st0.locals 4 (.ext (.qa q))) 3 (.ext (.qaProto q.toProto)))
    4 (.ext (.qaSet p.quickAccessSettings.eraseDups))) 5 (.ext (.qaSet newList))
  have hTo129 : ∃ steps2, steps2 ≤ 45 ∧
      ∀ n, Jvm.runJvmRes prefBaseHooks (n + steps2) PreferencesProtoTransform_updateQuickAccessSetting_prog
        ⟨81, [.ext (.qaProto q.toProto)], setLocal st0.locals 4 (.ext (.qa q)), mkTransformHeap p, ()⟩ =
      Jvm.runJvmRes prefBaseHooks n PreferencesProtoTransform_updateQuickAccessSetting_prog
        ⟨129, copyDefaultStack p 16777151 (vQA := .ext (.qaList newList)), locs129, mkTransformHeap p, ()⟩ := by
    rcases hInc with rfl | rfl <;> cases inc
    · exact ⟨44, by omega, fun _ => rfl⟩
    · exact ⟨45, by omega, fun _ => rfl⟩
    · exact ⟨44, by omega, fun _ => rfl⟩
    · exact ⟨45, by omega, fun _ => rfl⟩
  obtain ⟨steps2, hSteps2, hTo129⟩ := hTo129
  let rem := 140 - steps - steps2 - 3
  have hSplit1 : (140 : Nat) = (rem + 3 + steps2) + steps := by omega
  have hSplit2 : rem + 3 + steps2 = (rem + 3) + steps2 := by omega
  rw [hSplit1, hTo81 _, hSplit2, hTo129 _,
      runJvmRes_copyDefault_step prefBaseHooks hStatic_prefBase (rem + 2) 129 _ _ _ p
        { p with quickAccessSettings := newList } 16777151 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
  exact ⟨_, rfl, rfl⟩

theorem transform_updateQuickAccessSetting_equiv (p : PreferencesProtoModel) (inc : Bool)
    (q : QuickAccessSettingModel) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 140 PreferencesProtoTransform_updateQuickAccessSetting_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool inc), (2, .ext (.qa q))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with quickAccessSettings := updateQuickAccessList p.quickAccessSettings inc q })) :=
  runJvmRes_updateQuickAccessSetting_gen p inc (.bool inc) (Or.inl rfl) q

theorem transform_addQuickAccessSetting_equiv (p : PreferencesProtoModel) (q : QuickAccessSettingModel) :
    ∃ endSt,
      Jvm.runJvmRes (mkPrefHooks prefResolveProg 140) 20 PreferencesProtoTransform_addQuickAccessSetting_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.qa q))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with quickAccessSettings := updateQuickAccessList p.quickAccessSettings true q })) := by
  obtain ⟨endSub, hSub, hField⟩ := runJvmRes_updateQuickAccessSetting_gen p true (.i32 1) (Or.inr rfl) q
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .ext (.qa q))] (mkTransformHeap p)
  have hPre : Jvm.runJvmRes (mkPrefHooks prefResolveProg 140) 20 PreferencesProtoTransform_addQuickAccessSetting_prog st0 =
      Jvm.runJvmRes (mkPrefHooks prefResolveProg 140) 14 PreferencesProtoTransform_addQuickAccessSetting_prog
        { st0 with pc := 6, stack := [.ext (.qa q), .i32 1, .heapRef 0] } := rfl
  have hStep6 : Jvm.stepInstr (mkPrefHooks prefResolveProg 140)
      (.invokespecial "com/alexvanyo/composelife/preferences/PreferencesProtoTransform" "updateQuickAccessSetting"
        "(ZLcom/alexvanyo/composelife/preferences/QuickAccessSetting;)V")
      { st0 with pc := 6, stack := [.ext (.qa q), .i32 1, .heapRef 0] } =
      .inl (some { st0 with pc := 7, stack := [], jvmHeap := endSub.jvmHeap }) := by
    change (match Jvm.runJvmRes prefBaseHooks 140 PreferencesProtoTransform_updateQuickAccessSetting_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .i32 1), (2, .ext (.qa q))] (mkTransformHeap p)) with
      | some (_, endSt) => Sum.inl (some { st0 with pc := 7, stack := [], jvmHeap := endSt.jvmHeap })
      | none => Sum.inr none) = _
    rw [hSub]
  refine ⟨{ st0 with pc := 7, stack := [], jvmHeap := endSub.jvmHeap }, ?_, hField⟩
  rw [hPre, Jvm.runJvmRes_nonbranch _ 13 PreferencesProtoTransform_addQuickAccessSetting_prog _ _ rfl rfl, hStep6]
  rfl

theorem transform_removeQuickAccessSetting_equiv (p : PreferencesProtoModel) (q : QuickAccessSettingModel) :
    ∃ endSt,
      Jvm.runJvmRes (mkPrefHooks prefResolveProg 140) 20 PreferencesProtoTransform_removeQuickAccessSetting_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.qa q))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with quickAccessSettings := updateQuickAccessList p.quickAccessSettings false q })) := by
  obtain ⟨endSub, hSub, hField⟩ := runJvmRes_updateQuickAccessSetting_gen p false (.i32 0) (Or.inr rfl) q
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .ext (.qa q))] (mkTransformHeap p)
  have hPre : Jvm.runJvmRes (mkPrefHooks prefResolveProg 140) 20 PreferencesProtoTransform_removeQuickAccessSetting_prog st0 =
      Jvm.runJvmRes (mkPrefHooks prefResolveProg 140) 14 PreferencesProtoTransform_removeQuickAccessSetting_prog
        { st0 with pc := 6, stack := [.ext (.qa q), .i32 0, .heapRef 0] } := rfl
  have hStep6 : Jvm.stepInstr (mkPrefHooks prefResolveProg 140)
      (.invokespecial "com/alexvanyo/composelife/preferences/PreferencesProtoTransform" "updateQuickAccessSetting"
        "(ZLcom/alexvanyo/composelife/preferences/QuickAccessSetting;)V")
      { st0 with pc := 6, stack := [.ext (.qa q), .i32 0, .heapRef 0] } =
      .inl (some { st0 with pc := 7, stack := [], jvmHeap := endSub.jvmHeap }) := by
    change (match Jvm.runJvmRes prefBaseHooks 140 PreferencesProtoTransform_updateQuickAccessSetting_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .i32 0), (2, .ext (.qa q))] (mkTransformHeap p)) with
      | some (_, endSt) => Sum.inl (some { st0 with pc := 7, stack := [], jvmHeap := endSt.jvmHeap })
      | none => Sum.inr none) = _
    rw [hSub]
  refine ⟨{ st0 with pc := 7, stack := [], jvmHeap := endSub.jvmHeap }, ?_, hField⟩
  rw [hPre, Jvm.runJvmRes_nonbranch _ 13 PreferencesProtoTransform_removeQuickAccessSetting_prog _ _ rfl rfl, hStep6]
  rfl

/-! ### Compare-and-set methods (`none`, `match`, and `mismatch` for all 3 CAS setters) -/

private def mkTransformHeapWithRRAlloc (p : PreferencesProtoModel) : Jvm.JvmHeap PrefExt :=
  pushSessionValueObj (pushRoundRectObj (mkTransformHeap p))

private def mkTransformHeapWithAlloc (p : PreferencesProtoModel) : Jvm.JvmHeap PrefExt :=
  pushSessionValueObj (mkTransformHeap p)

private def pushRRProtoAlloc (jh : Jvm.JvmHeap PrefExt) : Jvm.JvmHeap PrefExt :=
  { jh with
    objects := ((jh.objects.push (.instance "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto" [])).push
      (.instance "com/alexvanyo/composelife/preferences/proto/UUIDProto" [])).push
      (.instance "com/alexvanyo/composelife/preferences/proto/UUIDProto" []) }

private def pushPeriodProtoAlloc (jh : Jvm.JvmHeap PrefExt) : Jvm.JvmHeap PrefExt :=
  { jh with
    objects := ((jh.objects.push (.instance "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto" [])).push
      (.instance "com/alexvanyo/composelife/preferences/proto/UUIDProto" [])).push
      (.instance "com/alexvanyo/composelife/preferences/proto/UUIDProto" []) }

set_option maxHeartbeats 600000 in
theorem transform_setRoundRectangleConfig_cas_none_equiv
    (p : PreferencesProtoModel) (sid vid : String) (newSv : PrefSessionValue RoundRectangleModel)
    (hsid : p.roundRectangleSessionId = some sid) (hvid : p.roundRectangleValueId = some vid)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks3 80 PreferencesProtoTransform_setRoundRectangleConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .null), (2, .ext (.svRR newSv))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with
          roundRectangle := some newSv.value,
          roundRectangleSessionId := some newSv.sessionId,
          roundRectangleValueId := some newSv.valueId })) := by
  obtain ⟨endAcc, hAcc, hAccHeap⟩ :=
    runJvmRes_access_getRoundRectangleSessionValue p sid vid hsid hvid hsidValid hvidValid (mkTransformHeap p) 120 (by omega)
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .null), (2, .ext (.svRR newSv))] (mkTransformHeap p)
  have h0 : ∀ k, Jvm.runJvmRes prefHooks3 (k + 5) PreferencesProtoTransform_setRoundRectangleConfig_prog st0 =
      Jvm.runJvmRes prefHooks3 k PreferencesProtoTransform_setRoundRectangleConfig_prog
        { st0 with pc := 5, stack := [.ext (.prefsProto p)] } := fun _ => rfl
  rw [h0 75]
  have h1 : Jvm.runJvmRes prefHooks3 75 PreferencesProtoTransform_setRoundRectangleConfig_prog
      { st0 with pc := 5, stack := [.ext (.prefsProto p)] } =
      Jvm.runJvmRes prefHooks3 74 PreferencesProtoTransform_setRoundRectangleConfig_prog
        { st0 with
          pc := 6
          stack := [.ext (.svRR ⟨sid, vid, resolveRoundRectangle p.roundRectangle⟩)]
          jvmHeap := mkTransformHeapWithRRAlloc p } := by
    refine runJvmRes_step_invokestatic prefHooks3 74 _ _ _ _ _ _ rfl ?_
    change (match Jvm.runJvmRes prefHooks2 120 DefaultComposeLifePreferencesKt_access_getRoundRectangleSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] (mkTransformHeap p)) with
      | some (retVal, endSt) =>
        Sum.inl (some { st0 with pc := 6, stack := [retVal], jvmHeap := endSt.jvmHeap })
      | none => Sum.inr none) = _
    rw [hAcc]; dsimp only; rw [hAccHeap]; rfl
  rw [h1]
  have hPre : ∀ n,
      Jvm.runJvmRes prefHooks3 (n + 39) PreferencesProtoTransform_setRoundRectangleConfig_prog
        { st0 with
          pc := 6
          stack := [.ext (.svRR ⟨sid, vid, resolveRoundRectangle p.roundRectangle⟩)]
          jvmHeap := mkTransformHeapWithRRAlloc p } =
      Jvm.runJvmRes prefHooks3 n PreferencesProtoTransform_setRoundRectangleConfig_prog
        ⟨49, copyDefaultStack p 16777187
            (vRR := .ext (.rrProto newSv.value))
            (vRRSess := .ext (.uuidProto newSv.sessionId))
            (vRRVal := .ext (.uuidProto newSv.valueId)),
          setLocal st0.locals 3 (.ext (.svRR ⟨sid, vid, resolveRoundRectangle p.roundRectangle⟩)),
          pushRRProtoAlloc (mkTransformHeapWithRRAlloc p), ()⟩ := fun _ => rfl
  rw [hPre 35, runJvmRes_copyDefault_step prefHooks3 hStatic_prefHooks3 34 49 _ _ _ p _ 16777187
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
  exact ⟨_, rfl, rfl⟩

set_option maxHeartbeats 600000 in
theorem transform_setRoundRectangleConfig_cas_match_equiv
    (p : PreferencesProtoModel) (sid vid : String) (newSv : PrefSessionValue RoundRectangleModel)
    (hsid : p.roundRectangleSessionId = some sid) (hvid : p.roundRectangleValueId = some vid)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true) :
    let oldSv : PrefSessionValue RoundRectangleModel := ⟨sid, vid, resolveRoundRectangle p.roundRectangle⟩
    ∃ endSt,
      Jvm.runJvmRes prefHooks3 80 PreferencesProtoTransform_setRoundRectangleConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.svRR oldSv)), (2, .ext (.svRR newSv))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with
          roundRectangle := some newSv.value,
          roundRectangleSessionId := some newSv.sessionId,
          roundRectangleValueId := some newSv.valueId })) := by
  intro oldSv
  obtain ⟨endAcc, hAcc, hAccHeap⟩ :=
    runJvmRes_access_getRoundRectangleSessionValue p sid vid hsid hvid hsidValid hvidValid (mkTransformHeap p) 120 (by omega)
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .ext (.svRR oldSv)), (2, .ext (.svRR newSv))] (mkTransformHeap p)
  have h0 : ∀ k, Jvm.runJvmRes prefHooks3 (k + 5) PreferencesProtoTransform_setRoundRectangleConfig_prog st0 =
      Jvm.runJvmRes prefHooks3 k PreferencesProtoTransform_setRoundRectangleConfig_prog
        { st0 with pc := 5, stack := [.ext (.prefsProto p)] } := fun _ => rfl
  rw [h0 75]
  have h1 : Jvm.runJvmRes prefHooks3 75 PreferencesProtoTransform_setRoundRectangleConfig_prog
      { st0 with pc := 5, stack := [.ext (.prefsProto p)] } =
      Jvm.runJvmRes prefHooks3 74 PreferencesProtoTransform_setRoundRectangleConfig_prog
        { st0 with pc := 6, stack := [.ext (.svRR oldSv)], jvmHeap := mkTransformHeapWithRRAlloc p } := by
    refine runJvmRes_step_invokestatic prefHooks3 74 _ _ _ _ _ _ rfl ?_
    change (match Jvm.runJvmRes prefHooks2 120 DefaultComposeLifePreferencesKt_access_getRoundRectangleSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] (mkTransformHeap p)) with
      | some (retVal, endSt) =>
        Sum.inl (some { st0 with pc := 6, stack := [retVal], jvmHeap := endSt.jvmHeap })
      | none => Sum.inr none) = _
    rw [hAcc]; dsimp only; rw [hAccHeap]; rfl
  rw [h1]
  have h2 : ∀ k, Jvm.runJvmRes prefHooks3 (k + 5) PreferencesProtoTransform_setRoundRectangleConfig_prog
      { st0 with pc := 6, stack := [.ext (.svRR oldSv)], jvmHeap := mkTransformHeapWithRRAlloc p } =
      Jvm.runJvmRes prefHooks3 k PreferencesProtoTransform_setRoundRectangleConfig_prog
        { st0 with
          pc := 11
          locals := setLocal st0.locals 3 (.ext (.svRR oldSv))
          stack := [.ext (.svRR oldSv), .ext (.svRR oldSv)]
          jvmHeap := mkTransformHeapWithRRAlloc p } := fun _ => rfl
  have hSelf : prefBeqExt (.svRR oldSv) (.svRR oldSv) = true := svRRJavaEq_refl oldSv
  rw [h2 69, runJvmRes_step_areEqual_ext prefHooks3 rfl 68 _ _ _ _ [] rfl rfl, hSelf]
  have hPre : ∀ n,
      Jvm.runJvmRes prefHooks3 (n + 37) PreferencesProtoTransform_setRoundRectangleConfig_prog
        { st0 with
          pc := 12
          locals := setLocal st0.locals 3 (.ext (.svRR oldSv))
          stack := [.bool true]
          jvmHeap := mkTransformHeapWithRRAlloc p } =
      Jvm.runJvmRes prefHooks3 n PreferencesProtoTransform_setRoundRectangleConfig_prog
        ⟨49, copyDefaultStack p 16777187
            (vRR := .ext (.rrProto newSv.value))
            (vRRSess := .ext (.uuidProto newSv.sessionId))
            (vRRVal := .ext (.uuidProto newSv.valueId)),
          setLocal st0.locals 3 (.ext (.svRR oldSv)),
          pushRRProtoAlloc (mkTransformHeapWithRRAlloc p), ()⟩ := fun _ => rfl
  rw [hPre 31, runJvmRes_copyDefault_step prefHooks3 hStatic_prefHooks3 30 49 _ _ _ p _ 16777187
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
  exact ⟨_, rfl, rfl⟩

theorem transform_setRoundRectangleConfig_cas_mismatch_equiv
    (p : PreferencesProtoModel) (sid vid : String)
    (expSv newSv : PrefSessionValue RoundRectangleModel)
    (hsid : p.roundRectangleSessionId = some sid) (hvid : p.roundRectangleValueId = some vid)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true)
    (hne : svRRJavaEq expSv ⟨sid, vid, resolveRoundRectangle p.roundRectangle⟩ = false) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks3 40 PreferencesProtoTransform_setRoundRectangleConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.svRR expSv)), (2, .ext (.svRR newSv))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto p)) := by
  let oldSv : PrefSessionValue RoundRectangleModel := ⟨sid, vid, resolveRoundRectangle p.roundRectangle⟩
  obtain ⟨endAcc, hAcc, hAccHeap⟩ :=
    runJvmRes_access_getRoundRectangleSessionValue p sid vid hsid hvid hsidValid hvidValid (mkTransformHeap p) 120 (by omega)
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .ext (.svRR expSv)), (2, .ext (.svRR newSv))] (mkTransformHeap p)
  have h0 : ∀ k, Jvm.runJvmRes prefHooks3 (k + 5) PreferencesProtoTransform_setRoundRectangleConfig_prog st0 =
      Jvm.runJvmRes prefHooks3 k PreferencesProtoTransform_setRoundRectangleConfig_prog
        { st0 with pc := 5, stack := [.ext (.prefsProto p)] } := fun _ => rfl
  rw [h0 35]
  have h1 : Jvm.runJvmRes prefHooks3 35 PreferencesProtoTransform_setRoundRectangleConfig_prog
      { st0 with pc := 5, stack := [.ext (.prefsProto p)] } =
      Jvm.runJvmRes prefHooks3 34 PreferencesProtoTransform_setRoundRectangleConfig_prog
        { st0 with pc := 6, stack := [.ext (.svRR oldSv)], jvmHeap := mkTransformHeapWithRRAlloc p } := by
    refine runJvmRes_step_invokestatic prefHooks3 34 _ _ _ _ _ _ rfl ?_
    change (match Jvm.runJvmRes prefHooks2 120 DefaultComposeLifePreferencesKt_access_getRoundRectangleSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] (mkTransformHeap p)) with
      | some (retVal, endSt) =>
        Sum.inl (some { st0 with pc := 6, stack := [retVal], jvmHeap := endSt.jvmHeap })
      | none => Sum.inr none) = _
    rw [hAcc]; dsimp only; rw [hAccHeap]; rfl
  rw [h1]
  have h2 : ∀ k, Jvm.runJvmRes prefHooks3 (k + 5) PreferencesProtoTransform_setRoundRectangleConfig_prog
      { st0 with pc := 6, stack := [.ext (.svRR oldSv)], jvmHeap := mkTransformHeapWithRRAlloc p } =
      Jvm.runJvmRes prefHooks3 k PreferencesProtoTransform_setRoundRectangleConfig_prog
        { st0 with
          pc := 11
          locals := setLocal st0.locals 3 (.ext (.svRR oldSv))
          stack := [.ext (.svRR oldSv), .ext (.svRR expSv)]
          jvmHeap := mkTransformHeapWithRRAlloc p } := fun _ => rfl
  have hNeExt : prefBeqExt (.svRR expSv) (.svRR oldSv) = false := hne
  rw [h2 29, runJvmRes_step_areEqual_ext prefHooks3 rfl 28 _ _ _ _ [] rfl rfl, hNeExt]
  exact ⟨_, rfl, rfl⟩

set_option maxHeartbeats 600000 in
theorem transform_setSyncPeriod_cas_none_equiv
    (p : PreferencesProtoModel) (sp sid vid : String) (newSv : PrefSessionValue String)
    (hsp : p.syncPeriod = some sp) (hsid : p.syncPeriodSessionId = some sid)
    (hvid : p.syncPeriodValueId = some vid)
    (hspValid : isCanonicalIsoPeriod sp = true)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks3 80 PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .null), (2, .ext (.svPeriod newSv))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with
          syncPeriod := some newSv.value,
          syncPeriodSessionId := some newSv.sessionId,
          syncPeriodValueId := some newSv.valueId })) := by
  obtain ⟨endAcc, hAcc, hAccHeap⟩ :=
    runJvmRes_access_getSyncPeriodSessionValue p sid vid hsid hvid
      (fun sp' hEq => by rw [hsp] at hEq; cases hEq; exact hspValid)
      hsidValid hvidValid (mkTransformHeap p) 120 (by omega)
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .null), (2, .ext (.svPeriod newSv))] (mkTransformHeap p)
  have h0 : ∀ k, Jvm.runJvmRes prefHooks3 (k + 5) PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog st0 =
      Jvm.runJvmRes prefHooks3 k PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
        { st0 with pc := 5, stack := [.ext (.prefsProto p)] } := fun _ => rfl
  rw [h0 75]
  have h1 : Jvm.runJvmRes prefHooks3 75 PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
      { st0 with pc := 5, stack := [.ext (.prefsProto p)] } =
      Jvm.runJvmRes prefHooks3 74 PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
        { st0 with pc := 6, stack := [.ext (.svPeriod ⟨sid, vid, sp⟩)], jvmHeap := mkTransformHeapWithAlloc p } := by
    refine runJvmRes_step_invokestatic prefHooks3 74 _ _ _ _ _ _ rfl ?_
    change (match Jvm.runJvmRes prefHooks2 120
        DefaultComposeLifePreferencesKt_access_getPatternCollectionsSynchronizationPeriodSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] (mkTransformHeap p)) with
      | some (retVal, endSt) =>
        Sum.inl (some { st0 with pc := 6, stack := [retVal], jvmHeap := endSt.jvmHeap })
      | none => Sum.inr none) = _
    rw [hAcc]; dsimp only; rw [hAccHeap, hsp]; rfl
  rw [h1]
  have hPre : ∀ n,
      Jvm.runJvmRes prefHooks3 (n + 39) PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
        { st0 with pc := 6, stack := [.ext (.svPeriod ⟨sid, vid, sp⟩)], jvmHeap := mkTransformHeapWithAlloc p } =
      Jvm.runJvmRes prefHooks3 n PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
        ⟨49, copyDefaultStack p 16318463
            (vSyncP := .ext (.periodProto newSv.value))
            (vSyncSess := .ext (.uuidProto newSv.sessionId))
            (vSyncVal := .ext (.uuidProto newSv.valueId)),
          setLocal st0.locals 3 (.ext (.svPeriod ⟨sid, vid, sp⟩)),
          pushPeriodProtoAlloc (mkTransformHeapWithAlloc p), ()⟩ := fun _ => rfl
  rw [hPre 35, runJvmRes_copyDefault_step prefHooks3 hStatic_prefHooks3 34 49 _ _ _ p _ 16318463
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
  exact ⟨_, rfl, rfl⟩

set_option maxHeartbeats 600000 in
theorem transform_setSyncPeriod_cas_match_equiv
    (p : PreferencesProtoModel) (sp sid vid : String) (newSv : PrefSessionValue String)
    (hsp : p.syncPeriod = some sp) (hsid : p.syncPeriodSessionId = some sid)
    (hvid : p.syncPeriodValueId = some vid)
    (hspValid : isCanonicalIsoPeriod sp = true)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true) :
    let oldSv : PrefSessionValue String := ⟨sid, vid, sp⟩
    ∃ endSt,
      Jvm.runJvmRes prefHooks3 80 PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.svPeriod oldSv)), (2, .ext (.svPeriod newSv))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with
          syncPeriod := some newSv.value,
          syncPeriodSessionId := some newSv.sessionId,
          syncPeriodValueId := some newSv.valueId })) := by
  intro oldSv
  obtain ⟨endAcc, hAcc, hAccHeap⟩ :=
    runJvmRes_access_getSyncPeriodSessionValue p sid vid hsid hvid
      (fun sp' hEq => by rw [hsp] at hEq; cases hEq; exact hspValid)
      hsidValid hvidValid (mkTransformHeap p) 120 (by omega)
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .ext (.svPeriod oldSv)), (2, .ext (.svPeriod newSv))] (mkTransformHeap p)
  have h0 : ∀ k, Jvm.runJvmRes prefHooks3 (k + 5) PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog st0 =
      Jvm.runJvmRes prefHooks3 k PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
        { st0 with pc := 5, stack := [.ext (.prefsProto p)] } := fun _ => rfl
  rw [h0 75]
  have h1 : Jvm.runJvmRes prefHooks3 75 PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
      { st0 with pc := 5, stack := [.ext (.prefsProto p)] } =
      Jvm.runJvmRes prefHooks3 74 PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
        { st0 with pc := 6, stack := [.ext (.svPeriod oldSv)], jvmHeap := mkTransformHeapWithAlloc p } := by
    refine runJvmRes_step_invokestatic prefHooks3 74 _ _ _ _ _ _ rfl ?_
    change (match Jvm.runJvmRes prefHooks2 120
        DefaultComposeLifePreferencesKt_access_getPatternCollectionsSynchronizationPeriodSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] (mkTransformHeap p)) with
      | some (retVal, endSt) =>
        Sum.inl (some { st0 with pc := 6, stack := [retVal], jvmHeap := endSt.jvmHeap })
      | none => Sum.inr none) = _
    rw [hAcc]; dsimp only; rw [hAccHeap, hsp]; rfl
  rw [h1]
  have h2 : ∀ k, Jvm.runJvmRes prefHooks3 (k + 5) PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
      { st0 with pc := 6, stack := [.ext (.svPeriod oldSv)], jvmHeap := mkTransformHeapWithAlloc p } =
      Jvm.runJvmRes prefHooks3 k PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
        { st0 with
          pc := 11
          locals := setLocal st0.locals 3 (.ext (.svPeriod oldSv))
          stack := [.ext (.svPeriod oldSv), .ext (.svPeriod oldSv)]
          jvmHeap := mkTransformHeapWithAlloc p } := fun _ => rfl
  have hSelf : prefBeqExt (.svPeriod oldSv) (.svPeriod oldSv) = true := by simp [prefBeqExt]
  rw [h2 69, runJvmRes_step_areEqual_ext prefHooks3 rfl 68 _ _ _ _ [] rfl rfl, hSelf]
  have hPre : ∀ n,
      Jvm.runJvmRes prefHooks3 (n + 37) PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
        { st0 with
          pc := 12
          locals := setLocal st0.locals 3 (.ext (.svPeriod oldSv))
          stack := [.bool true]
          jvmHeap := mkTransformHeapWithAlloc p } =
      Jvm.runJvmRes prefHooks3 n PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
        ⟨49, copyDefaultStack p 16318463
            (vSyncP := .ext (.periodProto newSv.value))
            (vSyncSess := .ext (.uuidProto newSv.sessionId))
            (vSyncVal := .ext (.uuidProto newSv.valueId)),
          setLocal st0.locals 3 (.ext (.svPeriod oldSv)),
          pushPeriodProtoAlloc (mkTransformHeapWithAlloc p), ()⟩ := fun _ => rfl
  rw [hPre 31, runJvmRes_copyDefault_step prefHooks3 hStatic_prefHooks3 30 49 _ _ _ p _ 16318463
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
  exact ⟨_, rfl, rfl⟩

theorem transform_setSyncPeriod_cas_mismatch_equiv
    (p : PreferencesProtoModel) (sp sid vid : String) (expSv newSv : PrefSessionValue String)
    (hsp : p.syncPeriod = some sp) (hsid : p.syncPeriodSessionId = some sid)
    (hvid : p.syncPeriodValueId = some vid)
    (hspValid : isCanonicalIsoPeriod sp = true)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true)
    (hne : (expSv == ⟨sid, vid, sp⟩) = false) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks3 40 PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.svPeriod expSv)), (2, .ext (.svPeriod newSv))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto p)) := by
  let oldSv : PrefSessionValue String := ⟨sid, vid, sp⟩
  obtain ⟨endAcc, hAcc, hAccHeap⟩ :=
    runJvmRes_access_getSyncPeriodSessionValue p sid vid hsid hvid
      (fun sp' hEq => by rw [hsp] at hEq; cases hEq; exact hspValid)
      hsidValid hvidValid (mkTransformHeap p) 120 (by omega)
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .ext (.svPeriod expSv)), (2, .ext (.svPeriod newSv))] (mkTransformHeap p)
  have h0 : ∀ k, Jvm.runJvmRes prefHooks3 (k + 5) PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog st0 =
      Jvm.runJvmRes prefHooks3 k PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
        { st0 with pc := 5, stack := [.ext (.prefsProto p)] } := fun _ => rfl
  rw [h0 35]
  have h1 : Jvm.runJvmRes prefHooks3 35 PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
      { st0 with pc := 5, stack := [.ext (.prefsProto p)] } =
      Jvm.runJvmRes prefHooks3 34 PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
        { st0 with pc := 6, stack := [.ext (.svPeriod oldSv)], jvmHeap := mkTransformHeapWithAlloc p } := by
    refine runJvmRes_step_invokestatic prefHooks3 34 _ _ _ _ _ _ rfl ?_
    change (match Jvm.runJvmRes prefHooks2 120
        DefaultComposeLifePreferencesKt_access_getPatternCollectionsSynchronizationPeriodSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] (mkTransformHeap p)) with
      | some (retVal, endSt) =>
        Sum.inl (some { st0 with pc := 6, stack := [retVal], jvmHeap := endSt.jvmHeap })
      | none => Sum.inr none) = _
    rw [hAcc]; dsimp only; rw [hAccHeap, hsp]; rfl
  rw [h1]
  have h2 : ∀ k, Jvm.runJvmRes prefHooks3 (k + 5) PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
      { st0 with pc := 6, stack := [.ext (.svPeriod oldSv)], jvmHeap := mkTransformHeapWithAlloc p } =
      Jvm.runJvmRes prefHooks3 k PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog
        { st0 with
          pc := 11
          locals := setLocal st0.locals 3 (.ext (.svPeriod oldSv))
          stack := [.ext (.svPeriod oldSv), .ext (.svPeriod expSv)]
          jvmHeap := mkTransformHeapWithAlloc p } := fun _ => rfl
  have hNeExt : prefBeqExt (.svPeriod expSv) (.svPeriod oldSv) = false := hne
  rw [h2 29, runJvmRes_step_areEqual_ext prefHooks3 rfl 28 _ _ _ _ [] rfl rfl, hNeExt]
  exact ⟨_, rfl, rfl⟩

set_option maxHeartbeats 600000 in
theorem transform_setPruningPeriod_cas_none_equiv
    (p : PreferencesProtoModel) (pp sid vid : String) (newSv : PrefSessionValue String)
    (hpp : p.pruningPeriod = some pp) (hsid : p.pruningPeriodSessionId = some sid)
    (hvid : p.pruningPeriodValueId = some vid)
    (hppValid : isCanonicalIsoPeriod pp = true)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks3 80 PreferencesProtoTransform_setCellStatePruningPeriod_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .null), (2, .ext (.svPeriod newSv))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with
          pruningPeriod := some newSv.value,
          pruningPeriodSessionId := some newSv.sessionId,
          pruningPeriodValueId := some newSv.valueId })) := by
  obtain ⟨endAcc, hAcc, hAccHeap⟩ :=
    runJvmRes_access_getPruningPeriodSessionValue p sid vid hsid hvid
      (fun pp' hEq => by rw [hpp] at hEq; cases hEq; exact hppValid)
      hsidValid hvidValid (mkTransformHeap p) 120 (by omega)
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .null), (2, .ext (.svPeriod newSv))] (mkTransformHeap p)
  have h0 : ∀ k, Jvm.runJvmRes prefHooks3 (k + 5) PreferencesProtoTransform_setCellStatePruningPeriod_prog st0 =
      Jvm.runJvmRes prefHooks3 k PreferencesProtoTransform_setCellStatePruningPeriod_prog
        { st0 with pc := 5, stack := [.ext (.prefsProto p)] } := fun _ => rfl
  rw [h0 75]
  have h1 : Jvm.runJvmRes prefHooks3 75 PreferencesProtoTransform_setCellStatePruningPeriod_prog
      { st0 with pc := 5, stack := [.ext (.prefsProto p)] } =
      Jvm.runJvmRes prefHooks3 74 PreferencesProtoTransform_setCellStatePruningPeriod_prog
        { st0 with pc := 6, stack := [.ext (.svPeriod ⟨sid, vid, pp⟩)], jvmHeap := mkTransformHeapWithAlloc p } := by
    refine runJvmRes_step_invokestatic prefHooks3 74 _ _ _ _ _ _ rfl ?_
    change (match Jvm.runJvmRes prefHooks2 120
        DefaultComposeLifePreferencesKt_access_getCellStatePruningPeriodSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] (mkTransformHeap p)) with
      | some (retVal, endSt) =>
        Sum.inl (some { st0 with pc := 6, stack := [retVal], jvmHeap := endSt.jvmHeap })
      | none => Sum.inr none) = _
    rw [hAcc]; dsimp only; rw [hAccHeap, hpp]; rfl
  rw [h1]
  have hPre : ∀ n,
      Jvm.runJvmRes prefHooks3 (n + 39) PreferencesProtoTransform_setCellStatePruningPeriod_prog
        { st0 with pc := 6, stack := [.ext (.svPeriod ⟨sid, vid, pp⟩)], jvmHeap := mkTransformHeapWithAlloc p } =
      Jvm.runJvmRes prefHooks3 n PreferencesProtoTransform_setCellStatePruningPeriod_prog
        ⟨49, copyDefaultStack p 9437183
            (vPruneP := .ext (.periodProto newSv.value))
            (vPruneSess := .ext (.uuidProto newSv.sessionId))
            (vPruneVal := .ext (.uuidProto newSv.valueId)),
          setLocal st0.locals 3 (.ext (.svPeriod ⟨sid, vid, pp⟩)),
          pushPeriodProtoAlloc (mkTransformHeapWithAlloc p), ()⟩ := fun _ => rfl
  rw [hPre 35, runJvmRes_copyDefault_step prefHooks3 hStatic_prefHooks3 34 49 _ _ _ p _ 9437183
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
  exact ⟨_, rfl, rfl⟩

set_option maxHeartbeats 600000 in
theorem transform_setPruningPeriod_cas_match_equiv
    (p : PreferencesProtoModel) (pp sid vid : String) (newSv : PrefSessionValue String)
    (hpp : p.pruningPeriod = some pp) (hsid : p.pruningPeriodSessionId = some sid)
    (hvid : p.pruningPeriodValueId = some vid)
    (hppValid : isCanonicalIsoPeriod pp = true)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true) :
    let oldSv : PrefSessionValue String := ⟨sid, vid, pp⟩
    ∃ endSt,
      Jvm.runJvmRes prefHooks3 80 PreferencesProtoTransform_setCellStatePruningPeriod_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.svPeriod oldSv)), (2, .ext (.svPeriod newSv))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" =
        some (.ext (.prefsProto { p with
          pruningPeriod := some newSv.value,
          pruningPeriodSessionId := some newSv.sessionId,
          pruningPeriodValueId := some newSv.valueId })) := by
  intro oldSv
  obtain ⟨endAcc, hAcc, hAccHeap⟩ :=
    runJvmRes_access_getPruningPeriodSessionValue p sid vid hsid hvid
      (fun pp' hEq => by rw [hpp] at hEq; cases hEq; exact hppValid)
      hsidValid hvidValid (mkTransformHeap p) 120 (by omega)
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .ext (.svPeriod oldSv)), (2, .ext (.svPeriod newSv))] (mkTransformHeap p)
  have h0 : ∀ k, Jvm.runJvmRes prefHooks3 (k + 5) PreferencesProtoTransform_setCellStatePruningPeriod_prog st0 =
      Jvm.runJvmRes prefHooks3 k PreferencesProtoTransform_setCellStatePruningPeriod_prog
        { st0 with pc := 5, stack := [.ext (.prefsProto p)] } := fun _ => rfl
  rw [h0 75]
  have h1 : Jvm.runJvmRes prefHooks3 75 PreferencesProtoTransform_setCellStatePruningPeriod_prog
      { st0 with pc := 5, stack := [.ext (.prefsProto p)] } =
      Jvm.runJvmRes prefHooks3 74 PreferencesProtoTransform_setCellStatePruningPeriod_prog
        { st0 with pc := 6, stack := [.ext (.svPeriod oldSv)], jvmHeap := mkTransformHeapWithAlloc p } := by
    refine runJvmRes_step_invokestatic prefHooks3 74 _ _ _ _ _ _ rfl ?_
    change (match Jvm.runJvmRes prefHooks2 120
        DefaultComposeLifePreferencesKt_access_getCellStatePruningPeriodSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] (mkTransformHeap p)) with
      | some (retVal, endSt) =>
        Sum.inl (some { st0 with pc := 6, stack := [retVal], jvmHeap := endSt.jvmHeap })
      | none => Sum.inr none) = _
    rw [hAcc]; dsimp only; rw [hAccHeap, hpp]; rfl
  rw [h1]
  have h2 : ∀ k, Jvm.runJvmRes prefHooks3 (k + 5) PreferencesProtoTransform_setCellStatePruningPeriod_prog
      { st0 with pc := 6, stack := [.ext (.svPeriod oldSv)], jvmHeap := mkTransformHeapWithAlloc p } =
      Jvm.runJvmRes prefHooks3 k PreferencesProtoTransform_setCellStatePruningPeriod_prog
        { st0 with
          pc := 11
          locals := setLocal st0.locals 3 (.ext (.svPeriod oldSv))
          stack := [.ext (.svPeriod oldSv), .ext (.svPeriod oldSv)]
          jvmHeap := mkTransformHeapWithAlloc p } := fun _ => rfl
  have hSelf : prefBeqExt (.svPeriod oldSv) (.svPeriod oldSv) = true := by simp [prefBeqExt]
  rw [h2 69, runJvmRes_step_areEqual_ext prefHooks3 rfl 68 _ _ _ _ [] rfl rfl, hSelf]
  have hPre : ∀ n,
      Jvm.runJvmRes prefHooks3 (n + 37) PreferencesProtoTransform_setCellStatePruningPeriod_prog
        { st0 with
          pc := 12
          locals := setLocal st0.locals 3 (.ext (.svPeriod oldSv))
          stack := [.bool true]
          jvmHeap := mkTransformHeapWithAlloc p } =
      Jvm.runJvmRes prefHooks3 n PreferencesProtoTransform_setCellStatePruningPeriod_prog
        ⟨49, copyDefaultStack p 9437183
            (vPruneP := .ext (.periodProto newSv.value))
            (vPruneSess := .ext (.uuidProto newSv.sessionId))
            (vPruneVal := .ext (.uuidProto newSv.valueId)),
          setLocal st0.locals 3 (.ext (.svPeriod oldSv)),
          pushPeriodProtoAlloc (mkTransformHeapWithAlloc p), ()⟩ := fun _ => rfl
  rw [hPre 31, runJvmRes_copyDefault_step prefHooks3 hStatic_prefHooks3 30 49 _ _ _ p _ 9437183
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl]
  exact ⟨_, rfl, rfl⟩

theorem transform_setPruningPeriod_cas_mismatch_equiv
    (p : PreferencesProtoModel) (pp sid vid : String) (expSv newSv : PrefSessionValue String)
    (hpp : p.pruningPeriod = some pp) (hsid : p.pruningPeriodSessionId = some sid)
    (hvid : p.pruningPeriodValueId = some vid)
    (hppValid : isCanonicalIsoPeriod pp = true)
    (hsidValid : isCanonicalUuid sid = true) (hvidValid : isCanonicalUuid vid = true)
    (hne : (expSv == ⟨sid, vid, pp⟩) = false) :
    ∃ endSt,
      Jvm.runJvmRes prefHooks3 40 PreferencesProtoTransform_setCellStatePruningPeriod_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.svPeriod expSv)), (2, .ext (.svPeriod newSv))] (mkTransformHeap p)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "newPreferencesProto" = some (.ext (.prefsProto p)) := by
  let oldSv : PrefSessionValue String := ⟨sid, vid, pp⟩
  obtain ⟨endAcc, hAcc, hAccHeap⟩ :=
    runJvmRes_access_getPruningPeriodSessionValue p sid vid hsid hvid
      (fun pp' hEq => by rw [hpp] at hEq; cases hEq; exact hppValid)
      hsidValid hvidValid (mkTransformHeap p) 120 (by omega)
  let st0 := initPrefJvmState [(0, .heapRef 0), (1, .ext (.svPeriod expSv)), (2, .ext (.svPeriod newSv))] (mkTransformHeap p)
  have h0 : ∀ k, Jvm.runJvmRes prefHooks3 (k + 5) PreferencesProtoTransform_setCellStatePruningPeriod_prog st0 =
      Jvm.runJvmRes prefHooks3 k PreferencesProtoTransform_setCellStatePruningPeriod_prog
        { st0 with pc := 5, stack := [.ext (.prefsProto p)] } := fun _ => rfl
  rw [h0 35]
  have h1 : Jvm.runJvmRes prefHooks3 35 PreferencesProtoTransform_setCellStatePruningPeriod_prog
      { st0 with pc := 5, stack := [.ext (.prefsProto p)] } =
      Jvm.runJvmRes prefHooks3 34 PreferencesProtoTransform_setCellStatePruningPeriod_prog
        { st0 with pc := 6, stack := [.ext (.svPeriod oldSv)], jvmHeap := mkTransformHeapWithAlloc p } := by
    refine runJvmRes_step_invokestatic prefHooks3 34 _ _ _ _ _ _ rfl ?_
    change (match Jvm.runJvmRes prefHooks2 120
        DefaultComposeLifePreferencesKt_access_getCellStatePruningPeriodSessionValue_prog
        (initPrefJvmState [(0, .ext (.prefsProto p))] (mkTransformHeap p)) with
      | some (retVal, endSt) =>
        Sum.inl (some { st0 with pc := 6, stack := [retVal], jvmHeap := endSt.jvmHeap })
      | none => Sum.inr none) = _
    rw [hAcc]; dsimp only; rw [hAccHeap, hpp]; rfl
  rw [h1]
  have h2 : ∀ k, Jvm.runJvmRes prefHooks3 (k + 5) PreferencesProtoTransform_setCellStatePruningPeriod_prog
      { st0 with pc := 6, stack := [.ext (.svPeriod oldSv)], jvmHeap := mkTransformHeapWithAlloc p } =
      Jvm.runJvmRes prefHooks3 k PreferencesProtoTransform_setCellStatePruningPeriod_prog
        { st0 with
          pc := 11
          locals := setLocal st0.locals 3 (.ext (.svPeriod oldSv))
          stack := [.ext (.svPeriod oldSv), .ext (.svPeriod expSv)]
          jvmHeap := mkTransformHeapWithAlloc p } := fun _ => rfl
  have hNeExt : prefBeqExt (.svPeriod expSv) (.svPeriod oldSv) = false := hne
  rw [h2 29, runJvmRes_step_areEqual_ext prefHooks3 rfl 28 _ _ _ _ [] rfl rfl, hNeExt]
  exact ⟨_, rfl, rfl⟩

/-- Extract `newPreferencesProto` from `PreferencesProtoTransform` at heap address `0`. -/
def extractTransformNewProto? (jh : Jvm.JvmHeap PrefExt) : Option PreferencesProtoModel :=
  match getField? jh 0 "newPreferencesProto" with
  | some (.ext (.prefsProto p)) => some p
  | _ => none

/-- Cross-module contract discharge for `PreferencesProtoTransform` mutations. -/
theorem protoTransform_satisfies_contract :
    ComposeLife.Preferences.Contract.ProtoTransformCalleeContract
      extractTransformNewProto?
      (fun p a => { p with algorithm := a })
      (fun p d => { p with darkThemeConfig := d })
      (fun p b => { p with disableAGSL := b })
      (fun p b => { p with disableOpenGL := b })
      (fun p b => { p with doNotKeepProcess := b })
      (fun p t => { p with touchToolConfig := t })
      (fun p t => { p with stylusToolConfig := t })
      (fun p t => { p with mouseToolConfig := t })
      (fun p b => { p with completedClipboardWatchingOnboarding := b })
      (fun p b => { p with enableClipboardWatching := b })
      (fun p b => { p with synchronizePatternCollectionsOnMeteredNetwork := b })
      (fun p b => { p with enableWindowShapeClipping := b })
      (fun p f => { p with quickAccessSettings := f p.quickAccessSettings })
      (fun p a => (Jvm.runJvmRes prefBaseHooks 80 PreferencesProtoTransform_setAlgorithmChoice_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.alg a))] (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
      (fun p d => (Jvm.runJvmRes prefBaseHooks 80 PreferencesProtoTransform_setDarkThemeConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.dark d))] (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
      (fun p b => (Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setDisabledAGSL_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
      (fun p b => (Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setDisableOpenGL_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
      (fun p b => (Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setDoNotKeepProcess_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
      (fun p t => (Jvm.runJvmRes prefHooks 60 PreferencesProtoTransform_setTouchToolConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.tool t))] (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
      (fun p t => (Jvm.runJvmRes prefHooks 60 PreferencesProtoTransform_setStylusToolConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.tool t))] (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
      (fun p t => (Jvm.runJvmRes prefHooks 60 PreferencesProtoTransform_setMouseToolConfig_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.tool t))] (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
      (fun p b => (Jvm.runJvmRes prefBaseHooks 60
        PreferencesProtoTransform_setCompletedClipboardWatchingOnboarding_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
      (fun p b => (Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setEnableClipboardWatching_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
      (fun p b => (Jvm.runJvmRes prefBaseHooks 60
        PreferencesProtoTransform_setSynchronizePatternCollectionsOnMeteredNetwork_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
      (fun p b => (Jvm.runJvmRes prefBaseHooks 60 PreferencesProtoTransform_setEnableWindowShapeClipping_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
      (fun p q => (Jvm.runJvmRes (mkPrefHooks prefResolveProg 140) 20
        PreferencesProtoTransform_addQuickAccessSetting_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.qa q))] (mkTransformHeap p))).map fun (_, st) => st.jvmHeap)
      (fun p q => (Jvm.runJvmRes (mkPrefHooks prefResolveProg 140) 20
        PreferencesProtoTransform_removeQuickAccessSetting_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.qa q))] (mkTransformHeap p))).map fun (_, st) => st.jvmHeap) where
  setAlgorithmChoice := by
    intro p a
    rcases transform_setAlgorithmChoice_equiv p a with ⟨endSt, hrun, hfld⟩
    exact ⟨endSt.jvmHeap, by simp [hrun], by simp [extractTransformNewProto?, hfld]⟩
  setDarkThemeConfig := by
    intro p d
    rcases transform_setDarkThemeConfig_equiv p d with ⟨endSt, hrun, hfld⟩
    exact ⟨endSt.jvmHeap, by simp [hrun], by simp [extractTransformNewProto?, hfld]⟩
  setDisabledAGSL := by
    intro p b
    rcases transform_setDisabledAGSL_equiv p b with ⟨endSt, hrun, hfld⟩
    exact ⟨endSt.jvmHeap, by simp [hrun], by simp [extractTransformNewProto?, hfld]⟩
  setDisableOpenGL := by
    intro p b
    rcases transform_setDisableOpenGL_equiv p b with ⟨endSt, hrun, hfld⟩
    exact ⟨endSt.jvmHeap, by simp [hrun], by simp [extractTransformNewProto?, hfld]⟩
  setDoNotKeepProcess := by
    intro p b
    rcases transform_setDoNotKeepProcess_equiv p b with ⟨endSt, hrun, hfld⟩
    exact ⟨endSt.jvmHeap, by simp [hrun], by simp [extractTransformNewProto?, hfld]⟩
  setTouchToolConfig := by
    intro p t
    rcases transform_setTouchToolConfig_equiv p t with ⟨endSt, hrun, hfld⟩
    exact ⟨endSt.jvmHeap, by simp [hrun], by simp [extractTransformNewProto?, hfld]⟩
  setStylusToolConfig := by
    intro p t
    rcases transform_setStylusToolConfig_equiv p t with ⟨endSt, hrun, hfld⟩
    exact ⟨endSt.jvmHeap, by simp [hrun], by simp [extractTransformNewProto?, hfld]⟩
  setMouseToolConfig := by
    intro p t
    rcases transform_setMouseToolConfig_equiv p t with ⟨endSt, hrun, hfld⟩
    exact ⟨endSt.jvmHeap, by simp [hrun], by simp [extractTransformNewProto?, hfld]⟩
  setCompletedOnboarding := by
    intro p b
    rcases transform_setCompletedOnboarding_equiv p b with ⟨endSt, hrun, hfld⟩
    exact ⟨endSt.jvmHeap, by simp [hrun], by simp [extractTransformNewProto?, hfld]⟩
  setEnableClipboardWatching := by
    intro p b
    rcases transform_setEnableClipboardWatching_equiv p b with ⟨endSt, hrun, hfld⟩
    exact ⟨endSt.jvmHeap, by simp [hrun], by simp [extractTransformNewProto?, hfld]⟩
  setSyncMetered := by
    intro p b
    rcases transform_setSyncMetered_equiv p b with ⟨endSt, hrun, hfld⟩
    exact ⟨endSt.jvmHeap, by simp [hrun], by simp [extractTransformNewProto?, hfld]⟩
  setEnableWindowShapeClipping := by
    intro p b
    rcases transform_setEnableWindowShapeClipping_equiv p b with ⟨endSt, hrun, hfld⟩
    exact ⟨endSt.jvmHeap, by simp [hrun], by simp [extractTransformNewProto?, hfld]⟩
  addQuickAccessSetting := by
    intro p q
    rcases transform_addQuickAccessSetting_equiv p q with ⟨endSt, hrun, hfld⟩
    exact ⟨endSt.jvmHeap, by simp [hrun], by simp [extractTransformNewProto?, hfld]⟩
  removeQuickAccessSetting := by
    intro p q
    rcases transform_removeQuickAccessSetting_equiv p q with ⟨endSt, hrun, hfld⟩
    exact ⟨endSt.jvmHeap, by simp [hrun], by simp [extractTransformNewProto?, hfld]⟩

end Preferences.KotlinJvmVerification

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

import proofs.KotlinJvmEquiv.Preferences

namespace Preferences.KotlinJvmVerification

open Preferences.JvmVerification
open Preferences.KotlinJvmBytecode
open Preferences.Model
open Jvm (JvmInstr JvmVal JvmState setLocal)

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

private theorem step_uuid_toResolved_invalid_traps (fuel : Nat) (prog : List JvmInstr) (st : PState)
    (s : String) (rest : List PVal) (hInvalid : isValidUuid s = false)
    (hstatJ : st.jvmHeap.statics = [] := by rfl)
    (hinstr : prog[st.pc]? =
      some (.invokestatic "com/alexvanyo/composelife/preferences/UUIDExtensionsKt" "toResolved"
        "(Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;)Lkotlin/uuid/Uuid;"))
    (hstack : st.stack = .ext (.uuidProto s) :: rest) :
    Jvm.runJvmRes prefHooks (fuel + 1) prog st = none := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack hstatJ
  subst hstack
  have hBad := runJvmRes_uuid_toResolved_invalid 120 (by omega) s hInvalid jh hstatJ
  rw [Jvm.runJvmRes_nonbranch prefHooks fuel prog _ _ hinstr rfl]
  have hstep :
      Jvm.stepInstr prefHooks
        (.invokestatic "com/alexvanyo/composelife/preferences/UUIDExtensionsKt" "toResolved"
          "(Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;)Lkotlin/uuid/Uuid;")
        ⟨pc, .ext (.uuidProto s) :: rest, locs, jh, hp⟩ =
      match Jvm.runJvmRes prefBaseHooks 120 UUIDExtensionsKt_toResolved_prog
          (initPrefJvmState [(0, .ext (.uuidProto s))] jh) with
      | some (retVal, endSt) => .inl (some ⟨pc + 1, retVal :: rest, locs, endSt.jvmHeap, hp⟩)
      | none => .inr none := rfl
  rw [hstep, hBad]

private theorem step_uuid_toResolved_null_call (fuel : Nat) (prog : List JvmInstr) (st : PState)
    (rest : List PVal)
    (hinstr : prog[st.pc]? =
      some (.invokestatic "com/alexvanyo/composelife/preferences/UUIDExtensionsKt" "toResolved"
        "(Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;)Lkotlin/uuid/Uuid;"))
    (hstack : st.stack = .null :: rest) :
    Jvm.runJvmRes prefHooks (fuel + 1) prog st =
    Jvm.runJvmRes prefHooks fuel prog { st with pc := st.pc + 1, stack := .null :: rest } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack; subst hstack
  refine runJvmRes_step_invokestatic prefHooks fuel prog _ _ _ _ _ hinstr ?_
  rfl

private theorem step_period_toResolved_null_call (fuel : Nat) (prog : List JvmInstr) (st : PState)
    (rest : List PVal)
    (hinstr : prog[st.pc]? =
      some (.invokestatic "com/alexvanyo/composelife/preferences/DateTimePeriodExtensionsKt" "toResolved"
        "(Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;)Lkotlinx/datetime/DateTimePeriod;"))
    (hstack : st.stack = .null :: rest) :
    Jvm.runJvmRes prefHooks (fuel + 1) prog st =
    Jvm.runJvmRes prefHooks fuel prog { st with pc := st.pc + 1, stack := .ext (.period "PT24H") :: rest } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack; subst hstack
  refine runJvmRes_step_invokestatic prefHooks fuel prog _ _ _ _ _ hinstr ?_
  rfl

theorem getRoundRectangleSessionValue_missing_sid_traps (p : PreferencesProtoModel)
    (hsid : p.roundRectangleSessionId = none) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) = none := by
  refine runJvm_none_of_runJvmRes_none ?_
  cases p with
  | mk alg cst rr rrs rrv darkCfg qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp sps spv b7 pp pps ppv =>
    simp at hsid; subst hsid
    let p0 : PreferencesProtoModel :=
      ⟨alg, cst, rr, none, rrv, darkCfg, qa, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, sps, spv, b7, pp, pps, ppv⟩
    let st0 := initPrefJvmState [(0, .ext (.prefsProto p0))] {}
    have h0 : Jvm.runJvmRes prefHooks 50 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog st0 =
        Jvm.runJvmRes prefHooks 48 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
          { st0 with pc := 2, stack := [optRRToVal rr] } := rfl
    rw [h0, step_currentShape_toResolved_call prefHooks rfl 47 _ _ rr [] rfl rfl]
    change Jvm.runJvmRes prefHooks 47 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
      { st0 with pc := 3, stack := [.ext (.rr (resolveRoundRectangle rr))], jvmHeap := pushRoundRectObj {} } = none
    have h1 : Jvm.runJvmRes prefHooks 47 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
        { st0 with pc := 3, stack := [.ext (.rr (resolveRoundRectangle rr))], jvmHeap := pushRoundRectObj {} } =
        Jvm.runJvmRes prefHooks 44 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
          { st0 with
            pc := 6
            locals := setLocal st0.locals 1 (.ext (.rr (resolveRoundRectangle rr)))
            stack := [.null]
            jvmHeap := pushRoundRectObj {} } := rfl
    rw [h1, step_uuid_toResolved_null_call 43 _ _ [] rfl rfl]
    rfl

theorem getRoundRectangleSessionValue_invalid_sid_traps (p : PreferencesProtoModel) (sid : String)
    (hsid : p.roundRectangleSessionId = some sid) (hInvalid : isValidUuid sid = false) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) = none := by
  refine runJvm_none_of_runJvmRes_none ?_
  cases p with
  | mk alg cst rr rrs rrv darkCfg qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp sps spv b7 pp pps ppv =>
    simp at hsid; subst hsid
    let p0 : PreferencesProtoModel :=
      ⟨alg, cst, rr, some sid, rrv, darkCfg, qa, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, sps, spv, b7, pp, pps, ppv⟩
    let st0 := initPrefJvmState [(0, .ext (.prefsProto p0))] {}
    have h0 : Jvm.runJvmRes prefHooks 50 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog st0 =
        Jvm.runJvmRes prefHooks 48 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
          { st0 with pc := 2, stack := [optRRToVal rr] } := rfl
    rw [h0, step_currentShape_toResolved_call prefHooks rfl 47 _ _ rr [] rfl rfl]
    change Jvm.runJvmRes prefHooks 47 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
      { st0 with pc := 3, stack := [.ext (.rr (resolveRoundRectangle rr))], jvmHeap := pushRoundRectObj {} } = none
    have h1 : Jvm.runJvmRes prefHooks 47 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
        { st0 with pc := 3, stack := [.ext (.rr (resolveRoundRectangle rr))], jvmHeap := pushRoundRectObj {} } =
        Jvm.runJvmRes prefHooks 44 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
          { st0 with
            pc := 6
            locals := setLocal st0.locals 1 (.ext (.rr (resolveRoundRectangle rr)))
            stack := [.ext (.uuidProto sid)]
            jvmHeap := pushRoundRectObj {} } := rfl
    rw [h1]
    exact step_uuid_toResolved_invalid_traps 43 _ _ sid [] hInvalid rfl rfl rfl

theorem getRoundRectangleSessionValue_missing_vid_traps (p : PreferencesProtoModel) (sid : String)
    (hsid : p.roundRectangleSessionId = some sid) (hsidValid : isCanonicalUuid sid = true)
    (hvid : p.roundRectangleValueId = none) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) = none := by
  refine runJvm_none_of_runJvmRes_none ?_
  cases p with
  | mk alg cst rr rrs rrv darkCfg qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp sps spv b7 pp pps ppv =>
    simp at hsid hvid; subst hsid; subst hvid
    let p0 : PreferencesProtoModel :=
      ⟨alg, cst, rr, some sid, none, darkCfg, qa, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, sps, spv, b7, pp, pps, ppv⟩
    let st0 := initPrefJvmState [(0, .ext (.prefsProto p0))] {}
    have h0 : Jvm.runJvmRes prefHooks 50 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog st0 =
        Jvm.runJvmRes prefHooks 48 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
          { st0 with pc := 2, stack := [optRRToVal rr] } := rfl
    rw [h0, step_currentShape_toResolved_call prefHooks rfl 47 _ _ rr [] rfl rfl]
    change Jvm.runJvmRes prefHooks 47 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
      { st0 with pc := 3, stack := [.ext (.rr (resolveRoundRectangle rr))], jvmHeap := pushRoundRectObj {} } = none
    have h1 : Jvm.runJvmRes prefHooks 47 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
        { st0 with pc := 3, stack := [.ext (.rr (resolveRoundRectangle rr))], jvmHeap := pushRoundRectObj {} } =
        Jvm.runJvmRes prefHooks 44 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
          { st0 with
            pc := 6
            locals := setLocal st0.locals 1 (.ext (.rr (resolveRoundRectangle rr)))
            stack := [.ext (.uuidProto sid)]
            jvmHeap := pushRoundRectObj {} } := rfl
    rw [h1, step_uuid_toResolved_call prefHooks rfl 43 _ _ sid [] hsidValid (.inl rfl) rfl rfl]
    dsimp only
    have h2 : Jvm.runJvmRes prefHooks 43 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
        { st0 with
          pc := 7
          locals := setLocal st0.locals 1 (.ext (.rr (resolveRoundRectangle rr)))
          stack := [.ext (.uuid sid)]
          jvmHeap := pushRoundRectObj {} } =
        Jvm.runJvmRes prefHooks 38 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
          { st0 with
            pc := 23
            locals := setLocal (setLocal st0.locals 1 (.ext (.rr (resolveRoundRectangle rr)))) 2 (.ext (.uuid sid))
            stack := [.null]
            jvmHeap := pushRoundRectObj {} } := rfl
    rw [h2, step_uuid_toResolved_null_call 37 _ _ [] rfl rfl]
    rfl

theorem getRoundRectangleSessionValue_invalid_vid_traps (p : PreferencesProtoModel) (sid vid : String)
    (hsid : p.roundRectangleSessionId = some sid) (hsidValid : isCanonicalUuid sid = true)
    (hvid : p.roundRectangleValueId = some vid) (hInvalid : isValidUuid vid = false) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) = none := by
  refine runJvm_none_of_runJvmRes_none ?_
  cases p with
  | mk alg cst rr rrs rrv darkCfg qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp sps spv b7 pp pps ppv =>
    simp at hsid hvid; subst hsid; subst hvid
    let p0 : PreferencesProtoModel :=
      ⟨alg, cst, rr, some sid, some vid, darkCfg, qa, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, sps, spv, b7, pp, pps, ppv⟩
    let st0 := initPrefJvmState [(0, .ext (.prefsProto p0))] {}
    have h0 : Jvm.runJvmRes prefHooks 50 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog st0 =
        Jvm.runJvmRes prefHooks 48 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
          { st0 with pc := 2, stack := [optRRToVal rr] } := rfl
    rw [h0, step_currentShape_toResolved_call prefHooks rfl 47 _ _ rr [] rfl rfl]
    change Jvm.runJvmRes prefHooks 47 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
      { st0 with pc := 3, stack := [.ext (.rr (resolveRoundRectangle rr))], jvmHeap := pushRoundRectObj {} } = none
    have h1 : Jvm.runJvmRes prefHooks 47 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
        { st0 with pc := 3, stack := [.ext (.rr (resolveRoundRectangle rr))], jvmHeap := pushRoundRectObj {} } =
        Jvm.runJvmRes prefHooks 44 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
          { st0 with
            pc := 6
            locals := setLocal st0.locals 1 (.ext (.rr (resolveRoundRectangle rr)))
            stack := [.ext (.uuidProto sid)]
            jvmHeap := pushRoundRectObj {} } := rfl
    rw [h1, step_uuid_toResolved_call prefHooks rfl 43 _ _ sid [] hsidValid (.inl rfl) rfl rfl]
    dsimp only
    have h2 : Jvm.runJvmRes prefHooks 43 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
        { st0 with
          pc := 7
          locals := setLocal st0.locals 1 (.ext (.rr (resolveRoundRectangle rr)))
          stack := [.ext (.uuid sid)]
          jvmHeap := pushRoundRectObj {} } =
        Jvm.runJvmRes prefHooks 38 DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog
          { st0 with
            pc := 23
            locals := setLocal (setLocal st0.locals 1 (.ext (.rr (resolveRoundRectangle rr)))) 2 (.ext (.uuid sid))
            stack := [.ext (.uuidProto vid)]
            jvmHeap := pushRoundRectObj {} } := rfl
    rw [h2]
    exact step_uuid_toResolved_invalid_traps 37 _ _ vid [] hInvalid rfl rfl rfl

theorem getSyncPeriodSessionValue_missing_sid_traps (p : PreferencesProtoModel)
    (hspValid : ∀ sp, p.syncPeriod = some sp → isCanonicalIsoPeriod sp = true)
    (hsid : p.syncPeriodSessionId = none) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) = none := by
  refine runJvm_none_of_runJvmRes_none ?_
  cases p with
  | mk alg cst rr rrs rrv darkCfg qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp sps spv b7 pp pps ppv =>
    simp at hsid; subst hsid
    let p0 : PreferencesProtoModel :=
      ⟨alg, cst, rr, rrs, rrv, darkCfg, qa, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, none, spv, b7, pp, pps, ppv⟩
    let st0 := initPrefJvmState [(0, .ext (.prefsProto p0))] {}
    have hAfter : ∀ (spStr : String),
        Jvm.runJvmRes prefHooks 44
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
          { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period spStr)), stack := [.null] } = none := by
      intro spStr
      rw [step_uuid_toResolved_null_call 43 _ _ [] rfl rfl]
      rfl
    cases sp with
    | none =>
      have h0 : Jvm.runJvmRes prefHooks 50
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks 48
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with pc := 2, stack := [.null] } := rfl
      rw [h0, step_period_toResolved_null_call 47 _ _ [] rfl rfl]
      dsimp only
      have h1 : Jvm.runJvmRes prefHooks 47
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
          { st0 with pc := 3, stack := [.ext (.period "PT24H")] } =
          Jvm.runJvmRes prefHooks 44
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period "PT24H")), stack := [.null] } := rfl
      rw [h1]; exact hAfter "PT24H"
    | some spVal =>
      have hV : isCanonicalIsoPeriod spVal = true := hspValid spVal rfl
      have h0 : Jvm.runJvmRes prefHooks 50
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks 48
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with pc := 2, stack := [.ext (.periodProto spVal)] } := rfl
      rw [h0, step_period_toResolved_call prefHooks rfl 47 _ _ spVal [] hV (.inl rfl) rfl rfl]
      dsimp only
      have h1 : Jvm.runJvmRes prefHooks 47
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
          { st0 with pc := 3, stack := [.ext (.period spVal)] } =
          Jvm.runJvmRes prefHooks 44
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period spVal)), stack := [.null] } := rfl
      rw [h1]; exact hAfter spVal

theorem getSyncPeriodSessionValue_invalid_sid_traps (p : PreferencesProtoModel) (sid : String)
    (hspValid : ∀ sp, p.syncPeriod = some sp → isCanonicalIsoPeriod sp = true)
    (hsid : p.syncPeriodSessionId = some sid) (hInvalid : isValidUuid sid = false) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) = none := by
  refine runJvm_none_of_runJvmRes_none ?_
  cases p with
  | mk alg cst rr rrs rrv darkCfg qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp sps spv b7 pp pps ppv =>
    simp at hsid; subst hsid
    let p0 : PreferencesProtoModel :=
      ⟨alg, cst, rr, rrs, rrv, darkCfg, qa, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, some sid, spv, b7, pp, pps, ppv⟩
    let st0 := initPrefJvmState [(0, .ext (.prefsProto p0))] {}
    cases sp with
    | none =>
      have h1 : Jvm.runJvmRes prefHooks 50
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks 44
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period "PT24H")), stack := [.ext (.uuidProto sid)] } := rfl
      rw [h1]
      exact step_uuid_toResolved_invalid_traps 43 _ _ sid [] hInvalid rfl rfl rfl
    | some spVal =>
      have hV : isCanonicalIsoPeriod spVal = true := hspValid spVal rfl
      have h0 : Jvm.runJvmRes prefHooks 50
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks 48
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with pc := 2, stack := [.ext (.periodProto spVal)] } := rfl
      rw [h0, step_period_toResolved_call prefHooks rfl 47 _ _ spVal [] hV (.inl rfl) rfl rfl]
      dsimp only
      have h1 : Jvm.runJvmRes prefHooks 47
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
          { st0 with pc := 3, stack := [.ext (.period spVal)] } =
          Jvm.runJvmRes prefHooks 44
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period spVal)), stack := [.ext (.uuidProto sid)] } := rfl
      rw [h1]
      exact step_uuid_toResolved_invalid_traps 43 _ _ sid [] hInvalid rfl rfl rfl

theorem getSyncPeriodSessionValue_missing_vid_traps (p : PreferencesProtoModel) (sid : String)
    (hspValid : ∀ sp, p.syncPeriod = some sp → isCanonicalIsoPeriod sp = true)
    (hsid : p.syncPeriodSessionId = some sid) (hsidValid : isCanonicalUuid sid = true)
    (hvid : p.syncPeriodValueId = none) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) = none := by
  refine runJvm_none_of_runJvmRes_none ?_
  cases p with
  | mk alg cst rr rrs rrv darkCfg qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp sps spv b7 pp pps ppv =>
    simp at hsid hvid; subst hsid; subst hvid
    let p0 : PreferencesProtoModel :=
      ⟨alg, cst, rr, rrs, rrv, darkCfg, qa, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, some sid, none, b7, pp, pps, ppv⟩
    let st0 := initPrefJvmState [(0, .ext (.prefsProto p0))] {}
    have hAfter : ∀ (spStr : String),
        Jvm.runJvmRes prefHooks 44
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
          { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period spStr)), stack := [.ext (.uuidProto sid)] } = none := by
      intro spStr
      rw [step_uuid_toResolved_call prefHooks rfl 43 _ _ sid [] hsidValid (.inl rfl) rfl rfl]
      dsimp only
      have h2 : Jvm.runJvmRes prefHooks 43
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
          { st0 with pc := 7, locals := setLocal st0.locals 1 (.ext (.period spStr)), stack := [.ext (.uuid sid)] } =
          Jvm.runJvmRes prefHooks 38
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with
              pc := 23
              locals := setLocal (setLocal st0.locals 1 (.ext (.period spStr))) 2 (.ext (.uuid sid))
              stack := [.null] } := rfl
      rw [h2, step_uuid_toResolved_null_call 37 _ _ [] rfl rfl]
      rfl
    cases sp with
    | none =>
      have h0 : Jvm.runJvmRes prefHooks 50
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks 48
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with pc := 2, stack := [.null] } := rfl
      rw [h0, step_period_toResolved_null_call 47 _ _ [] rfl rfl]
      dsimp only
      have h1 : Jvm.runJvmRes prefHooks 47
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
          { st0 with pc := 3, stack := [.ext (.period "PT24H")] } =
          Jvm.runJvmRes prefHooks 44
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period "PT24H")), stack := [.ext (.uuidProto sid)] } := rfl
      rw [h1]; exact hAfter "PT24H"
    | some spVal =>
      have hV : isCanonicalIsoPeriod spVal = true := hspValid spVal rfl
      have h0 : Jvm.runJvmRes prefHooks 50
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks 48
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with pc := 2, stack := [.ext (.periodProto spVal)] } := rfl
      rw [h0, step_period_toResolved_call prefHooks rfl 47 _ _ spVal [] hV (.inl rfl) rfl rfl]
      dsimp only
      have h1 : Jvm.runJvmRes prefHooks 47
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
          { st0 with pc := 3, stack := [.ext (.period spVal)] } =
          Jvm.runJvmRes prefHooks 44
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period spVal)), stack := [.ext (.uuidProto sid)] } := rfl
      rw [h1]; exact hAfter spVal

theorem getSyncPeriodSessionValue_invalid_vid_traps (p : PreferencesProtoModel) (sid vid : String)
    (hspValid : ∀ sp, p.syncPeriod = some sp → isCanonicalIsoPeriod sp = true)
    (hsid : p.syncPeriodSessionId = some sid) (hsidValid : isCanonicalUuid sid = true)
    (hvid : p.syncPeriodValueId = some vid) (hInvalid : isValidUuid vid = false) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) = none := by
  refine runJvm_none_of_runJvmRes_none ?_
  cases p with
  | mk alg cst rr rrs rrv darkCfg qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp sps spv b7 pp pps ppv =>
    simp at hsid hvid; subst hsid; subst hvid
    let p0 : PreferencesProtoModel :=
      ⟨alg, cst, rr, rrs, rrv, darkCfg, qa, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, some sid, some vid, b7, pp, pps, ppv⟩
    let st0 := initPrefJvmState [(0, .ext (.prefsProto p0))] {}
    have hAfter : ∀ (spStr : String),
        Jvm.runJvmRes prefHooks 44
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
          { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period spStr)), stack := [.ext (.uuidProto sid)] } = none := by
      intro spStr
      rw [step_uuid_toResolved_call prefHooks rfl 43 _ _ sid [] hsidValid (.inl rfl) rfl rfl]
      dsimp only
      have h2 : Jvm.runJvmRes prefHooks 43
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
          { st0 with pc := 7, locals := setLocal st0.locals 1 (.ext (.period spStr)), stack := [.ext (.uuid sid)] } =
          Jvm.runJvmRes prefHooks 38
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with
              pc := 23
              locals := setLocal (setLocal st0.locals 1 (.ext (.period spStr))) 2 (.ext (.uuid sid))
              stack := [.ext (.uuidProto vid)] } := rfl
      rw [h2]
      exact step_uuid_toResolved_invalid_traps 37 _ _ vid [] hInvalid rfl rfl rfl
    cases sp with
    | none =>
      have h1 : Jvm.runJvmRes prefHooks 50
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks 44
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period "PT24H")), stack := [.ext (.uuidProto sid)] } := rfl
      rw [h1]; exact hAfter "PT24H"
    | some spVal =>
      have hV : isCanonicalIsoPeriod spVal = true := hspValid spVal rfl
      have h0 : Jvm.runJvmRes prefHooks 50
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks 48
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with pc := 2, stack := [.ext (.periodProto spVal)] } := rfl
      rw [h0, step_period_toResolved_call prefHooks rfl 47 _ _ spVal [] hV (.inl rfl) rfl rfl]
      dsimp only
      have h1 : Jvm.runJvmRes prefHooks 47
          DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
          { st0 with pc := 3, stack := [.ext (.period spVal)] } =
          Jvm.runJvmRes prefHooks 44
            DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
            { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period spVal)), stack := [.ext (.uuidProto sid)] } := rfl
      rw [h1]; exact hAfter spVal

theorem getPruningPeriodSessionValue_missing_sid_traps (p : PreferencesProtoModel)
    (hppValid : ∀ pp, p.pruningPeriod = some pp → isCanonicalIsoPeriod pp = true)
    (hsid : p.pruningPeriodSessionId = none) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) = none := by
  refine runJvm_none_of_runJvmRes_none ?_
  cases p with
  | mk alg cst rr rrs rrv darkCfg qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp sps spv b7 pp pps ppv =>
    simp at hsid; subst hsid
    let p0 : PreferencesProtoModel :=
      ⟨alg, cst, rr, rrs, rrv, darkCfg, qa, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, sps, spv, b7, pp, none, ppv⟩
    let st0 := initPrefJvmState [(0, .ext (.prefsProto p0))] {}
    have hAfter : ∀ (ppStr : String),
        Jvm.runJvmRes prefHooks 44
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
          { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period ppStr)), stack := [.null] } = none := by
      intro ppStr
      rw [step_uuid_toResolved_null_call 43 _ _ [] rfl rfl]
      rfl
    cases pp with
    | none =>
      have h0 : Jvm.runJvmRes prefHooks 50
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks 48
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 2, stack := [.null] } := rfl
      rw [h0, step_period_toResolved_null_call 47 _ _ [] rfl rfl]
      dsimp only
      have h1 : Jvm.runJvmRes prefHooks 47
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
          { st0 with pc := 3, stack := [.ext (.period "PT24H")] } =
          Jvm.runJvmRes prefHooks 44
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period "PT24H")), stack := [.null] } := rfl
      rw [h1]; exact hAfter "PT24H"
    | some ppVal =>
      have hV : isCanonicalIsoPeriod ppVal = true := hppValid ppVal rfl
      have h0 : Jvm.runJvmRes prefHooks 50
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks 48
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 2, stack := [.ext (.periodProto ppVal)] } := rfl
      rw [h0, step_period_toResolved_call prefHooks rfl 47 _ _ ppVal [] hV (.inl rfl) rfl rfl]
      dsimp only
      have h1 : Jvm.runJvmRes prefHooks 47
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
          { st0 with pc := 3, stack := [.ext (.period ppVal)] } =
          Jvm.runJvmRes prefHooks 44
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period ppVal)), stack := [.null] } := rfl
      rw [h1]; exact hAfter ppVal

theorem getPruningPeriodSessionValue_invalid_sid_traps (p : PreferencesProtoModel) (sid : String)
    (hppValid : ∀ pp, p.pruningPeriod = some pp → isCanonicalIsoPeriod pp = true)
    (hsid : p.pruningPeriodSessionId = some sid) (hInvalid : isValidUuid sid = false) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) = none := by
  refine runJvm_none_of_runJvmRes_none ?_
  cases p with
  | mk alg cst rr rrs rrv darkCfg qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp sps spv b7 pp pps ppv =>
    simp at hsid; subst hsid
    let p0 : PreferencesProtoModel :=
      ⟨alg, cst, rr, rrs, rrv, darkCfg, qa, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, sps, spv, b7, pp, some sid, ppv⟩
    let st0 := initPrefJvmState [(0, .ext (.prefsProto p0))] {}
    cases pp with
    | none =>
      have h0 : Jvm.runJvmRes prefHooks 50
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks 48
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 2, stack := [.null] } := rfl
      rw [h0, step_period_toResolved_null_call 47 _ _ [] rfl rfl]
      dsimp only
      have h1 : Jvm.runJvmRes prefHooks 47
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
          { st0 with pc := 3, stack := [.ext (.period "PT24H")] } =
          Jvm.runJvmRes prefHooks 44
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period "PT24H")), stack := [.ext (.uuidProto sid)] } := rfl
      rw [h1]
      exact step_uuid_toResolved_invalid_traps 43 _ _ sid [] hInvalid rfl rfl rfl
    | some ppVal =>
      have hV : isCanonicalIsoPeriod ppVal = true := hppValid ppVal rfl
      have h0 : Jvm.runJvmRes prefHooks 50
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks 48
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 2, stack := [.ext (.periodProto ppVal)] } := rfl
      rw [h0, step_period_toResolved_call prefHooks rfl 47 _ _ ppVal [] hV (.inl rfl) rfl rfl]
      dsimp only
      have h1 : Jvm.runJvmRes prefHooks 47
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
          { st0 with pc := 3, stack := [.ext (.period ppVal)] } =
          Jvm.runJvmRes prefHooks 44
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period ppVal)), stack := [.ext (.uuidProto sid)] } := rfl
      rw [h1]
      exact step_uuid_toResolved_invalid_traps 43 _ _ sid [] hInvalid rfl rfl rfl

theorem getPruningPeriodSessionValue_missing_vid_traps (p : PreferencesProtoModel) (sid : String)
    (hppValid : ∀ pp, p.pruningPeriod = some pp → isCanonicalIsoPeriod pp = true)
    (hsid : p.pruningPeriodSessionId = some sid) (hsidValid : isCanonicalUuid sid = true)
    (hvid : p.pruningPeriodValueId = none) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) = none := by
  refine runJvm_none_of_runJvmRes_none ?_
  cases p with
  | mk alg cst rr rrs rrv darkCfg qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp sps spv b7 pp pps ppv =>
    simp at hsid hvid; subst hsid; subst hvid
    let p0 : PreferencesProtoModel :=
      ⟨alg, cst, rr, rrs, rrv, darkCfg, qa, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, sps, spv, b7, pp, some sid, none⟩
    let st0 := initPrefJvmState [(0, .ext (.prefsProto p0))] {}
    have hAfter : ∀ (ppStr : String),
        Jvm.runJvmRes prefHooks 44
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
          { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period ppStr)), stack := [.ext (.uuidProto sid)] } = none := by
      intro ppStr
      rw [step_uuid_toResolved_call prefHooks rfl 43 _ _ sid [] hsidValid (.inl rfl) rfl rfl]
      dsimp only
      have h2 : Jvm.runJvmRes prefHooks 43
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
          { st0 with pc := 7, locals := setLocal st0.locals 1 (.ext (.period ppStr)), stack := [.ext (.uuid sid)] } =
          Jvm.runJvmRes prefHooks 38
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with
              pc := 23
              locals := setLocal (setLocal st0.locals 1 (.ext (.period ppStr))) 2 (.ext (.uuid sid))
              stack := [.null] } := rfl
      rw [h2, step_uuid_toResolved_null_call 37 _ _ [] rfl rfl]
      rfl
    cases pp with
    | none =>
      have h0 : Jvm.runJvmRes prefHooks 50
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks 48
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 2, stack := [.null] } := rfl
      rw [h0, step_period_toResolved_null_call 47 _ _ [] rfl rfl]
      dsimp only
      have h1 : Jvm.runJvmRes prefHooks 47
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
          { st0 with pc := 3, stack := [.ext (.period "PT24H")] } =
          Jvm.runJvmRes prefHooks 44
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period "PT24H")), stack := [.ext (.uuidProto sid)] } := rfl
      rw [h1]; exact hAfter "PT24H"
    | some ppVal =>
      have hV : isCanonicalIsoPeriod ppVal = true := hppValid ppVal rfl
      have h0 : Jvm.runJvmRes prefHooks 50
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks 48
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 2, stack := [.ext (.periodProto ppVal)] } := rfl
      rw [h0, step_period_toResolved_call prefHooks rfl 47 _ _ ppVal [] hV (.inl rfl) rfl rfl]
      dsimp only
      have h1 : Jvm.runJvmRes prefHooks 47
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
          { st0 with pc := 3, stack := [.ext (.period ppVal)] } =
          Jvm.runJvmRes prefHooks 44
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period ppVal)), stack := [.ext (.uuidProto sid)] } := rfl
      rw [h1]; exact hAfter ppVal

theorem getPruningPeriodSessionValue_invalid_vid_traps (p : PreferencesProtoModel) (sid vid : String)
    (hppValid : ∀ pp, p.pruningPeriod = some pp → isCanonicalIsoPeriod pp = true)
    (hsid : p.pruningPeriodSessionId = some sid) (hsidValid : isCanonicalUuid sid = true)
    (hvid : p.pruningPeriodValueId = some vid) (hInvalid : isValidUuid vid = false) :
    Jvm.runJvm prefHooks 50 DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
      (initPrefJvmState [(0, .ext (.prefsProto p))] {}) = none := by
  refine runJvm_none_of_runJvmRes_none ?_
  cases p with
  | mk alg cst rr rrs rrv darkCfg qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp sps spv b7 pp pps ppv =>
    simp at hsid hvid; subst hsid; subst hvid
    let p0 : PreferencesProtoModel :=
      ⟨alg, cst, rr, rrs, rrv, darkCfg, qa, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, sps, spv, b7, pp, some sid, some vid⟩
    let st0 := initPrefJvmState [(0, .ext (.prefsProto p0))] {}
    have hAfter : ∀ (ppStr : String),
        Jvm.runJvmRes prefHooks 44
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
          { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period ppStr)), stack := [.ext (.uuidProto sid)] } = none := by
      intro ppStr
      rw [step_uuid_toResolved_call prefHooks rfl 43 _ _ sid [] hsidValid (.inl rfl) rfl rfl]
      dsimp only
      have h2 : Jvm.runJvmRes prefHooks 43
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
          { st0 with pc := 7, locals := setLocal st0.locals 1 (.ext (.period ppStr)), stack := [.ext (.uuid sid)] } =
          Jvm.runJvmRes prefHooks 38
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with
              pc := 23
              locals := setLocal (setLocal st0.locals 1 (.ext (.period ppStr))) 2 (.ext (.uuid sid))
              stack := [.ext (.uuidProto vid)] } := rfl
      rw [h2]
      exact step_uuid_toResolved_invalid_traps 37 _ _ vid [] hInvalid rfl rfl rfl
    cases pp with
    | none =>
      have h1 : Jvm.runJvmRes prefHooks 50
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks 44
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period "PT24H")), stack := [.ext (.uuidProto sid)] } := rfl
      rw [h1]; exact hAfter "PT24H"
    | some ppVal =>
      have hV : isCanonicalIsoPeriod ppVal = true := hppValid ppVal rfl
      have h0 : Jvm.runJvmRes prefHooks 50
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog st0 =
          Jvm.runJvmRes prefHooks 48
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 2, stack := [.ext (.periodProto ppVal)] } := rfl
      rw [h0, step_period_toResolved_call prefHooks rfl 47 _ _ ppVal [] hV (.inl rfl) rfl rfl]
      dsimp only
      have h1 : Jvm.runJvmRes prefHooks 47
          DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
          { st0 with pc := 3, stack := [.ext (.period ppVal)] } =
          Jvm.runJvmRes prefHooks 44
            DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
            { st0 with pc := 6, locals := setLocal st0.locals 1 (.ext (.period ppVal)), stack := [.ext (.uuidProto sid)] } := rfl
      rw [h1]; exact hAfter ppVal

end Preferences.KotlinJvmVerification

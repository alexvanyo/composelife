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

import JvmSemantics
import JvmBytecode

namespace SessionValue.JvmVerification

open SessionValue.JvmBytecode

theorem svMap_equiv (sv : SessionValue Nat) (f : Nat → Nat) :
    runJvm 30 f_SessionValue_SessionValue_map___redArg_prog
        (initJvmState [(0, .ext (.sv sv)), (1, .ext (.fn f))]) =
      some (.ext (.sv (sv.map f))) := by
  rfl

theorem getLocalSessionId_equiv (info : LocalSessionInfo) :
    runJvm 30 getLocalSessionId_prog (initJvmState [(0, .ext (.info info))]) =
      some (.ext (.uuid info.localSessionId)) := by
  cases info <;> rfl

theorem getPreLocalSessionId_equiv (info : LocalSessionInfo) :
    runJvm 30 getPreLocalSessionId_prog (initJvmState [(0, .ext (.info info))]) =
      some (.ext (.uuid info.preLocalSessionId)) := by
  cases info <;> rfl

theorem isLocalSessionActive_equiv (info : LocalSessionInfo) :
    runJvm 30 isLocalSessionActive_prog (initJvmState [(0, .ext (.info info))]) =
      some (.bool info.isLocalSessionActive) := by
  cases info <;> rfl

theorem stateSessionValue_equiv (st : State Nat) :
    runJvm 30 f_SessionValue_State_sessionValue___redArg_prog (initJvmState [(0, .ext (.st st))]) =
      some (.ext (.sv st.sessionValue)) := by
  rcases st with ⟨_, _, _, _ | lv⟩ <;> rfl

private theorem runJvm_step_areEqual (fuel : Nat) (prog : List JvmInstr) (st : JvmState)
    (a b : Uuid) (rest : List JvmVal)
    (hinstr : prog[st.pc]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z"))
    (hstack : st.stack = .ext (.uuid b) :: .ext (.uuid a) :: rest) :
    runJvm (fuel + 1) prog st =
    runJvm fuel prog { st with pc := st.pc + 1, stack := .bool (a == b) :: rest } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack
  subst hstack
  have h1 : (Jvm.JvmVal.ext (.uuid a)).equalsModeled jh (fun e => svHooks.beqExt e e) = true := by
    exact beq_self_eq_true a
  have h2 : (Jvm.JvmVal.ext (.uuid b)).equalsModeled jh (fun e => svHooks.beqExt e e) = true := by
    exact beq_self_eq_true b
  have hStep := Jvm.stepInstr_areEqual svHooks (pc := pc) (a := .ext (.uuid a)) (b := .ext (.uuid b))
    (stkRest := rest) (locs := locs) (jh := jh) (hp := hp) h1 h2
  unfold runJvm
  rw [Jvm.runJvm, hinstr]
  dsimp only
  rw [hStep]
  rfl

theorem stateInfo_equiv (st : State Nat) :
    runJvm 60 f_SessionValue_State_info___redArg_prog (initJvmState [(0, .ext (.st st))]) =
      some (.ext (.info st.info)) := by
  rcases st with ⟨ub, uv, lid, _ | lv⟩
  · rfl
  · let st0 := initJvmState [(0, .ext (.st ⟨ub, uv, lid, some lv⟩))]
    let loc47 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      1 (.ext (.sv lv))) 2 (.ext (.sv uv))) 3 (.ext (.uuid ub))) 4 (.ext (.uuid lid)))
      5 (.ext (.uuid uv.sessionId))) 6 (.ext (.uuid uv.valueId)))
      7 (.ext (.uuid lv.sessionId))) 8 (.ext (.uuid lv.valueId))
    have h0 : runJvm 60 f_SessionValue_State_info___redArg_prog st0 =
        runJvm 29 f_SessionValue_State_info___redArg_prog
          { st0 with
            pc := 47
            locals := loc47
            stack := [.ext (.uuid lv.sessionId), .ext (.uuid uv.sessionId)] } := rfl
    rw [h0, runJvm_step_areEqual 28 _ _ uv.sessionId lv.sessionId [] rfl rfl]
    by_cases h1 : (uv.sessionId == lv.sessionId) = true
    · rw [h1]
      have hmid : runJvm 28 f_SessionValue_State_info___redArg_prog
          { st0 with pc := 48, locals := loc47, stack := [.bool true] } =
          runJvm 22 f_SessionValue_State_info___redArg_prog
            { st0 with
              pc := 64
              locals := loc47
              stack := [.ext (.uuid lv.valueId), .ext (.uuid uv.valueId), .ext (.uuid lid),
                .allocRef "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active",
                .allocRef "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active"] } := rfl
      rw [hmid, runJvm_step_areEqual 21 _ _ uv.valueId lv.valueId _ rfl rfl]
      simp [SessionValue.State.info, h1]
      rfl
    · have h1f : (uv.sessionId == lv.sessionId) = false := Bool.eq_false_iff.mpr h1
      rw [h1f]
      have hmid : runJvm 28 f_SessionValue_State_info___redArg_prog
          { st0 with pc := 48, locals := loc47, stack := [.bool false] } =
          runJvm 22 f_SessionValue_State_info___redArg_prog
            { st0 with
              pc := 54
              locals := loc47
              stack := [.ext (.uuid lv.sessionId), .ext (.uuid uv.sessionId), .ext (.uuid lid),
                .allocRef "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active",
                .allocRef "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active"] } := rfl
      rw [hmid, runJvm_step_areEqual 21 _ _ uv.sessionId lv.sessionId _ rfl rfl]
      simp [SessionValue.State.info, h1f]
      rfl

theorem stepSetValue_redArg_equiv (st : State Nat) (v : Nat) (vid : Uuid) :
    runJvm 50 f_SessionValue_stepSetValue___redArg_prog
      (initJvmState [(0, .ext (.st st)), (1, .ext (.obj v)), (2, .ext (.uuid vid))]) =
      let res := SessionValue.stepSetValue st v vid
      some (.pair (.ext (.st res.1)) (.pair (.ext (.sv res.2.1)) (.ext (.sv res.2.2)))) := by
  rfl

theorem stepSetValue_equiv (st : State Nat) (v : Nat) (vid : Uuid) :
    runJvm 80 stepSetValue_prog
      (initJvmState [(0, .ext (.st st)), (1, .ext (.obj v)), (2, .ext (.uuid vid))]) =
      let res := SessionValue.stepSetValue st v vid
      some (.pair (.ext (.st res.1)) (.pair (.ext (.sv res.2.1)) (.ext (.sv res.2.2)))) := by
  rfl

theorem isCurrentSessionUpdate_redArg_equiv (info : LocalSessionInfo) (newVal : SessionValue Nat) :
    runJvm 30 f_SessionValue_LocalSessionInfo_isCurrentSessionUpdate___redArg_prog
      (initJvmState [(0, .ext (.info info)), (1, .ext (.sv newVal))]) =
      some (.bool (info.isCurrentSessionUpdate newVal)) := by
  cases info with
  | active cur up prev =>
    let st0 := initJvmState [(0, .ext (.info (.active cur up prev))), (1, .ext (.sv newVal))]
    have h0 : runJvm 30 f_SessionValue_LocalSessionInfo_isCurrentSessionUpdate___redArg_prog st0 =
        runJvm 10 f_SessionValue_LocalSessionInfo_isCurrentSessionUpdate___redArg_prog
          { st0 with
            pc := 20
            locals := setLocal (setLocal (setLocal st0.locals
              2 (.ext (.info (.active cur up prev)))) 3 (.ext (.uuid newVal.sessionId))) 4 (.ext (.uuid cur))
            stack := [.ext (.uuid cur), .ext (.uuid newVal.sessionId)] } := rfl
    rw [h0, runJvm_step_areEqual 9 _ _ newVal.sessionId cur [] rfl rfl]
    rfl
  | inactive cur nxt =>
    let st0 := initJvmState [(0, .ext (.info (.inactive cur nxt))), (1, .ext (.sv newVal))]
    have h0 : runJvm 30 f_SessionValue_LocalSessionInfo_isCurrentSessionUpdate___redArg_prog st0 =
        runJvm 7 f_SessionValue_LocalSessionInfo_isCurrentSessionUpdate___redArg_prog
          { st0 with
            pc := 34
            locals := setLocal (setLocal (setLocal st0.locals
              2 (.ext (.info (.inactive cur nxt)))) 3 (.ext (.uuid newVal.sessionId))) 4 (.ext (.uuid nxt))
            stack := [.ext (.uuid nxt), .ext (.uuid newVal.sessionId)] } := rfl
    rw [h0, runJvm_step_areEqual 6 _ _ newVal.sessionId nxt [] rfl rfl]
    rfl

theorem isCurrentSessionUpdate_equiv (info : LocalSessionInfo) (newVal : SessionValue Nat) :
    runJvm 30 isCurrentSessionUpdate_prog
      (initJvmState [(0, .ext (.info info)), (1, .ext (.sv newVal))]) =
      some (.bool (info.isCurrentSessionUpdate newVal)) := by
  rfl

private theorem stepSetValueFromUpstream_tail_run (k : Nat) (st : JvmState)
    (ub : Uuid) (newUp : SessionValue Nat) (locId : Uuid) (locVal : Option (SessionValue Nat))
    (hToEq : runJvm (k + 15) f_SessionValue_stepSetValueFromUpstream___redArg_prog st =
      runJvm (k + 13) f_SessionValue_stepSetValueFromUpstream___redArg_prog
        { st with pc := 109, stack := [.ext (.uuid newUp.sessionId), .ext (.uuid locId)] })
    (hTrue : runJvm (k + 12) f_SessionValue_stepSetValueFromUpstream___redArg_prog
        { st with pc := 110, stack := [.bool true] } =
      some (.ext (.st ⟨ub, newUp, locId, locVal⟩)))
    (hFalse : runJvm (k + 12) f_SessionValue_stepSetValueFromUpstream___redArg_prog
        { st with pc := 110, stack := [.bool false] } =
      some (.ext (.st ⟨newUp.sessionId, newUp, locId, locVal⟩))) :
    runJvm (k + 15) f_SessionValue_stepSetValueFromUpstream___redArg_prog st =
    some (.ext (.st ⟨if locId == newUp.sessionId then ub else newUp.sessionId, newUp, locId, locVal⟩)) := by
  rw [hToEq, runJvm_step_areEqual (k + 12) _ _ locId newUp.sessionId [] rfl rfl]
  by_cases hEq : (locId == newUp.sessionId) = true
  · rw [hEq, hTrue]; rfl
  · have hEqF : (locId == newUp.sessionId) = false := Bool.eq_false_iff.mpr hEq
    rw [hEqF, hFalse]; rfl

theorem stepSetValueFromUpstream_redArg_equiv (st : State Nat) (newUp : SessionValue Nat) (fresh : Uuid) :
    runJvm 140 f_SessionValue_stepSetValueFromUpstream___redArg_prog
      (initJvmState [(0, .ext (.st st)), (1, .ext (.sv newUp)), (2, .ext (.uuid fresh))]) =
      some (.ext (.st (SessionValue.stepSetValueFromUpstream st newUp fresh))) := by
  rcases st with ⟨ub, uv, lid, locVal⟩
  let st0 := initJvmState [(0, .ext (.st ⟨ub, uv, lid, locVal⟩)), (1, .ext (.sv newUp)), (2, .ext (.uuid fresh))]
  let locals15 :=
    setLocal (setLocal st0.locals 3 (.ext (.uuid newUp.sessionId))) 4 (.ext (.uuid newUp.valueId))
  let locals35 :=
    setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locals15
      5 .null) 6 .null) 7 .null) 8 .null) 9 .null) 10 .null) 11 (.i32 0))
      12 (.ext (.uuid ub))) 13 (.ext (.sv uv))
  let locals51raw :=
    setLocal (setLocal (setLocal (setLocal (setLocal locals35
      14 (.ext (.uuid lid))) 15 (optSvToVal locVal)) 16 (.i32 0))
      17 (.ext (.uuid uv.sessionId))) 18 (.ext (.uuid uv.valueId))
  let locals51 : Nat → JvmVal := fun
    | 0 => .ext (.st ⟨ub, uv, lid, locVal⟩)
    | 1 => .ext (.sv newUp)
    | 2 => .ext (.uuid fresh)
    | 3 => .ext (.uuid newUp.sessionId)
    | 4 => .ext (.uuid newUp.valueId)
    | 5 => .null
    | 6 => .null
    | 7 => .null
    | 8 => .null
    | 9 => .null
    | 10 => .null
    | 11 => .i32 0
    | 12 => .ext (.uuid ub)
    | 13 => .ext (.sv uv)
    | 14 => .ext (.uuid lid)
    | 15 => optSvToVal locVal
    | 16 => .i32 0
    | 17 => .ext (.uuid uv.sessionId)
    | 18 => .ext (.uuid uv.valueId)
    | _ => .null
  have hLoc51 : locals51raw = locals51 := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
    | n + 19 =>
      dsimp only [locals51raw, locals35, locals15, st0, initJvmState, Jvm.initJvmState, setLocal, locals51,
        List.foldl_cons, List.foldl_nil]
      repeat rw [ite_eq_right (by omega)]
      rfl
  have hMid : ∀ (k : Nat),
      runJvm (k + 42) f_SessionValue_stepSetValueFromUpstream___redArg_prog
        { st0 with pc := 65, locals := setLocal locals51 16 (.i32 1), stack := [] } =
      some (.ext (.st (
        match locVal with
        | some lv =>
          if newUp.sessionId == lv.sessionId then
            ⟨if lid == newUp.sessionId then ub else newUp.sessionId, newUp, lid, some lv⟩
          else
            ⟨if fresh == newUp.sessionId then ub else newUp.sessionId, newUp, fresh, none⟩
        | none =>
          ⟨if fresh == newUp.sessionId then ub else newUp.sessionId, newUp, fresh, none⟩))) := by
    intro k
    cases locVal with
    | none =>
      let st107 : JvmState :=
        { st0 with
          pc := 107
          locals := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
            (setLocal locals51 16 (.i32 1))
            8 (.ext (.uuid ub))) 9 (.ext (.uuid lid))) 10 .null) 11 (.i32 1))
            5 (.ext (.uuid ub))) 6 (.ext (.uuid fresh))) 7 .null
          stack := [] }
      have hTo107 : runJvm (k + 42) f_SessionValue_stepSetValueFromUpstream___redArg_prog
          { st0 with pc := 65, locals := setLocal locals51 16 (.i32 1), stack := [] } =
          runJvm (k + 23) f_SessionValue_stepSetValueFromUpstream___redArg_prog st107 := rfl
      rw [hTo107, show k + 23 = (k + 8) + 15 by omega]
      exact stepSetValueFromUpstream_tail_run (k + 8) st107 ub newUp fresh none rfl rfl rfl
    | some lv =>
      have hTo81 : runJvm (k + 42) f_SessionValue_stepSetValueFromUpstream___redArg_prog
          { st0 with pc := 65, locals := setLocal locals51 16 (.i32 1), stack := [] } =
          runJvm (k + 35) f_SessionValue_stepSetValueFromUpstream___redArg_prog
            { st0 with
              pc := 81
              locals := setLocal (setLocal locals51 16 (.i32 1)) 19 (.ext (.uuid lv.sessionId))
              stack := [.ext (.uuid lv.sessionId), .ext (.uuid newUp.sessionId)] } := rfl
      rw [hTo81, runJvm_step_areEqual (k + 34) _ _ newUp.sessionId lv.sessionId [] rfl rfl]
      by_cases hMatch : (newUp.sessionId == lv.sessionId) = true
      · rw [hMatch]
        let st107 : JvmState :=
          { st0 with
            pc := 107
            locals := setLocal (setLocal (setLocal (setLocal (setLocal locals51 16 (.i32 1))
              19 (.ext (.uuid lv.sessionId))) 5 (.ext (.uuid ub))) 6 (.ext (.uuid lid)))
              7 (.ext (.sv lv))
            stack := [] }
        have hTo107 : runJvm (k + 34) f_SessionValue_stepSetValueFromUpstream___redArg_prog
            { st0 with
              pc := 82
              locals := setLocal (setLocal locals51 16 (.i32 1)) 19 (.ext (.uuid lv.sessionId))
              stack := [.bool true] } =
            runJvm (k + 26) f_SessionValue_stepSetValueFromUpstream___redArg_prog st107 := rfl
        rw [hTo107, show k + 26 = (k + 11) + 15 by omega]
        simpa [hMatch] using stepSetValueFromUpstream_tail_run (k + 11) st107 ub newUp lid (some lv) rfl rfl rfl
      · have hMatchF : (newUp.sessionId == lv.sessionId) = false := Bool.eq_false_iff.mpr hMatch
        rw [hMatchF]
        let st107 : JvmState :=
          { st0 with
            pc := 107
            locals := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
              (setLocal locals51 16 (.i32 1))
              19 (.ext (.uuid lv.sessionId))) 8 (.ext (.uuid ub))) 9 (.ext (.uuid lid)))
              10 (.ext (.sv lv))) 11 (.i32 1)) 5 (.ext (.uuid ub))) 6 (.ext (.uuid fresh))) 7 .null
            stack := [] }
        have hTo107 : runJvm (k + 34) f_SessionValue_stepSetValueFromUpstream___redArg_prog
            { st0 with
              pc := 82
              locals := setLocal (setLocal locals51 16 (.i32 1)) 19 (.ext (.uuid lv.sessionId))
              stack := [.bool false] } =
            runJvm (k + 16) f_SessionValue_stepSetValueFromUpstream___redArg_prog st107 := rfl
        rw [hTo107, show k + 16 = (k + 1) + 15 by omega]
        simpa [hMatchF] using stepSetValueFromUpstream_tail_run (k + 1) st107 ub newUp fresh none rfl rfl rfl
  have h0a : ∀ k, runJvm (k + 15) f_SessionValue_stepSetValueFromUpstream___redArg_prog st0 =
      runJvm k f_SessionValue_stepSetValueFromUpstream___redArg_prog
        { st0 with pc := 15, locals := locals15, stack := [] } := fun _ => rfl
  have h0b : ∀ k, runJvm (k + 20) f_SessionValue_stepSetValueFromUpstream___redArg_prog
        { st0 with pc := 15, locals := locals15, stack := [] } =
      runJvm k f_SessionValue_stepSetValueFromUpstream___redArg_prog
        { st0 with pc := 35, locals := locals35, stack := [] } := fun _ => rfl
  have h0c : ∀ k, runJvm (k + 16) f_SessionValue_stepSetValueFromUpstream___redArg_prog
        { st0 with pc := 35, locals := locals35, stack := [] } =
      runJvm k f_SessionValue_stepSetValueFromUpstream___redArg_prog
        { st0 with
          pc := 51
          locals := locals51raw
          stack := [.ext (.uuid uv.sessionId), .ext (.uuid newUp.sessionId)] } := fun _ => rfl
  rw [h0a 125, h0b 105, h0c 89, hLoc51, runJvm_step_areEqual 88 _ _ newUp.sessionId uv.sessionId [] rfl rfl]
  by_cases hSid : (newUp.sessionId == uv.sessionId) = true
  · rw [hSid]
    have h56 : ∀ k, runJvm (k + 3) f_SessionValue_stepSetValueFromUpstream___redArg_prog
        { st0 with pc := 52, locals := locals51, stack := [.bool true] } =
        runJvm k f_SessionValue_stepSetValueFromUpstream___redArg_prog
          { st0 with
            pc := 58
            locals := locals51
            stack := [.ext (.uuid uv.valueId), .ext (.uuid newUp.valueId)] } := fun _ => rfl
    rw [h56 85, runJvm_step_areEqual 84 _ _ newUp.valueId uv.valueId [] rfl rfl]
    by_cases hVid : (newUp.valueId == uv.valueId) = true
    · rw [hVid]
      have hRet : runJvm 84 f_SessionValue_stepSetValueFromUpstream___redArg_prog
          { st0 with pc := 59, locals := locals51, stack := [.bool true] } =
          some (.ext (.st ⟨ub, uv, lid, locVal⟩)) := rfl
      rw [hRet]
      have hEqS : newUp.sessionId = uv.sessionId := beq_iff_eq.mp hSid
      have hEqV : newUp.valueId = uv.valueId := beq_iff_eq.mp hVid
      unfold SessionValue.stepSetValueFromUpstream
      simp [hEqS, hEqV]
    · have hVidF : (newUp.valueId == uv.valueId) = false := Bool.eq_false_iff.mpr hVid
      rw [hVidF]
      have h65 : ∀ k, runJvm (k + 4) f_SessionValue_stepSetValueFromUpstream___redArg_prog
          { st0 with pc := 59, locals := locals51, stack := [.bool false] } =
          runJvm k f_SessionValue_stepSetValueFromUpstream___redArg_prog
            { st0 with pc := 65, locals := setLocal locals51 16 (.i32 1), stack := [] } := fun _ => rfl
      rw [h65 (38 + 42), hMid 38]
      have hNeV : newUp.valueId ≠ uv.valueId := fun h => hVid (beq_iff_eq.mpr h)
      unfold SessionValue.stepSetValueFromUpstream
      cases locVal with
      | none =>
        simp [hNeV, beq_iff_eq]
      | some lv =>
        by_cases hLv : newUp.sessionId = lv.sessionId <;>
          simp [hNeV, hLv, beq_iff_eq]
  · have hSidF : (newUp.sessionId == uv.sessionId) = false := Bool.eq_false_iff.mpr hSid
    rw [hSidF]
    have h65 : ∀ k, runJvm (k + 4) f_SessionValue_stepSetValueFromUpstream___redArg_prog
        { st0 with pc := 52, locals := locals51, stack := [.bool false] } =
        runJvm k f_SessionValue_stepSetValueFromUpstream___redArg_prog
          { st0 with pc := 65, locals := setLocal locals51 16 (.i32 1), stack := [] } := fun _ => rfl
    rw [h65 (42 + 42), hMid 42]
    have hNeS : newUp.sessionId ≠ uv.sessionId := fun h => hSid (beq_iff_eq.mpr h)
    unfold SessionValue.stepSetValueFromUpstream
    cases locVal with
    | none =>
      simp [hNeS, beq_iff_eq]
    | some lv =>
      by_cases hLv : newUp.sessionId = lv.sessionId
      · have hLvNeU : lv.sessionId ≠ uv.sessionId := hLv ▸ hNeS
        simp [hLv, hLvNeU, beq_iff_eq]
      · simp [hNeS, hLv, beq_iff_eq]

theorem stepSetValueFromUpstream_equiv (st : State Nat) (newUp : SessionValue Nat) (fresh : Uuid) :
    runJvm 30 stepSetValueFromUpstream_prog
      (initJvmState [(0, .ext (.st st)), (1, .ext (.sv newUp)), (2, .ext (.uuid fresh))]) =
      some (.ext (.st (SessionValue.stepSetValueFromUpstream st newUp fresh))) := by
  rfl

end SessionValue.JvmVerification

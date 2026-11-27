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
import KotlinJvmSemantics
import KotlinJvmBytecode
import models.SessionValueHolderModel
import theorems.SessionValueHolderModelTheorems

namespace SessionValue.KotlinJvmVerification

open SessionValue.KotlinJvmSemantics
open SessionValue.KotlinJvmBytecode
open SessionValue.HolderModel

set_option maxRecDepth 4000

def holderResolveProg : String → Option (List JvmInstr)
  | "com/alexvanyo/composelife/sessionvalue/MappedSessionValueHolder.<init>:(Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)V" =>
    some MappedSessionValueHolder_init_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl.<init>:(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V" =>
    some SessionValueHolderImpl_init_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl.getState:()Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;" =>
    some SessionValueHolderImpl_getState_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl.setState:(Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;)V" =>
    some SessionValueHolderImpl_setState_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl.getSetUpstreamSessionValue:()Lkotlin/jvm/functions/Function2;" =>
    some SessionValueHolderImpl_getSetUpstreamSessionValue_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl.setSetUpstreamSessionValue:(Lkotlin/jvm/functions/Function2;)V" =>
    some SessionValueHolderImpl_setSetUpstreamSessionValue_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl.setValueFromUpstream:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V" =>
    some SessionValueHolderImpl_setValueFromUpstream_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl.getSurrogate:()Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;" =>
    some SessionValueHolderImpl_getSurrogate_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueSaverKt.Saver:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue$Companion;Lkotlinx/serialization/KSerializer;)Landroidx/compose/runtime/saveable/Saver;" =>
    some SessionValueSaverKt_Saver_1_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberSessionValueHolder:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;" =>
    some SessionValueHolderKt_rememberSessionValueHolder_1_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberAsyncSessionValueHolder:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function3;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;" =>
    some SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
  | _ => none

def holderHooks : Jvm.JvmHooks HolderExt HolderHeap :=
  mkHolderHooks holderResolveProg 60

def holderHooks2 : Jvm.JvmHooks HolderExt HolderHeap :=
  mkHolderHooks2 holderResolveProg 60

/-! ### `removeStaleUpdates` (loop invariant by induction on `updateQueue`) -/

private theorem removeStaleUpdates_loop_equiv (listId : Nat) (info : LocalSessionInfo)
    (q : List (SessionValue Nat × SessionValue Nat)) (hp : HolderHeap) (jh : Jvm.JvmHeap HolderExt)
    (fuel : Nat) (hfuel : 25 * q.length + 25 ≤ fuel) :
    ∃ endSt,
      Jvm.runJvmRes holderBaseHooks fuel SessionValueHolderKt_removeStaleUpdates_prog
        { initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))]
            { hp with updateQueue := q } jh with pc := 6 } =
        some (.unit, endSt) ∧
      endSt.heap.updateQueue = removeStaleUpdates info q := by
  induction q generalizing fuel with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 20 := ⟨fuel - 20, by omega⟩
    exact ⟨_, rfl, rfl⟩
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    unfold removeStaleUpdates
    cases hc : info.isCurrentSessionUpdate b with
    | true =>
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 25 := ⟨fuel - 25, by omega⟩
      have hstep :
          Jvm.runJvmRes holderBaseHooks (f + 25) SessionValueHolderKt_removeStaleUpdates_prog
            { initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))]
                { hp with updateQueue := (a, b) :: ps } jh with pc := 6 } =
          Jvm.runJvmRes holderBaseHooks (f + 11) SessionValueHolderKt_removeStaleUpdates_prog
            { initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))]
                { hp with updateQueue := (a, b) :: ps } jh with
              pc := 21, stack := [.bool (info.isCurrentSessionUpdate b)] } := rfl
      rw [hstep, hc]
      exact ⟨_, rfl, rfl⟩
    | false =>
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 19 := ⟨fuel - 19, by omega⟩
      have hsub : 25 * ps.length + 25 ≤ f := by simp at hfuel; omega
      have hstep :
          Jvm.runJvmRes holderBaseHooks (f + 19) SessionValueHolderKt_removeStaleUpdates_prog
            { initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))]
                { hp with updateQueue := (a, b) :: ps } jh with pc := 6 } =
          Jvm.runJvmRes holderBaseHooks (f + 5) SessionValueHolderKt_removeStaleUpdates_prog
            { initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))]
                { hp with updateQueue := (a, b) :: ps } jh with
              pc := 21, stack := [.bool (info.isCurrentSessionUpdate b)] } := rfl
      have hback :
          Jvm.runJvmRes holderBaseHooks (f + 5) SessionValueHolderKt_removeStaleUpdates_prog
            { initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))]
                { hp with updateQueue := (a, b) :: ps } jh with
              pc := 21, stack := [.bool false] } =
          Jvm.runJvmRes holderBaseHooks f SessionValueHolderKt_removeStaleUpdates_prog
            { initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))]
                { hp with updateQueue := ps } jh with pc := 6 } := rfl
      rw [hstep, hc, hback]
      exact ih f hsub

theorem removeStaleUpdates_equiv (listId : Nat) (info : LocalSessionInfo)
    (hp : HolderHeap) (jh : Jvm.JvmHeap HolderExt) :
    ∃ endSt,
      Jvm.runJvmRes holderBaseHooks (25 * hp.updateQueue.length + 35) SessionValueHolderKt_removeStaleUpdates_prog
        (initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.updateQueue = removeStaleUpdates info hp.updateQueue := by
  have hpre :
      Jvm.runJvmRes holderBaseHooks (25 * hp.updateQueue.length + 35) SessionValueHolderKt_removeStaleUpdates_prog
        (initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))] hp jh) =
      Jvm.runJvmRes holderBaseHooks (25 * hp.updateQueue.length + 29) SessionValueHolderKt_removeStaleUpdates_prog
        { initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))] hp jh with pc := 6 } := rfl
  rw [hpre]
  exact removeStaleUpdates_loop_equiv listId info hp.updateQueue hp jh (25 * hp.updateQueue.length + 29) (by omega)

/-! ### `SessionValueHolderImpl` -/

theorem holderImpl_init_equiv
    (upBefore locId : Uuid) (upVal : SessionValue Nat) (fnId : Nat)
    (locVal : Option (SessionValue Nat)) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl" []] }
    ∃ endSt,
      Jvm.runJvmRes holderBaseHooks 40 SessionValueHolderImpl_init_prog
        (initHolderJvmState
          [(0, .heapRef 0), (1, .ext (.uuid upBefore)), (2, .ext (.sv upVal)),
           (3, .ext (.fn2 fnId)), (4, .ext (.uuid locId)), (5, optSvToVal locVal)] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "state$delegate" = some (.ext (.mutableStateRef 2)) ∧
      getField? endSt.jvmHeap 0 "setUpstreamSessionValue$delegate" = some (.ext (.mutableStateRef 3)) ∧
      getField? endSt.jvmHeap 2 "value" = some (.ext (.st ⟨upBefore, upVal, locId, locVal⟩)) ∧
      getField? endSt.jvmHeap 3 "value" = some (.ext (.fn2 fnId)) := by
  cases locVal with
  | none => exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  | some lv => exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

private def mkHolderHeap (s : State Nat) (fnId : Nat) : Jvm.JvmHeap HolderExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl"
        [("state$delegate", .ext (.mutableStateRef 1)), ("setUpstreamSessionValue$delegate", .ext (.mutableStateRef 2))],
      .instance "MutableState" [("value", .ext (.st s))],
      .instance "MutableState" [("value", .ext (.fn2 fnId))]
    ],
    statics := [("com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "Companion",
      .ext (.companion "SessionValueHolderImpl$Companion"))] }

theorem holderImpl_getState_equiv (s : State Nat) (fnId : Nat) (hp : HolderHeap) :
    Jvm.runJvm holderBaseHooks 25 SessionValueHolderImpl_getState_prog
      (initHolderJvmState [(0, .heapRef 0)] hp (mkHolderHeap s fnId)) =
    some (.ext (.st s)) := by
  rfl

theorem holderImpl_setState_equiv (s s' : State Nat) (fnId : Nat) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes holderBaseHooks 30 SessionValueHolderImpl_setState_prog
        (initHolderJvmState [(0, .heapRef 0), (1, .ext (.st s'))] hp (mkHolderHeap s fnId)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 1 "value" = some (.ext (.st s')) := by
  exact ⟨_, rfl, rfl⟩

theorem holderImpl_getSetUpstreamSessionValue_equiv (s : State Nat) (fnId : Nat) (hp : HolderHeap) :
    Jvm.runJvm holderBaseHooks 25 SessionValueHolderImpl_getSetUpstreamSessionValue_prog
      (initHolderJvmState [(0, .heapRef 0)] hp (mkHolderHeap s fnId)) =
    some (.ext (.fn2 fnId)) := by
  rfl

theorem holderImpl_setSetUpstreamSessionValue_equiv (s : State Nat) (fnId fnId' : Nat) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes holderBaseHooks 30 SessionValueHolderImpl_setSetUpstreamSessionValue_prog
        (initHolderJvmState [(0, .heapRef 0), (1, .ext (.fn2 fnId'))] hp (mkHolderHeap s fnId)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 2 "value" = some (.ext (.fn2 fnId')) := by
  exact ⟨_, rfl, rfl⟩

theorem holderImpl_getSessionValue_equiv (s : State Nat) (fnId : Nat) (hp : HolderHeap) :
    Jvm.runJvm holderHooks 20 SessionValueHolderImpl_getSessionValue_prog
      (initHolderJvmState [(0, .heapRef 0)] hp (mkHolderHeap s fnId)) =
    some (.ext (.sv s.sessionValue)) := by
  rfl

theorem holderImpl_getInfo_equiv (s : State Nat) (fnId : Nat) (hp : HolderHeap) :
    Jvm.runJvm holderHooks 20 SessionValueHolderImpl_getInfo_prog
      (initHolderJvmState [(0, .heapRef 0)] hp (mkHolderHeap s fnId)) =
    some (.ext (.info s.info)) := by
  rfl

theorem holderImpl_setValue_equiv (s : State Nat) (fnId v : Nat) (vid : Uuid) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes holderHooks 40 SessionValueHolderImpl_setValue_prog
        (initHolderJvmState [(0, .heapRef 0), (1, .ext (.obj v)), (2, .ext (.uuid vid))] hp (mkHolderHeap s fnId)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 1 "value" = some (.ext (.st (SessionValue.stepSetValue s v vid).1)) ∧
      endSt.heap.lastUpstreamUpdate = some (SessionValue.stepSetValue s v vid).2 := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem holderImpl_setValueFromUpstream_equiv (s : State Nat) (fnId : Nat) (newUp : SessionValue Nat)
    (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes holderHooks 30 SessionValueHolderImpl_setValueFromUpstream_prog
        (initHolderJvmState [(0, .heapRef 0), (1, .ext (.sv newUp))] hp (mkHolderHeap s fnId)) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 1 "value" =
        some (.ext (.st (SessionValue.stepSetValueFromUpstream s newUp hp.nextRandomUuid))) := by
  exact ⟨_, rfl, rfl⟩

theorem holderImpl_getSurrogate_equiv (s : State Nat) (fnId : Nat) (hp : HolderHeap) :
    Jvm.runJvm holderHooks 30 SessionValueHolderImpl_getSurrogate_prog
      (initHolderJvmState [(0, .heapRef 0)] hp (mkHolderHeap s fnId)) =
    some (.ext (.surrogate s.upstreamSessionIdBeforeLocalSession s.upstreamSessionValue
      s.localSessionId s.localSessionValue)) := by
  cases s with
  | mk a b c d =>
    cases d <;> rfl

theorem holderImpl_access_getSurrogate_equiv (s : State Nat) (fnId : Nat) (hp : HolderHeap) :
    Jvm.runJvm holderHooks2 15 SessionValueHolderImpl_access_getSurrogate_prog
      (initHolderJvmState [(0, .heapRef 0)] hp (mkHolderHeap s fnId)) =
    some (.ext (.surrogate s.upstreamSessionIdBeforeLocalSession s.upstreamSessionValue
      s.localSessionId s.localSessionValue)) := by
  cases s with
  | mk a b c d =>
    cases d <;> rfl

theorem holderImpl_clinit_equiv (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes holderBaseHooks 20 SessionValueHolderImpl_clinit_prog (initHolderJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl" "Companion" =
        some (.ext (.companion "SessionValueHolderImpl$Companion")) := by
  exact ⟨_, rfl, rfl⟩

/-! ### `MappedSessionValueHolder` & `SessionValueHolderKt.map` -/

theorem mappedHolder_init_equiv (holderId fTo fFrom : Nat) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/MappedSessionValueHolder" []] }
    ∃ endSt,
      Jvm.runJvmRes holderBaseHooks 30 MappedSessionValueHolder_init_prog
        (initHolderJvmState
          [(0, .heapRef 0), (1, .ext (.holderRef holderId)),
           (2, .ext (.fn1 fTo)), (3, .ext (.fn1 fFrom))] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "sessionValueHolder" = some (.ext (.holderRef holderId)) ∧
      getField? endSt.jvmHeap 0 "transformTo" = some (.ext (.fn1 fTo)) ∧
      getField? endSt.jvmHeap 0 "transformFrom" = some (.ext (.fn1 fFrom)) := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem mappedHolder_getSessionValue_equiv
    (holderId fTo fFrom : Nat) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/MappedSessionValueHolder"
          [("sessionValueHolder", .ext (.holderRef holderId)),
           ("transformTo", .ext (.fn1 fTo)),
           ("transformFrom", .ext (.fn1 fFrom))]] }
    Jvm.runJvm holderBaseHooks 20 MappedSessionValueHolder_getSessionValue_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
    some (.ext (.sv (mappedSessionValue (hp.holderSv holderId) (hp.fn1Eval fTo)))) := by
  rfl

theorem mappedHolder_getInfo_equiv
    (holderId fTo fFrom : Nat) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/MappedSessionValueHolder"
          [("sessionValueHolder", .ext (.holderRef holderId)),
           ("transformTo", .ext (.fn1 fTo)),
           ("transformFrom", .ext (.fn1 fFrom))]] }
    Jvm.runJvm holderBaseHooks 20 MappedSessionValueHolder_getInfo_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
    some (.ext (.info (hp.holderInfo holderId))) := by
  rfl

theorem mappedHolder_setValue_equiv
    (holderId fTo fFrom v : Nat) (vid : Uuid) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/MappedSessionValueHolder"
          [("sessionValueHolder", .ext (.holderRef holderId)),
           ("transformTo", .ext (.fn1 fTo)),
           ("transformFrom", .ext (.fn1 fFrom))]] }
    ∃ endSt,
      Jvm.runJvmRes holderBaseHooks 25 MappedSessionValueHolder_setValue_prog
        (initHolderJvmState [(0, .heapRef 0), (1, .ext (.obj v)), (2, .ext (.uuid vid))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.lastHolderSetValue = some (mappedSetValueInput (hp.fn1Eval fFrom) v vid) := by
  exact ⟨_, rfl, rfl⟩

theorem holderKt_map_equiv (holderId fTo fFrom : Nat) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes holderHooks 30 SessionValueHolderKt_map_prog
        (initHolderJvmState
          [(0, .ext (.holderRef holderId)), (1, .ext (.fn1 fTo)), (2, .ext (.fn1 fFrom))] hp {}) =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 0 "sessionValueHolder" = some (.ext (.holderRef holderId)) ∧
      getField? endSt.jvmHeap 0 "transformTo" = some (.ext (.fn1 fTo)) ∧
      getField? endSt.jvmHeap 0 "transformFrom" = some (.ext (.fn1 fFrom)) := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-! ### `SessionValueHolderKt` lambdas & `@Composable` wrappers -/

theorem rememberSessionValueHolder_lambda_equiv (upVal : SessionValue Nat) (fnId : Nat) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes holderHooks 30 SessionValueHolderKt_rememberSessionValueHolder_lambda_0_0_prog
        (initHolderJvmState [(0, .ext (.sv upVal)), (1, .ext (.fn2 fnId))] hp {}) =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 0 "state$delegate" = some (.ext (.mutableStateRef 2)) ∧
      getField? endSt.jvmHeap 2 "value" =
        some (.ext (.st ⟨upVal.sessionId, upVal, hp.nextRandomUuid, none⟩)) := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem rememberAsync_lambda0_equiv (hp : HolderHeap) :
    Jvm.runJvm holderBaseHooks 10 SessionValueHolderKt_rememberAsyncSessionValueHolder_lambda_0_0_prog
      (initHolderJvmState [] hp {}) =
    some (.ext (.mutableListRef 0)) := by
  rfl

theorem rememberAsync_lambda1_equiv
    (listId : Nat) (expSv newSv : SessionValue Nat) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes holderBaseHooks 25 SessionValueHolderKt_rememberAsyncSessionValueHolder_lambda_1_0_prog
        (initHolderJvmState
          [(0, .ext (.mutableListRef listId)), (1, .ext (.sv expSv)), (2, .ext (.sv newSv))] hp {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.updateQueue = hp.updateQueue ++ [(expSv, newSv)] := by
  exact ⟨_, rfl, rfl⟩

theorem rememberSessionValueHolder_1_equiv
    (upVal : SessionValue Nat) (fnId serId compId : Nat) (s : State Nat) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes holderHooks2 180 SessionValueHolderKt_rememberSessionValueHolder_1_prog
        (initHolderJvmState
          [(0, .ext (.sv upVal)), (1, .ext (.fn2 fnId)), (2, .ext (.kSerializer serId)),
           (3, .ext (.composer compId)), (4, .i32 0)]
          { hp with rememberedHolder := some (.heapRef 0) } (mkHolderHeap s fnId)) =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 1 "value" =
        some (.ext (.st (SessionValue.stepSetValueFromUpstream s upVal hp.nextRandomUuid))) := by
  exact ⟨_, rfl, rfl⟩

theorem rememberSessionValueHolder_reified_equiv
    (upVal : SessionValue Nat) (fnId compId holderId : Nat) (hp : HolderHeap) :
    Jvm.runJvm
      { holderBaseHooks with
        stepInvokeStatic := fun st cls method desc =>
          match cls, method, desc, st.stack with
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt", "rememberSessionValueHolder", _,
              _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.holderRef holderId) :: rest })
          | _, _, _, _ => holderBaseHooks.stepInvokeStatic st cls method desc }
      50 SessionValueHolderKt_rememberSessionValueHolder_prog
      (initHolderJvmState
        [(0, .ext (.sv upVal)), (1, .ext (.fn2 fnId)), (2, .ext (.composer compId)), (3, .i32 0)] hp {}) =
    some (.ext (.holderRef holderId)) := by
  rfl

theorem rememberAsyncSessionValueHolder_1_equiv
    (upVal : SessionValue Nat) (fn3Id serId compId holderId : Nat) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes
        { holderBaseHooks with
          stepInvokeStatic := fun st cls method desc =>
            match cls, method, desc, st.stack with
            | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt", "rememberSessionValueHolder", _,
                _ :: _ :: _ :: _ :: _ :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.holderRef holderId) :: rest })
            | _, _, _, _ => holderBaseHooks.stepInvokeStatic st cls method desc }
        260 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        (initHolderJvmState
          [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.kSerializer serId)),
           (3, .ext (.composer compId)), (4, .i32 0)] hp {}) =
        some (.ext (.holderRef holderId), endSt) ∧
      endSt.heap.launchedEffectKey = some (hp.holderInfo holderId).localSessionId := by
  exact ⟨_, rfl, rfl⟩

theorem rememberAsyncSessionValueHolder_reified_equiv
    (upVal : SessionValue Nat) (fn3Id compId holderId : Nat) (hp : HolderHeap) :
    Jvm.runJvm
      { holderBaseHooks with
        stepInvokeStatic := fun st cls method desc =>
          match cls, method, desc, st.stack with
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt", "rememberAsyncSessionValueHolder", _,
              _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.holderRef holderId) :: rest })
          | _, _, _, _ => holderBaseHooks.stepInvokeStatic st cls method desc }
      50 SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
      (initHolderJvmState
        [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.composer compId)), (3, .i32 0)] hp {}) =
    some (.ext (.holderRef holderId)) := by
  rfl

/-! ### `SessionValueSaverKt` -/

theorem sessionValueSaver_1_equiv (serId : Nat) (hp : HolderHeap) :
    Jvm.runJvm holderBaseHooks 20 SessionValueSaverKt_Saver_1_prog
      (initHolderJvmState
        [(0, .ext (.companion "com/alexvanyo/composelife/sessionvalue/SessionValue")),
         (1, .ext (.kSerializer serId))] hp {}) =
    some (.ext (.saver (serId + 1))) := by
  rfl

theorem sessionValueSaver_reified_equiv (hp : HolderHeap) :
    Jvm.runJvm holderHooks 25 SessionValueSaverKt_Saver_prog
      (initHolderJvmState
        [(0, .ext (.companion "com/alexvanyo/composelife/sessionvalue/SessionValue"))] hp {}) =
    some (.ext (.saver 1)) := by
  rfl

end SessionValue.KotlinJvmVerification

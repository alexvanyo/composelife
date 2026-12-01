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
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl.getInfo:()Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;" =>
    some SessionValueHolderImpl_getInfo_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl.setValueFromUpstream:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V" =>
    some SessionValueHolderImpl_setValueFromUpstream_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl.getSurrogate:()Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;" =>
    some SessionValueHolderImpl_getSurrogate_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl.access$getSurrogate:(Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;" =>
    some SessionValueHolderImpl_access_getSurrogate_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion.<init>:()V" =>
    some SessionValueHolderImpl_Companion_init_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion.serializer$lambda$0:(Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;" =>
    some SessionValueHolderImpl_Companion_serializer_lambda_0_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion$serializer$$inlined$SurrogatingSerializer$1.<init>:(Ljava/lang/String;Lkotlinx/serialization/KSerializer;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)V" =>
    some SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_init_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueSaverKt.Saver:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue$Companion;Lkotlinx/serialization/KSerializer;)Landroidx/compose/runtime/saveable/Saver;" =>
    some SessionValueSaverKt_Saver_1_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberSessionValueHolder:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;" =>
    some SessionValueHolderKt_rememberSessionValueHolder_1_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberAsyncSessionValueHolder:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function3;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;" =>
    some SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberAsyncSessionValueHolder$lambda$1$0:(Landroidx/compose/runtime/snapshots/SnapshotStateList;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lkotlin/Unit;" =>
    some SessionValueHolderKt_rememberAsyncSessionValueHolder_lambda_1_0_prog
  | _ => none

def holderHooks : Jvm.JvmHooks HolderExt HolderHeap :=
  mkHolderHooks holderResolveProg 60

def holderHooks2 : Jvm.JvmHooks HolderExt HolderHeap :=
  mkHolderHooks2 holderResolveProg 60

def holderHooks3 : Jvm.JvmHooks HolderExt HolderHeap :=
  mkHolderHooks3 holderResolveProg 260

def holderHooks4 : Jvm.JvmHooks HolderExt HolderHeap :=
  mkHolderHooksDepth holderResolveProg 4 260

/-! ### `removeStaleUpdates` (loop invariant by induction on `updateQueues listId`) -/

private theorem setUpdateQueue_self (hp : HolderHeap) (id : Nat)
    (q : List (SessionValue Nat × SessionValue Nat)) :
    (setUpdateQueue hp id q).updateQueues id = q := by
  simp [setUpdateQueue]

private theorem setUpdateQueue_idem (hp : HolderHeap) (id : Nat)
    (q1 q2 : List (SessionValue Nat × SessionValue Nat)) :
    setUpdateQueue (setUpdateQueue hp id q1) id q2 = setUpdateQueue hp id q2 := by
  cases hp
  simp only [setUpdateQueue, HolderHeap.mk.injEq, and_true, true_and]
  funext k
  by_cases h : (k == id) = true <;> simp [h]

private theorem removeStaleUpdates_loop_equiv (listId : Nat) (info : LocalSessionInfo)
    (q : List (SessionValue Nat × SessionValue Nat)) (hp : HolderHeap) (jh : Jvm.JvmHeap HolderExt)
    (fuel : Nat) (hfuel : 25 * q.length + 25 ≤ fuel) :
    ∃ endSt,
      Jvm.runJvmRes holderBaseHooks fuel SessionValueHolderKt_removeStaleUpdates_prog
        { initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))]
            (setUpdateQueue hp listId q) jh with pc := 6 } =
        some (.unit, endSt) ∧
      endSt.heap.updateQueues listId = removeStaleUpdates info q := by
  induction q generalizing fuel with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 7 := ⟨fuel - 7, by omega⟩
    have hq : (setUpdateQueue hp listId []).updateQueues listId = [] := setUpdateQueue_self hp listId []
    let st6 : HState :=
      { initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))]
          (setUpdateQueue hp listId []) jh with pc := 6 }
    have h6to8 : ∀ k,
        Jvm.runJvmRes holderBaseHooks (k + 2) SessionValueHolderKt_removeStaleUpdates_prog st6 =
        Jvm.runJvmRes holderBaseHooks k SessionValueHolderKt_removeStaleUpdates_prog
          { st6 with pc := 8, stack := [.ext (.mutableListRef listId)] } := fun _ => rfl
    have h8to9 : ∀ k,
        Jvm.runJvmRes holderBaseHooks (k + 1) SessionValueHolderKt_removeStaleUpdates_prog
          { st6 with pc := 8, stack := [.ext (.mutableListRef listId)] } =
        Jvm.runJvmRes holderBaseHooks k SessionValueHolderKt_removeStaleUpdates_prog
          { st6 with pc := 9, stack := [.bool true] } := by
      intro k
      have hstep :
          Jvm.stepInstr holderBaseHooks
            (.invokeinterface "java/util/Collection" "isEmpty" "()Z")
            { st6 with pc := 8, stack := [.ext (.mutableListRef listId)] } =
          .inl (some { st6 with pc := 9, stack := [.bool ((setUpdateQueue hp listId []).updateQueues listId).isEmpty] }) :=
        rfl
      have hrun1 :
          Jvm.runJvmRes holderBaseHooks (k + 1) SessionValueHolderKt_removeStaleUpdates_prog
            { st6 with pc := 8, stack := [.ext (.mutableListRef listId)] } =
          match Jvm.stepInstr holderBaseHooks
              (.invokeinterface "java/util/Collection" "isEmpty" "()Z")
              { st6 with pc := 8, stack := [.ext (.mutableListRef listId)] } with
          | .inl (some st') => Jvm.runJvmRes holderBaseHooks k SessionValueHolderKt_removeStaleUpdates_prog st'
          | .inl none => none
          | .inr (some v) => some (v, { st6 with pc := 8, stack := [.ext (.mutableListRef listId)] })
          | .inr none => none := rfl
      rw [hrun1, hstep, hq]; rfl
    have h9end :
        Jvm.runJvmRes holderBaseHooks (f + 4) SessionValueHolderKt_removeStaleUpdates_prog
          { st6 with pc := 9, stack := [.bool true] } =
        some (.unit, { st6 with pc := 26, stack := [] }) := rfl
    have hrun :
        Jvm.runJvmRes holderBaseHooks (f + 7) SessionValueHolderKt_removeStaleUpdates_prog st6 =
        some (.unit, { st6 with pc := 26, stack := [] }) := by
      rw [show f + 7 = (f + 5) + 2 by omega, h6to8,
          show f + 5 = (f + 4) + 1 by omega, h8to9, h9end]
    exact ⟨_, hrun, hq⟩
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    unfold removeStaleUpdates
    have hq : (setUpdateQueue hp listId ((a, b) :: ps)).updateQueues listId = (a, b) :: ps :=
      setUpdateQueue_self hp listId ((a, b) :: ps)
    let st6 : HState :=
      { initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))]
          (setUpdateQueue hp listId ((a, b) :: ps)) jh with pc := 6 }
    have h6to8 : ∀ k,
        Jvm.runJvmRes holderBaseHooks (k + 2) SessionValueHolderKt_removeStaleUpdates_prog st6 =
        Jvm.runJvmRes holderBaseHooks k SessionValueHolderKt_removeStaleUpdates_prog
          { st6 with pc := 8, stack := [.ext (.mutableListRef listId)] } := fun _ => rfl
    have h8to9 : ∀ k,
        Jvm.runJvmRes holderBaseHooks (k + 1) SessionValueHolderKt_removeStaleUpdates_prog
          { st6 with pc := 8, stack := [.ext (.mutableListRef listId)] } =
        Jvm.runJvmRes holderBaseHooks k SessionValueHolderKt_removeStaleUpdates_prog
          { st6 with pc := 9, stack := [.bool false] } := by
      intro k
      have hstep :
          Jvm.stepInstr holderBaseHooks
            (.invokeinterface "java/util/Collection" "isEmpty" "()Z")
            { st6 with pc := 8, stack := [.ext (.mutableListRef listId)] } =
          .inl (some { st6 with
            pc := 9
            stack := [.bool ((setUpdateQueue hp listId ((a, b) :: ps)).updateQueues listId).isEmpty] }) :=
        rfl
      have hrun1 :
          Jvm.runJvmRes holderBaseHooks (k + 1) SessionValueHolderKt_removeStaleUpdates_prog
            { st6 with pc := 8, stack := [.ext (.mutableListRef listId)] } =
          match Jvm.stepInstr holderBaseHooks
              (.invokeinterface "java/util/Collection" "isEmpty" "()Z")
              { st6 with pc := 8, stack := [.ext (.mutableListRef listId)] } with
          | .inl (some st') => Jvm.runJvmRes holderBaseHooks k SessionValueHolderKt_removeStaleUpdates_prog st'
          | .inl none => none
          | .inr (some v) => some (v, { st6 with pc := 8, stack := [.ext (.mutableListRef listId)] })
          | .inr none => none := rfl
      rw [hrun1, hstep, hq]; rfl
    have h9to16 : ∀ k,
        Jvm.runJvmRes holderBaseHooks (k + 6) SessionValueHolderKt_removeStaleUpdates_prog
          { st6 with pc := 9, stack := [.bool false] } =
        Jvm.runJvmRes holderBaseHooks k SessionValueHolderKt_removeStaleUpdates_prog
          { st6 with pc := 16, stack := [.ext (.mutableListRef listId), .ext (.info info)] } := fun _ => rfl
    have h16to17 : ∀ k,
        Jvm.runJvmRes holderBaseHooks (k + 1) SessionValueHolderKt_removeStaleUpdates_prog
          { st6 with pc := 16, stack := [.ext (.mutableListRef listId), .ext (.info info)] } =
        Jvm.runJvmRes holderBaseHooks k SessionValueHolderKt_removeStaleUpdates_prog
          { st6 with pc := 17, stack := [.pair (.ext (.sv a)) (.ext (.sv b)), .ext (.info info)] } := by
      intro k
      have hstep :
          Jvm.stepInstr holderBaseHooks
            (.invokestatic "kotlin/collections/CollectionsKt" "first" "(Ljava/util/List;)Ljava/lang/Object;")
            { st6 with pc := 16, stack := [.ext (.mutableListRef listId), .ext (.info info)] } =
          match (setUpdateQueue hp listId ((a, b) :: ps)).updateQueues listId with
          | (x, y) :: _ =>
            .inl (some { st6 with pc := 17, stack := [.pair (.ext (.sv x)) (.ext (.sv y)), .ext (.info info)] })
          | [] => .inr none := rfl
      rw [Jvm.runJvmRes_nonbranch holderBaseHooks k SessionValueHolderKt_removeStaleUpdates_prog _ _ rfl rfl,
          hstep, hq]
    have h17to21 : ∀ k,
        Jvm.runJvmRes holderBaseHooks (k + 4) SessionValueHolderKt_removeStaleUpdates_prog
          { st6 with pc := 17, stack := [.pair (.ext (.sv a)) (.ext (.sv b)), .ext (.info info)] } =
        Jvm.runJvmRes holderBaseHooks k SessionValueHolderKt_removeStaleUpdates_prog
          { st6 with pc := 21, stack := [.bool (info.isCurrentSessionUpdate b)] } := fun _ => rfl
    have h6to21 : ∀ k,
        Jvm.runJvmRes holderBaseHooks (k + 14) SessionValueHolderKt_removeStaleUpdates_prog st6 =
        Jvm.runJvmRes holderBaseHooks k SessionValueHolderKt_removeStaleUpdates_prog
          { st6 with pc := 21, stack := [.bool (info.isCurrentSessionUpdate b)] } := by
      intro k
      rw [show k + 14 = (k + 12) + 2 by omega, h6to8,
          show k + 12 = (k + 11) + 1 by omega, h8to9,
          show k + 11 = (k + 5) + 6 by omega, h9to16,
          show k + 5 = (k + 4) + 1 by omega, h16to17, h17to21]
    cases hc : info.isCurrentSessionUpdate b with
    | true =>
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 16 := ⟨fuel - 16, by omega⟩
      have h21end :
          Jvm.runJvmRes holderBaseHooks (f + 2) SessionValueHolderKt_removeStaleUpdates_prog
            { st6 with pc := 21, stack := [.bool true] } =
          some (.unit, { st6 with pc := 26, stack := [] }) := rfl
      have hrun :
          Jvm.runJvmRes holderBaseHooks (f + 16) SessionValueHolderKt_removeStaleUpdates_prog st6 =
          some (.unit, { st6 with pc := 26, stack := [] }) := by
        rw [show f + 16 = (f + 2) + 14 by omega, h6to21, hc, h21end]
      exact ⟨_, hrun, hq⟩
    | false =>
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 19 := ⟨fuel - 19, by omega⟩
      have hsub : 25 * ps.length + 25 ≤ f := by simp at hfuel; omega
      have h21to23 : ∀ k,
          Jvm.runJvmRes holderBaseHooks (k + 2) SessionValueHolderKt_removeStaleUpdates_prog
            { st6 with pc := 21, stack := [.bool false] } =
          Jvm.runJvmRes holderBaseHooks k SessionValueHolderKt_removeStaleUpdates_prog
            { st6 with pc := 23, stack := [.ext (.mutableListRef listId)] } := fun _ => rfl
      have h23to24 : ∀ k,
          Jvm.runJvmRes holderBaseHooks (k + 1) SessionValueHolderKt_removeStaleUpdates_prog
            { st6 with pc := 23, stack := [.ext (.mutableListRef listId)] } =
          Jvm.runJvmRes holderBaseHooks k SessionValueHolderKt_removeStaleUpdates_prog
            { st6 with
              pc := 24
              stack := [.pair (.ext (.sv a)) (.ext (.sv b))]
              heap := setUpdateQueue hp listId ps } := by
        intro k
        have hstep :
            Jvm.stepInstr holderBaseHooks
              (.invokestatic "kotlin/collections/CollectionsKt" "removeFirst" "(Ljava/util/List;)Ljava/lang/Object;")
              { st6 with pc := 23, stack := [.ext (.mutableListRef listId)] } =
            match (setUpdateQueue hp listId ((a, b) :: ps)).updateQueues listId with
            | (x, y) :: tl =>
              .inl (some { st6 with
                pc := 24
                stack := [.pair (.ext (.sv x)) (.ext (.sv y))]
                heap := setUpdateQueue (setUpdateQueue hp listId ((a, b) :: ps)) listId tl })
            | [] => .inr none := rfl
        rw [Jvm.runJvmRes_nonbranch holderBaseHooks k SessionValueHolderKt_removeStaleUpdates_prog _ _ rfl rfl,
            hstep, hq]; dsimp only; rw [setUpdateQueue_idem]
      have h24to6 : ∀ k,
          Jvm.runJvmRes holderBaseHooks (k + 2) SessionValueHolderKt_removeStaleUpdates_prog
            { st6 with
              pc := 24
              stack := [.pair (.ext (.sv a)) (.ext (.sv b))]
              heap := setUpdateQueue hp listId ps } =
          Jvm.runJvmRes holderBaseHooks k SessionValueHolderKt_removeStaleUpdates_prog
            { initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))]
                (setUpdateQueue hp listId ps) jh with pc := 6 } := fun _ => rfl
      have hiter :
          Jvm.runJvmRes holderBaseHooks (f + 19) SessionValueHolderKt_removeStaleUpdates_prog st6 =
          Jvm.runJvmRes holderBaseHooks f SessionValueHolderKt_removeStaleUpdates_prog
            { initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))]
                (setUpdateQueue hp listId ps) jh with pc := 6 } := by
        rw [show f + 19 = (f + 5) + 14 by omega, h6to21, hc,
            show f + 5 = (f + 3) + 2 by omega, h21to23,
            show f + 3 = (f + 2) + 1 by omega, h23to24, h24to6]
      rw [hiter]
      exact ih f hsub

theorem removeStaleUpdates_equiv (listId : Nat) (info : LocalSessionInfo)
    (hp : HolderHeap) (jh : Jvm.JvmHeap HolderExt) :
    ∃ endSt,
      Jvm.runJvmRes holderBaseHooks (25 * (hp.updateQueues listId).length + 35) SessionValueHolderKt_removeStaleUpdates_prog
        (initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.updateQueues listId = removeStaleUpdates info (hp.updateQueues listId) := by
  have hhpEq : setUpdateQueue hp listId (hp.updateQueues listId) = hp := by
    cases hp
    simp only [setUpdateQueue, HolderHeap.mk.injEq, and_true, true_and]
    funext k
    by_cases h : (k == listId) = true
    · have hk : k = listId := eq_of_beq h
      simp [hk]
    · simp [h]
  have hpre :
      Jvm.runJvmRes holderBaseHooks (25 * (hp.updateQueues listId).length + 35) SessionValueHolderKt_removeStaleUpdates_prog
        (initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))] hp jh) =
      Jvm.runJvmRes holderBaseHooks (25 * (hp.updateQueues listId).length + 29) SessionValueHolderKt_removeStaleUpdates_prog
        { initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))]
            (setUpdateQueue hp listId (hp.updateQueues listId)) jh with pc := 6 } := by
    rw [hhpEq]
    rfl
  rw [hpre]
  exact removeStaleUpdates_loop_equiv listId info (hp.updateQueues listId) hp jh
    (25 * (hp.updateQueues listId).length + 29) (by omega)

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

theorem holderImpl_init_bad_locVal_traps
    (upBefore locId : Uuid) (upVal : SessionValue Nat) (fnId : Nat) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl" []] }
    Jvm.runJvmRes holderBaseHooks 40 SessionValueHolderImpl_init_prog
      (initHolderJvmState
        [(0, .heapRef 0), (1, .ext (.uuid upBefore)), (2, .ext (.sv upVal)),
         (3, .ext (.fn2 fnId)), (4, .ext (.uuid locId)), (5, .i32 42)] hp jh) = none := by
  rfl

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
        some (.ext (.st (SessionValue.stepSetValueFromUpstream s newUp hp.nextRandomUuid))) ∧
      endSt.heap.nextRandomUuid = advanceUuid hp.nextRandomUuid := by
  exact ⟨_, rfl, rfl, rfl⟩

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

/-! ### `SessionValueHolderImpl.Companion` & `SurrogatingSerializer` -/

theorem holderImplCompanion_init_equiv (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion" []] }
    Jvm.runJvm holderBaseHooks 10 SessionValueHolderImpl_Companion_init_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
    some .unit := by
  rfl

theorem holderImplCompanion_init_1_equiv (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion" []] }
    Jvm.runJvm holderHooks 10 SessionValueHolderImpl_Companion_init_1_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .null)] hp jh) =
    some .unit := by
  rfl

/-- Verifies `SessionValueHolderImpl.Companion.serializer`'s `convertFromSurrogate` lambda
against `SessionValueHolderModel.convertFromSurrogate`, ensuring surrogate fields are mapped
in exact order `(upstreamSessionIdBeforeLocalSession, upstreamSessionValue, localSessionId, localSessionValue)`. -/
theorem holderImplCompanion_convertFromSurrogate_equiv
    (upBefore locId : Uuid) (upVal : SessionValue Nat) (locVal : Option (SessionValue Nat))
    (fnId : Nat) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes holderHooks 40 SessionValueHolderImpl_Companion_serializer_lambda_0_prog
        (initHolderJvmState
          [(0, .ext (.fn2 fnId)), (1, .ext (.surrogate upBefore upVal locId locVal))] hp {}) =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 0 "state$delegate" = some (.ext (.mutableStateRef 2)) ∧
      getField? endSt.jvmHeap 0 "setUpstreamSessionValue$delegate" = some (.ext (.mutableStateRef 3)) ∧
      getField? endSt.jvmHeap 2 "value" = some (.ext (.st (convertFromSurrogate upBefore upVal locId locVal))) ∧
      getField? endSt.jvmHeap 3 "value" = some (.ext (.fn2 fnId)) := by
  cases locVal with
  | none => exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  | some lv => exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem holderImplCompanion_serializer_equiv (fnId serId : Nat) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes holderHooks 40 SessionValueHolderImpl_Companion_serializer_prog
        (initHolderJvmState
          [(0, .ext (.companion "SessionValueHolderImpl$Companion")),
           (1, .ext (.fn2 fnId)), (2, .ext (.kSerializer serId))] hp {}) =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 0 "descriptor" = some (.ext (.serialDescriptor "com.alexvanyo.composelife.sessionvalue")) ∧
      getField? endSt.jvmHeap 0 "$surrogateSerializer" = some (.ext (.kSerializer (serId + 2))) ∧
      getField? endSt.jvmHeap 0 "$convertFromSurrogate" =
        some (.ext (.lambda
          "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion.serializer$lambda$0:(Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
          (.fn2 fnId))) ∧
      getField? endSt.jvmHeap 0 "$convertToSurrogate" =
        some (.ext (.lambda "SessionValueHolderImpl$Companion$serializer$1" .none)) := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem surrogatingSerializer_init_equiv (serialName : String) (serId fnId : Nat) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance
          "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion$serializer$$inlined$SurrogatingSerializer$1" []] }
    let fromLam : HVal := .ext (.lambda
      "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion.serializer$lambda$0:(Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
      (.fn2 fnId))
    let toLam : HVal := .ext (.lambda "SessionValueHolderImpl$Companion$serializer$1" .none)
    ∃ endSt,
      Jvm.runJvmRes holderBaseHooks 25
        SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_init_prog
        (initHolderJvmState
          [(0, .heapRef 0), (1, .str serialName), (2, .ext (.kSerializer serId)), (3, fromLam), (4, toLam)] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "descriptor" = some (.ext (.serialDescriptor serialName)) ∧
      getField? endSt.jvmHeap 0 "$surrogateSerializer" = some (.ext (.kSerializer serId)) ∧
      getField? endSt.jvmHeap 0 "$convertFromSurrogate" = some fromLam ∧
      getField? endSt.jvmHeap 0 "$convertToSurrogate" = some toLam := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem surrogatingSerializer_getDescriptor_equiv (serialName : String) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance
          "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion$serializer$$inlined$SurrogatingSerializer$1"
          [("descriptor", .ext (.serialDescriptor serialName))]] }
    Jvm.runJvm holderBaseHooks 10
      SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_getDescriptor_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
    some (.ext (.serialDescriptor serialName)) := by
  rfl

theorem surrogatingSerializer_deserialize_equiv
    (upBefore locId : Uuid) (upVal : SessionValue Nat) (locVal : Option (SessionValue Nat))
    (serId fnId : Nat) (hp : HolderHeap) :
    let fromLam : HVal := .ext (.lambda
      "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion.serializer$lambda$0:(Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
      (.fn2 fnId))
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance
          "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion$serializer$$inlined$SurrogatingSerializer$1"
          [("$surrogateSerializer", .ext (.kSerializer serId)), ("$convertFromSurrogate", fromLam)]] }
    ∃ endSt,
      Jvm.runJvmRes holderHooks2 30
        SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_deserialize_prog
        (initHolderJvmState [(0, .heapRef 0), (1, .ext (.decoder upBefore upVal locId locVal))] hp jh) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "state$delegate" = some (.ext (.mutableStateRef 3)) ∧
      getField? endSt.jvmHeap 3 "value" = some (.ext (.st (convertFromSurrogate upBefore upVal locId locVal))) := by
  cases locVal with
  | none => exact ⟨_, rfl, rfl, rfl⟩
  | some lv => exact ⟨_, rfl, rfl, rfl⟩

theorem surrogatingSerializer_serialize_equiv
    (s : State Nat) (serId fnId : Nat) (hp : HolderHeap) :
    let toLam : HVal := .ext (.lambda "SessionValueHolderImpl$Companion$serializer$1" .none)
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl"
            [("state$delegate", .ext (.mutableStateRef 1)),
             ("setUpstreamSessionValue$delegate", .ext (.mutableStateRef 2))],
          .instance "MutableState" [("value", .ext (.st s))],
          .instance "MutableState" [("value", .ext (.fn2 fnId))],
          .instance
            "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion$serializer$$inlined$SurrogatingSerializer$1"
            [("$surrogateSerializer", .ext (.kSerializer serId)), ("$convertToSurrogate", toLam)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes holderHooks3 30
        SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_serialize_prog
        (initHolderJvmState [(0, .heapRef 3), (1, .ext .encoder), (2, .heapRef 0)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.lastSerializedSurrogate =
        some (s.upstreamSessionIdBeforeLocalSession, s.upstreamSessionValue, s.localSessionId, s.localSessionValue) := by
  cases s with
  | mk a b c d =>
    cases d <;> exact ⟨_, rfl, rfl⟩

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
        some (.ext (.st ⟨upVal.sessionId, upVal, hp.nextRandomUuid, none⟩)) ∧
      endSt.heap.nextRandomUuid = advanceUuid hp.nextRandomUuid := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem rememberAsync_lambda0_equiv (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes holderBaseHooks 10 SessionValueHolderKt_rememberAsyncSessionValueHolder_lambda_0_0_prog
        (initHolderJvmState [] hp {}) =
        some (.ext (.mutableListRef hp.nextListId), endSt) ∧
      endSt.heap.nextListId = hp.nextListId + 1 := by
  exact ⟨_, rfl, rfl⟩

theorem rememberAsync_lambda1_equiv
    (listId : Nat) (expSv newSv : SessionValue Nat) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes holderBaseHooks 25 SessionValueHolderKt_rememberAsyncSessionValueHolder_lambda_1_0_prog
        (initHolderJvmState
          [(0, .ext (.mutableListRef listId)), (1, .ext (.sv expSv)), (2, .ext (.sv newSv))] hp {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.updateQueues listId = hp.updateQueues listId ++ [(expSv, newSv)] := by
  refine ⟨_, rfl, ?_⟩
  simp [setUpdateQueue]
  rfl

/-- Verifies `rememberSessionValueHolder` (cache miss path): updates both state via
`stepSetValueFromUpstream` AND `setUpstreamSessionValue$delegate` from `oldFnId` to `newFnId`. -/
theorem rememberSessionValueHolder_1_equiv
    (upVal : SessionValue Nat) (oldFnId newFnId serId compId : Nat) (s : State Nat) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes holderHooks2 180 SessionValueHolderKt_rememberSessionValueHolder_1_prog
        (initHolderJvmState
          [(0, .ext (.sv upVal)), (1, .ext (.fn2 newFnId)), (2, .ext (.kSerializer serId)),
           (3, .ext (.composer compId)), (4, .i32 0)]
          { hp with rememberedHolder := some (.heapRef 0), composerChanged := true, composerRemembered := none }
          (mkHolderHeap s oldFnId)) =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 1 "value" =
        some (.ext (.st (SessionValue.stepSetValueFromUpstream s upVal hp.nextRandomUuid))) ∧
      getField? endSt.jvmHeap 2 "value" = some (.ext (.fn2 newFnId)) := by
  exact ⟨_, rfl, rfl, rfl⟩

/-- Verifies `rememberSessionValueHolder` (Compose cache-hit path: `changed = false` and cached
init lambda present): skips `updateRememberedValue` while still syncing state and callback. -/
theorem rememberSessionValueHolder_1_cache_hit_equiv
    (upVal : SessionValue Nat) (oldFnId newFnId serId compId : Nat) (s : State Nat) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes holderHooks2 180 SessionValueHolderKt_rememberSessionValueHolder_1_prog
        (initHolderJvmState
          [(0, .ext (.sv upVal)), (1, .ext (.fn2 newFnId)), (2, .ext (.kSerializer serId)),
           (3, .ext (.composer compId)), (4, .i32 0)]
          { hp with
            rememberedHolder := some (.heapRef 0)
            composerChanged := false
            composerRemembered := some (.ext (.lambda "cachedInit" .none))
            composerUpdated := none }
          (mkHolderHeap s oldFnId)) =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 1 "value" =
        some (.ext (.st (SessionValue.stepSetValueFromUpstream s upVal hp.nextRandomUuid))) ∧
      getField? endSt.jvmHeap 2 "value" = some (.ext (.fn2 newFnId)) ∧
      endSt.heap.composerUpdated = none := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem rememberSessionValueHolder_reified_equiv
    (upVal : SessionValue Nat) (oldFnId newFnId compId : Nat) (s : State Nat) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes holderHooks3 60 SessionValueHolderKt_rememberSessionValueHolder_prog
        (initHolderJvmState
          [(0, .ext (.sv upVal)), (1, .ext (.fn2 newFnId)), (2, .ext (.composer compId)), (3, .i32 0)]
          { hp with rememberedHolder := some (.heapRef 0), composerChanged := true, composerRemembered := none }
          (mkHolderHeap s oldFnId)) =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 1 "value" =
        some (.ext (.st (SessionValue.stepSetValueFromUpstream s upVal hp.nextRandomUuid))) ∧
      getField? endSt.jvmHeap 2 "value" = some (.ext (.fn2 newFnId)) := by
  exact ⟨_, rfl, rfl, rfl⟩

private abbrev enqueueLambdaTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberAsyncSessionValueHolder$lambda$1$0:(Landroidx/compose/runtime/snapshots/SnapshotStateList;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lkotlin/Unit;"

private def mkAsyncPre138Heap (s : State Nat) (oldFnId : Nat) : Jvm.JvmHeap HolderExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl"
        [("state$delegate", .ext (.mutableStateRef 1)), ("setUpstreamSessionValue$delegate", .ext (.mutableStateRef 2))],
      .instance "MutableState" [("value", .ext (.st s))],
      .instance "MutableState" [("value", .ext (.fn2 oldFnId))],
      .objArray "java/lang/Object" #[],
      .instance "androidx/savedstate/compose/serialization/serializers/SnapshotStateListSerializer" []
    ],
    statics := [("com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "Companion",
      .ext (.companion "SessionValueHolderImpl$Companion"))] }

private def mkAsyncPost138Heap (updatedState : State Nat) (lid : Nat) : Jvm.JvmHeap HolderExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl"
        [("state$delegate", .ext (.mutableStateRef 1)), ("setUpstreamSessionValue$delegate", .ext (.mutableStateRef 2))],
      .instance "MutableState" [("value", .ext (.st updatedState))],
      .instance "MutableState" [("value", .ext (.lambda enqueueLambdaTag (.listRef lid)))],
      .objArray "java/lang/Object" #[],
      .instance "androidx/savedstate/compose/serialization/serializers/SnapshotStateListSerializer" [],
      .objArray "java/lang/Object" #[]
    ],
    statics := [("com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "Companion",
      .ext (.companion "SessionValueHolderImpl$Companion"))] }

private abbrev initListLambdaTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberAsyncSessionValueHolder$lambda$0$0:()Landroidx/compose/runtime/snapshots/SnapshotStateList;"

private def asyncLocals138 (upVal : SessionValue Nat) (fn3Id serId compId lid : Nat) (i : Nat) : HVal :=
  match i with
  | 0 => .ext (.sv upVal)
  | 1 => .ext (.fn3 fn3Id)
  | 2 => .ext (.kSerializer serId)
  | 3 => .ext (.composer compId)
  | 4 => .i32 0
  | 5 => .ext (.mutableListRef lid)
  | 6 => .ext (.lambda initListLambdaTag .none)
  | 7 => .ext (.lambda enqueueLambdaTag (.listRef lid))
  | 8 => .ext (.composer compId)
  | 9 => .bool true
  | 10 => .i32 0
  | 11 => .ext .composerEmpty
  | 12 => .i32 0
  | 13 => .i32 0
  | 14 => .ext (.lambda enqueueLambdaTag (.listRef lid))
  | 15 => .ext (.sv upVal)
  | 16 => .ext (.kSerializer (serId + 1 + (serId + 1) + 100))
  | 17 => .null
  | 18 => .ext (.lambda initListLambdaTag .none)
  | _ => .i32 0

private theorem rememberSessionValueHolder_1_for_async
    (upVal : SessionValue Nat) (oldFnId lid serId compId : Nat) (s : State Nat) (hp : HolderHeap) :
    let updatedState := SessionValue.stepSetValueFromUpstream s upVal hp.nextRandomUuid
    ∃ endSt,
      Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 2 260) 260
        SessionValueHolderKt_rememberSessionValueHolder_1_prog
        (initHolderJvmState
          [(0, .ext (.sv upVal)), (1, .ext (.lambda enqueueLambdaTag (.listRef lid))),
           (2, .ext (.kSerializer serId)), (3, .ext (.composer compId)), (4, .i32 0)]
          { hp with rememberedHolder := some (.heapRef 0), composerChanged := true, composerRemembered := none }
          (mkAsyncPre138Heap s oldFnId)) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = mkAsyncPost138Heap updatedState lid ∧
      endSt.heap = { hp with
        nextRandomUuid := advanceUuid hp.nextRandomUuid
        rememberedHolder := some (.heapRef 0)
        composerChanged := true
        composerRemembered := none
        composerUpdated := some (.ext (.lambda
          "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberSessionValueHolder$lambda$0$0:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
          .none)) } := by
  exact ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
/-- Verifies `rememberAsyncSessionValueHolder` dispatching directly to lifted
`rememberSessionValueHolder_1_prog`: updates holder state, installs the enqueue lambda
capturing the allocated `SnapshotStateList`, and launches `LaunchedEffect` keyed on the
post-update `localSessionId`. -/
theorem rememberAsyncSessionValueHolder_1_equiv
    (upVal : SessionValue Nat) (oldFnId fn3Id serId compId : Nat) (s : State Nat) (hp : HolderHeap) :
    let updatedState := SessionValue.stepSetValueFromUpstream s upVal hp.nextRandomUuid
    ∃ endSt,
      Jvm.runJvmRes holderHooks3 260 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        (initHolderJvmState
          [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.kSerializer serId)),
           (3, .ext (.composer compId)), (4, .i32 0)]
          { hp with rememberedHolder := some (.heapRef 0), composerChanged := true, composerRemembered := none }
          (mkHolderHeap s oldFnId)) =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 1 "value" = some (.ext (.st updatedState)) ∧
      getField? endSt.jvmHeap 2 "value" =
        some (.ext (.lambda enqueueLambdaTag (.listRef hp.nextListId))) ∧
      endSt.heap.launchedEffectKey = some updatedState.info.localSessionId := by
  intro updatedState
  let lid := hp.nextListId
  let hp0 : HolderHeap :=
    { hp with rememberedHolder := some (.heapRef 0), composerChanged := true, composerRemembered := none }
  let st0 : HState :=
    initHolderJvmState
      [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.kSerializer serId)),
       (3, .ext (.composer compId)), (4, .i32 0)] hp0 (mkHolderHeap s oldFnId)
  let hp138 : HolderHeap :=
    { hp0 with
      nextListId := lid + 1
      composerUpdated := some (.ext (.lambda enqueueLambdaTag (.listRef lid))) }
  let stk138 : List HVal :=
    [.i32 0, .ext (.composer compId), .ext (.kSerializer serId),
     .ext (.lambda enqueueLambdaTag (.listRef lid)), .ext (.sv upVal)]
  have hPre :
      ∃ locs138 : Nat → HVal,
        (∀ k,
          Jvm.runJvmRes holderHooks3 (k + 127) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog st0 =
          Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
            ⟨138, stk138, locs138, mkAsyncPre138Heap s oldFnId, hp138⟩) ∧
        locs138 = asyncLocals138 upVal fn3Id serId compId lid := by
    refine ⟨_, fun _ => rfl, ?_⟩
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
    | n + 19 =>
      simp [st0, initHolderJvmState, Jvm.initJvmState, setLocal, asyncLocals138]
  obtain ⟨locs138, h0to138, hLocEq⟩ := hPre
  rw [hLocEq] at h0to138
  obtain ⟨endInner, hInnerRun, hInnerJh, hInnerHp⟩ :=
    rememberSessionValueHolder_1_for_async upVal oldFnId lid serId compId s hp138
  let hp139 : HolderHeap :=
    { hp138 with
      nextRandomUuid := advanceUuid hp.nextRandomUuid
      composerUpdated := some (.ext (.lambda
        "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberSessionValueHolder$lambda$0$0:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
        .none)) }
  have h138to139 : ∀ k,
      Jvm.runJvmRes holderHooks3 (k + 1) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨138, stk138, asyncLocals138 upVal fn3Id serId compId lid, mkAsyncPre138Heap s oldFnId, hp138⟩ =
      Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨139, [.heapRef 0], asyncLocals138 upVal fn3Id serId compId lid, mkAsyncPost138Heap updatedState lid, hp139⟩ := by
    intro k
    have hstep :
        Jvm.stepInstr holderHooks3
          (.invokestatic "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" "rememberSessionValueHolder"
            "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;")
          ⟨138, stk138, asyncLocals138 upVal fn3Id serId compId lid, mkAsyncPre138Heap s oldFnId, hp138⟩ =
        .inl (some ⟨139, [.heapRef 0], asyncLocals138 upVal fn3Id serId compId lid, mkAsyncPost138Heap updatedState lid, hp139⟩) := by
      change (match Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 2 260) 260
            SessionValueHolderKt_rememberSessionValueHolder_1_prog
            (initHolderJvmState
              [(0, .ext (.sv upVal)), (1, .ext (.lambda enqueueLambdaTag (.listRef lid))),
               (2, .ext (.kSerializer serId)), (3, .ext (.composer compId)), (4, .i32 0)]
              hp138 (mkAsyncPre138Heap s oldFnId)) with
        | some (retVal, endSt) =>
          Sum.inl (some (⟨139, [retVal], asyncLocals138 upVal fn3Id serId compId lid, endSt.jvmHeap, endSt.heap⟩ : HState))
        | none => Sum.inr none) = _
      rw [hInnerRun]; dsimp only; rw [hInnerJh, hInnerHp]
    rw [Jvm.runJvmRes_nonbranch holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog _ _ rfl rfl,
        hstep]
  have hTail : ∀ (st : State Nat),
      ∃ endSt,
        Jvm.runJvmRes holderHooks3 132 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
          ⟨139, [.heapRef 0], asyncLocals138 upVal fn3Id serId compId lid, mkAsyncPost138Heap st lid, hp139⟩ =
          some (.heapRef 0, endSt) ∧
        getField? endSt.jvmHeap 1 "value" = some (.ext (.st st)) ∧
        getField? endSt.jvmHeap 2 "value" = some (.ext (.lambda enqueueLambdaTag (.listRef lid))) ∧
        endSt.heap.launchedEffectKey = some st.info.localSessionId := by
    intro st
    let key : Uuid := st.info.localSessionId
    let locs143 : Nat → HVal := setLocal (asyncLocals138 upVal fn3Id serId compId lid) 6 (.heapRef 0)
    have h139to143 : ∀ k,
        Jvm.runJvmRes holderHooks3 (k + 4) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
          ⟨139, [.heapRef 0], asyncLocals138 upVal fn3Id serId compId lid, mkAsyncPost138Heap st lid, hp139⟩ =
        Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
          ⟨143, [.ext (.uuid key)], locs143, mkAsyncPost138Heap st lid, hp139⟩ := fun _ => rfl
    let locs166 : Nat → HVal := setLocal locs143 8 (.ext (.composer compId))
    have h143to155 : ∀ k,
        Jvm.runJvmRes holderHooks3 (k + 12) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
          ⟨143, [.ext (.uuid key)], locs143, mkAsyncPost138Heap st lid, hp139⟩ =
        Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
          ⟨155, [.bool true, .bool true, .ext (.uuid key)], locs166, mkAsyncPost138Heap st lid, hp139⟩ :=
      fun _ => rfl
    have h155to166 : ∀ k,
        Jvm.runJvmRes holderHooks3 (k + 11) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
          ⟨155, [.bool true, .bool true, .ext (.uuid key)], locs166, mkAsyncPost138Heap st lid, hp139⟩ =
        Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
          ⟨166, [.bool true, .i32 1, .ext (.uuid key)], locs166, mkAsyncPost138Heap st lid, hp139⟩ :=
      fun _ => rfl
    let locs185 : Nat → HVal :=
      setLocal (setLocal (setLocal (setLocal locs166 9 (.i32 1))
        10 (.i32 0)) 11 (.ext .composerEmpty)) 12 (.i32 0)
    have h166to185 : ∀ k,
        Jvm.runJvmRes holderHooks3 (k + 13) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
          ⟨166, [.bool true, .i32 1, .ext (.uuid key)], locs166, mkAsyncPost138Heap st lid, hp139⟩ =
        Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
          ⟨185, [.i32 1, .ext (.uuid key)], locs185, mkAsyncPost138Heap st lid, hp139⟩ :=
      fun _ => rfl
    rw [h139to143 128, h143to155 116, h155to166 105, h166to185 92]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  rw [h0to138 133, h138to139 132]
  exact hTail updatedState

set_option maxHeartbeats 800000 in
theorem rememberAsyncSessionValueHolder_reified_equiv
    (upVal : SessionValue Nat) (oldFnId fn3Id compId : Nat) (s : State Nat) (hp : HolderHeap) :
    let updatedState := SessionValue.stepSetValueFromUpstream s upVal hp.nextRandomUuid
    ∃ endSt,
      Jvm.runJvmRes holderHooks4 60 SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
        (initHolderJvmState
          [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.composer compId)), (3, .i32 0)]
          { hp with rememberedHolder := some (.heapRef 0), composerChanged := true, composerRemembered := none }
          (mkHolderHeap s oldFnId)) =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 1 "value" = some (.ext (.st updatedState)) ∧
      endSt.heap.launchedEffectKey = some updatedState.info.localSessionId := by
  intro updatedState
  let hp0 : HolderHeap :=
    { hp with rememberedHolder := some (.heapRef 0), composerChanged := true, composerRemembered := none }
  let st0 := initHolderJvmState
    [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.composer compId)), (3, .i32 0)]
    hp0 (mkHolderHeap s oldFnId)
  have h0to29 : ∀ k,
      Jvm.runJvmRes holderHooks4 (k + 29) SessionValueHolderKt_rememberAsyncSessionValueHolder_prog st0 =
      Jvm.runJvmRes holderHooks4 k SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
        { st0 with
          pc := 29
          locals := setLocal st0.locals 4 (.i32 0)
          stack := [.i32 0, .ext (.composer compId), .ext (.kSerializer 0), .ext (.fn3 fn3Id), .ext (.sv upVal)] } :=
    fun _ => rfl
  obtain ⟨endInner, hInnerRun, hInnerF1, _, hInnerKey⟩ :=
    rememberAsyncSessionValueHolder_1_equiv upVal oldFnId fn3Id 0 compId s hp
  have h29to30 : ∀ k,
      Jvm.runJvmRes holderHooks4 (k + 1) SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
        { st0 with
          pc := 29
          locals := setLocal st0.locals 4 (.i32 0)
          stack := [.i32 0, .ext (.composer compId), .ext (.kSerializer 0), .ext (.fn3 fn3Id), .ext (.sv upVal)] } =
      Jvm.runJvmRes holderHooks4 k SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
        { st0 with
          pc := 30
          locals := setLocal st0.locals 4 (.i32 0)
          stack := [.heapRef 0]
          jvmHeap := endInner.jvmHeap
          heap := endInner.heap } := by
    intro k
    have hstep :
        Jvm.stepInstr holderHooks4
          (.invokestatic "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" "rememberAsyncSessionValueHolder"
            "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function3;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;")
          { st0 with
            pc := 29
            locals := setLocal st0.locals 4 (.i32 0)
            stack := [.i32 0, .ext (.composer compId), .ext (.kSerializer 0), .ext (.fn3 fn3Id), .ext (.sv upVal)] } =
        .inl (some { st0 with
          pc := 30
          locals := setLocal st0.locals 4 (.i32 0)
          stack := [.heapRef 0]
          jvmHeap := endInner.jvmHeap
          heap := endInner.heap }) := by
      change (match Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 3 260) 260
            SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
            (initHolderJvmState
              [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.kSerializer 0)),
               (3, .ext (.composer compId)), (4, .i32 0)] hp0 (mkHolderHeap s oldFnId)) with
        | some (retVal, endSt) =>
          Sum.inl (some { st0 with
            pc := 30, locals := setLocal st0.locals 4 (.i32 0), stack := [retVal],
            jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => Sum.inr none) = _
      have hInnerRun' :
          Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 3 260) 260
            SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
            (initHolderJvmState
              [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.kSerializer 0)),
               (3, .ext (.composer compId)), (4, .i32 0)] hp0 (mkHolderHeap s oldFnId)) =
          some (.heapRef 0, endInner) := hInnerRun
      rw [hInnerRun']
    rw [Jvm.runJvmRes_nonbranch holderHooks4 k SessionValueHolderKt_rememberAsyncSessionValueHolder_prog _ _ rfl rfl,
        hstep]
  have h30toEnd :
      Jvm.runJvmRes holderHooks4 30 SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
        { st0 with
          pc := 30
          locals := setLocal st0.locals 4 (.i32 0)
          stack := [.heapRef 0]
          jvmHeap := endInner.jvmHeap
          heap := endInner.heap } =
      some (.heapRef 0, { st0 with
        pc := 34
        locals := setLocal (setLocal st0.locals 4 (.i32 0)) 5 (.heapRef 0)
        stack := [.heapRef 0]
        jvmHeap := endInner.jvmHeap
        heap := endInner.heap }) := by
    have h30_32 : ∀ k,
        Jvm.runJvmRes holderHooks4 (k + 2) SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
          { st0 with
            pc := 30
            locals := setLocal st0.locals 4 (.i32 0)
            stack := [.heapRef 0]
            jvmHeap := endInner.jvmHeap
            heap := endInner.heap } =
        Jvm.runJvmRes holderHooks4 k SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
          { st0 with
            pc := 32
            locals := setLocal (setLocal st0.locals 4 (.i32 0)) 5 (.heapRef 0)
            stack := [.ext (.composer compId)]
            jvmHeap := endInner.jvmHeap
            heap := endInner.heap } := fun _ => rfl
    have h32_33 : ∀ k,
        Jvm.runJvmRes holderHooks4 (k + 1) SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
          { st0 with
            pc := 32
            locals := setLocal (setLocal st0.locals 4 (.i32 0)) 5 (.heapRef 0)
            stack := [.ext (.composer compId)]
            jvmHeap := endInner.jvmHeap
            heap := endInner.heap } =
        Jvm.runJvmRes holderHooks4 k SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
          { st0 with
            pc := 33
            locals := setLocal (setLocal st0.locals 4 (.i32 0)) 5 (.heapRef 0)
            stack := []
            jvmHeap := endInner.jvmHeap
            heap := endInner.heap } := fun _ => rfl
    rw [h30_32 28, h32_33 27]; rfl
  refine ⟨{ st0 with
      pc := 34
      locals := setLocal (setLocal st0.locals 4 (.i32 0)) 5 (.heapRef 0)
      stack := [.heapRef 0]
      jvmHeap := endInner.jvmHeap
      heap := endInner.heap }, ?_, hInnerF1, hInnerKey⟩
  rw [h0to29 31, h29to30 30, h30toEnd]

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

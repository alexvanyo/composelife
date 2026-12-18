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
import Jvm.Proofs
import RuntimeUtilsJvmSemantics
import KotlinJvmBytecode
import models.RuntimeUtilsModel
import theorems.RuntimeUtilsModelTheorems
import proofs.KotlinJvmEquiv.FastExecEq
import proofs.KotlinJvmEquiv.PredictiveBackTypes

namespace UiCommon.KotlinJvmVerification

open UiCommon.RuntimeUtilsJvmSemantics
open UiCommon.KotlinJvmBytecode
open UiCommon.RuntimeUtilsModel

set_option maxRecDepth 8000

/-! ### `rememberCompletablePredictiveBackStateHolder` & `CompletablePredictiveBackStateHandler` (3 methods) -/

private theorem pb2_resFast_step_areEqual (prog : List JvmInstr) (pc f : Nat)
    (rest : List JvmInstr) (a b : RVal) (stk : List RVal) (locs : Nat → RVal)
    (jh : Jvm.JvmHeap RuntimeExt) (hp : RuntimeHeap)
    (ha : a.equalsModeled jh (fun e => pbHooks2.beqExt e e) = true)
    (hb : b.equalsModeled jh (fun e => pbHooks2.beqExt e e) = true) :
    Jvm.runJvmResFast pbHooks2 (f + 1) prog pc
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: rest)
      ⟨pc, b :: a :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast pbHooks2 f prog (pc + 1) rest
      ⟨pc + 1, .bool (Jvm.JvmVal.beqVal pbHooks2.beqExt a b) :: stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch pbHooks2 f prog pc _ rest _ rfl (by simp)]
  rw [Jvm.stepInstr_areEqual pbHooks2 ha hb]
  simp

private theorem pb2_beqVal_uuid (a b : String) :
    Jvm.JvmVal.beqVal pbHooks2.beqExt (.ext (.uuid a)) (.ext (.uuid b)) = (a == b) := rfl

private theorem pb2_beqVal_transInProg_idle (ev : NavigationEventSnapshot) :
    Jvm.JvmVal.beqVal pbHooks2.beqExt (.ext (.navTransInProgress ev)) (.ext .navTransIdle) = false := rfl

/-- When `LocalNavigationEventDispatcherOwner.current` is null, `rememberCompletablePredictiveBackStateHolder`
    throws `IllegalArgumentException` (traps to `none`). -/
theorem rememberHolder_null_dispatcherOwner_traps (uuid : String) :
    let hp : RuntimeHeap := { randomUuid := uuid, hasDispatcherOwner := false }
    Jvm.runJvmRes pbHooks2 120 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog
      (initRuntimeJvmState [(0, .ext .composer), (1, .i32 0)] hp {}) = none := by
  dsimp only
  have hNoI2l : PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.all notI2l = true := rfl
  rw [runJvmRes_eq_runJvmResFast0 pbHooks2 _ hNoI2l _ _ rfl]
  rfl

private def mkRhHeap4 (infoId : String) : Jvm.JvmHeap RuntimeExt :=
  { objects := #[
      .objArray "java/lang/Object" #[],
      .instance "kotlin/jvm/functions/Function0"
        [("bsm", .str "REF_invokeStatic com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt.rememberCompletablePredictiveBackStateHolder$lambda$0$0:()Lkotlin/uuid/Uuid;")],
      .instance "androidx/compose/runtime/MutableState"
        [("value", .ext (.navHistory [some infoId] 0))],
      .instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo"
        [("id", .ext (.uuid infoId))]
    ] }

private def mkRhHeap5 (infoId : String) (ev : NavigationEventSnapshot) : Jvm.JvmHeap RuntimeExt :=
  { objects := (mkRhHeap4 infoId).objects.push
      (.instance "androidx/compose/runtime/MutableState" [("value", .ext (.navTransInProgress ev))]) }

private def mkRhHeap6 (infoId : String) (ev : NavigationEventSnapshot) : Jvm.JvmHeap RuntimeExt :=
  { objects := (mkRhHeap5 infoId ev).objects.push
      (.instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState$Running" []) }

private theorem rh_step_0_to_107 (holderId infoId : String) (ts : NavTransitionState) (f : Nat) :
    let hp : RuntimeHeap := {
      randomUuid := holderId
      hasDispatcherOwner := true
      historyMerged := [some infoId]
      historyCurrentIndex := 0
      transitionState := ts
    }
    let st0 := initRuntimeJvmState [(0, .ext .composer), (1, .i32 0)] hp {}
    ∃ locs107,
      locs107 0 = .ext .composer ∧ locs107 2 = .ext (.uuid holderId) ∧
      locs107 3 = .ext .navDispatcherOwner ∧ locs107 4 = .heapRef 2 ∧ locs107 5 = .heapRef 3 ∧
      Jvm.runJvmResFast pbHooks2 (f + 92) PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog 0
        PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog st0 =
      Jvm.runJvmResFast pbHooks2 f PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog 107
        (PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 107)
        ⟨107, [.ext (.uuid holderId), .ext (.uuid infoId)], locs107,
          mkRhHeap4 infoId, { hp with rememberedUpdates := 1 }⟩ := by
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    simp [initRuntimeJvmState, Jvm.initJvmState, setLocal]

private theorem rh_step_108_false_to_end (holderId infoId : String) (ts : NavTransitionState)
    (locs : Nat → RVal) (f : Nat) :
    let hp : RuntimeHeap := {
      randomUuid := holderId
      hasDispatcherOwner := true
      historyMerged := [some infoId]
      historyCurrentIndex := 0
      transitionState := ts
      rememberedUpdates := 1
    }
    let locsIn := setLocal (setLocal (setLocal (setLocal (setLocal locs
      0 (.ext .composer)) 2 (.ext (.uuid holderId))) 3 (.ext .navDispatcherOwner))
      4 (.heapRef 2)) 5 (.heapRef 3)
    ∃ holderAddr endSt,
      Jvm.runJvmResFast pbHooks2 (f + 130) PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog 108
        (PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 108)
        ⟨108, [.bool false], locsIn, mkRhHeap4 infoId, hp⟩ = some (.heapRef holderAddr, endSt) ∧
      Jvm.runJvm pbHooks2 15 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getId_prog
        (initRuntimeJvmState [(0, .heapRef holderAddr)] endSt.heap endSt.jvmHeap) = some (.ext (.uuid holderId)) ∧
      Jvm.runJvm pbHooks2 20 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getValue_prog
        (initRuntimeJvmState [(0, .heapRef holderAddr)] endSt.heap endSt.jvmHeap) = some (.ext .backStateNotRunning) :=
  ⟨8, _, rfl, rfl, rfl⟩

/-- Universal equivalence of `rememberCompletablePredictiveBackStateHolder` when the history's current info
    does NOT match `holderId` (either empty/missing or a different ID): returns a holder whose `value` is
    `NotRunning`, matching `resolvePreCompletedState`. -/
theorem rememberHolder_mismatched_id_equiv (holderId otherId : String) (hne : otherId ≠ holderId)
    (ts : NavTransitionState) :
    let hp : RuntimeHeap := {
      randomUuid := holderId
      hasDispatcherOwner := true
      historyMerged := [some otherId]
      historyCurrentIndex := 0
      transitionState := ts
    }
    ∃ holderAddr endSt,
      Jvm.runJvmRes pbHooks2 320 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog
        (initRuntimeJvmState [(0, .ext .composer), (1, .i32 0)] hp {}) = some (.heapRef holderAddr, endSt) ∧
      Jvm.runJvm pbHooks2 15 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getId_prog
        (initRuntimeJvmState [(0, .heapRef holderAddr)] endSt.heap endSt.jvmHeap) = some (.ext (.uuid holderId)) ∧
      Jvm.runJvm pbHooks2 20 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getValue_prog
        (initRuntimeJvmState [(0, .heapRef holderAddr)] endSt.heap endSt.jvmHeap) = some (.ext .backStateNotRunning) ∧
      resolvePreCompletedState holderId (some otherId) ts = .notRunning := by
  have hbeq : (otherId == holderId) = false := beq_false_of_ne hne
  obtain ⟨locs107, h0, h2, h3, h4, h5, hPre⟩ := rh_step_0_to_107 holderId otherId ts 228
  have hLocsEq : locs107 = setLocal (setLocal (setLocal (setLocal (setLocal locs107
      0 (.ext .composer)) 2 (.ext (.uuid holderId))) 3 (.ext .navDispatcherOwner))
      4 (.heapRef 2)) 5 (.heapRef 3) := by
    funext i; unfold setLocal
    by_cases hi5 : i = 5
    · subst hi5; exact h5
    · by_cases hi4 : i = 4
      · subst hi4; exact h4
      · by_cases hi3 : i = 3
        · subst hi3; exact h3
        · by_cases hi2 : i = 2
          · subst hi2; exact h2
          · by_cases hi0 : i = 0
            · subst hi0; exact h0
            · simp [hi5, hi4, hi3, hi2, hi0]
  obtain ⟨addr, endSt, hTail, hid, hval⟩ := rh_step_108_false_to_end holderId otherId ts locs107 97
  have hd107 : PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 107 =
      .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
        PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 108 := rfl
  have hfast : Jvm.runJvmResFast pbHooks2 320
      PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog 0
      PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog
      (initRuntimeJvmState [(0, .ext .composer), (1, .i32 0)]
        { randomUuid := holderId, hasDispatcherOwner := true, historyMerged := [some otherId],
          historyCurrentIndex := 0, transitionState := ts } {}) =
      some (.heapRef addr, endSt) := by
    rw [show (320 : Nat) = 228 + 92 by rfl, hPre, hd107, show (228 : Nat) = 227 + 1 by rfl]
    rw [pb2_resFast_step_areEqual _ 107 227 _ _ _ [] _ _ _
          (equalsModeled_uuid_pbHooks2 _ otherId) (equalsModeled_uuid_pbHooks2 _ holderId)]
    rw [pb2_beqVal_uuid, hbeq, hLocsEq, show (227 : Nat) = 97 + 130 by rfl]
    exact hTail
  exact ⟨addr, endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hfast, hid, hval,
    by simp [resolvePreCompletedState, hbeq]⟩

private theorem rh_step_108_idle_to_end (holderId : String) (locs : Nat → RVal) (f : Nat) :
    let hp : RuntimeHeap := {
      randomUuid := holderId
      hasDispatcherOwner := true
      historyMerged := [some holderId]
      historyCurrentIndex := 0
      transitionState := .idle
      rememberedUpdates := 1
    }
    let locsIn := setLocal (setLocal (setLocal (setLocal (setLocal locs
      0 (.ext .composer)) 2 (.ext (.uuid holderId))) 3 (.ext .navDispatcherOwner))
      4 (.heapRef 2)) 5 (.heapRef 3)
    ∃ holderAddr endSt,
      Jvm.runJvmResFast pbHooks2 (f + 145) PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog 108
        (PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 108)
        ⟨108, [.bool true], locsIn, mkRhHeap4 holderId, hp⟩ = some (.heapRef holderAddr, endSt) ∧
      Jvm.runJvm pbHooks2 15 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getId_prog
        (initRuntimeJvmState [(0, .heapRef holderAddr)] endSt.heap endSt.jvmHeap) = some (.ext (.uuid holderId)) ∧
      Jvm.runJvm pbHooks2 20 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getValue_prog
        (initRuntimeJvmState [(0, .heapRef holderAddr)] endSt.heap endSt.jvmHeap) = some (.ext .backStateNotRunning) :=
  ⟨9, _, rfl, rfl, rfl⟩

/-- Universal equivalence of `rememberCompletablePredictiveBackStateHolder` when the history's current info
    matches `holderId` and `transitionState = Idle`: returns a holder whose `value` is `NotRunning`. -/
theorem rememberHolder_matched_idle_equiv (holderId : String) :
    let hp : RuntimeHeap := {
      randomUuid := holderId
      hasDispatcherOwner := true
      historyMerged := [some holderId]
      historyCurrentIndex := 0
      transitionState := .idle
    }
    ∃ holderAddr endSt,
      Jvm.runJvmRes pbHooks2 320 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog
        (initRuntimeJvmState [(0, .ext .composer), (1, .i32 0)] hp {}) = some (.heapRef holderAddr, endSt) ∧
      Jvm.runJvm pbHooks2 15 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getId_prog
        (initRuntimeJvmState [(0, .heapRef holderAddr)] endSt.heap endSt.jvmHeap) = some (.ext (.uuid holderId)) ∧
      Jvm.runJvm pbHooks2 20 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getValue_prog
        (initRuntimeJvmState [(0, .heapRef holderAddr)] endSt.heap endSt.jvmHeap) = some (.ext .backStateNotRunning) ∧
      resolvePreCompletedState holderId (some holderId) .idle = .notRunning := by
  have hbeq : (holderId == holderId) = true := beq_self_eq_true holderId
  obtain ⟨locs107, h0, h2, h3, h4, h5, hPre⟩ := rh_step_0_to_107 holderId holderId .idle 228
  have hLocsEq : locs107 = setLocal (setLocal (setLocal (setLocal (setLocal locs107
      0 (.ext .composer)) 2 (.ext (.uuid holderId))) 3 (.ext .navDispatcherOwner))
      4 (.heapRef 2)) 5 (.heapRef 3) := by
    funext i; unfold setLocal
    by_cases hi5 : i = 5
    · subst hi5; exact h5
    · by_cases hi4 : i = 4
      · subst hi4; exact h4
      · by_cases hi3 : i = 3
        · subst hi3; exact h3
        · by_cases hi2 : i = 2
          · subst hi2; exact h2
          · by_cases hi0 : i = 0
            · subst hi0; exact h0
            · simp [hi5, hi4, hi3, hi2, hi0]
  obtain ⟨addr, endSt, hTail, hid, hval⟩ := rh_step_108_idle_to_end holderId locs107 82
  have hd107 : PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 107 =
      .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
        PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 108 := rfl
  have hfast : Jvm.runJvmResFast pbHooks2 320
      PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog 0
      PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog
      (initRuntimeJvmState [(0, .ext .composer), (1, .i32 0)]
        { randomUuid := holderId, hasDispatcherOwner := true, historyMerged := [some holderId],
          historyCurrentIndex := 0, transitionState := .idle } {}) =
      some (.heapRef addr, endSt) := by
    rw [show (320 : Nat) = 228 + 92 by rfl, hPre, hd107, show (228 : Nat) = 227 + 1 by rfl]
    rw [pb2_resFast_step_areEqual _ 107 227 _ _ _ [] _ _ _
          (equalsModeled_uuid_pbHooks2 _ holderId) (equalsModeled_uuid_pbHooks2 _ holderId)]
    rw [pb2_beqVal_uuid, hbeq, hLocsEq, show (227 : Nat) = 82 + 145 by rfl]
    exact hTail
  exact ⟨addr, endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hfast, hid, hval,
    by simp [resolvePreCompletedState]⟩

private theorem tableswitch_edge (e : UInt32) :
    Jvm.tableswitchTarget e 0 [170, 173] 176 =
      match edgeOfSwipeEdge e with
      | .left => 170
      | .right => 173
      | .none => 176 := by
  unfold Jvm.tableswitchTarget edgeOfSwipeEdge
  by_cases h0 : e = 0
  · subst h0; decide
  · by_cases h1 : e = 1
    · subst h1; decide
    · have hb0 : (e == 0) = false := beq_false_of_ne h0
      have hb1 : (e == 1) = false := beq_false_of_ne h1
      simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
      have hne0 : e.toBitVec.toInt ≠ 0 := by
        intro h; apply h0; apply UInt32.eq_of_toBitVec_eq; exact BitVec.eq_of_toInt_eq h
      have hne1 : e.toBitVec.toInt ≠ 1 := by
        intro h; apply h1; apply UInt32.eq_of_toBitVec_eq; exact BitVec.eq_of_toInt_eq h
      have hnot : ¬ (0 ≤ e.toBitVec.toInt ∧ e.toBitVec.toInt < 2) := by omega
      simp [hnot]

private theorem rh_step_108_inProg_to_143 (holderId : String) (ev : NavigationEventSnapshot)
    (locs : Nat → RVal) (f : Nat) :
    let hp : RuntimeHeap := {
      randomUuid := holderId
      hasDispatcherOwner := true
      historyMerged := [some holderId]
      historyCurrentIndex := 0
      transitionState := .inProgress ev
      rememberedUpdates := 1
    }
    let locsIn := setLocal (setLocal (setLocal (setLocal (setLocal locs
      0 (.ext .composer)) 2 (.ext (.uuid holderId))) 3 (.ext .navDispatcherOwner))
      4 (.heapRef 2)) 5 (.heapRef 3)
    let locs143 := setLocal (setLocal (setLocal locsIn
      7 (.ext (.navTransInProgress ev))) 6 (.ext (.navTransInProgress ev)))
      8 (.ext (.navTransInProgress ev))
    Jvm.runJvmResFast pbHooks2 (f + 28) PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog 108
      (PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 108)
      ⟨108, [.bool true], locsIn, mkRhHeap4 holderId, hp⟩ =
    Jvm.runJvmResFast pbHooks2 f PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog 143
      (PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 143)
      ⟨143, [.ext .navTransIdle, .ext (.navTransInProgress ev)], locs143, mkRhHeap5 holderId ev, hp⟩ := rfl

private theorem rh_step_144_inProg_to_169 (holderId : String) (ev : NavigationEventSnapshot)
    (locs : Nat → RVal) (f : Nat) :
    let hp : RuntimeHeap := {
      randomUuid := holderId
      hasDispatcherOwner := true
      historyMerged := [some holderId]
      historyCurrentIndex := 0
      transitionState := .inProgress ev
      rememberedUpdates := 1
    }
    let locsIn := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs
      0 (.ext .composer)) 2 (.ext (.uuid holderId))) 3 (.ext .navDispatcherOwner))
      4 (.heapRef 2)) 5 (.heapRef 3)) 7 (.ext (.navTransInProgress ev)))
      6 (.ext (.navTransInProgress ev))) 8 (.ext (.navTransInProgress ev))
    Jvm.runJvmResFast pbHooks2 (f + 22) PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog 144
      (PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 144)
      ⟨144, [.bool false], locsIn, mkRhHeap5 holderId ev, hp⟩ =
    Jvm.runJvmResFast pbHooks2 f PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog 169
      (PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 169)
      ⟨169, [.i32 ev.swipeEdge, .f32 ev.progress, .f32 ev.touchY, .f32 ev.touchX, .heapRef 5, .heapRef 5],
        locsIn, mkRhHeap6 holderId ev, hp⟩ := rfl

private theorem rh_step_178_to_end (holderId : String) (ev : NavigationEventSnapshot) (edge : BackEventEdge)
    (locs : Nat → RVal) (f : Nat) :
    let hp : RuntimeHeap := {
      randomUuid := holderId
      hasDispatcherOwner := true
      historyMerged := [some holderId]
      historyCurrentIndex := 0
      transitionState := .inProgress ev
      rememberedUpdates := 1
    }
    let locsIn := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs
      0 (.ext .composer)) 2 (.ext (.uuid holderId))) 3 (.ext .navDispatcherOwner))
      4 (.heapRef 2)) 5 (.heapRef 3)) 7 (.ext (.navTransInProgress ev)))
      6 (.ext (.navTransInProgress ev))) 8 (.ext (.navTransInProgress ev))
    ∃ holderAddr runAddr endSt,
      Jvm.runJvmResFast pbHooks2 (f + 120) PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog 178
        (PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 178)
        ⟨178, [.ext (.backEventEdge edge), .f32 ev.progress, .f32 ev.touchY, .f32 ev.touchX, .heapRef 5, .heapRef 5],
          locsIn, mkRhHeap6 holderId ev, hp⟩ = some (.heapRef holderAddr, endSt) ∧
      Jvm.runJvm pbHooks2 20 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getValue_prog
        (initRuntimeJvmState [(0, .heapRef holderAddr)] endSt.heap endSt.jvmHeap) = some (.heapRef runAddr) ∧
      rGetField? endSt.jvmHeap runAddr "touchX" = some (.f32 ev.touchX) ∧
      rGetField? endSt.jvmHeap runAddr "touchY" = some (.f32 ev.touchY) ∧
      rGetField? endSt.jvmHeap runAddr "progress" = some (.f32 ev.progress) ∧
      rGetField? endSt.jvmHeap runAddr "backEventEdge" = some (.ext (.backEventEdge edge)) :=
  ⟨10, 5, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem pb2_resFast_step_tableswitch (prog : List JvmInstr) (pc f : Nat)
    (low : Int32) (targets : List Nat) (dflt : Nat) (rest : List JvmInstr)
    (k : UInt32) (stk : List RVal) (locs : Nat → RVal) (jh : Jvm.JvmHeap RuntimeExt) (hp : RuntimeHeap) :
    Jvm.runJvmResFast pbHooks2 (f + 1) prog pc (.tableswitch low targets dflt :: rest)
      ⟨pc, .i32 k :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast pbHooks2 f prog (Jvm.tableswitchTarget k low targets dflt)
      (prog.drop (Jvm.tableswitchTarget k low targets dflt))
      ⟨Jvm.tableswitchTarget k low targets dflt, stk, locs, jh, hp⟩ := rfl

private theorem rh_step_edge_to_178 (holderId : String) (ev : NavigationEventSnapshot) (edge : BackEventEdge)
    (locs : Nat → RVal) (hp : RuntimeHeap) (f : Nat) :
    let target := match edge with | .left => 170 | .right => 173 | .none => 176
    let steps := match edge with | .left => 3 | .right => 3 | .none => 2
    Jvm.runJvmResFast pbHooks2 (f + steps)
      PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog target
      (PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop target)
      ⟨target, [.f32 ev.progress, .f32 ev.touchY, .f32 ev.touchX, .heapRef 5, .heapRef 5],
        locs, mkRhHeap6 holderId ev, hp⟩ =
    Jvm.runJvmResFast pbHooks2 f
      PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog 178
      (PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 178)
      ⟨178, [.ext (.backEventEdge edge), .f32 ev.progress, .f32 ev.touchY, .f32 ev.touchX, .heapRef 5, .heapRef 5],
        locs, mkRhHeap6 holderId ev, hp⟩ := by
  cases edge <;> rfl

/-- Universal equivalence of `rememberCompletablePredictiveBackStateHolder` when the history's current info
    matches `holderId` and `transitionState = InProgress(ev)`: creates a `Running` state whose fields match
    `resolvePreCompletedState` for EVERY `touchX`, `touchY`, `progress`, and `swipeEdge`. -/
theorem rememberHolder_matched_inProgress_equiv (holderId : String) (ev : NavigationEventSnapshot) :
    let hp : RuntimeHeap := {
      randomUuid := holderId
      hasDispatcherOwner := true
      historyMerged := [some holderId]
      historyCurrentIndex := 0
      transitionState := .inProgress ev
    }
    ∃ holderAddr runAddr endSt,
      Jvm.runJvmRes pbHooks2 350 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog
        (initRuntimeJvmState [(0, .ext .composer), (1, .i32 0)] hp {}) = some (.heapRef holderAddr, endSt) ∧
      Jvm.runJvm pbHooks2 20 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getValue_prog
        (initRuntimeJvmState [(0, .heapRef holderAddr)] endSt.heap endSt.jvmHeap) = some (.heapRef runAddr) ∧
      rGetField? endSt.jvmHeap runAddr "touchX" = some (.f32 ev.touchX) ∧
      rGetField? endSt.jvmHeap runAddr "touchY" = some (.f32 ev.touchY) ∧
      rGetField? endSt.jvmHeap runAddr "progress" = some (.f32 ev.progress) ∧
      rGetField? endSt.jvmHeap runAddr "backEventEdge" = some (.ext (.backEventEdge (edgeOfSwipeEdge ev.swipeEdge))) ∧
      resolvePreCompletedState holderId (some holderId) (.inProgress ev) =
        .running ev.touchX ev.touchY ev.progress (edgeOfSwipeEdge ev.swipeEdge) := by
  have hbeq : (holderId == holderId) = true := beq_self_eq_true holderId
  obtain ⟨locs107, h0, h2, h3, h4, h5, hPre⟩ := rh_step_0_to_107 holderId holderId (.inProgress ev) 258
  have hLocsEq : locs107 = setLocal (setLocal (setLocal (setLocal (setLocal locs107
      0 (.ext .composer)) 2 (.ext (.uuid holderId))) 3 (.ext .navDispatcherOwner))
      4 (.heapRef 2)) 5 (.heapRef 3) := by
    funext i; unfold setLocal
    by_cases hi5 : i = 5
    · subst hi5; exact h5
    · by_cases hi4 : i = 4
      · subst hi4; exact h4
      · by_cases hi3 : i = 3
        · subst hi3; exact h3
        · by_cases hi2 : i = 2
          · subst hi2; exact h2
          · by_cases hi0 : i = 0
            · subst hi0; exact h0
            · simp [hi5, hi4, hi3, hi2, hi0]
  have hd107 : PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 107 =
      .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
        PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 108 := rfl
  have hd143 : PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 143 =
      .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
        PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 144 := rfl
  have hd169 : PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 169 =
      .tableswitch 0 [170, 173] 176 ::
        PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog.drop 170 := rfl
  let edge := edgeOfSwipeEdge ev.swipeEdge
  let steps := match edge with | .left => 3 | .right => 3 | .none => 2
  let rem := 205 - steps
  have hstepsLe : steps ≤ 3 := by dsimp only [steps]; cases edge <;> decide
  have hremGe : 120 ≤ rem := by omega
  obtain ⟨hAddr, rAddr, endSt, hEnd, hval, htx, hty, hpr, hed⟩ :=
    rh_step_178_to_end holderId ev edge locs107 (rem - 120)
  have hfast : Jvm.runJvmResFast pbHooks2 350
      PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog 0
      PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog
      (initRuntimeJvmState [(0, .ext .composer), (1, .i32 0)]
        { randomUuid := holderId, hasDispatcherOwner := true, historyMerged := [some holderId],
          historyCurrentIndex := 0, transitionState := .inProgress ev } {}) =
      some (.heapRef hAddr, endSt) := by
    rw [show (350 : Nat) = 258 + 92 by rfl, hPre, hd107, show (258 : Nat) = 257 + 1 by rfl]
    rw [pb2_resFast_step_areEqual _ 107 257 _ _ _ [] _ _ _
          (equalsModeled_uuid_pbHooks2 _ holderId) (equalsModeled_uuid_pbHooks2 _ holderId)]
    rw [pb2_beqVal_uuid, hbeq, hLocsEq, show (257 : Nat) = 229 + 28 by rfl]
    rw [rh_step_108_inProg_to_143 holderId ev locs107 229, hd143, show (229 : Nat) = 228 + 1 by rfl]
    rw [pb2_resFast_step_areEqual _ 143 228 _ _ _ [] _ _ _
          (equalsModeled_navTransInProgress_pbHooks2 _ ev) (equalsModeled_navTransIdle_pbHooks2 _)]
    rw [pb2_beqVal_transInProg_idle, show (228 : Nat) = 206 + 22 by rfl]
    rw [rh_step_144_inProg_to_169 holderId ev locs107 206, hd169, show (206 : Nat) = 205 + 1 by rfl]
    rw [pb2_resFast_step_tableswitch, tableswitch_edge ev.swipeEdge]
    rw [show (205 : Nat) = rem + steps by omega]
    rw [rh_step_edge_to_178 holderId ev edge _ _ rem, show rem = (rem - 120) + 120 by omega]
    exact hEnd
  exact ⟨hAddr, rAddr, endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hfast,
    hval, htx, hty, hpr, hed, by simp [resolvePreCompletedState]⟩

end UiCommon.KotlinJvmVerification

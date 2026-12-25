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

import models.RuntimeUtilsModel
import proofs.RuntimeUtilsModelProofs

namespace UiCommon.RuntimeUtilsTheorems

open UiCommon.Model
open UiCommon.RuntimeUtilsModel

theorem predictiveBack_mismatched_id_forces_notRunning (holderId : String)
    (currentInfoId : Option String) (ts : NavTransitionState)
    (hne : currentInfoId ≠ some holderId) :
    resolvePreCompletedState holderId currentInfoId ts = .notRunning :=
  predictiveBack_mismatched_id_forces_notRunning_Impl holderId currentInfoId ts hne

theorem predictiveBack_matched_id_transition_mapping (holderId : String)
    (ev : NavigationEventSnapshot) :
    resolvePreCompletedState holderId (some holderId) .idle = .notRunning ∧
    resolvePreCompletedState holderId (some holderId) (.inProgress ev) =
      .running ev.touchX ev.touchY ev.progress (edgeOfSwipeEdge ev.swipeEdge) :=
  predictiveBack_matched_id_transition_mapping_Impl holderId ev

theorem predictiveBack_completed_sticks_forever (pre : CompletablePredictiveBackState)
    (s : BackHandlerCallbackState) :
    holderValue true pre = .completed ∧
    holderValue false pre = pre ∧
    (onBackCompleted s).isCompleted = true ∧
    (onBackCompleted s).onBackCalls = s.onBackCalls + 1 ∧
    holderValue (onBackCompleted s).isCompleted pre = .completed :=
  predictiveBack_completed_sticks_forever_Impl pre s

theorem predictiveBack_completed_disables_handler (enabled : Bool)
    (state : CompletablePredictiveBackState) :
    isHandlerBackEnabled enabled .completed = false ∧
    (state.isCompletedState = false → isHandlerBackEnabled enabled state = enabled) :=
  predictiveBack_completed_disables_handler_Impl enabled state

theorem predictiveBack_swipeEdge_mapping (e : UInt32) :
    edgeOfSwipeEdge 0 = .left ∧
    edgeOfSwipeEdge 1 = .right ∧
    (e ≠ 0 → e ≠ 1 → edgeOfSwipeEdge e = .none) :=
  predictiveBack_swipeEdge_mapping_Impl e

theorem animatedInsets_unplaced_never_launches (current : Option AnimatableIntState)
    (label : String) (target : UInt32) :
    animateInsetStep current false label target =
      { animatable := { value := target, targetValue := target, label := label }
        launchedTarget := none
        returnedValue := target } ∧
    animateInsetStep none true label target =
      { animatable := { value := target, targetValue := target, label := label }
        launchedTarget := none
        returnedValue := target } :=
  animatedInsets_unplaced_never_launches_Impl current label target

theorem animatedInsets_same_target_never_launches (cur : AnimatableIntState)
    (label : String) :
    animateInsetStep (some cur) true label cur.targetValue =
      { animatable := cur, launchedTarget := none, returnedValue := cur.value } :=
  animatedInsets_same_target_never_launches_Impl cur label

theorem animatedInsets_placed_changed_target_launches (cur : AnimatableIntState)
    (label : String) (target : UInt32) (hne : cur.targetValue ≠ target) :
    animateInsetStep (some cur) true label target =
      { animatable := cur, launchedTarget := some target, returnedValue := cur.value } :=
  animatedInsets_placed_changed_target_launches_Impl cur label target hne

theorem animatedInsets_excludes_consumed_insets
    (exclude : WindowInsetsValues → WindowInsetsValues → WindowInsetsValues)
    (target consumed : WindowInsetsValues) (current : Option AnimatableIntState)
    (isPlaced : Bool) (label : String) :
    animatedInsetsGetLeft exclude target consumed current isPlaced label =
      animateInsetStep current isPlaced label (exclude target consumed).left ∧
    animatedInsetsGetTop exclude target consumed current isPlaced label =
      animateInsetStep current isPlaced label (exclude target consumed).top ∧
    animatedInsetsGetRight exclude target consumed current isPlaced label =
      animateInsetStep current isPlaced label (exclude target consumed).right ∧
    animatedInsetsGetBottom exclude target consumed current isPlaced label =
      animateInsetStep current isPlaced label (exclude target consumed).bottom :=
  animatedInsets_excludes_consumed_insets_Impl exclude target consumed current isPlaced label

theorem sealedEnumBijection_requires_exact_size_and_uniqueness {K V : Type} [BEq K] [LawfulBEq K]
    (enumCount : Nat) (measurables : List (K × V)) :
    (checkSealedEnumBijection enumCount measurables = true ↔
      measurables.length = enumCount ∧ (associateByMap measurables).length = enumCount) ∧
    (associateByMap measurables).length ≤ measurables.length :=
  sealedEnumBijection_requires_exact_size_and_uniqueness_Impl enumCount measurables

theorem sealedEnumBijection_rejects_duplicate_key {K V : Type} [BEq K] [LawfulBEq K]
    (k : K) (v1 v2 : V) (rest : List (K × V)) :
    checkSealedEnumBijection (rest.length + 2) ((k, v1) :: (k, v2) :: rest) = false :=
  sealedEnumBijection_rejects_duplicate_key_Impl k v1 v2 rest

theorem targetRenderingOrder_provisional_before_current_before_other {α μ : Type}
    [BEq α] [LawfulBEq α] (c p o : α) (pr : Float32) (m : μ)
    (hcp : c ≠ p) (hoc : o ≠ c) (hop : o ≠ p) :
    let ts : TargetState α μ := .inProgress c p pr m
    targetRenderingPriority ts p = 0 ∧
    targetRenderingPriority ts c = 1 ∧
    targetRenderingPriority ts o = 2 ∧
    defaultTargetRenderingCompare ts p c = -1 ∧
    defaultTargetRenderingCompare ts c o = -1 ∧
    defaultTargetRenderingCompare ts p o = -1 :=
  targetRenderingOrder_provisional_before_current_before_other_Impl c p o pr m hcp hoc hop

theorem targetRenderingOrder_single_current_before_other {α μ : Type}
    [BEq α] [LawfulBEq α] (c o : α) (hoc : o ≠ c) :
    let ts : TargetState α μ := .single c
    targetRenderingPriority ts c = 1 ∧
    targetRenderingPriority ts o = 2 ∧
    defaultTargetRenderingCompare ts c o = -1 ∧
    defaultTargetRenderingCompare ts o c = 1 :=
  targetRenderingOrder_single_current_before_other_Impl c o hoc

theorem targetRenderingCompare_total_preorder {α μ : Type} [BEq α]
    (ts : TargetState α μ) (a b c : α) :
    defaultTargetRenderingCompare ts a a = 0 ∧
    defaultTargetRenderingCompare ts a b = -(defaultTargetRenderingCompare ts b a) ∧
    (defaultTargetRenderingCompare ts a b ≤ 0 →
      defaultTargetRenderingCompare ts b c ≤ 0 →
      defaultTargetRenderingCompare ts a c ≤ 0) :=
  targetRenderingCompare_total_preorder_Impl ts a b c

end UiCommon.RuntimeUtilsTheorems

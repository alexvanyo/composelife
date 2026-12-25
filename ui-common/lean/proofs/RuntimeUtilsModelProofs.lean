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

namespace UiCommon.RuntimeUtilsTheorems

open UiCommon.Model
open UiCommon.RuntimeUtilsModel

/-! ### `PredictiveBackHandler` Model Proofs -/

theorem predictiveBack_mismatched_id_forces_notRunning_Impl (holderId : String)
    (currentInfoId : Option String) (ts : NavTransitionState)
    (hne : currentInfoId ≠ some holderId) :
    resolvePreCompletedState holderId currentInfoId ts = .notRunning := by
  unfold resolvePreCompletedState
  have hbeq : (currentInfoId == some holderId) = false := beq_false_of_ne hne
  simp [hbeq]

theorem predictiveBack_matched_id_transition_mapping_Impl (holderId : String)
    (ev : NavigationEventSnapshot) :
    resolvePreCompletedState holderId (some holderId) .idle = .notRunning ∧
    resolvePreCompletedState holderId (some holderId) (.inProgress ev) =
      .running ev.touchX ev.touchY ev.progress (edgeOfSwipeEdge ev.swipeEdge) := by
  simp [resolvePreCompletedState]

theorem predictiveBack_completed_sticks_forever_Impl (pre : CompletablePredictiveBackState)
    (s : BackHandlerCallbackState) :
    holderValue true pre = .completed ∧
    holderValue false pre = pre ∧
    (onBackCompleted s).isCompleted = true ∧
    (onBackCompleted s).onBackCalls = s.onBackCalls + 1 ∧
    holderValue (onBackCompleted s).isCompleted pre = .completed := by
  simp [holderValue, onBackCompleted]

theorem predictiveBack_completed_disables_handler_Impl (enabled : Bool)
    (state : CompletablePredictiveBackState) :
    isHandlerBackEnabled enabled .completed = false ∧
    (state.isCompletedState = false → isHandlerBackEnabled enabled state = enabled) := by
  refine ⟨?_, ?_⟩
  · simp [isHandlerBackEnabled, CompletablePredictiveBackState.isCompletedState]
  · intro hnc
    simp [isHandlerBackEnabled, hnc]

theorem predictiveBack_swipeEdge_mapping_Impl (e : UInt32) :
    edgeOfSwipeEdge 0 = .left ∧
    edgeOfSwipeEdge 1 = .right ∧
    (e ≠ 0 → e ≠ 1 → edgeOfSwipeEdge e = .none) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h0 h1
  unfold edgeOfSwipeEdge
  have hb0 : (e == 0) = false := beq_false_of_ne h0
  have hb1 : (e == 1) = false := beq_false_of_ne h1
  simp [hb0, hb1]

/-! ### `AnimatedWindowInsetsPadding` Model Proofs -/

theorem animatedInsets_unplaced_never_launches_Impl (current : Option AnimatableIntState)
    (label : String) (target : UInt32) :
    animateInsetStep current false label target =
      { animatable := { value := target, targetValue := target, label := label }
        launchedTarget := none
        returnedValue := target } ∧
    animateInsetStep none true label target =
      { animatable := { value := target, targetValue := target, label := label }
        launchedTarget := none
        returnedValue := target } := by
  cases current <;> simp [animateInsetStep]

theorem animatedInsets_same_target_never_launches_Impl (cur : AnimatableIntState)
    (label : String) :
    animateInsetStep (some cur) true label cur.targetValue =
      { animatable := cur, launchedTarget := none, returnedValue := cur.value } := by
  simp [animateInsetStep]

theorem animatedInsets_placed_changed_target_launches_Impl (cur : AnimatableIntState)
    (label : String) (target : UInt32) (hne : cur.targetValue ≠ target) :
    animateInsetStep (some cur) true label target =
      { animatable := cur, launchedTarget := some target, returnedValue := cur.value } := by
  have hb : (cur.targetValue != target) = true := by
    simp [bne, beq_false_of_ne hne]
  simp [animateInsetStep, hb]

theorem animatedInsets_excludes_consumed_insets_Impl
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
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### `SealedEnumLayout` Model Proofs -/

private theorem mapPutEntry_length_le {K V : Type} [BEq K] (acc : List (K × V)) (k : K) (v : V) :
    (mapPutEntry acc k v).length ≤ acc.length + 1 := by
  unfold mapPutEntry
  split
  · simp
  · simp

private theorem mapPutEntry_length_existing {K V : Type} [BEq K] (acc : List (K × V)) (k : K) (v : V)
    (hex : acc.any (fun p => p.1 == k) = true) :
    (mapPutEntry acc k v).length = acc.length := by
  simp [mapPutEntry, hex]

private theorem associateByMap_foldl_length_le {K V : Type} [BEq K] :
    ∀ (items acc : List (K × V)),
      (items.foldl (fun a p => mapPutEntry a p.1 p.2) acc).length ≤ acc.length + items.length
  | [], acc => by simp
  | (k, v) :: rest, acc => by
    simp only [List.foldl_cons, List.length_cons]
    have h1 := associateByMap_foldl_length_le rest (mapPutEntry acc k v)
    have h2 := mapPutEntry_length_le acc k v
    omega

theorem sealedEnumBijection_requires_exact_size_and_uniqueness_Impl {K V : Type} [BEq K] [LawfulBEq K]
    (enumCount : Nat) (measurables : List (K × V)) :
    (checkSealedEnumBijection enumCount measurables = true ↔
      measurables.length = enumCount ∧ (associateByMap measurables).length = enumCount) ∧
    (associateByMap measurables).length ≤ measurables.length := by
  refine ⟨?_, ?_⟩
  · simp [checkSealedEnumBijection]
  · simpa [associateByMap] using associateByMap_foldl_length_le measurables []

theorem sealedEnumBijection_rejects_duplicate_key_Impl {K V : Type} [BEq K] [LawfulBEq K]
    (k : K) (v1 v2 : V) (rest : List (K × V)) :
    checkSealedEnumBijection (rest.length + 2) ((k, v1) :: (k, v2) :: rest) = false := by
  have h1 : mapPutEntry ([] : List (K × V)) k v1 = [(k, v1)] := rfl
  have h2 : mapPutEntry [(k, v1)] k v2 = [(k, v2)] := by
    simp [mapPutEntry]
  have hle : (associateByMap ((k, v1) :: (k, v2) :: rest)).length ≤ rest.length + 1 := by
    simp only [associateByMap, List.foldl_cons, h1, h2]
    simpa [Nat.add_comm] using associateByMap_foldl_length_le rest [(k, v2)]
  unfold checkSealedEnumBijection
  have hne : (associateByMap ((k, v1) :: (k, v2) :: rest)).length ≠ rest.length + 2 := by omega
  simp [beq_false_of_ne hne]

/-! ### `AnimatedContent` Helper Model Proofs -/

theorem targetRenderingOrder_provisional_before_current_before_other_Impl {α μ : Type}
    [BEq α] [LawfulBEq α] (c p o : α) (pr : Float32) (m : μ)
    (hcp : c ≠ p) (hoc : o ≠ c) (hop : o ≠ p) :
    let ts : TargetState α μ := .inProgress c p pr m
    targetRenderingPriority ts p = 0 ∧
    targetRenderingPriority ts c = 1 ∧
    targetRenderingPriority ts o = 2 ∧
    defaultTargetRenderingCompare ts p c = -1 ∧
    defaultTargetRenderingCompare ts c o = -1 ∧
    defaultTargetRenderingCompare ts p o = -1 := by
  have hpc : (p == c) = false := beq_false_of_ne hcp.symm
  have hoc' : (o == c) = false := beq_false_of_ne hoc
  have hop' : (o == p) = false := beq_false_of_ne hop
  simp [targetRenderingPriority, defaultTargetRenderingCompare, hpc, hoc', hop']

theorem targetRenderingOrder_single_current_before_other_Impl {α μ : Type}
    [BEq α] [LawfulBEq α] (c o : α) (hoc : o ≠ c) :
    let ts : TargetState α μ := .single c
    targetRenderingPriority ts c = 1 ∧
    targetRenderingPriority ts o = 2 ∧
    defaultTargetRenderingCompare ts c o = -1 ∧
    defaultTargetRenderingCompare ts o c = 1 := by
  have hoc' : (o == c) = false := beq_false_of_ne hoc
  simp [targetRenderingPriority, defaultTargetRenderingCompare, hoc']

theorem targetRenderingCompare_total_preorder_Impl {α μ : Type} [BEq α]
    (ts : TargetState α μ) (a b c : α) :
    defaultTargetRenderingCompare ts a a = 0 ∧
    defaultTargetRenderingCompare ts a b = -(defaultTargetRenderingCompare ts b a) ∧
    (defaultTargetRenderingCompare ts a b ≤ 0 →
      defaultTargetRenderingCompare ts b c ≤ 0 →
      defaultTargetRenderingCompare ts a c ≤ 0) := by
  unfold defaultTargetRenderingCompare
  generalize targetRenderingPriority ts a = pa
  generalize targetRenderingPriority ts b = pb
  generalize targetRenderingPriority ts c = pc
  refine ⟨?_, ?_, ?_⟩
  · simp
  · by_cases h1 : pa < pb
    · have h2 : ¬ pb < pa := by omega
      simp [h1, h2]
    · by_cases h2 : pb < pa
      · simp [h1, h2]
      · simp [h1, h2]
  · intro hab hbc
    have hle1 : pa ≤ pb := by
      by_cases h1 : pa < pb
      · omega
      · by_cases h2 : pb < pa
        · simp [h1, h2] at hab
        · omega
    have hle2 : pb ≤ pc := by
      by_cases h1 : pb < pc
      · omega
      · by_cases h2 : pc < pb
        · simp [h1, h2] at hbc
        · omega
    by_cases h1 : pa < pc
    · simp [h1]
    · have h2 : ¬ pc < pa := by omega
      simp [h1, h2]

end UiCommon.RuntimeUtilsTheorems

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

import models.UpdatableModel

namespace Updatable
open Updatable.Model

private theorem pruneCompleted_filter_idem (ps : List PushEntry) :
    pruneCompleted (pruneCompleted ps) = pruneCompleted ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [pruneCompleted, List.filter] at ih ⊢
    cases h : p.isCompleted <;> simp [h, ih]

private theorem pruneCompleted_append (xs ys : List PushEntry) :
    pruneCompleted (xs ++ ys) = pruneCompleted xs ++ pruneCompleted ys := by
  simp [pruneCompleted, List.filter_append]

private theorem pruneCompleted_nil_of_none_live (ps : List PushEntry)
    (h : ∀ p ∈ ps, p.isCompleted = true) :
    pruneCompleted ps = [] := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    have hp : p.isCompleted = true := h p (by simp)
    have hr : ∀ q ∈ rest, q.isCompleted = true := fun q hq => h q (by simp [hq])
    simp only [pruneCompleted, List.filter, hp, Bool.not_true]
    exact ih hr

theorem powered_without_press_never_launches_Impl :
    let s1 := powerOn {}
    s1.powered = true ∧
    s1.runningJobId = none ∧
    s1.totalBlockLaunches = 0 ∧
    s1.totalBlockCancels = 0 := by
  decide +kernel

theorem press_increments_active_callers_Impl (s : PowerableState) :
    let (pid, s') := pressBegin s
    activePushCount s' = activePushCount s + 1 ∧
    s'.tickPending = true ∧
    s'.nextPushId = pid + 1 := by
  simp only [pressBegin, activePushCount, pruneCompleted_append, pruneCompleted_filter_idem]
  simp [pruneCompleted]

theorem press_then_reconcile_launches_block_Impl (s : PowerableState)
    (hPow : s.powered = true) (hNoJob : s.runningJobId = none) :
    let (_, s1) := pressBegin s
    let s2 := updateStep s1
    s2.runningJobId = some s.nextJobId ∧
    s2.totalBlockLaunches = s.totalBlockLaunches + 1 ∧
    s2.totalBlockCancels = s.totalBlockCancels ∧
    s2.tickPending = false := by
  simp only [pressBegin, updateStep, hPow, ↓reduceIte, reconcile, hNoJob,
    pruneCompleted_append, pruneCompleted_filter_idem]
  simp [pruneCompleted]

theorem concurrent_press_shares_existing_job_Impl (s : PowerableState) (jid : Nat)
    (hPow : s.powered = true) (hJob : s.runningJobId = some jid) :
    let (_, s1) := pressBegin s
    let s2 := updateStep s1
    s2.runningJobId = some jid ∧
    s2.totalBlockLaunches = s.totalBlockLaunches ∧
    s2.totalBlockCancels = s.totalBlockCancels ∧
    activePushCount s2 = activePushCount s + 1 := by
  simp only [pressBegin, updateStep, hPow, ↓reduceIte, reconcile, hJob,
    pruneCompleted_append, pruneCompleted_filter_idem, activePushCount]
  simp [pruneCompleted]

theorem partial_release_keeps_job_running_Impl (s : PowerableState) (jid : Nat)
    (hPow : s.powered = true) (hNoJob : s.runningJobId = none) (hNextJob : s.nextJobId = jid)
    (hNoPushes : pruneCompleted s.activePushes = []) :
    let (p1, s1) := pressBegin s
    let s2 := updateStep s1
    let (p2, s3) := pressBegin s2
    let s4 := updateStep s3
    let s5 := pressCancel s4 p1
    let s6 := updateStep s5
    p1 ≠ p2 ∧
    s2.runningJobId = some jid ∧
    s4.runningJobId = some jid ∧
    s6.runningJobId = some jid ∧
    s6.totalBlockLaunches = s.totalBlockLaunches + 1 ∧
    s6.totalBlockCancels = s.totalBlockCancels ∧
    activePushCount s6 = 1 := by
  simp only [pressBegin, updateStep, reconcile, pressCancel, activePushCount,
    hPow, hNoJob, hNextJob, hNoPushes, ↓reduceIte]
  simp [pruneCompleted]

theorem final_release_cancels_job_Impl (s : PowerableState) (jid : Nat)
    (hPow : s.powered = true) (hJob : s.runningJobId = some jid)
    (hDone : ∀ p ∈ s.activePushes, p.isCompleted = true) :
    let s' := updateStep s
    s'.runningJobId = none ∧
    s'.activePushes = [] ∧
    s'.totalBlockCancels = s.totalBlockCancels + 1 ∧
    s'.totalBlockLaunches = s.totalBlockLaunches := by
  have hnil : pruneCompleted s.activePushes = [] :=
    pruneCompleted_nil_of_none_live s.activePushes hDone
  simp [updateStep, hPow, reconcile, hJob, hnil]

theorem powerOff_cancels_running_job_Impl (s : PowerableState) (jid : Nat)
    (hJob : s.runningJobId = some jid) :
    let s' := powerOff s
    s'.powered = false ∧
    s'.runningJobId = none ∧
    s'.totalBlockCancels = s.totalBlockCancels + 1 := by
  simp [powerOff, hJob]

theorem press_before_powerOn_launches_on_powerOn_Impl :
    let (_, s1) := pressBegin {}
    let s2 := powerOn s1
    s1.runningJobId = none ∧
    s1.totalBlockLaunches = 0 ∧
    s2.powered = true ∧
    s2.runningJobId = some 0 ∧
    s2.totalBlockLaunches = 1 := by
  decide +kernel

theorem powerableInvariant_init_Impl :
    PowerableInvariant {} := by
  simp [PowerableInvariant]

theorem powerableInvariant_pressBegin_Impl (s : PowerableState) (h : PowerableInvariant s) :
    PowerableInvariant (pressBegin s).2 := by
  rcases h with ⟨hPow, hAcc⟩
  exact ⟨hPow, hAcc⟩

theorem powerableInvariant_pressCancel_Impl (s : PowerableState) (pid : Nat) (h : PowerableInvariant s) :
    PowerableInvariant (pressCancel s pid) := by
  rcases h with ⟨hPow, hAcc⟩
  exact ⟨hPow, hAcc⟩

theorem powerableInvariant_powerOn_Impl (s : PowerableState) (h : PowerableInvariant s) :
    PowerableInvariant (powerOn s) := by
  rcases h with ⟨_, hAcc⟩
  unfold PowerableInvariant powerOn reconcile
  by_cases hemp : (pruneCompleted s.activePushes).isEmpty = true
  · cases hjob : s.runningJobId with
    | none => simp [hemp, hjob] at hAcc ⊢; exact hAcc
    | some jid => simp [hemp, hjob] at hAcc ⊢; omega
  · cases hjob : s.runningJobId with
    | none => simp [hemp, hjob] at hAcc ⊢; omega
    | some jid => simp [hemp, hjob] at hAcc ⊢; exact hAcc

theorem powerableInvariant_powerOff_Impl (s : PowerableState) (h : PowerableInvariant s) :
    PowerableInvariant (powerOff s) := by
  rcases h with ⟨_, hAcc⟩
  unfold PowerableInvariant powerOff
  cases hjob : s.runningJobId with
  | none => simp [hjob] at hAcc ⊢; exact hAcc
  | some jid => simp [hjob] at hAcc ⊢; omega

theorem powerableInvariant_updateStep_Impl (s : PowerableState) (h : PowerableInvariant s) :
    PowerableInvariant (updateStep s) := by
  unfold updateStep
  cases hPow : s.powered with
  | false => simpa [hPow] using h
  | true =>
    rcases h with ⟨_, hAcc⟩
    unfold PowerableInvariant reconcile
    by_cases hemp : (pruneCompleted s.activePushes).isEmpty = true
    · cases hjob : s.runningJobId with
      | none => simp [hPow, hemp, hjob] at hAcc ⊢; exact hAcc
      | some jid => simp [hPow, hemp, hjob] at hAcc ⊢; omega
    · cases hjob : s.runningJobId with
      | none => simp [hPow, hemp, hjob] at hAcc ⊢; omega
      | some jid => simp [hPow, hemp, hjob] at hAcc ⊢; exact hAcc

end Updatable

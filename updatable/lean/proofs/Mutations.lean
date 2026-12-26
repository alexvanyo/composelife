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

namespace Updatable.Mutations
open Updatable.Model

/-- Non-vacuity witness: full lifecycle of powering on, two overlapping presses sharing a single
launched `block()` job, releasing the first press while keeping the job running, and releasing
the second press to cancel and clean up the job. -/
theorem powerable_full_lifecycle_nonvacuous :
    let s0 := powerOn {}
    let (p1, s1) := pressBegin s0
    let s2 := updateStep s1
    let (p2, s3) := pressBegin s2
    let s4 := updateStep s3
    let s5 := pressCancel s4 p1
    let s6 := updateStep s5
    let s7 := pressCancel s6 p2
    let s8 := updateStep s7
    s0.runningJobId = none ∧
    s2.runningJobId = some 0 ∧
    s4.runningJobId = some 0 ∧
    s6.runningJobId = some 0 ∧
    s8.runningJobId = none ∧
    s8.totalBlockLaunches = 1 ∧
    s8.totalBlockCancels = 1 ∧
    activePushCount s8 = 0 := by
  decide +kernel

/-- Mutant 1: `reconcile` launching a fresh job even when a job is already running violates
`concurrent_press_shares_existing_job`. -/
def mutantReconcileAlwaysLaunch (s : PowerableState) : PowerableState :=
  let pruned := pruneCompleted s.activePushes
  if pruned.isEmpty then
    reconcile s
  else
    { s with
      activePushes := pruned
      tickPending := false
      runningJobId := some s.nextJobId
      nextJobId := s.nextJobId + 1
      totalBlockLaunches := s.totalBlockLaunches + 1 }

theorem mutantReconcileAlwaysLaunch_violates_shared_job :
    let s0 := powerOn {}
    let (_, s1) := pressBegin s0
    let s2 := updateStep s1
    let (_, s3) := pressBegin s2
    let s4 := mutantReconcileAlwaysLaunch s3
    s4.runningJobId ≠ s2.runningJobId ∧ s4.totalBlockLaunches ≠ s2.totalBlockLaunches := by
  decide +kernel

/-- Mutant 2: `reconcile` forgetting to cancel the job when all pushes complete violates
`final_release_cancels_job`. -/
def mutantReconcileNeverCancel (s : PowerableState) : PowerableState :=
  let pruned := pruneCompleted s.activePushes
  if pruned.isEmpty then
    { s with activePushes := pruned, tickPending := false }
  else
    reconcile s

theorem mutantReconcileNeverCancel_violates_cancel :
    let s0 := powerOn {}
    let (p1, s1) := pressBegin s0
    let s2 := updateStep s1
    let s3 := pressCancel s2 p1
    let s4 := mutantReconcileNeverCancel s3
    s4.runningJobId ≠ none := by
  decide +kernel

/-- Mutant 3: `pressCancel` omitting `push.cancel()` leaves the push active and violates
job cleanup on release. -/
def mutantPressCancelNoOp (s : PowerableState) (_pid : Nat) : PowerableState := s

theorem mutantPressCancelNoOp_violates_release :
    let s0 := powerOn {}
    let (p1, s1) := pressBegin s0
    let s2 := updateStep s1
    let s3 := mutantPressCancelNoOp s2 p1
    let s4 := updateStep s3
    s4.runningJobId ≠ none ∧ activePushCount s4 = 1 := by
  decide +kernel

end Updatable.Mutations

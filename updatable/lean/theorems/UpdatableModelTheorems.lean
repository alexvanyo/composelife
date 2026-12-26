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
import proofs.UpdatableModelProofs

namespace Updatable
open Updatable.Model

theorem powered_without_press_never_launches :
    let s1 := powerOn {}
    s1.powered = true ∧
    s1.runningJobId = none ∧
    s1.totalBlockLaunches = 0 ∧
    s1.totalBlockCancels = 0 :=
  powered_without_press_never_launches_Impl

theorem press_increments_active_callers (s : PowerableState) :
    let (pid, s') := pressBegin s
    activePushCount s' = activePushCount s + 1 ∧
    s'.tickPending = true ∧
    s'.nextPushId = pid + 1 :=
  press_increments_active_callers_Impl s

theorem press_then_reconcile_launches_block (s : PowerableState)
    (hPow : s.powered = true) (hNoJob : s.runningJobId = none) :
    let (_, s1) := pressBegin s
    let s2 := updateStep s1
    s2.runningJobId = some s.nextJobId ∧
    s2.totalBlockLaunches = s.totalBlockLaunches + 1 ∧
    s2.totalBlockCancels = s.totalBlockCancels ∧
    s2.tickPending = false :=
  press_then_reconcile_launches_block_Impl s hPow hNoJob

theorem concurrent_press_shares_existing_job (s : PowerableState) (jid : Nat)
    (hPow : s.powered = true) (hJob : s.runningJobId = some jid) :
    let (_, s1) := pressBegin s
    let s2 := updateStep s1
    s2.runningJobId = some jid ∧
    s2.totalBlockLaunches = s.totalBlockLaunches ∧
    s2.totalBlockCancels = s.totalBlockCancels ∧
    activePushCount s2 = activePushCount s + 1 :=
  concurrent_press_shares_existing_job_Impl s jid hPow hJob

theorem partial_release_keeps_job_running (s : PowerableState) (jid : Nat)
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
    activePushCount s6 = 1 :=
  partial_release_keeps_job_running_Impl s jid hPow hNoJob hNextJob hNoPushes

theorem final_release_cancels_job (s : PowerableState) (jid : Nat)
    (hPow : s.powered = true) (hJob : s.runningJobId = some jid)
    (hDone : ∀ p ∈ s.activePushes, p.isCompleted = true) :
    let s' := updateStep s
    s'.runningJobId = none ∧
    s'.activePushes = [] ∧
    s'.totalBlockCancels = s.totalBlockCancels + 1 ∧
    s'.totalBlockLaunches = s.totalBlockLaunches :=
  final_release_cancels_job_Impl s jid hPow hJob hDone

theorem powerOff_cancels_running_job (s : PowerableState) (jid : Nat)
    (hJob : s.runningJobId = some jid) :
    let s' := powerOff s
    s'.powered = false ∧
    s'.runningJobId = none ∧
    s'.totalBlockCancels = s.totalBlockCancels + 1 :=
  powerOff_cancels_running_job_Impl s jid hJob

theorem press_before_powerOn_launches_on_powerOn :
    let (_, s1) := pressBegin {}
    let s2 := powerOn s1
    s1.runningJobId = none ∧
    s1.totalBlockLaunches = 0 ∧
    s2.powered = true ∧
    s2.runningJobId = some 0 ∧
    s2.totalBlockLaunches = 1 :=
  press_before_powerOn_launches_on_powerOn_Impl

theorem powerableInvariant_init :
    PowerableInvariant {} :=
  powerableInvariant_init_Impl

theorem powerableInvariant_pressBegin (s : PowerableState) (h : PowerableInvariant s) :
    PowerableInvariant (pressBegin s).2 :=
  powerableInvariant_pressBegin_Impl s h

theorem powerableInvariant_pressCancel (s : PowerableState) (pid : Nat) (h : PowerableInvariant s) :
    PowerableInvariant (pressCancel s pid) :=
  powerableInvariant_pressCancel_Impl s pid h

theorem powerableInvariant_powerOn (s : PowerableState) (h : PowerableInvariant s) :
    PowerableInvariant (powerOn s) :=
  powerableInvariant_powerOn_Impl s h

theorem powerableInvariant_powerOff (s : PowerableState) (h : PowerableInvariant s) :
    PowerableInvariant (powerOff s) :=
  powerableInvariant_powerOff_Impl s h

theorem powerableInvariant_updateStep (s : PowerableState) (h : PowerableInvariant s) :
    PowerableInvariant (updateStep s) :=
  powerableInvariant_updateStep_Impl s h

end Updatable

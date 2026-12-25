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

import proofs.KotlinJvmEquiv.LabeledSwitchUi

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.LabeledSwitchUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

def lsRunLifecycle (checked enabled : Bool) :
    Option (LabeledSwitchVal × List UiNode × LabeledSwitchVal × Bool × List UiNode ×
      LabeledSwitchVal × Bool × List UiNode × LabeledSwitchVal × Nat) :=
  match Jvm.runJvmResFast labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog 0
      LabeledSwitchKt_LabeledSwitch_prog (lsInitState "Setting Label" checked enabled) with
  | none => none
  | some (r1, st1) =>
    match Jvm.runJvmResFast labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog 0
        LabeledSwitchKt_LabeledSwitch_prog
        (lsInitState "Setting Label" checked enabled (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => none
    | some (r2, st2) =>
      match Jvm.runJvmResFast labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog 0
          LabeledSwitchKt_LabeledSwitch_prog
          (lsInitState "Setting Label" (!checked) enabled (beginRecomposeHeap st2.heap) st2.jvmHeap) with
      | none => none
      | some (r3, st3) =>
        match recomposeComposeUi labeledSwitchHooks lsRestartProg 30 st3 with
        | none => none
        | some (r4, st4) =>
          some (r1, st1.heap.rootNodes, r2, st2.heap.skipped, st2.heap.rootNodes, r3, st3.heap.skipped,
            st3.heap.rootNodes, r4, st4.heap.recomposeCalls)

theorem lsRunLifecycle_false (enabled : Bool) :
    lsRunLifecycle false enabled =
      some (.unit, labeledSwitchUi "Setting Label" false enabled "onCheckedChange" lsLam10Sig,
        .unit, true, [],
        .unit, false, labeledSwitchUi "Setting Label" true enabled "onCheckedChange" lsLam10Sig,
        .ext .unitObj, 1) := by
  cases enabled <;> rfl

end UiMobile.KotlinJvmVerification

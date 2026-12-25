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

import proofs.KotlinJvmEquiv.LabeledSwitchLifecycleFalseUi

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.LabeledSwitchUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

theorem lsRunLifecycle_true (enabled : Bool) :
    lsRunLifecycle true enabled =
      some (.unit, labeledSwitchUi "Setting Label" true enabled "onCheckedChange" lsLam10Sig,
        .unit, true, [],
        .unit, false, labeledSwitchUi "Setting Label" false enabled "onCheckedChange" lsLam10Sig,
        .ext .unitObj, 1) := by
  cases enabled <;> rfl

end UiMobile.KotlinJvmVerification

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

import ComposeJvmSemantics

namespace UiMobile.LabeledSwitchUiModel
open ComposeJvm

/-- Pure UI-tree specification of `LabeledSwitch`:
    a `Row` carrying `toggleable(checked, enabled, Role.Switch, onCheckedChange)` and
    `clearAndSetSemantics(semTarget)`, containing `Text(label, weight=1f)` and
    `Switch(checked, enabled, some onCheckedChange)`. -/
def labeledSwitchUi (label : String) (checked enabled : Bool)
    (onCheckedChange semTarget : String) : List UiNode :=
  [ .layout "Row"
      [ .toggleable checked enabled (some "Switch") onCheckedChange,
        .clearAndSetSemantics semTarget ]
      [ .text label [.weight (Float32.ofBits 0x3f800000).toBits],
        .switch checked enabled (some onCheckedChange) [] ] ]

end UiMobile.LabeledSwitchUiModel

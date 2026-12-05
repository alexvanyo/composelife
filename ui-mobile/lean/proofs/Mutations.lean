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

import theorems.LabeledSwitchUiModelTheorems

namespace UiMobile.Mutations
open UiMobile.LabeledSwitchUiModel
open ComposeJvm

/-- Mutant that flips the inner `Switch`'s `checked` state relative to the `Row`'s `toggleable`. -/
def buggyLabeledSwitchUi (label : String) (checked enabled : Bool) (cb sem : String) : List UiNode :=
  [ .layout "Row"
      [.toggleable checked enabled (some "Switch") cb, .clearAndSetSemantics sem]
      [.text label [], .switch (!checked) enabled (some cb) []] ]

theorem mutant_breaks_row_switch_sync :
    UiNode.existsNode
      (fun
        | .layout "Row" mods cs =>
          mods.contains (.toggleable true true (some "Switch") "cb") &&
          cs.any (fun | .switch c e (some cb') _ => c == true && e == true && cb' == "cb" | _ => false)
        | _ => false)
      (buggyLabeledSwitchUi "Enable" true true "cb" "sem") = false := by
  decide +kernel

end UiMobile.Mutations

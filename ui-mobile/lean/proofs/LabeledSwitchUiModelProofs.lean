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

import models.LabeledSwitchUiModel

namespace UiMobile.LabeledSwitchUiModel
open ComposeJvm

theorem labeledSwitch_row_and_switch_synced_Impl (label : String) (checked enabled : Bool)
    (cb sem : String) :
    UiNode.existsNode
      (fun
        | .layout "Row" mods cs =>
          mods.contains (.toggleable checked enabled (some "Switch") cb) &&
          cs.any (fun | .switch c e (some cb') _ => c == checked && e == enabled && cb' == cb | _ => false)
        | _ => false)
      (labeledSwitchUi label checked enabled cb sem) = true := by
  cases checked <;> cases enabled <;> simp [labeledSwitchUi, UiNode.existsNode, UiNode.allNodes, UiNode.allNodesList, UiNode.allNodesOne]

theorem labeledSwitch_has_label_text_Impl (label : String) (checked enabled : Bool)
    (cb sem : String) :
    UiNode.hasText label (labeledSwitchUi label checked enabled cb sem) = true := by
  simp [labeledSwitchUi, UiNode.hasText, UiNode.existsNode, UiNode.allNodes, UiNode.allNodesList, UiNode.allNodesOne]

end UiMobile.LabeledSwitchUiModel

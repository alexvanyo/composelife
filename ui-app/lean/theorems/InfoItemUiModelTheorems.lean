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

import proofs.InfoItemUiModelProofs

namespace UiApp.InfoItemUiModel
open ComposeJvm

theorem infoItemTrailing_checkbox_iff_editing (targetIsEditing isChecked : Bool) :
    UiNode.existsNode (fun | .checkbox c none _ => c == isChecked | _ => false)
      (infoItemTrailingUi targetIsEditing isChecked) = targetIsEditing ∧
    UiNode.existsNode (fun | .spacer _ => true | _ => false)
      (infoItemTrailingUi targetIsEditing isChecked) = !targetIsEditing :=
  infoItemTrailing_checkbox_iff_editing_Impl targetIsEditing isChecked

theorem infoItemBox_toggleable_iff_editing (isEditing isChecked : Bool) (label : String) :
    UiNode.existsNode
      (fun
        | .layout "Box" mods _ =>
          mods.any (fun | .triStateToggleable st true (some "Checkbox") _ => st == (if isChecked then "On" else "Off") | _ => false)
        | _ => false)
      (infoItemBoxUi isEditing isChecked label) = isEditing :=
  infoItemBox_toggleable_iff_editing_Impl isEditing isChecked label

theorem infoItemBox_always_merges_semantics (isEditing isChecked : Bool) (label : String) :
    UiNode.existsNode
      (fun | .layout "Box" mods _ => mods.contains (.semantics true) | _ => false)
      (infoItemBoxUi isEditing isChecked label) = true :=
  infoItemBox_always_merges_semantics_Impl isEditing isChecked label

theorem infoItem_visible_iff_editing_or_checked (isEditing isChecked : Bool) (label : String) :
    UiNode.existsNode
      (fun | .animatedVisibility v _ _ => v == (isEditing || isChecked) | _ => false)
      (infoItemUi isEditing isChecked label) = true :=
  infoItem_visible_iff_editing_or_checked_Impl isEditing isChecked label

end UiApp.InfoItemUiModel

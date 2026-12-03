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

import models.ActionCardNavigationBarUiModel

namespace UiApp.ActionCardNavigationBarUiModel
open ComposeJvm

theorem actionCardNavBar_exactly_one_selected_Impl (tab : ActionCardTab) (isElevated : Bool) :
    UiNode.countNodes (fun | .navigationBarItem true _ _ _ _ => true | _ => false)
      (actionCardNavBarUi tab isElevated) = 1 := by
  cases tab <;> cases isElevated <;> rfl

theorem actionCardNavBar_all_accessible_Impl (tab : ActionCardTab) (isElevated : Bool) :
    UiNode.allInteractiveNodesAccessible (actionCardNavBarUi tab isElevated) = true := by
  cases tab <;> cases isElevated <;> rfl

theorem actionCardNavBar_filled_icon_iff_selected_Impl (tab : ActionCardTab) (isElevated : Bool) :
    UiNode.hasIconWithDesc "Icons.Filled.Speed" "" (actionCardNavBarUi tab isElevated) = (tab == .speed) ∧
    UiNode.hasIconWithDesc "Icons.Filled.Edit" "" (actionCardNavBarUi tab isElevated) = (tab == .edit) ∧
    UiNode.hasIconWithDesc "Icons.Filled.Settings" "" (actionCardNavBarUi tab isElevated) = (tab == .settings) := by
  cases tab <;> cases isElevated <;> exact ⟨rfl, rfl, rfl⟩

theorem actionCardNavBar_container_color_Impl (tab : ActionCardTab) (isElevated : Bool) :
    UiNode.existsNode
      (fun | .navigationBar c _ _ => c == (if isElevated then 0xFF20202000000000 else 0xFF10101000000000) | _ => false)
      (actionCardNavBarUi tab isElevated) = true := by
  cases tab <;> cases isElevated <;> rfl

end UiApp.ActionCardNavigationBarUiModel

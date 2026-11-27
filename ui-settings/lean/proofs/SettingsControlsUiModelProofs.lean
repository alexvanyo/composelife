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

import models.SettingsControlsUiModel

namespace UiSettings.SettingsControlsUiModel
open ComposeJvm

theorem algorithmOptionName_injective_Impl (a b : AlgorithmChoice)
    (h : a.optionName = b.optionName) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem darkThemeOptionName_injective_Impl (a b : DarkThemeChoice)
    (h : a.optionName = b.optionName) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem algorithmImplementationUi_has_current_value_Impl (choice : AlgorithmChoice) :
    UiNode.existsNode
      (fun
        | .custom "TextFieldDropdown" props _ _ =>
          props.contains ("label", "AlgorithmImplementation") &&
          props.contains ("currentValue", choice.optionName)
        | _ => false)
      (algorithmImplementationUiTree choice) = true := by
  cases choice <;> rfl

theorem darkThemeConfigUi_has_current_value_Impl (choice : DarkThemeChoice) :
    UiNode.existsNode
      (fun
        | .custom "TextFieldDropdown" props _ _ =>
          props.contains ("label", "DarkThemeConfig") &&
          props.contains ("currentValue", choice.optionName)
        | _ => false)
      (darkThemeConfigUiTree choice) = true := by
  cases choice <;> rfl

theorem enableClipboardWatchingUi_checked_iff_Impl (enabled : Bool) :
    UiNode.existsNode
      (fun
        | .custom "LabeledSwitch" props _ _ =>
          props.contains ("label", "EnableClipboardWatching") &&
          props.contains ("checked", if enabled then "true" else "false")
        | _ => false)
      (enableClipboardWatchingUiTree enabled) = true := by
  cases enabled <;> rfl

end UiSettings.SettingsControlsUiModel

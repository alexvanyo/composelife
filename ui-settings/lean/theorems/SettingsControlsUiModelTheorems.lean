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
import proofs.SettingsControlsUiModelProofs

namespace UiSettings.SettingsControlsUiModel
open ComposeJvm

theorem algorithmOptionName_injective (a b : AlgorithmChoice)
    (h : a.optionName = b.optionName) : a = b :=
  algorithmOptionName_injective_Impl a b h

theorem darkThemeOptionName_injective (a b : DarkThemeChoice)
    (h : a.optionName = b.optionName) : a = b :=
  darkThemeOptionName_injective_Impl a b h

theorem algorithmImplementationUi_has_current_value (choice : AlgorithmChoice) :
    UiNode.existsNode
      (fun
        | .custom "TextFieldDropdown" props _ _ =>
          props.contains ("label", "AlgorithmImplementation") &&
          props.contains ("currentValue", choice.optionName)
        | _ => false)
      (algorithmImplementationUiTree choice) = true :=
  algorithmImplementationUi_has_current_value_Impl choice

theorem darkThemeConfigUi_has_current_value (choice : DarkThemeChoice) :
    UiNode.existsNode
      (fun
        | .custom "TextFieldDropdown" props _ _ =>
          props.contains ("label", "DarkThemeConfig") &&
          props.contains ("currentValue", choice.optionName)
        | _ => false)
      (darkThemeConfigUiTree choice) = true :=
  darkThemeConfigUi_has_current_value_Impl choice

theorem enableClipboardWatchingUi_checked_iff (enabled : Bool) :
    UiNode.existsNode
      (fun
        | .custom "LabeledSwitch" props _ _ =>
          props.contains ("label", "EnableClipboardWatching") &&
          props.contains ("checked", if enabled then "true" else "false")
        | _ => false)
      (enableClipboardWatchingUiTree enabled) = true :=
  enableClipboardWatchingUi_checked_iff_Impl enabled

end UiSettings.SettingsControlsUiModel

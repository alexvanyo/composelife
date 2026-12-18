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

import models.ControlsUiModel

namespace UiMobile.ControlsUiModel
open ComposeJvm

/-! ### `TextFieldDropdown` Master Theorem Proofs -/

theorem textFieldDropdown_initial_closed_Impl :
    textFieldDropdownInitialState.isShowingDropdownMenu = false ∧
    textFieldDropdownInitialState.selectedHistory = [] :=
  ⟨rfl, rfl⟩

theorem textFieldDropdown_trailingIcon_bijection_Impl (isShowing : Bool) :
    (textFieldDropdownTrailingIcon isShowing = "Icons.Filled.ArrowDropUp" ↔ isShowing = true) ∧
    (textFieldDropdownTrailingIcon isShowing = "Icons.Filled.ArrowDropDown" ↔ isShowing = false) := by
  cases isShowing <;> simp [textFieldDropdownTrailingIcon]

theorem textFieldDropdown_click_opens_Impl (s : TextFieldDropdownState) :
    (textFieldDropdownClick s).isShowingDropdownMenu = true ∧
    (textFieldDropdownClick s).selectedHistory = s.selectedHistory :=
  ⟨rfl, rfl⟩

theorem textFieldDropdown_dismiss_closes_Impl (s : TextFieldDropdownState) :
    (textFieldDropdownDismiss s).isShowingDropdownMenu = false ∧
    (textFieldDropdownDismiss s).selectedHistory = s.selectedHistory :=
  ⟨rfl, rfl⟩

theorem textFieldDropdown_select_sets_value_and_closes_Impl
    (s : TextFieldDropdownState) (v : DropdownOptionModel) :
    (textFieldDropdownSelect s v).isShowingDropdownMenu = false ∧
    (textFieldDropdownSelect s v).selectedHistory = s.selectedHistory ++ [v] :=
  ⟨rfl, rfl⟩

theorem textFieldDropdown_menu_item_count_Impl
    (allValues : List DropdownOptionModel) (onClickSig : String) :
    (textFieldDropdownMenuContentUi allValues onClickSig).length = allValues.length := by
  simp [textFieldDropdownMenuContentUi]

theorem textFieldDropdown_ui_has_menu_and_trailing_icon_Impl
    (mods : List ModAttr) (label : String) (currentValue : DropdownOptionModel)
    (allValues : List DropdownOptionModel) (isShowing : Bool)
    (openClickSig dismissSig itemClickSig : String) :
    UiNode.existsNode
      (fun
        | .icon vec none [] => vec == textFieldDropdownTrailingIcon isShowing
        | _ => false)
      (textFieldDropdownUi mods label currentValue allValues isShowing openClickSig dismissSig itemClickSig) = true ∧
    UiNode.existsNode
      (fun
        | .custom "DropdownMenu" props [] cs =>
          props.contains ("expanded", if isShowing then "true" else "false") &&
          props.contains ("onDismissRequest", dismissSig) &&
          cs.length == allValues.length
        | _ => false)
      (textFieldDropdownUi mods label currentValue allValues isShowing openClickSig dismissSig itemClickSig) = true := by
  simp [textFieldDropdownUi, textFieldDropdownContainerUi, textFieldDropdownMenuContentUi,
    UiNode.existsNode, UiNode.allNodes, UiNode.allNodesList, UiNode.allNodesOne]

/-! ### `EditableSliderState` & `EditableSlider` Master Theorem Proofs -/

theorem editableSliderState_isError_iff_parse_none_Impl {T : Type}
    (s : EditableSliderStateModel T) :
    s.isError = true ↔ s.parseValue s.transientText = none := by
  unfold EditableSliderStateModel.isError EditableSliderStateModel.transientValue
  cases s.parseValue s.transientText <;> simp

theorem editableSliderState_isError_iff_textToValue_none_Impl {T : Type}
    (s : EditableSliderStateModel T) :
    s.isError = true ↔ s.textToValue s.transientText = none := by
  unfold EditableSliderStateModel.isError EditableSliderStateModel.transientValue
    EditableSliderStateModel.parseValue
  cases s.textToValue s.transientText <;> simp

theorem editableSliderState_currentValue_fallback_on_error_Impl {T : Type}
    (s : EditableSliderStateModel T) (hErr : s.isError = true) :
    s.currentValue = s.persistedSessionValue.value := by
  have hNone : s.transientValue = none := by
    unfold EditableSliderStateModel.isError at hErr
    cases h : s.transientValue with
    | none => rfl
    | some _ => simp [h] at hErr
  simp [EditableSliderStateModel.currentValue, hNone]

theorem editableSliderState_currentValue_uses_coerced_transient_Impl {T : Type}
    (s : EditableSliderStateModel T) (parsed : T)
    (hParsed : s.textToValue s.transientText = some parsed) :
    s.currentValue = s.coerceInRange parsed := by
  simp [EditableSliderStateModel.currentValue, EditableSliderStateModel.transientValue,
    EditableSliderStateModel.parseValue, hParsed]

theorem editableSliderState_first_focus_never_commits_Impl {T : Type}
    (s : EditableSliderStateModel T) (isFocused : Bool)
    (hFirst : s.isFirstFocusedChanged = true) :
    let s' := s.onTextFieldFocusChanged isFocused
    s'.commits = s.commits ∧
    s'.finishedCount = s.finishedCount ∧
    s'.isFirstFocusedChanged = false := by
  simp [EditableSliderStateModel.onTextFieldFocusChanged, hFirst]

theorem editableSliderState_focused_never_commits_Impl {T : Type}
    (s : EditableSliderStateModel T) :
    let s' := s.onTextFieldFocusChanged true
    s'.commits = s.commits ∧
    s'.finishedCount = s.finishedCount ∧
    s'.isFirstFocusedChanged = false := by
  simp [EditableSliderStateModel.onTextFieldFocusChanged]

theorem editableSliderState_blur_after_first_focus_commits_and_finishes_Impl {T : Type}
    (s : EditableSliderStateModel T) (hNotFirst : s.isFirstFocusedChanged = false) :
    let s' := s.onTextFieldFocusChanged false
    s'.commits = s.commits ++
      [{ expected := s.persistedSessionValue
         newValue := { sessionId := s.nextUuid, valueId := s.nextUuid + 1, value := s.currentValue } }] ∧
    s'.finishedCount = (if s.hasOnValueChangeFinished then s.finishedCount + 1 else s.finishedCount) ∧
    s'.isFirstFocusedChanged = false ∧
    s'.nextUuid = s.nextUuid + 2 := by
  simp [EditableSliderStateModel.onTextFieldFocusChanged, hNotFirst]

theorem editableSliderState_slider_change_commits_fresh_session_Impl {T : Type}
    (s : EditableSliderStateModel T) (v : T) :
    let s' := s.onSliderValueChange v
    s'.commits = s.commits ++
      [{ expected := s.persistedSessionValue
         newValue := { sessionId := s.nextUuid, valueId := s.nextUuid + 1, value := v } }] ∧
    s'.nextUuid = s.nextUuid + 2 ∧
    s'.isFirstFocusedChanged = s.isFirstFocusedChanged :=
  ⟨rfl, rfl, rfl⟩

theorem editableSlider_ui_has_textField_in_labelSlot_Impl
    (sliderLabel valueStr valueRangeStr onValueChangeTarget : String)
    (mods : List ModAttr) (sliderFrId textFieldFrId : Nat)
    (enabled : Bool) (steps : UInt32) (hasOnFinished : Bool) (colorsTag : String)
    (textFieldText labelText placeholderText inputTransTag onFocusTarget onKeyTarget : String)
    (isError : Bool) (prefixNodes suffixNodes supportingNodes overlayNodes : List UiNode) :
    let tfNodes := editableSliderTextFieldUi textFieldText labelText placeholderText isError
      inputTransTag onFocusTarget onKeyTarget textFieldFrId prefixNodes suffixNodes supportingNodes
    let ui := editableSliderUi sliderLabel valueStr valueRangeStr onValueChangeTarget
      mods sliderFrId enabled steps hasOnFinished colorsTag tfNodes overlayNodes
    UiNode.existsNode
      (fun
        | .custom "TextField" props tfMods _ =>
          props.contains ("isError", if isError then "true" else "false") &&
          props.contains ("imeAction", "Done") &&
          props.contains ("lineLimits", "SingleLine") &&
          tfMods.contains (.custom "onFocusChanged" [onFocusTarget])
        | _ => false)
      ui = true := by
  simp [editableSliderUi, editableSliderTextFieldUi,
    UiNode.existsNode, UiNode.allNodes, UiNode.allNodesList, UiNode.allNodesOne]

end UiMobile.ControlsUiModel

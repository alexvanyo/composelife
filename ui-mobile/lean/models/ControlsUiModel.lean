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

namespace UiMobile.ControlsUiModel
open ComposeJvm

/-! ### `TextFieldDropdown` Pure Models -/

/-- Pure specification of a `DropdownOption` item (`displayText` and optional `leadingIcon`). -/
structure DropdownOptionModel where
  displayText : String
  leadingIconTag : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- Pure state machine for `TextFieldDropdown`'s remembered `isShowingDropdownMenu` flag
    and recorded `setValue` selections. -/
structure TextFieldDropdownState where
  isShowingDropdownMenu : Bool := false
  selectedHistory : List DropdownOptionModel := []
  deriving DecidableEq, Repr, Inhabited

/-- Initial `TextFieldDropdown` state: menu closed (`isShowingDropdownMenu = false`), no selections yet. -/
def textFieldDropdownInitialState : TextFieldDropdownState :=
  { isShowingDropdownMenu := false, selectedHistory := [] }

/-- Clicking the `TextFieldDropdown` `Box` opens the dropdown menu (`isShowingDropdownMenu := true`). -/
def textFieldDropdownClick (s : TextFieldDropdownState) : TextFieldDropdownState :=
  { s with isShowingDropdownMenu := true }

/-- Dismissing the `DropdownMenu` closes it without invoking `setValue`. -/
def textFieldDropdownDismiss (s : TextFieldDropdownState) : TextFieldDropdownState :=
  { s with isShowingDropdownMenu := false }

/-- Selecting an option calls `setValue(value)` and closes the dropdown menu (`isShowingDropdownMenu := false`). -/
def textFieldDropdownSelect (s : TextFieldDropdownState) (value : DropdownOptionModel) :
    TextFieldDropdownState :=
  { isShowingDropdownMenu := false
    selectedHistory := s.selectedHistory ++ [value] }

/-- Trailing icon vector chosen by `TextFieldDropdown`: `ArrowDropUp` when open, `ArrowDropDown` when closed. -/
def textFieldDropdownTrailingIcon (isShowingDropdownMenu : Bool) : String :=
  if isShowingDropdownMenu then "Icons.Filled.ArrowDropUp" else "Icons.Filled.ArrowDropDown"

/-- Pure UI node for a single `DropdownMenuItem` in `TextFieldDropdown`. -/
def textFieldDropdownItemUi (opt : DropdownOptionModel) (onClickSig : String) : UiNode :=
  .custom "DropdownMenuItem"
    [ ("onClick", onClickSig),
      ("hasLeadingIcon", if opt.leadingIconTag.isSome then "true" else "false") ]
    []
    [ .text opt.displayText [] ]

/-- Pure UI fan-out over `allValues` inside `DropdownMenu`. -/
def textFieldDropdownMenuContentUi
    (allValues : List DropdownOptionModel) (onClickSig : String) : List UiNode :=
  allValues.map fun v => textFieldDropdownItemUi v onClickSig

/-- Pure UI tree for `TextFieldDropdown`'s `container` slot (`Box` containing
    `OutlinedTextFieldDefaults.Container` and `DropdownMenu`). -/
def textFieldDropdownContainerUi
    (expanded : Bool) (onDismissSig onClickSig : String)
    (allValues : List DropdownOptionModel) : List UiNode :=
  [ .layout "Box" []
      [ .custom "OutlinedTextFieldDefaults.Container"
          [("enabled", "true"), ("isError", "false")] [] [],
        .custom "DropdownMenu"
          [ ("expanded", if expanded then "true" else "false"),
            ("onDismissRequest", onDismissSig) ]
          []
          (textFieldDropdownMenuContentUi allValues onClickSig) ] ]

/-- Pure UI tree for `TextFieldDropdown`: clickable top-padded (`8.dp`) `Box` hosting
    `OutlinedTextFieldDefaults.decorator(...).Decoration { Text(displayText, Modifier.fillMaxWidth()) }`. -/
def textFieldDropdownUi
    (mods : List ModAttr) (label : String) (currentValue : DropdownOptionModel)
    (allValues : List DropdownOptionModel) (isShowingDropdownMenu : Bool)
    (openClickSig dismissSig itemClickSig : String) : List UiNode :=
  [ .layout "Box"
      (mods ++
        [ .custom "paddingTopDp" [Nat.repr (Jvm.i32ToFloat32 8).toBits.toNat],
          .clickable true none openClickSig ])
      [ .custom "OutlinedTextFieldDefaults.Decoration"
          [ ("text", currentValue.displayText),
            ("enabled", "true"),
            ("lineLimits", "SingleLine"),
            ("hasLeadingIcon", if currentValue.leadingIconTag.isSome then "true" else "false") ]
          []
          [ .custom "Label" [] [] [.text label []],
            .custom "TrailingIcon" [] []
              [.icon (textFieldDropdownTrailingIcon isShowingDropdownMenu) none []],
            .custom "Container" [] []
              (textFieldDropdownContainerUi isShowingDropdownMenu dismissSig itemClickSig allValues),
            .custom "InnerTextField" [] []
              [.text currentValue.displayText [.fillMaxWidth none]] ] ] ]

/-! ### `EditableSliderState` & `EditableSlider` Pure Models -/

/-- Pure specification of `SessionValue<T>` carrying `(sessionId, valueId, value)`. -/
structure SessionValueModel (T : Type) where
  sessionId : Nat
  valueId : Nat
  value : T
  deriving DecidableEq, Repr, Inhabited

/-- Recorded `(expected, newValue)` invocation of `onSessionValueChange`. -/
structure SessionValueCommit (T : Type) where
  expected : SessionValueModel T
  newValue : SessionValueModel T
  deriving DecidableEq, Repr, Inhabited

/-- Pure state machine for `EditableSliderState<T>` created inside `rememberEditableSliderState`. -/
structure EditableSliderStateModel (T : Type) where
  textToValue : String → Option T
  coerceInRange : T → T
  transientText : String
  persistedSessionValue : SessionValueModel T
  nonTransientValueText : String
  isFirstFocusedChanged : Bool := true
  nextUuid : Nat := 1
  commits : List (SessionValueCommit T) := []
  finishedCount : Nat := 0
  hasOnValueChangeFinished : Bool := true

/-- `parseValue(text) = textToValue(text)?.coerceIn(valueRange)`. -/
def EditableSliderStateModel.parseValue {T : Type}
    (s : EditableSliderStateModel T) (text : String) : Option T :=
  (s.textToValue text).map s.coerceInRange

/-- `transientValue = parseValue(transientTextFieldState.text.toString())`. -/
def EditableSliderStateModel.transientValue {T : Type}
    (s : EditableSliderStateModel T) : Option T :=
  s.parseValue s.transientText

/-- `currentValue = transientValue ?: textFieldSessionValueHolder.sessionValue.value`. -/
def EditableSliderStateModel.currentValue {T : Type}
    (s : EditableSliderStateModel T) : T :=
  s.transientValue.getD s.persistedSessionValue.value

/-- `isError = (transientValue == null)`. -/
def EditableSliderStateModel.isError {T : Type}
    (s : EditableSliderStateModel T) : Bool :=
  s.transientValue.isNone

/-- `placeholderText = nonTransientValueText`. -/
def EditableSliderStateModel.placeholderText {T : Type}
    (s : EditableSliderStateModel T) : String :=
  s.nonTransientValueText

/-- `onSliderValueChange(value)` commits `(persistedSessionValue, SessionValue(fresh, fresh, value))`. -/
def EditableSliderStateModel.onSliderValueChange {T : Type}
    (s : EditableSliderStateModel T) (v : T) : EditableSliderStateModel T :=
  let sid := s.nextUuid
  let vid := s.nextUuid + 1
  let commit : SessionValueCommit T :=
    { expected := s.persistedSessionValue
      newValue := { sessionId := sid, valueId := vid, value := v } }
  { s with
    nextUuid := s.nextUuid + 2
    commits := s.commits ++ [commit] }

/-- `onTextFieldFocusChanged(focusState)`:
    - Suppresses commit on the very first focus event (`isFirstFocusedChanged = true`).
    - When `!isFirstFocusedChanged && !isFocused`, commits
      `(persistedSessionValue, SessionValue(fresh, fresh, currentValue))` and invokes
      `onValueChangeFinished` if present.
    - Always sets `isFirstFocusedChanged := false`. -/
def EditableSliderStateModel.onTextFieldFocusChanged {T : Type}
    (s : EditableSliderStateModel T) (isFocused : Bool) : EditableSliderStateModel T :=
  if !s.isFirstFocusedChanged && !isFocused then
    let sid := s.nextUuid
    let vid := s.nextUuid + 1
    let commit : SessionValueCommit T :=
      { expected := s.persistedSessionValue
        newValue := { sessionId := sid, valueId := vid, value := s.currentValue } }
    { s with
      isFirstFocusedChanged := false
      nextUuid := s.nextUuid + 2
      commits := s.commits ++ [commit]
      finishedCount := if s.hasOnValueChangeFinished then s.finishedCount + 1 else s.finishedCount }
  else
    { s with isFirstFocusedChanged := false }

/-- Pure UI tree for `EditableSlider`'s `labelSlot` (`TextField` with `fillMaxWidth`,
    `focusRequester`, `onFocusChanged`, `label`, `placeholder`, `isError`, `ImeAction.Done`,
    `inputTransformation`, `onKeyboardAction`, and `SingleLine`). -/
def editableSliderTextFieldUi
    (textFieldText labelText placeholderText : String)
    (isError : Bool) (inputTransformationTag : String)
    (onFocusChangedTarget onKeyboardActionTarget : String)
    (textFieldFocusRequesterId : Nat)
    (prefixNodes suffixNodes supportingTextNodes : List UiNode) : List UiNode :=
  [ .custom "TextField"
      [ ("text", textFieldText),
        ("isError", if isError then "true" else "false"),
        ("imeAction", "Done"),
        ("inputTransformation", inputTransformationTag),
        ("onKeyboardAction", onKeyboardActionTarget),
        ("lineLimits", "SingleLine") ]
      [ .fillMaxWidth none,
        .custom "focusRequester" [Nat.repr textFieldFocusRequesterId],
        .custom "onFocusChanged" [onFocusChangedTarget] ]
      [ .custom "Label" [] [] [.text labelText []],
        .custom "Placeholder" [] [] [.text placeholderText []],
        .custom "Prefix" [] [] prefixNodes,
        .custom "Suffix" [] [] suffixNodes,
        .custom "SupportingText" [] [] supportingTextNodes ] ]

/-- Pure UI tree for `EditableSlider` (`LabeledSlider` with `focusRequester` + `focusable`,
    `TextField` in `labelSlot`, and `sliderOverlay`). -/
def editableSliderUi
    (sliderLabel valueStr valueRangeStr : String)
    (onValueChangeTarget : String)
    (mods : List ModAttr) (sliderFocusRequesterId : Nat)
    (enabled : Bool) (steps : UInt32) (hasOnFinished : Bool) (colorsTag : String)
    (labelSlotNodes overlayNodes : List UiNode) : List UiNode :=
  [ .custom "LabeledSlider"
      [ ("label", sliderLabel),
        ("value", valueStr),
        ("onValueChange", onValueChangeTarget),
        ("valueRange", valueRangeStr),
        ("enabled", if enabled then "true" else "false"),
        ("steps", Nat.repr steps.toNat),
        ("hasOnFinished", if hasOnFinished then "true" else "false"),
        ("colors", colorsTag) ]
      (mods ++
        [ .custom "focusRequester" [Nat.repr sliderFocusRequesterId],
          .custom "focusable" ["true"] ])
      [ .custom "LabelSlot" [] [] labelSlotNodes,
        .custom "SliderOverlay" [] [] overlayNodes ] ]

end UiMobile.ControlsUiModel

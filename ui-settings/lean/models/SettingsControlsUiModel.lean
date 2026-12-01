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

namespace UiSettings.SettingsControlsUiModel
open ComposeJvm

/-- The 4 `AlgorithmType` choices exposed by `AlgorithmImplementationUi`. -/
inductive AlgorithmChoice where
  | flatLeanHashLife
  | hashLife
  | leanHashLife
  | naive
  deriving DecidableEq, Repr, Inhabited

/-- Dropdown option name corresponding to each `AlgorithmChoice`. -/
def AlgorithmChoice.optionName : AlgorithmChoice → String
  | .flatLeanHashLife => "FlatLeanHashLifeAlgorithm"
  | .hashLife => "HashLifeAlgorithm"
  | .leanHashLife => "LeanHashLifeAlgorithm"
  | .naive => "NaiveAlgorithm"

/-- The 3 `DarkThemeConfig` choices exposed by `DarkThemeConfigUi`. -/
inductive DarkThemeChoice where
  | followSystem
  | dark
  | light
  deriving DecidableEq, Repr, Inhabited

/-- Dropdown option name corresponding to each `DarkThemeChoice`. -/
def DarkThemeChoice.optionName : DarkThemeChoice → String
  | .followSystem => "FollowSystem"
  | .dark => "Dark"
  | .light => "Light"

/-- Default `onValueChange` lambda signature for `AlgorithmImplementationUi`. -/
def algorithmOnValueChangeSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt.AlgorithmImplementationUi$lambda$2$0:(Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption;)Lkotlin/Unit;"

/-- Default `onValueChange` lambda signature for `DarkThemeConfigUi`. -/
def darkThemeOnValueChangeSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt.DarkThemeConfigUi$lambda$2$0$0:(Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption;)Lkotlin/Unit;"

/-- Default `onCheckedChange` lambda signature for `EnableClipboardWatchingUi`. -/
def clipboardOnCheckedChangeSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt.EnableClipboardWatchingUi$lambda$2$0:(Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;Z)Lkotlin/Unit;"

/-- Pure UI-tree specification of `AlgorithmImplementationUi`. -/
def algorithmImplementationUiTree (choice : AlgorithmChoice) : List UiNode :=
  [ .custom "TextFieldDropdown"
      [("label", "AlgorithmImplementation"), ("currentValue", choice.optionName),
       ("allValues", "AlgorithmOptions"), ("onValueChange", algorithmOnValueChangeSig)]
      [] [] ]

/-- Pure UI-tree specification of `DarkThemeConfigUi`. -/
def darkThemeConfigUiTree (choice : DarkThemeChoice) : List UiNode :=
  [ .layout "Box" []
      [ .custom "TextFieldDropdown"
          [("label", "DarkThemeConfig"), ("currentValue", choice.optionName),
           ("allValues", "DarkThemeOptions"), ("onValueChange", darkThemeOnValueChangeSig)]
          [] [] ] ]

/-- Pure UI-tree specification of `EnableClipboardWatchingUi`. -/
def enableClipboardWatchingUiTree (enabled : Bool) : List UiNode :=
  [ .custom "LabeledSwitch"
      [("label", "EnableClipboardWatching"), ("checked", if enabled then "true" else "false"),
       ("onCheckedChange", clipboardOnCheckedChangeSig)]
      [] [] ]

end UiSettings.SettingsControlsUiModel

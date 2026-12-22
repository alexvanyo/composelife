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

import Jvm.Semantics
import ComposeJvmSemantics
import ComposeLife.Preferences.Model
import ComposeLife.UiSettings.Model

namespace ComposeLife.UiSettings.Contract

open ComposeJvm
open Preferences.Model
open UiSettings.SettingsControlsUiModel

/-- Exact JVM class names for `FullscreenSettingsPaneKt` and all 8 verified settings controls. -/
def fullscreenSettingsPaneClass : String :=
  "com/alexvanyo/composelife/ui/settings/FullscreenSettingsPaneKt"
def algorithmImplementationUiClass : String :=
  "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt"
def darkThemeConfigUiClass : String :=
  "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt"
def enableClipboardWatchingUiClass : String :=
  "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt"
def disableAGSLUiClass : String :=
  "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt"
def disableOpenGLUiClass : String :=
  "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt"
def doNotKeepProcessUiClass : String :=
  "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt"
def enableWindowShapeClippingUiClass : String :=
  "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt"
def clipboardWatchingOnboardingCompletedUiClass : String :=
  "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt"

/-- Pure UI-tree specification of `FullscreenSettingsPane` parameterized by `showList` and
    `isDetailPane` (`showDetail`), forwarding `setCategory` (`setCat`) and `onBack`. -/
def fullscreenSettingsPaneUiTree (showList isDetailPane : Bool) : List UiNode :=
  [ .custom "ListDetailPaneScaffold"
      [ ("showList", if showList then "true" else "false"),
        ("showDetail", if isDetailPane then "true" else "false"),
        ("onBack", "onBack") ]
      []
      ((if showList then
          [ .custom "FullscreenSettingsListPane" [("setCat", "setCat"), ("onBack", "onBack")] [] [] ]
        else []) ++
       (if isDetailPane then
          [ .custom "FullscreenSettingsDetailPane" [("onBack", "onBack")] [] [] ]
        else [])) ]

/-- Cross-module assume-guarantee contract for `FullscreenSettingsPane`:
    dispatches list and detail panes according to `(showList, isDetailPane)` and forwards
    `setCategory` and `onBack` to the rendered child panes. -/
def FullscreenSettingsPaneCalleeContract {Ext Heap : Type}
    (extractNodes : Heap → List UiNode)
    (hasUpdateScope : Heap → Bool)
    (invokePane : Bool → Bool → Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap)) : Prop :=
  ∀ (showList isDetailPane : Bool),
    ∃ jh' hp',
      invokePane showList isDetailPane = some (.unit, jh', hp') ∧
      extractNodes hp' = fullscreenSettingsPaneUiTree showList isDetailPane ∧
      hasUpdateScope hp' = true

/-- Cross-module assume-guarantee contract for all 8 verified preference controls in `:ui-settings`:
    `AlgorithmImplementationUi`, `DarkThemeConfigUi`, `EnableClipboardWatchingUi`, `DisableAGSLUi`,
    `DisableOpenGLUi`, `DoNotKeepProcessUi`, `EnableWindowShapeClippingUi`, and
    `ClipboardWatchingOnboardingCompletedUi` each dispatch their exact preference setter and value. -/
structure SettingsControlCalleeContract {CtrlExt CtrlHeap BoolExt BoolHeap : Type}
    (extractCtrlApplied : CtrlHeap → Option String × Option String)
    (extractBoolApplied : BoolHeap → Option String × Option String)
    (invokeSetAlgorithm : AlgorithmTypeModel → Option (Jvm.JvmVal CtrlExt × Jvm.JvmHeap CtrlExt × CtrlHeap))
    (invokeSetDarkTheme : DarkThemeConfigModel → Option (Jvm.JvmVal CtrlExt × Jvm.JvmHeap CtrlExt × CtrlHeap))
    (invokeSetEnableClipboard : Bool → Option (Jvm.JvmVal CtrlExt × Jvm.JvmHeap CtrlExt × CtrlHeap))
    (invokeSetDisableAGSL : Bool → Option (Jvm.JvmVal BoolExt × Jvm.JvmHeap BoolExt × BoolHeap))
    (invokeSetDisableOpenGL : Bool → Option (Jvm.JvmVal BoolExt × Jvm.JvmHeap BoolExt × BoolHeap))
    (invokeSetDoNotKeepProcess : Bool → Option (Jvm.JvmVal BoolExt × Jvm.JvmHeap BoolExt × BoolHeap))
    (invokeSetEnableWindowShapeClipping : Bool → Option (Jvm.JvmVal BoolExt × Jvm.JvmHeap BoolExt × BoolHeap))
    (invokeSetClipboardOnboarding : Bool → Option (Jvm.JvmVal BoolExt × Jvm.JvmHeap BoolExt × BoolHeap)) :
    Prop where
  algorithmImplementation :
    ∀ choice, ∃ ret jh' hp',
      invokeSetAlgorithm choice = some (ret, jh', hp') ∧
      extractCtrlApplied hp' = (some "setAlgorithmChoice", some (AlgorithmChoice.optionName choice))
  darkThemeConfig :
    ∀ choice, ∃ ret jh' hp',
      invokeSetDarkTheme choice = some (ret, jh', hp') ∧
      extractCtrlApplied hp' = (some "setDarkThemeConfig", some (DarkThemeChoice.optionName choice))
  enableClipboardWatching :
    ∀ b, ∃ ret jh' hp',
      invokeSetEnableClipboard b = some (ret, jh', hp') ∧
      extractCtrlApplied hp' = (some "setEnableClipboardWatching", some (if b then "true" else "false"))
  disableAGSL :
    ∀ b, ∃ ret jh' hp',
      invokeSetDisableAGSL b = some (ret, jh', hp') ∧
      extractBoolApplied hp' = (some "setDisabledAGSL", some (if b then "true" else "false"))
  disableOpenGL :
    ∀ b, ∃ ret jh' hp',
      invokeSetDisableOpenGL b = some (ret, jh', hp') ∧
      extractBoolApplied hp' = (some "setDisableOpenGL", some (if b then "true" else "false"))
  doNotKeepProcess :
    ∀ b, ∃ ret jh' hp',
      invokeSetDoNotKeepProcess b = some (ret, jh', hp') ∧
      extractBoolApplied hp' = (some "setDoNotKeepProcess", some (if b then "true" else "false"))
  enableWindowShapeClipping :
    ∀ b, ∃ ret jh' hp',
      invokeSetEnableWindowShapeClipping b = some (ret, jh', hp') ∧
      extractBoolApplied hp' = (some "setEnableWindowShapeClipping", some (if b then "true" else "false"))
  clipboardWatchingOnboardingCompleted :
    ∀ b, ∃ ret jh' hp',
      invokeSetClipboardOnboarding b = some (ret, jh', hp') ∧
      extractBoolApplied hp' =
        (some "setCompletedClipboardWatchingOnboarding", some (if b then "true" else "false"))

/-- Bundled cross-module assume-guarantee contract for `:ui-settings` combining
    `FullscreenSettingsPaneCalleeContract` and `SettingsControlCalleeContract`. -/
def UiSettingsCalleeContract (fullscreenPaneContract controlsContract : Prop) : Prop :=
  fullscreenPaneContract ∧ controlsContract

end ComposeLife.UiSettings.Contract

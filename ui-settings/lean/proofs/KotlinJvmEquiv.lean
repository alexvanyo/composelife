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

import Jvm.Audit
import ComposeLife.UiSettings.Contract
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.QuickAccessSettingHeaderBaseUi
import proofs.KotlinJvmEquiv.QuickAccessSettingHeaderUi
import proofs.KotlinJvmEquiv.QuickAccessSettingHeaderTraceUi
import proofs.KotlinJvmEquiv.QuickAccessSettingHeaderLifecycleUi
import proofs.KotlinJvmEquiv.SettingsControlsUi
import proofs.KotlinJvmEquiv.SettingsControlsInnerUi
import proofs.KotlinJvmEquiv.BooleanSettingsUi
import proofs.KotlinJvmEquiv.FullscreenSettingsPaneUi
import proofs.KotlinJvmEquiv.BijectionsAndShapeOption
import proofs.KotlinJvmEquiv.SettingsCategory
import proofs.KotlinJvmEquiv.SettingsStringsAndCompanions
import proofs.KotlinJvmEquiv.FullscreenSettingsListPaneUi
import proofs.KotlinJvmEquiv.AlgorithmDropdownOption
import proofs.KotlinJvmEquiv.DarkThemeDropdownOption
import proofs.KotlinJvmEquiv.SettingsObjectsPart1
import proofs.KotlinJvmEquiv.SettingsObjectsPart2
import proofs.KotlinJvmEquiv.SettingsMetroFactories
import proofs.KotlinJvmEquiv.SettingsContextWrappers
import proofs.KotlinJvmEquiv.GeneratedCallablesPart1
import proofs.KotlinJvmEquiv.GeneratedCallablesPart2
import proofs.KotlinJvmEquiv.SettingsRoundTripEquiv
import proofs.KotlinJvmEquiv.Wave9FSettingUiAndSimpleEquiv
import proofs.KotlinJvmEquiv.Wave9FPeriodsEquiv
import proofs.KotlinJvmEquiv.Wave9FCellShapeEquiv
import proofs.KotlinJvmEquiv.Wave9FInlineSettingsPaneEquiv
import proofs.KotlinJvmEquiv.Wave9FFullscreenDetailPaneEquiv
import proofs.KotlinJvmEquiv.Wave9FPatternCollectionsEquiv
import proofs.KotlinJvmEquiv.RecompositionSkipSoundnessEquiv
import proofs.KotlinJvmEquiv.ThemeContrastAndRolesEquiv

namespace UiSettings.KotlinJvmVerification

open UiSettings.KotlinJvmBytecode
open UiSettings.SettingsControlsUiModel
open ComposeJvm

private def ctrlInvokeSetAlgorithm (choice : Preferences.Model.AlgorithmTypeModel) :
    Option (SettingsCtrlVal × Jvm.JvmHeap SettingsCtrlExt × SettingsCtrlHeap) :=
  let jh1 : Jvm.JvmHeap SettingsCtrlExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$1$1"
          [("receiver", .ext (.user .composeLifePrefs))],
        .instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$3$1$1"
          [("$setAlgorithmChoice", .heapRef 0), ("$option", .ext (.user (.algOption choice))), ("label", .i32 0)]
      ] }
  (Jvm.runJvmRes settingsCtrlCoroutineHooks 80
    AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_invoke_1_prog
    (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1)).map
    fun (ret, endSt) => (ret, endSt.jvmHeap, endSt.heap)

private def ctrlInvokeSetDarkTheme (choice : Preferences.Model.DarkThemeConfigModel) :
    Option (SettingsCtrlVal × Jvm.JvmHeap SettingsCtrlExt × SettingsCtrlHeap) :=
  let jh1 : Jvm.JvmHeap SettingsCtrlExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$1$1"
          [("receiver", .ext (.user .composeLifePrefs))],
        .instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$3$1$1$1"
          [("$setDarkThemeConfig", .heapRef 0), ("$option", .ext (.user (.darkOption choice))), ("label", .i32 0)]
      ] }
  (Jvm.runJvmRes settingsCtrlCoroutineHooks 80
    DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_invoke_1_prog
    (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1)).map
    fun (ret, endSt) => (ret, endSt.jvmHeap, endSt.heap)

private def ctrlInvokeSetEnableClipboard (enabled : Bool) :
    Option (SettingsCtrlVal × Jvm.JvmHeap SettingsCtrlExt × SettingsCtrlHeap) :=
  let jh1 : Jvm.JvmHeap SettingsCtrlExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$1$1"
          [("receiver", .ext (.user .composeLifePrefs))],
        .instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$3$1$1"
          [("$setEnableClipboardWatching", .heapRef 0), ("$disabled", .i32 (if enabled then 1 else 0)), ("label", .i32 0)]
      ] }
  (Jvm.runJvmRes settingsCtrlCoroutineHooks 60
    EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_invoke_1_prog
    (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1)).map
    fun (ret, endSt) => (ret, endSt.jvmHeap, endSt.heap)

private def boolInvokeSetDisableAGSL (v : Bool) :
    Option (BoolSettingVal × Jvm.JvmHeap BoolSettingExt × BoolSettingHeap) :=
  let jh1 : Jvm.JvmHeap BoolSettingExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1"
          [("receiver", .ext (.user .composeLifePrefs))],
        .instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1"
          [("$setDisableAGSL", .heapRef 0), ("$disabled", .i32 (if v then 1 else 0)), ("label", .i32 0)]
      ] }
  (Jvm.runJvmRes boolSettingCoroutineHooks 60
    DisableAGSLUiKt_DisableAGSLUi_3_1_1_invoke_1_prog
    (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1)).map
    fun (ret, endSt) => (ret, endSt.jvmHeap, endSt.heap)

private def boolInvokeSetDisableOpenGL (v : Bool) :
    Option (BoolSettingVal × Jvm.JvmHeap BoolSettingExt × BoolSettingHeap) :=
  let jh1 : Jvm.JvmHeap BoolSettingExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1"
          [("receiver", .ext (.user .composeLifePrefs))],
        .instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1"
          [("$setDisableOpenGL", .heapRef 0), ("$disabled", .i32 (if v then 1 else 0)), ("label", .i32 0)]
      ] }
  (Jvm.runJvmRes boolSettingCoroutineHooks 60
    DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_invoke_1_prog
    (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1)).map
    fun (ret, endSt) => (ret, endSt.jvmHeap, endSt.heap)

private def boolInvokeSetDoNotKeepProcess (v : Bool) :
    Option (BoolSettingVal × Jvm.JvmHeap BoolSettingExt × BoolSettingHeap) :=
  let jh1 : Jvm.JvmHeap BoolSettingExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1"
          [("receiver", .ext (.user .composeLifePrefs))],
        .instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1"
          [("$setDoNotKeepProcess", .heapRef 0), ("$disabled", .i32 (if v then 1 else 0)), ("label", .i32 0)]
      ] }
  (Jvm.runJvmRes boolSettingCoroutineHooks 60
    DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_invoke_1_prog
    (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1)).map
    fun (ret, endSt) => (ret, endSt.jvmHeap, endSt.heap)

private def boolInvokeSetEnableWindowShapeClipping (v : Bool) :
    Option (BoolSettingVal × Jvm.JvmHeap BoolSettingExt × BoolSettingHeap) :=
  let jh1 : Jvm.JvmHeap BoolSettingExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1"
          [("receiver", .ext (.user .composeLifePrefs))],
        .instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1"
          [("$setEnableWindowShapeClipping", .heapRef 0), ("$enabled", .i32 (if v then 1 else 0)), ("label", .i32 0)]
      ] }
  (Jvm.runJvmRes boolSettingCoroutineHooks 60
    EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_invoke_1_prog
    (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1)).map
    fun (ret, endSt) => (ret, endSt.jvmHeap, endSt.heap)

private def boolInvokeSetClipboardOnboarding (v : Bool) :
    Option (BoolSettingVal × Jvm.JvmHeap BoolSettingExt × BoolSettingHeap) :=
  let jh1 : Jvm.JvmHeap BoolSettingExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1"
          [("receiver", .ext (.user .composeLifePrefs))],
        .instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1"
          [("$setCompletedClipboardWatchingOnboarding", .heapRef 0), ("$disabled", .i32 (if v then 1 else 0)), ("label", .i32 0)]
      ] }
  (Jvm.runJvmRes boolSettingCoroutineHooks 60
    ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_invoke_1_prog
    (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1)).map
    fun (ret, endSt) => (ret, endSt.jvmHeap, endSt.heap)

/-- Discharges `SettingsControlCalleeContract` across all 8 verified preference controls in `:ui-settings`. -/
theorem settingsControls_satisfies_contract :
    ComposeLife.UiSettings.Contract.SettingsControlCalleeContract
      (fun (hp : SettingsCtrlHeap) => (hp.user.appliedSetter, hp.user.appliedArg))
      (fun (hp : BoolSettingHeap) => (hp.user.appliedSetter, hp.user.appliedArg))
      ctrlInvokeSetAlgorithm
      ctrlInvokeSetDarkTheme
      ctrlInvokeSetEnableClipboard
      boolInvokeSetDisableAGSL
      boolInvokeSetDisableOpenGL
      boolInvokeSetDoNotKeepProcess
      boolInvokeSetEnableWindowShapeClipping
      boolInvokeSetClipboardOnboarding := by
  refine
    { algorithmImplementation := ?_
      darkThemeConfig := ?_
      enableClipboardWatching := ?_
      disableAGSL := ?_
      disableOpenGL := ?_
      doNotKeepProcess := ?_
      enableWindowShapeClipping := ?_
      clipboardWatchingOnboardingCompleted := ?_ }
  · intro choice
    rcases (algorithmImplementationUi_inner_bridges_equiv choice).2.2.2.2 with ⟨st, hrun, hset, harg⟩
    exact ⟨.ext .unitObj, st.jvmHeap, st.heap, by simp [ctrlInvokeSetAlgorithm, hrun], by simp [hset, harg]⟩
  · intro choice
    rcases (darkThemeConfigUi_inner_bridges_equiv choice).2.2.2.2 with ⟨st, hrun, hset, harg⟩
    exact ⟨.ext .unitObj, st.jvmHeap, st.heap, by simp [ctrlInvokeSetDarkTheme, hrun], by simp [hset, harg]⟩
  · intro b
    rcases (enableClipboardWatchingUi_inner_bridges_equiv b).2.2.2.2 with ⟨st, hrun, hset, harg⟩
    exact ⟨.ext .unitObj, st.jvmHeap, st.heap, by simp [ctrlInvokeSetEnableClipboard, hrun], by simp [hset, harg]⟩
  · intro b
    rcases (disableAGSLUi_inner_bridges_equiv b).2.2.2.2 with ⟨st, hrun, hset, harg⟩
    exact ⟨.ext .unitObj, st.jvmHeap, st.heap, by simp [boolInvokeSetDisableAGSL, hrun], by simp [hset, harg]⟩
  · intro b
    rcases (disableOpenGLUi_inner_bridges_equiv b).2.2.2.2 with ⟨st, hrun, hset, harg⟩
    exact ⟨.ext .unitObj, st.jvmHeap, st.heap, by simp [boolInvokeSetDisableOpenGL, hrun], by simp [hset, harg]⟩
  · intro b
    rcases (doNotKeepProcessUi_inner_bridges_equiv b).2.2.2.2 with ⟨st, hrun, hset, harg⟩
    exact ⟨.ext .unitObj, st.jvmHeap, st.heap, by simp [boolInvokeSetDoNotKeepProcess, hrun], by simp [hset, harg]⟩
  · intro b
    rcases (enableWindowShapeClippingUi_inner_bridges_equiv b).2.2.2.2 with ⟨st, hrun, hset, harg⟩
    exact ⟨.ext .unitObj, st.jvmHeap, st.heap, by simp [boolInvokeSetEnableWindowShapeClipping, hrun], by simp [hset, harg]⟩
  · intro b
    rcases (clipboardOnboardingUi_inner_bridges_equiv b).2.2.2.2 with ⟨st, hrun, hset, harg⟩
    exact ⟨.ext .unitObj, st.jvmHeap, st.heap, by simp [boolInvokeSetClipboardOnboarding, hrun], by simp [hset, harg]⟩

/-- Bundled cross-module contract discharge for `:ui-settings` combining
    `FullscreenSettingsPaneCalleeContract` and `SettingsControlCalleeContract`. -/
theorem uiSettings_satisfies_contract :
    ComposeLife.UiSettings.Contract.UiSettingsCalleeContract
      (ComposeLife.UiSettings.Contract.FullscreenSettingsPaneCalleeContract
        (fun (hp : FullscreenHeap) => hp.rootNodes)
        (fun (hp : FullscreenHeap) => hp.updateScopeLambda.isSome)
        fsContractInvokePane)
      (ComposeLife.UiSettings.Contract.SettingsControlCalleeContract
        (fun (hp : SettingsCtrlHeap) => (hp.user.appliedSetter, hp.user.appliedArg))
        (fun (hp : BoolSettingHeap) => (hp.user.appliedSetter, hp.user.appliedArg))
        ctrlInvokeSetAlgorithm
        ctrlInvokeSetDarkTheme
        ctrlInvokeSetEnableClipboard
        boolInvokeSetDisableAGSL
        boolInvokeSetDisableOpenGL
        boolInvokeSetDoNotKeepProcess
        boolInvokeSetEnableWindowShapeClipping
        boolInvokeSetClipboardOnboarding) :=
  ⟨fullscreenSettingsPane_satisfies_contract, settingsControls_satisfies_contract⟩

end UiSettings.KotlinJvmVerification

set_option maxRecDepth 2048 in
#audit_jvm_equiv_axioms UiSettings.KotlinJvmVerification UiSettings.KotlinJvmBytecode

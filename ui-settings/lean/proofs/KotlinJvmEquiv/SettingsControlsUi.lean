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

import Jvm.Proofs
import ComposeJvmSemantics
import KotlinJvmBytecode
import models.SettingsControlsUiModel
import theorems.SettingsControlsUiModelTheorems

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode
open UiSettings.SettingsControlsUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- Domain extension for `AlgorithmImplementationUi`, `DarkThemeConfigUi`, and `EnableClipboardWatchingUi`. -/
inductive SettingsCtrlUserExt where
  | stringsSingleton
  | paramStr (key : String)
  | prefsHolder
  | prefsObj
  | composeLifePrefs
  | algType (c : AlgorithmChoice)
  | algOption (c : AlgorithmChoice)
  | algOptionCompanion
  | algOptionsList
  | darkType (c : DarkThemeChoice)
  | darkOption (c : DarkThemeChoice)
  | darkOptionCompanion
  | darkOptionsList
  | suspendBlock (arg : String)
  | jobObj
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap tracking preferences values, delegated UI calls, launched coroutine updates, and recompositions. -/
structure SettingsCtrlUserHeap where
  algPref : AlgorithmChoice := .hashLife
  darkPref : DarkThemeChoice := .followSystem
  clipPref : Bool := true
  launchedArg : Option String := none
  forwardedArg : Option String := none
  recomposeCalls : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev SettingsCtrlExt := ComposeExt SettingsCtrlUserExt
abbrev SettingsCtrlHeap := ComposeHeap SettingsCtrlUserExt SettingsCtrlUserHeap
abbrev SettingsCtrlVal := Jvm.JvmVal SettingsCtrlExt

private def algLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt.AlgorithmImplementationUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def algLam20Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt.AlgorithmImplementationUi$lambda$2$0:(Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption;)Lkotlin/Unit;"

private def algLam3Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt.AlgorithmImplementationUi$lambda$3:(Lcom/alexvanyo/composelife/preferences/AlgorithmType;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def darkLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt.DarkThemeConfigUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def darkLam200Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt.DarkThemeConfigUi$lambda$2$0$0:(Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption;)Lkotlin/Unit;"

private def darkLam3Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt.DarkThemeConfigUi$lambda$3:(Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def clipLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt.EnableClipboardWatchingUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def clipLam20Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt.EnableClipboardWatchingUi$lambda$2$0:(Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;Z)Lkotlin/Unit;"

private def clipLam3Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt.EnableClipboardWatchingUi$lambda$3:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def settingsCtrlUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "getPreferences" => some 0
  | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getAlgorithmChoice" => some 0
  | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getDarkThemeConfig" => some 0
  | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getEnableClipboardWatching" => some 0
  | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getAlgorithmImplementation" => some 1
  | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getDarkThemeConfig" => some 1
  | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getEnableClipboardWatching" => some 1
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt", "parameterizedStringResource" => some 3
  | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi_desktopKt", "get_values" => some 1
  | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi_desktopKt", "get_values" => some 1
  | "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt", "TextFieldDropdown" => some 8
  | "com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt", "LabeledSwitch" => some 9
  | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt", "AlgorithmImplementationUi" => some 6
  | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt", "DarkThemeConfigUi" => some 6
  | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt", "EnableClipboardWatchingUi" => some 6
  | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$1$1", "<init>" => some 1
  | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$3$1$1", "<init>" => some 3
  | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$1$1", "<init>" => some 1
  | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$3$1$1$1", "<init>" => some 3
  | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$1$1", "<init>" => some 1
  | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$3$1$1", "<init>" => some 3
  | "LambdaMetafactory", m =>
    if m == algLam20Sig || m == darkLam200Sig || m == clipLam20Sig then some 2
    else if m == algLam1Sig || m == algLam3Sig || m == darkLam1Sig || m == darkLam3Sig || m == clipLam1Sig || m == clipLam3Sig then some 5
    else none
  | _, _ => none

/-- Shared Compose JVM hooks for all 3 settings control composables. -/
def settingsCtrlHooks : Jvm.JvmHooks SettingsCtrlExt SettingsCtrlHeap :=
  mkComposeHooks
    (userCheckCast := fun cls u =>
      match u, cls with
      | .algOption _, "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption"
      | .algOption _, "com/alexvanyo/composelife/ui/mobile/component/DropdownOption" => some (.ext (.user u))
      | .darkOption _, "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption"
      | .darkOption _, "com/alexvanyo/composelife/ui/mobile/component/DropdownOption" => some (.ext (.user u))
      | .darkType _, "com/alexvanyo/composelife/preferences/DarkThemeConfig" => some (.ext (.user u))
      | .algOptionsList, "java/lang/Iterable"
      | .algOptionsList, "java/util/List"
      | .algOptionsList, "kotlinx/collections/immutable/ImmutableList"
      | .darkOptionsList, "java/lang/Iterable"
      | .darkOptionsList, "java/util/List"
      | .darkOptionsList, "kotlinx/collections/immutable/ImmutableList" => some (.ext (.user u))
      | .suspendBlock _, "kotlin/jvm/functions/Function2" => some (.ext (.user u))
      | _, _ => none)
    (userArity := settingsCtrlUserArity)
    (userGetStatic := fun _ cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/ui/settings/resources/Strings", "INSTANCE" =>
        some (.ext (.user .stringsSingleton))
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "$stable" =>
        some (.i32 0)
      | "com/alexvanyo/composelife/preferences/AlgorithmType$FlatLeanHashLifeAlgorithm", "INSTANCE" =>
        some (.ext (.user (.algType .flatLeanHashLife)))
      | "com/alexvanyo/composelife/preferences/AlgorithmType$HashLifeAlgorithm", "INSTANCE" =>
        some (.ext (.user (.algType .hashLife)))
      | "com/alexvanyo/composelife/preferences/AlgorithmType$LeanHashLifeAlgorithm", "INSTANCE" =>
        some (.ext (.user (.algType .leanHashLife)))
      | "com/alexvanyo/composelife/preferences/AlgorithmType$NaiveAlgorithm", "INSTANCE" =>
        some (.ext (.user (.algType .naive)))
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption", "Companion" =>
        some (.ext (.user .algOptionCompanion))
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$FlatLeanHashLifeAlgorithm", "INSTANCE" =>
        some (.ext (.user (.algOption .flatLeanHashLife)))
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$HashLifeAlgorithm", "INSTANCE" =>
        some (.ext (.user (.algOption .hashLife)))
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$LeanHashLifeAlgorithm", "INSTANCE" =>
        some (.ext (.user (.algOption .leanHashLife)))
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption$NaiveAlgorithm", "INSTANCE" =>
        some (.ext (.user (.algOption .naive)))
      | "com/alexvanyo/composelife/preferences/DarkThemeConfig$FollowSystem", "INSTANCE" =>
        some (.ext (.user (.darkType .followSystem)))
      | "com/alexvanyo/composelife/preferences/DarkThemeConfig$Dark", "INSTANCE" =>
        some (.ext (.user (.darkType .dark)))
      | "com/alexvanyo/composelife/preferences/DarkThemeConfig$Light", "INSTANCE" =>
        some (.ext (.user (.darkType .light)))
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption", "Companion" =>
        some (.ext (.user .darkOptionCompanion))
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption$FollowSystem", "INSTANCE" =>
        some (.ext (.user (.darkOption .followSystem)))
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption$Dark", "INSTANCE" =>
        some (.ext (.user (.darkOption .dark)))
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption$Light", "INSTANCE" =>
        some (.ext (.user (.darkOption .light)))
      | _, _ => none)
    (userInvokeInterface := fun st cls method _ _ =>
      match cls, method with
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "getPreferences" =>
        some (some (.ext (.user .prefsObj)), st.jvmHeap, st.heap)
      | _, _ => none)
    (userInvokeVirtual := fun st cls method _ _ =>
      match cls, method with
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getAlgorithmChoice" =>
        some (some (.ext (.user (.algType st.heap.user.algPref))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getDarkThemeConfig" =>
        some (some (.ext (.user (.darkType st.heap.user.darkPref))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getEnableClipboardWatching" =>
        some (some (.i32 (if st.heap.user.clipPref then 1 else 0)), st.jvmHeap, st.heap)
      | _, _ => none)
    (userInvokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$1$1", "<init>", _
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$1$1", "<init>", _
      | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$1$1", "<init>", _ =>
        some (some (.ext (.lambda "setPrefRef" 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$3$1$1", "<init>",
          [_, _, .ext (.user (.algOption c)), _] =>
        some (some (.ext (.user (.suspendBlock c.optionName))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$3$1$1$1", "<init>",
          [_, _, .ext (.user (.darkOption c)), _] =>
        some (some (.ext (.user (.suspendBlock c.optionName))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$3$1$1", "<init>",
          [_, _, bVal, _] =>
        some (some (.ext (.user (.suspendBlock (if extractBool bVal then "true" else "false")))), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getAlgorithmImplementation", _ =>
        some (some (.ext (.user (.paramStr "AlgorithmImplementation"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getDarkThemeConfig", _ =>
        some (some (.ext (.user (.paramStr "DarkThemeConfig"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getEnableClipboardWatching", _ =>
        some (some (.ext (.user (.paramStr "EnableClipboardWatching"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
          "parameterizedStringResource", [.ext (.user (.paramStr k)), _, _] =>
        some (some (.str k), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi_desktopKt", "get_values", _ =>
        some (some (.ext (.user .algOptionsList)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi_desktopKt", "get_values", _ =>
        some (some (.ext (.user .darkOptionsList)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt", "TextFieldDropdown",
          [labelVal, curVal, allVals, _, modVal, _, _, _] =>
        let lbl := (extractStr? labelVal).getD ""
        let curStr :=
          match curVal with
          | .ext (.user (.algOption c)) => c.optionName
          | .ext (.user (.darkOption c)) => c.optionName
          | _ => ""
        let allStr :=
          match allVals with
          | .ext (.user .algOptionsList) => "AlgorithmOptions"
          | .ext (.user .darkOptionsList) => "DarkThemeOptions"
          | _ => ""
        let node := UiNode.custom "TextFieldDropdown" [("label", lbl), ("currentValue", curStr), ("allValues", allStr)]
          (extractMods modVal) []
        some (none, st.jvmHeap, emitNode st.heap node)
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt", "LabeledSwitch",
          [labelVal, checkedVal, _, modVal, _, _, _, _, _] =>
        let lbl := (extractStr? labelVal).getD ""
        let chkStr := if extractBool checkedVal then "true" else "false"
        let node := UiNode.custom "LabeledSwitch" [("label", lbl), ("checked", chkStr)] (extractMods modVal) []
        some (none, st.jvmHeap, emitNode st.heap node)
      | "kotlinx/coroutines/BuildersKt", "launch$default", [_, _, _, .ext (.user (.suspendBlock arg)), _, _] =>
        some (some (.ext (.user .jobObj)), st.jvmHeap,
          { st.heap with user := { st.heap.user with launchedArg := some arg } })
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt", "AlgorithmImplementationUi",
          [.ext (.user (.algType c)), _, _, _, _, _] =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with
            forwardedArg := some c.optionName
            recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt", "AlgorithmImplementationUi", _ =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt", "DarkThemeConfigUi",
          [.ext (.user (.darkType c)), _, _, _, _, _] =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with
            forwardedArg := some c.optionName
            recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt", "DarkThemeConfigUi", _ =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt", "EnableClipboardWatchingUi",
          [.i32 b, _, _, _, _, _] =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with
            forwardedArg := some (if b != 0 then "true" else "false")
            recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt", "EnableClipboardWatchingUi", _ =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | _, _, _ => none)

/-! ### Area 2: `AlgorithmImplementationUiKt` -/

/-- `AlgorithmImplementationUi` stateless overload emits `TextFieldDropdown` matching `choice` for all 4 `AlgorithmType`s. -/
theorem algorithmImplementationUi_tree_equiv (choice : AlgorithmChoice) :
    ∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 350 AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog
        (initComposeState
          [(0, .ext (.user (.algType choice))), (1, .ext (.lambda "setAlg" 0)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = algorithmImplementationUiTree choice ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases choice <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

/-- Selecting any `AlgorithmImplementationDropdownOption` launches a coroutine with that exact option. -/
theorem algorithmImplementationUi_setValue_launches (choice : AlgorithmChoice) :
    ∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 40 AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_2_0_prog
        (initComposeState
          [(0, .ext .coroutineScope), (1, .ext (.lambda "setAlg" 0)), (2, .ext (.user (.algOption choice)))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedArg = some choice.optionName := by
  cases choice <;> exact ⟨_, rfl, rfl⟩

/-- Context-receiver wrapper overload forwards `preferences.algorithmChoice`, and both `updateScope` lambdas recompose. -/
theorem algorithmImplementationUi_wrapper_and_recompose (choice : AlgorithmChoice) :
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 220 AlgorithmImplementationUiKt_AlgorithmImplementationUi_prog
        (initComposeState
          [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          { user := { algPref := choice } }) =
        some (.unit, endSt) ∧
      endSt.heap.user.forwardedArg = some choice.optionName) ∧
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 30 AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_1_prog
        (initComposeState
          [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)),
           (2, .ext (.modifier [])), (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) ∧
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 30 AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_3_prog
        (initComposeState
          [(0, .ext (.user (.algType .hashLife))), (1, .ext (.lambda "setAlg" 0)),
           (2, .ext (.modifier [])), (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) := by
  cases choice <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-! ### Area 3: `DarkThemeConfigUiKt` -/

private theorem darkThemeConfigUi_tree_followSystem :
    ∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 520 DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog
        (initComposeState
          [(0, .ext (.user (.darkType .followSystem))), (1, .ext (.lambda "setDark" 0)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = darkThemeConfigUiTree .followSystem ∧
      endSt.heap.updateScopeLambda.isSome = true :=
  runComposeUi_ui_and_updateScope (sk := false) rfl rfl

private theorem darkThemeConfigUi_tree_dark :
    ∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 520 DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog
        (initComposeState
          [(0, .ext (.user (.darkType .dark))), (1, .ext (.lambda "setDark" 0)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = darkThemeConfigUiTree .dark ∧
      endSt.heap.updateScopeLambda.isSome = true :=
  runComposeUi_ui_and_updateScope (sk := false) rfl rfl

private theorem darkThemeConfigUi_tree_light :
    ∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 520 DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog
        (initComposeState
          [(0, .ext (.user (.darkType .light))), (1, .ext (.lambda "setDark" 0)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = darkThemeConfigUiTree .light ∧
      endSt.heap.updateScopeLambda.isSome = true :=
  runComposeUi_ui_and_updateScope (sk := false) rfl rfl

/-- `DarkThemeConfigUi` stateless overload emits `Box { TextFieldDropdown(...) }` matching `choice` for all 3 configs. -/
theorem darkThemeConfigUi_tree_equiv (choice : DarkThemeChoice) :
    ∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 520 DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog
        (initComposeState
          [(0, .ext (.user (.darkType choice))), (1, .ext (.lambda "setDark" 0)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = darkThemeConfigUiTree choice ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases choice
  · exact darkThemeConfigUi_tree_followSystem
  · exact darkThemeConfigUi_tree_dark
  · exact darkThemeConfigUi_tree_light

/-- Selecting any `DarkThemeConfigDropdownOption` launches a coroutine with that exact option. -/
theorem darkThemeConfigUi_setValue_launches (choice : DarkThemeChoice) :
    ∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 40 DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_2_0_0_prog
        (initComposeState
          [(0, .ext .coroutineScope), (1, .ext (.lambda "setDark" 0)), (2, .ext (.user (.darkOption choice)))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedArg = some choice.optionName := by
  cases choice <;> exact ⟨_, rfl, rfl⟩

/-- Context-receiver wrapper overload forwards `preferences.darkThemeConfig`, and both `updateScope` lambdas recompose. -/
theorem darkThemeConfigUi_wrapper_and_recompose (choice : DarkThemeChoice) :
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 220 DarkThemeConfigUiKt_DarkThemeConfigUi_prog
        (initComposeState
          [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          { user := { darkPref := choice } }) =
        some (.unit, endSt) ∧
      endSt.heap.user.forwardedArg = some choice.optionName) ∧
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 30 DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_1_prog
        (initComposeState
          [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)),
           (2, .ext (.modifier [])), (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) ∧
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 30 DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_3_prog
        (initComposeState
          [(0, .ext (.user (.darkType .followSystem))), (1, .ext (.lambda "setDark" 0)),
           (2, .ext (.modifier [])), (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) := by
  cases choice <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-! ### Area 4: `EnableClipboardWatchingUiKt` -/

/-- `EnableClipboardWatchingUi` stateless overload emits `LabeledSwitch` with exact `checked = enabled`. -/
theorem enableClipboardWatchingUi_tree_equiv (enabled : Bool) :
    ∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 320 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_prog
        (initComposeState
          [(0, .i32 (if enabled then 1 else 0)), (1, .ext (.lambda "setClip" 0)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = enableClipboardWatchingUiTree enabled ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases enabled <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

/-- Toggling `LabeledSwitch` faithfully forwards `newVal` to the launched coroutine without inverting it. -/
theorem enableClipboardWatchingUi_onCheckedChange_launches (newVal : Bool) :
    ∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 40 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_2_0_prog
        (initComposeState
          [(0, .ext .coroutineScope), (1, .ext (.lambda "setClip" 0)), (2, .i32 (if newVal then 1 else 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedArg = some (if newVal then "true" else "false") := by
  cases newVal <;> exact ⟨_, rfl, rfl⟩

/-- Context-receiver wrapper overload forwards `preferences.enableClipboardWatching`, and both `updateScope` lambdas recompose. -/
theorem enableClipboardWatchingUi_wrapper_and_recompose (enabled : Bool) :
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 220 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_prog
        (initComposeState
          [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          { user := { clipPref := enabled } }) =
        some (.unit, endSt) ∧
      endSt.heap.user.forwardedArg = some (if enabled then "true" else "false")) ∧
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 30 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_1_prog
        (initComposeState
          [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)),
           (2, .ext (.modifier [])), (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) ∧
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 30 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_3_prog
        (initComposeState
          [(0, .i32 1), (1, .ext (.lambda "setClip" 0)),
           (2, .ext (.modifier [])), (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) := by
  cases enabled <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

end UiSettings.KotlinJvmVerification

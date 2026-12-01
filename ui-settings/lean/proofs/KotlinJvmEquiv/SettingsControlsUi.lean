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

/-- Domain heap tracking preferences values and launched coroutine updates. -/
structure SettingsCtrlUserHeap where
  algPref : AlgorithmChoice := .hashLife
  darkPref : DarkThemeChoice := .followSystem
  clipPref : Bool := true
  launchedArg : Option String := none
  deriving DecidableEq, Repr, Inhabited

abbrev SettingsCtrlExt := ComposeExt SettingsCtrlUserExt
abbrev SettingsCtrlHeap := ComposeHeap SettingsCtrlUserExt SettingsCtrlUserHeap
abbrev SettingsCtrlVal := Jvm.JvmVal SettingsCtrlExt

/-- Shared Compose JVM hooks for all 3 settings control composables.
    Records `onValueChange` / `onCheckedChange` callback targets in emitted `UiNode`s,
    distinguishes each preference setter reference, and captures exact `recordRecompose` arguments. -/
def settingsCtrlHooksWith
    (runInner : String → List SettingsCtrlVal → Jvm.JvmHeap SettingsCtrlExt → SettingsCtrlHeap →
      Option (Option SettingsCtrlVal × Jvm.JvmHeap SettingsCtrlExt × SettingsCtrlHeap) :=
      fun _ args jh hp => some (none, jh, recordRecompose hp args)) :
    Jvm.JvmHooks SettingsCtrlExt SettingsCtrlHeap :=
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
    (descArity := liftedDescArity)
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
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$1$1", "<init>", _ =>
        some (some (.ext (.lambda "setAlgorithmChoice" 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$1$1", "<init>", _ =>
        some (some (.ext (.lambda "setDarkThemeConfig" 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$1$1", "<init>", _ =>
        some (some (.ext (.lambda "setEnableClipboardWatching" 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$3$1$1", "<init>",
          [_, _, .ext (.user (.algOption c)), _] =>
        some (some (.ext (.user (.suspendBlock c.optionName))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$3$1$1$1", "<init>",
          [_, _, .ext (.user (.darkOption c)), _] =>
        some (some (.ext (.user (.suspendBlock c.optionName))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$3$1$1", "<init>",
          [_, _, bVal, _] =>
        (extractBool? bVal).map fun b =>
          (some (.ext (.user (.suspendBlock (if b then "true" else "false")))), st.jvmHeap, st.heap)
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
          [labelVal, curVal, allVals, cbVal, modVal, _, _, _] =>
        let curStr? : Option String :=
          match curVal with
          | .ext (.user (.algOption c)) => some c.optionName
          | .ext (.user (.darkOption c)) => some c.optionName
          | _ => none
        let allStr? : Option String :=
          match allVals with
          | .ext (.user .algOptionsList) => some "AlgorithmOptions"
          | .ext (.user .darkOptionsList) => some "DarkThemeOptions"
          | _ => none
        match extractStr? labelVal, curStr?, allStr?, extractStr? cbVal, extractMods? modVal with
        | some lbl, some curStr, some allStr, some cbStr, some ms =>
          let node := UiNode.custom "TextFieldDropdown"
            [("label", lbl), ("currentValue", curStr), ("allValues", allStr), ("onValueChange", cbStr)]
            ms []
          some (none, st.jvmHeap, emitNode st.heap node)
        | _, _, _, _, _ => none
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt", "LabeledSwitch",
          [labelVal, checkedVal, cbVal, modVal, _, _, _, _, _] =>
        match extractStr? labelVal, extractBool? checkedVal, extractStr? cbVal, extractMods? modVal with
        | some lbl, some chk, some cbStr, some ms =>
          let chkStr := if chk then "true" else "false"
          let node := UiNode.custom "LabeledSwitch"
            [("label", lbl), ("checked", chkStr), ("onCheckedChange", cbStr)] ms []
          some (none, st.jvmHeap, emitNode st.heap node)
        | _, _, _, _ => none
      | "kotlinx/coroutines/BuildersKt", "launch$default", [_, _, _, .ext (.user (.suspendBlock arg)), _, _] =>
        some (some (.ext (.user .jobObj)), st.jvmHeap,
          { st.heap with user := { st.heap.user with launchedArg := some arg } })
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt", "AlgorithmImplementationUi",
          [a@(.ext (.user (.algType _))), b, c, d, e, f] =>
        runInner cls [a, b, c, d, e, f] st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt", "AlgorithmImplementationUi", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt", "DarkThemeConfigUi",
          [a@(.ext (.user (.darkType _))), b, c, d, e, f] =>
        runInner cls [a, b, c, d, e, f] st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt", "DarkThemeConfigUi", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt", "EnableClipboardWatchingUi",
          [a@(.i32 _), b, c, d, e, f] =>
        runInner cls [a, b, c, d, e, f] st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt", "EnableClipboardWatchingUi", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | _, _, _ => none)

/-- Base hooks for stateless settings control UIs and recomposition lambdas. -/
def settingsCtrlHooks : Jvm.JvmHooks SettingsCtrlExt SettingsCtrlHeap :=
  settingsCtrlHooksWith

/-- Wrapper hooks dispatching outer context-receiver composables directly to their real lifted `*_1_prog` bytecode. -/
def settingsCtrlWrapperHooks : Jvm.JvmHooks SettingsCtrlExt SettingsCtrlHeap :=
  settingsCtrlHooksWith fun cls args jh hp =>
    match cls with
    | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt" =>
      evalLiftedVoidStatic settingsCtrlHooks 350 AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog args jh hp
    | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt" =>
      evalLiftedVoidStatic settingsCtrlHooks 520 DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog args jh hp
    | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt" =>
      evalLiftedVoidStatic settingsCtrlHooks 320 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_prog args jh hp
    | _ => none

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

/-- Context-receiver wrapper overload executes lifted `AlgorithmImplementationUi_1_prog` end-to-end,
    and both `updateScope` lambdas forward exact parameters, `updateChangedFlags`, and `$default`. -/
theorem algorithmImplementationUi_wrapper_and_recompose (choice : AlgorithmChoice) (changed defMask : UInt32) :
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlWrapperHooks 220 AlgorithmImplementationUiKt_AlgorithmImplementationUi_prog
        (initComposeState
          [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          { user := { algPref := choice } }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = algorithmImplementationUiTree choice) ∧
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 30 AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_1_prog
        (initComposeState
          [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)),
           (2, .ext (.modifier [])), (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user .prefsHolder), .ext (.user .composeLifePrefs), .ext (.modifier []),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) ∧
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 30 AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_3_prog
        (initComposeState
          [(0, .ext (.user (.algType choice))), (1, .ext (.lambda "setAlg" 0)),
           (2, .ext (.modifier [])), (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.algType choice)), .ext (.lambda "setAlg" 0), .ext (.modifier []),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) := by
  cases choice <;> exact ⟨runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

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

/-- Context-receiver wrapper overload executes lifted `DarkThemeConfigUi_1_prog` end-to-end,
    and both `updateScope` lambdas forward exact parameters, `updateChangedFlags`, and `$default`. -/
theorem darkThemeConfigUi_wrapper_and_recompose (choice : DarkThemeChoice) (changed defMask : UInt32) :
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlWrapperHooks 220 DarkThemeConfigUiKt_DarkThemeConfigUi_prog
        (initComposeState
          [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          { user := { darkPref := choice } }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = darkThemeConfigUiTree choice) ∧
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 30 DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_1_prog
        (initComposeState
          [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)),
           (2, .ext (.modifier [])), (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user .prefsHolder), .ext (.user .composeLifePrefs), .ext (.modifier []),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) ∧
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 30 DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_3_prog
        (initComposeState
          [(0, .ext (.user (.darkType choice))), (1, .ext (.lambda "setDark" 0)),
           (2, .ext (.modifier [])), (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.darkType choice)), .ext (.lambda "setDark" 0), .ext (.modifier []),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) := by
  cases choice <;> exact ⟨runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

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

/-- Context-receiver wrapper overload executes lifted `EnableClipboardWatchingUi_1_prog` end-to-end,
    and both `updateScope` lambdas forward exact parameters, `updateChangedFlags`, and `$default`. -/
theorem enableClipboardWatchingUi_wrapper_and_recompose (enabled : Bool) (changed defMask : UInt32) :
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlWrapperHooks 220 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_prog
        (initComposeState
          [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          { user := { clipPref := enabled } }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = enableClipboardWatchingUiTree enabled) ∧
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 30 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_1_prog
        (initComposeState
          [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)),
           (2, .ext (.modifier [])), (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user .prefsHolder), .ext (.user .composeLifePrefs), .ext (.modifier []),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) ∧
    (∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 30 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_3_prog
        (initComposeState
          [(0, .i32 (if enabled then 1 else 0)), (1, .ext (.lambda "setClip" 0)),
           (2, .ext (.modifier [])), (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.i32 (if enabled then 1 else 0), .ext (.lambda "setClip" 0), .ext (.modifier []),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) := by
  cases enabled <;> exact ⟨runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

end UiSettings.KotlinJvmVerification

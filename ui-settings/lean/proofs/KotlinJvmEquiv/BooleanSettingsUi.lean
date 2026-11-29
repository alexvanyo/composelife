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

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- Domain extension for the 5 boolean toggle setting UIs in `:ui-settings`. -/
inductive BoolSettingUserExt where
  | stringsSingleton
  | paramStr (key : String)
  | prefsHolder
  | prefsObj
  | composeLifePrefs
  | suspendBlock (arg : String)
  | jobObj
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap tracking boolean preference value and launched value. -/
structure BoolSettingUserHeap where
  prefVal : Bool := true
  launchedArg : Option String := none
  deriving DecidableEq, Repr, Inhabited

abbrev BoolSettingExt := ComposeExt BoolSettingUserExt
abbrev BoolSettingHeap := ComposeHeap BoolSettingUserExt BoolSettingUserHeap
abbrev BoolSettingVal := Jvm.JvmVal BoolSettingExt

/-- Shared Compose JVM hooks for all 5 boolean toggle setting UIs. -/
def boolSettingHooksWith
    (runInner : String → List BoolSettingVal → Jvm.JvmHeap BoolSettingExt → BoolSettingHeap →
      Option (Option BoolSettingVal × Jvm.JvmHeap BoolSettingExt × BoolSettingHeap) :=
      fun _ _ jh hp => some (none, jh, recordRecompose hp)) :
    Jvm.JvmHooks BoolSettingExt BoolSettingHeap :=
  mkComposeHooks
    (isSubtypeOf := fun a b =>
      a == b || b == "java/lang/Object" ||
      ((b == "kotlin/reflect/KFunction" || b == "kotlin/jvm/functions/Function2") &&
        (a == "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1")))
    (userCheckCast := fun cls u =>
      match u, cls with
      | .suspendBlock _, "kotlin/jvm/functions/Function2" => some (.ext (.user u))
      | _, _ => none)
    (descArity := liftedDescArity)
    (userGetStatic := fun _ cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/ui/settings/resources/Strings", "INSTANCE" =>
        some (.ext (.user .stringsSingleton))
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "$stable" =>
        some (.i32 0)
      | _, _ => none)
    (userInvokeInterface := fun st cls method _ _ =>
      match cls, method with
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "getPreferences" =>
        some (some (.ext (.user .prefsObj)), st.jvmHeap, st.heap)
      | _, _ => none)
    (userInvokeVirtual := fun st cls method _ _ =>
      match cls, method with
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getDisableAGSL"
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getDisableOpenGL"
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getDoNotKeepProcess"
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getEnableWindowShapeClipping"
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getCompletedClipboardWatchingOnboarding" =>
        some (some (.i32 (if st.heap.user.prefVal then 1 else 0)), st.jvmHeap, st.heap)
      | _, _ => none)
    (userInvokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1", "<init>", _
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1", "<init>", _
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1", "<init>", _
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1", "<init>", _
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1", "<init>", _ =>
        some (some (.ext (.lambda "setPrefRef" 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1", "<init>", [_, _, bVal, _]
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1", "<init>", [_, _, bVal, _]
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1", "<init>", [_, _, bVal, _]
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1", "<init>", [_, _, bVal, _]
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1", "<init>", [_, _, bVal, _] =>
        some (some (.ext (.user (.suspendBlock (if extractBool bVal then "true" else "false")))), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getDisableAGSL", _ =>
        some (some (.ext (.user (.paramStr "DisableAGSL"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getDisableOpenGL", _ =>
        some (some (.ext (.user (.paramStr "DisableOpenGL"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getDoNotKeepProcess", _ =>
        some (some (.ext (.user (.paramStr "DoNotKeepProcess"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getEnableWindowShapeClipping", _ =>
        some (some (.ext (.user (.paramStr "EnableWindowShapeClipping"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getClipboardWatchingOnboardingCompleted", _ =>
        some (some (.ext (.user (.paramStr "ClipboardWatchingOnboardingCompleted"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
          "parameterizedStringResource", [.ext (.user (.paramStr k)), _, _] =>
        some (some (.str k), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt", "LabeledSwitch",
          [labelVal, checkedVal, _, modVal, _, _, _, _, _] =>
        let lbl := (extractStr? labelVal).getD ""
        let chkStr := if extractBool checkedVal then "true" else "false"
        let node := UiNode.custom "LabeledSwitch" [("label", lbl), ("checked", chkStr)] (extractMods modVal) []
        some (none, st.jvmHeap, emitNode st.heap node)
      | "kotlinx/coroutines/BuildersKt", "launch$default", [_, _, _, .ext (.user (.suspendBlock arg)), _, _] =>
        some (some (.ext (.user .jobObj)), st.jvmHeap,
          { st.heap with user := { st.heap.user with launchedArg := some arg } })
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt", "DisableAGSLUi", [a@(.i32 _), b, c, d, e, f]
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt", "DisableOpenGLUi", [a@(.i32 _), b, c, d, e, f]
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt", "DoNotKeepProcessUi", [a@(.i32 _), b, c, d, e, f]
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt", "EnableWindowShapeClippingUi", [a@(.i32 _), b, c, d, e, f]
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt", "ClipboardWatchingOnboardingCompletedUi", [a@(.i32 _), b, c, d, e, f] =>
        runInner cls [a, b, c, d, e, f] st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt", "DisableAGSLUi", _
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt", "DisableOpenGLUi", _
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt", "DoNotKeepProcessUi", _
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt", "EnableWindowShapeClippingUi", _
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt", "ClipboardWatchingOnboardingCompletedUi", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap)
      | _, _, _ => none)

/-- Base hooks for stateless boolean setting UIs and recomposition lambdas. -/
def boolSettingHooks : Jvm.JvmHooks BoolSettingExt BoolSettingHeap :=
  boolSettingHooksWith

/-- Wrapper hooks dispatching outer context-receiver composables directly to their real lifted `*_1_prog` bytecode. -/
def boolSettingWrapperHooks : Jvm.JvmHooks BoolSettingExt BoolSettingHeap :=
  boolSettingHooksWith fun cls args jh hp =>
    match cls with
    | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt" =>
      evalLiftedVoidStatic boolSettingHooks 320 DisableAGSLUiKt_DisableAGSLUi_1_prog args jh hp
    | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt" =>
      evalLiftedVoidStatic boolSettingHooks 320 DisableOpenGLUiKt_DisableOpenGLUi_1_prog args jh hp
    | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt" =>
      evalLiftedVoidStatic boolSettingHooks 320 DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_prog args jh hp
    | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt" =>
      evalLiftedVoidStatic boolSettingHooks 320 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_prog args jh hp
    | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt" =>
      evalLiftedVoidStatic boolSettingHooks 320
        ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_prog args jh hp
    | _ => none

/-- `DisableAGSLUi`: emits `LabeledSwitch("DisableAGSL", checked = v)`, faithfully launches `v`, and delegates wrapper end-to-end. -/
theorem disableAGSLUi_all_equiv (v : Bool) :
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 320 DisableAGSLUiKt_DisableAGSLUi_1_prog
        (initComposeState [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "set" 0)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) = some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.custom "LabeledSwitch" [("label", "DisableAGSL"), ("checked", if v then "true" else "false")] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 40 DisableAGSLUiKt_DisableAGSLUi_lambda_2_0_prog
        (initComposeState [(0, .ext .coroutineScope), (1, .ext (.lambda "set" 0)), (2, .i32 (if v then 1 else 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedArg = some (if v then "true" else "false")) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingWrapperHooks 220 DisableAGSLUiKt_DisableAGSLUi_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)] { user := { prefVal := v } }) = some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.custom "LabeledSwitch" [("label", "DisableAGSL"), ("checked", if v then "true" else "false")] [] []]) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 DisableAGSLUiKt_DisableAGSLUi_lambda_1_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 DisableAGSLUiKt_DisableAGSLUi_lambda_3_prog
        (initComposeState [(0, .i32 1), (1, .ext (.lambda "set" 0)), (2, .ext (.modifier [])),
          (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) := by
  cases v <;> exact ⟨runComposeUi_ui_and_updateScope (sk := false) rfl rfl, ⟨_, rfl, rfl⟩,
    runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- `DisableOpenGLUi`: emits `LabeledSwitch("DisableOpenGL", checked = v)`, faithfully launches `v`, and delegates wrapper end-to-end. -/
theorem disableOpenGLUi_all_equiv (v : Bool) :
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 320 DisableOpenGLUiKt_DisableOpenGLUi_1_prog
        (initComposeState [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "set" 0)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) = some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.custom "LabeledSwitch" [("label", "DisableOpenGL"), ("checked", if v then "true" else "false")] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 40 DisableOpenGLUiKt_DisableOpenGLUi_lambda_2_0_prog
        (initComposeState [(0, .ext .coroutineScope), (1, .ext (.lambda "set" 0)), (2, .i32 (if v then 1 else 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedArg = some (if v then "true" else "false")) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingWrapperHooks 220 DisableOpenGLUiKt_DisableOpenGLUi_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)] { user := { prefVal := v } }) = some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.custom "LabeledSwitch" [("label", "DisableOpenGL"), ("checked", if v then "true" else "false")] [] []]) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 DisableOpenGLUiKt_DisableOpenGLUi_lambda_1_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 DisableOpenGLUiKt_DisableOpenGLUi_lambda_3_prog
        (initComposeState [(0, .i32 1), (1, .ext (.lambda "set" 0)), (2, .ext (.modifier [])),
          (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) := by
  cases v <;> exact ⟨runComposeUi_ui_and_updateScope (sk := false) rfl rfl, ⟨_, rfl, rfl⟩,
    runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- `DoNotKeepProcessUi`: emits `LabeledSwitch("DoNotKeepProcess", checked = v)`, faithfully launches `v`, and delegates wrapper end-to-end. -/
theorem doNotKeepProcessUi_all_equiv (v : Bool) :
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 320 DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_prog
        (initComposeState [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "set" 0)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) = some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.custom "LabeledSwitch" [("label", "DoNotKeepProcess"), ("checked", if v then "true" else "false")] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 40 DoNotKeepProcessUiKt_DoNotKeepProcessUi_lambda_2_0_prog
        (initComposeState [(0, .ext .coroutineScope), (1, .ext (.lambda "set" 0)), (2, .i32 (if v then 1 else 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedArg = some (if v then "true" else "false")) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingWrapperHooks 220 DoNotKeepProcessUiKt_DoNotKeepProcessUi_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)] { user := { prefVal := v } }) = some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.custom "LabeledSwitch" [("label", "DoNotKeepProcess"), ("checked", if v then "true" else "false")] [] []]) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 DoNotKeepProcessUiKt_DoNotKeepProcessUi_lambda_1_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 DoNotKeepProcessUiKt_DoNotKeepProcessUi_lambda_3_prog
        (initComposeState [(0, .i32 1), (1, .ext (.lambda "set" 0)), (2, .ext (.modifier [])),
          (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) := by
  cases v <;> exact ⟨runComposeUi_ui_and_updateScope (sk := false) rfl rfl, ⟨_, rfl, rfl⟩,
    runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- `EnableWindowShapeClippingUi`: emits `LabeledSwitch("EnableWindowShapeClipping", checked = v)`, faithfully launches `v`, and delegates wrapper end-to-end. -/
theorem enableWindowShapeClippingUi_all_equiv (v : Bool) :
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 320 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_prog
        (initComposeState [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "set" 0)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) = some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.custom "LabeledSwitch" [("label", "EnableWindowShapeClipping"), ("checked", if v then "true" else "false")] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 40 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_lambda_2_0_prog
        (initComposeState [(0, .ext .coroutineScope), (1, .ext (.lambda "set" 0)), (2, .i32 (if v then 1 else 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedArg = some (if v then "true" else "false")) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingWrapperHooks 220 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)] { user := { prefVal := v } }) = some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.custom "LabeledSwitch" [("label", "EnableWindowShapeClipping"), ("checked", if v then "true" else "false")] [] []]) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_lambda_1_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_lambda_3_prog
        (initComposeState [(0, .i32 1), (1, .ext (.lambda "set" 0)), (2, .ext (.modifier [])),
          (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) := by
  cases v <;> exact ⟨runComposeUi_ui_and_updateScope (sk := false) rfl rfl, ⟨_, rfl, rfl⟩,
    runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- `ClipboardWatchingOnboardingCompletedUi`: emits `LabeledSwitch("ClipboardWatchingOnboardingCompleted", checked = v)`, faithfully launches `v`, and delegates wrapper end-to-end. -/
theorem clipboardOnboardingUi_all_equiv (v : Bool) :
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 320 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_prog
        (initComposeState [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "set" 0)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) = some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.custom "LabeledSwitch" [("label", "ClipboardWatchingOnboardingCompleted"), ("checked", if v then "true" else "false")] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 40 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_lambda_2_0_prog
        (initComposeState [(0, .ext .coroutineScope), (1, .ext (.lambda "set" 0)), (2, .i32 (if v then 1 else 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedArg = some (if v then "true" else "false")) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingWrapperHooks 220 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)] { user := { prefVal := v } }) = some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.custom "LabeledSwitch" [("label", "ClipboardWatchingOnboardingCompleted"), ("checked", if v then "true" else "false")] [] []]) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_lambda_1_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_lambda_3_prog
        (initComposeState [(0, .i32 1), (1, .ext (.lambda "set" 0)), (2, .ext (.modifier [])),
          (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) := by
  cases v <;> exact ⟨runComposeUi_ui_and_updateScope (sk := false) rfl rfl, ⟨_, rfl, rfl⟩,
    runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

end UiSettings.KotlinJvmVerification

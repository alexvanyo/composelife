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
  | suspendBlock (setter : String) (arg : String)
  | jobObj
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap tracking each of the 5 boolean preferences independently plus launched setter/value. -/
structure BoolSettingUserHeap where
  disableAGSL : Bool := false
  disableOpenGL : Bool := false
  doNotKeepProcess : Bool := false
  enableWindowShapeClipping : Bool := false
  completedClipboardWatchingOnboarding : Bool := false
  launchedSetter : Option String := none
  launchedArg : Option String := none
  deriving DecidableEq, Repr, Inhabited

abbrev BoolSettingExt := ComposeExt BoolSettingUserExt
abbrev BoolSettingHeap := ComposeHeap BoolSettingUserExt BoolSettingUserHeap
abbrev BoolSettingVal := Jvm.JvmVal BoolSettingExt

def disableAGSLOnCheckedSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt.DisableAGSLUi$lambda$2$0:(Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;Z)Lkotlin/Unit;"

def disableOpenGLOnCheckedSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt.DisableOpenGLUi$lambda$2$0:(Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;Z)Lkotlin/Unit;"

def doNotKeepProcessOnCheckedSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt.DoNotKeepProcessUi$lambda$2$0:(Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;Z)Lkotlin/Unit;"

def enableWindowShapeClippingOnCheckedSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt.EnableWindowShapeClippingUi$lambda$2$0:(Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;Z)Lkotlin/Unit;"

def clipboardOnboardingOnCheckedSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt.ClipboardWatchingOnboardingCompletedUi$lambda$2$0:(Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;Z)Lkotlin/Unit;"

/-- Shared Compose JVM hooks for all 5 boolean toggle setting UIs.
    Each preference getter reads its own dedicated field in `BoolSettingUserHeap`, each `$1$1` setter
    reference carries a distinct tag, `LabeledSwitch` records its `onCheckedChange` callback target,
    and `recordRecompose` captures exact argument lists. -/
def boolSettingHooksWith
    (runInner : String → List BoolSettingVal → Jvm.JvmHeap BoolSettingExt → BoolSettingHeap →
      Option (Option BoolSettingVal × Jvm.JvmHeap BoolSettingExt × BoolSettingHeap) :=
      fun _ args jh hp => some (none, jh, recordRecompose hp args)) :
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
      | .suspendBlock _ _, "kotlin/jvm/functions/Function2" => some (.ext (.user u))
      | _, _ => none)
    (descArity := liftedDescArity)
    (userGetStatic := fun _ cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/ui/settings/resources/Strings", "INSTANCE" =>
        some (.ext (.user .stringsSingleton))
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "$stable" =>
        some (.i32 0)
      | _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "getPreferences",
          [.ext (.user .prefsHolder)] =>
        some (some (.ext (.user .prefsObj)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getDisableAGSL",
          [.ext (.user .prefsObj)] =>
        some (some (.i32 (if st.heap.user.disableAGSL then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getDisableOpenGL",
          [.ext (.user .prefsObj)] =>
        some (some (.i32 (if st.heap.user.disableOpenGL then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getDoNotKeepProcess",
          [.ext (.user .prefsObj)] =>
        some (some (.i32 (if st.heap.user.doNotKeepProcess then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getEnableWindowShapeClipping",
          [.ext (.user .prefsObj)] =>
        some (some (.i32 (if st.heap.user.enableWindowShapeClipping then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getCompletedClipboardWatchingOnboarding",
          [.ext (.user .prefsObj)] =>
        some (some (.i32 (if st.heap.user.completedClipboardWatchingOnboarding then 1 else 0)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1", "<init>", _ =>
        some (some (.ext (.lambda "setDisableAGSL" 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1", "<init>", _ =>
        some (some (.ext (.lambda "setDisableOpenGL" 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1", "<init>", _ =>
        some (some (.ext (.lambda "setDoNotKeepProcess" 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1", "<init>", _ =>
        some (some (.ext (.lambda "setEnableWindowShapeClipping" 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1", "<init>", _ =>
        some (some (.ext (.lambda "setCompletedClipboardWatchingOnboarding" 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1", "<init>", [_, setVal, bVal, _]
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1", "<init>", [_, setVal, bVal, _]
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1", "<init>", [_, setVal, bVal, _]
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1", "<init>", [_, setVal, bVal, _]
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1", "<init>", [_, setVal, bVal, _] =>
        match extractStr? setVal, extractBool? bVal with
        | some setterStr, some b =>
          some (some (.ext (.user (.suspendBlock setterStr (if b then "true" else "false")))), st.jvmHeap, st.heap)
        | _, _ => none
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
          [labelVal, checkedVal, cbVal, modVal, _, _, _, _, _] =>
        match extractStr? labelVal, extractBool? checkedVal, extractStr? cbVal, extractMods? modVal with
        | some lbl, some chk, some cbStr, some ms =>
          let chkStr := if chk then "true" else "false"
          let node := UiNode.custom "LabeledSwitch"
            [("label", lbl), ("checked", chkStr), ("onCheckedChange", cbStr)] ms []
          some (none, st.jvmHeap, emitNode st.heap node)
        | _, _, _, _ => none
      | "kotlinx/coroutines/BuildersKt", "launch$default",
          [.ext .coroutineScope, _, _, .ext (.user (.suspendBlock setter arg)), _, _] =>
        some (some (.ext (.user .jobObj)), st.jvmHeap,
          { st.heap with user := { st.heap.user with launchedSetter := some setter, launchedArg := some arg } })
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
        some (none, st.jvmHeap, recordRecompose st.heap args)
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

/-- `DisableAGSLUi`: reads ONLY `disableAGSL` (even when all 4 other preferences are `!v`), emits `LabeledSwitch`
    with exact `onCheckedChange` callback, faithfully launches `(setDisableAGSL, v)`, and forwards exact recompose args. -/
theorem disableAGSLUi_all_equiv (v : Bool) (changed defMask : UInt32) :
    let uHeap : BoolSettingUserHeap :=
      { disableAGSL := v, disableOpenGL := !v, doNotKeepProcess := !v,
        enableWindowShapeClipping := !v, completedClipboardWatchingOnboarding := !v }
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 320 DisableAGSLUiKt_DisableAGSLUi_1_prog
        (initComposeState [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "setDisableAGSL" 0)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) = some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "LabeledSwitch"
          [("label", "DisableAGSL"), ("checked", if v then "true" else "false"),
           ("onCheckedChange", disableAGSLOnCheckedSig)] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 40 DisableAGSLUiKt_DisableAGSLUi_lambda_2_0_prog
        (initComposeState [(0, .ext .coroutineScope), (1, .ext (.lambda "setDisableAGSL" 0)), (2, .i32 (if v then 1 else 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedSetter = some "setDisableAGSL" ∧
      endSt.heap.user.launchedArg = some (if v then "true" else "false")) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingWrapperHooks 220 DisableAGSLUiKt_DisableAGSLUi_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)] { user := uHeap }) = some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "LabeledSwitch"
          [("label", "DisableAGSL"), ("checked", if v then "true" else "false"),
           ("onCheckedChange", disableAGSLOnCheckedSig)] [] []]) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 DisableAGSLUiKt_DisableAGSLUi_lambda_1_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user .prefsHolder), .ext (.user .composeLifePrefs), .ext (.modifier []),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 DisableAGSLUiKt_DisableAGSLUi_lambda_3_prog
        (initComposeState [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "setDisableAGSL" 0)), (2, .ext (.modifier [])),
          (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.i32 (if v then 1 else 0), .ext (.lambda "setDisableAGSL" 0), .ext (.modifier []),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) := by
  cases v <;> exact ⟨runComposeUi_ui_and_updateScope (sk := false) rfl rfl, ⟨_, rfl, rfl, rfl⟩,
    runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- `DisableOpenGLUi`: reads ONLY `disableOpenGL`, emits `LabeledSwitch` with exact callback, and forwards recompose args. -/
theorem disableOpenGLUi_all_equiv (v : Bool) (changed defMask : UInt32) :
    let uHeap : BoolSettingUserHeap :=
      { disableAGSL := !v, disableOpenGL := v, doNotKeepProcess := !v,
        enableWindowShapeClipping := !v, completedClipboardWatchingOnboarding := !v }
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 320 DisableOpenGLUiKt_DisableOpenGLUi_1_prog
        (initComposeState [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "setDisableOpenGL" 0)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) = some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "LabeledSwitch"
          [("label", "DisableOpenGL"), ("checked", if v then "true" else "false"),
           ("onCheckedChange", disableOpenGLOnCheckedSig)] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 40 DisableOpenGLUiKt_DisableOpenGLUi_lambda_2_0_prog
        (initComposeState [(0, .ext .coroutineScope), (1, .ext (.lambda "setDisableOpenGL" 0)), (2, .i32 (if v then 1 else 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedSetter = some "setDisableOpenGL" ∧
      endSt.heap.user.launchedArg = some (if v then "true" else "false")) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingWrapperHooks 220 DisableOpenGLUiKt_DisableOpenGLUi_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)] { user := uHeap }) = some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "LabeledSwitch"
          [("label", "DisableOpenGL"), ("checked", if v then "true" else "false"),
           ("onCheckedChange", disableOpenGLOnCheckedSig)] [] []]) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 DisableOpenGLUiKt_DisableOpenGLUi_lambda_1_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user .prefsHolder), .ext (.user .composeLifePrefs), .ext (.modifier []),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 DisableOpenGLUiKt_DisableOpenGLUi_lambda_3_prog
        (initComposeState [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "setDisableOpenGL" 0)), (2, .ext (.modifier [])),
          (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.i32 (if v then 1 else 0), .ext (.lambda "setDisableOpenGL" 0), .ext (.modifier []),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) := by
  cases v <;> exact ⟨runComposeUi_ui_and_updateScope (sk := false) rfl rfl, ⟨_, rfl, rfl, rfl⟩,
    runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- `DoNotKeepProcessUi`: reads ONLY `doNotKeepProcess`, emits `LabeledSwitch` with exact callback, and forwards recompose args. -/
theorem doNotKeepProcessUi_all_equiv (v : Bool) (changed defMask : UInt32) :
    let uHeap : BoolSettingUserHeap :=
      { disableAGSL := !v, disableOpenGL := !v, doNotKeepProcess := v,
        enableWindowShapeClipping := !v, completedClipboardWatchingOnboarding := !v }
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 320 DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_prog
        (initComposeState [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "setDoNotKeepProcess" 0)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) = some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "LabeledSwitch"
          [("label", "DoNotKeepProcess"), ("checked", if v then "true" else "false"),
           ("onCheckedChange", doNotKeepProcessOnCheckedSig)] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 40 DoNotKeepProcessUiKt_DoNotKeepProcessUi_lambda_2_0_prog
        (initComposeState [(0, .ext .coroutineScope), (1, .ext (.lambda "setDoNotKeepProcess" 0)), (2, .i32 (if v then 1 else 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedSetter = some "setDoNotKeepProcess" ∧
      endSt.heap.user.launchedArg = some (if v then "true" else "false")) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingWrapperHooks 220 DoNotKeepProcessUiKt_DoNotKeepProcessUi_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)] { user := uHeap }) = some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "LabeledSwitch"
          [("label", "DoNotKeepProcess"), ("checked", if v then "true" else "false"),
           ("onCheckedChange", doNotKeepProcessOnCheckedSig)] [] []]) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 DoNotKeepProcessUiKt_DoNotKeepProcessUi_lambda_1_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user .prefsHolder), .ext (.user .composeLifePrefs), .ext (.modifier []),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 DoNotKeepProcessUiKt_DoNotKeepProcessUi_lambda_3_prog
        (initComposeState [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "setDoNotKeepProcess" 0)), (2, .ext (.modifier [])),
          (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.i32 (if v then 1 else 0), .ext (.lambda "setDoNotKeepProcess" 0), .ext (.modifier []),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) := by
  cases v <;> exact ⟨runComposeUi_ui_and_updateScope (sk := false) rfl rfl, ⟨_, rfl, rfl, rfl⟩,
    runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- `EnableWindowShapeClippingUi`: reads ONLY `enableWindowShapeClipping`, emits `LabeledSwitch` with exact callback, and forwards recompose args. -/
theorem enableWindowShapeClippingUi_all_equiv (v : Bool) (changed defMask : UInt32) :
    let uHeap : BoolSettingUserHeap :=
      { disableAGSL := !v, disableOpenGL := !v, doNotKeepProcess := !v,
        enableWindowShapeClipping := v, completedClipboardWatchingOnboarding := !v }
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 320 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_prog
        (initComposeState [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "setEnableWindowShapeClipping" 0)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) = some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "LabeledSwitch"
          [("label", "EnableWindowShapeClipping"), ("checked", if v then "true" else "false"),
           ("onCheckedChange", enableWindowShapeClippingOnCheckedSig)] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 40 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_lambda_2_0_prog
        (initComposeState [(0, .ext .coroutineScope), (1, .ext (.lambda "setEnableWindowShapeClipping" 0)), (2, .i32 (if v then 1 else 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedSetter = some "setEnableWindowShapeClipping" ∧
      endSt.heap.user.launchedArg = some (if v then "true" else "false")) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingWrapperHooks 220 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)] { user := uHeap }) = some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "LabeledSwitch"
          [("label", "EnableWindowShapeClipping"), ("checked", if v then "true" else "false"),
           ("onCheckedChange", enableWindowShapeClippingOnCheckedSig)] [] []]) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_lambda_1_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user .prefsHolder), .ext (.user .composeLifePrefs), .ext (.modifier []),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_lambda_3_prog
        (initComposeState [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "setEnableWindowShapeClipping" 0)), (2, .ext (.modifier [])),
          (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.i32 (if v then 1 else 0), .ext (.lambda "setEnableWindowShapeClipping" 0), .ext (.modifier []),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) := by
  cases v <;> exact ⟨runComposeUi_ui_and_updateScope (sk := false) rfl rfl, ⟨_, rfl, rfl, rfl⟩,
    runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- `ClipboardWatchingOnboardingCompletedUi`: reads ONLY `completedClipboardWatchingOnboarding`, emits `LabeledSwitch` with exact callback, and forwards recompose args. -/
theorem clipboardOnboardingUi_all_equiv (v : Bool) (changed defMask : UInt32) :
    let uHeap : BoolSettingUserHeap :=
      { disableAGSL := !v, disableOpenGL := !v, doNotKeepProcess := !v,
        enableWindowShapeClipping := !v, completedClipboardWatchingOnboarding := v }
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 320 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_prog
        (initComposeState [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "setCompletedClipboardWatchingOnboarding" 0)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) = some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "LabeledSwitch"
          [("label", "ClipboardWatchingOnboardingCompleted"), ("checked", if v then "true" else "false"),
           ("onCheckedChange", clipboardOnboardingOnCheckedSig)] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 40 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_lambda_2_0_prog
        (initComposeState [(0, .ext .coroutineScope), (1, .ext (.lambda "setCompletedClipboardWatchingOnboarding" 0)), (2, .i32 (if v then 1 else 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedSetter = some "setCompletedClipboardWatchingOnboarding" ∧
      endSt.heap.user.launchedArg = some (if v then "true" else "false")) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingWrapperHooks 220 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .ext .composer), (4, .i32 0), (5, .i32 0)] { user := uHeap }) = some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "LabeledSwitch"
          [("label", "ClipboardWatchingOnboardingCompleted"), ("checked", if v then "true" else "false"),
           ("onCheckedChange", clipboardOnboardingOnCheckedSig)] [] []]) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_lambda_1_prog
        (initComposeState [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)), (2, .ext (.modifier [])),
          (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user .prefsHolder), .ext (.user .composeLifePrefs), .ext (.modifier []),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) ∧
    (∃ endSt,
      Jvm.runJvmRes boolSettingHooks 30 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_lambda_3_prog
        (initComposeState [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "setCompletedClipboardWatchingOnboarding" 0)), (2, .ext (.modifier [])),
          (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.i32 (if v then 1 else 0), .ext (.lambda "setCompletedClipboardWatchingOnboarding" 0), .ext (.modifier []),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) := by
  cases v <;> exact ⟨runComposeUi_ui_and_updateScope (sk := false) rfl rfl, ⟨_, rfl, rfl, rfl⟩,
    runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-! ### Slot-table recomposition skipping soundness for all 5 boolean settings UIs -/

private def boolToggleInitState (setterName : String) (v : Bool)
    (hp : BoolSettingHeap := { user := default }) (jh : Jvm.JvmHeap BoolSettingExt := {}) :
    Jvm.JvmState BoolSettingExt BoolSettingHeap :=
  initComposeState
    [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda setterName 0)),
     (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
    hp jh

private def runBoolToggleSkip (prog : List Jvm.JvmInstr) (setterName : String) (v : Bool) :
    Option (BoolSettingVal × BoolSettingVal × Bool × List UiNode) :=
  match Jvm.runJvmResFast boolSettingHooks 320 prog 0 prog (boolToggleInitState setterName v) with
  | none => none
  | some (r1, st1) =>
    match Jvm.runJvmResFast boolSettingHooks 320 prog 0 prog
        (boolToggleInitState setterName v (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => none
    | some (r2, st2) => some (r1, r2, st2.heap.skipped, st2.heap.rootNodes)

private theorem boolToggleSkip_of_eval (prog : List Jvm.JvmInstr) (setterName : String) (v : Bool)
    (heval : runBoolToggleSkip prog setterName v = some (.unit, .unit, true, [])) :
    ∃ st1 st2,
      Jvm.runJvmRes boolSettingHooks 320 prog (boolToggleInitState setterName v) = some (.unit, st1) ∧
      Jvm.runJvmRes boolSettingHooks 320 prog
        (boolToggleInitState setterName v (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  unfold runBoolToggleSkip at heval
  cases h1 : Jvm.runJvmResFast boolSettingHooks 320 prog 0 prog (boolToggleInitState setterName v) with
  | none => simp [h1] at heval
  | some p1 =>
    cases p1 with
    | mk r1 st1 =>
      simp only [h1] at heval
      cases h2 : Jvm.runJvmResFast boolSettingHooks 320 prog 0 prog
          (boolToggleInitState setterName v (beginRecomposeHeap st1.heap) st1.jvmHeap) with
      | none => simp [h2] at heval
      | some p2 =>
        cases p2 with
        | mk r2 st2 =>
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, hsk, hn⟩
          exact ⟨st1, st2,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h2, hsk, hn⟩

private theorem disableAGSLSkip_false :
    runBoolToggleSkip DisableAGSLUiKt_DisableAGSLUi_1_prog "setDisableAGSL" false =
      some (.unit, .unit, true, []) := rfl

private theorem disableAGSLSkip_true :
    runBoolToggleSkip DisableAGSLUiKt_DisableAGSLUi_1_prog "setDisableAGSL" true =
      some (.unit, .unit, true, []) := rfl

/-- 2-pass slot-table recomposition skipping soundness for `DisableAGSLUi`. -/
theorem disableAGSLUi_skipping_soundness (v : Bool) :
    ∃ st1 st2,
      Jvm.runJvmRes boolSettingHooks 320 DisableAGSLUiKt_DisableAGSLUi_1_prog
        (boolToggleInitState "setDisableAGSL" v) = some (.unit, st1) ∧
      Jvm.runJvmRes boolSettingHooks 320 DisableAGSLUiKt_DisableAGSLUi_1_prog
        (boolToggleInitState "setDisableAGSL" v (beginRecomposeHeap st1.heap) st1.jvmHeap) =
        some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  cases v
  · exact boolToggleSkip_of_eval _ _ false disableAGSLSkip_false
  · exact boolToggleSkip_of_eval _ _ true disableAGSLSkip_true

private theorem disableOpenGLSkip_false :
    runBoolToggleSkip DisableOpenGLUiKt_DisableOpenGLUi_1_prog "setDisableOpenGL" false =
      some (.unit, .unit, true, []) := rfl

private theorem disableOpenGLSkip_true :
    runBoolToggleSkip DisableOpenGLUiKt_DisableOpenGLUi_1_prog "setDisableOpenGL" true =
      some (.unit, .unit, true, []) := rfl

/-- 2-pass slot-table recomposition skipping soundness for `DisableOpenGLUi`. -/
theorem disableOpenGLUi_skipping_soundness (v : Bool) :
    ∃ st1 st2,
      Jvm.runJvmRes boolSettingHooks 320 DisableOpenGLUiKt_DisableOpenGLUi_1_prog
        (boolToggleInitState "setDisableOpenGL" v) = some (.unit, st1) ∧
      Jvm.runJvmRes boolSettingHooks 320 DisableOpenGLUiKt_DisableOpenGLUi_1_prog
        (boolToggleInitState "setDisableOpenGL" v (beginRecomposeHeap st1.heap) st1.jvmHeap) =
        some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  cases v
  · exact boolToggleSkip_of_eval _ _ false disableOpenGLSkip_false
  · exact boolToggleSkip_of_eval _ _ true disableOpenGLSkip_true

private theorem doNotKeepProcessSkip_false :
    runBoolToggleSkip DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_prog "setDoNotKeepProcess" false =
      some (.unit, .unit, true, []) := rfl

private theorem doNotKeepProcessSkip_true :
    runBoolToggleSkip DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_prog "setDoNotKeepProcess" true =
      some (.unit, .unit, true, []) := rfl

/-- 2-pass slot-table recomposition skipping soundness for `DoNotKeepProcessUi`. -/
theorem doNotKeepProcessUi_skipping_soundness (v : Bool) :
    ∃ st1 st2,
      Jvm.runJvmRes boolSettingHooks 320 DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_prog
        (boolToggleInitState "setDoNotKeepProcess" v) = some (.unit, st1) ∧
      Jvm.runJvmRes boolSettingHooks 320 DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_prog
        (boolToggleInitState "setDoNotKeepProcess" v (beginRecomposeHeap st1.heap) st1.jvmHeap) =
        some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  cases v
  · exact boolToggleSkip_of_eval _ _ false doNotKeepProcessSkip_false
  · exact boolToggleSkip_of_eval _ _ true doNotKeepProcessSkip_true

private theorem enableWindowShapeClippingSkip_false :
    runBoolToggleSkip EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_prog
      "setEnableWindowShapeClipping" false = some (.unit, .unit, true, []) := rfl

private theorem enableWindowShapeClippingSkip_true :
    runBoolToggleSkip EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_prog
      "setEnableWindowShapeClipping" true = some (.unit, .unit, true, []) := rfl

/-- 2-pass slot-table recomposition skipping soundness for `EnableWindowShapeClippingUi`. -/
theorem enableWindowShapeClippingUi_skipping_soundness (v : Bool) :
    ∃ st1 st2,
      Jvm.runJvmRes boolSettingHooks 320 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_prog
        (boolToggleInitState "setEnableWindowShapeClipping" v) = some (.unit, st1) ∧
      Jvm.runJvmRes boolSettingHooks 320 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_prog
        (boolToggleInitState "setEnableWindowShapeClipping" v (beginRecomposeHeap st1.heap) st1.jvmHeap) =
        some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  cases v
  · exact boolToggleSkip_of_eval _ _ false enableWindowShapeClippingSkip_false
  · exact boolToggleSkip_of_eval _ _ true enableWindowShapeClippingSkip_true

private theorem clipboardOnboardingSkip_false :
    runBoolToggleSkip ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_prog
      "setCompletedClipboardWatchingOnboarding" false = some (.unit, .unit, true, []) := rfl

private theorem clipboardOnboardingSkip_true :
    runBoolToggleSkip ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_prog
      "setCompletedClipboardWatchingOnboarding" true = some (.unit, .unit, true, []) := rfl

/-- 2-pass slot-table recomposition skipping soundness for `ClipboardWatchingOnboardingCompletedUi`. -/
theorem clipboardOnboardingUi_skipping_soundness (v : Bool) :
    ∃ st1 st2,
      Jvm.runJvmRes boolSettingHooks 320
        ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_prog
        (boolToggleInitState "setCompletedClipboardWatchingOnboarding" v) = some (.unit, st1) ∧
      Jvm.runJvmRes boolSettingHooks 320
        ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_prog
        (boolToggleInitState "setCompletedClipboardWatchingOnboarding" v
          (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  cases v
  · exact boolToggleSkip_of_eval _ _ false clipboardOnboardingSkip_false
  · exact boolToggleSkip_of_eval _ _ true clipboardOnboardingSkip_true

end UiSettings.KotlinJvmVerification

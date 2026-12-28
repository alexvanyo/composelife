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
  | coroutineSuspended
  | resultFailure
  | continuation
  | kfunc2 (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap tracking each of the 5 boolean preferences independently plus launched/applied setter and value. -/
structure BoolSettingUserHeap where
  disableAGSL : Bool := false
  disableOpenGL : Bool := false
  doNotKeepProcess : Bool := false
  enableWindowShapeClipping : Bool := false
  completedClipboardWatchingOnboarding : Bool := false
  launchedSetter : Option String := none
  launchedArg : Option String := none
  appliedSetter : Option String := none
  appliedArg : Option String := none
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

private def boolSettingDescArity (_cls method desc : String) : Option Nat :=
  match method with
  | "isTraceInProgress" | "traceEventEnd" | "getEmpty" | "rememberedValue"
  | "endRestartGroup" | "skipToGroupEnd" | "getPreferences" | "booleanValue"
  | "getCOROUTINE_SUSPENDED" | "getCompletedClipboardWatchingOnboarding" => some 0
  | "startRestartGroup" | "changed" | "changedInstance" | "updateRememberedValue"
  | "sourceInformationMarkerEnd" | "updateScope" | "updateChangedFlags"
  | "throwOnFailure" | "invokeSuspend" | "boxBoolean" | "valueOf"
  | "getClipboardWatchingOnboardingCompleted" => some 1
  | "checkNotNullParameter" | "sourceInformation" | "shouldExecute"
  | "createCompositionCoroutineScope" | "invoke" | "create" => some 2
  | "sourceInformationMarkerStart" | "parameterizedStringResource"
  | "setDisabledAGSL" | "setDisableOpenGL" | "setDoNotKeepProcess"
  | "setEnableWindowShapeClipping" | "setCompletedClipboardWatchingOnboarding" => some 3
  | "traceEventStart" => some 4
  | "DisableAGSLUi" | "DisableOpenGLUi" | "DoNotKeepProcessUi"
  | "EnableWindowShapeClippingUi" | "ClipboardWatchingOnboardingCompletedUi"
  | "launch$default" | "wrapContinuation" => some 6
  | "LabeledSwitch" => some 9
  | "getDisableAGSL" | "getDisableOpenGL" | "getDoNotKeepProcess"
  | "getEnableWindowShapeClipping" => some (if desc == "()Z" then 0 else 1)
  | "<init>" =>
    if desc == "(Ljava/lang/Object;)V" || desc == "(Ljava/lang/String;)V" then some 1
    else if desc == "(ILkotlin/coroutines/Continuation;)V" then some 2
    else if desc == "(Lkotlin/jvm/functions/Function2;ZLkotlin/coroutines/Continuation;)V" then some 3
    else some 6
  | "LambdaMetafactory" =>
    if _cls == "<invokedynamic-packed>" then
      some (if desc == "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;)Lkotlin/jvm/functions/Function1;"
            then 33 else 82)
    else none
  | _ => none

/-- Shared Compose JVM hooks for all 5 boolean toggle setting UIs.
    Each preference getter reads its own dedicated field in `BoolSettingUserHeap`, each `$1$1` setter
    reference carries a distinct tag, `LabeledSwitch` records its `onCheckedChange` callback target,
    and `recordRecompose` captures exact argument lists. -/
def boolSettingHooksWith
    (runInner : String → List BoolSettingVal → Jvm.JvmHeap BoolSettingExt → BoolSettingHeap →
      Option (Option BoolSettingVal × Jvm.JvmHeap BoolSettingExt × BoolSettingHeap) :=
      fun _ args jh hp => some (none, jh, recordRecompose hp args))
    (suspendResult : Bool := false) :
    Jvm.JvmHooks BoolSettingExt BoolSettingHeap :=
  let h0 : Jvm.JvmHooks BoolSettingExt BoolSettingHeap := mkComposeHooks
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
         a == "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1")) ||
      (b == "kotlin/coroutines/Continuation" &&
        (a == "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1")))
    (userCheckCast := fun cls u =>
      match u, cls with
      | .suspendBlock _ _, "kotlin/jvm/functions/Function2" => some (.ext (.user u))
      | .kfunc2 _, "kotlin/reflect/KFunction"
      | .kfunc2 _, "kotlin/jvm/functions/Function2" => some (.ext (.user u))
      | .composeLifePrefs, "com/alexvanyo/composelife/preferences/ComposeLifePreferences" => some (.ext (.user u))
      | .continuation, "kotlin/coroutines/Continuation" => some (.ext (.user u))
      | _, _ => none)
    (descArity := boolSettingDescArity)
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
      | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>", [.heapRef _, .i32 _, _] =>
        some (none, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1", "<init>",
          [recv, .ext (.user .composeLifePrefs)] =>
        if recv.isRef && !recv.isNull then
          some (some (.ext (.user (.kfunc2 "setDisableAGSL"))), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1", "<init>",
          [recv, .ext (.user .composeLifePrefs)] =>
        if recv.isRef && !recv.isNull then
          some (some (.ext (.user (.kfunc2 "setDisableOpenGL"))), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1", "<init>",
          [recv, .ext (.user .composeLifePrefs)] =>
        if recv.isRef && !recv.isNull then
          some (some (.ext (.user (.kfunc2 "setDoNotKeepProcess"))), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1", "<init>",
          [recv, .ext (.user .composeLifePrefs)] =>
        if recv.isRef && !recv.isNull then
          some (some (.ext (.user (.kfunc2 "setEnableWindowShapeClipping"))), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1", "<init>",
          [recv, .ext (.user .composeLifePrefs)] =>
        if recv.isRef && !recv.isNull then
          some (some (.ext (.user (.kfunc2 "setCompletedClipboardWatchingOnboarding"))), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1", "<init>", [recv, setVal, bVal, comp]
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1", "<init>", [recv, setVal, bVal, comp]
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1", "<init>", [recv, setVal, bVal, comp]
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1", "<init>", [recv, setVal, bVal, comp]
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1", "<init>", [recv, setVal, bVal, comp] =>
        if !recv.isRef || recv.isNull || !comp.isNull then none
        else
          let setter? := match setVal with | .ext (.user (.kfunc2 s)) => some s | _ => extractStr? setVal
          match setter?, extractBool? bVal with
          | some setterStr, some b =>
            some (some (.ext (.user (.suspendBlock setterStr (if b then "true" else "false")))), st.jvmHeap, st.heap)
          | _, _ => none
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED", [] =>
        some (some (.ext (.user .coroutineSuspended)), st.jvmHeap, st.heap)
      | "kotlin/ResultKt", "throwOnFailure", [.ext .unitObj] =>
        some (none, st.jvmHeap, st.heap)
      | "kotlin/coroutines/jvm/internal/Boxing", "boxBoolean", [bVal] =>
        (extractBool? bVal).map fun b => (some (.boxedBool b), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt", "setDisabledAGSL",
          [.ext (.user .composeLifePrefs), bVal, cont] =>
        if !cont.isRef || cont.isNull then none
        else (extractBool? bVal).map fun b =>
          let retVal : BoolSettingVal := if suspendResult then .ext (.user .coroutineSuspended) else .ext .unitObj
          (some retVal, st.jvmHeap,
            { st.heap with user := { st.heap.user with
              appliedSetter := some "setDisabledAGSL", appliedArg := some (if b then "true" else "false") } })
      | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt", "setDisableOpenGL",
          [.ext (.user .composeLifePrefs), bVal, cont] =>
        if !cont.isRef || cont.isNull then none
        else (extractBool? bVal).map fun b =>
          let retVal : BoolSettingVal := if suspendResult then .ext (.user .coroutineSuspended) else .ext .unitObj
          (some retVal, st.jvmHeap,
            { st.heap with user := { st.heap.user with
              appliedSetter := some "setDisableOpenGL", appliedArg := some (if b then "true" else "false") } })
      | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt", "setDoNotKeepProcess",
          [.ext (.user .composeLifePrefs), bVal, cont] =>
        if !cont.isRef || cont.isNull then none
        else (extractBool? bVal).map fun b =>
          let retVal : BoolSettingVal := if suspendResult then .ext (.user .coroutineSuspended) else .ext .unitObj
          (some retVal, st.jvmHeap,
            { st.heap with user := { st.heap.user with
              appliedSetter := some "setDoNotKeepProcess", appliedArg := some (if b then "true" else "false") } })
      | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt", "setEnableWindowShapeClipping",
          [.ext (.user .composeLifePrefs), bVal, cont] =>
        if !cont.isRef || cont.isNull then none
        else (extractBool? bVal).map fun b =>
          let retVal : BoolSettingVal := if suspendResult then .ext (.user .coroutineSuspended) else .ext .unitObj
          (some retVal, st.jvmHeap,
            { st.heap with user := { st.heap.user with
              appliedSetter := some "setEnableWindowShapeClipping", appliedArg := some (if b then "true" else "false") } })
      | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt", "setCompletedClipboardWatchingOnboarding",
          [.ext (.user .composeLifePrefs), bVal, cont] =>
        if !cont.isRef || cont.isNull then none
        else (extractBool? bVal).map fun b =>
          let retVal : BoolSettingVal := if suspendResult then .ext (.user .coroutineSuspended) else .ext .unitObj
          (some retVal, st.jvmHeap,
            { st.heap with user := { st.heap.user with
              appliedSetter := some "setCompletedClipboardWatchingOnboarding", appliedArg := some (if b then "true" else "false") } })
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getDisableAGSL",
          [.ext (.user .stringsSingleton)] =>
        some (some (.ext (.user (.paramStr "DisableAGSL"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getDisableOpenGL",
          [.ext (.user .stringsSingleton)] =>
        some (some (.ext (.user (.paramStr "DisableOpenGL"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getDoNotKeepProcess",
          [.ext (.user .stringsSingleton)] =>
        some (some (.ext (.user (.paramStr "DoNotKeepProcess"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getEnableWindowShapeClipping",
          [.ext (.user .stringsSingleton)] =>
        some (some (.ext (.user (.paramStr "EnableWindowShapeClipping"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getClipboardWatchingOnboardingCompleted",
          [.ext (.user .stringsSingleton)] =>
        some (some (.ext (.user (.paramStr "ClipboardWatchingOnboardingCompleted"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
          "parameterizedStringResource", [.ext (.user (.paramStr k)), _, _] =>
        some (some (.str k), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt", "LabeledSwitch",
          [labelVal, checkedVal, cbVal, modVal, enVal, intSrcVal, .ext .composer, .i32 _, .i32 dfltMask] =>
        if (dfltMask &&& 7) != 0 then none
        else
          let mods? := if (dfltMask &&& 8) != 0 then some []
            else match modVal with | .ext (.modifier ms) => some ms | _ => none
          let en? := if (dfltMask &&& 16) != 0 then some true else extractBool? enVal
          let intOk := (dfltMask &&& 32) != 0 ||
            match intSrcVal with | .null | .ext (.interactionSource _) => true | _ => false
          if !intOk then none
          else
            match extractStr? labelVal, extractBool? checkedVal, extractStr? cbVal, mods?, en? with
            | some lbl, some chk, some cbStr, some ms, some _en =>
              let chkStr := if chk then "true" else "false"
              let node := UiNode.custom "LabeledSwitch"
                [("label", lbl), ("checked", chkStr), ("onCheckedChange", cbStr)] ms []
              some (none, st.jvmHeap, emitNode st.heap node)
            | _, _, _, _, _ => none
      | "kotlinx/coroutines/BuildersKt", "launch$default",
          [.ext .coroutineScope, _, _, .ext (.user (.suspendBlock setter arg)), .i32 mask, handler] =>
        if mask == 3 && handler.isNull then
          some (some (.ext (.user .jobObj)), st.jvmHeap,
            { st.heap with user := { st.heap.user with launchedSetter := some setter, launchedArg := some arg } })
        else none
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
    (userEqualsModeled := fun
      | .stringsSingleton => true
      | _ => false)
    (userRefEq? := fun a b =>
      match a, b with
      | .stringsSingleton, .stringsSingleton => some true
      | .coroutineSuspended, .coroutineSuspended => some true
      | .paramStr _, .paramStr _
      | .prefsHolder, .prefsHolder
      | .prefsObj, .prefsObj
      | .composeLifePrefs, .composeLifePrefs
      | .suspendBlock _ _, .suspendBlock _ _
      | .jobObj, .jobObj
      | .resultFailure, .resultFailure
      | .continuation, .continuation
      | .kfunc2 _, .kfunc2 _ => none
      | _, _ => some false)
  { h0 with
    beqRefExt := fun a b =>
      match a, b with
      | .user .coroutineSuspended, .unitObj | .unitObj, .user .coroutineSuspended => some false
      | _, _ => h0.beqRefExt a b }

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

/-- Hooks executing the lifted `$3$1$1.invokeSuspend` -> `$1$1.invoke(Object, Object)` ->
    `$1$1.invoke(boolean, Continuation)` -> `ComposeLifePreferencesKt.set*` bytecode chain,
    parameterized by `suspendResult` (`false` = synchronous fast path, `true` = `COROUTINE_SUSPENDED`). -/
def boolSettingInnerHooksWith (suspendResult : Bool := false) : Jvm.JvmHooks BoolSettingExt BoolSettingHeap :=
  let base := boolSettingHooksWith (suspendResult := suspendResult)
  let stepVirt (st : Jvm.JvmState BoolSettingExt BoolSettingHeap) (cls method desc : String) :=
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1", "invoke",
        "(ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;", cont :: bVal :: recv :: rest =>
      match Jvm.runJvmRes base 60 DisableAGSLUiKt_DisableAGSLUi_1_1_invoke_prog
          (initComposeState [(0, recv), (1, bVal), (2, cont)] st.heap st.jvmHeap) with
      | some (ret, endSt) => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1", "invoke",
        "(ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;", cont :: bVal :: recv :: rest =>
      match Jvm.runJvmRes base 60 DisableOpenGLUiKt_DisableOpenGLUi_1_1_invoke_prog
          (initComposeState [(0, recv), (1, bVal), (2, cont)] st.heap st.jvmHeap) with
      | some (ret, endSt) => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1", "invoke",
        "(ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;", cont :: bVal :: recv :: rest =>
      match Jvm.runJvmRes base 60 DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_1_invoke_prog
          (initComposeState [(0, recv), (1, bVal), (2, cont)] st.heap st.jvmHeap) with
      | some (ret, endSt) => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1", "invoke",
        "(ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;", cont :: bVal :: recv :: rest =>
      match Jvm.runJvmRes base 60 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_1_invoke_prog
          (initComposeState [(0, recv), (1, bVal), (2, cont)] st.heap st.jvmHeap) with
      | some (ret, endSt) => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1", "invoke",
        "(ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;", cont :: bVal :: recv :: rest =>
      match Jvm.runJvmRes base 60
          ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_1_invoke_prog
          (initComposeState [(0, recv), (1, bVal), (2, cont)] st.heap st.jvmHeap) with
      | some (ret, endSt) => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
      | none => .inr none
    | _, _, _, _ => base.stepInvokeVirtual st cls method desc
  let midHooks : Jvm.JvmHooks BoolSettingExt BoolSettingHeap :=
    { base with stepInvokeVirtual := stepVirt }
  { midHooks with
    stepInvokeInterface := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "kotlin/jvm/functions/Function2", "invoke",
          "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
          cont :: arg1 :: .heapRef fnAddr :: rest =>
        let prog? : Option (List Jvm.JvmInstr) :=
          match st.jvmHeap.get? fnAddr with
          | some (.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1" _) =>
            some DisableAGSLUiKt_DisableAGSLUi_1_1_invoke_1_prog
          | some (.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1" _) =>
            some DisableOpenGLUiKt_DisableOpenGLUi_1_1_invoke_1_prog
          | some (.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1" _) =>
            some DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_1_invoke_1_prog
          | some (.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1" _) =>
            some EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_1_invoke_1_prog
          | some (.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1" _) =>
            some ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_1_invoke_1_prog
          | _ => none
        match prog? with
        | some prog =>
          match Jvm.runJvmRes midHooks 30 prog
              (initComposeState [(0, .heapRef fnAddr), (1, arg1), (2, cont)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | none => base.stepInvokeInterface st cls method desc
      | _, _, _, _ => base.stepInvokeInterface st cls method desc }

def boolSettingInnerHooks : Jvm.JvmHooks BoolSettingExt BoolSettingHeap :=
  boolSettingInnerHooksWith false

/-- Helper executing a lifted `$3$1$1.<init>` followed by `$3$1$1.invokeSuspend` against a `$1$1` setter reference. -/
def mkBoolInnerHeap (fnCls suspCls : String) (initLabel : UInt32 := 0) : Jvm.JvmHeap BoolSettingExt :=
  { objects := #[
      .instance fnCls [("receiver", .ext (.user .composeLifePrefs))],
      .instance suspCls [("label", .i32 initLabel)]
    ] }

/-- Inner class bytecode verification for all 5 boolean settings:
    each `$3$1$1.<init>` + `$3$1$1.invokeSuspend` -> `$1$1.invoke` chain forwards the exact un-inverted `v`
    to the exact `ComposeLifePreferencesKt.set*` target. -/
theorem disableAGSLUi_inner_setter_equiv (v : Bool) :
    let jh0 := mkBoolInnerHeap
      "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1"
      "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1"
    ∃ st1 st2,
      Jvm.runJvmRes boolSettingInnerHooks 30 DisableAGSLUiKt_DisableAGSLUi_3_1_1_init_prog
        (initComposeState [(0, .heapRef 1), (1, .heapRef 0), (2, .i32 (if v then 1 else 0)), (3, .null)] default jh0) =
        some (.unit, st1) ∧
      Jvm.runJvmRes boolSettingInnerHooks 60 DisableAGSLUiKt_DisableAGSLUi_3_1_1_invokeSuspend_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] st1.heap st1.jvmHeap) =
        some (.ext .unitObj, st2) ∧
      st2.heap.user.appliedSetter = some "setDisabledAGSL" ∧
      st2.heap.user.appliedArg = some (if v then "true" else "false") := by
  cases v <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem disableOpenGLUi_inner_setter_equiv (v : Bool) :
    let jh0 := mkBoolInnerHeap
      "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1"
      "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1"
    ∃ st1 st2,
      Jvm.runJvmRes boolSettingInnerHooks 30 DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_init_prog
        (initComposeState [(0, .heapRef 1), (1, .heapRef 0), (2, .i32 (if v then 1 else 0)), (3, .null)] default jh0) =
        some (.unit, st1) ∧
      Jvm.runJvmRes boolSettingInnerHooks 60 DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_invokeSuspend_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] st1.heap st1.jvmHeap) =
        some (.ext .unitObj, st2) ∧
      st2.heap.user.appliedSetter = some "setDisableOpenGL" ∧
      st2.heap.user.appliedArg = some (if v then "true" else "false") := by
  cases v <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem doNotKeepProcessUi_inner_setter_equiv (v : Bool) :
    let jh0 := mkBoolInnerHeap
      "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1"
      "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1"
    ∃ st1 st2,
      Jvm.runJvmRes boolSettingInnerHooks 30 DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_init_prog
        (initComposeState [(0, .heapRef 1), (1, .heapRef 0), (2, .i32 (if v then 1 else 0)), (3, .null)] default jh0) =
        some (.unit, st1) ∧
      Jvm.runJvmRes boolSettingInnerHooks 60 DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_invokeSuspend_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] st1.heap st1.jvmHeap) =
        some (.ext .unitObj, st2) ∧
      st2.heap.user.appliedSetter = some "setDoNotKeepProcess" ∧
      st2.heap.user.appliedArg = some (if v then "true" else "false") := by
  cases v <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem enableWindowShapeClippingUi_inner_setter_equiv (v : Bool) :
    let jh0 := mkBoolInnerHeap
      "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1"
      "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1"
    ∃ st1 st2,
      Jvm.runJvmRes boolSettingInnerHooks 30 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_init_prog
        (initComposeState [(0, .heapRef 1), (1, .heapRef 0), (2, .i32 (if v then 1 else 0)), (3, .null)] default jh0) =
        some (.unit, st1) ∧
      Jvm.runJvmRes boolSettingInnerHooks 60
        EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_invokeSuspend_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] st1.heap st1.jvmHeap) =
        some (.ext .unitObj, st2) ∧
      st2.heap.user.appliedSetter = some "setEnableWindowShapeClipping" ∧
      st2.heap.user.appliedArg = some (if v then "true" else "false") := by
  cases v <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem clipboardOnboardingUi_inner_setter_equiv (v : Bool) :
    let jh0 := mkBoolInnerHeap
      "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1"
      "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1"
    ∃ st1 st2,
      Jvm.runJvmRes boolSettingInnerHooks 30
        ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_init_prog
        (initComposeState [(0, .heapRef 1), (1, .heapRef 0), (2, .i32 (if v then 1 else 0)), (3, .null)] default jh0) =
        some (.unit, st1) ∧
      Jvm.runJvmRes boolSettingInnerHooks 60
        ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_invokeSuspend_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] st1.heap st1.jvmHeap) =
        some (.ext .unitObj, st2) ∧
      st2.heap.user.appliedSetter = some "setCompletedClipboardWatchingOnboarding" ∧
      st2.heap.user.appliedArg = some (if v then "true" else "false") := by
  cases v <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- End-to-end coroutine dispatch hooks covering `$3$1$1.create`, `$3$1$1.invoke`, and `$3$1$1.invoke(Object, Object)`. -/
def boolSettingCoroutineHooks : Jvm.JvmHooks BoolSettingExt BoolSettingHeap :=
  let inner := boolSettingInnerHooks
  let initProg? (cls : String) : Option (List Jvm.JvmInstr) :=
    match cls with
    | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1" =>
      some DisableAGSLUiKt_DisableAGSLUi_3_1_1_init_prog
    | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1" =>
      some DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_init_prog
    | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1" =>
      some DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_init_prog
    | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1" =>
      some EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_init_prog
    | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1" =>
      some ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_init_prog
    | _ => none
  let createProg? (cls : String) : Option (List Jvm.JvmInstr) :=
    match cls with
    | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1" =>
      some DisableAGSLUiKt_DisableAGSLUi_3_1_1_create_prog
    | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1" =>
      some DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_create_prog
    | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1" =>
      some DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_create_prog
    | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1" =>
      some EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_create_prog
    | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1" =>
      some ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_create_prog
    | _ => none
  let suspendProg? (cls : String) : Option (List Jvm.JvmInstr) :=
    match cls with
    | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1" =>
      some DisableAGSLUiKt_DisableAGSLUi_3_1_1_invokeSuspend_prog
    | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1" =>
      some DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_invokeSuspend_prog
    | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1" =>
      some DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_invokeSuspend_prog
    | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1" =>
      some EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_invokeSuspend_prog
    | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1" =>
      some ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_invokeSuspend_prog
    | _ => none
  let invokeProg? (cls : String) : Option (List Jvm.JvmInstr) :=
    match cls with
    | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1" =>
      some DisableAGSLUiKt_DisableAGSLUi_3_1_1_invoke_prog
    | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1" =>
      some DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_invoke_prog
    | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1" =>
      some DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_invoke_prog
    | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1" =>
      some EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_invoke_prog
    | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1" =>
      some ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_invoke_prog
    | _ => none
  let createHooks : Jvm.JvmHooks BoolSettingExt BoolSettingHeap :=
    { inner with
      stepNewClass := fun st cls =>
        if (initProg? cls).isSome then
          let (addr, jh') := st.jvmHeap.alloc (.instance cls [("label", .i32 0)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
        else inner.stepNewClass st cls
      stepInvokeSpecial := fun st cls method desc =>
        match method, initProg? cls, st.stack with
        | "<init>", some prog, cont :: bVal :: setVal :: recv :: rest =>
          match Jvm.runJvmRes inner 30 prog
              (initComposeState [(0, recv), (1, setVal), (2, bVal), (3, cont)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _, _ => inner.stepInvokeSpecial st cls method desc }
  let invokeHooks : Jvm.JvmHooks BoolSettingExt BoolSettingHeap :=
    { createHooks with
      stepInvokeVirtual := fun st cls method desc =>
        match method, desc, st.stack with
        | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
            cont :: arg0 :: recv :: rest =>
          match createProg? cls with
          | some prog =>
            match Jvm.runJvmRes createHooks 30 prog
                (initComposeState [(0, recv), (1, arg0), (2, cont)] st.heap st.jvmHeap) with
            | some (ret, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | none => createHooks.stepInvokeVirtual st cls method desc
        | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg0 :: recv :: rest =>
          match suspendProg? cls with
          | some prog =>
            match Jvm.runJvmRes inner 60 prog
                (initComposeState [(0, recv), (1, arg0)] st.heap st.jvmHeap) with
            | some (ret, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | none => createHooks.stepInvokeVirtual st cls method desc
        | _, _, _ => createHooks.stepInvokeVirtual st cls method desc }
  { invokeHooks with
    stepInvokeVirtual := fun st cls method desc =>
      match method, desc, st.stack with
      | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: scope :: recv :: rest =>
        match invokeProg? cls with
        | some prog =>
          match Jvm.runJvmRes invokeHooks 60 prog
              (initComposeState [(0, recv), (1, scope), (2, cont)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | none => invokeHooks.stepInvokeVirtual st cls method desc
      | _, _, _ => invokeHooks.stepInvokeVirtual st cls method desc }

/-- Direct coverage of `$1$1.invoke`, `$1$1.invoke(Object, Object)`, `$3$1$1.create`, `$3$1$1.invoke`,
    and `$3$1$1.invoke(Object, Object)` for all 5 boolean settings. -/
theorem disableAGSLUi_inner_bridges_equiv (v : Bool) :
    let jh0 := mkBoolInnerHeap
      "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1"
      "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1"
    let jh1 : Jvm.JvmHeap BoolSettingExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1"
            [("receiver", .ext (.user .composeLifePrefs))],
          .instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1"
            [("$setDisableAGSL", .heapRef 0), ("$disabled", .i32 (if v then 1 else 0)), ("label", .i32 0)]
        ] }
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 60 DisableAGSLUiKt_DisableAGSLUi_1_1_invoke_prog
        (initComposeState [(0, .heapRef 0), (1, .i32 (if v then 1 else 0)), (2, .ext (.user .continuation))] default jh0) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setDisabledAGSL" ∧
        st.heap.user.appliedArg = some (if v then "true" else "false")) ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 30 DisableAGSLUiKt_DisableAGSLUi_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 0), (1, .boxedBool v), (2, .ext (.user .continuation))] default jh0) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setDisabledAGSL") ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 30 DisableAGSLUiKt_DisableAGSLUi_3_1_1_create_prog
        (initComposeState [(0, .heapRef 1), (1, .null), (2, .ext (.user .continuation))] default jh1) =
        some (.heapRef 2, st)) ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 60 DisableAGSLUiKt_DisableAGSLUi_3_1_1_invoke_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setDisabledAGSL") ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 60 DisableAGSLUiKt_DisableAGSLUi_3_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setDisabledAGSL" ∧
        st.heap.user.appliedArg = some (if v then "true" else "false")) := by
  cases v <;> exact ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

theorem disableOpenGLUi_inner_bridges_equiv (v : Bool) :
    let jh0 := mkBoolInnerHeap
      "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1"
      "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1"
    let jh1 : Jvm.JvmHeap BoolSettingExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1"
            [("receiver", .ext (.user .composeLifePrefs))],
          .instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1"
            [("$setDisableOpenGL", .heapRef 0), ("$disabled", .i32 (if v then 1 else 0)), ("label", .i32 0)]
        ] }
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 60 DisableOpenGLUiKt_DisableOpenGLUi_1_1_invoke_prog
        (initComposeState [(0, .heapRef 0), (1, .i32 (if v then 1 else 0)), (2, .ext (.user .continuation))] default jh0) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setDisableOpenGL") ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 30 DisableOpenGLUiKt_DisableOpenGLUi_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 0), (1, .boxedBool v), (2, .ext (.user .continuation))] default jh0) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setDisableOpenGL") ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 30 DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_create_prog
        (initComposeState [(0, .heapRef 1), (1, .null), (2, .ext (.user .continuation))] default jh1) =
        some (.heapRef 2, st)) ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 60 DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_invoke_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setDisableOpenGL") ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 60 DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setDisableOpenGL" ∧
        st.heap.user.appliedArg = some (if v then "true" else "false")) := by
  cases v <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

theorem doNotKeepProcessUi_inner_bridges_equiv (v : Bool) :
    let jh0 := mkBoolInnerHeap
      "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1"
      "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1"
    let jh1 : Jvm.JvmHeap BoolSettingExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1"
            [("receiver", .ext (.user .composeLifePrefs))],
          .instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1"
            [("$setDoNotKeepProcess", .heapRef 0), ("$disabled", .i32 (if v then 1 else 0)), ("label", .i32 0)]
        ] }
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 60 DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_1_invoke_prog
        (initComposeState [(0, .heapRef 0), (1, .i32 (if v then 1 else 0)), (2, .ext (.user .continuation))] default jh0) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setDoNotKeepProcess") ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 30 DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 0), (1, .boxedBool v), (2, .ext (.user .continuation))] default jh0) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setDoNotKeepProcess") ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 30 DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_create_prog
        (initComposeState [(0, .heapRef 1), (1, .null), (2, .ext (.user .continuation))] default jh1) =
        some (.heapRef 2, st)) ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 60 DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_invoke_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setDoNotKeepProcess") ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 60 DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setDoNotKeepProcess" ∧
        st.heap.user.appliedArg = some (if v then "true" else "false")) := by
  cases v <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

theorem enableWindowShapeClippingUi_inner_bridges_equiv (v : Bool) :
    let jh0 := mkBoolInnerHeap
      "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1"
      "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1"
    let jh1 : Jvm.JvmHeap BoolSettingExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1"
            [("receiver", .ext (.user .composeLifePrefs))],
          .instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1"
            [("$setEnableWindowShapeClipping", .heapRef 0), ("$enabled", .i32 (if v then 1 else 0)), ("label", .i32 0)]
        ] }
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 60 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_1_invoke_prog
        (initComposeState [(0, .heapRef 0), (1, .i32 (if v then 1 else 0)), (2, .ext (.user .continuation))] default jh0) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setEnableWindowShapeClipping") ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 30 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 0), (1, .boxedBool v), (2, .ext (.user .continuation))] default jh0) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setEnableWindowShapeClipping") ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 30 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_create_prog
        (initComposeState [(0, .heapRef 1), (1, .null), (2, .ext (.user .continuation))] default jh1) =
        some (.heapRef 2, st)) ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 60 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_invoke_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setEnableWindowShapeClipping") ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 60 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setEnableWindowShapeClipping" ∧
        st.heap.user.appliedArg = some (if v then "true" else "false")) := by
  cases v <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

theorem clipboardOnboardingUi_inner_bridges_equiv (v : Bool) :
    let jh0 := mkBoolInnerHeap
      "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1"
      "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1"
    let jh1 : Jvm.JvmHeap BoolSettingExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1"
            [("receiver", .ext (.user .composeLifePrefs))],
          .instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1"
            [("$setCompletedClipboardWatchingOnboarding", .heapRef 0), ("$disabled", .i32 (if v then 1 else 0)), ("label", .i32 0)]
        ] }
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 60
        ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_1_invoke_prog
        (initComposeState [(0, .heapRef 0), (1, .i32 (if v then 1 else 0)), (2, .ext (.user .continuation))] default jh0) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setCompletedClipboardWatchingOnboarding") ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 30
        ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 0), (1, .boxedBool v), (2, .ext (.user .continuation))] default jh0) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setCompletedClipboardWatchingOnboarding") ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 30
        ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_create_prog
        (initComposeState [(0, .heapRef 1), (1, .null), (2, .ext (.user .continuation))] default jh1) =
        some (.heapRef 2, st)) ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 60
        ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_invoke_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setCompletedClipboardWatchingOnboarding") ∧
    (∃ st, Jvm.runJvmRes boolSettingCoroutineHooks 60
        ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setCompletedClipboardWatchingOnboarding" ∧
        st.heap.user.appliedArg = some (if v then "true" else "false")) := by
  cases v <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- Verifies the complete coroutine state machine of all 5 boolean setting `$3$1$1.invokeSuspend`
    methods across suspension (`label = 0` returning `COROUTINE_SUSPENDED` and advancing `label := 1`),
    resumption (`label = 1` returning `Unit`), `ResultKt.throwOnFailure` propagation at both `label = 0`
    and `label = 1` (trapping `= none`), and invalid-label (`label = 2`) `IllegalStateException` trap. -/
private abbrev boolSuspendMachineSpec (fnCls suspCls setterName : String)
    (initProg invokeSuspendProg : List Jvm.JvmInstr) (v : Bool) : Prop :=
  let jh0 := mkBoolInnerHeap fnCls suspCls 0
  let jhBad := mkBoolInnerHeap fnCls suspCls 2
  (∃ st1 stSusp stResumed,
    Jvm.runJvmRes (boolSettingInnerHooksWith true) 30 initProg
      (initComposeState [(0, .heapRef 1), (1, .heapRef 0), (2, .i32 (if v then 1 else 0)), (3, .null)] default jh0) =
      some (.unit, st1) ∧
    Jvm.runJvmRes (boolSettingInnerHooksWith true) 60 invokeSuspendProg
      (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] st1.heap st1.jvmHeap) =
      some (.ext (.user .coroutineSuspended), stSusp) ∧
    stSusp.heap.user.appliedSetter = some setterName ∧
    stSusp.heap.user.appliedArg = some (if v then "true" else "false") ∧
    Jvm.runJvmRes (boolSettingInnerHooksWith true) 60 invokeSuspendProg
      (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] stSusp.heap stSusp.jvmHeap) =
      some (.ext .unitObj, stResumed) ∧
    Jvm.runJvm (boolSettingInnerHooksWith true) 60 invokeSuspendProg
      (initComposeState [(0, .heapRef 1), (1, .ext (.user .resultFailure))] stSusp.heap stSusp.jvmHeap) = none) ∧
  (Jvm.runJvm (boolSettingInnerHooksWith false) 60 invokeSuspendProg
    (initComposeState [(0, .heapRef 1), (1, .ext (.user .resultFailure))] default jh0) = none) ∧
  (Jvm.runJvm (boolSettingInnerHooksWith false) 60 invokeSuspendProg
    (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] default jhBad) = none)

theorem boolSettings_invokeSuspend_state_machines_equiv (v : Bool) :
    boolSuspendMachineSpec
      "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1"
      "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1"
      "setDisabledAGSL"
      DisableAGSLUiKt_DisableAGSLUi_3_1_1_init_prog
      DisableAGSLUiKt_DisableAGSLUi_3_1_1_invokeSuspend_prog v ∧
    boolSuspendMachineSpec
      "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1"
      "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1"
      "setDisableOpenGL"
      DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_init_prog
      DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_invokeSuspend_prog v ∧
    boolSuspendMachineSpec
      "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1"
      "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1"
      "setDoNotKeepProcess"
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_init_prog
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_invokeSuspend_prog v ∧
    boolSuspendMachineSpec
      "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1"
      "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1"
      "setEnableWindowShapeClipping"
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_init_prog
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_invokeSuspend_prog v ∧
    boolSuspendMachineSpec
      "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1"
      "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1"
      "setCompletedClipboardWatchingOnboarding"
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_init_prog
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_invokeSuspend_prog v := by
  cases v <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    refine ⟨?_, rfl, rfl⟩
    refine ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rfl

private def boolFnRefInitHooks : Jvm.JvmHooks BoolSettingExt BoolSettingHeap :=
  { stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "kotlin/jvm/internal/FunctionReferenceImpl", "<init>",
          "(ILjava/lang/Object;Ljava/lang/Class;Ljava/lang/String;Ljava/lang/String;I)V",
          _flags :: _sig :: _name :: _owner :: recv :: _arity :: .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance c fs) =>
          let jh' := st.jvmHeap.set addr (.instance c (("receiver", recv) :: fs))
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      | _, _, _, _ => .inr none }

/-- Bound `FunctionReferenceImpl` constructors for all 5 boolean settings bind `ComposeLifePreferences`
    as `receiver`. -/
theorem boolSettings_fnRef_init_equiv :
    let recv : BoolSettingVal := .ext (.user .composeLifePrefs)
    let mkH (cls : String) := (({} : Jvm.JvmHeap BoolSettingExt).alloc (.instance cls [])).2
    (∃ st, Jvm.runJvmRes boolFnRefInitHooks 20 DisableAGSLUiKt_DisableAGSLUi_1_1_init_prog
        (initComposeState [(0, .heapRef 0), (1, recv)] default
          (mkH "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1")) = some (.unit, st) ∧
      st.jvmHeap.get? 0 = some (.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1" [("receiver", recv)])) ∧
    (∃ st, Jvm.runJvmRes boolFnRefInitHooks 20 DisableOpenGLUiKt_DisableOpenGLUi_1_1_init_prog
        (initComposeState [(0, .heapRef 0), (1, recv)] default
          (mkH "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1")) = some (.unit, st) ∧
      st.jvmHeap.get? 0 = some (.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1" [("receiver", recv)])) ∧
    (∃ st, Jvm.runJvmRes boolFnRefInitHooks 20 DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_1_init_prog
        (initComposeState [(0, .heapRef 0), (1, recv)] default
          (mkH "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1")) = some (.unit, st) ∧
      st.jvmHeap.get? 0 = some (.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1" [("receiver", recv)])) ∧
    (∃ st, Jvm.runJvmRes boolFnRefInitHooks 20 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_1_init_prog
        (initComposeState [(0, .heapRef 0), (1, recv)] default
          (mkH "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1")) = some (.unit, st) ∧
      st.jvmHeap.get? 0 = some (.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1" [("receiver", recv)])) ∧
    (∃ st, Jvm.runJvmRes boolFnRefInitHooks 20 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_1_init_prog
        (initComposeState [(0, .heapRef 0), (1, recv)] default
          (mkH "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1")) = some (.unit, st) ∧
      st.jvmHeap.get? 0 = some (.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1" [("receiver", recv)])) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

end UiSettings.KotlinJvmVerification

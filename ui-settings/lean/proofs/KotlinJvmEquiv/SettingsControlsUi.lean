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
  | suspendBlock (setter : String) (arg : String)
  | jobObj
  | coroutineSuspended
  | resultFailure
  | continuation
  | kfunc2 (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap tracking preferences values and launched/applied coroutine setter/value updates. -/
structure SettingsCtrlUserHeap where
  algPref : AlgorithmChoice := .hashLife
  darkPref : DarkThemeChoice := .followSystem
  clipPref : Bool := true
  launchedSetter : Option String := none
  launchedArg : Option String := none
  appliedSetter : Option String := none
  appliedArg : Option String := none
  deriving DecidableEq, Repr, Inhabited

abbrev SettingsCtrlExt := ComposeExt SettingsCtrlUserExt
abbrev SettingsCtrlHeap := ComposeHeap SettingsCtrlUserExt SettingsCtrlUserHeap
abbrev SettingsCtrlVal := Jvm.JvmVal SettingsCtrlExt

private def scDescArity (cls method desc : String) : Option Nat :=
  match method with
  | "booleanValue" | "endNode" | "endRestartGroup" | "getAlgorithmChoice" | "getApplier" | "getApplyOnDeactivatedNodeAssertion" | "getCOROUTINE_SUSPENDED" | "getConstructor" | "getCurrentCompositionLocalMap" | "getEmpty" | "getInserting" | "getPreferences" | "getSetCompositeKeyHash" | "getSetMeasurePolicy" | "getSetModifier" | "getSetResolvedCompositionLocals" | "getTopStart" | "invalidApplier" | "isTraceInProgress" | "rememberedValue" | "skipToGroupEnd" | "startReusableNode" | "traceEventEnd" | "useNode" => some 0
  | "boxBoolean" | "changed" | "changedInstance" | "constructor-impl" | "createNode" | "getAlgorithmImplementation" | "get_values" | "hashCode" | "invokeSuspend" | "sourceInformationMarkerEnd" | "startRestartGroup" | "throwNoWhenBranchMatchedException" | "throwOnFailure" | "toImmutableList" | "updateChangedFlags" | "updateRememberedValue" | "updateScope" | "valueOf" => some 1
  | "areEqual" | "checkNotNullParameter" | "create" | "createCompositionCoroutineScope" | "getCurrentCompositeKeyHashCode" | "invoke" | "materializeModifier" | "maybeCachedBoxMeasurePolicy" | "reconcile-impl" | "shouldExecute" | "sourceInformation" => some 2
  | "parameterizedStringResource" | "set-impl" | "setAlgorithmChoice" | "setDarkThemeConfig" | "setEnableClipboardWatching" | "sourceInformationMarkerStart" => some 3
  | "traceEventStart" => some 4
  | "AlgorithmImplementationUi" | "DarkThemeConfigUi" | "EnableClipboardWatchingUi" | "launch$default" | "wrapContinuation" => some 6
  | "TextFieldDropdown" => some 8
  | "LabeledSwitch" => some 9
  | "<init>" =>
    match desc with
    | "()V" => some 0
    | "(ILjava/lang/Object;Ljava/lang/Class;Ljava/lang/String;Ljava/lang/String;I)V" => some 6
    | "(ILkotlin/coroutines/Continuation;)V" => some 2
    | "(Ljava/lang/Object;)V" => some 1
    | "(Ljava/lang/String;)V" => some 1
    | "(Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption;Lkotlin/coroutines/Continuation;)V" => some 3
    | "(Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption;Lkotlin/coroutines/Continuation;)V" => some 3
    | "(Lkotlin/jvm/functions/Function2;ZLkotlin/coroutines/Continuation;)V" => some 3
    | _ => none
  | "getDarkThemeConfig" =>
    match desc with
    | "()Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;" => some 0
    | "(Lcom/alexvanyo/composelife/ui/settings/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;" => some 1
    | _ => none
  | "getEnableClipboardWatching" =>
    match desc with
    | "()Z" => some 0
    | "(Lcom/alexvanyo/composelife/ui/settings/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;" => some 1
    | _ => none
  | "LambdaMetafactory" =>
    if cls == "<invokedynamic-packed>" then
      match desc with
      | "(Lcom/alexvanyo/composelife/preferences/AlgorithmType;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 82
      | "(Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 82
      | "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 82
      | "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;)Lkotlin/jvm/functions/Function1;" => some 33
      | "(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 82
      | _ => none
    else none
  | _ => none

/-- Shared Compose JVM hooks for all 3 settings control composables.
    Records `onValueChange` / `onCheckedChange` callback targets in emitted `UiNode`s,
    distinguishes each preference setter reference, and captures exact `recordRecompose` arguments. -/
def settingsCtrlHooksWith
    (runInner : String → List SettingsCtrlVal → Jvm.JvmHeap SettingsCtrlExt → SettingsCtrlHeap →
      Option (Option SettingsCtrlVal × Jvm.JvmHeap SettingsCtrlExt × SettingsCtrlHeap) :=
      fun _ args jh hp => some (none, jh, recordRecompose hp args))
    (suspendResult : Bool := false) :
    Jvm.JvmHooks SettingsCtrlExt SettingsCtrlHeap :=
  let h0 : Jvm.JvmHooks SettingsCtrlExt SettingsCtrlHeap := mkComposeHooks
    (isSubtypeOf := fun a b =>
      a == b || b == "java/lang/Object" ||
      ((b == "kotlin/reflect/KFunction" || b == "kotlin/jvm/functions/Function2") &&
        (a == "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$3$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$3$1$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$3$1$1")) ||
      (b == "kotlin/coroutines/Continuation" &&
        (a == "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$3$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$3$1$1$1" ||
         a == "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$3$1$1")))
    (userCheckCast := fun cls u =>
      match u, cls with
      | .algOption _, "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption"
      | .algOption _, "com/alexvanyo/composelife/ui/mobile/component/DropdownOption" => some (.ext (.user u))
      | .algType _, "com/alexvanyo/composelife/preferences/AlgorithmType" => some (.ext (.user u))
      | .darkOption _, "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption"
      | .darkOption _, "com/alexvanyo/composelife/ui/mobile/component/DropdownOption" => some (.ext (.user u))
      | .darkType _, "com/alexvanyo/composelife/preferences/DarkThemeConfig" => some (.ext (.user u))
      | .algOptionsList, "java/lang/Iterable"
      | .algOptionsList, "java/util/List"
      | .algOptionsList, "kotlinx/collections/immutable/ImmutableList"
      | .darkOptionsList, "java/lang/Iterable"
      | .darkOptionsList, "java/util/List"
      | .darkOptionsList, "kotlinx/collections/immutable/ImmutableList" => some (.ext (.user u))
      | .suspendBlock _ _, "kotlin/jvm/functions/Function2" => some (.ext (.user u))
      | .kfunc2 _, "kotlin/reflect/KFunction"
      | .kfunc2 _, "kotlin/jvm/functions/Function2" => some (.ext (.user u))
      | .composeLifePrefs, "com/alexvanyo/composelife/preferences/ComposeLifePreferences" => some (.ext (.user u))
      | .continuation, "kotlin/coroutines/Continuation" => some (.ext (.user u))
      | _, _ => none)
    (descArity := scDescArity)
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
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "getPreferences",
          [.ext (.user .prefsHolder)] =>
        some (some (.ext (.user .prefsObj)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getAlgorithmChoice",
          [.ext (.user .prefsObj)] =>
        some (some (.ext (.user (.algType st.heap.user.algPref))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getDarkThemeConfig",
          [.ext (.user .prefsObj)] =>
        some (some (.ext (.user (.darkType st.heap.user.darkPref))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getEnableClipboardWatching",
          [.ext (.user .prefsObj)] =>
        some (some (.i32 (if st.heap.user.clipPref then 1 else 0)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>", [.heapRef _, .i32 _, _] =>
        some (none, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$1$1", "<init>",
          [recv, .ext (.user .composeLifePrefs)] =>
        if recv.isRef && !recv.isNull then
          some (some (.ext (.user (.kfunc2 "setAlgorithmChoice"))), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$1$1", "<init>",
          [recv, .ext (.user .composeLifePrefs)] =>
        if recv.isRef && !recv.isNull then
          some (some (.ext (.user (.kfunc2 "setDarkThemeConfig"))), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$1$1", "<init>",
          [recv, .ext (.user .composeLifePrefs)] =>
        if recv.isRef && !recv.isNull then
          some (some (.ext (.user (.kfunc2 "setEnableClipboardWatching"))), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$3$1$1", "<init>",
          [recv, setVal, .ext (.user (.algOption c)), comp] =>
        if !recv.isRef || recv.isNull || !comp.isNull then none
        else
          let setter? := match setVal with | .ext (.user (.kfunc2 s)) => some s | _ => extractStr? setVal
          setter?.map fun setterStr =>
            (some (.ext (.user (.suspendBlock setterStr c.optionName))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$3$1$1$1", "<init>",
          [recv, setVal, .ext (.user (.darkOption c)), comp] =>
        if !recv.isRef || recv.isNull || !comp.isNull then none
        else
          let setter? := match setVal with | .ext (.user (.kfunc2 s)) => some s | _ => extractStr? setVal
          setter?.map fun setterStr =>
            (some (.ext (.user (.suspendBlock setterStr c.optionName))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$3$1$1", "<init>",
          [recv, setVal, bVal, comp] =>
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
      | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt", "setAlgorithmChoice",
          [.ext (.user .composeLifePrefs), .ext (.user (.algType c)), cont] =>
        if !cont.isRef || cont.isNull then none
        else
          let retVal : SettingsCtrlVal := if suspendResult then .ext (.user .coroutineSuspended) else .ext .unitObj
          some (some retVal, st.jvmHeap,
            { st.heap with user := { st.heap.user with
              appliedSetter := some "setAlgorithmChoice", appliedArg := some c.optionName } })
      | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt", "setDarkThemeConfig",
          [.ext (.user .composeLifePrefs), .ext (.user (.darkType c)), cont] =>
        if !cont.isRef || cont.isNull then none
        else
          let retVal : SettingsCtrlVal := if suspendResult then .ext (.user .coroutineSuspended) else .ext .unitObj
          some (some retVal, st.jvmHeap,
            { st.heap with user := { st.heap.user with
              appliedSetter := some "setDarkThemeConfig", appliedArg := some c.optionName } })
      | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt", "setEnableClipboardWatching",
          [.ext (.user .composeLifePrefs), bVal, cont] =>
        if !cont.isRef || cont.isNull then none
        else (extractBool? bVal).map fun b =>
          let retVal : SettingsCtrlVal := if suspendResult then .ext (.user .coroutineSuspended) else .ext .unitObj
          (some retVal, st.jvmHeap,
            { st.heap with user := { st.heap.user with
              appliedSetter := some "setEnableClipboardWatching",
              appliedArg := some (if b then "true" else "false") } })
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getAlgorithmImplementation",
          [.ext (.user .stringsSingleton)] =>
        some (some (.ext (.user (.paramStr "AlgorithmImplementation"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getDarkThemeConfig",
          [.ext (.user .stringsSingleton)] =>
        some (some (.ext (.user (.paramStr "DarkThemeConfig"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getEnableClipboardWatching",
          [.ext (.user .stringsSingleton)] =>
        some (some (.ext (.user (.paramStr "EnableClipboardWatching"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
          "parameterizedStringResource", [.ext (.user (.paramStr k)), _, _] =>
        some (some (.str k), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi_desktopKt", "get_values",
          [.ext (.user .algOptionCompanion)] =>
        some (some (.ext (.user .algOptionsList)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi_desktopKt", "get_values",
          [.ext (.user .darkOptionCompanion)] =>
        some (some (.ext (.user .darkOptionsList)), st.jvmHeap, st.heap)
      | "kotlinx/collections/immutable/ExtensionsKt", "toImmutableList", [.ext (.user .algOptionsList)] =>
        some (some (.ext (.user .algOptionsList)), st.jvmHeap, st.heap)
      | "kotlinx/collections/immutable/ExtensionsKt", "toImmutableList", [.ext (.user .darkOptionsList)] =>
        some (some (.ext (.user .darkOptionsList)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt", "TextFieldDropdown",
          [labelVal, curVal, allVals, cbVal, modVal, .ext .composer, .i32 _, .i32 dfltMask] =>
        if (dfltMask &&& 15) != 0 then none
        else
          let mods? := if (dfltMask &&& 16) != 0 then some []
            else match modVal with | .ext (.modifier ms) => some ms | _ => none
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
          match extractStr? labelVal, curStr?, allStr?, extractStr? cbVal, mods? with
          | some lbl, some curStr, some allStr, some cbStr, some ms =>
            let node := UiNode.custom "TextFieldDropdown"
              [("label", lbl), ("currentValue", curStr), ("allValues", allStr), ("onValueChange", cbStr)]
              ms []
            some (none, st.jvmHeap, emitNode st.heap node)
          | _, _, _, _, _ => none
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
    (userEqualsModeled := fun
      | .stringsSingleton
      | .algType _
      | .algOption _
      | .algOptionCompanion
      | .darkType _
      | .darkOption _
      | .darkOptionCompanion => true
      | _ => false)
    (userRefEq? := fun a b =>
      match a, b with
      | .stringsSingleton, .stringsSingleton => some true
      | .coroutineSuspended, .coroutineSuspended => some true
      | .algType x, .algType y => some (x == y)
      | .algOption x, .algOption y => some (x == y)
      | .algOptionCompanion, .algOptionCompanion => some true
      | .darkType x, .darkType y => some (x == y)
      | .darkOption x, .darkOption y => some (x == y)
      | .darkOptionCompanion, .darkOptionCompanion => some true
      | .paramStr _, .paramStr _
      | .prefsHolder, .prefsHolder
      | .prefsObj, .prefsObj
      | .composeLifePrefs, .composeLifePrefs
      | .algOptionsList, .algOptionsList
      | .darkOptionsList, .darkOptionsList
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

/-- Selecting any `AlgorithmImplementationDropdownOption` launches a coroutine with that exact setter and option. -/
theorem algorithmImplementationUi_setValue_launches (choice : AlgorithmChoice) :
    ∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 40 AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_2_0_prog
        (initComposeState
          [(0, .ext .coroutineScope), (1, .ext (.lambda "setAlg" 0)), (2, .ext (.user (.algOption choice)))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedSetter = some "setAlg" ∧
      endSt.heap.user.launchedArg = some choice.optionName := by
  cases choice <;> exact ⟨_, rfl, rfl, rfl⟩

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

/-- Selecting any `DarkThemeConfigDropdownOption` launches a coroutine with that exact setter and option. -/
theorem darkThemeConfigUi_setValue_launches (choice : DarkThemeChoice) :
    ∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 40 DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_2_0_0_prog
        (initComposeState
          [(0, .ext .coroutineScope), (1, .ext (.lambda "setDark" 0)), (2, .ext (.user (.darkOption choice)))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedSetter = some "setDark" ∧
      endSt.heap.user.launchedArg = some choice.optionName := by
  cases choice <;> exact ⟨_, rfl, rfl, rfl⟩

private theorem darkThemeConfigUi_wrapper_followSystem :
    runComposeUi settingsCtrlWrapperHooks 220 DarkThemeConfigUiKt_DarkThemeConfigUi_prog
      (initComposeState
        [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)),
         (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
        { user := { darkPref := .followSystem } }) =
      some (.unit, darkThemeConfigUiTree .followSystem, false, true) := rfl

private theorem darkThemeConfigUi_wrapper_dark :
    runComposeUi settingsCtrlWrapperHooks 220 DarkThemeConfigUiKt_DarkThemeConfigUi_prog
      (initComposeState
        [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)),
         (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
        { user := { darkPref := .dark } }) =
      some (.unit, darkThemeConfigUiTree .dark, false, true) := rfl

private theorem darkThemeConfigUi_wrapper_light :
    runComposeUi settingsCtrlWrapperHooks 220 DarkThemeConfigUiKt_DarkThemeConfigUi_prog
      (initComposeState
        [(0, .ext (.user .prefsHolder)), (1, .ext (.user .composeLifePrefs)),
         (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
        { user := { darkPref := .light } }) =
      some (.unit, darkThemeConfigUiTree .light, false, true) := rfl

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
  cases choice
  · exact ⟨runComposeUi_ui (sk := false) (hasUpd := true) rfl darkThemeConfigUi_wrapper_followSystem,
      ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩
  · exact ⟨runComposeUi_ui (sk := false) (hasUpd := true) rfl darkThemeConfigUi_wrapper_dark,
      ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩
  · exact ⟨runComposeUi_ui (sk := false) (hasUpd := true) rfl darkThemeConfigUi_wrapper_light,
      ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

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

/-- Toggling `LabeledSwitch` faithfully forwards `setClip` and `newVal` to the launched coroutine without inverting it. -/
theorem enableClipboardWatchingUi_onCheckedChange_launches (newVal : Bool) :
    ∃ endSt,
      Jvm.runJvmRes settingsCtrlHooks 40 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_2_0_prog
        (initComposeState
          [(0, .ext .coroutineScope), (1, .ext (.lambda "setClip" 0)), (2, .i32 (if newVal then 1 else 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.launchedSetter = some "setClip" ∧
      endSt.heap.user.launchedArg = some (if newVal then "true" else "false") := by
  cases newVal <;> exact ⟨_, rfl, rfl, rfl⟩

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

/-! ### Slot-table recomposition skipping soundness for all 3 settings control UIs -/

private def settingsCtrlRunSkip (fuel : Nat) (prog : List Jvm.JvmInstr)
    (initSt : SettingsCtrlHeap → Jvm.JvmHeap SettingsCtrlExt → Jvm.JvmState SettingsCtrlExt SettingsCtrlHeap) :
    Option (SettingsCtrlVal × SettingsCtrlVal × Bool × List UiNode) :=
  match Jvm.runJvmResFast settingsCtrlHooks fuel prog 0 prog (initSt { user := default } {}) with
  | none => none
  | some (r1, st1) =>
    match Jvm.runJvmResFast settingsCtrlHooks fuel prog 0 prog
        (initSt (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => none
    | some (r2, st2) => some (r1, r2, st2.heap.skipped, st2.heap.rootNodes)

private theorem settingsCtrlSkip_of_eval (fuel : Nat) (prog : List Jvm.JvmInstr)
    (initSt : SettingsCtrlHeap → Jvm.JvmHeap SettingsCtrlExt → Jvm.JvmState SettingsCtrlExt SettingsCtrlHeap)
    (hpc : ∀ hp jh, (initSt hp jh).pc = 0)
    (heval : settingsCtrlRunSkip fuel prog initSt = some (.unit, .unit, true, [])) :
    ∃ st1 st2,
      Jvm.runJvmRes settingsCtrlHooks fuel prog (initSt { user := default } {}) = some (.unit, st1) ∧
      Jvm.runJvmRes settingsCtrlHooks fuel prog
        (initSt (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  unfold settingsCtrlRunSkip at heval
  cases h1 : Jvm.runJvmResFast settingsCtrlHooks fuel prog 0 prog (initSt { user := default } {}) with
  | none => simp [h1] at heval
  | some p1 =>
    cases p1 with
    | mk r1 st1 =>
      simp only [h1] at heval
      cases h2 : Jvm.runJvmResFast settingsCtrlHooks fuel prog 0 prog
          (initSt (beginRecomposeHeap st1.heap) st1.jvmHeap) with
      | none => simp [h2] at heval
      | some p2 =>
        cases p2 with
        | mk r2 st2 =>
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, hsk, hn⟩
          exact ⟨st1, st2,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ (hpc _ _) h1,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ (hpc _ _) h2, hsk, hn⟩

private def algInitState (choice : AlgorithmChoice) (hp : SettingsCtrlHeap) (jh : Jvm.JvmHeap SettingsCtrlExt) :
    Jvm.JvmState SettingsCtrlExt SettingsCtrlHeap :=
  initComposeState
    [(0, .ext (.user (.algType choice))), (1, .ext (.lambda "setAlg" 0)),
     (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
    hp jh

private theorem algSkip_flat :
    settingsCtrlRunSkip 350 AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog
      (algInitState .flatLeanHashLife) = some (.unit, .unit, true, []) := rfl

private theorem algSkip_hash :
    settingsCtrlRunSkip 350 AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog
      (algInitState .hashLife) = some (.unit, .unit, true, []) := rfl

private theorem algSkip_lean :
    settingsCtrlRunSkip 350 AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog
      (algInitState .leanHashLife) = some (.unit, .unit, true, []) := rfl

private theorem algSkip_naive :
    settingsCtrlRunSkip 350 AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog
      (algInitState .naive) = some (.unit, .unit, true, []) := rfl

/-- 2-pass slot-table recomposition skipping soundness for `AlgorithmImplementationUi`. -/
theorem algorithmImplementationUi_skipping_soundness (choice : AlgorithmChoice) :
    ∃ st1 st2,
      Jvm.runJvmRes settingsCtrlHooks 350 AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog
        (algInitState choice { user := default } {}) = some (.unit, st1) ∧
      Jvm.runJvmRes settingsCtrlHooks 350 AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog
        (algInitState choice (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  cases choice with
  | flatLeanHashLife => exact settingsCtrlSkip_of_eval _ _ _ (fun _ _ => rfl) algSkip_flat
  | hashLife => exact settingsCtrlSkip_of_eval _ _ _ (fun _ _ => rfl) algSkip_hash
  | leanHashLife => exact settingsCtrlSkip_of_eval _ _ _ (fun _ _ => rfl) algSkip_lean
  | naive => exact settingsCtrlSkip_of_eval _ _ _ (fun _ _ => rfl) algSkip_naive

private def darkInitState (choice : DarkThemeChoice) (hp : SettingsCtrlHeap) (jh : Jvm.JvmHeap SettingsCtrlExt) :
    Jvm.JvmState SettingsCtrlExt SettingsCtrlHeap :=
  initComposeState
    [(0, .ext (.user (.darkType choice))), (1, .ext (.lambda "setDark" 0)),
     (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
    hp jh

private theorem darkSkip_followSystem :
    settingsCtrlRunSkip 520 DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog
      (darkInitState .followSystem) = some (.unit, .unit, true, []) := rfl

private theorem darkSkip_dark :
    settingsCtrlRunSkip 520 DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog
      (darkInitState .dark) = some (.unit, .unit, true, []) := rfl

private theorem darkSkip_light :
    settingsCtrlRunSkip 520 DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog
      (darkInitState .light) = some (.unit, .unit, true, []) := rfl

/-- 2-pass slot-table recomposition skipping soundness for `DarkThemeConfigUi`. -/
theorem darkThemeConfigUi_skipping_soundness (choice : DarkThemeChoice) :
    ∃ st1 st2,
      Jvm.runJvmRes settingsCtrlHooks 520 DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog
        (darkInitState choice { user := default } {}) = some (.unit, st1) ∧
      Jvm.runJvmRes settingsCtrlHooks 520 DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog
        (darkInitState choice (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  cases choice
  · exact settingsCtrlSkip_of_eval _ _ _ (fun _ _ => rfl) darkSkip_followSystem
  · exact settingsCtrlSkip_of_eval _ _ _ (fun _ _ => rfl) darkSkip_dark
  · exact settingsCtrlSkip_of_eval _ _ _ (fun _ _ => rfl) darkSkip_light

private def clipInitState (enabled : Bool) (hp : SettingsCtrlHeap) (jh : Jvm.JvmHeap SettingsCtrlExt) :
    Jvm.JvmState SettingsCtrlExt SettingsCtrlHeap :=
  initComposeState
    [(0, .i32 (if enabled then 1 else 0)), (1, .ext (.lambda "setClip" 0)),
     (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
    hp jh

private theorem clipSkip_false :
    settingsCtrlRunSkip 320 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_prog
      (clipInitState false) = some (.unit, .unit, true, []) := rfl

private theorem clipSkip_true :
    settingsCtrlRunSkip 320 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_prog
      (clipInitState true) = some (.unit, .unit, true, []) := rfl

/-- 2-pass slot-table recomposition skipping soundness for `EnableClipboardWatchingUi`. -/
theorem enableClipboardWatchingUi_skipping_soundness (enabled : Bool) :
    ∃ st1 st2,
      Jvm.runJvmRes settingsCtrlHooks 320 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_prog
        (clipInitState enabled { user := default } {}) = some (.unit, st1) ∧
      Jvm.runJvmRes settingsCtrlHooks 320 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_prog
        (clipInitState enabled (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  cases enabled
  · exact settingsCtrlSkip_of_eval _ _ _ (fun _ _ => rfl) clipSkip_false
  · exact settingsCtrlSkip_of_eval _ _ _ (fun _ _ => rfl) clipSkip_true

end UiSettings.KotlinJvmVerification

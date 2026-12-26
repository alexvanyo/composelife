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
import models.ControlsUiModel

namespace UiMobile.ControlsJvmSemantics
open ComposeJvm
open UiMobile.ControlsUiModel

/-! ### Class & Interface Name Constants -/

def textFieldDropdownKtClass : String :=
  "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt"

def editableSliderKtClass : String :=
  "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt"

def editableSliderStateImplClass : String :=
  "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$editableSliderState$1$1"

def editableSliderStateInterface : String :=
  "com/alexvanyo/composelife/ui/mobile/component/EditableSliderState"

def composableSingletonsEditableSliderClass : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$EditableSliderKt"

def dropdownOptionIteratorClass : String :=
  "com/alexvanyo/composelife/ui/mobile/component/DropdownOptionListIterator"

def editableSliderDescExplicit : String :=
  "(Lkotlin/jvm/functions/Function3;Lkotlin/jvm/functions/Function1;Ljava/lang/String;" ++
  "Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;" ++
  "Lkotlin/jvm/functions/Function2;Lkotlin/ranges/ClosedRange;" ++
  "Lcom/alexvanyo/composelife/ui/mobile/component/SliderBijection;" ++
  "Lkotlinx/serialization/KSerializer;Landroidx/compose/ui/Modifier;ZI" ++
  "Lkotlin/jvm/functions/Function0;Landroidx/compose/material3/SliderColors;" ++
  "Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;" ++
  "Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;" ++
  "Landroidx/compose/foundation/text/input/InputTransformation;" ++
  "Landroidx/compose/runtime/Composer;III)V"

/-! ### Exact Integer Range Coercion & Domain Extensions -/

/-- Exact integer clamping matching `Comparable.coerceIn(ClosedRange)` for `lo ≤ hi`. -/
def coerceInInt (v lo hi : Int) : Int :=
  if v < lo then lo else if v > hi then hi else v

/-- Format a closed integer range `"lo..hi"`. -/
def formatIntRange (lo hi : Int) : String :=
  s!"{lo}..{hi}"

/-- Minimal fail-closed domain extension values for `TextFieldDropdownKt`, `EditableSliderKt`,
    `EditableSliderKt$rememberEditableSliderState$editableSliderState$1$1`, and
    `ComposableSingletons$EditableSliderKt`. -/
inductive ControlsUserExt where
  -- TextFieldDropdown
  | dropdownOption (opt : DropdownOptionModel)
  | dropdownOptionList (opts : List DropdownOptionModel)
  | parameterizedString (text : String)
  | textFieldState (text : String)
  | textFieldLineLimitsSingleLine
  | textFieldDecorator (id : Nat)
  | outlinedTextFieldDefaults
  | textFieldLabelScope
  -- Caller-supplied callbacks
  | setValueFn
  | labelAndValueTextFn
  | valueTextFn
  | textToValueFn
  | onSessionValueChangeFn
  | onValueChangeFinishedFn
  | performDefaultActionFn
  -- EditableSlider & EditableSliderState
  | sliderVal (v : Int)
  | closedIntRange (lo hi : Int)
  | uuid (id : Nat)
  | uuidCompanion
  | sessionValue (sv : SessionValueModel Int)
  | localSessionInfo (localSessionId : Nat)
  | sessionValueHolder (sv : SessionValueModel Int) (localSessionId : Nat)
  | kSerializer (tag : String)
  | sliderBijection (tag : String)
  | sliderColors (tag : String)
  | sliderDefaults
  | inputTransformationCompanion
  | inputTransformation (tag : String)
  | focusRequester (id : Nat)
  | focusState (isFocused : Bool)
  | keyboardOptions (imeAction : String)
  | imeActionCompanion
  | composableSingletonsEditableSlider
  | methodRefOnSliderValueChange (stateAddr : Nat)
  | methodRefOnTextFieldFocusChanged (stateAddr : Nat)
  | launchedEffectBlock (stateRefId : Nat) (holderSessionId : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap tracking callback invocations, fresh UUIDs, focus requests, decorators, and launched effects. -/
structure ControlsUserHeap where
  setValueCalls : List DropdownOptionModel := []
  nextUuid : Nat := 1
  nextFocusRequesterId : Nat := 1
  focusRequests : List Nat := []
  defaultKeyboardActionCalls : Nat := 0
  sessionValueCommits : List (SessionValueCommit Int) := []
  finishedCalls : Nat := 0
  launchedEffects : List (Nat × Nat) := []
  decorators : List (Nat × List (String × String) × List UiNode) := []
  nextDecoratorId : Nat := 1
  deriving BEq, Repr, Inhabited

abbrev ControlsExt := ComposeExt ControlsUserExt
abbrev ControlsHeap := ComposeHeap ControlsUserExt ControlsUserHeap
abbrev ControlsVal := Jvm.JvmVal ControlsExt
abbrev ControlsState := Jvm.JvmState ControlsExt ControlsHeap

/-- Active-group `ControlsHeap` for standalone `@Composable` lambda execution. -/
def controlsLambdaInitHeap (u : ControlsUserHeap := default) : ControlsHeap :=
  { composer := Compose.startRestartGroup {} 0, user := u }

/-! ### Heap Allocation & Inspection Helpers -/

/-- Subtype relation for `ControlsJvmSemantics` heap instances. -/
def controlsIsSubtypeOf (sub sup : String) : Bool :=
  if sub == sup || sup == "java/lang/Object" then true
  else match sub, sup with
  | c, s =>
    (c == editableSliderStateImplClass && s == editableSliderStateInterface) ||
    (c == dropdownOptionIteratorClass && s == "java/util/Iterator") ||
    Jvm.defaultIsSubtypeOf sub sup

/-- Allocate an uninitialized `EditableSliderState` anonymous-object instance on `jh`. -/
def allocUninitEditableSliderState (jh : Jvm.JvmHeap ControlsExt) : Nat × Jvm.JvmHeap ControlsExt :=
  jh.alloc (.instance editableSliderStateImplClass
    [("$textToValue", .null),
     ("$valueRange", .null),
     ("$transientTextFieldState", .null),
     ("$textFieldSessionValueHolder", .null),
     ("$labelAndValueText", .null),
     ("$nonTransientValueText", .null),
     ("$onSessionValueChange", .null),
     ("$onValueChangeFinished", .null),
     ("$isFirstFocusedChanged$delegate", .null)])

/-- Allocate a fully initialized `EditableSliderState` anonymous-object instance on `jh`. -/
def allocEditableSliderState (jh : Jvm.JvmHeap ControlsExt)
    (lo hi : Int) (transientText nonTransientText : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (hasOnValueChangeFinished : Bool) (isFirstStateId : Nat) :
    Nat × Jvm.JvmHeap ControlsExt :=
  let finVal : ControlsVal :=
    if hasOnValueChangeFinished then .ext (.user .onValueChangeFinishedFn) else .null
  jh.alloc (.instance editableSliderStateImplClass
    [("$isFirstFocusedChanged$delegate", .ext (.stateRef isFirstStateId)),
     ("$onValueChangeFinished", finVal),
     ("$onSessionValueChange", .ext (.user .onSessionValueChangeFn)),
     ("$nonTransientValueText", .str nonTransientText),
     ("$labelAndValueText", .ext (.user .labelAndValueTextFn)),
     ("$textFieldSessionValueHolder", .ext (.user (.sessionValueHolder persisted localSessionId))),
     ("$transientTextFieldState", .ext (.user (.textFieldState transientText))),
     ("$valueRange", .ext (.user (.closedIntRange lo hi))),
     ("$textToValue", .ext (.user .textToValueFn))])

/-! ### Cross-Method Dispatch Table & O(1) Arity Table -/

/-- Callbacks for cross-method dispatch between lifted `TextFieldDropdown` / `EditableSlider` `*_prog`s
    and caller-supplied pure functions (`textToValue`, `valueText`, `labelAndValueText`). -/
structure ControlsDispatch where
  -- Caller-supplied pure functions for EditableSlider
  textToValue : String → Option Int := fun _ => none
  valueText : Int → String := fun v => toString v
  labelAndValueText : Int → String := fun v => s!"Label({v})"
  -- TextFieldDropdown cross-method dispatch
  runTfdGetShowing : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  runTfdSetShowing : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  -- EditableSliderState & rememberEditableSliderState cross-method dispatch
  runStateInit : Nat → List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ _ => none
  runStateParseValue : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  runStateGetTransient : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  runStateGetCurrent : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  runStateGetTextFieldState : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  runStateGetSliderLabel : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  runStateGetPlaceholderText : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  runStateIsError : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  runGetIsFirst : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  runSetIsFirst : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  runAccessGetIsFirst : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  runAccessSetIsFirst : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  runGetUpdatedState : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  runRememberEditableSliderState : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  runGetSingletonLambdaNeg705 : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  runGetSingletonLambda264 : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ => none
  runEditableSliderExplicit : List ControlsVal → Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Option ControlsVal × Jvm.JvmHeap ControlsExt × ControlsHeap) :=
    fun args jh hp => some (none, jh, recordRecompose hp args)
  invokeComposable : String → List ControlsVal → List ControlsVal →
    Jvm.JvmHeap ControlsExt → ControlsHeap →
    Option (Jvm.JvmHeap ControlsExt × ControlsHeap) := fun _ _ _ _ _ => none

/-- Run a composable lambda (`Function2` or `Function3`) on a fresh child-tree `ControlsHeap`,
    returning its emitted child `UiNode`s while threading `composer`, `lambdas`, `user`, and `jvmHeap`. -/
def runControlsChildLambda
    (disp : ControlsDispatch)
    (lamVal : ControlsVal) (extraArgs : List ControlsVal)
    (jh : Jvm.JvmHeap ControlsExt) (hp : ControlsHeap) :
    Option (List UiNode × Jvm.JvmHeap ControlsExt × ControlsHeap) :=
  match lamVal with
  | .ext (.composableLambda _ target capId arity) | .ext (.lambda target capId arity) =>
    if arity != extraArgs.length then none
    else
      match getLambda? hp capId with
      | some (storedTarget, caps) =>
        if storedTarget == target then
          let childHp : ControlsHeap := { hp with frameStack := [], rootNodes := [] }
          match disp.invokeComposable target caps extraArgs jh childHp with
          | some (jh', childHp') =>
            let mergedHp : ControlsHeap :=
              { hp with
                composer := childHp'.composer
                lambdas := childHp'.lambdas
                nextLambdaId := childHp'.nextLambdaId
                nextInteractionSourceId := childHp'.nextInteractionSourceId
                user := childHp'.user }
            some (childHp'.rootNodes, jh', mergedHp)
          | none => none
        else none
      | none => none
  | _ => none

/-- Run an optional composable lambda slot (`null` -> `[]`). -/
def runOptionalControlsChildLambda
    (disp : ControlsDispatch)
    (lamVal : ControlsVal) (extraArgs : List ControlsVal)
    (jh : Jvm.JvmHeap ControlsExt) (hp : ControlsHeap) :
    Option (List UiNode × Jvm.JvmHeap ControlsExt × ControlsHeap) :=
  match lamVal with
  | .null => some ([], jh, hp)
  | v => runControlsChildLambda disp v extraArgs jh hp

/-- Compact O(1) descriptor-arity table for all methods and `LambdaMetafactory` sites in
    `TextFieldDropdownKt`, `EditableSliderKt`,
    `EditableSliderKt$rememberEditableSliderState$editableSliderState$1$1`, and
    `ComposableSingletons$EditableSliderKt`. -/
def controlsDescArity (cls method desc : String) : Option Nat :=
  if cls == "<invokedynamic-packed>" then
    match desc with
    | "()Lkotlin/jvm/functions/Function2;" => some 2
    | "(Landroidx/compose/runtime/MutableState;)Lkotlin/jvm/functions/Function0;" => some 16
    | "(Landroidx/compose/ui/focus/FocusRequester;)Landroidx/compose/foundation/text/input/KeyboardActionHandler;" => some 17
    | "(Landroidx/compose/runtime/MutableState;)Lkotlin/jvm/functions/Function2;" => some 18
    | "(Lcom/alexvanyo/composelife/ui/mobile/component/DropdownOption;)Lkotlin/jvm/functions/Function2;" => some 18
    | "(Lcom/alexvanyo/composelife/ui/mobile/component/EditableSliderState;)Lkotlin/jvm/functions/Function2;" => some 18
    | "(Ljava/lang/String;)Lkotlin/jvm/functions/Function2;" => some 18
    | "(Lkotlin/jvm/functions/Function2;)Lkotlin/jvm/functions/Function2;" => some 18
    | "(Ljava/lang/String;)Lkotlin/jvm/functions/Function3;" => some 19
    | "(Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/ui/mobile/component/DropdownOption;Landroidx/compose/runtime/MutableState;)Lkotlin/jvm/functions/Function0;" => some 48
    | "(Lkotlinx/collections/immutable/ImmutableList;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/MutableState;)Lkotlin/jvm/functions/Function3;" => some 51
    | "(Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/runtime/MutableState;Lkotlinx/collections/immutable/ImmutableList;Lkotlin/jvm/functions/Function1;)Lkotlin/jvm/functions/Function2;" => some 66
    | "(Ljava/lang/String;Lcom/alexvanyo/composelife/ui/mobile/component/DropdownOption;Lkotlinx/collections/immutable/ImmutableList;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 114
    | "(Lcom/alexvanyo/composelife/ui/mobile/component/EditableSliderState;Landroidx/compose/ui/focus/FocusRequester;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Landroidx/compose/foundation/text/input/InputTransformation;Landroidx/compose/ui/focus/FocusRequester;Ljava/lang/String;)Lkotlin/jvm/functions/Function2;" => some 130
    | "(Lkotlin/jvm/functions/Function3;Lkotlin/jvm/functions/Function1;Ljava/lang/String;Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlin/ranges/ClosedRange;Lcom/alexvanyo/composelife/ui/mobile/component/SliderBijection;Lkotlinx/serialization/KSerializer;Landroidx/compose/ui/Modifier;ZILkotlin/jvm/functions/Function0;Landroidx/compose/material3/SliderColors;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Landroidx/compose/foundation/text/input/InputTransformation;III)Lkotlin/jvm/functions/Function2;" => some 354
    | _ => none
  else match method with
  | "MutableInteractionSource" | "booleanValue" | "endDefaults" | "endMovableGroup" | "endNode"
  | "endReplaceGroup" | "endRestartGroup" | "getApplier" | "getApplyOnDeactivatedNodeAssertion"
  | "getConstructor" | "getCurrentCompositionLocalMap" | "getCurrentValue" | "getDefault"
  | "getDefaultsInvalid" | "getDisplayText" | "getDone-eUduSuo" | "getEmpty" | "getInfo"
  | "getInserting" | "getLambda$-705699693$ComposeLife_ui_mobile"
  | "getLambda$264578020$ComposeLife_ui_mobile" | "getLeadingIcon"
  | "getPlaceholderText" | "getSessionValue" | "getSetCompositeKeyHash" | "getSetMeasurePolicy"
  | "getSetModifier" | "getSetResolvedCompositionLocals" | "getText" | "getTextFieldState"
  | "getTopStart" | "getTransientValue" | "getValue" | "hasNext" | "invalidApplier" | "isError"
  | "isFocused" | "isTraceInProgress" | "iterator" | "next" | "random" | "rememberedValue"
  | "skipToGroupEnd" | "startDefaults" | "startReusableNode" | "toString" | "traceEventEnd"
  | "useNode" => some 0
  | "TextFieldDropdown$lambda$1" | "access$rememberEditableSliderState$lambda$1" | "changed"
  | "changedInstance" | "constructor-impl" | "createNode" | "getArrowDropDown" | "getArrowDropUp"
  | "getLocalSessionId" | "hashCode" | "nonNegativeDouble" | "parseValue"
  | "rememberEditableSliderState$lambda$1" | "rememberEditableSliderState$lambda$5" | "serializer"
  | "setValue" | "sourceInformationMarkerEnd" | "startReplaceGroup" | "startRestartGroup"
  | "updateChangedFlags" | "updateRememberedValue" | "updateScope" | "valueOf" => some 1
  | "TextFieldDropdown$lambda$2" | "access$rememberEditableSliderState$lambda$2" | "checkNotNull"
  | "checkNotNullParameter" | "coerceIn" | "colors" | "focusRequester"
  | "getCurrentCompositeKeyHashCode" | "getSliderLabel" | "materializeModifier"
  | "maybeCachedBoxMeasurePolicy" | "onFocusChanged" | "reconcile-impl" | "reifiedOperationMarker"
  | "rememberEditableSliderState$lambda$2" | "shouldExecute" | "sourceInformation"
  | "startMovableGroup" => some 2
  | "Decoration" | "composableLambdaInstance" | "parameterizedStringResource"
  | "rememberUpdatedState" | "set-impl" | "sourceInformationMarkerStart" => some 3
  | "LaunchedEffect" | "fillMaxWidth$default" | "mutableStateOf$default"
  | "requestFocus-3ESFkO8$default" | "traceEventStart" => some 4
  | "focusable$default" | "rememberComposableLambda" | "rememberSessionValueHolder"
  | "rememberTextFieldState-Le-punE" => some 5
  | "Icon-ww6aTOc" | "padding-qDBjuR0$default" => some 7
  | "TextFieldDropdown" | "clickable-oSLSa3U$default" => some 8
  | "rememberEditableSliderState" => some 10
  | "Container-4EFweAY" => some 11
  | "DropdownMenuItem" => some 12
  | "DropdownMenu-IlH_yew" => some 16
  | "LabeledSlider" => some 17
  | "decorator" => some 21
  | "Text-Nvy7gAk" => some 22
  | "EditableSlider" => some 23
  | "TextField" => some 30
  | "invoke" =>
    match cls with
    | "kotlin/jvm/functions/Function0" => some 0
    | "kotlin/jvm/functions/Function1" => some 1
    | "kotlin/jvm/functions/Function2" => some 2
    | "kotlin/jvm/functions/Function3" => some 3
    | _ => none
  | "<init>" =>
    match cls with
    | "java/lang/Object"
    | "androidx/compose/ui/focus/FocusRequester" => some 0
    | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$EditableSlider$2$1"
    | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$EditableSlider$3$1$1" => some 1
    | "com/alexvanyo/composelife/sessionvalue/SessionValue"
    | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$1$1" => some 3
    | "androidx/compose/foundation/text/input/TextFieldState" => some 4
    | "androidx/compose/foundation/text/KeyboardOptions" => some 9
    | c =>
      if c == composableSingletonsEditableSliderClass then some 0
      else if c == editableSliderStateImplClass then some 9
      else none
  | _ => none

/-! ### Fail-Closed `JvmHooks` Builder -/

/-- Extract the callback name passed as `LabeledSlider.onValueChange`. -/
def extractSliderCbName? : ControlsVal → Option String
  | .ext (.user (.methodRefOnSliderValueChange _)) => some "onSliderValueChange"
  | v => extractStr? v

/-- Fail-closed Compose JVM hooks for `TextFieldDropdownKt`, `EditableSliderKt`,
    `EditableSliderKt$rememberEditableSliderState$editableSliderState$1$1`, and
    `ComposableSingletons$EditableSliderKt`. -/
def mkControlsHooks
    (disp : ControlsDispatch := {}) :
    Jvm.JvmHooks ControlsExt ControlsHeap :=
  let base : Jvm.JvmHooks ControlsExt ControlsHeap := mkComposeHooks
    (isSubtypeOf := controlsIsSubtypeOf)
    (descArity := controlsDescArity)
    (userEqualsModeled := fun
      | .dropdownOption _ | .dropdownOptionList _ | .textFieldState _
      | .sliderVal _ | .closedIntRange _ _ | .uuid _ | .sessionValue _
      | .sessionValueHolder _ _ | .kSerializer _ | .sliderBijection _
      | .sliderColors _ | .inputTransformation _ | .focusRequester _
      | .composableSingletonsEditableSlider
      | .setValueFn | .labelAndValueTextFn | .valueTextFn | .textToValueFn
      | .onSessionValueChangeFn | .onValueChangeFinishedFn | .performDefaultActionFn => true
      | _ => false)
    (userRefEq? := fun a b =>
      match a, b with
      | .dropdownOption x, .dropdownOption y => some (x == y)
      | .dropdownOptionList x, .dropdownOptionList y => some (x == y)
      | .textFieldState x, .textFieldState y => some (x == y)
      | .sessionValue x, .sessionValue y => some (x == y)
      | .sessionValueHolder x ix, .sessionValueHolder y iy => some (x == y && ix == iy)
      | .kSerializer x, .kSerializer y => some (x == y)
      | .sliderBijection x, .sliderBijection y => some (x == y)
      | .sliderColors x, .sliderColors y => some (x == y)
      | .inputTransformation x, .inputTransformation y => some (x == y)
      | .focusRequester x, .focusRequester y => some (x == y)
      | .composableSingletonsEditableSlider, .composableSingletonsEditableSlider => some true
      | .outlinedTextFieldDefaults, .outlinedTextFieldDefaults => some true
      | .sliderDefaults, .sliderDefaults => some true
      | .uuidCompanion, .uuidCompanion => some true
      | .setValueFn, .setValueFn => some true
      | .labelAndValueTextFn, .labelAndValueTextFn => some true
      | .valueTextFn, .valueTextFn => some true
      | .textToValueFn, .textToValueFn => some true
      | .onSessionValueChangeFn, .onSessionValueChangeFn => some true
      | .onValueChangeFinishedFn, .onValueChangeFinishedFn => some true
      | .performDefaultActionFn, .performDefaultActionFn => some true
      | _, _ => none)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .dropdownOption _, "com/alexvanyo/composelife/ui/mobile/component/DropdownOption"
      | .dropdownOptionList _, "kotlinx/collections/immutable/ImmutableList"
      | .dropdownOptionList _, "java/lang/Iterable"
      | .dropdownOptionList _, "java/util/List"
      | .textFieldState _, "androidx/compose/foundation/text/input/TextFieldState"
      | .textFieldLineLimitsSingleLine, "androidx/compose/foundation/text/input/TextFieldLineLimits"
      | .sliderVal _, "java/lang/Comparable"
      | .closedIntRange _ _, "kotlin/ranges/ClosedRange"
      | .kSerializer _, "kotlinx/serialization/KSerializer"
      | .sliderBijection _, "com/alexvanyo/composelife/ui/mobile/component/SliderBijection"
      | .sliderColors _, "androidx/compose/material3/SliderColors"
      | .inputTransformationCompanion, "androidx/compose/foundation/text/input/InputTransformation"
      | .inputTransformation _, "androidx/compose/foundation/text/input/InputTransformation"
      | .focusRequester _, "androidx/compose/ui/focus/FocusRequester"
      | .focusState _, "androidx/compose/ui/focus/FocusState"
      | .setValueFn, "kotlin/jvm/functions/Function1"
      | .valueTextFn, "kotlin/jvm/functions/Function1"
      | .textToValueFn, "kotlin/jvm/functions/Function1"
      | .onSessionValueChangeFn, "kotlin/jvm/functions/Function2"
      | .labelAndValueTextFn, "kotlin/jvm/functions/Function3"
      | .onValueChangeFinishedFn, "kotlin/jvm/functions/Function0"
      | .performDefaultActionFn, "kotlin/jvm/functions/Function0"
      | .methodRefOnSliderValueChange _, "kotlin/reflect/KFunction"
      | .methodRefOnSliderValueChange _, "kotlin/jvm/functions/Function1"
      | .methodRefOnTextFieldFocusChanged _, "kotlin/reflect/KFunction"
      | .methodRefOnTextFieldFocusChanged _, "kotlin/jvm/functions/Function1"
      | .launchedEffectBlock _ _, "kotlin/jvm/functions/Function2" =>
        some (.ext (.user u))
      | .composableSingletonsEditableSlider, c =>
        if c == composableSingletonsEditableSliderClass then some (.ext (.user u)) else none
      | _, _ => none)
    (userGetStatic := fun _ cls field _ =>
      match cls, field with
      | "androidx/compose/foundation/text/input/TextFieldLineLimits$SingleLine", "INSTANCE" =>
        some (.ext (.user .textFieldLineLimitsSingleLine))
      | "androidx/compose/material3/OutlinedTextFieldDefaults", "INSTANCE" =>
        some (.ext (.user .outlinedTextFieldDefaults))
      | "androidx/compose/material3/SliderDefaults", "INSTANCE" =>
        some (.ext (.user .sliderDefaults))
      | "androidx/compose/foundation/text/input/InputTransformation", "Companion" =>
        some (.ext (.user .inputTransformationCompanion))
      | "androidx/compose/ui/text/input/ImeAction", "Companion" =>
        some (.ext (.user .imeActionCompanion))
      | "kotlin/uuid/Uuid", "Companion" =>
        some (.ext (.user .uuidCompanion))
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "$stable" =>
        some (.i32 0)
      | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$EditableSlider$1", "INSTANCE" =>
        some (.ext (.lambda "EditableSlider$1" 0 2))
      | c, "INSTANCE" =>
        if c == composableSingletonsEditableSliderClass then
          some (.ext (.user .composableSingletonsEditableSlider))
        else none
      | _, _ => none)
    (userInvokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/foundation/text/input/TextFieldState", "<init>",
          [.allocRef "androidx/compose/foundation/text/input/TextFieldState",
           .str initialText, .i64 _, .i32 mask, handler] =>
        if handler.isNull && (mask &&& 2) != 0 then
          some (some (.ext (.user (.textFieldState initialText))), st.jvmHeap, st.heap)
        else none
      | "androidx/compose/ui/focus/FocusRequester", "<init>",
          [.allocRef "androidx/compose/ui/focus/FocusRequester"] =>
        let id := st.heap.user.nextFocusRequesterId
        let hp' := { st.heap with user := { st.heap.user with nextFocusRequesterId := id + 1 } }
        some (some (.ext (.user (.focusRequester id))), st.jvmHeap, hp')
      | "androidx/compose/foundation/text/KeyboardOptions", "<init>",
          [.allocRef "androidx/compose/foundation/text/KeyboardOptions",
           _, _, _, .i32 imeActionCode, _, _, _, .i32 mask, handler] =>
        if handler.isNull && (mask &&& 8) == 0 && imeActionCode == 7 then
          some (some (.ext (.user (.keyboardOptions "Done"))), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/sessionvalue/SessionValue", "<init>",
          [.allocRef "com/alexvanyo/composelife/sessionvalue/SessionValue",
           .ext (.user (.uuid sid)), .ext (.user (.uuid vid)), .ext (.user (.sliderVal v))] =>
        some (some (.ext (.user (.sessionValue { sessionId := sid, valueId := vid, value := v }))),
          st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$EditableSlider$2$1", "<init>",
          [.allocRef "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$EditableSlider$2$1",
           .heapRef addr] =>
        some (some (.ext (.user (.methodRefOnSliderValueChange addr))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$EditableSlider$3$1$1", "<init>",
          [.allocRef "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$EditableSlider$3$1$1",
           .heapRef addr] =>
        some (some (.ext (.user (.methodRefOnTextFieldFocusChanged addr))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$1$1",
          "<init>",
          [.allocRef "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$1$1",
           .ext (.stateRef sid), .ext (.user (.sessionValueHolder _ locSid)), .null] =>
        some (some (.ext (.user (.launchedEffectBlock sid locSid))), st.jvmHeap, st.heap)
      | c, "<init>", [.allocRef c'] =>
        if c == composableSingletonsEditableSliderClass && c' == composableSingletonsEditableSliderClass then
          some (some (.ext (.user .composableSingletonsEditableSlider)), st.jvmHeap, st.heap)
        else none
      | c, "<init>", .allocRef c' :: initArgs =>
        if c == editableSliderStateImplClass && c' == editableSliderStateImplClass then
          let (addr, jh1) := allocUninitEditableSliderState st.jvmHeap
          (disp.runStateInit addr initArgs jh1 st.heap).map fun (jh2, hp2) =>
            (some (.heapRef addr), jh2, hp2)
        else none
      | c, "parseValue", _ =>
        if c == editableSliderStateImplClass then
          disp.runStateParseValue args st.jvmHeap st.heap
        else none
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/foundation/text/input/TextFieldState", "getText",
          [.ext (.user (.textFieldState txt))] =>
        some (some (.str txt), st.jvmHeap, st.heap)
      | "androidx/compose/material3/SliderDefaults", "colors",
          [.ext (.user .sliderDefaults), .ext .composer, _] =>
        some (some (.ext (.user (.sliderColors "default"))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/text/input/ImeAction$Companion", "getDone-eUduSuo",
          [.ext (.user .imeActionCompanion)] =>
        some (some (.i32 7), st.jvmHeap, st.heap)
      | "kotlin/uuid/Uuid$Companion", "random", [.ext (.user .uuidCompanion)] =>
        let id := st.heap.user.nextUuid
        let hp' := { st.heap with user := { st.heap.user with nextUuid := id + 1 } }
        some (some (.ext (.user (.uuid id))), st.jvmHeap, hp')
      | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getValue",
          [.ext (.user (.sessionValue sv))] =>
        some (some (.ext (.user (.sliderVal sv.value))), st.jvmHeap, st.heap)
      | "androidx/compose/material3/OutlinedTextFieldDefaults", "Container-4EFweAY",
          [.ext (.user .outlinedTextFieldDefaults), enVal, errVal, .ext (.interactionSource _),
           _, _, _, _, _, .ext .composer, .i32 _, .i32 _] =>
        match extractBool? enVal, extractBool? errVal with
        | some en, some err =>
          let node := UiNode.custom "OutlinedTextFieldDefaults.Container"
            [ ("enabled", if en then "true" else "false"),
              ("isError", if err then "true" else "false") ]
            [] []
          some (none, st.jvmHeap, emitNode st.heap node)
        | _, _ => none
      | "androidx/compose/material3/OutlinedTextFieldDefaults", "decorator",
          [.ext (.user .outlinedTextFieldDefaults),
           .ext (.user (.textFieldState txt)), enVal, .ext (.user .textFieldLineLimitsSingleLine),
           .null, .ext (.interactionSource _), .null,
           labelLam, .null, leadingIconVal, trailingIconLam,
           .null, .null, .null, errVal, .null, .null, containerLam,
           .ext .composer, .i32 _, .i32 _, .i32 _] =>
        match extractBool? enVal, extractBool? errVal with
        | some en, some false =>
          match runControlsChildLambda disp labelLam [.ext (.user .textFieldLabelScope), .ext .composer, .i32 0]
              st.jvmHeap st.heap with
          | some (labelNodes, jh1, hp1) =>
            match runControlsChildLambda disp trailingIconLam [.ext .composer, .i32 0] jh1 hp1 with
            | some (trailingNodes, jh2, hp2) =>
              match runControlsChildLambda disp containerLam [.ext .composer, .i32 0] jh2 hp2 with
              | some (containerNodes, jh3, hp3) =>
                let hasLead := !leadingIconVal.isNull
                let props :=
                  [ ("text", txt),
                    ("enabled", if en then "true" else "false"),
                    ("lineLimits", "SingleLine"),
                    ("hasLeadingIcon", if hasLead then "true" else "false") ]
                let children :=
                  [ UiNode.custom "Label" [] [] labelNodes,
                    UiNode.custom "TrailingIcon" [] [] trailingNodes,
                    UiNode.custom "Container" [] [] containerNodes ]
                let decId := hp3.user.nextDecoratorId
                let hp4 := { hp3 with user :=
                  { hp3.user with
                    decorators := (decId, props, children) :: hp3.user.decorators
                    nextDecoratorId := decId + 1 } }
                some (some (.ext (.user (.textFieldDecorator decId))), jh3, hp4)
              | none => none
            | none => none
          | none => none
        | _, _ => none
      | c, "getLambda$-705699693$ComposeLife_ui_mobile", _ =>
        if c == composableSingletonsEditableSliderClass then
          disp.runGetSingletonLambdaNeg705 args st.jvmHeap st.heap
        else none
      | c, "getLambda$264578020$ComposeLife_ui_mobile", _ =>
        if c == composableSingletonsEditableSliderClass then
          disp.runGetSingletonLambda264 args st.jvmHeap st.heap
        else none
      | c, "getTransientValue", _ =>
        if c == editableSliderStateImplClass then
          disp.runStateGetTransient args st.jvmHeap st.heap
        else none
      | c, "getCurrentValue", _ =>
        if c == editableSliderStateImplClass then
          disp.runStateGetCurrent args st.jvmHeap st.heap
        else none
      | _, _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/mobile/component/DropdownOption", "getDisplayText",
          [.ext (.user (.dropdownOption opt))] =>
        some (some (.ext (.user (.parameterizedString opt.displayText))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/component/DropdownOption", "getLeadingIcon",
          [.ext (.user (.dropdownOption opt))] =>
        let ret : ControlsVal :=
          match opt.leadingIconTag with
          | some tag => .ext (.lambda tag 0 2)
          | none => .null
        some (some ret, st.jvmHeap, st.heap)
      | "androidx/compose/foundation/text/input/TextFieldDecorator", "Decoration",
          [.ext (.user (.textFieldDecorator decId)), innerLam, .ext .composer, .i32 _] =>
        match (st.heap.user.decorators.find? (fun p => p.1 == decId)).map Prod.snd with
        | some (props, children) =>
          (runControlsChildLambda disp innerLam [.ext .composer, .i32 0] st.jvmHeap st.heap).map
            fun (innerNodes, jh', hp') =>
              let node := UiNode.custom "OutlinedTextFieldDefaults.Decoration" props []
                (children ++ [UiNode.custom "InnerTextField" [] [] innerNodes])
              (none, jh', emitNode hp' node)
        | none => none
      | "java/lang/Iterable", "iterator", [.ext (.user (.dropdownOptionList opts))] =>
        let (iterAddr, jh') := st.jvmHeap.alloc (.instance dropdownOptionIteratorClass
          [("remaining", .ext (.user (.dropdownOptionList opts)))])
        some (some (.heapRef iterAddr), jh', st.heap)
      | "java/util/Iterator", "hasNext", [.heapRef iterAddr] =>
        match st.jvmHeap.get? iterAddr with
        | some (.instance cls [("remaining", .ext (.user (.dropdownOptionList rem)))]) =>
          if cls == dropdownOptionIteratorClass then
            some (some (.i32 (if rem.isEmpty then 0 else 1)), st.jvmHeap, st.heap)
          else none
        | _ => none
      | "java/util/Iterator", "next", [.heapRef iterAddr] =>
        match st.jvmHeap.get? iterAddr with
        | some (.instance cls [("remaining", .ext (.user (.dropdownOptionList (o :: rest))))]) =>
          if cls == dropdownOptionIteratorClass then
            let jh' := st.jvmHeap.set iterAddr
              (.instance dropdownOptionIteratorClass [("remaining", .ext (.user (.dropdownOptionList rest)))])
            some (some (.ext (.user (.dropdownOption o))), jh', st.heap)
          else none
        | _ => none
      | "androidx/compose/ui/focus/FocusState", "isFocused", [.ext (.user (.focusState f))] =>
        some (some (.i32 (if f then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", "getSessionValue",
          [.ext (.user (.sessionValueHolder sv _))] =>
        some (some (.ext (.user (.sessionValue sv))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", "getInfo",
          [.ext (.user (.sessionValueHolder _ locSid))] =>
        some (some (.ext (.user (.localSessionInfo locSid))), st.jvmHeap, st.heap)
      | c, "getCurrentValue", _ =>
        if c == editableSliderStateInterface then
          disp.runStateGetCurrent args st.jvmHeap st.heap
        else none
      | c, "getTextFieldState", _ =>
        if c == editableSliderStateInterface then
          disp.runStateGetTextFieldState args st.jvmHeap st.heap
        else none
      | c, "getSliderLabel", _ =>
        if c == editableSliderStateInterface then
          disp.runStateGetSliderLabel args st.jvmHeap st.heap
        else none
      | c, "getPlaceholderText", _ =>
        if c == editableSliderStateInterface then
          disp.runStateGetPlaceholderText args st.jvmHeap st.heap
        else none
      | c, "isError", _ =>
        if c == editableSliderStateInterface then
          disp.runStateIsError args st.jvmHeap st.heap
        else none
      | "kotlin/jvm/functions/Function0", "invoke", [.ext (.user .onValueChangeFinishedFn)] =>
        let hp' := { st.heap with user := { st.heap.user with finishedCalls := st.heap.user.finishedCalls + 1 } }
        some (some (.ext .unitObj), st.jvmHeap, hp')
      | "kotlin/jvm/functions/Function0", "invoke", [.ext (.user .performDefaultActionFn)] =>
        let hp' := { st.heap with user :=
          { st.heap.user with defaultKeyboardActionCalls := st.heap.user.defaultKeyboardActionCalls + 1 } }
        some (some (.ext .unitObj), st.jvmHeap, hp')
      | "kotlin/jvm/functions/Function1", "invoke",
          [.ext (.user .setValueFn), .ext (.user (.dropdownOption opt))] =>
        let hp' := { st.heap with user :=
          { st.heap.user with setValueCalls := st.heap.user.setValueCalls ++ [opt] } }
        some (some (.ext .unitObj), st.jvmHeap, hp')
      | "kotlin/jvm/functions/Function1", "invoke",
          [.ext (.user .textToValueFn), .str txt] =>
        let ret : ControlsVal :=
          match disp.textToValue txt with
          | some v => .ext (.user (.sliderVal v))
          | none => .null
        some (some ret, st.jvmHeap, st.heap)
      | "kotlin/jvm/functions/Function1", "invoke",
          [.ext (.user .valueTextFn), .ext (.user (.sliderVal v))] =>
        some (some (.str (disp.valueText v)), st.jvmHeap, st.heap)
      | "kotlin/jvm/functions/Function2", "invoke",
          [.ext (.user .onSessionValueChangeFn),
           .ext (.user (.sessionValue expSv)), .ext (.user (.sessionValue newSv))] =>
        let c : SessionValueCommit Int := { expected := expSv, newValue := newSv }
        let hp' := { st.heap with user :=
          { st.heap.user with sessionValueCommits := st.heap.user.sessionValueCommits ++ [c] } }
        some (some (.ext .unitObj), st.jvmHeap, hp')
      | "kotlin/jvm/functions/Function3", "invoke",
          [.ext (.user .labelAndValueTextFn), .ext (.user (.sliderVal v)), .ext .composer, _] =>
        some (some (.str (disp.labelAndValueText v)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method desc args =>
      match cls, method, args with
      -- Padding & Clickable modifiers
      | "androidx/compose/foundation/layout/PaddingKt", "padding-qDBjuR0$default",
          [modVal, _, .f32 topDp, _, _, .i32 mask, handler] =>
        if !handler.isNull || (mask &&& 2) != 0 || (mask &&& 13) != 13 then none
        else
          (extractMods? modVal).map fun ms =>
            (some (.ext (.modifier (ms ++ [.custom "paddingTopDp" [Nat.repr topDp.toBits.toNat]]))),
              st.jvmHeap, st.heap)
      | "androidx/compose/foundation/ClickableKt", "clickable-oSLSa3U$default",
          [modVal, enVal, _, _, _, onClickVal, .i32 mask, handler] =>
        if !handler.isNull || (mask &&& 16) != 0 then none
        else
          let enabled? : Option Bool :=
            if (mask &&& 1) != 0 then some true else extractBool? enVal
          match extractMods? modVal, enabled?, extractStr? onClickVal with
          | some ms, some en, some clickNm =>
            some (some (.ext (.modifier (ms ++ [.clickable en none clickNm]))), st.jvmHeap, st.heap)
          | _, _, _ => none
      -- Focus modifiers & requestFocus
      | "androidx/compose/ui/focus/FocusRequesterModifierKt", "focusRequester",
          [modVal, .ext (.user (.focusRequester frId))] =>
        (extractMods? modVal).map fun ms =>
          (some (.ext (.modifier (ms ++ [.custom "focusRequester" [Nat.repr frId]]))),
            st.jvmHeap, st.heap)
      | "androidx/compose/foundation/FocusableKt", "focusable$default",
          [modVal, enVal, _, .i32 mask, handler] =>
        if !handler.isNull then none
        else
          let enabled? : Option Bool :=
            if (mask &&& 1) != 0 then some true else extractBool? enVal
          match extractMods? modVal, enabled? with
          | some ms, some en =>
            let tag := if en then "true" else "false"
            some (some (.ext (.modifier (ms ++ [.custom "focusable" [tag]]))), st.jvmHeap, st.heap)
          | _, _ => none
      | "androidx/compose/ui/focus/FocusChangedModifierKt", "onFocusChanged",
          [modVal, cbVal] =>
        let cbName? : Option String :=
          match cbVal with
          | .ext (.user (.methodRefOnTextFieldFocusChanged _)) => some "onTextFieldFocusChanged"
          | _ => extractStr? cbVal
        match extractMods? modVal, cbName? with
        | some ms, some cbNm =>
          some (some (.ext (.modifier (ms ++ [.custom "onFocusChanged" [cbNm]]))), st.jvmHeap, st.heap)
        | _, _ => none
      | "androidx/compose/ui/focus/FocusRequester", "requestFocus-3ESFkO8$default",
          [.ext (.user (.focusRequester frId)), _, .i32 _, handler] =>
        if !handler.isNull then none
        else
          let hp' := { st.heap with user :=
            { st.heap.user with focusRequests := st.heap.user.focusRequests ++ [frId] } }
          some (some (.i32 1), st.jvmHeap, hp')
      -- ParameterizedString & Material3 DropdownMenu / DropdownMenuItem
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
          "parameterizedStringResource",
          [.ext (.user (.parameterizedString txt)), .ext .composer, .i32 _] =>
        some (some (.str txt), st.jvmHeap, st.heap)
      | "androidx/compose/material3/SkikoMenu_skikoKt", "DropdownMenu-IlH_yew",
          [expVal, onDismissVal, _, _, _, _, _, _, _, _, _, contentLam, .ext .composer, .i32 _, .i32 _, .i32 _] =>
        match extractBool? expVal, extractStr? onDismissVal with
        | some exp, some dismissSig =>
          (runControlsChildLambda disp contentLam [.ext .columnScope, .ext .composer, .i32 0]
              st.jvmHeap st.heap).map fun (children, jh', hp') =>
            let node := UiNode.custom "DropdownMenu"
              [ ("expanded", if exp then "true" else "false"),
                ("onDismissRequest", dismissSig) ]
              [] children
            (none, jh', emitNode hp' node)
        | _, _ => none
      | "androidx/compose/material3/SkikoMenu_skikoKt", "DropdownMenuItem",
          [textLam, onClickVal, _, leadingIconVal, _, _, _, _, _, .ext .composer, .i32 _, .i32 _] =>
        match extractStr? onClickVal with
        | some clickSig =>
          (runControlsChildLambda disp textLam [.ext .composer, .i32 0] st.jvmHeap st.heap).map
            fun (textNodes, jh', hp') =>
              let hasLead := !leadingIconVal.isNull
              let node := UiNode.custom "DropdownMenuItem"
                [ ("onClick", clickSig),
                  ("hasLeadingIcon", if hasLead then "true" else "false") ]
                [] textNodes
              (none, jh', emitNode hp' node)
        | none => none
      -- Material3 TextField
      | "androidx/compose/material3/TextFieldKt", "TextField",
          [.ext (.user (.textFieldState txt)), modVal, _, _, _, _,
           labelLam, placeholderLam, _, _, prefixLam, suffixLam, supportingLam,
           errVal, .ext (.user (.inputTransformation inTransTag)), _,
           .ext (.user (.keyboardOptions imeTag)), keyHandlerVal,
           .ext (.user .textFieldLineLimitsSingleLine), _, _, _, _, _, _,
           .ext .composer, .i32 _, .i32 _, .i32 _, .i32 _] =>
        match extractMods? modVal, extractBool? errVal, extractStr? keyHandlerVal with
        | some ms, some isErr, some keySig =>
          match runControlsChildLambda disp labelLam [.ext (.user .textFieldLabelScope), .ext .composer, .i32 0]
              st.jvmHeap st.heap with
          | some (lblNodes, jh1, hp1) =>
            match runControlsChildLambda disp placeholderLam [.ext .composer, .i32 0] jh1 hp1 with
            | some (phNodes, jh2, hp2) =>
              match runOptionalControlsChildLambda disp prefixLam [.ext .composer, .i32 0] jh2 hp2 with
              | some (preNodes, jh3, hp3) =>
                match runOptionalControlsChildLambda disp suffixLam [.ext .composer, .i32 0] jh3 hp3 with
                | some (sufNodes, jh4, hp4) =>
                  match runOptionalControlsChildLambda disp supportingLam [.ext .composer, .i32 0] jh4 hp4 with
                  | some (supNodes, jh5, hp5) =>
                    let node := UiNode.custom "TextField"
                      [ ("text", txt),
                        ("isError", if isErr then "true" else "false"),
                        ("imeAction", imeTag),
                        ("inputTransformation", inTransTag),
                        ("onKeyboardAction", keySig),
                        ("lineLimits", "SingleLine") ]
                      ms
                      [ UiNode.custom "Label" [] [] lblNodes,
                        UiNode.custom "Placeholder" [] [] phNodes,
                        UiNode.custom "Prefix" [] [] preNodes,
                        UiNode.custom "Suffix" [] [] sufNodes,
                        UiNode.custom "SupportingText" [] [] supNodes ]
                    some (none, jh5, emitNode hp5 node)
                  | none => none
                | none => none
              | none => none
            | none => none
          | none => none
        | _, _, _ => none
      -- LabeledSlider delegation from EditableSlider
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt", "LabeledSlider",
          [.str lbl, .ext (.user (.sliderVal curVal)), onValChangeVal,
           .ext (.user (.closedIntRange lo hi)), .ext (.user (.sliderBijection _)),
           modVal, enVal, .i32 steps, onFinVal, _, .ext (.user (.sliderColors colTag)),
           labelSlotLam, overlayLam, .ext .composer, .i32 _, .i32 _, .i32 _] =>
        let cbName? : Option String :=
          match onValChangeVal with
          | .ext (.user (.methodRefOnSliderValueChange _)) => some "onSliderValueChange"
          | _ => extractStr? onValChangeVal
        match extractMods? modVal, extractBool? enVal, cbName? with
        | some ms, some en, some cbNm =>
          match runControlsChildLambda disp labelSlotLam [.ext .composer, .i32 0] st.jvmHeap st.heap with
          | some (lblSlotNodes, jh1, hp1) =>
            match runControlsChildLambda disp overlayLam [.ext .composer, .i32 0] jh1 hp1 with
            | some (ovNodes, jh2, hp2) =>
              let hasFin := !onFinVal.isNull
              let node := UiNode.custom "LabeledSlider"
                [ ("label", lbl),
                  ("value", toString curVal),
                  ("onValueChange", cbNm),
                  ("valueRange", formatIntRange lo hi),
                  ("enabled", if en then "true" else "false"),
                  ("steps", Nat.repr steps.toNat),
                  ("hasOnFinished", if hasFin then "true" else "false"),
                  ("colors", colTag) ]
                ms
                [ UiNode.custom "LabelSlot" [] [] lblSlotNodes,
                  UiNode.custom "SliderOverlay" [] [] ovNodes ]
              some (none, jh2, emitNode hp2 node)
            | none => none
          | none => none
        | _, _, _ => none
      -- EditableSlider runtime helpers
      | "kotlin/ranges/RangesKt", "coerceIn",
          [.ext (.user (.sliderVal v)), .ext (.user (.closedIntRange lo hi))] =>
        if lo > hi then none
        else some (some (.ext (.user (.sliderVal (coerceInInt v lo hi)))), st.jvmHeap, st.heap)
      | "kotlin/jvm/internal/Intrinsics", "reifiedOperationMarker", [.i32 _, .str _] =>
        some (none, st.jvmHeap, st.heap)
      | "kotlinx/serialization/SerializersKt", "serializer", [_] =>
        some (some (.ext (.user (.kSerializer "reified"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/util/NonNegativeDoubleKt", "nonNegativeDouble",
          [.ext (.user .inputTransformationCompanion)] =>
        some (some (.ext (.user (.inputTransformation "nonNegativeDouble"))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt", "rememberSessionValueHolder",
          [.ext (.user (.sessionValue sv)), _, .ext (.user (.kSerializer _)), .ext .composer, .i32 _] =>
        some (some (.ext (.user (.sessionValueHolder sv sv.sessionId))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/sessionvalue/SessionValueLeanKt", "getLocalSessionId",
          [.ext (.user (.localSessionInfo locSid))] =>
        some (some (.ext (.user (.uuid locSid))), st.jvmHeap, st.heap)
      | "androidx/compose/foundation/text/input/TextFieldStateKt", "rememberTextFieldState-Le-punE",
          [.str initialText, .i64 _, .ext .composer, .i32 _, .i32 _] =>
        some (some (.ext (.user (.textFieldState initialText))), st.jvmHeap, st.heap)
      | "androidx/compose/runtime/SnapshotStateKt", "rememberUpdatedState",
          [val, .ext .composer, .i32 _] =>
        let (sid, comp') := Compose.allocMutableState st.heap.composer val
        some (some (.ext (.stateRef sid)), st.jvmHeap, { st.heap with composer := comp' })
      | "androidx/compose/runtime/EffectsKt", "LaunchedEffect",
          [.ext (.user (.sessionValueHolder _ locSid)),
           .ext (.user (.launchedEffectBlock stateRefId _)), .ext .composer, .i32 _] =>
        let hp' := { st.heap with user :=
          { st.heap.user with launchedEffects := st.heap.user.launchedEffects ++ [(locSid, stateRefId)] } }
        some (none, st.jvmHeap, hp')
      -- Cross-method dispatch within TextFieldDropdownKt & EditableSliderKt
      | c, "TextFieldDropdown$lambda$1", _ =>
        if c == textFieldDropdownKtClass then disp.runTfdGetShowing args st.jvmHeap st.heap else none
      | c, "TextFieldDropdown$lambda$2", _ =>
        if c == textFieldDropdownKtClass then disp.runTfdSetShowing args st.jvmHeap st.heap else none
      | c, "TextFieldDropdown", _ =>
        if c == textFieldDropdownKtClass then some (none, st.jvmHeap, recordRecompose st.heap args)
        else none
      | c, "rememberEditableSliderState$lambda$1", _ =>
        if c == editableSliderKtClass then disp.runGetIsFirst args st.jvmHeap st.heap else none
      | c, "rememberEditableSliderState$lambda$2", _ =>
        if c == editableSliderKtClass then disp.runSetIsFirst args st.jvmHeap st.heap else none
      | c, "access$rememberEditableSliderState$lambda$1", _ =>
        if c == editableSliderKtClass then disp.runAccessGetIsFirst args st.jvmHeap st.heap else none
      | c, "access$rememberEditableSliderState$lambda$2", _ =>
        if c == editableSliderKtClass then disp.runAccessSetIsFirst args st.jvmHeap st.heap else none
      | c, "rememberEditableSliderState$lambda$5", _ =>
        if c == editableSliderKtClass then disp.runGetUpdatedState args st.jvmHeap st.heap else none
      | c, "rememberEditableSliderState", _ =>
        if c == editableSliderKtClass then disp.runRememberEditableSliderState args st.jvmHeap st.heap else none
      | c, "EditableSlider", _ =>
        if c == editableSliderKtClass && desc == editableSliderDescExplicit then
          disp.runEditableSliderExplicit args st.jvmHeap st.heap
        else none
      | _, _, _ => none)
    (invokeComposableLambda := disp.invokeComposable)
  { base with
    checkCast := fun cls v =>
      match v, cls with
      | .ext (.interactionSource _), "androidx/compose/foundation/interaction/InteractionSource" =>
        some v
      | .ext (.lambda _ _ 1), "androidx/compose/foundation/text/input/KeyboardActionHandler" =>
        some v
      | _, _ => base.checkCast cls v
    stepInvokeStatic := fun st cls method desc =>
      if cls == "androidx/compose/material3/SkikoMenu_skikoKt" && method == "DropdownMenu-IlH_yew" then
        match popArgs 16 st.stack with
        | some ([expVal, onDismissVal, _, _, _, _, _, _, _, _, _, contentLam, .ext .composer, .i32 _, .i32 _, .i32 _], rest) =>
          match extractBool? expVal, extractStr? onDismissVal with
          | some exp, some dismissSig =>
            match runControlsChildLambda disp contentLam [.ext .columnScope, .ext .composer, .i32 0]
                st.jvmHeap st.heap with
            | some (children, jh', hp') =>
              let node := UiNode.custom "DropdownMenu"
                [ ("expanded", if exp then "true" else "false"),
                  ("onDismissRequest", dismissSig) ]
                [] children
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := emitNode hp' node })
            | none => .inr none
          | _, _ => .inr none
        | _ => .inr none
      else if cls == editableSliderKtClass && method == "rememberEditableSliderState" then
        match popArgs 10 st.stack with
        | some (args, rest) =>
          match disp.runRememberEditableSliderState args st.jvmHeap st.heap with
          | some (some ret, jh', hp') =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := jh', heap := hp' })
          | _ => .inr none
        | none => .inr none
      else if cls == editableSliderKtClass && method == "EditableSlider" then
        match popArgs 23 st.stack with
        | some (args, rest) =>
          match disp.runEditableSliderExplicit args st.jvmHeap st.heap with
          | some (none, jh', hp') =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' })
          | _ => .inr none
        | none => .inr none
      else if cls == "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt" &&
          method == "LabeledSlider" then
        match popArgs 17 st.stack with
        | some ([.str lbl, .ext (.user (.sliderVal curVal)), onValChangeVal,
            .ext (.user (.closedIntRange lo hi)), .ext (.user (.sliderBijection _)),
            modVal, enVal, .i32 steps, onFinVal, _, .ext (.user (.sliderColors colTag)),
            labelSlotLam, overlayLam, .ext .composer, .i32 _, .i32 _, .i32 _], rest) =>
          match extractMods? modVal, extractBool? enVal, extractSliderCbName? onValChangeVal with
          | some ms, some en, some cbNm =>
            match runControlsChildLambda disp labelSlotLam [.ext .composer, .i32 0] st.jvmHeap st.heap with
            | some (lblSlotNodes, jh1, hp1) =>
              match runControlsChildLambda disp overlayLam [.ext .composer, .i32 0] jh1 hp1 with
              | some (ovNodes, jh2, hp2) =>
                let hasFin := !onFinVal.isNull
                let node := UiNode.custom "LabeledSlider"
                  [ ("label", lbl),
                    ("value", toString curVal),
                    ("onValueChange", cbNm),
                    ("valueRange", formatIntRange lo hi),
                    ("enabled", if en then "true" else "false"),
                    ("steps", Nat.repr steps.toNat),
                    ("hasOnFinished", if hasFin then "true" else "false"),
                    ("colors", colTag) ]
                  ms
                  [ UiNode.custom "LabelSlot" [] [] lblSlotNodes,
                    UiNode.custom "SliderOverlay" [] [] ovNodes ]
                .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh2, heap := emitNode hp2 node })
              | none => .inr none
            | none => .inr none
          | _, _, _ => .inr none
        | _ => .inr none
      else if cls == "kotlin/ranges/RangesKt" && method == "coerceIn" then
        match st.stack with
        | .ext (.user (.closedIntRange lo hi)) :: .ext (.user (.sliderVal v)) :: rest =>
          if lo > hi then .inr none
          else .inl (some { st with pc := st.pc + 1,
                                    stack := .ext (.user (.sliderVal (coerceInInt v lo hi))) :: rest })
        | _ => .inr none
      else if cls == "androidx/compose/material3/TextFieldKt" && method == "TextField" then
        match popArgs 30 st.stack with
        | some ([.ext (.user (.textFieldState txt)), modVal, _, _, _, _,
            labelLam, placeholderLam, _, _, prefixLam, suffixLam, supportingLam,
            errVal, .ext (.user (.inputTransformation inTransTag)), _,
            .ext (.user (.keyboardOptions imeTag)), keyHandlerVal,
            .ext (.user .textFieldLineLimitsSingleLine), _, _, _, _, _, _,
            .ext .composer, .i32 _, .i32 _, .i32 _, .i32 _], rest) =>
          match extractMods? modVal, extractBool? errVal, extractStr? keyHandlerVal with
          | some ms, some isErr, some keySig =>
            match runControlsChildLambda disp labelLam [.ext (.user .textFieldLabelScope), .ext .composer, .i32 0]
                st.jvmHeap st.heap with
            | some (lblNodes, jh1, hp1) =>
              match runControlsChildLambda disp placeholderLam [.ext .composer, .i32 0] jh1 hp1 with
              | some (phNodes, jh2, hp2) =>
                match runOptionalControlsChildLambda disp prefixLam [.ext .composer, .i32 0] jh2 hp2 with
                | some (preNodes, jh3, hp3) =>
                  match runOptionalControlsChildLambda disp suffixLam [.ext .composer, .i32 0] jh3 hp3 with
                  | some (sufNodes, jh4, hp4) =>
                    match runOptionalControlsChildLambda disp supportingLam [.ext .composer, .i32 0] jh4 hp4 with
                    | some (supNodes, jh5, hp5) =>
                      let node := UiNode.custom "TextField"
                        [ ("text", txt),
                          ("isError", if isErr then "true" else "false"),
                          ("imeAction", imeTag),
                          ("inputTransformation", inTransTag),
                          ("onKeyboardAction", keySig),
                          ("lineLimits", "SingleLine") ]
                        ms
                        [ UiNode.custom "Label" [] [] lblNodes,
                          UiNode.custom "Placeholder" [] [] phNodes,
                          UiNode.custom "Prefix" [] [] preNodes,
                          UiNode.custom "Suffix" [] [] sufNodes,
                          UiNode.custom "SupportingText" [] [] supNodes ]
                      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh5, heap := emitNode hp5 node })
                    | none => .inr none
                  | none => .inr none
                | none => .inr none
              | none => .inr none
            | none => .inr none
          | _, _, _ => .inr none
        | _ => .inr none
      else base.stepInvokeStatic st cls method desc
    stepInvokeSpecial := fun st cls method desc =>
      if cls == editableSliderStateImplClass && method == "parseValue" then
        match st.stack with
        | arg :: recv :: rest =>
          match disp.runStateParseValue [recv, arg] st.jvmHeap st.heap with
          | some (some ret, jh', hp') =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := jh', heap := hp' })
          | _ => .inr none
        | _ => .inr none
      else base.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      if cls == editableSliderStateImplClass && method == "getTransientValue" then
        match st.stack with
        | recv :: rest =>
          match disp.runStateGetTransient [recv] st.jvmHeap st.heap with
          | some (some ret, jh', hp') =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := jh', heap := hp' })
          | _ => .inr none
        | _ => .inr none
      else if cls == editableSliderStateImplClass && method == "getCurrentValue" then
        match st.stack with
        | recv :: rest =>
          match disp.runStateGetCurrent [recv] st.jvmHeap st.heap with
          | some (some ret, jh', hp') =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := jh', heap := hp' })
          | _ => .inr none
        | _ => .inr none
      else if cls == "androidx/compose/material3/OutlinedTextFieldDefaults" && method == "decorator" then
        match popArgs 22 st.stack with
        | some ([.ext (.user .outlinedTextFieldDefaults),
            .ext (.user (.textFieldState txt)), enVal, .ext (.user .textFieldLineLimitsSingleLine),
            .null, .ext (.interactionSource _), .null,
            labelLam, .null, leadingIconVal, trailingIconLam,
            .null, .null, .null, errVal, .null, .null, containerLam,
            .ext .composer, .i32 _, .i32 _, .i32 _], rest) =>
          match extractBool? enVal, extractBool? errVal with
          | some en, some false =>
            match runControlsChildLambda disp labelLam [.ext (.user .textFieldLabelScope), .ext .composer, .i32 0]
                st.jvmHeap st.heap with
            | some (labelNodes, jh1, hp1) =>
              match runControlsChildLambda disp trailingIconLam [.ext .composer, .i32 0] jh1 hp1 with
              | some (trailingNodes, jh2, hp2) =>
                match runControlsChildLambda disp containerLam [.ext .composer, .i32 0] jh2 hp2 with
                | some (containerNodes, jh3, hp3) =>
                  let hasLead := !leadingIconVal.isNull
                  let props :=
                    [ ("text", txt),
                      ("enabled", if en then "true" else "false"),
                      ("lineLimits", "SingleLine"),
                      ("hasLeadingIcon", if hasLead then "true" else "false") ]
                  let children :=
                    [ UiNode.custom "Label" [] [] labelNodes,
                      UiNode.custom "TrailingIcon" [] [] trailingNodes,
                      UiNode.custom "Container" [] [] containerNodes ]
                  let decId := hp3.user.nextDecoratorId
                  let hp4 := { hp3 with user :=
                    { hp3.user with
                      decorators := (decId, props, children) :: hp3.user.decorators
                      nextDecoratorId := decId + 1 } }
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.user (.textFieldDecorator decId)) :: rest,
                                       jvmHeap := jh3, heap := hp4 })
                | none => .inr none
              | none => .inr none
            | none => .inr none
          | _, _ => .inr none
        | _ => .inr none
      else base.stepInvokeVirtual st cls method desc
    stepInvokeInterface := fun st cls method desc =>
      if cls == editableSliderStateInterface && method == "getCurrentValue" then
        match st.stack with
        | recv :: rest =>
          match disp.runStateGetCurrent [recv] st.jvmHeap st.heap with
          | some (some ret, jh', hp') =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := jh', heap := hp' })
          | _ => .inr none
        | _ => .inr none
      else if cls == editableSliderStateInterface && method == "isError" then
        match st.stack with
        | recv :: rest =>
          match disp.runStateIsError [recv] st.jvmHeap st.heap with
          | some (some ret, jh', hp') =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := jh', heap := hp' })
          | _ => .inr none
        | _ => .inr none
      else if cls == editableSliderStateInterface && method == "getSliderLabel" then
        match st.stack with
        | chg :: comp :: recv :: rest =>
          match disp.runStateGetSliderLabel [recv, comp, chg] st.jvmHeap st.heap with
          | some (some ret, jh', hp') =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := jh', heap := hp' })
          | _ => .inr none
        | _ => .inr none
      else base.stepInvokeInterface st cls method desc }

/-! ### Fast-Path O(1) Step Lemmas for Modular Composable Composition -/

theorem mkControlsHooks_stepInvokeStatic_coerceIn
    (disp : ControlsDispatch)
    {pc : Nat} {v lo hi : Int} (hLoHi : lo ≤ hi)
    {rest : List ControlsVal} {locs : Nat → ControlsVal}
    {jh : Jvm.JvmHeap ControlsExt} {hp : ControlsHeap} :
    Jvm.stepInvokeStaticGeneric (mkControlsHooks disp)
      ⟨pc, .ext (.user (.closedIntRange lo hi)) :: .ext (.user (.sliderVal v)) :: rest, locs, jh, hp⟩
      "kotlin/ranges/RangesKt" "coerceIn"
      "(Ljava/lang/Comparable;Lkotlin/ranges/ClosedRange;)Ljava/lang/Comparable;" =
    Sum.inl (some ⟨pc + 1, .ext (.user (.sliderVal (coerceInInt v lo hi))) :: rest, locs, jh, hp⟩) := by
  have hNotGt : ¬ (lo > hi) := Int.not_lt.mpr hLoHi
  change (if lo > hi then Sum.inr none
    else Sum.inl (some (⟨pc + 1, .ext (.user (.sliderVal (coerceInInt v lo hi))) :: rest, locs, jh, hp⟩ : ControlsState))) = _
  simp [hNotGt]

theorem mkControlsHooks_stepInvokeSpecial_parseValue
    (disp : ControlsDispatch)
    {pc : Nat} {recv arg ret : ControlsVal} {rest : List ControlsVal} {locs : Nat → ControlsVal}
    {jh jh' : Jvm.JvmHeap ControlsExt} {hp hp' : ControlsHeap} {desc : String}
    (hRun : disp.runStateParseValue [recv, arg] jh hp = some (some ret, jh', hp')) :
    Jvm.stepInvokeSpecialGeneric (mkControlsHooks disp)
      ⟨pc, arg :: recv :: rest, locs, jh, hp⟩
      editableSliderStateImplClass "parseValue" desc =
    Sum.inl (some ⟨pc + 1, ret :: rest, locs, jh', hp'⟩) := by
  change (match disp.runStateParseValue [recv, arg] jh hp with
    | some (some r, j1, h1) => Sum.inl (some (⟨pc + 1, r :: rest, locs, j1, h1⟩ : ControlsState))
    | _ => Sum.inr none) = _
  rw [hRun]

theorem mkControlsHooks_stepInvokeVirtual_getTransientValue
    (disp : ControlsDispatch)
    {pc : Nat} {recv ret : ControlsVal} {rest : List ControlsVal} {locs : Nat → ControlsVal}
    {jh jh' : Jvm.JvmHeap ControlsExt} {hp hp' : ControlsHeap} {desc : String}
    (hRun : disp.runStateGetTransient [recv] jh hp = some (some ret, jh', hp')) :
    Jvm.stepInvokeVirtualGeneric (mkControlsHooks disp)
      ⟨pc, recv :: rest, locs, jh, hp⟩
      editableSliderStateImplClass "getTransientValue" desc =
    Sum.inl (some ⟨pc + 1, ret :: rest, locs, jh', hp'⟩) := by
  change (match disp.runStateGetTransient [recv] jh hp with
    | some (some r, j1, h1) => Sum.inl (some (⟨pc + 1, r :: rest, locs, j1, h1⟩ : ControlsState))
    | _ => Sum.inr none) = _
  rw [hRun]

theorem mkControlsHooks_stepInvokeVirtual_getCurrentValue
    (disp : ControlsDispatch)
    {pc : Nat} {recv ret : ControlsVal} {rest : List ControlsVal} {locs : Nat → ControlsVal}
    {jh jh' : Jvm.JvmHeap ControlsExt} {hp hp' : ControlsHeap} {desc : String}
    (hRun : disp.runStateGetCurrent [recv] jh hp = some (some ret, jh', hp')) :
    Jvm.stepInvokeVirtualGeneric (mkControlsHooks disp)
      ⟨pc, recv :: rest, locs, jh, hp⟩
      editableSliderStateImplClass "getCurrentValue" desc =
    Sum.inl (some ⟨pc + 1, ret :: rest, locs, jh', hp'⟩) := by
  change (match disp.runStateGetCurrent [recv] jh hp with
    | some (some r, j1, h1) => Sum.inl (some (⟨pc + 1, r :: rest, locs, j1, h1⟩ : ControlsState))
    | _ => Sum.inr none) = _
  rw [hRun]

theorem mkControlsHooks_stepInvokeInterface_getCurrentValue
    (disp : ControlsDispatch)
    {pc : Nat} {recv ret : ControlsVal} {rest : List ControlsVal} {locs : Nat → ControlsVal}
    {jh jh' : Jvm.JvmHeap ControlsExt} {hp hp' : ControlsHeap} {desc : String}
    (hRun : disp.runStateGetCurrent [recv] jh hp = some (some ret, jh', hp')) :
    Jvm.stepInvokeInterfaceGeneric (mkControlsHooks disp)
      ⟨pc, recv :: rest, locs, jh, hp⟩
      editableSliderStateInterface "getCurrentValue" desc =
    Sum.inl (some ⟨pc + 1, ret :: rest, locs, jh', hp'⟩) := by
  change (match disp.runStateGetCurrent [recv] jh hp with
    | some (some r, j1, h1) => Sum.inl (some (⟨pc + 1, r :: rest, locs, j1, h1⟩ : ControlsState))
    | _ => Sum.inr none) = _
  rw [hRun]

theorem mkControlsHooks_stepInvokeInterface_isError
    (disp : ControlsDispatch)
    {pc : Nat} {recv ret : ControlsVal} {rest : List ControlsVal} {locs : Nat → ControlsVal}
    {jh jh' : Jvm.JvmHeap ControlsExt} {hp hp' : ControlsHeap} {desc : String}
    (hRun : disp.runStateIsError [recv] jh hp = some (some ret, jh', hp')) :
    Jvm.stepInvokeInterfaceGeneric (mkControlsHooks disp)
      ⟨pc, recv :: rest, locs, jh, hp⟩
      editableSliderStateInterface "isError" desc =
    Sum.inl (some ⟨pc + 1, ret :: rest, locs, jh', hp'⟩) := by
  change (match disp.runStateIsError [recv] jh hp with
    | some (some r, j1, h1) => Sum.inl (some (⟨pc + 1, r :: rest, locs, j1, h1⟩ : ControlsState))
    | _ => Sum.inr none) = _
  rw [hRun]

theorem mkControlsHooks_stepInvokeInterface_getSliderLabel
    (disp : ControlsDispatch)
    {pc : Nat} {recv comp chg ret : ControlsVal} {rest : List ControlsVal} {locs : Nat → ControlsVal}
    {jh jh' : Jvm.JvmHeap ControlsExt} {hp hp' : ControlsHeap} {desc : String}
    (hRun : disp.runStateGetSliderLabel [recv, comp, chg] jh hp = some (some ret, jh', hp')) :
    Jvm.stepInvokeInterfaceGeneric (mkControlsHooks disp)
      ⟨pc, chg :: comp :: recv :: rest, locs, jh, hp⟩
      editableSliderStateInterface "getSliderLabel" desc =
    Sum.inl (some ⟨pc + 1, ret :: rest, locs, jh', hp'⟩) := by
  change (match disp.runStateGetSliderLabel [recv, comp, chg] jh hp with
    | some (some r, j1, h1) => Sum.inl (some (⟨pc + 1, r :: rest, locs, j1, h1⟩ : ControlsState))
    | _ => Sum.inr none) = _
  rw [hRun]

theorem mkControlsHooks_stepInvokeStatic_textField
    (disp : ControlsDispatch)
    {pc : Nat} {txt inTransTag imeTag : String}
    {modVal enVal roVal tsVal lpVal labelLam placeholderLam leadVal trVal
     prefixLam suffixLam supportingLam errVal outVal keyHandlerVal
     o1 o2 o3 o4 o5 o6 : ControlsVal}
    {c1 c2 c3 c4 : UInt32} {rest : List ControlsVal} {locs : Nat → ControlsVal}
    {jh jh1 jh2 jh3 jh4 jh5 : Jvm.JvmHeap ControlsExt}
    {hp hp1 hp2 hp3 hp4 hp5 : ControlsHeap}
    {ms : List ModAttr} {isErr : Bool} {keySig : String}
    {lblNodes phNodes preNodes sufNodes supNodes : List UiNode} {desc : String}
    (hMods : extractMods? modVal = some ms)
    (hErr : extractBool? errVal = some isErr)
    (hKey : extractStr? keyHandlerVal = some keySig)
    (hLbl : runControlsChildLambda disp labelLam [.ext (.user .textFieldLabelScope), .ext .composer, .i32 0] jh hp =
      some (lblNodes, jh1, hp1))
    (hPh : runControlsChildLambda disp placeholderLam [.ext .composer, .i32 0] jh1 hp1 =
      some (phNodes, jh2, hp2))
    (hPre : runOptionalControlsChildLambda disp prefixLam [.ext .composer, .i32 0] jh2 hp2 =
      some (preNodes, jh3, hp3))
    (hSuf : runOptionalControlsChildLambda disp suffixLam [.ext .composer, .i32 0] jh3 hp3 =
      some (sufNodes, jh4, hp4))
    (hSup : runOptionalControlsChildLambda disp supportingLam [.ext .composer, .i32 0] jh4 hp4 =
      some (supNodes, jh5, hp5)) :
    let node := UiNode.custom "TextField"
      [ ("text", txt),
        ("isError", if isErr then "true" else "false"),
        ("imeAction", imeTag),
        ("inputTransformation", inTransTag),
        ("onKeyboardAction", keySig),
        ("lineLimits", "SingleLine") ]
      ms
      [ UiNode.custom "Label" [] [] lblNodes,
        UiNode.custom "Placeholder" [] [] phNodes,
        UiNode.custom "Prefix" [] [] preNodes,
        UiNode.custom "Suffix" [] [] sufNodes,
        UiNode.custom "SupportingText" [] [] supNodes ]
    Jvm.stepInvokeStaticGeneric (mkControlsHooks disp)
      ⟨pc, .i32 c4 :: .i32 c3 :: .i32 c2 :: .i32 c1 :: .ext .composer ::
           o6 :: o5 :: o4 :: o3 :: o2 :: o1 ::
           .ext (.user .textFieldLineLimitsSingleLine) :: keyHandlerVal ::
           .ext (.user (.keyboardOptions imeTag)) :: outVal ::
           .ext (.user (.inputTransformation inTransTag)) :: errVal ::
           supportingLam :: suffixLam :: prefixLam :: trVal :: leadVal ::
           placeholderLam :: labelLam :: lpVal :: tsVal :: roVal :: enVal ::
           modVal :: .ext (.user (.textFieldState txt)) :: rest,
        locs, jh, hp⟩
      "androidx/compose/material3/TextFieldKt" "TextField" desc =
    Sum.inl (some ⟨pc + 1, rest, locs, jh5, emitNode hp5 node⟩) := by
  dsimp only
  change (match extractMods? modVal, extractBool? errVal, extractStr? keyHandlerVal with
    | some m, some e, some ks =>
      match runControlsChildLambda disp labelLam [.ext (.user .textFieldLabelScope), .ext .composer, .i32 0] jh hp with
      | some (ln, j1, h1) =>
        match runControlsChildLambda disp placeholderLam [.ext .composer, .i32 0] j1 h1 with
        | some (pn, j2, h2) =>
          match runOptionalControlsChildLambda disp prefixLam [.ext .composer, .i32 0] j2 h2 with
          | some (pr, j3, h3) =>
            match runOptionalControlsChildLambda disp suffixLam [.ext .composer, .i32 0] j3 h3 with
            | some (sf, j4, h4) =>
              match runOptionalControlsChildLambda disp supportingLam [.ext .composer, .i32 0] j4 h4 with
              | some (sp, j5, h5) =>
                let node := UiNode.custom "TextField"
                  [ ("text", txt), ("isError", if e then "true" else "false"),
                    ("imeAction", imeTag), ("inputTransformation", inTransTag),
                    ("onKeyboardAction", ks), ("lineLimits", "SingleLine") ]
                  m
                  [ UiNode.custom "Label" [] [] ln, UiNode.custom "Placeholder" [] [] pn,
                    UiNode.custom "Prefix" [] [] pr, UiNode.custom "Suffix" [] [] sf,
                    UiNode.custom "SupportingText" [] [] sp ]
                Sum.inl (some (⟨pc + 1, rest, locs, j5, emitNode h5 node⟩ : ControlsState))
              | none => Sum.inr none
            | none => Sum.inr none
          | none => Sum.inr none
        | none => Sum.inr none
      | none => Sum.inr none
    | _, _, _ => Sum.inr none) = _
  rw [hMods, hErr, hKey]
  dsimp only
  rw [hLbl]
  dsimp only
  rw [hPh]
  dsimp only
  rw [hPre]
  dsimp only
  rw [hSuf]
  dsimp only
  rw [hSup]

theorem mkControlsHooks_stepInvokeStatic_dropdownMenu
    (disp : ControlsDispatch)
    {pc : Nat} {expVal onDismissVal m1 j1 s1 p1 sh1 j2 f1 f2 b1 contentLam : ControlsVal}
    {c1 c2 c3 : UInt32} {rest : List ControlsVal} {locs : Nat → ControlsVal}
    {jh jh' : Jvm.JvmHeap ControlsExt} {hp hp' : ControlsHeap}
    {exp : Bool} {dismissSig : String} {children : List UiNode} {desc : String}
    (hExp : extractBool? expVal = some exp)
    (hDis : extractStr? onDismissVal = some dismissSig)
    (hChild : runControlsChildLambda disp contentLam [.ext .columnScope, .ext .composer, .i32 0] jh hp =
      some (children, jh', hp')) :
    Jvm.stepInvokeStaticGeneric (mkControlsHooks disp)
      ⟨pc, .i32 c3 :: .i32 c2 :: .i32 c1 :: .ext .composer :: contentLam :: b1 :: f2 :: f1 :: j2 ::
           sh1 :: p1 :: s1 :: j1 :: m1 :: onDismissVal :: expVal :: rest, locs, jh, hp⟩
      "androidx/compose/material3/SkikoMenu_skikoKt" "DropdownMenu-IlH_yew" desc =
    Sum.inl (some ⟨pc + 1, rest, locs, jh',
      emitNode hp' (UiNode.custom "DropdownMenu"
        [ ("expanded", if exp then "true" else "false"),
          ("onDismissRequest", dismissSig) ]
        [] children)⟩) := by
  change (match extractBool? expVal, extractStr? onDismissVal with
    | some e, some d =>
      match runControlsChildLambda disp contentLam [.ext .columnScope, .ext .composer, .i32 0] jh hp with
      | some (cs, j1, h1) =>
        let node := UiNode.custom "DropdownMenu"
          [ ("expanded", if e then "true" else "false"), ("onDismissRequest", d) ] [] cs
        Sum.inl (some (⟨pc + 1, rest, locs, j1, emitNode h1 node⟩ : ControlsState))
      | none => Sum.inr none
    | _, _ => Sum.inr none) = _
  rw [hExp, hDis]
  dsimp only
  rw [hChild]

theorem mkControlsHooks_stepInvokeVirtual_decorator
    (disp : ControlsDispatch)
    {pc : Nat} {txt : String} {enVal leadingIconVal labelLam trailingIconLam containerLam errVal : ControlsVal}
    {isId : Nat} {c1 c2 c3 : UInt32} {rest : List ControlsVal} {locs : Nat → ControlsVal}
    {jh jh1 jh2 jh3 : Jvm.JvmHeap ControlsExt} {hp hp1 hp2 hp3 : ControlsHeap}
    {en : Bool} {lblNodes trNodes contNodes : List UiNode} {desc : String}
    (hEn : extractBool? enVal = some en)
    (hErr : extractBool? errVal = some false)
    (hLbl : runControlsChildLambda disp labelLam [.ext (.user .textFieldLabelScope), .ext .composer, .i32 0] jh hp =
      some (lblNodes, jh1, hp1))
    (hTr : runControlsChildLambda disp trailingIconLam [.ext .composer, .i32 0] jh1 hp1 =
      some (trNodes, jh2, hp2))
    (hCont : runControlsChildLambda disp containerLam [.ext .composer, .i32 0] jh2 hp2 =
      some (contNodes, jh3, hp3)) :
    let hasLead := !leadingIconVal.isNull
    let props :=
      [ ("text", txt), ("enabled", if en then "true" else "false"),
        ("lineLimits", "SingleLine"), ("hasLeadingIcon", if hasLead then "true" else "false") ]
    let children :=
      [ UiNode.custom "Label" [] [] lblNodes,
        UiNode.custom "TrailingIcon" [] [] trNodes,
        UiNode.custom "Container" [] [] contNodes ]
    let decId := hp3.user.nextDecoratorId
    let hp4 := { hp3 with user :=
      { hp3.user with
        decorators := (decId, props, children) :: hp3.user.decorators
        nextDecoratorId := decId + 1 } }
    Jvm.stepInvokeVirtualGeneric (mkControlsHooks disp)
      ⟨pc, .i32 c3 :: .i32 c2 :: .i32 c1 :: .ext .composer :: containerLam :: .null :: .null ::
           errVal :: .null :: .null :: .null :: trailingIconLam :: leadingIconVal :: .null ::
           labelLam :: .null :: .ext (.interactionSource isId) :: .null ::
           .ext (.user .textFieldLineLimitsSingleLine) :: enVal ::
           .ext (.user (.textFieldState txt)) :: .ext (.user .outlinedTextFieldDefaults) :: rest,
        locs, jh, hp⟩
      "androidx/compose/material3/OutlinedTextFieldDefaults" "decorator" desc =
    Sum.inl (some ⟨pc + 1, .ext (.user (.textFieldDecorator decId)) :: rest, locs, jh3, hp4⟩) := by
  dsimp only
  change (match extractBool? enVal, extractBool? errVal with
    | some e, some false =>
      match runControlsChildLambda disp labelLam [.ext (.user .textFieldLabelScope), .ext .composer, .i32 0] jh hp with
      | some (ln, j1, h1) =>
        match runControlsChildLambda disp trailingIconLam [.ext .composer, .i32 0] j1 h1 with
        | some (tn, j2, h2) =>
          match runControlsChildLambda disp containerLam [.ext .composer, .i32 0] j2 h2 with
          | some (cn, j3, h3) =>
            let hasLead := !leadingIconVal.isNull
            let props :=
              [ ("text", txt), ("enabled", if e then "true" else "false"),
                ("lineLimits", "SingleLine"), ("hasLeadingIcon", if hasLead then "true" else "false") ]
            let children :=
              [ UiNode.custom "Label" [] [] ln, UiNode.custom "TrailingIcon" [] [] tn,
                UiNode.custom "Container" [] [] cn ]
            let decId := h3.user.nextDecoratorId
            let h4 := { h3 with user :=
              { h3.user with
                decorators := (decId, props, children) :: h3.user.decorators
                nextDecoratorId := decId + 1 } }
            Sum.inl (some (⟨pc + 1, .ext (.user (.textFieldDecorator decId)) :: rest, locs, j3, h4⟩ : ControlsState))
          | none => Sum.inr none
        | none => Sum.inr none
      | none => Sum.inr none
    | _, _ => Sum.inr none) = _
  rw [hEn, hErr]
  dsimp only
  rw [hLbl]
  dsimp only
  rw [hTr]
  dsimp only
  rw [hCont]

theorem mkControlsHooks_stepInvokeStatic_rememberEditableSliderState
    (disp : ControlsDispatch)
    {pc : Nat} {args rest : List ControlsVal} {locs : Nat → ControlsVal}
    {jh jh' : Jvm.JvmHeap ControlsExt} {hp hp' : ControlsHeap} {ret : ControlsVal} {desc : String}
    (hPop : popArgs 10 (args.reverse ++ rest) = some (args, rest))
    (hRun : disp.runRememberEditableSliderState args jh hp = some (some ret, jh', hp')) :
    Jvm.stepInvokeStaticGeneric (mkControlsHooks disp)
      ⟨pc, args.reverse ++ rest, locs, jh, hp⟩
      editableSliderKtClass "rememberEditableSliderState" desc =
    Sum.inl (some ⟨pc + 1, ret :: rest, locs, jh', hp'⟩) := by
  change (match popArgs 10 (args.reverse ++ rest) with
    | some (as, r) =>
      match disp.runRememberEditableSliderState as jh hp with
      | some (some v, j1, h1) =>
        Sum.inl (some (⟨pc + 1, v :: r, locs, j1, h1⟩ : ControlsState))
      | _ => Sum.inr none
    | none => Sum.inr none) = _
  rw [hPop]
  dsimp only
  rw [hRun]

theorem mkControlsHooks_stepInvokeStatic_editableSliderExplicit
    (disp : ControlsDispatch)
    {pc : Nat} {args rest : List ControlsVal} {locs : Nat → ControlsVal}
    {jh jh' : Jvm.JvmHeap ControlsExt} {hp hp' : ControlsHeap} {desc : String}
    (hPop : popArgs 23 (args.reverse ++ rest) = some (args, rest))
    (hRun : disp.runEditableSliderExplicit args jh hp = some (none, jh', hp')) :
    Jvm.stepInvokeStaticGeneric (mkControlsHooks disp)
      ⟨pc, args.reverse ++ rest, locs, jh, hp⟩
      editableSliderKtClass "EditableSlider" desc =
    Sum.inl (some ⟨pc + 1, rest, locs, jh', hp'⟩) := by
  change (match popArgs 23 (args.reverse ++ rest) with
    | some (as, r) =>
      match disp.runEditableSliderExplicit as jh hp with
      | some (none, j1, h1) =>
        Sum.inl (some (⟨pc + 1, r, locs, j1, h1⟩ : ControlsState))
      | _ => Sum.inr none
    | none => Sum.inr none) = _
  rw [hPop]
  dsimp only
  rw [hRun]

theorem mkControlsHooks_stepInvokeStatic_labeledSlider
    (disp : ControlsDispatch)
    {pc : Nat} {lbl colTag bijTag : String} {curVal lo hi : Int}
    {onValChangeVal modVal enVal onFinVal interVal labelSlotLam overlayLam : ControlsVal}
    {steps c1 c2 c3 : UInt32} {rest : List ControlsVal} {locs : Nat → ControlsVal}
    {jh jh1 jh2 : Jvm.JvmHeap ControlsExt} {hp hp1 hp2 : ControlsHeap}
    {ms : List ModAttr} {en : Bool} {cbNm : String} {lblNodes ovNodes : List UiNode} {desc : String}
    (hMods : extractMods? modVal = some ms)
    (hEn : extractBool? enVal = some en)
    (hCb : extractSliderCbName? onValChangeVal = some cbNm)
    (hLbl : runControlsChildLambda disp labelSlotLam [.ext .composer, .i32 0] jh hp =
      some (lblNodes, jh1, hp1))
    (hOv : runControlsChildLambda disp overlayLam [.ext .composer, .i32 0] jh1 hp1 =
      some (ovNodes, jh2, hp2)) :
    let hasFin := !onFinVal.isNull
    let node := UiNode.custom "LabeledSlider"
      [ ("label", lbl), ("value", toString curVal), ("onValueChange", cbNm),
        ("valueRange", formatIntRange lo hi), ("enabled", if en then "true" else "false"),
        ("steps", Nat.repr steps.toNat), ("hasOnFinished", if hasFin then "true" else "false"),
        ("colors", colTag) ]
      ms
      [ UiNode.custom "LabelSlot" [] [] lblNodes,
        UiNode.custom "SliderOverlay" [] [] ovNodes ]
    Jvm.stepInvokeStaticGeneric (mkControlsHooks disp)
      ⟨pc, .i32 c3 :: .i32 c2 :: .i32 c1 :: .ext .composer :: overlayLam :: labelSlotLam ::
           .ext (.user (.sliderColors colTag)) :: interVal :: onFinVal :: .i32 steps :: enVal ::
           modVal :: .ext (.user (.sliderBijection bijTag)) ::
           .ext (.user (.closedIntRange lo hi)) :: onValChangeVal ::
           .ext (.user (.sliderVal curVal)) :: .str lbl :: rest,
        locs, jh, hp⟩
      "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt" "LabeledSlider" desc =
    Sum.inl (some ⟨pc + 1, rest, locs, jh2, emitNode hp2 node⟩) := by
  dsimp only
  change (match extractMods? modVal, extractBool? enVal, extractSliderCbName? onValChangeVal with
    | some m, some e, some cb =>
      match runControlsChildLambda disp labelSlotLam [.ext .composer, .i32 0] jh hp with
      | some (ln, j1, h1) =>
        match runControlsChildLambda disp overlayLam [.ext .composer, .i32 0] j1 h1 with
        | some (on, j2, h2) =>
          let hasFin := !onFinVal.isNull
          let node := UiNode.custom "LabeledSlider"
            [ ("label", lbl), ("value", toString curVal), ("onValueChange", cb),
              ("valueRange", formatIntRange lo hi), ("enabled", if e then "true" else "false"),
              ("steps", Nat.repr steps.toNat), ("hasOnFinished", if hasFin then "true" else "false"),
              ("colors", colTag) ]
            m
            [ UiNode.custom "LabelSlot" [] [] ln, UiNode.custom "SliderOverlay" [] [] on ]
          Sum.inl (some (⟨pc + 1, rest, locs, j2, emitNode h2 node⟩ : ControlsState))
        | none => Sum.inr none
      | none => Sum.inr none
    | _, _, _ => Sum.inr none) = _
  rw [hMods, hEn, hCb]
  dsimp only
  rw [hLbl]
  dsimp only
  rw [hOv]

/-! ### Bounded Prefix Stepper Supporting All Branches in Wave 3 Controls -/

/-- Execute `Jvm.runJvmResFast` instructions from `pc` until `pc == stopPc`, returning the remaining fuel,
    instruction suffix, and state without unfolding past `stopPc`. -/
def stepControlsUntil {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap) (stopPc : Nat) :
    Nat → List Jvm.JvmInstr → Nat → List Jvm.JvmInstr → Jvm.JvmState Ext Heap →
    Option (Nat × List Jvm.JvmInstr × Jvm.JvmState Ext Heap)
  | 0, _, _, _, _ => none
  | fuel + 1, prog, pc, instrs, st =>
    if pc == stopPc then some (fuel + 1, instrs, st)
    else match instrs with
    | [] => none
    | .goto target :: _ =>
      stepControlsUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target }
    | .ifeq target :: rest =>
      match st.stack with
      | v :: srest =>
        match hooks.isZero? v with
        | some true => stepControlsUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        | some false => stepControlsUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | none => none
      | _ => none
    | .ifne target :: rest =>
      match st.stack with
      | v :: srest =>
        match hooks.isZero? v with
        | some true => stepControlsUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | some false => stepControlsUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        | none => none
      | _ => none
    | .ifnull target :: rest =>
      match st.stack with
      | v :: srest =>
        if v.isNull then stepControlsUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        else stepControlsUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
      | _ => none
    | .ifnonnull target :: rest =>
      match st.stack with
      | v :: srest =>
        if !v.isNull then stepControlsUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        else stepControlsUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
      | _ => none
    | .if_icmpeq target :: rest =>
      match st.stack with
      | b :: a :: srest =>
        match a.asI32?, b.asI32? with
        | some va, some vb =>
          if va == vb then stepControlsUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
          else stepControlsUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | _, _ => none
      | _ => none
    | .if_icmpne target :: rest =>
      match st.stack with
      | b :: a :: srest =>
        match a.asI32?, b.asI32? with
        | some va, some vb =>
          if va != vb then stepControlsUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
          else stepControlsUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | _, _ => none
      | _ => none
    | .if_icmple target :: rest =>
      match st.stack with
      | b :: a :: srest =>
        match a.asI32?, b.asI32? with
        | some va, some vb =>
          if va.toBitVec.sle vb.toBitVec then
            stepControlsUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
          else stepControlsUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | _, _ => none
      | _ => none
    | .if_acmpne target :: rest =>
      match st.stack with
      | b :: a :: srest =>
        match Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
        | some true => stepControlsUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | some false => stepControlsUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        | none => none
      | _ => none
    | instr :: rest =>
      if Jvm.isBranchInstr instr then none
      else match instr with
      | .i2l => none
      | _ =>
        match Jvm.stepInstr hooks instr { st with pc := pc } with
        | .inl (some st') =>
          if st'.pc == pc + 1 then stepControlsUntil hooks stopPc fuel prog (pc + 1) rest st'
          else none
        | _ => none

theorem runJvmResFast_of_stepControlsUntil {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (stopPc : Nat) :
    ∀ (fuel : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (instrs : List Jvm.JvmInstr)
      (st : Jvm.JvmState Ext Heap)
      (rem : Nat) (instrs' : List Jvm.JvmInstr) (st' : Jvm.JvmState Ext Heap),
      stepControlsUntil hooks stopPc fuel prog pc instrs st = some (rem, instrs', st') →
      Jvm.runJvmResFast hooks fuel prog pc instrs st =
        Jvm.runJvmResFast hooks rem prog stopPc instrs' st'
  | 0, _, _, _, _, _, _, _, h => by simp [stepControlsUntil] at h
  | fuel + 1, prog, pc, instrs, st, rem, instrs', st', h => by
    unfold stepControlsUntil at h
    split at h
    · rename_i heq
      have hpc : pc = stopPc := by simpa using heq
      injection h with h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      subst hpc
      rfl
    · split at h
      · simp at h
      · rename_i target _
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog target (prog.drop target)
          { st with pc := target } rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hz : hooks.isZero? v with
          | none => simp [hz] at h
          | some b =>
            simp only [hz] at h ⊢
            cases b with
            | true => exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
            | false => exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hz : hooks.isZero? v with
          | none => simp [hz] at h
          | some b =>
            simp only [hz] at h ⊢
            cases b with
            | true => exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
            | false => exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          split at h
          · rename_i hn; simp only [hn]
            exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
          · rename_i hn; simp only [hn]
            exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          by_cases hn : v.isNull = true
          · simp only [hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
          · have hnF : v.isNull = false := Bool.eq_false_iff.mpr hn
            simp only [hnF, Bool.not_false, ↓reduceIte] at h ⊢
            exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons b s1 =>
          cases s1 with
          | nil => simp [hstk] at h
          | cons a srest =>
            simp only [hstk] at h ⊢
            cases ha : a.asI32? with
            | none => simp [ha] at h
            | some va =>
              cases hb : b.asI32? with
              | none => simp [ha, hb] at h
              | some vb =>
                simp only [ha, hb] at h ⊢
                split at h
                · rename_i heq; simp only [heq, ↓reduceIte]
                  exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
                · rename_i hne; simp only [hne]
                  exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons b s1 =>
          cases s1 with
          | nil => simp [hstk] at h
          | cons a srest =>
            simp only [hstk] at h ⊢
            cases ha : a.asI32? with
            | none => simp [ha] at h
            | some va =>
              cases hb : b.asI32? with
              | none => simp [ha, hb] at h
              | some vb =>
                simp only [ha, hb] at h ⊢
                by_cases hcmp : (va == vb) = true
                · simp only [bne, hcmp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
                · have hcmpF : (va == vb) = false := Bool.eq_false_iff.mpr hcmp
                  simp only [bne, hcmpF, Bool.not_false, ↓reduceIte] at h ⊢
                  exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons b s1 =>
          cases s1 with
          | nil => simp [hstk] at h
          | cons a srest =>
            simp only [hstk] at h ⊢
            cases ha : a.asI32? with
            | none => simp [ha] at h
            | some va =>
              cases hb : b.asI32? with
              | none => simp [ha, hb] at h
              | some vb =>
                simp only [ha, hb] at h ⊢
                split at h
                · rename_i hle; simp only [hle, ↓reduceIte]
                  exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
                · rename_i hgt; simp only [hgt]
                  exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons b s1 =>
          cases s1 with
          | nil => simp [hstk] at h
          | cons a srest =>
            simp only [hstk] at h ⊢
            cases hr : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
            | none => simp [hr] at h
            | some eq =>
              simp only [hr] at h ⊢
              cases eq with
              | true => exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
              | false => exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
      · rename_i instr rest _ _ _ _ _ _ _ _ _
        split at h
        · simp at h
        · rename_i hnb
          have hbr : Jvm.isBranchInstr instr = false := Bool.eq_false_iff.mpr hnb
          split at h
          · simp at h
          · rename_i hni2l
            cases hs : Jvm.stepInstr hooks instr { st with pc := pc } with
            | inr _ => simp [hs] at h
            | inl o =>
              cases o with
              | none => simp [hs] at h
              | some st1 =>
                simp only [hs] at h
                split at h
                · rename_i hpc1
                  have hpc1' : st1.pc = pc + 1 := by simpa using hpc1
                  rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) hbr (fun h2 => hni2l h2.1) hs hpc1']
                  exact runJvmResFast_of_stepControlsUntil hooks stopPc fuel prog (pc + 1) rest st1 rem instrs' st' h
                · simp at h

/-- Flat O(1) prefix local-variable table falling back to `rest` for indices `≥ n`. -/
def controlsPrefixLocals {α : Type} (n : Nat) (f rest : Nat → α) (k : Nat) : α :=
  if k < n then f k else rest k

theorem eq_controlsPrefixLocals_of_map_range {α : Type} (n : Nat) (locs f : Nat → α)
    (h : (List.range n).map locs = (List.range n).map f) :
    locs = controlsPrefixLocals n f locs := by
  funext k
  unfold controlsPrefixLocals
  split
  · rename_i hk
    have h1 := congrArg (fun l => l[k]?) h
    simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at h1
    exact h1
  · rfl

end UiMobile.ControlsJvmSemantics

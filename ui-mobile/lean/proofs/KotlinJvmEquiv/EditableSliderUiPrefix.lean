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
import ControlsJvmSemantics
import KotlinJvmBytecode
import models.ControlsUiModel
import proofs.KotlinJvmEquiv.EditableSliderState
import proofs.KotlinJvmEquiv.EditableSliderHelpers

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.ControlsUiModel
open UiMobile.ControlsJvmSemantics
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-! ### Exact Descriptors & Full Layered Hooks for `EditableSlider` -/

def esRememberStateDesc : String :=
  "(Lkotlin/jvm/functions/Function3;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlin/ranges/ClosedRange;Lkotlin/jvm/functions/Function0;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/ui/mobile/component/EditableSliderState;"

def esLabeledSliderDesc : String :=
  "(Ljava/lang/String;Ljava/lang/Comparable;Lkotlin/jvm/functions/Function1;Lkotlin/ranges/ClosedRange;Lcom/alexvanyo/composelife/ui/mobile/component/SliderBijection;Landroidx/compose/ui/Modifier;ZILkotlin/jvm/functions/Function0;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/material3/SliderColors;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;III)V"

def esTextFieldDesc : String :=
  "(Landroidx/compose/foundation/text/input/TextFieldState;Landroidx/compose/ui/Modifier;ZZLandroidx/compose/ui/text/TextStyle;Landroidx/compose/material3/TextFieldLabelPosition;Lkotlin/jvm/functions/Function3;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;ZLandroidx/compose/foundation/text/input/InputTransformation;Landroidx/compose/foundation/text/input/OutputTransformation;Landroidx/compose/foundation/text/KeyboardOptions;Landroidx/compose/foundation/text/input/KeyboardActionHandler;Landroidx/compose/foundation/text/input/TextFieldLineLimits;Lkotlin/jvm/functions/Function2;Landroidx/compose/foundation/ScrollState;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/TextFieldColors;Landroidx/compose/foundation/layout/PaddingValues;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/runtime/Composer;IIII)V"

def esExplicitDesc : String :=
  "(Lkotlin/jvm/functions/Function3;Lkotlin/jvm/functions/Function1;Ljava/lang/String;Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlin/ranges/ClosedRange;Lcom/alexvanyo/composelife/ui/mobile/component/SliderBijection;Lkotlinx/serialization/KSerializer;Landroidx/compose/ui/Modifier;ZILkotlin/jvm/functions/Function0;Landroidx/compose/material3/SliderColors;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Landroidx/compose/foundation/text/input/InputTransformation;Landroidx/compose/runtime/Composer;III)V"

/-- Full end-to-end dispatch for explicit-serializer `@Composable EditableSlider`,
    delegating `rememberEditableSliderState`, `getSliderLabel`, `getCurrentValue`,
    `labelSlot` (`EditableSlider$lambda$3`), and `sliderOverlay` (`ComposableSingletons`)
    to their real lifted bytecode. -/
def esExplicitDisp
    (textToValue : String → Option Int)
    (valueText : Int → String)
    (labelAndValueText : Int → String) : ControlsDispatch :=
  { textToValue := textToValue
    valueText := valueText
    labelAndValueText := labelAndValueText
    runRememberEditableSliderState :=
      evalLiftedStatic (esRememberStateHooks valueText) 500
        EditableSliderKt_rememberEditableSliderState_prog
    runStateGetSliderLabel :=
      evalLiftedStatic (esFullStateHooks textToValue labelAndValueText) 60
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog
    runStateGetCurrent :=
      evalLiftedStatic (esTransientHooks textToValue) 40
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getCurrentValue_prog
    invokeComposable := fun target caps extraArgs jh hp =>
      match caps, extraArgs with
      | [st, tfFr, pre, suf, sup, inT, slFr, lbl], [comp, chg] =>
        if target == esLabelSlotSig then
          let st0 := Jvm.initJvmState
            [(0, st), (1, tfFr), (2, pre), (3, suf), (4, sup), (5, inT),
             (6, slFr), (7, lbl), (8, comp), (9, chg)] (.i32 0) hp jh
          match Jvm.runJvmResFast (esLabelSlotHooks textToValue) 400
              EditableSliderKt_EditableSlider_lambda_3_prog 0
              EditableSliderKt_EditableSlider_lambda_3_prog st0 with
          | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
          | none => none
        else none
      | [], [comp, chg] =>
        if target == esSingletonLam264Sig then
          let st0 := Jvm.initJvmState [(0, comp), (1, chg)] (.i32 0) hp jh
          match Jvm.runJvmResFast (esBaseHooks) 60
              ComposableSingletons_EditableSliderKt__get_lambda_264578020__lambda_0_prog 0
              ComposableSingletons_EditableSliderKt__get_lambda_264578020__lambda_0_prog st0 with
          | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
          | none => none
        else none
      | _, _ => none }

def esExplicitHooks
    (textToValue : String → Option Int)
    (valueText : Int → String)
    (labelAndValueText : Int → String) : Jvm.JvmHooks ControlsExt ControlsHeap :=
  mkControlsHooks (esExplicitDisp textToValue valueText labelAndValueText)

/-- Dispatch for the inline reified `EditableSlider` overload, delegating directly to
    real lifted `EditableSlider_1_prog`. -/
def esReifiedDisp
    (textToValue : String → Option Int)
    (valueText : Int → String)
    (labelAndValueText : Int → String) : ControlsDispatch :=
  { textToValue := textToValue
    valueText := valueText
    labelAndValueText := labelAndValueText
    runEditableSliderExplicit :=
      evalLiftedVoidStatic (esExplicitHooks textToValue valueText labelAndValueText) 1000
        EditableSliderKt_EditableSlider_1_prog }

def esReifiedHooks
    (textToValue : String → Option Int)
    (valueText : Int → String)
    (labelAndValueText : Int → String) : Jvm.JvmHooks ControlsExt ControlsHeap :=
  mkControlsHooks (esReifiedDisp textToValue valueText labelAndValueText)

/-! ### Initial States & Checkpoint Structures for `EditableSlider_1_prog` -/

def esExplicitInitState
    (labelText serTag bijTag colTag inTransTag : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) : ControlsState :=
  let finVal : ControlsVal :=
    if hasOnFinished then .ext (.user .onValueChangeFinishedFn) else .null
  let ovLam : ControlsVal := .ext (.composableLambda 264578020 esSingletonLam264Sig 0 2)
  initComposeState
    [(0, .ext (.user .labelAndValueTextFn)), (1, .ext (.user .valueTextFn)),
     (2, .str labelText), (3, .ext (.user .textToValueFn)),
     (4, .ext (.user (.sessionValue persisted))), (5, .ext (.user .onSessionValueChangeFn)),
     (6, .ext (.user (.closedIntRange lo hi))), (7, .ext (.user (.sliderBijection bijTag))),
     (8, .ext (.user (.kSerializer serTag))), (9, .ext (.modifier [])),
     (10, .i32 (if enabled then 1 else 0)), (11, .i32 steps), (12, finVal),
     (13, .ext (.user (.sliderColors colTag))), (14, ovLam),
     (15, .null), (16, .null), (17, .null),
     (18, .ext (.user (.inputTransformation inTransTag))),
     (19, .ext .composer), (20, .i32 0), (21, .i32 0), (22, .i32 0)]
    { lambdas := [(0, (esSingletonLam264Sig, []))], nextLambdaId := 1, user := default }

def esReifiedInitState
    (labelText bijTag colTag inTransTag : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) : ControlsState :=
  let finVal : ControlsVal :=
    if hasOnFinished then .ext (.user .onValueChangeFinishedFn) else .null
  let ovLam : ControlsVal := .ext (.composableLambda 264578020 esSingletonLam264Sig 0 2)
  initComposeState
    [(0, .ext (.user .labelAndValueTextFn)), (1, .ext (.user .valueTextFn)),
     (2, .str labelText), (3, .ext (.user .textToValueFn)),
     (4, .ext (.user (.sessionValue persisted))), (5, .ext (.user .onSessionValueChangeFn)),
     (6, .ext (.user (.closedIntRange lo hi))), (7, .ext (.user (.sliderBijection bijTag))),
     (8, .ext (.modifier [])), (9, .i32 (if enabled then 1 else 0)), (10, .i32 steps),
     (11, finVal), (12, .ext (.user (.sliderColors colTag))), (13, ovLam),
     (14, .null), (15, .null), (16, .null),
     (17, .ext (.user (.inputTransformation inTransTag))),
     (18, .ext .composer), (19, .i32 0), (20, .i32 0), (21, .i32 0)]
    { lambdas := [(0, (esSingletonLam264Sig, []))], nextLambdaId := 1, user := default }

def es1BaseSlots
    (labelText serTag bijTag colTag inTransTag : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) : List ControlsVal :=
  let finVal : ControlsVal :=
    if hasOnFinished then .ext (.user .onValueChangeFinishedFn) else .null
  let ovLam : ControlsVal := .ext (.composableLambda 264578020 esSingletonLam264Sig 0 2)
  [.ext (.user .labelAndValueTextFn), .ext (.user .valueTextFn),
   .str labelText, .ext (.user .textToValueFn),
   .ext (.user (.sessionValue persisted)), .ext (.user .onSessionValueChangeFn),
   .ext (.user (.closedIntRange lo hi)), .ext (.user (.sliderBijection bijTag)),
   .ext (.user (.kSerializer serTag)), .ext (.modifier []),
   .i32 (if enabled then 1 else 0), .i32 steps, finVal,
   .ext (.user (.sliderColors colTag)), ovLam,
   .null, .null, .null, .ext (.user (.inputTransformation inTransTag))]

def es1HeapAt602
    (labelText serTag bijTag colTag inTransTag : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) : ControlsHeap :=
  let grpKey : Int32 := 543764775
  let slots := es1BaseSlots labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps
  { composer :=
      { inserting := true
        groups := [{ path := [(0, grpKey)], key := grpKey, slots := slots }]
        groupStack := [{ path := [(0, grpKey)], key := grpKey, kind := .restart,
                         cursor := 19, nextChildOrdinal := 0, savedCursor := 0,
                         savedNextChildOrdinal := 0, lastReadIdx? := none,
                         inDefaults := false, skipped := false, prevInserting := true }]
        topChildOrdinal := 1 }
    lambdas := [(0, (esSingletonLam264Sig, []))]
    nextLambdaId := 1
    user := default }

def es1RemArgs
    (lo hi : Int) (persisted : SessionValueModel Int)
    (serTag : String) (hasOnFinished : Bool) : List ControlsVal :=
  let finVal : ControlsVal :=
    if hasOnFinished then .ext (.user .onValueChangeFinishedFn) else .null
  [.ext (.user .labelAndValueTextFn), .ext (.user .valueTextFn), .ext (.user .textToValueFn),
   .ext (.user (.sessionValue persisted)), .ext (.user .onSessionValueChangeFn),
   .ext (.user (.closedIntRange lo hi)), finVal, .ext (.user (.kSerializer serTag)),
   .ext .composer, .i32 9586980]

def es1LocsAt602Base
    (labelText serTag bijTag colTag inTransTag : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) (k : Nat) : ControlsVal :=
  match k with
  | 0 => .ext (.user .labelAndValueTextFn)
  | 1 => .ext (.user .valueTextFn)
  | 2 => .str labelText
  | 3 => .ext (.user .textToValueFn)
  | 4 => .ext (.user (.sessionValue persisted))
  | 5 => .ext (.user .onSessionValueChangeFn)
  | 6 => .ext (.user (.closedIntRange lo hi))
  | 7 => .ext (.user (.sliderBijection bijTag))
  | 8 => .ext (.user (.kSerializer serTag))
  | 9 => .ext (.modifier [])
  | 10 => .i32 (if enabled then 1 else 0)
  | 11 => .i32 steps
  | 12 => if hasOnFinished then .ext (.user .onValueChangeFinishedFn) else .null
  | 13 => .ext (.user (.sliderColors colTag))
  | 14 => .ext (.composableLambda 264578020 esSingletonLam264Sig 0 2)
  | 15 | 16 | 17 => .null
  | 18 => .ext (.user (.inputTransformation inTransTag))
  | 19 => .ext .composer
  | 20 | 21 | 22 => .i32 0
  | 23 => .i32 613566756
  | 24 => .i32 76695844
  | _ => .i32 0

def es1LocsAt602
    (rest : Nat → ControlsVal)
    (labelText serTag bijTag colTag inTransTag : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) : Nat → ControlsVal :=
  controlsPrefixLocals 25
    (es1LocsAt602Base labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps)
    rest

def es1LocsAt685Base
    (labelText serTag bijTag colTag inTransTag : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) (k : Nat) : ControlsVal :=
  match k with
  | 25 => .heapRef 0
  | 26 => .ext (.user (.focusRequester 1))
  | 27 => .ext (.user (.focusRequester 2))
  | _ => es1LocsAt602Base labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps k

def es1LocsAt685
    (rest : Nat → ControlsVal)
    (labelText serTag bijTag colTag inTransTag : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) : Nat → ControlsVal :=
  controlsPrefixLocals 28
    (es1LocsAt685Base labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps)
    rest

def es1RemAddedSlots (initText : String) (persisted : SessionValueModel Int) : List ControlsVal :=
  [.ext (.stateRef 0), .ext (.lambda esSessionValueForwardSig 1 2),
   .str initText, .ext (.user (.sessionValueHolder persisted persisted.sessionId)),
   .ext (.user (.textFieldState initText)), .heapRef 0, .ext (.stateRef 1),
   .ext (.user (.sessionValueHolder persisted persisted.sessionId)),
   .ext (.user (.launchedEffectBlock 1 persisted.sessionId))]

def es1HeapAfterRem
    (labelText serTag bijTag colTag inTransTag initText : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) : ControlsHeap :=
  let grpKey : Int32 := 543764775
  let mvKey : Int32 := -2083725759
  let slots :=
    es1BaseSlots labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps ++
    es1RemAddedSlots initText persisted
  { composer :=
      { inserting := true
        groups :=
          [{ path := [(0, grpKey)], key := grpKey, slots := slots, reads := [1] },
           { path := [(0, mvKey), (0, grpKey)], key := mvKey,
             dataKey? := some (.ext (.user (.uuid persisted.sessionId))), slots := [] }]
        groupStack := [{ path := [(0, grpKey)], key := grpKey, kind := .restart,
                         cursor := 28, nextChildOrdinal := 1, savedCursor := 0,
                         savedNextChildOrdinal := 0, lastReadIdx? := none,
                         inDefaults := false, skipped := false, prevInserting := true }]
        topChildOrdinal := 1
        stateCells := [(1, .heapRef 0), (0, .boxedBool true)]
        nextStateId := 2 }
    lambdas :=
      [(1, (esSessionValueForwardSig, [.ext (.user .onSessionValueChangeFn)])),
       (0, (esSingletonLam264Sig, []))]
    nextLambdaId := 2
    user := { launchedEffects := [(persisted.sessionId, 1)] } }

def es1HeapAt685
    (labelText serTag bijTag colTag inTransTag initText : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) : ControlsHeap :=
  let grpKey : Int32 := 543764775
  let mvKey : Int32 := -2083725759
  let slots :=
    es1BaseSlots labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps ++
    es1RemAddedSlots initText persisted ++
    [.ext (.user (.focusRequester 1)), .ext (.user (.focusRequester 2))]
  { composer :=
      { inserting := true
        groups :=
          [{ path := [(0, grpKey)], key := grpKey, slots := slots, reads := [1] },
           { path := [(0, mvKey), (0, grpKey)], key := mvKey,
             dataKey? := some (.ext (.user (.uuid persisted.sessionId))), slots := [] }]
        groupStack := [{ path := [(0, grpKey)], key := grpKey, kind := .restart,
                         cursor := 30, nextChildOrdinal := 1, savedCursor := 0,
                         savedNextChildOrdinal := 0, lastReadIdx? := none,
                         inDefaults := false, skipped := false, prevInserting := true }]
        topChildOrdinal := 1
        stateCells := [(1, .heapRef 0), (0, .boxedBool true)]
        nextStateId := 2 }
    lambdas :=
      [(1, (esSessionValueForwardSig, [.ext (.user .onSessionValueChangeFn)])),
       (0, (esSingletonLam264Sig, []))]
    nextLambdaId := 2
    user := { nextFocusRequesterId := 3, launchedEffects := [(persisted.sessionId, 1)] } }

def es1HeapAfterLabel
    (labelText serTag bijTag colTag inTransTag initText : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) : ControlsHeap :=
  let hp685 := es1HeapAt685 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
  let grpKey : Int32 := 543764775
  let lblKey : Int32 := 1964201448
  { hp685 with
    composer :=
      { hp685.composer with
        groups := hp685.composer.groups ++ [{ path := [(1, lblKey), (0, grpKey)], key := lblKey, slots := [] }]
        groupStack := [{ path := [(0, grpKey)], key := grpKey, kind := .restart,
                         cursor := 30, nextChildOrdinal := 2, savedCursor := 0,
                         savedNextChildOrdinal := 0, lastReadIdx? := none,
                         inDefaults := false, skipped := false, prevInserting := true }] } }

def es1HeapAt814
    (labelText serTag bijTag colTag inTransTag initText : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) : ControlsHeap :=
  let grpKey : Int32 := 543764775
  let mvKey : Int32 := -2083725759
  let lblKey : Int32 := 1964201448
  let lam2 : ControlsVal := .ext (.composableLambda 245056310 esLabelSlotSig 2 2)
  let slots :=
    es1BaseSlots labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps ++
    es1RemAddedSlots initText persisted ++
    [.ext (.user (.focusRequester 1)), .ext (.user (.focusRequester 2)),
     .heapRef 0, .ext (.user (.methodRefOnSliderValueChange 0)), lam2]
  { composer :=
      { inserting := true
        groups :=
          [{ path := [(0, grpKey)], key := grpKey, slots := slots, reads := [1] },
           { path := [(0, mvKey), (0, grpKey)], key := mvKey,
             dataKey? := some (.ext (.user (.uuid persisted.sessionId))), slots := [] },
           { path := [(1, lblKey), (0, grpKey)], key := lblKey, slots := [] }]
        groupStack := [{ path := [(0, grpKey)], key := grpKey, kind := .restart,
                         cursor := 33, nextChildOrdinal := 2, savedCursor := 0,
                         savedNextChildOrdinal := 0, lastReadIdx? := none,
                         inDefaults := false, skipped := false, prevInserting := true }]
        topChildOrdinal := 1
        stateCells := [(1, .heapRef 0), (0, .boxedBool true)]
        nextStateId := 2 }
    lambdas :=
      [(2, (esLabelSlotSig,
          [.heapRef 0, .ext (.user (.focusRequester 2)), .null, .null, .null,
           .ext (.user (.inputTransformation inTransTag)),
           .ext (.user (.focusRequester 1)), .str labelText])),
       (1, (esSessionValueForwardSig, [.ext (.user .onSessionValueChangeFn)])),
       (0, (esSingletonLam264Sig, []))]
    nextLambdaId := 3
    user := { nextFocusRequesterId := 3, launchedEffects := [(persisted.sessionId, 1)] } }

def es1StackAt814
    (sliderLabel bijTag colTag : String) (curVal lo hi : Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) : List ControlsVal :=
  let finVal : ControlsVal :=
    if hasOnFinished then .ext (.user .onValueChangeFinishedFn) else .null
  let ovLam : ControlsVal := .ext (.composableLambda 264578020 esSingletonLam264Sig 0 2)
  let lblSlotLam : ControlsVal := .ext (.composableLambda 245056310 esLabelSlotSig 2 2)
  [.i32 512, .i32 308, .i32 76564480, .ext .composer, ovLam, lblSlotLam,
   .ext (.user (.sliderColors colTag)), .null, finVal, .i32 steps,
   .i32 (if enabled then 1 else 0),
   .ext (.modifier [.custom "focusRequester" ["1"], .custom "focusable" ["true"]]),
   .ext (.user (.sliderBijection bijTag)), .ext (.user (.closedIntRange lo hi)),
   .ext (.user (.methodRefOnSliderValueChange 0)),
   .ext (.user (.sliderVal curVal)), .str sliderLabel]

/-! ### Phase Lemmas for `EditableSlider_1_prog` -/

theorem es1_drop602 :
    EditableSliderKt_EditableSlider_1_prog.drop 602 =
    .invokestatic editableSliderKtClass "rememberEditableSliderState" esRememberStateDesc ::
    EditableSliderKt_EditableSlider_1_prog.drop 603 := rfl

theorem es1_drop685 :
    EditableSliderKt_EditableSlider_1_prog.drop 685 =
    .invokeinterface editableSliderStateInterface "getSliderLabel" "(Landroidx/compose/runtime/Composer;I)Ljava/lang/String;" ::
    EditableSliderKt_EditableSlider_1_prog.drop 686 := rfl

theorem es1_drop687 :
    EditableSliderKt_EditableSlider_1_prog.drop 687 =
    .invokeinterface editableSliderStateInterface "getCurrentValue" "()Ljava/lang/Comparable;" ::
    EditableSliderKt_EditableSlider_1_prog.drop 688 := rfl

theorem es1_drop814 :
    EditableSliderKt_EditableSlider_1_prog.drop 814 =
    .invokestatic "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt" "LabeledSlider" esLabeledSliderDesc ::
    EditableSliderKt_EditableSlider_1_prog.drop 815 := rfl

theorem esInline_drop228 :
    EditableSliderKt_EditableSlider_prog.drop 228 =
    .invokestatic editableSliderKtClass "EditableSlider" esExplicitDesc ::
    EditableSliderKt_EditableSlider_prog.drop 229 := rfl

theorem es1_0_to_602
    (textToValue : String → Option Int) (valueText : Int → String) (labelAndValueText : Int → String)
    (labelText serTag bijTag colTag inTransTag : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) :
    ∃ rest0,
      stepControlsUntil (esExplicitHooks textToValue valueText labelAndValueText) 602 1000
        EditableSliderKt_EditableSlider_1_prog 0 EditableSliderKt_EditableSlider_1_prog
        (esExplicitInitState labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps) =
      some (537, EditableSliderKt_EditableSlider_1_prog.drop 602,
        ⟨602, (es1RemArgs lo hi persisted serTag hasOnFinished).reverse,
          es1LocsAt602 rest0 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
          {},
          es1HeapAt602 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps⟩) := by
  have hProj :
      (stepControlsUntil (esExplicitHooks textToValue valueText labelAndValueText) 602 1000
          EditableSliderKt_EditableSlider_1_prog 0 EditableSliderKt_EditableSlider_1_prog
          (esExplicitInitState labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps)).map
        (fun p => (p.1, p.2.1, p.2.2.pc, p.2.2.stack, p.2.2.jvmHeap, p.2.2.heap,
          (List.range 25).map p.2.2.locals)) =
      some (537, EditableSliderKt_EditableSlider_1_prog.drop 602,
        602, (es1RemArgs lo hi persisted serTag hasOnFinished).reverse, {},
        es1HeapAt602 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
        (List.range 25).map
          (es1LocsAt602Base labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps)) := by
    cases enabled <;> cases hasOnFinished <;> rfl
  cases hs : stepControlsUntil (esExplicitHooks textToValue valueText labelAndValueText) 602 1000
      EditableSliderKt_EditableSlider_1_prog 0 EditableSliderKt_EditableSlider_1_prog
      (esExplicitInitState labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps) with
  | none => simp [hs] at hProj
  | some p =>
    rcases p with ⟨rem, ins, st⟩
    cases st with
    | mk pc stk locs jh hp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
      rcases hProj with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hLocs⟩
      have hEq : locs = es1LocsAt602 locs labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps :=
        eq_controlsPrefixLocals_of_map_range 25 locs _ hLocs
      refine ⟨locs, ?_⟩
      rw [← hEq]

theorem es1_remember_run
    (valueText : Int → String)
    (labelText serTag bijTag colTag inTransTag : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) :
    let initText := valueText persisted.value
    let jhExp := (allocEditableSliderState {} lo hi initText initText persisted persisted.sessionId hasOnFinished 0).2
    let hp602 := es1HeapAt602 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps
    let hpAfter := es1HeapAfterRem labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
    evalLiftedStatic (esRememberStateHooks valueText) 500
      EditableSliderKt_rememberEditableSliderState_prog
      (es1RemArgs lo hi persisted serTag hasOnFinished) {} hp602 =
    some (some (.heapRef 0), jhExp, hpAfter) := by
  cases enabled <;> cases hasOnFinished <;> rfl

theorem es1_603_to_685
    (textToValue : String → Option Int) (valueText : Int → String) (labelAndValueText : Int → String)
    (rest0 : Nat → ControlsVal)
    (labelText serTag bijTag colTag inTransTag initText : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32)
    (jh : Jvm.JvmHeap ControlsExt) (hStatics : jh.statics = []) :
    ∃ rest1,
      stepControlsUntil (esExplicitHooks textToValue valueText labelAndValueText) 685 536
        EditableSliderKt_EditableSlider_1_prog 603 (EditableSliderKt_EditableSlider_1_prog.drop 603)
        ⟨603, [.heapRef 0],
          es1LocsAt602 rest0 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
          jh,
          es1HeapAfterRem labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩ =
      some (456, EditableSliderKt_EditableSlider_1_prog.drop 685,
        ⟨685, [.i32 0, .ext .composer, .heapRef 0],
          es1LocsAt685 rest1 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
          jh,
          es1HeapAt685 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩) := by
  cases jh with
  | mk objs stats =>
    simp only at hStatics
    subst hStatics
    have hProj :
        (stepControlsUntil (esExplicitHooks textToValue valueText labelAndValueText) 685 536
            EditableSliderKt_EditableSlider_1_prog 603 (EditableSliderKt_EditableSlider_1_prog.drop 603)
            ⟨603, [.heapRef 0],
              es1LocsAt602 rest0 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
              ⟨objs, []⟩,
              es1HeapAfterRem labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩).map
          (fun p => (p.1, p.2.1, p.2.2.pc, p.2.2.stack, p.2.2.jvmHeap, p.2.2.heap,
            (List.range 28).map p.2.2.locals)) =
        some (456, EditableSliderKt_EditableSlider_1_prog.drop 685,
          685, [.i32 0, .ext .composer, .heapRef 0], ⟨objs, []⟩,
          es1HeapAt685 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps,
          (List.range 28).map
            (es1LocsAt685Base labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps)) := by
      cases enabled <;> cases hasOnFinished <;> rfl
    cases hs : stepControlsUntil (esExplicitHooks textToValue valueText labelAndValueText) 685 536
        EditableSliderKt_EditableSlider_1_prog 603 (EditableSliderKt_EditableSlider_1_prog.drop 603)
        ⟨603, [.heapRef 0],
          es1LocsAt602 rest0 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
          ⟨objs, []⟩,
          es1HeapAfterRem labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩ with
    | none => simp [hs] at hProj
    | some p =>
      rcases p with ⟨rem, ins, st⟩
      cases st with
      | mk pc stk locs jh' hp =>
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
        rcases hProj with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hLocs⟩
        have hEq : locs = es1LocsAt685 locs labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps :=
          eq_controlsPrefixLocals_of_map_range 28 locs _ hLocs
        refine ⟨locs, ?_⟩
        rw [← hEq]

theorem es1_getSliderLabel_run
    (textToValue : String → Option Int) (labelAndValueText : Int → String)
    (lo hi : Int) (hLoHi : lo ≤ hi)
    (labelText serTag bijTag colTag inTransTag initText : String)
    (persisted : SessionValueModel Int) (enabled hasOnFinished : Bool) (steps : UInt32) :
    let jh := (allocEditableSliderState {} lo hi initText initText persisted persisted.sessionId hasOnFinished 0).2
    let hp685 := es1HeapAt685 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
    let hpAfter := es1HeapAfterLabel labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
    let m := mkEsModel textToValue lo hi initText initText persisted true 1 hasOnFinished
    evalLiftedStatic (esFullStateHooks textToValue labelAndValueText) 60
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog
      [.heapRef 0, .ext .composer, .i32 0] jh hp685 =
    some (some (.str (labelAndValueText m.currentValue)), jh, hpAfter) := by
  dsimp only
  let jh := (allocEditableSliderState {} lo hi initText initText persisted persisted.sessionId hasOnFinished 0).2
  let hp685 := es1HeapAt685 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
  let hpAfter := es1HeapAfterLabel labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
  let hpAt16 : ControlsHeap :=
    { hp685 with composer := Compose.startReplaceGroup (fun _ _ => false) hp685.composer 1964201448 }
  let locs := (Jvm.initJvmState [(0, .heapRef 0), (1, .ext .composer), (2, .i32 0)] (.i32 0) hp685 jh).locals
  let m := mkEsModel textToValue lo hi initText initText persisted true 1 hasOnFinished
  have hPre :
      stepControlsUntil (esFullStateHooks textToValue labelAndValueText) 16 60
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog 0
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .ext .composer), (2, .i32 0)] (.i32 0) hp685 jh) =
      some (49,
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog.drop 16,
        ⟨16, [.heapRef 0, .ext (.user .labelAndValueTextFn)], locs, jh, hpAt16⟩) := by
    cases enabled <;> cases hasOnFinished <;> rfl
  have hDrop16 : EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog.drop 16 =
      .invokevirtual editableSliderStateImplClass "getCurrentValue" "()Ljava/lang/Comparable;" ::
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog.drop 17 := rfl
  have hCur := es_getCurrentValue_fast textToValue lo hi hLoHi initText initText
    persisted persisted.sessionId hasOnFinished 0 hpAt16
  have hDispCur : (esFullStateDisp textToValue labelAndValueText).runStateGetCurrent [.heapRef 0] jh hpAt16 =
      some (some (.ext (.user (.sliderVal m.currentValue))), jh, hpAt16) := by
    unfold esFullStateDisp evalLiftedStatic
    dsimp only [argsToLocalSlots, argsToLocalSlots.go]
    rw [hCur]
  have hStep16 :
      Jvm.stepInvokeVirtualGeneric (esFullStateHooks textToValue labelAndValueText)
        ⟨16, [.heapRef 0, .ext (.user .labelAndValueTextFn)], locs, jh, hpAt16⟩
        editableSliderStateImplClass "getCurrentValue" "()Ljava/lang/Comparable;" =
      Sum.inl (some ⟨17, [.ext (.user (.sliderVal m.currentValue)), .ext (.user .labelAndValueTextFn)],
        locs, jh, hpAt16⟩) :=
    mkControlsHooks_stepInvokeVirtual_getCurrentValue (esFullStateDisp textToValue labelAndValueText) hDispCur
  have hTail :
      (Jvm.runJvmResFast (esFullStateHooks textToValue labelAndValueText) 48
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog 17
        (EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog.drop 17)
        ⟨17, [.ext (.user (.sliderVal m.currentValue)), .ext (.user .labelAndValueTextFn)],
          locs, jh, hpAt16⟩).map (fun p => (p.1, p.2.jvmHeap, p.2.heap)) =
      some (.str (labelAndValueText m.currentValue), jh, hpAfter) := by
    cases enabled <;> cases hasOnFinished <;> rfl
  unfold evalLiftedStatic
  dsimp only [argsToLocalSlots, argsToLocalSlots.go]
  have h1 : (0 : Nat) + 1 = 1 := rfl
  have h2 : (1 : Nat) + 1 = 2 := rfl
  rw [h1, h2]
  rw [runJvmResFast_of_stepControlsUntil (esFullStateHooks textToValue labelAndValueText) 16 60 _ 0 _ _ _ _ _ hPre]
  rw [hDrop16]
  have h49 : (48 : Nat) + 1 = 49 := rfl
  rw [← h49]
  rw [Jvm.runJvmResFast_invokevirtual_step (esFullStateHooks textToValue labelAndValueText) hStep16]
  cases hr : Jvm.runJvmResFast (esFullStateHooks textToValue labelAndValueText) 48
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog (16 + 1)
      (EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog.drop 17)
      ⟨17, [.ext (.user (.sliderVal m.currentValue)), .ext (.user .labelAndValueTextFn)],
        locs, jh, hpAt16⟩ with
  | none => rw [hr] at hTail; cases hTail
  | some p =>
    rcases p with ⟨r, endSt⟩
    rw [hr] at hTail
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hTail
    rcases hTail with ⟨rfl, hJh, hHp⟩
    dsimp only
    rw [hJh, hHp]

theorem es1_688_to_814
    (textToValue : String → Option Int) (valueText : Int → String) (labelAndValueText : Int → String)
    (rest1 : Nat → ControlsVal)
    (labelText serTag bijTag colTag inTransTag initText sliderLabel : String)
    (curVal lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32)
    (jh : Jvm.JvmHeap ControlsExt) (hStatics : jh.statics = []) :
    ∃ rest2,
      stepControlsUntil (esExplicitHooks textToValue valueText labelAndValueText) 814 453
        EditableSliderKt_EditableSlider_1_prog 688 (EditableSliderKt_EditableSlider_1_prog.drop 688)
        ⟨688, [.ext (.user (.sliderVal curVal)), .str sliderLabel],
          es1LocsAt685 rest1 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
          jh,
          es1HeapAfterLabel labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩ =
      some (332, EditableSliderKt_EditableSlider_1_prog.drop 814,
        ⟨814, es1StackAt814 sliderLabel bijTag colTag curVal lo hi enabled hasOnFinished steps,
          es1LocsAt602 rest2 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
          jh,
          es1HeapAt814 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩) := by
  cases jh with
  | mk objs stats =>
    simp only at hStatics
    subst hStatics
    have hProj :
        (stepControlsUntil (esExplicitHooks textToValue valueText labelAndValueText) 814 453
            EditableSliderKt_EditableSlider_1_prog 688 (EditableSliderKt_EditableSlider_1_prog.drop 688)
            ⟨688, [.ext (.user (.sliderVal curVal)), .str sliderLabel],
              es1LocsAt685 rest1 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
              ⟨objs, []⟩,
              es1HeapAfterLabel labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩).map
          (fun p => (p.1, p.2.1, p.2.2.pc, p.2.2.stack, p.2.2.jvmHeap, p.2.2.heap,
            (List.range 25).map p.2.2.locals)) =
        some (332, EditableSliderKt_EditableSlider_1_prog.drop 814,
          814, es1StackAt814 sliderLabel bijTag colTag curVal lo hi enabled hasOnFinished steps,
          ⟨objs, []⟩,
          es1HeapAt814 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps,
          (List.range 25).map
            (es1LocsAt602Base labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps)) := by
      cases enabled <;> cases hasOnFinished <;> rfl
    cases hs : stepControlsUntil (esExplicitHooks textToValue valueText labelAndValueText) 814 453
        EditableSliderKt_EditableSlider_1_prog 688 (EditableSliderKt_EditableSlider_1_prog.drop 688)
        ⟨688, [.ext (.user (.sliderVal curVal)), .str sliderLabel],
          es1LocsAt685 rest1 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
          ⟨objs, []⟩,
          es1HeapAfterLabel labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩ with
    | none => simp [hs] at hProj
    | some p =>
      rcases p with ⟨rem, ins, st⟩
      cases st with
      | mk pc stk locs jh' hp =>
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
        rcases hProj with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hLocs⟩
        have hEq : locs = es1LocsAt602 locs labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps :=
          eq_controlsPrefixLocals_of_map_range 25 locs _ hLocs
        refine ⟨locs, ?_⟩
        rw [← hEq]

theorem es1_815_to_end
    (textToValue : String → Option Int) (valueText : Int → String) (labelAndValueText : Int → String)
    (rest2 : Nat → ControlsVal)
    (labelText serTag bijTag colTag inTransTag : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32)
    (jh : Jvm.JvmHeap ControlsExt) (hp : ControlsHeap) (frame : Compose.ActiveGroupFrame)
    (hStatics : jh.statics = [])
    (hTrace : hp.composer.traceEnabled = false)
    (hStack : hp.composer.groupStack = [frame])
    (hKind : frame.kind = .restart) :
    (Jvm.runJvmResFast (esExplicitHooks textToValue valueText labelAndValueText) 331
        EditableSliderKt_EditableSlider_1_prog 815 (EditableSliderKt_EditableSlider_1_prog.drop 815)
        ⟨815, [],
          es1LocsAt602 rest2 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
          jh, hp⟩).map
      (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.updateScopeLambda.isSome)) =
    some (.unit, hp.rootNodes, true) := by
  cases jh with
  | mk objs stats =>
    cases hp with
    | mk comp fs rn lams nextL nextIS sk upd rc ra cd ts usr =>
      cases comp with
      | mk ins grps gs top cells nextS tr =>
        cases frame with
        | mk pth ky knd cur nco sc snc lr inD skp prevI =>
          simp only at hStatics hTrace hStack hKind
          subst hStatics; subst hTrace; subst hStack; subst hKind
          cases enabled <;> cases hasOnFinished <;> rfl

theorem esInline_0_to_228
    (textToValue : String → Option Int) (valueText : Int → String) (labelAndValueText : Int → String)
    (labelText bijTag colTag inTransTag : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) :
    let finVal : ControlsVal :=
      if hasOnFinished then .ext (.user .onValueChangeFinishedFn) else .null
    let ovLam : ControlsVal := .ext (.composableLambda 264578020 esSingletonLam264Sig 0 2)
    let explicitArgs : List ControlsVal :=
      [.ext (.user .labelAndValueTextFn), .ext (.user .valueTextFn),
       .str labelText, .ext (.user .textToValueFn),
       .ext (.user (.sessionValue persisted)), .ext (.user .onSessionValueChangeFn),
       .ext (.user (.closedIntRange lo hi)), .ext (.user (.sliderBijection bijTag)),
       .ext (.user (.kSerializer "reified")), .ext (.modifier []),
       .i32 (if enabled then 1 else 0), .i32 steps, finVal,
       .ext (.user (.sliderColors colTag)), ovLam,
       .null, .null, .null, .ext (.user (.inputTransformation inTransTag)),
       .ext .composer, .i32 0, .i32 0, .i32 0]
    let initHp : ControlsHeap :=
      { lambdas := [(0, (esSingletonLam264Sig, []))], nextLambdaId := 1, user := default }
    ∃ locs,
      stepControlsUntil (esReifiedHooks textToValue valueText labelAndValueText) 228 500
        EditableSliderKt_EditableSlider_prog 0 EditableSliderKt_EditableSlider_prog
        (esReifiedInitState labelText bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps) =
      some (304, EditableSliderKt_EditableSlider_prog.drop 228,
        ⟨228, explicitArgs.reverse, locs, {}, initHp⟩) ∧
      locs 18 = .ext .composer := by
  dsimp only
  let finVal : ControlsVal :=
    if hasOnFinished then .ext (.user .onValueChangeFinishedFn) else .null
  let ovLam : ControlsVal := .ext (.composableLambda 264578020 esSingletonLam264Sig 0 2)
  let explicitArgs : List ControlsVal :=
    [.ext (.user .labelAndValueTextFn), .ext (.user .valueTextFn),
     .str labelText, .ext (.user .textToValueFn),
     .ext (.user (.sessionValue persisted)), .ext (.user .onSessionValueChangeFn),
     .ext (.user (.closedIntRange lo hi)), .ext (.user (.sliderBijection bijTag)),
     .ext (.user (.kSerializer "reified")), .ext (.modifier []),
     .i32 (if enabled then 1 else 0), .i32 steps, finVal,
     .ext (.user (.sliderColors colTag)), ovLam,
     .null, .null, .null, .ext (.user (.inputTransformation inTransTag)),
     .ext .composer, .i32 0, .i32 0, .i32 0]
  let initHp : ControlsHeap :=
    { lambdas := [(0, (esSingletonLam264Sig, []))], nextLambdaId := 1, user := default }
  have hProj :
      (stepControlsUntil (esReifiedHooks textToValue valueText labelAndValueText) 228 500
          EditableSliderKt_EditableSlider_prog 0 EditableSliderKt_EditableSlider_prog
          (esReifiedInitState labelText bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps)).map
        (fun p => (p.1, p.2.1, p.2.2.pc, p.2.2.stack, p.2.2.jvmHeap, p.2.2.heap, p.2.2.locals 18)) =
      some (304, EditableSliderKt_EditableSlider_prog.drop 228,
        228, explicitArgs.reverse, {}, initHp, .ext .composer) := by
    cases enabled <;> cases hasOnFinished <;> rfl
  cases hs : stepControlsUntil (esReifiedHooks textToValue valueText labelAndValueText) 228 500
      EditableSliderKt_EditableSlider_prog 0 EditableSliderKt_EditableSlider_prog
      (esReifiedInitState labelText bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps) with
  | none => simp [hs] at hProj
  | some p =>
    rcases p with ⟨rem, ins, st⟩
    cases st with
    | mk pc stk locs jh hp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
      rcases hProj with ⟨rfl, rfl, rfl, rfl, rfl, rfl, h18⟩
      exact ⟨locs, rfl, h18⟩

theorem esInline_229_to_end
    (textToValue : String → Option Int) (valueText : Int → String) (labelAndValueText : Int → String)
    (locs : Nat → ControlsVal) (h18 : locs 18 = .ext .composer)
    (jh : Jvm.JvmHeap ControlsExt) (hp : ControlsHeap) :
    (Jvm.runJvmResFast (esReifiedHooks textToValue valueText labelAndValueText) 303
        EditableSliderKt_EditableSlider_prog 229 (EditableSliderKt_EditableSlider_prog.drop 229)
        ⟨229, [], locs, jh, hp⟩).map
      (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.updateScopeLambda.isSome)) =
    some (.unit, hp.rootNodes, hp.updateScopeLambda.isSome) := by
  have hLocs : locs = fun k => if k == 18 then .ext .composer else locs k := by
    funext k
    split
    · rename_i h; simp only [beq_iff_eq] at h; subst h; exact h18
    · rfl
  rw [hLocs]
  rfl

end UiMobile.KotlinJvmVerification

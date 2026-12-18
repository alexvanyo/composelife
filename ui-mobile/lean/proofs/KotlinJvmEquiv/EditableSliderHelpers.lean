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

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.ControlsUiModel
open UiMobile.ControlsJvmSemantics
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-! ### Target Signatures & Hooks for `EditableSliderKt` Helpers and `rememberEditableSliderState` -/

def esKeyboardActionSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.EditableSlider$lambda$3$1$0:(Landroidx/compose/ui/focus/FocusRequester;Lkotlin/jvm/functions/Function0;)V"

def esTextFieldLabelSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.EditableSlider$lambda$3$2:(Ljava/lang/String;Landroidx/compose/material3/TextFieldLabelScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def esTextFieldPlaceholderSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.EditableSlider$lambda$3$3:(Lcom/alexvanyo/composelife/ui/mobile/component/EditableSliderState;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def esLabelSlotSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.EditableSlider$lambda$3:(Lcom/alexvanyo/composelife/ui/mobile/component/EditableSliderState;Landroidx/compose/ui/focus/FocusRequester;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Landroidx/compose/foundation/text/input/InputTransformation;Landroidx/compose/ui/focus/FocusRequester;Ljava/lang/String;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def esRecomposeSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.EditableSlider$lambda$4:(Lkotlin/jvm/functions/Function3;Lkotlin/jvm/functions/Function1;Ljava/lang/String;Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlin/ranges/ClosedRange;Lcom/alexvanyo/composelife/ui/mobile/component/SliderBijection;Lkotlinx/serialization/KSerializer;Landroidx/compose/ui/Modifier;ZILkotlin/jvm/functions/Function0;Landroidx/compose/material3/SliderColors;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Landroidx/compose/foundation/text/input/InputTransformation;IIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def esSessionValueForwardSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.rememberEditableSliderState$lambda$3$0:(Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lkotlin/Unit;"

/-- Dispatch for `rememberEditableSliderState`, executing real lifted `editableSliderState$1$1.<init>`
    and `rememberEditableSliderState$lambda$5`. -/
def esRememberStateDisp (valueText : Int → String) : ControlsDispatch :=
  { valueText := valueText
    runStateInit := fun addr args jh hp =>
      let st0 := Jvm.initJvmState (argsToLocalSlots (.heapRef addr :: args)) (.i32 0) hp jh
      match Jvm.runJvmResFast (esBaseHooks) 50
          EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_init_prog 0
          EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_init_prog st0 with
      | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
      | none => none
    runGetUpdatedState :=
      evalLiftedStatic (esBaseHooks) 30 EditableSliderKt_rememberEditableSliderState_lambda_5_prog }

def esRememberStateHooks (valueText : Int → String) : Jvm.JvmHooks ControlsExt ControlsHeap :=
  mkControlsHooks (esRememberStateDisp valueText)

/-- Dispatch for `EditableSlider$lambda$3` (`labelSlot` `TextField`), executing real lifted
    `getTextFieldState`, `isError`, `getPlaceholderText`, `lambda$3$2` (label), and
    `lambda$3$3` (placeholder). -/
def esLabelSlotDisp (textToValue : String → Option Int) : ControlsDispatch :=
  { textToValue := textToValue
    runStateGetTextFieldState :=
      evalLiftedStatic (esBaseHooks textToValue) 20
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTextFieldState_prog
    runStateGetPlaceholderText :=
      evalLiftedStatic (esBaseHooks textToValue) 20
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getPlaceholderText_prog
    runStateIsError :=
      evalLiftedStatic (esTransientHooks textToValue) 40
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_isError_prog
    invokeComposable := fun target caps extraArgs jh hp =>
      if target == esTextFieldLabelSig then
        match caps, extraArgs with
        | [lbl], [scope, comp, chg] =>
          let st0 := Jvm.initJvmState [(0, lbl), (1, scope), (2, comp), (3, chg)] (.i32 0) hp jh
          match Jvm.runJvmResFast (esBaseHooks) 80 EditableSliderKt_EditableSlider_lambda_3_2_prog 0
              EditableSliderKt_EditableSlider_lambda_3_2_prog st0 with
          | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
          | none => none
        | _, _ => none
      else if target == esTextFieldPlaceholderSig then
        match caps, extraArgs with
        | [stateObj], [comp, chg] =>
          let st0 := Jvm.initJvmState [(0, stateObj), (1, comp), (2, chg)] (.i32 0) hp jh
          match Jvm.runJvmResFast (esFullStateHooks textToValue) 80 EditableSliderKt_EditableSlider_lambda_3_3_prog 0
              EditableSliderKt_EditableSlider_lambda_3_3_prog st0 with
          | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
          | none => none
        | _, _ => none
      else none }

def esLabelSlotHooks (textToValue : String → Option Int) : Jvm.JvmHooks ControlsExt ControlsHeap :=
  mkControlsHooks (esLabelSlotDisp textToValue)

/-! ### 1. Leaf `EditableSlider` Lambdas (`lambda$3$1$0`, `lambda$3$2`, `lambda$3$3`, `lambda$4`) -/

/-- `EditableSlider$lambda$3$1$0` (keyboard Done action) invokes `performDefaultAction()`
    and calls `sliderFocusRequester.requestFocus()`. -/
theorem editableSlider_keyboardAction_equiv (sliderFrId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes (esBaseHooks) 30 EditableSliderKt_EditableSlider_lambda_3_1_0_prog
        (initComposeState
          [(0, .ext (.user (.focusRequester sliderFrId))),
           (1, .ext (.user .performDefaultActionFn))]
          (controlsLambdaInitHeap)) =
        some (.unit, endSt) ∧
      endSt.heap.user.defaultKeyboardActionCalls = 1 ∧
      endSt.heap.user.focusRequests = [sliderFrId] :=
  ⟨_, rfl, rfl, rfl⟩

/-- `EditableSlider$lambda$3$2` (TextField label slot) emits `[.text labelText []]`,
    and `EditableSlider$lambda$3$3` (TextField placeholder slot) executes real lifted
    `getPlaceholderText()` and emits `[.text nonTransientText []]`. -/
theorem editableSlider_textField_slots_equiv
    (labelText transientText nonTransientText : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (localSessionId : Nat) (hasOnFinished : Bool) :
    let (addr, jh) := allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished 0
    (∃ endSt,
      Jvm.runJvmRes (esBaseHooks) 80 EditableSliderKt_EditableSlider_lambda_3_2_prog
        (initComposeState
          [(0, .str labelText), (1, .ext (.user .textFieldLabelScope)),
           (2, .ext .composer), (3, .i32 0)]
          (controlsLambdaInitHeap)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text labelText []]) ∧
    (∃ endSt,
      Jvm.runJvmRes (esFullStateHooks (fun _ => none)) 80 EditableSliderKt_EditableSlider_lambda_3_3_prog
        (initComposeState
          [(0, .heapRef addr), (1, .ext .composer), (2, .i32 0)]
          (controlsLambdaInitHeap) jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text nonTransientText []]) := by
  cases hasOnFinished <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- `EditableSlider$lambda$4` (recompose lambda) updates changed flags and re-invokes the
    23-argument explicit-serializer `EditableSlider` overload. -/
theorem editableSlider_recompose_equiv
    (labelText serTag bijTag colTag inTransTag : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) :
    let finVal : ControlsVal :=
      if hasOnFinished then .ext (.user .onValueChangeFinishedFn) else .null
    let ovLam : ControlsVal := .ext (.composableLambda 264578020 esSingletonLam264Sig 0 2)
    ∃ endSt,
      Jvm.runJvmRes (esBaseHooks) 60 EditableSliderKt_EditableSlider_lambda_4_prog
        (initComposeState
          [(0, .ext (.user .labelAndValueTextFn)),
           (1, .ext (.user .valueTextFn)),
           (2, .str labelText),
           (3, .ext (.user .textToValueFn)),
           (4, .ext (.user (.sessionValue persisted))),
           (5, .ext (.user .onSessionValueChangeFn)),
           (6, .ext (.user (.closedIntRange lo hi))),
           (7, .ext (.user (.sliderBijection bijTag))),
           (8, .ext (.user (.kSerializer serTag))),
           (9, .ext (.modifier [])),
           (10, .i32 (if enabled then 1 else 0)),
           (11, .i32 steps),
           (12, finVal),
           (13, .ext (.user (.sliderColors colTag))),
           (14, ovLam),
           (15, .null), (16, .null), (17, .null),
           (18, .ext (.user (.inputTransformation inTransTag))),
           (19, .i32 0), (20, .i32 0), (21, .i32 0),
           (22, .ext .composer), (23, .i32 0)]
          (controlsLambdaInitHeap)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs.head?.map List.length = some 23 := by
  cases enabled <;> cases hasOnFinished <;> exact ⟨_, rfl, rfl, rfl⟩

/-! ### 2. `EditableSlider$lambda$3` (`labelSlot` `TextField`, 196 instrs) -/

private def esLam3HeapAt86 : ControlsHeap :=
  let c0 := Compose.startRestartGroup {} 0
  let comp : Compose.ComposerModel ControlsVal :=
    { c0 with
      groups := [{ path := [(0, 0)], key := 0,
                   slots := [.heapRef 0, .ext (.user (.methodRefOnTextFieldFocusChanged 0))] }]
      groupStack := [{ path := [(0, 0)], key := 0, kind := .restart,
                       cursor := 2, nextChildOrdinal := 0, savedCursor := 0,
                       savedNextChildOrdinal := 0, lastReadIdx? := none,
                       inDefaults := false, skipped := false, prevInserting := true }] }
  { composer := comp, user := default }

private def esLam3LocsAt86
    (rest : Nat → ControlsVal) (textFieldFrId sliderFrId : Nat)
    (inTransTag labelText transientText : String) (k : Nat) : ControlsVal :=
  match k with
  | 0 => .heapRef 0
  | 1 => .ext (.user (.focusRequester textFieldFrId))
  | 2 | 3 | 4 => .null
  | 5 => .ext (.user (.inputTransformation inTransTag))
  | 6 => .ext (.user (.focusRequester sliderFrId))
  | 7 => .str labelText
  | 8 => .ext .composer
  | 9 => .i32 0
  | 10 => .ext (.user (.textFieldState transientText))
  | 11 => .ext (.modifier
      [.fillMaxWidth none,
       .custom "focusRequester" [Nat.repr textFieldFrId],
       .custom "onFocusChanged" ["onTextFieldFocusChanged"]])
  | _ => rest k

private def esLam3HeapAt187 (sliderFrId : Nat) (labelText : String) : ControlsHeap :=
  let lam0 : ControlsVal := .ext (.lambda esKeyboardActionSig 0 1)
  let lam1 : ControlsVal := .ext (.composableLambda 2641059833 esTextFieldLabelSig 1 3)
  let lam2 : ControlsVal := .ext (.composableLambda 3481600283 esTextFieldPlaceholderSig 2 2)
  let c0 := Compose.startRestartGroup {} 0
  let comp : Compose.ComposerModel ControlsVal :=
    { c0 with
      groups := [{ path := [(0, 0)], key := 0,
                   slots := [.heapRef 0, .ext (.user (.methodRefOnTextFieldFocusChanged 0)),
                             lam0, lam1, lam2] }]
      groupStack := [{ path := [(0, 0)], key := 0, kind := .restart,
                       cursor := 5, nextChildOrdinal := 0, savedCursor := 0,
                       savedNextChildOrdinal := 0, lastReadIdx? := none,
                       inDefaults := false, skipped := false, prevInserting := true }] }
  { composer := comp
    lambdas :=
      [(2, (esTextFieldPlaceholderSig, [.heapRef 0])),
       (1, (esTextFieldLabelSig, [.str labelText])),
       (0, (esKeyboardActionSig, [.ext (.user (.focusRequester sliderFrId))]))]
    nextLambdaId := 3
    user := default }

private def esLam3StackAt187
    (textFieldFrId : Nat) (inTransTag transientText : String) (isErr : Bool) : List ControlsVal :=
  [.i32 33063740, .i32 0, .i32 114819072, .i32 14155776, .ext .composer,
   .null, .null, .null, .null, .null, .null,
   .ext (.user .textFieldLineLimitsSingleLine),
   .ext (.lambda esKeyboardActionSig 0 1),
   .ext (.user (.keyboardOptions "Done")),
   .null,
   .ext (.user (.inputTransformation inTransTag)),
   .i32 (if isErr then 1 else 0),
   .null, .null, .null, .null, .null,
   .ext (.composableLambda 3481600283 esTextFieldPlaceholderSig 2 2),
   .ext (.composableLambda 2641059833 esTextFieldLabelSig 1 3),
   .null, .null, .i32 0, .i32 0,
   .ext (.modifier
     [.fillMaxWidth none,
      .custom "focusRequester" [Nat.repr textFieldFrId],
      .custom "onFocusChanged" ["onTextFieldFocusChanged"]]),
   .ext (.user (.textFieldState transientText))]

private theorem eq_esLam3LocsAt86 (locs : Nat → ControlsVal)
    (textFieldFrId sliderFrId : Nat) (inTransTag labelText transientText : String)
    (h0 : locs 0 = .heapRef 0)
    (h1 : locs 1 = .ext (.user (.focusRequester textFieldFrId)))
    (h2 : locs 2 = .null) (h3 : locs 3 = .null) (h4 : locs 4 = .null)
    (h5 : locs 5 = .ext (.user (.inputTransformation inTransTag)))
    (h6 : locs 6 = .ext (.user (.focusRequester sliderFrId)))
    (h7 : locs 7 = .str labelText) (h8 : locs 8 = .ext .composer) (h9 : locs 9 = .i32 0)
    (h10 : locs 10 = .ext (.user (.textFieldState transientText)))
    (h11 : locs 11 = .ext (.modifier
      [.fillMaxWidth none,
       .custom "focusRequester" [Nat.repr textFieldFrId],
       .custom "onFocusChanged" ["onTextFieldFocusChanged"]])) :
    locs = esLam3LocsAt86 locs textFieldFrId sliderFrId inTransTag labelText transientText := by
  funext k
  unfold esLam3LocsAt86
  split <;>
    (first
      | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
      | exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | rfl)

private theorem es_lam3_0_to_86
    (textToValue : String → Option Int) (lo hi : Int)
    (transientText nonTransientText labelText inTransTag : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (hasOnFinished : Bool) (textFieldFrId sliderFrId : Nat) :
    let jh := (allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished 0).2
    let st0 := Jvm.initJvmState
      [(0, .heapRef 0), (1, .ext (.user (.focusRequester textFieldFrId))),
       (2, .null), (3, .null), (4, .null),
       (5, .ext (.user (.inputTransformation inTransTag))),
       (6, .ext (.user (.focusRequester sliderFrId))),
       (7, .str labelText), (8, .ext .composer), (9, .i32 0)]
      (.i32 0) (controlsLambdaInitHeap) jh
    ∃ locs1,
      stepControlsUntil (esLabelSlotHooks textToValue) 86 400 EditableSliderKt_EditableSlider_lambda_3_prog 0
        EditableSliderKt_EditableSlider_lambda_3_prog st0 =
      some (325, EditableSliderKt_EditableSlider_lambda_3_prog.drop 86,
        ⟨86, [.heapRef 0], locs1, jh, esLam3HeapAt86⟩) ∧
      locs1 = esLam3LocsAt86 locs1 textFieldFrId sliderFrId inTransTag labelText transientText := by
  dsimp only
  let jh := (allocEditableSliderState {} lo hi transientText nonTransientText
    persisted localSessionId hasOnFinished 0).2
  let st0 := Jvm.initJvmState
    [(0, .heapRef 0), (1, .ext (.user (.focusRequester textFieldFrId))),
     (2, .null), (3, .null), (4, .null),
     (5, .ext (.user (.inputTransformation inTransTag))),
     (6, .ext (.user (.focusRequester sliderFrId))),
     (7, .str labelText), (8, .ext .composer), (9, .i32 0)]
    (.i32 0) (controlsLambdaInitHeap) jh
  have hPreProj :
      (stepControlsUntil (esLabelSlotHooks textToValue) 86 400 EditableSliderKt_EditableSlider_lambda_3_prog 0
          EditableSliderKt_EditableSlider_lambda_3_prog st0).map
        (fun p => (p.1, p.2.1, p.2.2.pc, p.2.2.stack, p.2.2.jvmHeap, p.2.2.heap,
          p.2.2.locals 0, p.2.2.locals 1, p.2.2.locals 2, p.2.2.locals 3, p.2.2.locals 4,
          p.2.2.locals 5, p.2.2.locals 6, p.2.2.locals 7, p.2.2.locals 8, p.2.2.locals 9,
          p.2.2.locals 10, p.2.2.locals 11)) =
      some (325, EditableSliderKt_EditableSlider_lambda_3_prog.drop 86,
        86, [.heapRef 0], jh, esLam3HeapAt86,
        .heapRef 0, .ext (.user (.focusRequester textFieldFrId)),
        .null, .null, .null, .ext (.user (.inputTransformation inTransTag)),
        .ext (.user (.focusRequester sliderFrId)), .str labelText, .ext .composer, .i32 0,
        .ext (.user (.textFieldState transientText)),
        .ext (.modifier [.fillMaxWidth none, .custom "focusRequester" [Nat.repr textFieldFrId],
          .custom "onFocusChanged" ["onTextFieldFocusChanged"]])) := by
    cases hasOnFinished <;> rfl
  cases hs1 : stepControlsUntil (esLabelSlotHooks textToValue) 86 400 EditableSliderKt_EditableSlider_lambda_3_prog 0
      EditableSliderKt_EditableSlider_lambda_3_prog st0 with
  | none => simp [hs1] at hPreProj
  | some p1 =>
    rcases p1 with ⟨rem1, ins1, st1⟩
    cases st1 with
    | mk pc1 stk1 locs1 jh1 hp1 =>
      simp only [hs1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hPreProj
      rcases hPreProj with ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact ⟨locs1, rfl, eq_esLam3LocsAt86 locs1 textFieldFrId sliderFrId inTransTag labelText transientText
        h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11⟩

private theorem es_lam3_87_to_187
    (textToValue : String → Option Int) (rest : Nat → ControlsVal)
    (textFieldFrId sliderFrId : Nat) (inTransTag labelText transientText : String)
    (isErr : Bool) (jh : Jvm.JvmHeap ControlsExt) (hStatics : jh.statics = []) :
    ∃ locs2,
      stepControlsUntil (esLabelSlotHooks textToValue) 187 324 EditableSliderKt_EditableSlider_lambda_3_prog 87
        (EditableSliderKt_EditableSlider_lambda_3_prog.drop 87)
        ⟨87, [.i32 (if isErr then 1 else 0)],
          esLam3LocsAt86 rest textFieldFrId sliderFrId inTransTag labelText transientText,
          jh, esLam3HeapAt86⟩ =
      some (225, EditableSliderKt_EditableSlider_lambda_3_prog.drop 187,
        ⟨187, esLam3StackAt187 textFieldFrId inTransTag transientText isErr, locs2,
          jh, esLam3HeapAt187 sliderFrId labelText⟩) := by
  cases jh with
  | mk objs stats =>
    simp only at hStatics
    subst hStatics
    have hMidProj :
        (stepControlsUntil (esLabelSlotHooks textToValue) 187 324 EditableSliderKt_EditableSlider_lambda_3_prog 87
            (EditableSliderKt_EditableSlider_lambda_3_prog.drop 87)
            ⟨87, [.i32 (if isErr then 1 else 0)],
              esLam3LocsAt86 rest textFieldFrId sliderFrId inTransTag labelText transientText,
              ⟨objs, []⟩, esLam3HeapAt86⟩).map
          (fun p => (p.1, p.2.1, p.2.2.pc, p.2.2.stack, p.2.2.jvmHeap, p.2.2.heap)) =
        some (225, EditableSliderKt_EditableSlider_lambda_3_prog.drop 187,
          187, esLam3StackAt187 textFieldFrId inTransTag transientText isErr,
          ⟨objs, []⟩, esLam3HeapAt187 sliderFrId labelText) := rfl
    cases hs2 : stepControlsUntil (esLabelSlotHooks textToValue) 187 324 EditableSliderKt_EditableSlider_lambda_3_prog 87
        (EditableSliderKt_EditableSlider_lambda_3_prog.drop 87)
        ⟨87, [.i32 (if isErr then 1 else 0)],
          esLam3LocsAt86 rest textFieldFrId sliderFrId inTransTag labelText transientText,
          ⟨objs, []⟩, esLam3HeapAt86⟩ with
    | none => simp [hs2] at hMidProj
    | some p2 =>
      rcases p2 with ⟨rem2, ins2, st2⟩
      cases st2 with
      | mk pc2 stk2 locs2 jh2 hp2 =>
        simp only [hs2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMidProj
        rcases hMidProj with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨locs2, rfl⟩

private theorem es_lam3_lblLam
    (textToValue : String → Option Int) (sliderFrId : Nat) (labelText : String)
    (jh : Jvm.JvmHeap ControlsExt) (hStatics : jh.statics = []) :
    let hp187 := esLam3HeapAt187 sliderFrId labelText
    runControlsChildLambda (esLabelSlotDisp textToValue)
      (.ext (.composableLambda 2641059833 esTextFieldLabelSig 1 3))
      [.ext (.user .textFieldLabelScope), .ext .composer, .i32 0] jh hp187 =
    some ([.text labelText []], jh, hp187) := by
  cases jh with
  | mk objs stats =>
    simp only at hStatics
    subst hStatics
    rfl

private theorem es_lam3_phLam
    (textToValue : String → Option Int) (lo hi : Int)
    (transientText nonTransientText labelText : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (hasOnFinished : Bool) (sliderFrId : Nat) :
    let jh := (allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished 0).2
    let hp187 := esLam3HeapAt187 sliderFrId labelText
    runControlsChildLambda (esLabelSlotDisp textToValue)
      (.ext (.composableLambda 3481600283 esTextFieldPlaceholderSig 2 2))
      [.ext .composer, .i32 0] jh hp187 =
    some ([.text nonTransientText []], jh, hp187) := by
  cases hasOnFinished <;> rfl

private theorem es_lam3_188_to_end
    (textToValue : String → Option Int) (locs2 : Nat → ControlsVal)
    (sliderFrId : Nat) (labelText : String) (tfNode : UiNode)
    (jh : Jvm.JvmHeap ControlsExt) (hStatics : jh.statics = []) :
    (Jvm.runJvmResFast (esLabelSlotHooks textToValue) 224
      EditableSliderKt_EditableSlider_lambda_3_prog 188
      (EditableSliderKt_EditableSlider_lambda_3_prog.drop 188)
      ⟨188, [], locs2, jh, emitNode (esLam3HeapAt187 sliderFrId labelText) tfNode⟩).map
      (fun p => (p.1, p.2.heap.rootNodes)) =
    some (.ext .unitObj, [tfNode]) := by
  cases jh with
  | mk objs stats =>
    simp only at hStatics
    subst hStatics
    rfl

private theorem es_lam3_drop86 :
    EditableSliderKt_EditableSlider_lambda_3_prog.drop 86 =
    .invokeinterface editableSliderStateInterface "isError" "()Z" ::
    EditableSliderKt_EditableSlider_lambda_3_prog.drop 87 := rfl

private def textFieldDesc : String :=
  "(Landroidx/compose/foundation/text/input/TextFieldState;Landroidx/compose/ui/Modifier;ZZLandroidx/compose/ui/text/TextStyle;Landroidx/compose/material3/TextFieldLabelPosition;Lkotlin/jvm/functions/Function3;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;ZLandroidx/compose/foundation/text/input/InputTransformation;Landroidx/compose/foundation/text/input/OutputTransformation;Landroidx/compose/foundation/text/KeyboardOptions;Landroidx/compose/foundation/text/input/KeyboardActionHandler;Landroidx/compose/foundation/text/input/TextFieldLineLimits;Lkotlin/jvm/functions/Function2;Landroidx/compose/foundation/ScrollState;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/TextFieldColors;Landroidx/compose/foundation/layout/PaddingValues;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/runtime/Composer;IIII)V"

private theorem es_lam3_drop187 :
    EditableSliderKt_EditableSlider_lambda_3_prog.drop 187 =
    .invokestatic "androidx/compose/material3/TextFieldKt" "TextField" textFieldDesc ::
    EditableSliderKt_EditableSlider_lambda_3_prog.drop 188 := rfl

/-- `EditableSlider$lambda$3` (`labelSlot`) queries real lifted `getTextFieldState()` and
    `isError()`, executes real lifted `lambda$3$2` (label) and `lambda$3$3` (placeholder),
    and emits `editableSliderTextFieldUi` universally over symbolic `textToValue`, `lo ≤ hi`,
    `transientText`, `nonTransientText`, `labelText`, `inTransTag`, and focus requester IDs. -/
theorem editableSlider_labelSlot_equiv
    (textToValue : String → Option Int) (lo hi : Int) (hLoHi : lo ≤ hi)
    (transientText nonTransientText labelText inTransTag : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (hasOnFinished : Bool) (textFieldFrId sliderFrId : Nat) :
    let jh := (allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished 0).2
    let m := mkEsModel textToValue lo hi transientText nonTransientText persisted true 1 hasOnFinished
    ∃ endSt,
      Jvm.runJvmRes (esLabelSlotHooks textToValue) 400 EditableSliderKt_EditableSlider_lambda_3_prog
        (initComposeState
          [(0, .heapRef 0), (1, .ext (.user (.focusRequester textFieldFrId))),
           (2, .null), (3, .null), (4, .null),
           (5, .ext (.user (.inputTransformation inTransTag))),
           (6, .ext (.user (.focusRequester sliderFrId))),
           (7, .str labelText), (8, .ext .composer), (9, .i32 0)]
          (controlsLambdaInitHeap) jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        editableSliderTextFieldUi transientText labelText nonTransientText m.isError inTransTag
          "onTextFieldFocusChanged" esKeyboardActionSig textFieldFrId [] [] [] := by
  dsimp only
  let jh := (allocEditableSliderState {} lo hi transientText nonTransientText
    persisted localSessionId hasOnFinished 0).2
  let m := mkEsModel textToValue lo hi transientText nonTransientText persisted true 1 hasOnFinished
  let st0 := Jvm.initJvmState
    [(0, .heapRef 0), (1, .ext (.user (.focusRequester textFieldFrId))),
     (2, .null), (3, .null), (4, .null),
     (5, .ext (.user (.inputTransformation inTransTag))),
     (6, .ext (.user (.focusRequester sliderFrId))),
     (7, .str labelText), (8, .ext .composer), (9, .i32 0)]
    (.i32 0) (controlsLambdaInitHeap) jh
  have hStatics : jh.statics = [] := rfl
  rcases es_lam3_0_to_86 textToValue lo hi transientText nonTransientText labelText inTransTag
    persisted localSessionId hasOnFinished textFieldFrId sliderFrId with ⟨locs1, hs1, hLocs1⟩
  have hIsErr := es_isError_fast textToValue lo hi hLoHi transientText nonTransientText
    persisted localSessionId hasOnFinished 0 esLam3HeapAt86
  have hDispErr : (esLabelSlotDisp textToValue).runStateIsError [.heapRef 0] jh esLam3HeapAt86 =
      some (some (.i32 (if m.isError then 1 else 0)), jh, esLam3HeapAt86) := by
    unfold esLabelSlotDisp evalLiftedStatic
    dsimp only [argsToLocalSlots, argsToLocalSlots.go]
    rw [hIsErr]
  have hStep86 :
      Jvm.stepInvokeInterfaceGeneric (esLabelSlotHooks textToValue)
        ⟨86, [.heapRef 0], locs1, jh, esLam3HeapAt86⟩
        editableSliderStateInterface "isError" "()Z" =
      Sum.inl (some ⟨87, [.i32 (if m.isError then 1 else 0)], locs1, jh, esLam3HeapAt86⟩) :=
    mkControlsHooks_stepInvokeInterface_isError (esLabelSlotDisp textToValue) hDispErr
  rcases es_lam3_87_to_187 textToValue locs1 textFieldFrId sliderFrId inTransTag labelText transientText
    m.isError jh hStatics with ⟨locs2, hs2⟩
  let hp187 := esLam3HeapAt187 sliderFrId labelText
  have hLblLam := es_lam3_lblLam textToValue sliderFrId labelText jh hStatics
  have hPhLam := es_lam3_phLam textToValue lo hi transientText nonTransientText labelText
    persisted localSessionId hasOnFinished sliderFrId
  let tfNode : UiNode :=
    UiNode.custom "TextField"
      [ ("text", transientText),
        ("isError", if m.isError then "true" else "false"),
        ("imeAction", "Done"),
        ("inputTransformation", inTransTag),
        ("onKeyboardAction", esKeyboardActionSig),
        ("lineLimits", "SingleLine") ]
      [ .fillMaxWidth none,
        .custom "focusRequester" [Nat.repr textFieldFrId],
        .custom "onFocusChanged" ["onTextFieldFocusChanged"] ]
      [ UiNode.custom "Label" [] [] [.text labelText []],
        UiNode.custom "Placeholder" [] [] [.text nonTransientText []],
        UiNode.custom "Prefix" [] [] [],
        UiNode.custom "Suffix" [] [] [],
        UiNode.custom "SupportingText" [] [] [] ]
  have hStep187 :
      Jvm.stepInvokeStaticGeneric (esLabelSlotHooks textToValue)
        ⟨187, esLam3StackAt187 textFieldFrId inTransTag transientText m.isError, locs2, jh, hp187⟩
        "androidx/compose/material3/TextFieldKt" "TextField" textFieldDesc =
      Sum.inl (some ⟨188, [], locs2, jh, emitNode hp187 tfNode⟩) :=
    mkControlsHooks_stepInvokeStatic_textField (esLabelSlotDisp textToValue)
      rfl (by cases m.isError <;> rfl) rfl hLblLam hPhLam rfl rfl rfl
  have hTail := es_lam3_188_to_end textToValue locs2 sliderFrId labelText tfNode jh hStatics
  have hRun :
      (Jvm.runJvmResFast (esLabelSlotHooks textToValue) 400
        EditableSliderKt_EditableSlider_lambda_3_prog 0
        EditableSliderKt_EditableSlider_lambda_3_prog st0).map
        (fun p => (p.1, p.2.heap.rootNodes)) =
      some (.ext .unitObj,
        editableSliderTextFieldUi transientText labelText nonTransientText m.isError inTransTag
          "onTextFieldFocusChanged" esKeyboardActionSig textFieldFrId [] [] []) := by
    rw [runJvmResFast_of_stepControlsUntil (esLabelSlotHooks textToValue) 86 400 _ 0 _ _ _ _ _ hs1]
    rw [es_lam3_drop86]
    have h325 : (324 : Nat) + 1 = 325 := rfl
    have h87 : (86 : Nat) + 1 = 87 := rfl
    rw [← h325, ← h87]
    rw [Jvm.runJvmResFast_invokeinterface_step (esLabelSlotHooks textToValue) hStep86]
    rw [hLocs1]
    rw [runJvmResFast_of_stepControlsUntil (esLabelSlotHooks textToValue) 187 324 _ 87 _ _ _ _ _ hs2]
    rw [es_lam3_drop187]
    have h225 : (224 : Nat) + 1 = 225 := rfl
    have h188 : (187 : Nat) + 1 = 188 := rfl
    rw [← h225, ← h188]
    rw [Jvm.runJvmResFast_invokestatic_step (esLabelSlotHooks textToValue) hStep187]
    exact hTail
  cases hr : Jvm.runJvmResFast (esLabelSlotHooks textToValue) 400
      EditableSliderKt_EditableSlider_lambda_3_prog 0
      EditableSliderKt_EditableSlider_lambda_3_prog st0 with
  | none => simp [hr] at hRun
  | some p =>
    rcases p with ⟨r, endSt⟩
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hRun
    rcases hRun with ⟨rfl, hNodes⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hNodes⟩

/-! ### 3. `rememberEditableSliderState` (410 instrs) -/

/-- `@Composable rememberEditableSliderState` allocates `isFirstFocusedChanged = true`,
    builds the `SessionValueHolder` and `TextFieldState` initialized to `valueText(persisted.value)`,
    instantiates `editableSliderState$1$1` via its real lifted `<init>`, registers the
    `LaunchedEffect` keyed on `holder`, and returns the state via real lifted `lambda$5`. -/
theorem rememberEditableSliderState_equiv
    (valueText : Int → String) (lo hi : Int)
    (persisted : SessionValueModel Int) (serTag : String) (hasOnFinished : Bool) :
    let finVal : ControlsVal :=
      if hasOnFinished then .ext (.user .onValueChangeFinishedFn) else .null
    let initText := valueText persisted.value
    let (expectedAddr, expectedJh) := allocEditableSliderState {} lo hi initText initText
      persisted persisted.sessionId hasOnFinished 0
    ∃ endSt,
      Jvm.runJvmRes (esRememberStateHooks valueText) 500 EditableSliderKt_rememberEditableSliderState_prog
        (initComposeState
          [(0, .ext (.user .labelAndValueTextFn)),
           (1, .ext (.user .valueTextFn)),
           (2, .ext (.user .textToValueFn)),
           (3, .ext (.user (.sessionValue persisted))),
           (4, .ext (.user .onSessionValueChangeFn)),
           (5, .ext (.user (.closedIntRange lo hi))),
           (6, finVal),
           (7, .ext (.user (.kSerializer serTag))),
           (8, .ext .composer),
           (9, .i32 0)]
          (controlsLambdaInitHeap)) =
        some (.heapRef expectedAddr, endSt) ∧
      endSt.jvmHeap = expectedJh ∧
      (Compose.readMutableState endSt.heap.composer 0).map Prod.fst = some (.boxedBool true) ∧
      (Compose.readMutableState endSt.heap.composer 1).map Prod.fst = some (.heapRef expectedAddr) ∧
      endSt.heap.user.launchedEffects = [(persisted.sessionId, 1)] := by
  let finVal : ControlsVal :=
    if hasOnFinished then .ext (.user .onValueChangeFinishedFn) else .null
  let initText := valueText persisted.value
  let expectedJh := (allocEditableSliderState {} lo hi initText initText
    persisted persisted.sessionId hasOnFinished 0).2
  let st0 := Jvm.initJvmState
    [(0, .ext (.user .labelAndValueTextFn)),
     (1, .ext (.user .valueTextFn)),
     (2, .ext (.user .textToValueFn)),
     (3, .ext (.user (.sessionValue persisted))),
     (4, .ext (.user .onSessionValueChangeFn)),
     (5, .ext (.user (.closedIntRange lo hi))),
     (6, finVal),
     (7, .ext (.user (.kSerializer serTag))),
     (8, .ext .composer),
     (9, .i32 0)]
    (.i32 0) (controlsLambdaInitHeap) {}
  have hProj :
      (Jvm.runJvmResFast (esRememberStateHooks valueText) 500
          EditableSliderKt_rememberEditableSliderState_prog 0
          EditableSliderKt_rememberEditableSliderState_prog st0).map
        (fun p => (p.1, p.2.jvmHeap,
          (Compose.readMutableState p.2.heap.composer 0).map Prod.fst,
          (Compose.readMutableState p.2.heap.composer 1).map Prod.fst,
          p.2.heap.user.launchedEffects)) =
      some (.heapRef 0, expectedJh,
        some (.boxedBool true), some (.heapRef 0), [(persisted.sessionId, 1)]) := by
    cases hasOnFinished <;> rfl
  cases hr : Jvm.runJvmResFast (esRememberStateHooks valueText) 500
      EditableSliderKt_rememberEditableSliderState_prog 0
      EditableSliderKt_rememberEditableSliderState_prog st0 with
  | none => simp [hr] at hProj
  | some p =>
    rcases p with ⟨r, endSt⟩
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
    rcases hProj with ⟨rfl, hJh, hC0, hC1, hLe⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hJh, hC0, hC1, hLe⟩

end UiMobile.KotlinJvmVerification

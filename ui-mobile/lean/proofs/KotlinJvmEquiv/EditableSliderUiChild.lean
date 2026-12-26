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
import proofs.KotlinJvmEquiv.EditableSliderUiPrefix

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.ControlsUiModel
open UiMobile.ControlsJvmSemantics
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-! ### Child `labelSlot` (`EditableSlider$lambda$3`) & `sliderOverlay` Lemmas inside `EditableSlider_1_prog` -/

private def esChildLam3HeapAt86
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
     .heapRef 0, .ext (.user (.methodRefOnSliderValueChange 0)), lam2,
     .heapRef 0, .ext (.user (.methodRefOnTextFieldFocusChanged 0))]
  { composer :=
      { inserting := true
        groups :=
          [{ path := [(0, grpKey)], key := grpKey, slots := slots, reads := [1] },
           { path := [(0, mvKey), (0, grpKey)], key := mvKey,
             dataKey? := some (.ext (.user (.uuid persisted.sessionId))), slots := [] },
           { path := [(1, lblKey), (0, grpKey)], key := lblKey, slots := [] }]
        groupStack := [{ path := [(0, grpKey)], key := grpKey, kind := .restart,
                         cursor := 35, nextChildOrdinal := 2, savedCursor := 0,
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

private def esChildLam3HeapAt187
    (labelText serTag bijTag colTag inTransTag initText : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) : ControlsHeap :=
  let grpKey : Int32 := 543764775
  let mvKey : Int32 := -2083725759
  let lblKey : Int32 := 1964201448
  let lam2 : ControlsVal := .ext (.composableLambda 245056310 esLabelSlotSig 2 2)
  let lam3 : ControlsVal := .ext (.lambda esKeyboardActionSig 3 1)
  let lam4 : ControlsVal := .ext (.composableLambda 2641059833 esTextFieldLabelSig 4 3)
  let lam5 : ControlsVal := .ext (.composableLambda 3481600283 esTextFieldPlaceholderSig 5 2)
  let slots :=
    es1BaseSlots labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps ++
    es1RemAddedSlots initText persisted ++
    [.ext (.user (.focusRequester 1)), .ext (.user (.focusRequester 2)),
     .heapRef 0, .ext (.user (.methodRefOnSliderValueChange 0)), lam2,
     .heapRef 0, .ext (.user (.methodRefOnTextFieldFocusChanged 0)),
     lam3, lam4, lam5]
  { composer :=
      { inserting := true
        groups :=
          [{ path := [(0, grpKey)], key := grpKey, slots := slots, reads := [1] },
           { path := [(0, mvKey), (0, grpKey)], key := mvKey,
             dataKey? := some (.ext (.user (.uuid persisted.sessionId))), slots := [] },
           { path := [(1, lblKey), (0, grpKey)], key := lblKey, slots := [] }]
        groupStack := [{ path := [(0, grpKey)], key := grpKey, kind := .restart,
                         cursor := 38, nextChildOrdinal := 2, savedCursor := 0,
                         savedNextChildOrdinal := 0, lastReadIdx? := none,
                         inDefaults := false, skipped := false, prevInserting := true }]
        topChildOrdinal := 1
        stateCells := [(1, .heapRef 0), (0, .boxedBool true)]
        nextStateId := 2 }
    lambdas :=
      [(5, (esTextFieldPlaceholderSig, [.heapRef 0])),
       (4, (esTextFieldLabelSig, [.str labelText])),
       (3, (esKeyboardActionSig, [.ext (.user (.focusRequester 1))])),
       (2, (esLabelSlotSig,
          [.heapRef 0, .ext (.user (.focusRequester 2)), .null, .null, .null,
           .ext (.user (.inputTransformation inTransTag)),
           .ext (.user (.focusRequester 1)), .str labelText])),
       (1, (esSessionValueForwardSig, [.ext (.user .onSessionValueChangeFn)])),
       (0, (esSingletonLam264Sig, []))]
    nextLambdaId := 6
    user := { nextFocusRequesterId := 3, launchedEffects := [(persisted.sessionId, 1)] } }

private def esChildLam3LocsAt86Base
    (inTransTag labelText initText : String) (k : Nat) : ControlsVal :=
  match k with
  | 0 => .heapRef 0
  | 1 => .ext (.user (.focusRequester 2))
  | 2 | 3 | 4 => .null
  | 5 => .ext (.user (.inputTransformation inTransTag))
  | 6 => .ext (.user (.focusRequester 1))
  | 7 => .str labelText
  | 8 => .ext .composer
  | 9 => .i32 0
  | 10 => .ext (.user (.textFieldState initText))
  | 11 => .ext (.modifier
      [.fillMaxWidth none,
       .custom "focusRequester" ["2"],
       .custom "onFocusChanged" ["onTextFieldFocusChanged"]])
  | _ => .i32 0

private def esChildLam3LocsAt86
    (rest : Nat → ControlsVal) (inTransTag labelText initText : String) : Nat → ControlsVal :=
  controlsPrefixLocals 12 (esChildLam3LocsAt86Base inTransTag labelText initText) rest

private def esChildLam3StackAt187 (inTransTag initText : String) (isErr : Bool) : List ControlsVal :=
  [.i32 33063740, .i32 0, .i32 114819072, .i32 14155776, .ext .composer,
   .null, .null, .null, .null, .null, .null,
   .ext (.user .textFieldLineLimitsSingleLine),
   .ext (.lambda esKeyboardActionSig 3 1),
   .ext (.user (.keyboardOptions "Done")),
   .null,
   .ext (.user (.inputTransformation inTransTag)),
   .i32 (if isErr then 1 else 0),
   .null, .null, .null, .null, .null,
   .ext (.composableLambda 3481600283 esTextFieldPlaceholderSig 5 2),
   .ext (.composableLambda 2641059833 esTextFieldLabelSig 4 3),
   .null, .null, .i32 0, .i32 0,
   .ext (.modifier
     [.fillMaxWidth none,
      .custom "focusRequester" ["2"],
      .custom "onFocusChanged" ["onTextFieldFocusChanged"]]),
   .ext (.user (.textFieldState initText))]

private theorem esChild_drop86 :
    EditableSliderKt_EditableSlider_lambda_3_prog.drop 86 =
    .invokeinterface editableSliderStateInterface "isError" "()Z" ::
    EditableSliderKt_EditableSlider_lambda_3_prog.drop 87 := rfl

private theorem esChild_drop187 :
    EditableSliderKt_EditableSlider_lambda_3_prog.drop 187 =
    .invokestatic "androidx/compose/material3/TextFieldKt" "TextField" esTextFieldDesc ::
    EditableSliderKt_EditableSlider_lambda_3_prog.drop 188 := rfl

private theorem esChild_0_to_86
    (textToValue : String → Option Int)
    (labelText serTag bijTag colTag inTransTag initText : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) :
    let jh := (allocEditableSliderState {} lo hi initText initText persisted persisted.sessionId hasOnFinished 0).2
    let hp814 := es1HeapAt814 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
    let st0 := Jvm.initJvmState
      [(0, .heapRef 0), (1, .ext (.user (.focusRequester 2))),
       (2, .null), (3, .null), (4, .null),
       (5, .ext (.user (.inputTransformation inTransTag))),
       (6, .ext (.user (.focusRequester 1))),
       (7, .str labelText), (8, .ext .composer), (9, .i32 0)]
      (.i32 0) { hp814 with frameStack := [], rootNodes := [] } jh
    ∃ locs1,
      stepControlsUntil (esLabelSlotHooks textToValue) 86 400 EditableSliderKt_EditableSlider_lambda_3_prog 0
        EditableSliderKt_EditableSlider_lambda_3_prog st0 =
      some (325, EditableSliderKt_EditableSlider_lambda_3_prog.drop 86,
        ⟨86, [.heapRef 0], locs1, jh,
          esChildLam3HeapAt86 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩) ∧
      locs1 = esChildLam3LocsAt86 locs1 inTransTag labelText initText := by
  dsimp only
  let jh := (allocEditableSliderState {} lo hi initText initText persisted persisted.sessionId hasOnFinished 0).2
  let hp814 := es1HeapAt814 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
  let st0 := Jvm.initJvmState
    [(0, .heapRef 0), (1, .ext (.user (.focusRequester 2))),
     (2, .null), (3, .null), (4, .null),
     (5, .ext (.user (.inputTransformation inTransTag))),
     (6, .ext (.user (.focusRequester 1))),
     (7, .str labelText), (8, .ext .composer), (9, .i32 0)]
    (.i32 0) { hp814 with frameStack := [], rootNodes := [] } jh
  have hProj :
      (stepControlsUntil (esLabelSlotHooks textToValue) 86 400 EditableSliderKt_EditableSlider_lambda_3_prog 0
          EditableSliderKt_EditableSlider_lambda_3_prog st0).map
        (fun p => (p.1, p.2.1, p.2.2.pc, p.2.2.stack, p.2.2.jvmHeap, p.2.2.heap,
          (List.range 12).map p.2.2.locals)) =
      some (325, EditableSliderKt_EditableSlider_lambda_3_prog.drop 86,
        86, [.heapRef 0], jh,
        esChildLam3HeapAt86 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps,
        (List.range 12).map (esChildLam3LocsAt86Base inTransTag labelText initText)) := by
    cases enabled <;> cases hasOnFinished <;> rfl
  cases hs : stepControlsUntil (esLabelSlotHooks textToValue) 86 400 EditableSliderKt_EditableSlider_lambda_3_prog 0
      EditableSliderKt_EditableSlider_lambda_3_prog st0 with
  | none => simp [hs] at hProj
  | some p =>
    rcases p with ⟨rem, ins, st⟩
    cases st with
    | mk pc stk locs jh' hp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
      rcases hProj with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hLocs⟩
      exact ⟨locs, rfl, eq_controlsPrefixLocals_of_map_range 12 locs _ hLocs⟩

private theorem esChild_87_to_187
    (textToValue : String → Option Int) (rest : Nat → ControlsVal)
    (labelText serTag bijTag colTag inTransTag initText : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished isErr : Bool) (steps : UInt32)
    (jh : Jvm.JvmHeap ControlsExt) (hStatics : jh.statics = []) :
    ∃ locs2,
      stepControlsUntil (esLabelSlotHooks textToValue) 187 324 EditableSliderKt_EditableSlider_lambda_3_prog 87
        (EditableSliderKt_EditableSlider_lambda_3_prog.drop 87)
        ⟨87, [.i32 (if isErr then 1 else 0)],
          esChildLam3LocsAt86 rest inTransTag labelText initText,
          jh,
          esChildLam3HeapAt86 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩ =
      some (225, EditableSliderKt_EditableSlider_lambda_3_prog.drop 187,
        ⟨187, esChildLam3StackAt187 inTransTag initText isErr, locs2, jh,
          esChildLam3HeapAt187 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩) := by
  cases jh with
  | mk objs stats =>
    simp only at hStatics
    subst hStatics
    have hProj :
        (stepControlsUntil (esLabelSlotHooks textToValue) 187 324 EditableSliderKt_EditableSlider_lambda_3_prog 87
            (EditableSliderKt_EditableSlider_lambda_3_prog.drop 87)
            ⟨87, [.i32 (if isErr then 1 else 0)],
              esChildLam3LocsAt86 rest inTransTag labelText initText,
              ⟨objs, []⟩,
              esChildLam3HeapAt86 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩).map
          (fun p => (p.1, p.2.1, p.2.2.pc, p.2.2.stack, p.2.2.jvmHeap, p.2.2.heap)) =
        some (225, EditableSliderKt_EditableSlider_lambda_3_prog.drop 187,
          187, esChildLam3StackAt187 inTransTag initText isErr, ⟨objs, []⟩,
          esChildLam3HeapAt187 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps) := by
      cases enabled <;> cases hasOnFinished <;> rfl
    cases hs : stepControlsUntil (esLabelSlotHooks textToValue) 187 324 EditableSliderKt_EditableSlider_lambda_3_prog 87
        (EditableSliderKt_EditableSlider_lambda_3_prog.drop 87)
        ⟨87, [.i32 (if isErr then 1 else 0)],
          esChildLam3LocsAt86 rest inTransTag labelText initText,
          ⟨objs, []⟩,
          esChildLam3HeapAt86 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩ with
    | none => simp [hs] at hProj
    | some p =>
      rcases p with ⟨rem, ins, st⟩
      cases st with
      | mk pc stk locs jh' hp =>
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
        rcases hProj with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨locs, rfl⟩

private theorem esChild_lblLam
    (textToValue : String → Option Int)
    (labelText serTag bijTag colTag inTransTag initText : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32)
    (jh : Jvm.JvmHeap ControlsExt) (hStatics : jh.statics = []) :
    let hp187 := esChildLam3HeapAt187 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
    runControlsChildLambda (esLabelSlotDisp textToValue)
      (.ext (.composableLambda 2641059833 esTextFieldLabelSig 4 3))
      [.ext (.user .textFieldLabelScope), .ext .composer, .i32 0] jh hp187 =
    some ([.text labelText []], jh, hp187) := by
  cases jh with
  | mk objs stats =>
    simp only at hStatics
    subst hStatics
    cases enabled <;> cases hasOnFinished <;> rfl

private theorem esChild_phLam
    (textToValue : String → Option Int)
    (labelText serTag bijTag colTag inTransTag initText : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32) :
    let jh := (allocEditableSliderState {} lo hi initText initText persisted persisted.sessionId hasOnFinished 0).2
    let hp187 := esChildLam3HeapAt187 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
    runControlsChildLambda (esLabelSlotDisp textToValue)
      (.ext (.composableLambda 3481600283 esTextFieldPlaceholderSig 5 2))
      [.ext .composer, .i32 0] jh hp187 =
    some ([.text initText []], jh, hp187) := by
  cases enabled <;> cases hasOnFinished <;> rfl

private theorem esChild_188_to_end
    (textToValue : String → Option Int) (locs2 : Nat → ControlsVal)
    (labelText serTag bijTag colTag inTransTag initText : String)
    (lo hi : Int) (persisted : SessionValueModel Int)
    (enabled hasOnFinished : Bool) (steps : UInt32)
    (tfNode : UiNode) (jh : Jvm.JvmHeap ControlsExt) (hStatics : jh.statics = []) :
    let hp187 := esChildLam3HeapAt187 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
    (Jvm.runJvmResFast (esLabelSlotHooks textToValue) 224
        EditableSliderKt_EditableSlider_lambda_3_prog 188
        (EditableSliderKt_EditableSlider_lambda_3_prog.drop 188)
        ⟨188, [], locs2, jh, emitNode hp187 tfNode⟩).map
      (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.composer, p.2.heap.lambdas,
        p.2.heap.nextLambdaId, p.2.heap.nextInteractionSourceId, p.2.heap.user, p.2.jvmHeap)) =
    some (.ext .unitObj, [tfNode], hp187.composer, hp187.lambdas,
      hp187.nextLambdaId, hp187.nextInteractionSourceId, hp187.user, jh) := by
  cases jh with
  | mk objs stats =>
    simp only at hStatics
    subst hStatics
    cases enabled <;> cases hasOnFinished <;> rfl

private theorem runControlsChildLambda_of_getLambda_invoke_es
    (disp : ControlsDispatch) (key : UInt32) (target : String) (capId arity : Nat)
    (caps extraArgs : List ControlsVal) (jh jh' : Jvm.JvmHeap ControlsExt) (hp childHp' : ControlsHeap)
    (hAr : (arity != extraArgs.length) = false)
    (hGet : getLambda? hp capId = some (target, caps))
    (hInv : disp.invokeComposable target caps extraArgs jh { hp with frameStack := [], rootNodes := [] } =
      some (jh', childHp')) :
    runControlsChildLambda disp (.ext (.composableLambda key target capId arity)) extraArgs jh hp =
      some (childHp'.rootNodes, jh',
        { hp with
          composer := childHp'.composer
          lambdas := childHp'.lambdas
          nextLambdaId := childHp'.nextLambdaId
          nextInteractionSourceId := childHp'.nextInteractionSourceId
          user := childHp'.user }) := by
  unfold runControlsChildLambda
  simp only [hAr, Bool.false_eq_true, ↓reduceIte, hGet, beq_self_eq_true, hInv]

private theorem esExplicitDisp_invoke_labelSlot_of_eq
    (textToValue : String → Option Int) (valueText : Int → String) (labelAndValueText : Int → String)
    (st tfFr pre suf sup inT slFr lbl comp chg : ControlsVal)
    (jh : Jvm.JvmHeap ControlsExt) (hp : ControlsHeap)
    (ret : ControlsVal) (endSt : ControlsState)
    (hRun : Jvm.runJvmResFast (esLabelSlotHooks textToValue) 400
      EditableSliderKt_EditableSlider_lambda_3_prog 0
      EditableSliderKt_EditableSlider_lambda_3_prog
      (Jvm.initJvmState
        [(0, st), (1, tfFr), (2, pre), (3, suf), (4, sup), (5, inT),
         (6, slFr), (7, lbl), (8, comp), (9, chg)]
        (.i32 0) hp jh) = some (ret, endSt)) :
    (esExplicitDisp textToValue valueText labelAndValueText).invokeComposable esLabelSlotSig
      [st, tfFr, pre, suf, sup, inT, slFr, lbl] [comp, chg] jh hp =
    some (endSt.jvmHeap, endSt.heap) := by
  unfold esExplicitDisp
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [hRun]

private theorem esExplicitDisp_invoke_overlay_of_eq
    (textToValue : String → Option Int) (valueText : Int → String) (labelAndValueText : Int → String)
    (comp chg : ControlsVal) (jh : Jvm.JvmHeap ControlsExt) (hp : ControlsHeap)
    (ret : ControlsVal) (endSt : ControlsState)
    (hRun : Jvm.runJvmResFast (esBaseHooks) 60
      ComposableSingletons_EditableSliderKt__get_lambda_264578020__lambda_0_prog 0
      ComposableSingletons_EditableSliderKt__get_lambda_264578020__lambda_0_prog
      (Jvm.initJvmState [(0, comp), (1, chg)] (.i32 0) hp jh) = some (ret, endSt)) :
    (esExplicitDisp textToValue valueText labelAndValueText).invokeComposable esSingletonLam264Sig
      [] [comp, chg] jh hp =
    some (endSt.jvmHeap, endSt.heap) := by
  unfold esExplicitDisp
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [hRun]

theorem es1_childLabelSlot_and_overlay_run
    (textToValue : String → Option Int) (valueText : Int → String) (labelAndValueText : Int → String)
    (lo hi : Int) (hLoHi : lo ≤ hi)
    (labelText serTag bijTag colTag inTransTag : String)
    (persisted : SessionValueModel Int) (enabled hasOnFinished : Bool) (steps : UInt32) :
    let initText := valueText persisted.value
    let jh := (allocEditableSliderState {} lo hi initText initText persisted persisted.sessionId hasOnFinished 0).2
    let hp814 := es1HeapAt814 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
    let hpAfter := esChildLam3HeapAt187 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
    let m := mkEsModel textToValue lo hi initText initText persisted true 1 hasOnFinished
    let tfNodes :=
      editableSliderTextFieldUi initText labelText initText m.isError inTransTag
        "onTextFieldFocusChanged" esKeyboardActionSig 2 [] [] []
    runControlsChildLambda (esExplicitDisp textToValue valueText labelAndValueText)
      (.ext (.composableLambda 245056310 esLabelSlotSig 2 2))
      [.ext .composer, .i32 0] jh hp814 =
    some (tfNodes, jh, hpAfter) ∧
    runControlsChildLambda (esExplicitDisp textToValue valueText labelAndValueText)
      (.ext (.composableLambda 264578020 esSingletonLam264Sig 0 2))
      [.ext .composer, .i32 0] jh hpAfter =
    some ([], jh, hpAfter) := by
  dsimp only
  let initText := valueText persisted.value
  let jh := (allocEditableSliderState {} lo hi initText initText persisted persisted.sessionId hasOnFinished 0).2
  let hp814 := es1HeapAt814 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
  let hp86 := esChildLam3HeapAt86 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
  let hp187 := esChildLam3HeapAt187 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
  let m := mkEsModel textToValue lo hi initText initText persisted true 1 hasOnFinished
  let st0 := Jvm.initJvmState
    [(0, .heapRef 0), (1, .ext (.user (.focusRequester 2))),
     (2, .null), (3, .null), (4, .null),
     (5, .ext (.user (.inputTransformation inTransTag))),
     (6, .ext (.user (.focusRequester 1))),
     (7, .str labelText), (8, .ext .composer), (9, .i32 0)]
    (.i32 0) { hp814 with frameStack := [], rootNodes := [] } jh
  have hStatics : jh.statics = [] := rfl
  rcases esChild_0_to_86 textToValue labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps with
    ⟨locs1, hs1, hLocs1⟩
  have hIsErr := es_isError_fast textToValue lo hi hLoHi initText initText
    persisted persisted.sessionId hasOnFinished 0 hp86
  have hDispErr : (esLabelSlotDisp textToValue).runStateIsError [.heapRef 0] jh hp86 =
      some (some (.i32 (if m.isError then 1 else 0)), jh, hp86) := by
    unfold esLabelSlotDisp evalLiftedStatic
    dsimp only [argsToLocalSlots, argsToLocalSlots.go]
    rw [hIsErr]
  have hStep86 :
      Jvm.stepInvokeInterfaceGeneric (esLabelSlotHooks textToValue)
        ⟨86, [.heapRef 0], locs1, jh, hp86⟩
        editableSliderStateInterface "isError" "()Z" =
      Sum.inl (some ⟨87, [.i32 (if m.isError then 1 else 0)], locs1, jh, hp86⟩) :=
    mkControlsHooks_stepInvokeInterface_isError (esLabelSlotDisp textToValue) hDispErr
  rcases esChild_87_to_187 textToValue locs1 labelText serTag bijTag colTag inTransTag initText
    lo hi persisted enabled hasOnFinished m.isError steps jh hStatics with ⟨locs2, hs2⟩
  have hLblLam := esChild_lblLam textToValue labelText serTag bijTag colTag inTransTag initText
    lo hi persisted enabled hasOnFinished steps jh hStatics
  have hPhLam := esChild_phLam textToValue labelText serTag bijTag colTag inTransTag initText
    lo hi persisted enabled hasOnFinished steps
  let tfNode : UiNode :=
    UiNode.custom "TextField"
      [ ("text", initText),
        ("isError", if m.isError then "true" else "false"),
        ("imeAction", "Done"),
        ("inputTransformation", inTransTag),
        ("onKeyboardAction", esKeyboardActionSig),
        ("lineLimits", "SingleLine") ]
      [ .fillMaxWidth none,
        .custom "focusRequester" ["2"],
        .custom "onFocusChanged" ["onTextFieldFocusChanged"] ]
      [ UiNode.custom "Label" [] [] [.text labelText []],
        UiNode.custom "Placeholder" [] [] [.text initText []],
        UiNode.custom "Prefix" [] [] [],
        UiNode.custom "Suffix" [] [] [],
        UiNode.custom "SupportingText" [] [] [] ]
  have hStep187 :
      Jvm.stepInvokeStaticGeneric (esLabelSlotHooks textToValue)
        ⟨187, esChildLam3StackAt187 inTransTag initText m.isError, locs2, jh, hp187⟩
        "androidx/compose/material3/TextFieldKt" "TextField" esTextFieldDesc =
      Sum.inl (some ⟨188, [], locs2, jh, emitNode hp187 tfNode⟩) :=
    mkControlsHooks_stepInvokeStatic_textField (esLabelSlotDisp textToValue)
      rfl (by cases m.isError <;> rfl) rfl hLblLam hPhLam rfl rfl rfl
  have hTail := esChild_188_to_end textToValue locs2 labelText serTag bijTag colTag inTransTag initText
    lo hi persisted enabled hasOnFinished steps tfNode jh hStatics
  have hRunMap :
      (Jvm.runJvmResFast (esLabelSlotHooks textToValue) 400
          EditableSliderKt_EditableSlider_lambda_3_prog 0
          EditableSliderKt_EditableSlider_lambda_3_prog st0).map
        (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.composer, p.2.heap.lambdas,
          p.2.heap.nextLambdaId, p.2.heap.nextInteractionSourceId, p.2.heap.user, p.2.jvmHeap)) =
      some (.ext .unitObj, [tfNode], hp187.composer, hp187.lambdas,
        hp187.nextLambdaId, hp187.nextInteractionSourceId, hp187.user, jh) := by
    rw [runJvmResFast_of_stepControlsUntil (esLabelSlotHooks textToValue) 86 400 _ 0 _ _ _ _ _ hs1]
    rw [esChild_drop86]
    have h325 : (324 : Nat) + 1 = 325 := rfl
    have h87 : (86 : Nat) + 1 = 87 := rfl
    rw [← h325, ← h87]
    rw [Jvm.runJvmResFast_invokeinterface_step (esLabelSlotHooks textToValue) hStep86]
    rw [hLocs1]
    rw [runJvmResFast_of_stepControlsUntil (esLabelSlotHooks textToValue) 187 324 _ 87 _ _ _ _ _ hs2]
    rw [esChild_drop187]
    have h225 : (224 : Nat) + 1 = 225 := rfl
    have h188 : (187 : Nat) + 1 = 188 := rfl
    rw [← h225, ← h188]
    rw [Jvm.runJvmResFast_invokestatic_step (esLabelSlotHooks textToValue) hStep187]
    exact hTail
  constructor
  · cases hRun : Jvm.runJvmResFast (esLabelSlotHooks textToValue) 400
        EditableSliderKt_EditableSlider_lambda_3_prog 0
        EditableSliderKt_EditableSlider_lambda_3_prog st0 with
    | none => simp [hRun] at hRunMap
    | some p =>
      rcases p with ⟨r, endSt⟩
      simp only [hRun, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hRunMap
      rcases hRunMap with ⟨rfl, hNodes, hComp, hLams, hNextL, hNextIS, hUsr, hJh⟩
      have hGet2 : getLambda? hp814 2 = some (esLabelSlotSig,
          [.heapRef 0, .ext (.user (.focusRequester 2)), .null, .null, .null,
           .ext (.user (.inputTransformation inTransTag)),
           .ext (.user (.focusRequester 1)), .str labelText]) := rfl
      have hInv2 := esExplicitDisp_invoke_labelSlot_of_eq textToValue valueText labelAndValueText
        (.heapRef 0) (.ext (.user (.focusRequester 2))) .null .null .null
        (.ext (.user (.inputTransformation inTransTag)))
        (.ext (.user (.focusRequester 1))) (.str labelText)
        (.ext .composer) (.i32 0) jh { hp814 with frameStack := [], rootNodes := [] }
        (.ext .unitObj) endSt hRun
      have hRes := runControlsChildLambda_of_getLambda_invoke_es
        (esExplicitDisp textToValue valueText labelAndValueText) 245056310 esLabelSlotSig 2 2
        [.heapRef 0, .ext (.user (.focusRequester 2)), .null, .null, .null,
         .ext (.user (.inputTransformation inTransTag)),
         .ext (.user (.focusRequester 1)), .str labelText]
        [.ext .composer, .i32 0] jh endSt.jvmHeap hp814 endSt.heap rfl hGet2 hInv2
      rw [hNodes, hComp, hLams, hNextL, hNextIS, hUsr, hJh] at hRes
      exact hRes
  · have hOvProj :
        (Jvm.runJvmResFast (esBaseHooks) 60
          ComposableSingletons_EditableSliderKt__get_lambda_264578020__lambda_0_prog 0
          ComposableSingletons_EditableSliderKt__get_lambda_264578020__lambda_0_prog
          (Jvm.initJvmState [(0, .ext .composer), (1, .i32 0)] (.i32 0)
            { hp187 with frameStack := [], rootNodes := [] } jh)).map
          (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.composer, p.2.heap.lambdas,
            p.2.heap.nextLambdaId, p.2.heap.nextInteractionSourceId, p.2.heap.user, p.2.jvmHeap)) =
        some (.ext .unitObj, [], hp187.composer, hp187.lambdas,
          hp187.nextLambdaId, hp187.nextInteractionSourceId, hp187.user, jh) := by
      cases enabled <;> cases hasOnFinished <;> rfl
    cases hOv : Jvm.runJvmResFast (esBaseHooks) 60
        ComposableSingletons_EditableSliderKt__get_lambda_264578020__lambda_0_prog 0
        ComposableSingletons_EditableSliderKt__get_lambda_264578020__lambda_0_prog
        (Jvm.initJvmState [(0, .ext .composer), (1, .i32 0)] (.i32 0)
          { hp187 with frameStack := [], rootNodes := [] } jh) with
    | none => simp only [hOv, Option.map_none, reduceCtorEq] at hOvProj
    | some p =>
      rcases p with ⟨r, endSt⟩
      simp only [hOv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hOvProj
      rcases hOvProj with ⟨rfl, hNodes, hComp, hLams, hNextL, hNextIS, hUsr, hJh⟩
      have hGet0 : getLambda? hp187 0 = some (esSingletonLam264Sig, []) := rfl
      have hInv0 := esExplicitDisp_invoke_overlay_of_eq textToValue valueText labelAndValueText
        (.ext .composer) (.i32 0) jh { hp187 with frameStack := [], rootNodes := [] }
        (.ext .unitObj) endSt hOv
      have hRes := runControlsChildLambda_of_getLambda_invoke_es
        (esExplicitDisp textToValue valueText labelAndValueText) 264578020 esSingletonLam264Sig 0 2
        [] [.ext .composer, .i32 0] jh endSt.jvmHeap hp187 endSt.heap rfl hGet0 hInv0
      rw [hNodes, hComp, hLams, hNextL, hNextIS, hUsr, hJh] at hRes
      exact hRes

end UiMobile.KotlinJvmVerification

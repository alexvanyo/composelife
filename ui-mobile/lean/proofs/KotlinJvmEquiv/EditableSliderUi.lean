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
import proofs.KotlinJvmEquiv.EditableSliderUiChild

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.ControlsUiModel
open UiMobile.ControlsJvmSemantics
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

private theorem esExplicit_fast
    (textToValue : String → Option Int) (valueText : Int → String) (labelAndValueText : Int → String)
    (lo hi : Int) (hLoHi : lo ≤ hi)
    (labelText serTag bijTag colTag inTransTag : String)
    (persisted : SessionValueModel Int) (enabled hasOnFinished : Bool) (steps : UInt32) :
    let initText := valueText persisted.value
    let m := mkEsModel textToValue lo hi initText initText persisted true 1 hasOnFinished
    ∃ endSt,
      Jvm.runJvmResFast (esExplicitHooks textToValue valueText labelAndValueText) 1000
        EditableSliderKt_EditableSlider_1_prog 0 EditableSliderKt_EditableSlider_1_prog
        (esExplicitInitState labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        editableSliderUi (labelAndValueText m.currentValue) (toString m.currentValue)
          (formatIntRange lo hi) "onSliderValueChange" [] 1 enabled steps hasOnFinished colTag
          (editableSliderTextFieldUi initText labelText initText m.isError inTransTag
            "onTextFieldFocusChanged" esKeyboardActionSig 2 [] [] [])
          [] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  dsimp only
  let initText := valueText persisted.value
  let jh := (allocEditableSliderState {} lo hi initText initText persisted persisted.sessionId hasOnFinished 0).2
  let m := mkEsModel textToValue lo hi initText initText persisted true 1 hasOnFinished
  let hooks := esExplicitHooks textToValue valueText labelAndValueText
  let disp := esExplicitDisp textToValue valueText labelAndValueText
  have hStatics : jh.statics = [] := rfl
  -- Phase 1: PC 0 -> 602
  rcases es1_0_to_602 textToValue valueText labelAndValueText
    labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps with ⟨rest0, hP1⟩
  -- Step PC 602: rememberEditableSliderState
  have hRemDisp := es1_remember_run valueText labelText serTag bijTag colTag inTransTag
    lo hi persisted enabled hasOnFinished steps
  have hPop10 : popArgs 10 ((es1RemArgs lo hi persisted serTag hasOnFinished).reverse ++ []) =
      some (es1RemArgs lo hi persisted serTag hasOnFinished, []) := by
    cases hasOnFinished <;> rfl
  have hStep602 :
      Jvm.stepInvokeStaticGeneric hooks
        ⟨602, (es1RemArgs lo hi persisted serTag hasOnFinished).reverse,
          es1LocsAt602 rest0 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
          {},
          es1HeapAt602 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps⟩
        editableSliderKtClass "rememberEditableSliderState" esRememberStateDesc =
      Sum.inl (some ⟨603, [.heapRef 0],
        es1LocsAt602 rest0 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
        jh,
        es1HeapAfterRem labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩) := by
    have h := mkControlsHooks_stepInvokeStatic_rememberEditableSliderState disp
      (pc := 602)
      (locs := es1LocsAt602 rest0 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps)
      (jh := {})
      (hp := es1HeapAt602 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps)
      (desc := esRememberStateDesc) hPop10 hRemDisp
    simp only [List.append_nil] at h
    exact h
  -- Phase 2: PC 603 -> 685
  rcases es1_603_to_685 textToValue valueText labelAndValueText rest0
    labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
    jh hStatics with ⟨rest1, hP2⟩
  -- Step PC 685: getSliderLabel
  have hLblDisp := es1_getSliderLabel_run textToValue labelAndValueText lo hi hLoHi
    labelText serTag bijTag colTag inTransTag initText persisted enabled hasOnFinished steps
  have hStep685 :
      Jvm.stepInvokeInterfaceGeneric hooks
        ⟨685, [.i32 0, .ext .composer, .heapRef 0],
          es1LocsAt685 rest1 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
          jh,
          es1HeapAt685 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩
        editableSliderStateInterface "getSliderLabel" "(Landroidx/compose/runtime/Composer;I)Ljava/lang/String;" =
      Sum.inl (some ⟨686, [.str (labelAndValueText m.currentValue)],
        es1LocsAt685 rest1 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
        jh,
        es1HeapAfterLabel labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩) :=
    mkControlsHooks_stepInvokeInterface_getSliderLabel disp hLblDisp
  -- Phase 2b: PC 686 -> 687 (single `aload 25`)
  let hpAfterLbl := es1HeapAfterLabel labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps
  have hP2b :
      stepControlsUntil hooks 687 455 EditableSliderKt_EditableSlider_1_prog 686
        (EditableSliderKt_EditableSlider_1_prog.drop 686)
        ⟨686, [.str (labelAndValueText m.currentValue)],
          es1LocsAt685 rest1 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
          jh, hpAfterLbl⟩ =
      some (454, EditableSliderKt_EditableSlider_1_prog.drop 687,
        ⟨687, [.heapRef 0, .str (labelAndValueText m.currentValue)],
          es1LocsAt685 rest1 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
          jh, hpAfterLbl⟩) := rfl
  -- Step PC 687: getCurrentValue
  have hCurFast := es_getCurrentValue_fast textToValue lo hi hLoHi initText initText
    persisted persisted.sessionId hasOnFinished 0 hpAfterLbl
  have hCurDisp : disp.runStateGetCurrent [.heapRef 0] jh hpAfterLbl =
      some (some (.ext (.user (.sliderVal m.currentValue))), jh, hpAfterLbl) := by
    unfold disp esExplicitDisp evalLiftedStatic
    dsimp only [argsToLocalSlots, argsToLocalSlots.go]
    rw [hCurFast]
  have hStep687 :
      Jvm.stepInvokeInterfaceGeneric hooks
        ⟨687, [.heapRef 0, .str (labelAndValueText m.currentValue)],
          es1LocsAt685 rest1 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
          jh, hpAfterLbl⟩
        editableSliderStateInterface "getCurrentValue" "()Ljava/lang/Comparable;" =
      Sum.inl (some ⟨688, [.ext (.user (.sliderVal m.currentValue)), .str (labelAndValueText m.currentValue)],
        es1LocsAt685 rest1 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
        jh, hpAfterLbl⟩) :=
    mkControlsHooks_stepInvokeInterface_getCurrentValue disp hCurDisp
  -- Phase 3: PC 688 -> 814
  rcases es1_688_to_814 textToValue valueText labelAndValueText rest1
    labelText serTag bijTag colTag inTransTag initText (labelAndValueText m.currentValue)
    m.currentValue lo hi persisted enabled hasOnFinished steps jh hStatics with ⟨rest2, hP3⟩
  -- Step PC 814: LabeledSlider (executing real lifted labelSlot + overlay)
  rcases es1_childLabelSlot_and_overlay_run textToValue valueText labelAndValueText lo hi hLoHi
    labelText serTag bijTag colTag inTransTag persisted enabled hasOnFinished steps with ⟨hLblSlot, hOvSlot⟩
  let tfNodes :=
    editableSliderTextFieldUi initText labelText initText m.isError inTransTag
      "onTextFieldFocusChanged" esKeyboardActionSig 2 [] [] []
  let lsNode : UiNode :=
    UiNode.custom "LabeledSlider"
      [ ("label", labelAndValueText m.currentValue),
        ("value", toString m.currentValue),
        ("onValueChange", "onSliderValueChange"),
        ("valueRange", formatIntRange lo hi),
        ("enabled", if enabled then "true" else "false"),
        ("steps", Nat.repr steps.toNat),
        ("hasOnFinished", if hasOnFinished then "true" else "false"),
        ("colors", colTag) ]
      [.custom "focusRequester" ["1"], .custom "focusable" ["true"]]
      [ UiNode.custom "LabelSlot" [] [] tfNodes,
        UiNode.custom "SliderOverlay" [] [] [] ]
  have hHasFin : (!(if hasOnFinished then (.ext (.user .onValueChangeFinishedFn) : ControlsVal) else .null).isNull) =
      hasOnFinished := by cases hasOnFinished <;> rfl
  have hStep814 :
      Jvm.stepInvokeStaticGeneric hooks
        ⟨814, es1StackAt814 (labelAndValueText m.currentValue) bijTag colTag m.currentValue lo hi enabled hasOnFinished steps,
          es1LocsAt602 rest2 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
          jh,
          es1HeapAt814 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps⟩
        "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt" "LabeledSlider" esLabeledSliderDesc =
      Sum.inl (some ⟨815, [],
        es1LocsAt602 rest2 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps,
        jh,
        emitNode
          { (es1HeapAt814 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps) with
            composer :=
              { inserting := true
                groups :=
                  [{ path := [(0, 543764775)], key := 543764775,
                     slots :=
                       es1BaseSlots labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps ++
                       es1RemAddedSlots initText persisted ++
                       [.ext (.user (.focusRequester 1)), .ext (.user (.focusRequester 2)),
                        .heapRef 0, .ext (.user (.methodRefOnSliderValueChange 0)),
                        .ext (.composableLambda 245056310 esLabelSlotSig 2 2),
                        .heapRef 0, .ext (.user (.methodRefOnTextFieldFocusChanged 0)),
                        .ext (.lambda esKeyboardActionSig 3 1),
                        .ext (.composableLambda 2641059833 esTextFieldLabelSig 4 3),
                        .ext (.composableLambda 3481600283 esTextFieldPlaceholderSig 5 2)],
                     reads := [1] },
                   { path := [(0, -2083725759), (0, 543764775)], key := -2083725759,
                     dataKey? := some (.ext (.user (.uuid persisted.sessionId))), slots := [] },
                   { path := [(1, 1964201448), (0, 543764775)], key := 1964201448, slots := [] }]
                groupStack := [{ path := [(0, 543764775)], key := 543764775, kind := .restart,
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
            nextLambdaId := 6 }
          lsNode⟩) := by
    dsimp only [es1StackAt814]
    have h := mkControlsHooks_stepInvokeStatic_labeledSlider disp
      (pc := 814) (lbl := labelAndValueText m.currentValue) (colTag := colTag) (bijTag := bijTag)
      (curVal := m.currentValue) (lo := lo) (hi := hi)
      (onValChangeVal := .ext (.user (.methodRefOnSliderValueChange 0)))
      (modVal := .ext (.modifier [.custom "focusRequester" ["1"], .custom "focusable" ["true"]]))
      (enVal := .i32 (if enabled then 1 else 0)) (en := enabled)
      (onFinVal := if hasOnFinished then .ext (.user .onValueChangeFinishedFn) else .null)
      (interVal := .null)
      (steps := steps) (c1 := 76564480) (c2 := 308) (c3 := 512) (rest := [])
      (locs := es1LocsAt602 rest2 labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps)
      (desc := esLabeledSliderDesc)
      rfl (by cases enabled <;> rfl) rfl hLblSlot hOvSlot
    dsimp only at h
    rw [hHasFin] at h
    exact h
  -- Phase 4: PC 815 -> end
  let hp815 :=
    emitNode
      { (es1HeapAt814 labelText serTag bijTag colTag inTransTag initText lo hi persisted enabled hasOnFinished steps) with
        composer :=
          { inserting := true
            groups :=
              [{ path := [(0, 543764775)], key := 543764775,
                 slots :=
                   es1BaseSlots labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps ++
                   es1RemAddedSlots initText persisted ++
                   [.ext (.user (.focusRequester 1)), .ext (.user (.focusRequester 2)),
                    .heapRef 0, .ext (.user (.methodRefOnSliderValueChange 0)),
                    .ext (.composableLambda 245056310 esLabelSlotSig 2 2),
                    .heapRef 0, .ext (.user (.methodRefOnTextFieldFocusChanged 0)),
                    .ext (.lambda esKeyboardActionSig 3 1),
                    .ext (.composableLambda 2641059833 esTextFieldLabelSig 4 3),
                    .ext (.composableLambda 3481600283 esTextFieldPlaceholderSig 5 2)],
                 reads := [1] },
               { path := [(0, -2083725759), (0, 543764775)], key := -2083725759,
                 dataKey? := some (.ext (.user (.uuid persisted.sessionId))), slots := [] },
               { path := [(1, 1964201448), (0, 543764775)], key := 1964201448, slots := [] }]
            groupStack := [{ path := [(0, 543764775)], key := 543764775, kind := .restart,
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
        nextLambdaId := 6 }
      lsNode
  have hTail := es1_815_to_end textToValue valueText labelAndValueText rest2
    labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps
    jh hp815 { path := [(0, 543764775)], key := 543764775, kind := .restart,
               cursor := 38, nextChildOrdinal := 2, savedCursor := 0,
               savedNextChildOrdinal := 0, lastReadIdx? := none,
               inDefaults := false, skipped := false, prevInserting := true }
    hStatics rfl rfl rfl
  have hRun :
      (Jvm.runJvmResFast hooks 1000 EditableSliderKt_EditableSlider_1_prog 0 EditableSliderKt_EditableSlider_1_prog
          (esExplicitInitState labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps)).map
        (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.updateScopeLambda.isSome)) =
      some (.unit,
        editableSliderUi (labelAndValueText m.currentValue) (toString m.currentValue)
          (formatIntRange lo hi) "onSliderValueChange" [] 1 enabled steps hasOnFinished colTag
          tfNodes [],
        true) := by
    rw [runJvmResFast_of_stepControlsUntil hooks 602 1000 _ 0 _ _ _ _ _ hP1]
    rw [es1_drop602]
    have h537 : (536 : Nat) + 1 = 537 := rfl
    have h603 : (602 : Nat) + 1 = 603 := rfl
    rw [← h537, ← h603]
    rw [Jvm.runJvmResFast_invokestatic_step hooks hStep602]
    rw [runJvmResFast_of_stepControlsUntil hooks 685 536 _ 603 _ _ _ _ _ hP2]
    rw [es1_drop685]
    have h456 : (455 : Nat) + 1 = 456 := rfl
    have h686 : (685 : Nat) + 1 = 686 := rfl
    rw [← h456, ← h686]
    rw [Jvm.runJvmResFast_invokeinterface_step hooks hStep685]
    rw [runJvmResFast_of_stepControlsUntil hooks 687 455 _ 686 _ _ _ _ _ hP2b]
    rw [es1_drop687]
    have h454 : (453 : Nat) + 1 = 454 := rfl
    have h688 : (687 : Nat) + 1 = 688 := rfl
    rw [← h454, ← h688]
    rw [Jvm.runJvmResFast_invokeinterface_step hooks hStep687]
    rw [runJvmResFast_of_stepControlsUntil hooks 814 453 _ 688 _ _ _ _ _ hP3]
    rw [es1_drop814]
    have h332 : (331 : Nat) + 1 = 332 := rfl
    have h815 : (814 : Nat) + 1 = 815 := rfl
    rw [← h332, ← h815]
    rw [Jvm.runJvmResFast_invokestatic_step hooks hStep814]
    exact hTail
  cases hr : Jvm.runJvmResFast hooks 1000 EditableSliderKt_EditableSlider_1_prog 0 EditableSliderKt_EditableSlider_1_prog
      (esExplicitInitState labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps) with
  | none => simp only [hr, Option.map_none, reduceCtorEq] at hRun
  | some p =>
    rcases p with ⟨r, endSt⟩
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hRun
    rcases hRun with ⟨rfl, hn, hu⟩
    exact ⟨endSt, rfl, hn, hu⟩

/-- Explicit-`KSerializer` `@Composable EditableSlider` (`EditableSlider_1_prog`) runs real lifted
    `rememberEditableSliderState`, `getSliderLabel`, `getCurrentValue`, `EditableSlider$lambda$3`
    (`TextField` in `labelSlot` with `isError` and `placeholderText`), and the `ComposableSingletons`
    overlay, emitting `editableSliderUi` universally over symbolic `textToValue`, `valueText`,
    `labelAndValueText`, `lo ≤ hi`, `persisted`, `enabled`, `hasOnFinished`, and `steps`. -/
theorem editableSlider_explicit_ui_equiv
    (textToValue : String → Option Int) (valueText : Int → String) (labelAndValueText : Int → String)
    (lo hi : Int) (hLoHi : lo ≤ hi)
    (labelText serTag bijTag colTag inTransTag : String)
    (persisted : SessionValueModel Int) (enabled hasOnFinished : Bool) (steps : UInt32) :
    let initText := valueText persisted.value
    let m := mkEsModel textToValue lo hi initText initText persisted true 1 hasOnFinished
    ∃ endSt,
      Jvm.runJvmRes (esExplicitHooks textToValue valueText labelAndValueText) 1000
        EditableSliderKt_EditableSlider_1_prog
        (esExplicitInitState labelText serTag bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        editableSliderUi (labelAndValueText m.currentValue) (toString m.currentValue)
          (formatIntRange lo hi) "onSliderValueChange" [] 1 enabled steps hasOnFinished colTag
          (editableSliderTextFieldUi initText labelText initText m.isError inTransTag
            "onTextFieldFocusChanged" esKeyboardActionSig 2 [] [] [])
          [] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  rcases esExplicit_fast textToValue valueText labelAndValueText lo hi hLoHi
    labelText serTag bijTag colTag inTransTag persisted enabled hasOnFinished steps with
    ⟨endSt, hr, hn, hu⟩
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hn, hu⟩

private theorem evalLiftedVoidStatic_of_eq
    (hooks : Jvm.JvmHooks ControlsExt ControlsHeap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (args : List ControlsVal) (slots : List (Nat × ControlsVal))
    (jh : Jvm.JvmHeap ControlsExt) (hp : ControlsHeap)
    (r : ControlsVal) (endSt : ControlsState)
    (hSlots : argsToLocalSlots args = slots)
    (hRun : Jvm.runJvmResFast hooks fuel prog 0 prog (Jvm.initJvmState slots (.i32 0) hp jh) = some (r, endSt)) :
    evalLiftedVoidStatic hooks fuel prog args jh hp = some (none, endSt.jvmHeap, endSt.heap) := by
  unfold evalLiftedVoidStatic
  rw [hSlots]
  dsimp only
  rw [hRun]

/-- Inline reified `@Composable EditableSlider` (`EditableSlider_prog`) resolves the reified
    `KSerializer` via `Intrinsics.reifiedOperationMarker` + `SerializersKt.serializer` and
    delegates end-to-end to real lifted `EditableSlider_1_prog`, emitting the exact same
    `editableSliderUi` tree universally over all parameters. -/
theorem editableSlider_reified_ui_equiv
    (textToValue : String → Option Int) (valueText : Int → String) (labelAndValueText : Int → String)
    (lo hi : Int) (hLoHi : lo ≤ hi)
    (labelText bijTag colTag inTransTag : String)
    (persisted : SessionValueModel Int) (enabled hasOnFinished : Bool) (steps : UInt32) :
    let initText := valueText persisted.value
    let m := mkEsModel textToValue lo hi initText initText persisted true 1 hasOnFinished
    ∃ endSt,
      Jvm.runJvmRes (esReifiedHooks textToValue valueText labelAndValueText) 500
        EditableSliderKt_EditableSlider_prog
        (esReifiedInitState labelText bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        editableSliderUi (labelAndValueText m.currentValue) (toString m.currentValue)
          (formatIntRange lo hi) "onSliderValueChange" [] 1 enabled steps hasOnFinished colTag
          (editableSliderTextFieldUi initText labelText initText m.isError inTransTag
            "onTextFieldFocusChanged" esKeyboardActionSig 2 [] [] [])
          [] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  dsimp only
  let initText := valueText persisted.value
  let m := mkEsModel textToValue lo hi initText initText persisted true 1 hasOnFinished
  let hooks := esReifiedHooks textToValue valueText labelAndValueText
  let disp := esReifiedDisp textToValue valueText labelAndValueText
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
  rcases esInline_0_to_228 textToValue valueText labelAndValueText
    labelText bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps with ⟨locs, hP1, h18⟩
  rcases esExplicit_fast textToValue valueText labelAndValueText lo hi hLoHi
    labelText "reified" bijTag colTag inTransTag persisted enabled hasOnFinished steps with
    ⟨innerEnd, hInner, hInNodes, hInUpd⟩
  have hPop23 : popArgs 23 (explicitArgs.reverse ++ []) = some (explicitArgs, []) := by
    cases enabled <;> cases hasOnFinished <;> rfl
  have hSlots23 : argsToLocalSlots explicitArgs =
      [(0, .ext (.user .labelAndValueTextFn)), (1, .ext (.user .valueTextFn)),
       (2, .str labelText), (3, .ext (.user .textToValueFn)),
       (4, .ext (.user (.sessionValue persisted))), (5, .ext (.user .onSessionValueChangeFn)),
       (6, .ext (.user (.closedIntRange lo hi))), (7, .ext (.user (.sliderBijection bijTag))),
       (8, .ext (.user (.kSerializer "reified"))), (9, .ext (.modifier [])),
       (10, .i32 (if enabled then 1 else 0)), (11, .i32 steps), (12, finVal),
       (13, .ext (.user (.sliderColors colTag))), (14, ovLam),
       (15, .null), (16, .null), (17, .null),
       (18, .ext (.user (.inputTransformation inTransTag))),
       (19, .ext .composer), (20, .i32 0), (21, .i32 0), (22, .i32 0)] := by
    cases enabled <;> cases hasOnFinished <;> rfl
  have hDispCall : disp.runEditableSliderExplicit explicitArgs {} initHp =
      some (none, innerEnd.jvmHeap, innerEnd.heap) :=
    evalLiftedVoidStatic_of_eq (esExplicitHooks textToValue valueText labelAndValueText) 1000
      EditableSliderKt_EditableSlider_1_prog explicitArgs _ {} initHp .unit innerEnd hSlots23 hInner
  have hStep228 :
      Jvm.stepInvokeStaticGeneric hooks
        ⟨228, explicitArgs.reverse, locs, {}, initHp⟩
        editableSliderKtClass "EditableSlider" esExplicitDesc =
      Sum.inl (some ⟨229, [], locs, innerEnd.jvmHeap, innerEnd.heap⟩) := by
    have h := mkControlsHooks_stepInvokeStatic_editableSliderExplicit disp
      (pc := 228) (locs := locs) (jh := {}) (hp := initHp) (desc := esExplicitDesc) hPop23 hDispCall
    simp only [List.append_nil] at h
    exact h
  have hTail := esInline_229_to_end textToValue valueText labelAndValueText locs h18 innerEnd.jvmHeap innerEnd.heap
  rw [hInNodes, hInUpd] at hTail
  have hRun :
      (Jvm.runJvmResFast hooks 500 EditableSliderKt_EditableSlider_prog 0 EditableSliderKt_EditableSlider_prog
          (esReifiedInitState labelText bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps)).map
        (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.updateScopeLambda.isSome)) =
      some (.unit,
        editableSliderUi (labelAndValueText m.currentValue) (toString m.currentValue)
          (formatIntRange lo hi) "onSliderValueChange" [] 1 enabled steps hasOnFinished colTag
          (editableSliderTextFieldUi initText labelText initText m.isError inTransTag
            "onTextFieldFocusChanged" esKeyboardActionSig 2 [] [] [])
          [],
        true) := by
    rw [runJvmResFast_of_stepControlsUntil hooks 228 500 _ 0 _ _ _ _ _ hP1]
    rw [esInline_drop228]
    have h304 : (303 : Nat) + 1 = 304 := rfl
    have h229 : (228 : Nat) + 1 = 229 := rfl
    rw [← h304, ← h229]
    rw [Jvm.runJvmResFast_invokestatic_step hooks hStep228]
    exact hTail
  cases hr : Jvm.runJvmResFast hooks 500 EditableSliderKt_EditableSlider_prog 0 EditableSliderKt_EditableSlider_prog
      (esReifiedInitState labelText bijTag colTag inTransTag lo hi persisted enabled hasOnFinished steps) with
  | none => simp only [hr, Option.map_none, reduceCtorEq] at hRun
  | some p =>
    rcases p with ⟨r, endSt⟩
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hRun
    rcases hRun with ⟨rfl, hn, hu⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hn, hu⟩

end UiMobile.KotlinJvmVerification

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
import theorems.ControlsUiModelTheorems

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.ControlsUiModel
open UiMobile.ControlsJvmSemantics
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-! ### `TextFieldDropdownKt` Target Lambda Signatures -/

def tfdOpenClickSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$3$0:(Landroidx/compose/runtime/MutableState;)Lkotlin/Unit;"

def tfdLabelSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$2:(Ljava/lang/String;Landroidx/compose/material3/TextFieldLabelScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def tfdTrailingIconSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$3:(Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def tfdContainerSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4:(Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/runtime/MutableState;Lkotlinx/collections/immutable/ImmutableList;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def tfdDismissSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4$0$0$0:(Landroidx/compose/runtime/MutableState;)Lkotlin/Unit;"

def tfdMenuContentSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4$0$1:(Lkotlinx/collections/immutable/ImmutableList;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/MutableState;Landroidx/compose/foundation/layout/ColumnScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def tfdItemTextSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4$0$1$0$0:(Lcom/alexvanyo/composelife/ui/mobile/component/DropdownOption;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def tfdItemClickSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4$0$1$0$1$0:(Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/ui/mobile/component/DropdownOption;Landroidx/compose/runtime/MutableState;)Lkotlin/Unit;"

def tfdDecorationSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$5:(Ljava/lang/String;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-! ### Layered Fail-Closed Hooks Delegating to Real Lifted `TextFieldDropdownKt` Bytecode -/

/-- Layer 0: leaf helpers (`lambda$1` getter, `lambda$2` setter, `lambda$4$2` label,
    `lambda$4$4$0$1$0$0` item text, `lambda$4$5` decoration body, `lambda$5` recompose). -/
def tfdBaseHooks : Jvm.JvmHooks ControlsExt ControlsHeap :=
  mkControlsHooks {}

/-- Layer 1: delegates `TextFieldDropdown$lambda$1` and `TextFieldDropdown$lambda$2`
    to their real lifted bytecode. -/
def tfdStateHooks : Jvm.JvmHooks ControlsExt ControlsHeap :=
  mkControlsHooks
    { runTfdGetShowing := evalLiftedStatic tfdBaseHooks 30 TextFieldDropdownKt_TextFieldDropdown_lambda_1_prog
      runTfdSetShowing := evalLiftedVoidStatic tfdBaseHooks 30 TextFieldDropdownKt_TextFieldDropdown_lambda_2_prog }

/-- Layer 2: executes `DropdownMenuItem`'s lifted text lambda (`lambda$4$4$0$1$0$0`) inside
    `DropdownMenu` content (`lambda$4$4$0$1`). -/
def tfdMenuContentHooks : Jvm.JvmHooks ControlsExt ControlsHeap :=
  mkControlsHooks
    { runTfdGetShowing := evalLiftedStatic tfdBaseHooks 30 TextFieldDropdownKt_TextFieldDropdown_lambda_1_prog
      runTfdSetShowing := evalLiftedVoidStatic tfdBaseHooks 30 TextFieldDropdownKt_TextFieldDropdown_lambda_2_prog
      invokeComposable := fun target caps extraArgs jh hp =>
        if target == tfdItemTextSig then
          match caps, extraArgs with
          | [opt], [comp, chg] =>
            let st0 := Jvm.initJvmState [(0, opt), (1, comp), (2, chg)] (.i32 0) hp jh
            match Jvm.runJvmResFast tfdBaseHooks 80 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog 0
                TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog st0 with
            | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
            | none => none
          | _, _ => none
        else none }

/-- Layer 3 dispatch: executes `DropdownMenu` content (`lambda$4$4$0$1`) inside `container` (`lambda$4$4`). -/
def tfdContDisp : ControlsDispatch :=
  { runTfdGetShowing := evalLiftedStatic tfdBaseHooks 30 TextFieldDropdownKt_TextFieldDropdown_lambda_1_prog
    runTfdSetShowing := evalLiftedVoidStatic tfdBaseHooks 30 TextFieldDropdownKt_TextFieldDropdown_lambda_2_prog
    invokeComposable := fun target caps extraArgs jh hp =>
      if target == tfdMenuContentSig then
        match caps, extraArgs with
        | [allVals, setVal, stateRef], [colScope, comp, chg] =>
          let st0 := Jvm.initJvmState
            [(0, allVals), (1, setVal), (2, stateRef), (3, colScope), (4, comp), (5, chg)] (.i32 0) hp jh
          match Jvm.runJvmResFast tfdMenuContentHooks 600 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog 0
              TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog st0 with
          | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
          | none => none
        | _, _ => none
      else none }

/-- Layer 3: executes `DropdownMenu` content (`lambda$4$4$0$1`) inside `container` (`lambda$4$4`). -/
def tfdContainerHooks : Jvm.JvmHooks ControlsExt ControlsHeap :=
  mkControlsHooks tfdContDisp

/-- Layer 4 dispatch: delegates EVERY nested composable lambda of `TextFieldDropdown` to its
    real lifted bytecode. -/
def tfdFullDisp : ControlsDispatch :=
  { runTfdGetShowing := evalLiftedStatic tfdBaseHooks 30 TextFieldDropdownKt_TextFieldDropdown_lambda_1_prog
    runTfdSetShowing := evalLiftedVoidStatic tfdBaseHooks 30 TextFieldDropdownKt_TextFieldDropdown_lambda_2_prog
    invokeComposable := fun target caps extraArgs jh hp =>
      match caps, extraArgs with
      | [interSrc, stateRef, allVals, setVal], [comp, chg] =>
        if target == tfdContainerSig then
          let st0 := Jvm.initJvmState
            [(0, interSrc), (1, stateRef), (2, allVals), (3, setVal), (4, comp), (5, chg)] (.i32 0) hp jh
          match Jvm.runJvmResFast tfdContainerHooks 500 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
              TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog st0 with
          | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
          | none => none
        else none
      | [lbl], [scope, comp, chg] =>
        if target == tfdLabelSig then
          let st0 := Jvm.initJvmState [(0, lbl), (1, scope), (2, comp), (3, chg)] (.i32 0) hp jh
          match Jvm.runJvmResFast tfdBaseHooks 80 TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog 0
              TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog st0 with
          | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
          | none => none
        else none
      | [.ext (.stateRef sid)], [comp, chg] =>
        if target == tfdTrailingIconSig then
          let st0 := Jvm.initJvmState [(0, .ext (.stateRef sid)), (1, comp), (2, chg)] (.i32 0) hp jh
          match Jvm.runJvmResFast tfdStateHooks 80 TextFieldDropdownKt_TextFieldDropdown_lambda_4_3_prog 0
              TextFieldDropdownKt_TextFieldDropdown_lambda_4_3_prog st0 with
          | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
          | none => none
        else none
      | [.str dispTxt], [comp, chg] =>
        if target == tfdDecorationSig then
          let st0 := Jvm.initJvmState [(0, .str dispTxt), (1, comp), (2, chg)] (.i32 0) hp jh
          match Jvm.runJvmResFast tfdBaseHooks 80 TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog 0
              TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog st0 with
          | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
          | none => none
        else none
      | _, _ => none }

/-- Layer 4: full end-to-end hooks for `TextFieldDropdown`, delegating EVERY nested composable
    lambda (`label`, `trailingIcon`, `container`, `menuContent`, `itemText`, `decoration`) to its
    real lifted bytecode. -/
def tfdFullHooks : Jvm.JvmHooks ControlsExt ControlsHeap :=
  mkControlsHooks tfdFullDisp

/-- Helper: build a `ControlsHeap` with one allocated `MutableState<Boolean>` cell (ID 0) holding `b`. -/
def mkShowingStateHeap (b : Bool) (u : ControlsUserHeap := default) : ControlsHeap :=
  let c0 := Compose.startRestartGroup {} 0
  let (_, c1) := Compose.allocMutableState c0 (.boxedBool b)
  { composer := c1, user := u }

/-! ### 1. State Accessors & Interaction Callbacks (5 `*_prog`s) -/

/-- `TextFieldDropdown$lambda$1` (getter) and `TextFieldDropdown$lambda$2` (setter) faithfully
    read and write `MutableState<Boolean>` for `isShowingDropdownMenu`. -/
theorem textFieldDropdown_state_accessors_equiv (initVal newVal : Bool) :
    (∃ endSt,
      Jvm.runJvmRes tfdBaseHooks 30 TextFieldDropdownKt_TextFieldDropdown_lambda_1_prog
        (initComposeState [(0, .ext (.stateRef 0))] (mkShowingStateHeap initVal)) =
        some (.i32 (if initVal then 1 else 0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes tfdBaseHooks 30 TextFieldDropdownKt_TextFieldDropdown_lambda_2_prog
        (initComposeState [(0, .ext (.stateRef 0)), (1, .i32 (if newVal then 1 else 0))]
          (mkShowingStateHeap initVal)) =
        some (.unit, endSt) ∧
      (Compose.readMutableState endSt.heap.composer 0).map Prod.fst = some (.boxedBool newVal)) := by
  cases initVal <;> cases newVal <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- Clicking (`lambda$3$0`), dismissing (`lambda$4$4$0$0$0`), and selecting an item
    (`lambda$4$4$0$1$0$1$0`) execute real lifted `lambda$2` and match `textFieldDropdownClick`,
    `textFieldDropdownDismiss`, and `textFieldDropdownSelect` universally over `initShowing` and `opt`. -/
theorem textFieldDropdown_callbacks_equiv (initShowing : Bool) (opt : DropdownOptionModel) :
    let s0 : TextFieldDropdownState := { isShowingDropdownMenu := initShowing, selectedHistory := [] }
    (∃ endSt,
      Jvm.runJvmRes tfdStateHooks 40 TextFieldDropdownKt_TextFieldDropdown_lambda_3_0_prog
        (initComposeState [(0, .ext (.stateRef 0))] (mkShowingStateHeap initShowing)) =
        some (.ext .unitObj, endSt) ∧
      (Compose.readMutableState endSt.heap.composer 0).map Prod.fst =
        some (.boxedBool (textFieldDropdownClick s0).isShowingDropdownMenu) ∧
      endSt.heap.user.setValueCalls = (textFieldDropdownClick s0).selectedHistory) ∧
    (∃ endSt,
      Jvm.runJvmRes tfdStateHooks 40 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_0_0_prog
        (initComposeState [(0, .ext (.stateRef 0))] (mkShowingStateHeap initShowing)) =
        some (.ext .unitObj, endSt) ∧
      (Compose.readMutableState endSt.heap.composer 0).map Prod.fst =
        some (.boxedBool (textFieldDropdownDismiss s0).isShowingDropdownMenu) ∧
      endSt.heap.user.setValueCalls = (textFieldDropdownDismiss s0).selectedHistory) ∧
    (∃ endSt,
      Jvm.runJvmRes tfdStateHooks 40 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_1_0_prog
        (initComposeState [(0, .ext (.user .setValueFn)), (1, .ext (.user (.dropdownOption opt))),
          (2, .ext (.stateRef 0))] (mkShowingStateHeap initShowing)) =
        some (.ext .unitObj, endSt) ∧
      (Compose.readMutableState endSt.heap.composer 0).map Prod.fst =
        some (.boxedBool (textFieldDropdownSelect s0 opt).isShowingDropdownMenu) ∧
      endSt.heap.user.setValueCalls = (textFieldDropdownSelect s0 opt).selectedHistory) := by
  cases initShowing <;>
    exact ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-! ### 2. Slot Lambdas & Recompose Lambda (5 `*_prog`s) -/

/-- `label` (`lambda$4$2`), `trailingIcon` (`lambda$4$3`), `DropdownMenuItem` text
    (`lambda$4$4$0$1$0$0`), `Decoration` inner text (`lambda$4$5`), and recompose (`lambda$5`)
    match the pure `TextFieldDropdown` model universally over symbolic `label`, `displayText`,
    `isShowing`, and `opt`. -/
theorem textFieldDropdown_slot_lambdas_equiv
    (label displayText : String) (isShowing : Bool)
    (opt : DropdownOptionModel) (allValues : List DropdownOptionModel)
    (changed defMask : UInt32) :
    (∃ endSt,
      Jvm.runJvmRes tfdBaseHooks 80 TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog
        (initComposeState
          [(0, .str label), (1, .ext (.user .textFieldLabelScope)), (2, .ext .composer), (3, .i32 0)]
          controlsLambdaInitHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text label []]) ∧
    (∃ endSt,
      Jvm.runJvmRes tfdStateHooks 80 TextFieldDropdownKt_TextFieldDropdown_lambda_4_3_prog
        (initComposeState [(0, .ext (.stateRef 0)), (1, .ext .composer), (2, .i32 0)]
          (mkShowingStateHeap isShowing)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.icon (textFieldDropdownTrailingIcon isShowing) none []]) ∧
    (∃ endSt,
      Jvm.runJvmRes tfdBaseHooks 80 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog
        (initComposeState [(0, .ext (.user (.dropdownOption opt))), (1, .ext .composer), (2, .i32 0)]
          controlsLambdaInitHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text opt.displayText []]) ∧
    (∃ endSt,
      Jvm.runJvmRes tfdBaseHooks 80 TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog
        (initComposeState [(0, .str displayText), (1, .ext .composer), (2, .i32 0)]
          controlsLambdaInitHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text displayText [.fillMaxWidth none]]) ∧
    (∃ endSt,
      Jvm.runJvmRes tfdBaseHooks 30 TextFieldDropdownKt_TextFieldDropdown_lambda_5_prog
        (initComposeState
          [(0, .str label), (1, .ext (.user (.dropdownOption opt))),
           (2, .ext (.user (.dropdownOptionList allValues))),
           (3, .ext (.user .setValueFn)), (4, .ext (.modifier [])),
           (5, .i32 changed), (6, .i32 defMask), (7, .ext .composer), (8, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) := by
  cases isShowing <;>
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-! ### 3. `DropdownMenu` Content Fan-Out & `container` Slot (2 `*_prog`s) -/

/-- `DropdownMenu` content lambda (`lambda$4$4$0$1`) iterates over `allValues` and emits
    `textFieldDropdownMenuContentUi` (empty, singleton, and pair over fully symbolic options). -/
theorem textFieldDropdown_menuContent_equiv (o1 o2 : DropdownOptionModel) :
    (∃ endSt,
      Jvm.runJvmRes tfdMenuContentHooks 600 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog
        (initComposeState
          [(0, .ext (.user (.dropdownOptionList []))), (1, .ext (.user .setValueFn)),
           (2, .ext (.stateRef 0)), (3, .ext .columnScope), (4, .ext .composer), (5, .i32 0)]
          (mkShowingStateHeap true)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = textFieldDropdownMenuContentUi [] tfdItemClickSig) ∧
    (∃ endSt,
      Jvm.runJvmRes tfdMenuContentHooks 600 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog
        (initComposeState
          [(0, .ext (.user (.dropdownOptionList [o1]))), (1, .ext (.user .setValueFn)),
           (2, .ext (.stateRef 0)), (3, .ext .columnScope), (4, .ext .composer), (5, .i32 0)]
          (mkShowingStateHeap true)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = textFieldDropdownMenuContentUi [o1] tfdItemClickSig) ∧
    (∃ endSt,
      Jvm.runJvmRes tfdMenuContentHooks 600 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog
        (initComposeState
          [(0, .ext (.user (.dropdownOptionList [o1, o2]))), (1, .ext (.user .setValueFn)),
           (2, .ext (.stateRef 0)), (3, .ext .columnScope), (4, .ext .composer), (5, .i32 0)]
          (mkShowingStateHeap true)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = textFieldDropdownMenuContentUi [o1, o2] tfdItemClickSig) := by
  cases o1 with
  | mk d1 l1 =>
    cases o2 with
    | mk d2 l2 =>
      cases l1 <;> cases l2 <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

private def tfdContainerHeapAt257 (isShowing : Bool) (allValues : List DropdownOptionModel) :
    ControlsHeap :=
  let lam0 : ControlsVal := .ext (.lambda tfdDismissSig 0 0)
  let lam1 : ControlsVal := .ext (.composableLambda 1272336299 tfdMenuContentSig 1 3)
  let comp : Compose.ComposerModel ControlsVal :=
    { inserting := true
      groups := [{ path := [(0, 0)], key := 0, slots := [lam0, lam1], reads := [0] }]
      groupStack := [{ path := [(0, 0)], key := 0, kind := .restart,
                       cursor := 2, nextChildOrdinal := 0, savedCursor := 0,
                       savedNextChildOrdinal := 0, lastReadIdx? := none,
                       inDefaults := false, skipped := false, prevInserting := true }]
      topChildOrdinal := 1
      stateCells := [(0, .boxedBool isShowing)]
      nextStateId := 1 }
  { composer := comp
    frameStack :=
      [{ kind := "Box", mods := [],
         children := [.custom "OutlinedTextFieldDefaults.Container"
           [("enabled", "true"), ("isError", "false")] [] []],
         reused := false }]
    rootNodes := []
    lambdas :=
      [(1, (tfdMenuContentSig,
          [.ext (.user (.dropdownOptionList allValues)),
           .ext (.user .setValueFn), .ext (.stateRef 0)])),
       (0, (tfdDismissSig, [.ext (.stateRef 0)]))]
    nextLambdaId := 2
    user := default }

private def tfdContainerStackAt257 (isShowing : Bool) : List ControlsVal :=
  [.i32 2044, .i32 48, .i32 48, .ext .composer,
   .ext (.composableLambda 1272336299 tfdMenuContentSig 1 3),
   .null, .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0), .i64 0,
   .null, .null, .null, .i64 0, .null,
   .ext (.lambda tfdDismissSig 0 0),
   .i32 (if isShowing then 1 else 0)]

private theorem tfd_container_0_to_257 (isShowing : Bool) (allValues : List DropdownOptionModel) :
    ∃ locs,
      stepControlsUntil tfdContainerHooks 257 500 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
        (initComposeState
          [(0, .ext (.interactionSource 1)), (1, .ext (.stateRef 0)),
           (2, .ext (.user (.dropdownOptionList allValues))), (3, .ext (.user .setValueFn)),
           (4, .ext .composer), (5, .i32 0)]
          (mkShowingStateHeap isShowing)) =
        some (253, TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 257,
          ⟨257, tfdContainerStackAt257 isShowing, locs, {}, tfdContainerHeapAt257 isShowing allValues⟩) ∧
      locs 9 = .ext .composer ∧ locs 15 = .ext .composer ∧ locs 22 = .ext .composer ∧
      locs 28 = .ext .composer ∧ locs 31 = .ext .composer := by
  have hProj :
      (stepControlsUntil tfdContainerHooks 257 500 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
          TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
          (initComposeState
            [(0, .ext (.interactionSource 1)), (1, .ext (.stateRef 0)),
             (2, .ext (.user (.dropdownOptionList allValues))), (3, .ext (.user .setValueFn)),
             (4, .ext .composer), (5, .i32 0)]
            (mkShowingStateHeap isShowing))).map
        (fun p => (p.1, p.2.1, p.2.2.pc, p.2.2.stack, p.2.2.jvmHeap, p.2.2.heap,
          p.2.2.locals 9, p.2.2.locals 15, p.2.2.locals 22, p.2.2.locals 28, p.2.2.locals 31)) =
      some (253, TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 257,
        257, tfdContainerStackAt257 isShowing, {}, tfdContainerHeapAt257 isShowing allValues,
        .ext .composer, .ext .composer, .ext .composer, .ext .composer, .ext .composer) := by
    cases isShowing <;> rfl
  cases hs : stepControlsUntil tfdContainerHooks 257 500 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
      (initComposeState
        [(0, .ext (.interactionSource 1)), (1, .ext (.stateRef 0)),
         (2, .ext (.user (.dropdownOptionList allValues))), (3, .ext (.user .setValueFn)),
         (4, .ext .composer), (5, .i32 0)]
        (mkShowingStateHeap isShowing)) with
  | none => simp [hs] at hProj
  | some p =>
    rcases p with ⟨rem, ins, st⟩
    cases st with
    | mk pc stk locs jh hp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
      rcases hProj with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl9, hl15, hl22, hl28, hl31⟩
      exact ⟨locs, rfl, hl9, hl15, hl22, hl28, hl31⟩

private theorem tfd_menuContent_from_container (isShowing : Bool) (o1 o2 : DropdownOptionModel) :
    let hp0 := tfdContainerHeapAt257 isShowing [o1, o2]
    let childHp : ControlsHeap := { hp0 with frameStack := [], rootNodes := [] }
    ∃ endSt,
      Jvm.runJvmResFast tfdMenuContentHooks 600
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog 0
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog
        (Jvm.initJvmState
          [(0, .ext (.user (.dropdownOptionList [o1, o2]))), (1, .ext (.user .setValueFn)),
           (2, .ext (.stateRef 0)), (3, .ext .columnScope), (4, .ext .composer), (5, .i32 0)]
          (.i32 0) childHp {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = textFieldDropdownMenuContentUi [o1, o2] tfdItemClickSig ∧
      endSt.heap.composer.traceEnabled = false ∧
      endSt.jvmHeap.statics = [] := by
  cases o1 with
  | mk d1 l1 =>
    cases o2 with
    | mk d2 l2 =>
      cases isShowing <;> cases l1 <;> cases l2 <;>
        exact ⟨_, rfl, rfl, rfl, rfl⟩

private def tfdContainerLocs258 (rest : Nat → ControlsVal) (k : Nat) : ControlsVal :=
  if k == 9 || k == 15 || k == 22 || k == 28 || k == 31 then .ext .composer else rest k

private theorem eq_tfdContainerLocs258 (locs : Nat → ControlsVal)
    (hl9 : locs 9 = .ext .composer) (hl15 : locs 15 = .ext .composer)
    (hl22 : locs 22 = .ext .composer) (hl28 : locs 28 = .ext .composer)
    (hl31 : locs 31 = .ext .composer) :
    locs = tfdContainerLocs258 locs := by
  funext k
  unfold tfdContainerLocs258
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((rfl | rfl) | rfl) | rfl) | rfl <;> assumption
  · rfl

private theorem tfd_container_258_to_end
    (rest : Nat → ControlsVal) (jh : Jvm.JvmHeap ControlsExt) (hp : ControlsHeap)
    (hStatics : jh.statics = [])
    (hTrace : hp.composer.traceEnabled = false)
    (children : List UiNode)
    (hFrame : hp.frameStack = [{ kind := "Box", mods := [], children := children, reused := false }])
    (hRoots : hp.rootNodes = []) :
    (Jvm.runJvmResFast tfdContainerHooks 252 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 258
        (TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 258)
        ⟨258, [], tfdContainerLocs258 rest, jh, hp⟩).map (fun p => (p.1, p.2.heap.rootNodes)) =
      some (.ext .unitObj, [.layout "Box" [] children]) := by
  cases jh with
  | mk objs stats =>
    cases hp with
    | mk comp fs rn lams nextL nextIS sk upd rc ra cd ts usr =>
      cases comp with
      | mk ins grps gs top cells nextS tr =>
        simp only at hStatics hTrace hFrame hRoots
        subst hStatics; subst hTrace; subst hFrame; subst hRoots
        rfl

/-- `container` lambda (`lambda$4$4`) emits `Box` containing `OutlinedTextFieldDefaults.Container`
    and `DropdownMenu(expanded = isShowing, onDismissRequest = tfdDismissSig)` with fan-out over
    `allValues`, executing real lifted `lambda$1`, `lambda$4$4$0$1`, and `lambda$4$4$0$1$0$0`. -/
theorem textFieldDropdown_container_equiv (isShowing : Bool) (o1 o2 : DropdownOptionModel) :
    ∃ endSt,
      Jvm.runJvmRes tfdContainerHooks 500 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
        (initComposeState
          [(0, .ext (.interactionSource 1)), (1, .ext (.stateRef 0)),
           (2, .ext (.user (.dropdownOptionList [o1, o2]))), (3, .ext (.user .setValueFn)),
           (4, .ext .composer), (5, .i32 0)]
          (mkShowingStateHeap isShowing)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        textFieldDropdownContainerUi isShowing tfdDismissSig tfdItemClickSig [o1, o2] := by
  rcases tfd_container_0_to_257 isShowing [o1, o2] with ⟨locs, hPre, hl9, hl15, hl22, hl28, hl31⟩
  rcases tfd_menuContent_from_container isShowing o1 o2 with ⟨childEnd, hChild, hChildNodes, hChildTrace, hChildStatics⟩
  let hp257 := tfdContainerHeapAt257 isShowing [o1, o2]
  let menuNode : UiNode :=
    .custom "DropdownMenu"
      [ ("expanded", if isShowing then "true" else "false"),
        ("onDismissRequest", tfdDismissSig) ]
      []
      (textFieldDropdownMenuContentUi [o1, o2] tfdItemClickSig)
  let mergedHp : ControlsHeap :=
    { hp257 with
      composer := childEnd.heap.composer
      lambdas := childEnd.heap.lambdas
      nextLambdaId := childEnd.heap.nextLambdaId
      nextInteractionSourceId := childEnd.heap.nextInteractionSourceId
      user := childEnd.heap.user }
  let hp258 : ControlsHeap := emitNode mergedHp menuNode
  have hDrop257 : TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 257 =
      .invokestatic "androidx/compose/material3/SkikoMenu_skikoKt" "DropdownMenu-IlH_yew"
        ("(ZLkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;J" ++
         "Landroidx/compose/foundation/ScrollState;Landroidx/compose/ui/window/PopupProperties;" ++
         "Landroidx/compose/ui/graphics/Shape;JFFLandroidx/compose/foundation/BorderStroke;" ++
         "Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;III)V") ::
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 258 := rfl
  have hChildLam :
      runControlsChildLambda tfdContDisp (.ext (.composableLambda 1272336299 tfdMenuContentSig 1 3))
        [.ext .columnScope, .ext .composer, .i32 0] {} hp257 =
      some (textFieldDropdownMenuContentUi [o1, o2] tfdItemClickSig, childEnd.jvmHeap, mergedHp) := by
    unfold runControlsChildLambda
    change (match Jvm.runJvmResFast tfdMenuContentHooks 600
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog 0
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog
        (Jvm.initJvmState
          [(0, .ext (.user (.dropdownOptionList [o1, o2]))), (1, .ext (.user .setValueFn)),
           (2, .ext (.stateRef 0)), (3, .ext .columnScope), (4, .ext .composer), (5, .i32 0)]
          (.i32 0) { hp257 with frameStack := [], rootNodes := [] } {}) with
      | some (_, endSt) =>
        some (endSt.heap.rootNodes, endSt.jvmHeap,
          { hp257 with
            composer := endSt.heap.composer
            lambdas := endSt.heap.lambdas
            nextLambdaId := endSt.heap.nextLambdaId
            nextInteractionSourceId := endSt.heap.nextInteractionSourceId
            user := endSt.heap.user })
      | none => none) = _
    rw [hChild]
    simp only [hChildNodes, mergedHp]
  have hStep257 :
      Jvm.stepInvokeStaticGeneric tfdContainerHooks
        ⟨257, tfdContainerStackAt257 isShowing, locs, {}, hp257⟩
        "androidx/compose/material3/SkikoMenu_skikoKt" "DropdownMenu-IlH_yew"
        ("(ZLkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;J" ++
         "Landroidx/compose/foundation/ScrollState;Landroidx/compose/ui/window/PopupProperties;" ++
         "Landroidx/compose/ui/graphics/Shape;JFFLandroidx/compose/foundation/BorderStroke;" ++
         "Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;III)V") =
      Sum.inl (some ⟨258, [], locs, childEnd.jvmHeap, hp258⟩) :=
    mkControlsHooks_stepInvokeStatic_dropdownMenu tfdContDisp
      (by cases isShowing <;> rfl) rfl hChildLam
  have hLocsEq : locs = tfdContainerLocs258 locs :=
    eq_tfdContainerLocs258 locs hl9 hl15 hl22 hl28 hl31
  have hEnd := tfd_container_258_to_end locs childEnd.jvmHeap hp258
    hChildStatics hChildTrace
    [.custom "OutlinedTextFieldDefaults.Container" [("enabled", "true"), ("isError", "false")] [] [],
     menuNode]
    rfl rfl
  have hRun :
      (Jvm.runJvmResFast tfdContainerHooks 500 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
          TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
          (initComposeState
            [(0, .ext (.interactionSource 1)), (1, .ext (.stateRef 0)),
             (2, .ext (.user (.dropdownOptionList [o1, o2]))), (3, .ext (.user .setValueFn)),
             (4, .ext .composer), (5, .i32 0)]
            (mkShowingStateHeap isShowing))).map (fun p => (p.1, p.2.heap.rootNodes)) =
      some (.ext .unitObj,
        textFieldDropdownContainerUi isShowing tfdDismissSig tfdItemClickSig [o1, o2]) := by
    rw [runJvmResFast_of_stepControlsUntil tfdContainerHooks 257 500 _ 0 _ _ _ _ _ hPre]
    rw [hDrop257]
    have h253 : (252 : Nat) + 1 = 253 := rfl
    have h258 : (257 : Nat) + 1 = 258 := rfl
    rw [← h253, ← h258]
    rw [Jvm.runJvmResFast_invokestatic_step tfdContainerHooks hStep257]
    rw [hLocsEq]
    exact hEnd
  cases hr : Jvm.runJvmResFast tfdContainerHooks 500 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
      (initComposeState
        [(0, .ext (.interactionSource 1)), (1, .ext (.stateRef 0)),
         (2, .ext (.user (.dropdownOptionList [o1, o2]))), (3, .ext (.user .setValueFn)),
         (4, .ext .composer), (5, .i32 0)]
        (mkShowingStateHeap isShowing)) with
  | none => simp [hr] at hRun
  | some p =>
    cases p with
    | mk r endSt =>
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hRun
      rcases hRun with ⟨rfl, hNodes⟩
      exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hNodes⟩

end UiMobile.KotlinJvmVerification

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

/-! ### Target Signatures & Layered Hooks for `EditableSlider` State and Singletons -/

def esSingletonLamNeg705Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$EditableSliderKt._get_lambda__705699693_$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def esSingletonLam264Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons$EditableSliderKt._get_lambda_264578020_$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Layer 0 dispatch: leaf hooks parameterized by caller-supplied pure functions. -/
def esBaseDisp
    (textToValue : String → Option Int := fun _ => none)
    (valueText : Int → String := fun v => toString v)
    (labelAndValueText : Int → String := fun v => s!"Label({v})") :
    ControlsDispatch :=
  { textToValue := textToValue
    valueText := valueText
    labelAndValueText := labelAndValueText }

/-- Layer 0: leaf hooks parameterized by caller-supplied pure functions. -/
def esBaseHooks
    (textToValue : String → Option Int := fun _ => none)
    (valueText : Int → String := fun v => toString v)
    (labelAndValueText : Int → String := fun v => s!"Label({v})") :
    Jvm.JvmHooks ControlsExt ControlsHeap :=
  mkControlsHooks (esBaseDisp textToValue valueText labelAndValueText)

/-- Layer 1: delegates `rememberEditableSliderState$lambda${1,2,5}` to their real lifted bytecode
    for the `access$*` bridge methods. -/
def esAccessHooks : Jvm.JvmHooks ControlsExt ControlsHeap :=
  mkControlsHooks
    { runGetIsFirst := evalLiftedStatic (esBaseHooks) 30 EditableSliderKt_rememberEditableSliderState_lambda_1_prog
      runSetIsFirst := evalLiftedVoidStatic (esBaseHooks) 30 EditableSliderKt_rememberEditableSliderState_lambda_2_prog
      runGetUpdatedState := evalLiftedStatic (esBaseHooks) 30 EditableSliderKt_rememberEditableSliderState_lambda_5_prog }

/-- Layer 2 dispatch: delegates `parseValue` to its real lifted bytecode. -/
def esParseDisp (textToValue : String → Option Int) : ControlsDispatch :=
  { textToValue := textToValue
    runStateParseValue :=
      evalLiftedStatic (esBaseHooks textToValue) 40
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog }

/-- Layer 2: delegates `parseValue` to its real lifted bytecode. -/
def esParseHooks (textToValue : String → Option Int) : Jvm.JvmHooks ControlsExt ControlsHeap :=
  mkControlsHooks (esParseDisp textToValue)

/-- Layer 3 dispatch: delegates `getTransientValue` to its real lifted bytecode (calling lifted `parseValue`). -/
def esTransientDisp (textToValue : String → Option Int) : ControlsDispatch :=
  { textToValue := textToValue
    runStateGetTransient :=
      evalLiftedStatic (esParseHooks textToValue) 40
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTransientValue_prog }

/-- Layer 3: delegates `getTransientValue` to its real lifted bytecode (calling lifted `parseValue`). -/
def esTransientHooks (textToValue : String → Option Int) : Jvm.JvmHooks ControlsExt ControlsHeap :=
  mkControlsHooks (esTransientDisp textToValue)

/-- Layer 4 dispatch: delegates `getTransientValue`, `getCurrentValue`, `getTextFieldState`,
    `getPlaceholderText`, `isError`, and `access$rememberEditableSliderState$lambda${1,2}` to
    their real lifted bytecode. -/
def esFullStateDisp
    (textToValue : String → Option Int)
    (labelAndValueText : Int → String := fun v => s!"Label({v})") :
    ControlsDispatch :=
  { textToValue := textToValue
    labelAndValueText := labelAndValueText
    runStateGetTransient :=
      evalLiftedStatic (esParseHooks textToValue) 40
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTransientValue_prog
    runStateGetCurrent :=
      evalLiftedStatic (esTransientHooks textToValue) 40
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getCurrentValue_prog
    runStateGetTextFieldState :=
      evalLiftedStatic (esBaseHooks textToValue) 20
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTextFieldState_prog
    runStateGetPlaceholderText :=
      evalLiftedStatic (esBaseHooks textToValue) 20
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getPlaceholderText_prog
    runStateIsError :=
      evalLiftedStatic (esTransientHooks textToValue) 40
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_isError_prog
    runAccessGetIsFirst :=
      evalLiftedStatic esAccessHooks 40
        EditableSliderKt_access_rememberEditableSliderState_lambda_1_prog
    runAccessSetIsFirst :=
      evalLiftedVoidStatic esAccessHooks 40
        EditableSliderKt_access_rememberEditableSliderState_lambda_2_prog }

/-- Layer 4: delegates `getTransientValue`, `getCurrentValue`, `getTextFieldState`,
    `getPlaceholderText`, `isError`, and `access$rememberEditableSliderState$lambda${1,2}` to
    their real lifted bytecode. -/
def esFullStateHooks
    (textToValue : String → Option Int)
    (labelAndValueText : Int → String := fun v => s!"Label({v})") :
    Jvm.JvmHooks ControlsExt ControlsHeap :=
  mkControlsHooks (esFullStateDisp textToValue labelAndValueText)

/-- Helper: build an `EditableSliderStateModel Int` matching a heap-allocated state object. -/
def mkEsModel
    (textToValue : String → Option Int) (lo hi : Int)
    (transientText nonTransientText : String) (persisted : SessionValueModel Int)
    (isFirst : Bool := true) (nextUuid : Nat := 1) (hasOnFinished : Bool := true) :
    EditableSliderStateModel Int :=
  { textToValue := textToValue
    coerceInRange := fun v => coerceInInt v lo hi
    transientText := transientText
    persistedSessionValue := persisted
    nonTransientValueText := nonTransientText
    isFirstFocusedChanged := isFirst
    nextUuid := nextUuid
    commits := []
    finishedCount := 0
    hasOnValueChangeFinished := hasOnFinished }

/-- Helper: build a `ControlsHeap` with one `MutableState<Boolean>` cell (ID 0) holding `isFirst`. -/
def mkIsFirstHeap (isFirst : Bool) (nextUuid : Nat := 1) : ControlsHeap :=
  let c0 := Compose.startRestartGroup {} 0
  let (_, c1) := Compose.allocMutableState c0 (.boxedBool isFirst)
  { composer := c1, user := { nextUuid := nextUuid } }

/-! ### 1. `ComposableSingletons$EditableSliderKt` (7 `*_prog`s) -/

/-- Hooks for `ComposableSingletons$EditableSliderKt.getLambda$1$ComposeLife_ui_mobile`,
    delegating its virtual call to real lifted `getLambda$-705699693$ComposeLife_ui_mobile`. -/
def esSingletonHooks : Jvm.JvmHooks ControlsExt ControlsHeap :=
  mkControlsHooks
    { runGetSingletonLambdaNeg705 := evalLiftedStatic (esBaseHooks) 20
        ComposableSingletons_EditableSliderKt_getLambda__705699693_ComposeLife_ui_mobile_prog }

/-- `ComposableSingletons$EditableSliderKt.<init>`, `<clinit>`, all 3 `getLambda$*` accessors,
    and both empty overlay composable lambdas (`_get_lambda__705699693_$lambda$0` and
    `_get_lambda_264578020_$lambda$0`) initialize the singleton statics lazily and emit `[]` on
    both active and skipped paths. -/
theorem composableSingletons_editableSlider_equiv (changedActive : Bool) :
    let chg : UInt32 := if changedActive then 0 else 2
    let lamNeg705 : ControlsVal := .ext (.composableLambda 3589267603 esSingletonLamNeg705Sig 0 2)
    let lam264 : ControlsVal := .ext (.composableLambda 264578020 esSingletonLam264Sig 1 2)
    (∃ endInit,
      Jvm.runJvmRes (esBaseHooks) 20 ComposableSingletons_EditableSliderKt_init_prog
        (initComposeState [(0, .ext (.user .composableSingletonsEditableSlider))]
          (controlsLambdaInitHeap)) =
        some (.unit, endInit)) ∧
    (∃ endClinit,
      Jvm.runJvmRes (esBaseHooks) 40 ComposableSingletons_EditableSliderKt_clinit_prog
        (initComposeState [] (controlsLambdaInitHeap)) =
        some (.unit, endClinit) ∧
      let jhLazy : Jvm.JvmHeap ControlsExt :=
        { endClinit.jvmHeap with
          statics :=
            (composableSingletonsEditableSliderClass, "lambda$-705699693", .null) ::
            (composableSingletonsEditableSliderClass, "lambda$264578020", .null) ::
            endClinit.jvmHeap.statics }
      (∃ endG1,
        Jvm.runJvmRes (esBaseHooks) 20
          ComposableSingletons_EditableSliderKt_getLambda__705699693_ComposeLife_ui_mobile_prog
          (initComposeState [(0, .ext (.user .composableSingletonsEditableSlider))]
            endClinit.heap jhLazy) =
          some (lamNeg705, endG1) ∧
        (∃ endG2,
          Jvm.runJvmRes esSingletonHooks 20
            ComposableSingletons_EditableSliderKt_getLambda_1_ComposeLife_ui_mobile_prog
            (initComposeState [(0, .ext (.user .composableSingletonsEditableSlider))]
              endG1.heap endG1.jvmHeap) =
            some (lamNeg705, endG2)) ∧
        (∃ endG3,
          Jvm.runJvmRes (esBaseHooks) 20
            ComposableSingletons_EditableSliderKt_getLambda_264578020_ComposeLife_ui_mobile_prog
            (initComposeState [(0, .ext (.user .composableSingletonsEditableSlider))]
              endG1.heap endG1.jvmHeap) =
            some (lam264, endG3)))) ∧
    (∃ endL1,
      Jvm.runJvmRes (esBaseHooks) 60 ComposableSingletons_EditableSliderKt__get_lambda__705699693__lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 chg)] (controlsLambdaInitHeap)) =
        some (.ext .unitObj, endL1) ∧
      endL1.heap.rootNodes = []) ∧
    (∃ endL2,
      Jvm.runJvmRes (esBaseHooks) 60 ComposableSingletons_EditableSliderKt__get_lambda_264578020__lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 chg)] (controlsLambdaInitHeap)) =
        some (.ext .unitObj, endL2) ∧
      endL2.heap.rootNodes = []) := by
  cases changedActive <;>
    exact ⟨⟨_, rfl⟩, ⟨_, rfl, ⟨_, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-! ### 2. `EditableSliderKt` State Delegate Lambdas & Accessor Bridges (7 `*_prog`s) -/

/-- `rememberEditableSliderState$lambda${1,2,5}` and their synthetic bridge accessors
    `access$rememberEditableSliderState$lambda${1,2,5}` read/write `isFirstFocusedChanged` and
    unwrap the `rememberUpdatedState` holder, with every `access$*` executing its real lifted
    delegate bytecode. -/
theorem editableSliderState_delegates_and_accessors_equiv
    (initFirst newFirst : Bool)
    (lo hi : Int) (transientText nonTransientText : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat) (hasOnFinished : Bool) :
    let (addr, jhObj) := allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished 0
    let c0 := Compose.startRestartGroup {} 0
    let (_, c1) := Compose.allocMutableState c0 (.heapRef addr)
    let hpState : ControlsHeap := { composer := c1, user := default }
    (∃ endSt,
      Jvm.runJvmRes (esBaseHooks) 30 EditableSliderKt_rememberEditableSliderState_lambda_1_prog
        (initComposeState [(0, .ext (.stateRef 0))] (mkIsFirstHeap initFirst)) =
        some (.i32 (if initFirst then 1 else 0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (esBaseHooks) 30 EditableSliderKt_rememberEditableSliderState_lambda_2_prog
        (initComposeState [(0, .ext (.stateRef 0)), (1, .i32 (if newFirst then 1 else 0))]
          (mkIsFirstHeap initFirst)) =
        some (.unit, endSt) ∧
      (Compose.readMutableState endSt.heap.composer 0).map Prod.fst = some (.boxedBool newFirst)) ∧
    (∃ endSt,
      Jvm.runJvmRes (esBaseHooks) 30 EditableSliderKt_rememberEditableSliderState_lambda_5_prog
        (initComposeState [(0, .ext (.stateRef 0))] hpState jhObj) =
        some (.heapRef addr, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes esAccessHooks 40 EditableSliderKt_access_rememberEditableSliderState_lambda_1_prog
        (initComposeState [(0, .ext (.stateRef 0))] (mkIsFirstHeap initFirst)) =
        some (.i32 (if initFirst then 1 else 0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes esAccessHooks 40 EditableSliderKt_access_rememberEditableSliderState_lambda_2_prog
        (initComposeState [(0, .ext (.stateRef 0)), (1, .i32 (if newFirst then 1 else 0))]
          (mkIsFirstHeap initFirst)) =
        some (.unit, endSt) ∧
      (Compose.readMutableState endSt.heap.composer 0).map Prod.fst = some (.boxedBool newFirst)) ∧
    (∃ endSt,
      Jvm.runJvmRes esAccessHooks 40 EditableSliderKt_access_rememberEditableSliderState_lambda_5_prog
        (initComposeState [(0, .ext (.stateRef 0))] hpState jhObj) =
        some (.heapRef addr, endSt)) := by
  cases initFirst <;> cases newFirst <;> cases hasOnFinished <;>
    exact ⟨⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩⟩

/-- `rememberEditableSliderState$lambda$3$0` forwards `(expected, newValue)` directly to
    `onSessionValueChange` and records the exact `SessionValueCommit`. -/
theorem editableSliderState_onSessionValueChange_forwarder_equiv
    (expected newVal : SessionValueModel Int) :
    ∃ endSt,
      Jvm.runJvmRes (esBaseHooks) 30 EditableSliderKt_rememberEditableSliderState_lambda_3_0_prog
        (initComposeState
          [(0, .ext (.user .onSessionValueChangeFn)),
           (1, .ext (.user (.sessionValue expected))),
           (2, .ext (.user (.sessionValue newVal)))]
          (controlsLambdaInitHeap)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.sessionValueCommits = [{ expected := expected, newValue := newVal }] :=
  ⟨_, rfl, rfl⟩

/-! ### 3. `EditableSliderKt$rememberEditableSliderState$editableSliderState$1$1` (10 `*_prog`s) -/

/-- Anonymous object constructor `<init>` populates all 9 fields on the allocated
    `EditableSliderState` instance. -/
theorem editableSliderState_init_equiv
    (lo hi : Int) (transientText nonTransientText : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (hasOnFinished : Bool) (isFirstStateId : Nat) :
    let (addr, jhUninit) := allocUninitEditableSliderState {}
    let finVal : ControlsVal :=
      if hasOnFinished then .ext (.user .onValueChangeFinishedFn) else .null
    ∃ endSt,
      Jvm.runJvmRes (esBaseHooks) 50
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_init_prog
        (initComposeState
          [(0, .heapRef addr), (1, .ext (.user .textToValueFn)),
           (2, .ext (.user (.closedIntRange lo hi))),
           (3, .ext (.user (.textFieldState transientText))),
           (4, .ext (.user (.sessionValueHolder persisted localSessionId))),
           (5, .ext (.user .labelAndValueTextFn)),
           (6, .str nonTransientText),
           (7, .ext (.user .onSessionValueChangeFn)),
           (8, finVal),
           (9, .ext (.stateRef isFirstStateId))]
          (controlsLambdaInitHeap) jhUninit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? addr =
        some (.instance editableSliderStateImplClass
          [("$isFirstFocusedChanged$delegate", .ext (.stateRef isFirstStateId)),
           ("$onValueChangeFinished", finVal),
           ("$onSessionValueChange", .ext (.user .onSessionValueChangeFn)),
           ("$nonTransientValueText", .str nonTransientText),
           ("$labelAndValueText", .ext (.user .labelAndValueTextFn)),
           ("$textFieldSessionValueHolder", .ext (.user (.sessionValueHolder persisted localSessionId))),
           ("$transientTextFieldState", .ext (.user (.textFieldState transientText))),
           ("$valueRange", .ext (.user (.closedIntRange lo hi))),
           ("$textToValue", .ext (.user .textToValueFn))]) := by
  cases hasOnFinished <;> exact ⟨_, rfl, rfl⟩

/-- Exact fast-evaluator lemma for `parseValue_prog` over arbitrary `textToValue`, `lo ≤ hi`,
    and symbolic `text`. -/
theorem es_parseValue_fast
    (textToValue : String → Option Int) (lo hi : Int) (hLoHi : lo ≤ hi)
    (transientText nonTransientText text : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (hasOnFinished : Bool) (isFirstStateId : Nat) (hp : ControlsHeap) :
    let jh := (allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished isFirstStateId).2
    let expectedVal : ControlsVal :=
      match (textToValue text).map (fun v => coerceInInt v lo hi) with
      | some v => .ext (.user (.sliderVal v))
      | none => .null
    Jvm.runJvmResFast (esBaseHooks textToValue) 40
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog 0
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog
      (Jvm.initJvmState [(0, .heapRef 0), (1, .str text)] (.i32 0) hp jh) =
      some (expectedVal,
        ⟨13, [expectedVal], (Jvm.initJvmState [(0, .heapRef 0), (1, .str text)] (.i32 0) hp jh).locals, jh, hp⟩) := by
  dsimp only
  let jh := (allocEditableSliderState {} lo hi transientText nonTransientText
    persisted localSessionId hasOnFinished isFirstStateId).2
  cases hParse : textToValue text with
  | none =>
    have hPre :
        stepControlsUntil (esBaseHooks textToValue) 3 40
          EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog 0
          EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, .str text)] (.i32 0) hp jh) =
        some (37,
          EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog.drop 3,
          ⟨3, [.str text, .ext (.user .textToValueFn)],
            (Jvm.initJvmState [(0, .heapRef 0), (1, .str text)] (.i32 0) hp jh).locals,
            jh, hp⟩) := by
      cases hasOnFinished <;> rfl
    rw [runJvmResFast_of_stepControlsUntil (esBaseHooks textToValue) 3 40 _ 0 _ _ _ _ _ hPre]
    have hDrop3 : EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog.drop 3 =
        .invokeinterface "kotlin/jvm/functions/Function1" "invoke" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog.drop 4 := rfl
    have hStep3 :
        Jvm.stepInstr (esBaseHooks textToValue)
          (.invokeinterface "kotlin/jvm/functions/Function1" "invoke" "(Ljava/lang/Object;)Ljava/lang/Object;")
          ⟨3, [.str text, .ext (.user .textToValueFn)],
            (Jvm.initJvmState [(0, .heapRef 0), (1, .str text)] (.i32 0) hp jh).locals,
            jh, hp⟩ =
        Sum.inl (some ⟨4, [.null],
          (Jvm.initJvmState [(0, .heapRef 0), (1, .str text)] (.i32 0) hp jh).locals,
          jh, hp⟩) := by
      change Sum.inl (some (⟨4, [(match textToValue text with | some v => .ext (.user (.sliderVal v)) | none => .null)],
        (Jvm.initJvmState [(0, .heapRef 0), (1, .str text)] (.i32 0) hp jh).locals, jh, hp⟩ : ControlsState)) = _
      rw [hParse]
    rw [hDrop3]
    have h37 : (36 : Nat) + 1 = 37 := rfl
    rw [← h37]
    rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := esBaseHooks textToValue) rfl (fun h => by cases h.1) hStep3 rfl]
    rfl
  | some v =>
    have hPre :
        stepControlsUntil (esBaseHooks textToValue) 3 40
          EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog 0
          EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, .str text)] (.i32 0) hp jh) =
        some (37,
          EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog.drop 3,
          ⟨3, [.str text, .ext (.user .textToValueFn)],
            (Jvm.initJvmState [(0, .heapRef 0), (1, .str text)] (.i32 0) hp jh).locals,
            jh, hp⟩) := by
      cases hasOnFinished <;> rfl
    rw [runJvmResFast_of_stepControlsUntil (esBaseHooks textToValue) 3 40 _ 0 _ _ _ _ _ hPre]
    have hDrop3 : EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog.drop 3 =
        .invokeinterface "kotlin/jvm/functions/Function1" "invoke" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog.drop 4 := rfl
    have hStep3 :
        Jvm.stepInstr (esBaseHooks textToValue)
          (.invokeinterface "kotlin/jvm/functions/Function1" "invoke" "(Ljava/lang/Object;)Ljava/lang/Object;")
          ⟨3, [.str text, .ext (.user .textToValueFn)],
            (Jvm.initJvmState [(0, .heapRef 0), (1, .str text)] (.i32 0) hp jh).locals,
            jh, hp⟩ =
        Sum.inl (some ⟨4, [.ext (.user (.sliderVal v))],
          (Jvm.initJvmState [(0, .heapRef 0), (1, .str text)] (.i32 0) hp jh).locals,
          jh, hp⟩) := by
      change Sum.inl (some (⟨4, [(match textToValue text with | some x => .ext (.user (.sliderVal x)) | none => .null)],
        (Jvm.initJvmState [(0, .heapRef 0), (1, .str text)] (.i32 0) hp jh).locals, jh, hp⟩ : ControlsState)) = _
      rw [hParse]
    rw [hDrop3]
    have h37 : (36 : Nat) + 1 = 37 := rfl
    rw [← h37]
    rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := esBaseHooks textToValue) rfl (fun h => by cases h.1) hStep3 rfl]
    have hMid :
        stepControlsUntil (esBaseHooks textToValue) 9 36
          EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog 4
          (EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog.drop 4)
          ⟨4, [.ext (.user (.sliderVal v))],
            (Jvm.initJvmState [(0, .heapRef 0), (1, .str text)] (.i32 0) hp jh).locals,
            jh, hp⟩ =
        some (31,
          EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog.drop 9,
          ⟨9, [.ext (.user (.closedIntRange lo hi)), .ext (.user (.sliderVal v))],
            (Jvm.initJvmState [(0, .heapRef 0), (1, .str text)] (.i32 0) hp jh).locals,
            jh, hp⟩) := by
      cases hasOnFinished <;> rfl
    rw [runJvmResFast_of_stepControlsUntil (esBaseHooks textToValue) 9 36 _ 4 _ _ _ _ _ hMid]
    have hDrop9 : EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog.drop 9 =
        .invokestatic "kotlin/ranges/RangesKt" "coerceIn"
          "(Ljava/lang/Comparable;Lkotlin/ranges/ClosedRange;)Ljava/lang/Comparable;" ::
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog.drop 10 := rfl
    have hStep9 :
        Jvm.stepInvokeStaticGeneric (esBaseHooks textToValue)
          ⟨9, [.ext (.user (.closedIntRange lo hi)), .ext (.user (.sliderVal v))],
            (Jvm.initJvmState [(0, .heapRef 0), (1, .str text)] (.i32 0) hp jh).locals, jh, hp⟩
          "kotlin/ranges/RangesKt" "coerceIn"
          "(Ljava/lang/Comparable;Lkotlin/ranges/ClosedRange;)Ljava/lang/Comparable;" =
        Sum.inl (some ⟨10, [.ext (.user (.sliderVal (coerceInInt v lo hi)))],
          (Jvm.initJvmState [(0, .heapRef 0), (1, .str text)] (.i32 0) hp jh).locals, jh, hp⟩) :=
      mkControlsHooks_stepInvokeStatic_coerceIn (esBaseDisp textToValue) hLoHi
    rw [hDrop9]
    have h31 : (30 : Nat) + 1 = 31 := rfl
    rw [← h31]
    rw [Jvm.runJvmResFast_invokestatic_step (esBaseHooks textToValue) hStep9]
    rfl

/-- `parseValue(text)` executes `textToValue(text)?.coerceIn(valueRange)` and matches
    `EditableSliderStateModel.parseValue` universally over symbolic `textToValue`, `lo ≤ hi`,
    and `text`. -/
theorem editableSliderState_parseValue_equiv
    (textToValue : String → Option Int) (lo hi : Int) (hLoHi : lo ≤ hi)
    (transientText nonTransientText text : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (hasOnFinished : Bool) (isFirstStateId : Nat) :
    let (addr, jh) := allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished isFirstStateId
    let m := mkEsModel textToValue lo hi transientText nonTransientText persisted true 1 hasOnFinished
    let expectedVal : ControlsVal :=
      match m.parseValue text with
      | some v => .ext (.user (.sliderVal v))
      | none => .null
    ∃ endSt,
      Jvm.runJvmRes (esBaseHooks textToValue) 40
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog
        (initComposeState [(0, .heapRef addr), (1, .str text)] (controlsLambdaInitHeap) jh) =
        some (expectedVal, endSt) := by
  have h := es_parseValue_fast textToValue lo hi hLoHi transientText nonTransientText text
    persisted localSessionId hasOnFinished isFirstStateId (controlsLambdaInitHeap)
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h⟩

/-- Exact fast-evaluator lemma for `getTransientValue_prog`, delegating to real lifted `parseValue_prog`. -/
theorem es_getTransientValue_fast
    (textToValue : String → Option Int) (lo hi : Int) (hLoHi : lo ≤ hi)
    (transientText nonTransientText : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (hasOnFinished : Bool) (isFirstStateId : Nat) (hp : ControlsHeap) :
    let jh := (allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished isFirstStateId).2
    let m := mkEsModel textToValue lo hi transientText nonTransientText persisted true 1 hasOnFinished
    let expectedVal : ControlsVal :=
      match m.transientValue with
      | some v => .ext (.user (.sliderVal v))
      | none => .null
    Jvm.runJvmResFast (esParseHooks textToValue) 40
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTransientValue_prog 0
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTransientValue_prog
      (Jvm.initJvmState [(0, .heapRef 0)] (.i32 0) hp jh) =
      some (expectedVal,
        ⟨6, [expectedVal], (Jvm.initJvmState [(0, .heapRef 0)] (.i32 0) hp jh).locals, jh, hp⟩) := by
  dsimp only
  let jh := (allocEditableSliderState {} lo hi transientText nonTransientText
    persisted localSessionId hasOnFinished isFirstStateId).2
  let locs := (Jvm.initJvmState [(0, .heapRef 0)] (.i32 0) hp jh).locals
  let expectedVal : ControlsVal :=
    match (textToValue transientText).map (fun v => coerceInInt v lo hi) with
    | some v => .ext (.user (.sliderVal v))
    | none => .null
  have hPre :
      stepControlsUntil (esParseHooks textToValue) 5 40
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTransientValue_prog 0
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTransientValue_prog
        (Jvm.initJvmState [(0, .heapRef 0)] (.i32 0) hp jh) =
      some (35,
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTransientValue_prog.drop 5,
        ⟨5, [.str transientText, .heapRef 0], locs, jh, hp⟩) := by
    cases hasOnFinished <;> rfl
  rw [runJvmResFast_of_stepControlsUntil (esParseHooks textToValue) 5 40 _ 0 _ _ _ _ _ hPre]
  have hDrop5 : EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTransientValue_prog.drop 5 =
      .invokespecial editableSliderStateImplClass "parseValue" "(Ljava/lang/String;)Ljava/lang/Comparable;" ::
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTransientValue_prog.drop 6 := rfl
  have hPv := es_parseValue_fast textToValue lo hi hLoHi transientText nonTransientText transientText
    persisted localSessionId hasOnFinished isFirstStateId hp
  have hDispPv : (esParseDisp textToValue).runStateParseValue [.heapRef 0, .str transientText] jh hp =
      some (some expectedVal, jh, hp) := by
    unfold esParseDisp evalLiftedStatic
    dsimp only [argsToLocalSlots, argsToLocalSlots.go]
    have h1 : (0 : Nat) + 1 = 1 := rfl
    rw [h1, hPv]
  have hStep5 :
      Jvm.stepInvokeSpecialGeneric (esParseHooks textToValue)
        ⟨5, [.str transientText, .heapRef 0], locs, jh, hp⟩
        editableSliderStateImplClass "parseValue" "(Ljava/lang/String;)Ljava/lang/Comparable;" =
      Sum.inl (some ⟨6, [expectedVal], locs, jh, hp⟩) :=
    mkControlsHooks_stepInvokeSpecial_parseValue (esParseDisp textToValue) hDispPv
  rw [hDrop5]
  have h35 : (34 : Nat) + 1 = 35 := rfl
  rw [← h35]
  rw [Jvm.runJvmResFast_invokespecial_step (esParseHooks textToValue) hStep5]
  rfl

/-- `getTransientValue()` delegates to real lifted `parseValue(transientTextFieldState.text.toString())`
    and matches `EditableSliderStateModel.transientValue`. -/
theorem editableSliderState_getTransientValue_equiv
    (textToValue : String → Option Int) (lo hi : Int) (hLoHi : lo ≤ hi)
    (transientText nonTransientText : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (hasOnFinished : Bool) (isFirstStateId : Nat) :
    let (addr, jh) := allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished isFirstStateId
    let m := mkEsModel textToValue lo hi transientText nonTransientText persisted true 1 hasOnFinished
    let expectedVal : ControlsVal :=
      match m.transientValue with
      | some v => .ext (.user (.sliderVal v))
      | none => .null
    ∃ endSt,
      Jvm.runJvmRes (esParseHooks textToValue) 40
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTransientValue_prog
        (initComposeState [(0, .heapRef addr)] (controlsLambdaInitHeap) jh) =
        some (expectedVal, endSt) := by
  have h := es_getTransientValue_fast textToValue lo hi hLoHi transientText nonTransientText
    persisted localSessionId hasOnFinished isFirstStateId (controlsLambdaInitHeap)
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h⟩

/-- Exact fast-evaluator lemma for `getCurrentValue_prog`, delegating to real lifted `getTransientValue_prog`. -/
theorem es_getCurrentValue_fast
    (textToValue : String → Option Int) (lo hi : Int) (hLoHi : lo ≤ hi)
    (transientText nonTransientText : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (hasOnFinished : Bool) (isFirstStateId : Nat) (hp : ControlsHeap) :
    let jh := (allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished isFirstStateId).2
    let m := mkEsModel textToValue lo hi transientText nonTransientText persisted true 1 hasOnFinished
    Jvm.runJvmResFast (esTransientHooks textToValue) 40
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getCurrentValue_prog 0
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getCurrentValue_prog
      (Jvm.initJvmState [(0, .heapRef 0)] (.i32 0) hp jh) =
      some (.ext (.user (.sliderVal m.currentValue)),
        ⟨10, [.ext (.user (.sliderVal m.currentValue))],
          (Jvm.initJvmState [(0, .heapRef 0)] (.i32 0) hp jh).locals, jh, hp⟩) := by
  dsimp only
  let jh := (allocEditableSliderState {} lo hi transientText nonTransientText
    persisted localSessionId hasOnFinished isFirstStateId).2
  let locs := (Jvm.initJvmState [(0, .heapRef 0)] (.i32 0) hp jh).locals
  let m := mkEsModel textToValue lo hi transientText nonTransientText persisted true 1 hasOnFinished
  have hPre :
      stepControlsUntil (esTransientHooks textToValue) 1 40
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getCurrentValue_prog 0
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getCurrentValue_prog
        (Jvm.initJvmState [(0, .heapRef 0)] (.i32 0) hp jh) =
      some (39,
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getCurrentValue_prog.drop 1,
        ⟨1, [.heapRef 0], locs, jh, hp⟩) := rfl
  rw [runJvmResFast_of_stepControlsUntil (esTransientHooks textToValue) 1 40 _ 0 _ _ _ _ _ hPre]
  have hDrop1 : EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getCurrentValue_prog.drop 1 =
      .invokevirtual editableSliderStateImplClass "getTransientValue" "()Ljava/lang/Comparable;" ::
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getCurrentValue_prog.drop 2 := rfl
  have hTr := es_getTransientValue_fast textToValue lo hi hLoHi transientText nonTransientText
    persisted localSessionId hasOnFinished isFirstStateId hp
  let trVal : ControlsVal :=
    match (textToValue transientText).map (fun v => coerceInInt v lo hi) with
    | some v => .ext (.user (.sliderVal v))
    | none => .null
  have hDispTr : (esTransientDisp textToValue).runStateGetTransient [.heapRef 0] jh hp =
      some (some trVal, jh, hp) := by
    unfold esTransientDisp evalLiftedStatic
    dsimp only [argsToLocalSlots, argsToLocalSlots.go]
    rw [hTr]
    rfl
  have hStep1 :
      Jvm.stepInvokeVirtualGeneric (esTransientHooks textToValue)
        ⟨1, [.heapRef 0], locs, jh, hp⟩
        editableSliderStateImplClass "getTransientValue" "()Ljava/lang/Comparable;" =
      Sum.inl (some ⟨2, [trVal], locs, jh, hp⟩) :=
    mkControlsHooks_stepInvokeVirtual_getTransientValue (esTransientDisp textToValue) hDispTr
  rw [hDrop1]
  have h39 : (38 : Nat) + 1 = 39 := rfl
  rw [← h39]
  rw [Jvm.runJvmResFast_invokevirtual_step (esTransientHooks textToValue) hStep1]
  dsimp only [trVal, m, EditableSliderStateModel.currentValue, EditableSliderStateModel.transientValue,
    EditableSliderStateModel.parseValue, mkEsModel]
  cases hParse : textToValue transientText with
  | none =>
    cases hasOnFinished <;> rfl
  | some v =>
    rfl

/-- `getCurrentValue()` delegates to real lifted `getTransientValue()` and falls back to
    `persisted.value` on parse failure, matching `EditableSliderStateModel.currentValue`. -/
theorem editableSliderState_getCurrentValue_equiv
    (textToValue : String → Option Int) (lo hi : Int) (hLoHi : lo ≤ hi)
    (transientText nonTransientText : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (hasOnFinished : Bool) (isFirstStateId : Nat) :
    let (addr, jh) := allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished isFirstStateId
    let m := mkEsModel textToValue lo hi transientText nonTransientText persisted true 1 hasOnFinished
    ∃ endSt,
      Jvm.runJvmRes (esTransientHooks textToValue) 40
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getCurrentValue_prog
        (initComposeState [(0, .heapRef addr)] (controlsLambdaInitHeap) jh) =
        some (.ext (.user (.sliderVal m.currentValue)), endSt) := by
  have h := es_getCurrentValue_fast textToValue lo hi hLoHi transientText nonTransientText
    persisted localSessionId hasOnFinished isFirstStateId (controlsLambdaInitHeap)
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h⟩

/-- Exact fast-evaluator lemma for `isError_prog`, delegating to real lifted `getTransientValue_prog`. -/
theorem es_isError_fast
    (textToValue : String → Option Int) (lo hi : Int) (hLoHi : lo ≤ hi)
    (transientText nonTransientText : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (hasOnFinished : Bool) (isFirstStateId : Nat) (hp : ControlsHeap) :
    let jh := (allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished isFirstStateId).2
    let m := mkEsModel textToValue lo hi transientText nonTransientText persisted true 1 hasOnFinished
    Jvm.runJvmResFast (esTransientHooks textToValue) 40
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_isError_prog 0
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_isError_prog
      (Jvm.initJvmState [(0, .heapRef 0)] (.i32 0) hp jh) =
      some (.i32 (if m.isError then 1 else 0),
        ⟨6, [.i32 (if m.isError then 1 else 0)],
          (Jvm.initJvmState [(0, .heapRef 0)] (.i32 0) hp jh).locals, jh, hp⟩) := by
  dsimp only
  let jh := (allocEditableSliderState {} lo hi transientText nonTransientText
    persisted localSessionId hasOnFinished isFirstStateId).2
  let locs := (Jvm.initJvmState [(0, .heapRef 0)] (.i32 0) hp jh).locals
  let m := mkEsModel textToValue lo hi transientText nonTransientText persisted true 1 hasOnFinished
  have hPre :
      stepControlsUntil (esTransientHooks textToValue) 1 40
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_isError_prog 0
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_isError_prog
        (Jvm.initJvmState [(0, .heapRef 0)] (.i32 0) hp jh) =
      some (39,
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_isError_prog.drop 1,
        ⟨1, [.heapRef 0], locs, jh, hp⟩) := rfl
  rw [runJvmResFast_of_stepControlsUntil (esTransientHooks textToValue) 1 40 _ 0 _ _ _ _ _ hPre]
  have hDrop1 : EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_isError_prog.drop 1 =
      .invokevirtual editableSliderStateImplClass "getTransientValue" "()Ljava/lang/Comparable;" ::
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_isError_prog.drop 2 := rfl
  have hTr := es_getTransientValue_fast textToValue lo hi hLoHi transientText nonTransientText
    persisted localSessionId hasOnFinished isFirstStateId hp
  let trVal : ControlsVal :=
    match (textToValue transientText).map (fun v => coerceInInt v lo hi) with
    | some v => .ext (.user (.sliderVal v))
    | none => .null
  have hDispTr : (esTransientDisp textToValue).runStateGetTransient [.heapRef 0] jh hp =
      some (some trVal, jh, hp) := by
    unfold esTransientDisp evalLiftedStatic
    dsimp only [argsToLocalSlots, argsToLocalSlots.go]
    rw [hTr]
    rfl
  have hStep1 :
      Jvm.stepInvokeVirtualGeneric (esTransientHooks textToValue)
        ⟨1, [.heapRef 0], locs, jh, hp⟩
        editableSliderStateImplClass "getTransientValue" "()Ljava/lang/Comparable;" =
      Sum.inl (some ⟨2, [trVal], locs, jh, hp⟩) :=
    mkControlsHooks_stepInvokeVirtual_getTransientValue (esTransientDisp textToValue) hDispTr
  rw [hDrop1]
  have h39 : (38 : Nat) + 1 = 39 := rfl
  rw [← h39]
  rw [Jvm.runJvmResFast_invokevirtual_step (esTransientHooks textToValue) hStep1]
  dsimp only [trVal, m, EditableSliderStateModel.isError, EditableSliderStateModel.transientValue,
    EditableSliderStateModel.parseValue, mkEsModel]
  clear hStep1 hDispTr hTr hPre hDrop1 h39 trVal m
  rcases Option.eq_none_or_eq_some (textToValue transientText) with hParse | ⟨v, hParse⟩
  · simp only [hParse]; rfl
  · simp only [hParse]; rfl

/-- `isError()` delegates to real lifted `getTransientValue()` and returns `1` iff parse returned
    `none`, matching `EditableSliderStateModel.isError`. -/
theorem editableSliderState_isError_equiv
    (textToValue : String → Option Int) (lo hi : Int) (hLoHi : lo ≤ hi)
    (transientText nonTransientText : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (hasOnFinished : Bool) (isFirstStateId : Nat) :
    let (addr, jh) := allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished isFirstStateId
    let m := mkEsModel textToValue lo hi transientText nonTransientText persisted true 1 hasOnFinished
    ∃ endSt,
      Jvm.runJvmRes (esTransientHooks textToValue) 40
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_isError_prog
        (initComposeState [(0, .heapRef addr)] (controlsLambdaInitHeap) jh) =
        some (.i32 (if m.isError then 1 else 0), endSt) := by
  have h := es_isError_fast textToValue lo hi hLoHi transientText nonTransientText
    persisted localSessionId hasOnFinished isFirstStateId (controlsLambdaInitHeap)
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h⟩

/-- `getTextFieldState()` and `getPlaceholderText()` return the exact transient `TextFieldState`
    and `nonTransientValueText` fields. -/
theorem editableSliderState_textField_and_placeholder_equiv
    (lo hi : Int) (transientText nonTransientText : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (hasOnFinished : Bool) (isFirstStateId : Nat) :
    let (addr, jh) := allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished isFirstStateId
    (∃ endSt,
      Jvm.runJvmRes (esBaseHooks) 20
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTextFieldState_prog
        (initComposeState [(0, .heapRef addr)] (controlsLambdaInitHeap) jh) =
        some (.ext (.user (.textFieldState transientText)), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (esBaseHooks) 20
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getPlaceholderText_prog
        (initComposeState [(0, .heapRef addr)] (controlsLambdaInitHeap) jh) =
        some (.str nonTransientText, endSt)) := by
  cases hasOnFinished <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- `getSliderLabel(composer, changed)` starts/ends its replace group, delegates to real lifted
    `getCurrentValue()`, and returns `labelAndValueText(currentValue)`. -/
theorem editableSliderState_getSliderLabel_equiv
    (textToValue : String → Option Int) (labelAndValueText : Int → String)
    (lo hi : Int) (hLoHi : lo ≤ hi)
    (transientText nonTransientText : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (hasOnFinished : Bool) (isFirstStateId : Nat) :
    let (addr, jh) := allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished isFirstStateId
    let m := mkEsModel textToValue lo hi transientText nonTransientText persisted true 1 hasOnFinished
    ∃ endSt,
      Jvm.runJvmRes (esFullStateHooks textToValue labelAndValueText) 60
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog
        (initComposeState [(0, .heapRef addr), (1, .ext .composer), (2, .i32 0)]
          (controlsLambdaInitHeap) jh) =
        some (.str (labelAndValueText m.currentValue), endSt) := by
  let jh := (allocEditableSliderState {} lo hi transientText nonTransientText
    persisted localSessionId hasOnFinished isFirstStateId).2
  let hp0 := controlsLambdaInitHeap
  let hpAt16 : ControlsHeap :=
    { hp0 with composer := Compose.startReplaceGroup (fun _ _ => false) hp0.composer 1964201448 }
  let locs := (Jvm.initJvmState [(0, .heapRef 0), (1, .ext .composer), (2, .i32 0)] (.i32 0) hp0 jh).locals
  have hPre :
      stepControlsUntil (esFullStateHooks textToValue labelAndValueText) 16 60
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog 0
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .ext .composer), (2, .i32 0)] (.i32 0) hp0 jh) =
      some (49,
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog.drop 16,
        ⟨16, [.heapRef 0, .ext (.user .labelAndValueTextFn)], locs, jh, hpAt16⟩) := by
    cases hasOnFinished <;> rfl
  have hDrop16 : EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog.drop 16 =
      .invokevirtual editableSliderStateImplClass "getCurrentValue" "()Ljava/lang/Comparable;" ::
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog.drop 17 := rfl
  have hCur := es_getCurrentValue_fast textToValue lo hi hLoHi transientText nonTransientText
    persisted localSessionId hasOnFinished isFirstStateId hpAt16
  let m := mkEsModel textToValue lo hi transientText nonTransientText persisted true 1 hasOnFinished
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
          locs, jh, hpAt16⟩).map Prod.fst =
      some (.str (labelAndValueText m.currentValue)) := rfl
  have hRun :
      (Jvm.runJvmResFast (esFullStateHooks textToValue labelAndValueText) 60
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog 0
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .ext .composer), (2, .i32 0)] (.i32 0) hp0 jh)).map Prod.fst =
      some (.str (labelAndValueText m.currentValue)) := by
    rw [runJvmResFast_of_stepControlsUntil (esFullStateHooks textToValue labelAndValueText) 16 60 _ 0 _ _ _ _ _ hPre]
    rw [hDrop16]
    have h49 : (48 : Nat) + 1 = 49 := rfl
    rw [← h49]
    rw [Jvm.runJvmResFast_invokevirtual_step (esFullStateHooks textToValue labelAndValueText) hStep16]
    exact hTail
  cases hr : Jvm.runJvmResFast (esFullStateHooks textToValue labelAndValueText) 60
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog 0
      EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog
      (Jvm.initJvmState [(0, .heapRef 0), (1, .ext .composer), (2, .i32 0)] (.i32 0) hp0 jh) with
  | none => simp [hr] at hRun
  | some p =>
    rcases p with ⟨r, endSt⟩
    simp only [hr, Option.map_some, Option.some.injEq] at hRun
    subst hRun
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr⟩

/-- `onSliderValueChange(value)` generates two fresh UUIDs and commits
    `(persisted, SessionValue(nextUuid, nextUuid + 1, value))`, matching
    `EditableSliderStateModel.onSliderValueChange`. -/
theorem editableSliderState_onSliderValueChange_equiv
    (lo hi newVal : Int) (transientText nonTransientText : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (hasOnFinished : Bool) (nextUuid : Nat) :
    let (addr, jh) := allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished 0
    let m := mkEsModel (fun _ => none) lo hi transientText nonTransientText persisted true nextUuid hasOnFinished
    let m' := m.onSliderValueChange newVal
    ∃ endSt,
      Jvm.runJvmRes (esBaseHooks) 40
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onSliderValueChange_prog
        (initComposeState [(0, .heapRef addr), (1, .ext (.user (.sliderVal newVal)))]
          (controlsLambdaInitHeap { nextUuid := nextUuid }) jh) =
        some (.unit, endSt) ∧
      endSt.heap.user.sessionValueCommits = m'.commits ∧
      endSt.heap.user.nextUuid = m'.nextUuid := by
  cases hasOnFinished <;> exact ⟨_, rfl, rfl, rfl⟩

/-- `onTextFieldFocusChanged(focusState)` executes real lifted `access$lambda$1`,
    `getCurrentValue()` (when committing), and `access$lambda$2`, matching
    `EditableSliderStateModel.onTextFieldFocusChanged` universally across all 8 combinations of
    `(isFirst, isFocused, hasOnFinished)` and symbolic `textToValue`, `lo ≤ hi`, `persisted`,
    and `nextUuid`. -/
theorem editableSliderState_onTextFieldFocusChanged_equiv
    (textToValue : String → Option Int) (lo hi : Int) (hLoHi : lo ≤ hi)
    (transientText nonTransientText : String)
    (persisted : SessionValueModel Int) (localSessionId : Nat)
    (isFirst isFocused hasOnFinished : Bool) (nextUuid : Nat) :
    let (addr, jh) := allocEditableSliderState {} lo hi transientText nonTransientText
      persisted localSessionId hasOnFinished 0
    let m := mkEsModel textToValue lo hi transientText nonTransientText
      persisted isFirst nextUuid hasOnFinished
    let m' := m.onTextFieldFocusChanged isFocused
    ∃ endSt,
      Jvm.runJvmRes (esFullStateHooks textToValue) 80
        EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onTextFieldFocusChanged_prog
        (initComposeState [(0, .heapRef addr), (1, .ext (.user (.focusState isFocused)))]
          (mkIsFirstHeap isFirst nextUuid) jh) =
        some (.unit, endSt) ∧
      endSt.heap.user.sessionValueCommits = m'.commits ∧
      endSt.heap.user.finishedCalls = m'.finishedCount ∧
      endSt.heap.user.nextUuid = m'.nextUuid ∧
      (Compose.readMutableState endSt.heap.composer 0).map Prod.fst =
        some (.boxedBool m'.isFirstFocusedChanged) := by
  cases isFirst with
  | true =>
    cases isFocused <;> cases hasOnFinished <;>
      exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    cases isFocused with
    | true =>
      cases hasOnFinished <;>
        exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
    | false =>
      let jh := (allocEditableSliderState {} lo hi transientText nonTransientText
        persisted localSessionId hasOnFinished 0).2
      let hp0 := mkIsFirstHeap false nextUuid
      let compAfterRead : Compose.ComposerModel ControlsVal :=
        match Compose.readMutableState hp0.composer 0 with
        | some (_, c') => c'
        | none => hp0.composer
      let hpAt22 : ControlsHeap :=
        { hp0 with
          composer := compAfterRead
          user := { hp0.user with nextUuid := nextUuid + 2 } }
      let locs := (Jvm.initJvmState [(0, .heapRef 0), (1, .ext (.user (.focusState false)))]
        (.i32 0) hp0 jh).locals
      have hPre :
          stepControlsUntil (esFullStateHooks textToValue) 22 80
            EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onTextFieldFocusChanged_prog 0
            EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onTextFieldFocusChanged_prog
            (Jvm.initJvmState [(0, .heapRef 0), (1, .ext (.user (.focusState false)))] (.i32 0) hp0 jh) =
          some (58,
            EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onTextFieldFocusChanged_prog.drop 22,
            ⟨22,
              [.heapRef 0, .ext (.user (.uuid (nextUuid + 1))), .ext (.user (.uuid nextUuid)),
               .allocRef "com/alexvanyo/composelife/sessionvalue/SessionValue",
               .allocRef "com/alexvanyo/composelife/sessionvalue/SessionValue",
               .ext (.user (.sessionValue persisted)),
               .ext (.user .onSessionValueChangeFn)],
              locs, jh, hpAt22⟩) := by
        cases hasOnFinished <;> rfl
      have hDrop22 :
          EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onTextFieldFocusChanged_prog.drop 22 =
          .invokevirtual editableSliderStateImplClass "getCurrentValue" "()Ljava/lang/Comparable;" ::
          EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onTextFieldFocusChanged_prog.drop 23 := rfl
      have hCur := es_getCurrentValue_fast textToValue lo hi hLoHi transientText nonTransientText
        persisted localSessionId hasOnFinished 0 hpAt22
      let m := mkEsModel textToValue lo hi transientText nonTransientText
        persisted false nextUuid hasOnFinished
      let m' := m.onTextFieldFocusChanged false
      let stkRest : List ControlsVal :=
        [.ext (.user (.uuid (nextUuid + 1))), .ext (.user (.uuid nextUuid)),
         .allocRef "com/alexvanyo/composelife/sessionvalue/SessionValue",
         .allocRef "com/alexvanyo/composelife/sessionvalue/SessionValue",
         .ext (.user (.sessionValue persisted)),
         .ext (.user .onSessionValueChangeFn)]
      have hDispCur : (esFullStateDisp textToValue).runStateGetCurrent [.heapRef 0] jh hpAt22 =
          some (some (.ext (.user (.sliderVal m.currentValue))), jh, hpAt22) := by
        unfold esFullStateDisp evalLiftedStatic
        dsimp only [argsToLocalSlots, argsToLocalSlots.go]
        rw [hCur]
        rfl
      have hStep22 :
          Jvm.stepInvokeVirtualGeneric (esFullStateHooks textToValue)
            ⟨22, .heapRef 0 :: stkRest, locs, jh, hpAt22⟩
            editableSliderStateImplClass "getCurrentValue" "()Ljava/lang/Comparable;" =
          Sum.inl (some ⟨23, .ext (.user (.sliderVal m.currentValue)) :: stkRest, locs, jh, hpAt22⟩) :=
        mkControlsHooks_stepInvokeVirtual_getCurrentValue (esFullStateDisp textToValue) hDispCur
      have hTail :
          (Jvm.runJvmResFast (esFullStateHooks textToValue) 57
            EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onTextFieldFocusChanged_prog 23
            (EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onTextFieldFocusChanged_prog.drop 23)
            ⟨23, .ext (.user (.sliderVal m.currentValue)) :: stkRest, locs, jh, hpAt22⟩).map
            (fun p => (p.1, p.2.heap.user.sessionValueCommits, p.2.heap.user.finishedCalls,
              p.2.heap.user.nextUuid, (Compose.readMutableState p.2.heap.composer 0).map Prod.fst)) =
          some (.unit, m'.commits, m'.finishedCount, m'.nextUuid,
            some (.boxedBool m'.isFirstFocusedChanged)) := by
        cases hasOnFinished <;> rfl
      have hRun :
          (Jvm.runJvmResFast (esFullStateHooks textToValue) 80
            EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onTextFieldFocusChanged_prog 0
            EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onTextFieldFocusChanged_prog
            (Jvm.initJvmState [(0, .heapRef 0), (1, .ext (.user (.focusState false)))] (.i32 0) hp0 jh)).map
            (fun p => (p.1, p.2.heap.user.sessionValueCommits, p.2.heap.user.finishedCalls,
              p.2.heap.user.nextUuid, (Compose.readMutableState p.2.heap.composer 0).map Prod.fst)) =
          some (.unit, m'.commits, m'.finishedCount, m'.nextUuid,
            some (.boxedBool m'.isFirstFocusedChanged)) := by
        rw [runJvmResFast_of_stepControlsUntil (esFullStateHooks textToValue) 22 80 _ 0 _ _ _ _ _ hPre]
        rw [hDrop22]
        have h58 : (57 : Nat) + 1 = 58 := rfl
        rw [← h58]
        rw [Jvm.runJvmResFast_invokevirtual_step (esFullStateHooks textToValue) hStep22]
        exact hTail
      cases hr : Jvm.runJvmResFast (esFullStateHooks textToValue) 80
          EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onTextFieldFocusChanged_prog 0
          EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onTextFieldFocusChanged_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, .ext (.user (.focusState false)))] (.i32 0) hp0 jh) with
      | none => rw [hr] at hRun; cases hRun
      | some p =>
        rcases p with ⟨r, endSt⟩
        rw [hr] at hRun
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hRun
        rcases hRun with ⟨rfl, hc, hf, hu, hb⟩
        exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hc, hf, hu, hb⟩

end UiMobile.KotlinJvmVerification

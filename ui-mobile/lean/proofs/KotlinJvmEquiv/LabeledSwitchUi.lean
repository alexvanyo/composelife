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
import models.LabeledSwitchUiModel
import theorems.LabeledSwitchUiModelTheorems

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.LabeledSwitchUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- Domain extension for `LabeledSwitchKt`. -/
inductive LabeledSwitchUserExt where
  | semanticsReceiver
  deriving DecidableEq, Repr, Inhabited

abbrev LabeledSwitchExt := ComposeExt LabeledSwitchUserExt
abbrev LabeledSwitchHeap := ComposeHeap LabeledSwitchUserExt Unit
abbrev LabeledSwitchVal := Jvm.JvmVal LabeledSwitchExt

def lsLam10Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt.LabeledSwitch$lambda$1$0:(Ljava/lang/String;Landroidx/compose/ui/semantics/SemanticsPropertyReceiver;)Lkotlin/Unit;"

def lsLam3Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt.LabeledSwitch$lambda$3:(Ljava/lang/String;ZLkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;ZLandroidx/compose/foundation/interaction/MutableInteractionSource;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

def lsRestartProg (target : String) : Option (List Jvm.JvmInstr) :=
  if target == lsLam3Sig then some LabeledSwitchKt_LabeledSwitch_lambda_3_prog else none

def lsInitState (label : String) (checked enabled : Bool)
    (hp : LabeledSwitchHeap := { user := () })
    (jh : Jvm.JvmHeap LabeledSwitchExt := {}) :
    Jvm.JvmState LabeledSwitchExt LabeledSwitchHeap :=
  initComposeState
    [(0, .str label), (1, .i32 (if checked then 1 else 0)),
     (2, .ext (.lambda "onCheckedChange" 0)), (3, .ext (.modifier [])),
     (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
     (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
    hp jh

/-- Compose JVM hooks for `LabeledSwitchKt`, capturing exact `recordRecompose` arguments. -/
def labeledSwitchHooks : Jvm.JvmHooks LabeledSwitchExt LabeledSwitchHeap :=
  mkComposeHooks
    (descArity := liftedDescArity)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt", "LabeledSwitch" =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | _, _ => none)

private theorem labeledSwitch_ui_ff (label : String) :
    runComposeUi labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog
      (lsInitState label false false) =
      some (.unit, labeledSwitchUi label false false "onCheckedChange" lsLam10Sig, false, true) := rfl

private theorem labeledSwitch_ui_ft (label : String) :
    runComposeUi labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog
      (lsInitState label false true) =
      some (.unit, labeledSwitchUi label false true "onCheckedChange" lsLam10Sig, false, true) := rfl

private theorem labeledSwitch_ui_tf (label : String) :
    runComposeUi labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog
      (lsInitState label true false) =
      some (.unit, labeledSwitchUi label true false "onCheckedChange" lsLam10Sig, false, true) := rfl

private theorem labeledSwitch_ui_tt (label : String) :
    runComposeUi labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog
      (lsInitState label true true) =
      some (.unit, labeledSwitchUi label true true "onCheckedChange" lsLam10Sig, false, true) := rfl

/-- UI Theorem 1: `LabeledSwitch` emits the exact synchronized `Row(toggleable + clearAndSetSemantics)` +
    `Text` + `Switch` UI tree for ALL symbolic `label : String` and all `(checked, enabled)` combinations. -/
theorem labeledSwitch_ui_tree_equiv (label : String) (checked enabled : Bool) :
    ∃ endSt,
      Jvm.runJvmRes labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog
        (lsInitState label checked enabled) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        labeledSwitchUi label checked enabled "onCheckedChange" lsLam10Sig ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases checked with
  | false =>
    cases enabled with
    | false => exact runComposeUi_ui_and_updateScope (sk := false) rfl (labeledSwitch_ui_ff label)
    | true => exact runComposeUi_ui_and_updateScope (sk := false) rfl (labeledSwitch_ui_ft label)
  | true =>
    cases enabled with
    | false => exact runComposeUi_ui_and_updateScope (sk := false) rfl (labeledSwitch_ui_tf label)
    | true => exact runComposeUi_ui_and_updateScope (sk := false) rfl (labeledSwitch_ui_tt label)

private def lsTraceHeap : LabeledSwitchHeap :=
  { composer := { traceEnabled := true }, user := () }

private theorem labeledSwitch_trace_ff (label : String) :
    runComposeUi labeledSwitchHooks 620 LabeledSwitchKt_LabeledSwitch_prog
      (lsInitState label false false lsTraceHeap) =
      some (.unit, labeledSwitchUi label false false "onCheckedChange" lsLam10Sig, false, true) := rfl

private theorem labeledSwitch_trace_ft (label : String) :
    runComposeUi labeledSwitchHooks 620 LabeledSwitchKt_LabeledSwitch_prog
      (lsInitState label false true lsTraceHeap) =
      some (.unit, labeledSwitchUi label false true "onCheckedChange" lsLam10Sig, false, true) := rfl

private theorem labeledSwitch_trace_tf (label : String) :
    runComposeUi labeledSwitchHooks 620 LabeledSwitchKt_LabeledSwitch_prog
      (lsInitState label true false lsTraceHeap) =
      some (.unit, labeledSwitchUi label true false "onCheckedChange" lsLam10Sig, false, true) := rfl

private theorem labeledSwitch_trace_tt (label : String) :
    runComposeUi labeledSwitchHooks 620 LabeledSwitchKt_LabeledSwitch_prog
      (lsInitState label true true lsTraceHeap) =
      some (.unit, labeledSwitchUi label true true "onCheckedChange" lsLam10Sig, false, true) := rfl

/-- UI Theorem 1b: `LabeledSwitch` with `traceEnabled = true` exercises `traceEventStart`/`traceEventEnd`
    and emits the exact same synchronized UI tree. -/
theorem labeledSwitch_traceEnabled_ui_equiv (label : String) (checked enabled : Bool) :
    let hpTrace : LabeledSwitchHeap := { composer := { traceEnabled := true }, user := () }
    ∃ endSt,
      Jvm.runJvmRes labeledSwitchHooks 620 LabeledSwitchKt_LabeledSwitch_prog
        (lsInitState label checked enabled hpTrace) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        labeledSwitchUi label checked enabled "onCheckedChange" lsLam10Sig ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases checked with
  | false =>
    cases enabled with
    | false => exact runComposeUi_ui_and_updateScope (sk := false) rfl (labeledSwitch_trace_ff label)
    | true => exact runComposeUi_ui_and_updateScope (sk := false) rfl (labeledSwitch_trace_ft label)
  | true =>
    cases enabled with
    | false => exact runComposeUi_ui_and_updateScope (sk := false) rfl (labeledSwitch_trace_tf label)
    | true => exact runComposeUi_ui_and_updateScope (sk := false) rfl (labeledSwitch_trace_tt label)

/-- UI Theorem 2: `clearAndSetSemantics` lambda (`lambda$1$0`) sets `contentDescription = label`,
    and `updateScope` (`lambda$3`) re-invokes `LabeledSwitch` forwarding exact parameters,
    `updateChangedFlags(changed ||| 1)`, and `$default`. -/
theorem labeledSwitch_semantics_and_recompose_equiv
    (label : String) (checked enabled : Bool) (changed defMask : UInt32) :
    (∃ endSt,
      Jvm.runJvmRes labeledSwitchHooks 20 LabeledSwitchKt_LabeledSwitch_lambda_1_0_prog
        (initComposeState [(0, .str label), (1, .ext (.user .semanticsReceiver))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.contentDesc = some label) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSwitchHooks 30 LabeledSwitchKt_LabeledSwitch_lambda_3_prog
        (initComposeState
          [(0, .str label), (1, .i32 (if checked then 1 else 0)), (2, .ext (.lambda "onCheckedChange" 0)),
           (3, .ext (.modifier [])), (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
           (6, .i32 changed), (7, .i32 defMask), (8, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.str label, .i32 (if checked then 1 else 0), .ext (.lambda "onCheckedChange" 0),
          .ext (.modifier []), .i32 (if enabled then 1 else 0), .ext .interactionSource,
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

end UiMobile.KotlinJvmVerification

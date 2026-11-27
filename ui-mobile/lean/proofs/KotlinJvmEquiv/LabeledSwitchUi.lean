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

/-- Domain heap tracking `clearAndSetSemantics` contentDescription and recompositions. -/
structure LabeledSwitchUserHeap where
  contentDesc : Option String := none
  recomposeCalls : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev LabeledSwitchExt := ComposeExt LabeledSwitchUserExt
abbrev LabeledSwitchHeap := ComposeHeap LabeledSwitchUserExt LabeledSwitchUserHeap
abbrev LabeledSwitchVal := Jvm.JvmVal LabeledSwitchExt

private def lsLam10Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt.LabeledSwitch$lambda$1$0:(Ljava/lang/String;Landroidx/compose/ui/semantics/SemanticsPropertyReceiver;)Lkotlin/Unit;"

private def lsLam3Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt.LabeledSwitch$lambda$3:(Ljava/lang/String;ZLkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;ZLandroidx/compose/foundation/interaction/MutableInteractionSource;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def lsUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt", "LabeledSwitch" => some 9
  | "LambdaMetafactory", m =>
    if m == lsLam10Sig then some 1
    else if m == lsLam3Sig then some 8
    else none
  | _, _ => none

/-- Compose JVM hooks for `LabeledSwitchKt`. -/
def labeledSwitchHooks : Jvm.JvmHooks LabeledSwitchExt LabeledSwitchHeap :=
  mkComposeHooks
    (userArity := lsUserArity)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/ui/semantics/SemanticsPropertiesKt", "setContentDescription", [_, .str desc] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with contentDesc := some desc } })
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt", "LabeledSwitch", _ =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | _, _, _ => none)

/-- UI Theorem 1: `LabeledSwitch` emits the exact synchronized `Row(toggleable + clearAndSetSemantics)` +
    `Text` + `Switch` UI tree for all `(checked, enabled)` combinations. -/
theorem labeledSwitch_ui_tree_equiv (checked enabled : Bool) :
    ∃ endSt,
      Jvm.runJvmRes labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog
        (initComposeState
          [(0, .str "Setting Label"), (1, .i32 (if checked then 1 else 0)),
           (2, .ext (.lambda "onCheckedChange" 0)), (3, .ext (.modifier [])),
           (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        labeledSwitchUi "Setting Label" checked enabled "onCheckedChange" lsLam10Sig ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases checked <;> cases enabled <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

/-- UI Theorem 2: `clearAndSetSemantics` lambda (`lambda$1$0`) sets `contentDescription = label`,
    and `updateScope` (`lambda$3`) re-invokes `LabeledSwitch`. -/
theorem labeledSwitch_semantics_and_recompose_equiv (label : String) :
    (∃ endSt,
      Jvm.runJvmRes labeledSwitchHooks 20 LabeledSwitchKt_LabeledSwitch_lambda_1_0_prog
        (initComposeState [(0, .str label), (1, .ext (.user .semanticsReceiver))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.contentDesc = some label) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSwitchHooks 30 LabeledSwitchKt_LabeledSwitch_lambda_3_prog
        (initComposeState
          [(0, .str label), (1, .i32 1), (2, .ext (.lambda "onCheckedChange" 0)),
           (3, .ext (.modifier [])), (4, .i32 1), (5, .ext .interactionSource),
           (6, .i32 0), (7, .i32 0), (8, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

end UiMobile.KotlinJvmVerification

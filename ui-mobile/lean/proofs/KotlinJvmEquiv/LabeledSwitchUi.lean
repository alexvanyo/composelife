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

private def lsLam10Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt.LabeledSwitch$lambda$1$0:(Ljava/lang/String;Landroidx/compose/ui/semantics/SemanticsPropertyReceiver;)Lkotlin/Unit;"

private def lsLam3Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt.LabeledSwitch$lambda$3:(Ljava/lang/String;ZLkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;ZLandroidx/compose/foundation/interaction/MutableInteractionSource;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def lsRestartProg (target : String) : Option (List Jvm.JvmInstr) :=
  if target == lsLam3Sig then some LabeledSwitchKt_LabeledSwitch_lambda_3_prog else none

private def lsInitState (checked enabled : Bool) (hp : LabeledSwitchHeap := { user := () })
    (jh : Jvm.JvmHeap LabeledSwitchExt := {}) :
    Jvm.JvmState LabeledSwitchExt LabeledSwitchHeap :=
  initComposeState
    [(0, .str "Setting Label"), (1, .i32 (if checked then 1 else 0)),
     (2, .ext (.lambda "onCheckedChange" 0)), (3, .ext (.modifier [])),
     (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
     (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
    hp jh

/-- Compose JVM hooks for `LabeledSwitchKt`. -/
def labeledSwitchHooks : Jvm.JvmHooks LabeledSwitchExt LabeledSwitchHeap :=
  mkComposeHooks
    (descArity := liftedDescArity)
    (userInvokeStatic := fun st cls method _ _ =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt", "LabeledSwitch" =>
        some (none, st.jvmHeap, recordRecompose st.heap)
      | _, _ => none)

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
      endSt.heap.contentDesc = some label) ∧
    (∃ endSt,
      Jvm.runJvmRes labeledSwitchHooks 30 LabeledSwitchKt_LabeledSwitch_lambda_3_prog
        (initComposeState
          [(0, .str label), (1, .i32 1), (2, .ext (.lambda "onCheckedChange" 0)),
           (3, .ext (.modifier [])), (4, .i32 1), (5, .ext .interactionSource),
           (6, .i32 0), (7, .i32 0), (8, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

private def lsRunLifecycle (checked enabled : Bool) :
    Option (LabeledSwitchVal × List UiNode × LabeledSwitchVal × Bool × List UiNode ×
      LabeledSwitchVal × Bool × List UiNode × LabeledSwitchVal × Nat) :=
  match Jvm.runJvmResFast labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog 0
      LabeledSwitchKt_LabeledSwitch_prog (lsInitState checked enabled) with
  | none => none
  | some (r1, st1) =>
    match Jvm.runJvmResFast labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog 0
        LabeledSwitchKt_LabeledSwitch_prog (lsInitState checked enabled (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => none
    | some (r2, st2) =>
      match Jvm.runJvmResFast labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog 0
          LabeledSwitchKt_LabeledSwitch_prog
          (lsInitState (!checked) enabled (beginRecomposeHeap st2.heap) st2.jvmHeap) with
      | none => none
      | some (r3, st3) =>
        match recomposeComposeUi labeledSwitchHooks lsRestartProg 30 st3 with
        | none => none
        | some (r4, st4) =>
          some (r1, st1.heap.rootNodes, r2, st2.heap.skipped, st2.heap.rootNodes, r3, st3.heap.skipped,
            st3.heap.rootNodes, r4, st4.heap.recomposeCalls)

/-- UI Theorem 3: Full 4-pass `@Composable` lifecycle & slot-table recomposition proof for `LabeledSwitch`:
    1. Initial composition emits `labeledSwitchUi ... checked enabled` and populates the slot table.
    2. Unchanged recomposition via `beginRecomposeHeap` hits stored slots and skips (`skipped = true, rootNodes = []`).
    3. Changed-parameter recomposition (`!checked`) detects the slot change, reuses remembered slots, and emits
       the updated `labeledSwitchUi ... (!checked) enabled` tree.
    4. Replaying the registered `ScopeUpdateScope` closure via `recomposeComposeUi` executes the lifted
       `LabeledSwitch$lambda$3` restart bytecode (`updateChangedFlags` + re-invocation). -/
theorem labeledSwitch_recomposition_lifecycle_equiv (checked enabled : Bool) :
    ∃ st1 st2 st3 st4,
      Jvm.runJvmRes labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog (lsInitState checked enabled) =
        some (.unit, st1) ∧
      st1.heap.rootNodes = labeledSwitchUi "Setting Label" checked enabled "onCheckedChange" lsLam10Sig ∧
      Jvm.runJvmRes labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog
        (lsInitState checked enabled (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] ∧
      Jvm.runJvmRes labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog
        (lsInitState (!checked) enabled (beginRecomposeHeap st2.heap) st2.jvmHeap) = some (.unit, st3) ∧
      st3.heap.skipped = false ∧
      st3.heap.rootNodes = labeledSwitchUi "Setting Label" (!checked) enabled "onCheckedChange" lsLam10Sig ∧
      recomposeComposeUi labeledSwitchHooks lsRestartProg 30 st3 = some (.ext .unitObj, st4) ∧
      st4.heap.recomposeCalls = 1 := by
  have heval : lsRunLifecycle checked enabled =
      some (.unit, labeledSwitchUi "Setting Label" checked enabled "onCheckedChange" lsLam10Sig,
        .unit, true, [],
        .unit, false, labeledSwitchUi "Setting Label" (!checked) enabled "onCheckedChange" lsLam10Sig,
        .ext .unitObj, 1) := by
    cases checked <;> cases enabled <;> rfl
  unfold lsRunLifecycle at heval
  cases h1 : Jvm.runJvmResFast labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog 0
      LabeledSwitchKt_LabeledSwitch_prog (lsInitState checked enabled) with
  | none => simp [h1] at heval
  | some p1 =>
    cases p1 with
    | mk r1 st1 =>
      simp only [h1] at heval
      cases h2 : Jvm.runJvmResFast labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog 0
          LabeledSwitchKt_LabeledSwitch_prog (lsInitState checked enabled (beginRecomposeHeap st1.heap) st1.jvmHeap) with
      | none => simp [h2] at heval
      | some p2 =>
        cases p2 with
        | mk r2 st2 =>
          simp only [h2] at heval
          cases h3 : Jvm.runJvmResFast labeledSwitchHooks 600 LabeledSwitchKt_LabeledSwitch_prog 0
              LabeledSwitchKt_LabeledSwitch_prog
              (lsInitState (!checked) enabled (beginRecomposeHeap st2.heap) st2.jvmHeap) with
          | none => simp [h3] at heval
          | some p3 =>
            cases p3 with
            | mk r3 st3 =>
              simp only [h3] at heval
              cases h4 : recomposeComposeUi labeledSwitchHooks lsRestartProg 30 st3 with
              | none => simp [h4] at heval
              | some p4 =>
                cases p4 with
                | mk r4 st4 =>
                  simp only [h4, Option.some.injEq, Prod.mk.injEq] at heval
                  rcases heval with ⟨rfl, hn1, rfl, hsk2, hn2, rfl, hsk3, hn3, rfl, hrc4⟩
                  exact ⟨st1, st2, st3, st4,
                    Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1, hn1,
                    Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h2, hsk2, hn2,
                    Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h3, hsk3, hn3,
                    h4, hrc4⟩

end UiMobile.KotlinJvmVerification

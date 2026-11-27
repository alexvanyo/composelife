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
import models.AnimatedVisibilityUiModel
import theorems.AnimatedVisibilityUiModelTheorems

namespace UiCommon.KotlinJvmVerification
open UiCommon.KotlinJvmBytecode
open UiCommon.AnimatedVisibilityUiModel
open ComposeJvm

set_option maxRecDepth 8000

/-- Domain extension for `AnimatedVisibilityKt` Compose UI bytecode verification. -/
inductive AvUserExt where
  | targetState (visible : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap for `AnimatedVisibilityKt`: tracks content emission & recompose calls. -/
structure AvUserHeap where
  contentNodes : List UiNode := [.text "child" []]
  recomposeCalls : Nat := 0
  deriving BEq, Repr, Inhabited

abbrev AvExt := ComposeExt AvUserExt
abbrev AvHeap := ComposeHeap AvUserExt AvUserHeap
abbrev AvVal := Jvm.JvmVal AvExt
abbrev AvState := Jvm.JvmState AvExt AvHeap

/-- Base (non-recursive) hooks for executing `AnimatedVisibilityKt` inner lambdas (`lambda$0`, `lambda$2`)
    and recomposition lambdas (`lambda$1`, `lambda$3`). -/
def avLeafHooks : Jvm.JvmHooks AvExt AvHeap :=
  mkComposeHooks
    (invokeComposableLambda := fun target _ _ jh hp =>
      if target == "contentSlot" then
        some (jh, hp.user.contentNodes.foldl emitNode hp)
      else some (jh, hp))
    (userInvokeStatic := fun st cls method _ _ =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt", "AnimatedVisibility" =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | _, _ => none)

private def avLambda0Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt.AnimatedVisibility$lambda$0:(Lkotlin/jvm/functions/Function2;ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def avLambda2Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt.AnimatedVisibility$lambda$2:(Lkotlin/jvm/functions/Function2;ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def avLambda1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt.AnimatedVisibility$lambda$1:(Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/Alignment;Landroidx/compose/animation/core/FiniteAnimationSpec;Lkotlin/jvm/functions/Function2;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def avLambda3Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt.AnimatedVisibility$lambda$3:(Landroidx/compose/foundation/layout/ColumnScope;Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/Alignment;Landroidx/compose/animation/core/FiniteAnimationSpec;Lkotlin/jvm/functions/Function2;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def avUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt", "AnimatedContent" => some 13
  | "LambdaMetafactory", m =>
    if m == avLambda0Sig || m == avLambda2Sig then some 1
    else if m == avLambda1Sig then some 7
    else if m == avLambda3Sig then some 8
    else none
  | _, _ => none

/-- Compositional outer hooks for `AnimatedVisibility` and `ColumnScope.AnimatedVisibility`.
    `runInner` is parameterized so outer bytecode reduces in O(1) without nested kernel reduction,
    and is instantiated with the real lifted inner `*_prog` execution in the end-to-end theorems. -/
def avOuterHooks (runInner : String → Bool → List UiNode) : Jvm.JvmHooks AvExt AvHeap :=
  mkComposeHooks
    (userArity := avUserArity)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt", "AnimatedContent",
          [.ext (.user (.targetState vis)), modVal, _, _, _, _, _, _, _, lamVal, _, _, _] =>
        let target := match lamVal with | .ext (.composableLambda _ t _) => t | _ => ""
        let node := UiNode.animatedVisibility vis (extractMods modVal) (runInner target vis)
        some (none, st.jvmHeap, emitNode st.heap node)
      | _, _, _ => none)

/-- Actual lifted execution of `AnimatedVisibility`'s inner composable lambda (`lambda$0` or `lambda$2`). -/
def avExecInnerLambda (contentNodes : List UiNode) (target : String) (vis : Bool) : List UiNode :=
  if target == avLambda0Sig then
    match Jvm.runJvmRes avLeafHooks 100 AnimatedVisibilityKt_AnimatedVisibility_lambda_0_prog
        (initComposeState
          [(0, .ext (.lambda "contentSlot" 0)), (1, .i32 (if vis then 1 else 0)),
           (2, .ext .composer), (3, .i32 0)]
          { user := { contentNodes := contentNodes } }) with
    | some (_, endSt) => endSt.heap.rootNodes
    | none => []
  else if target == avLambda2Sig then
    match Jvm.runJvmRes avLeafHooks 100 AnimatedVisibilityKt_AnimatedVisibility_lambda_2_prog
        (initComposeState
          [(0, .ext (.lambda "contentSlot" 0)), (1, .i32 (if vis then 1 else 0)),
           (2, .ext .composer), (3, .i32 0)]
          { user := { contentNodes := contentNodes } }) with
    | some (_, endSt) => endSt.heap.rootNodes
    | none => []
  else []

/-- UI Theorem 1: Top-level `AnimatedVisibility` inner lambda emits `contentNodes` iff `isVisible = true`. -/
theorem animatedVisibility_lambda0_ui_equiv (isVisible : Bool) (contentNodes : List UiNode) :
    ∃ endSt,
      Jvm.runJvmRes avLeafHooks 100 AnimatedVisibilityKt_AnimatedVisibility_lambda_0_prog
        (initComposeState
          [(0, .ext (.lambda "contentSlot" 0)), (1, .i32 (if isVisible then 1 else 0)),
           (2, .ext .composer), (3, .i32 0)]
          { user := { contentNodes := contentNodes } }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = animatedVisibilityInnerUi isVisible contentNodes := by
  cases isVisible
  · exact ⟨_, rfl, rfl⟩
  · refine ⟨_, rfl, ?_⟩
    have hfold : ∀ (ns acc : List UiNode),
        (ns.foldl emitNode ({ rootNodes := acc, user := { contentNodes := contentNodes } } : AvHeap)).rootNodes =
        acc ++ ns := by
      intro ns
      induction ns with
      | nil => intro acc; simp
      | cons n rest ih =>
        intro acc
        simpa [List.foldl, emitNode, List.append_assoc] using ih (acc ++ [n])
    simpa [initComposeState, Jvm.initJvmState, animatedVisibilityInnerUi] using hfold contentNodes []

/-- UI Theorem 2: `ColumnScope.AnimatedVisibility` inner lambda emits `contentNodes` iff visible,
    and emits a `fillMaxWidth` `Spacer` placeholder when hidden. -/
theorem columnAnimatedVisibility_lambda2_ui_equiv (isVisible : Bool) (contentNodes : List UiNode) :
    ∃ endSt,
      Jvm.runJvmRes avLeafHooks 100 AnimatedVisibilityKt_AnimatedVisibility_lambda_2_prog
        (initComposeState
          [(0, .ext (.lambda "contentSlot" 0)), (1, .i32 (if isVisible then 1 else 0)),
           (2, .ext .composer), (3, .i32 0)]
          { user := { contentNodes := contentNodes } }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = columnAnimatedVisibilityInnerUi isVisible contentNodes := by
  cases isVisible
  · exact ⟨_, rfl, rfl⟩
  · refine ⟨_, rfl, ?_⟩
    have hfold : ∀ (ns acc : List UiNode),
        (ns.foldl emitNode ({ rootNodes := acc, user := { contentNodes := contentNodes } } : AvHeap)).rootNodes =
        acc ++ ns := by
      intro ns
      induction ns with
      | nil => intro acc; simp
      | cons n rest ih =>
        intro acc
        simpa [List.foldl, emitNode, List.append_assoc] using ih (acc ++ [n])
    simpa [initComposeState, Jvm.initJvmState, columnAnimatedVisibilityInnerUi] using hfold contentNodes []

private theorem animatedVisibility_outer_equiv (runInner : String → Bool → List UiNode) (vis : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (avOuterHooks runInner) 250 AnimatedVisibilityKt_AnimatedVisibility_prog
        (initComposeState
          [(0, .ext (.user (.targetState vis))), (1, .ext (.modifier [])),
           (2, .ext (.alignment "TopStart")), (3, .ext .animationSpec),
           (4, .ext (.lambda "contentSlot" 0)), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.animatedVisibility vis [] (runInner avLambda0Sig vis)] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases vis <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

private theorem columnAnimatedVisibility_outer_equiv (runInner : String → Bool → List UiNode) (vis : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (avOuterHooks runInner) 260 AnimatedVisibilityKt_AnimatedVisibility_1_prog
        (initComposeState
          [(0, .ext .columnScope), (1, .ext (.user (.targetState vis))),
           (2, .ext (.modifier [])), (3, .ext (.alignment "TopStart")),
           (4, .ext .animationSpec), (5, .ext (.lambda "contentSlot" 0)),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.animatedVisibility vis [] (runInner avLambda2Sig vis)] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases vis <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

/-- UI Theorem 3: End-to-end top-level `AnimatedVisibility` composes its real lifted inner lambda
    and emits `contentNodes` iff `vis = true` (for ALL `vis` and ALL `contentNodes`). -/
theorem animatedVisibility_endToEnd_ui_equiv (vis : Bool) (contentNodes : List UiNode) :
    ∃ endSt,
      Jvm.runJvmRes (avOuterHooks (avExecInnerLambda contentNodes)) 250 AnimatedVisibilityKt_AnimatedVisibility_prog
        (initComposeState
          [(0, .ext (.user (.targetState vis))), (1, .ext (.modifier [])),
           (2, .ext (.alignment "TopStart")), (3, .ext .animationSpec),
           (4, .ext (.lambda "contentSlot" 0)), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.animatedVisibility vis [] (animatedVisibilityInnerUi vis contentNodes)] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  have ⟨endSt, hrun, hnodes, hupd⟩ := animatedVisibility_outer_equiv (avExecInnerLambda contentNodes) vis
  have ⟨innerSt, hinner, hinnerNodes⟩ := animatedVisibility_lambda0_ui_equiv vis contentNodes
  refine ⟨endSt, hrun, ?_, hupd⟩
  rw [hnodes]
  simp only [avExecInnerLambda, beq_self_eq_true, ↓reduceIte, hinner, hinnerNodes]

/-- UI Theorem 4: End-to-end `ColumnScope.AnimatedVisibility` composes its real lifted inner lambda,
    emitting `Spacer(fillMaxWidth)` when hidden and `contentNodes` when visible. -/
theorem columnAnimatedVisibility_endToEnd_ui_equiv (vis : Bool) (contentNodes : List UiNode) :
    ∃ endSt,
      Jvm.runJvmRes (avOuterHooks (avExecInnerLambda contentNodes)) 260 AnimatedVisibilityKt_AnimatedVisibility_1_prog
        (initComposeState
          [(0, .ext .columnScope), (1, .ext (.user (.targetState vis))),
           (2, .ext (.modifier [])), (3, .ext (.alignment "TopStart")),
           (4, .ext .animationSpec), (5, .ext (.lambda "contentSlot" 0)),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.animatedVisibility vis [] (columnAnimatedVisibilityInnerUi vis contentNodes)] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  have ⟨endSt, hrun, hnodes, hupd⟩ := columnAnimatedVisibility_outer_equiv (avExecInnerLambda contentNodes) vis
  have ⟨innerSt, hinner, hinnerNodes⟩ := columnAnimatedVisibility_lambda2_ui_equiv vis contentNodes
  refine ⟨endSt, hrun, ?_, hupd⟩
  rw [hnodes]
  have hne : (avLambda2Sig == avLambda0Sig) = false := rfl
  simp only [avExecInnerLambda, hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hinner, hinnerNodes]

/-- UI Theorem 5: Recomposition skipping soundness — when `forceCompose = false` (`shouldExecute` returns false),
    both `AnimatedVisibility` overloads call `skipToGroupEnd()` and emit zero UI nodes. -/
theorem animatedVisibility_skipping_soundness (runInner : String → Bool → List UiNode) (vis : Bool) :
    (∃ endSt,
      Jvm.runJvmRes (avOuterHooks runInner) 250 AnimatedVisibilityKt_AnimatedVisibility_prog
        (initComposeState
          [(0, .ext (.user (.targetState vis))), (1, .ext (.modifier [])),
           (2, .ext (.alignment "TopStart")), (3, .ext .animationSpec),
           (4, .ext (.lambda "contentSlot" 0)), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
          { forceCompose := false, user := default }) =
        some (.unit, endSt) ∧
      endSt.heap.skipped = true ∧ endSt.heap.rootNodes = []) ∧
    (∃ endSt,
      Jvm.runJvmRes (avOuterHooks runInner) 260 AnimatedVisibilityKt_AnimatedVisibility_1_prog
        (initComposeState
          [(0, .ext .columnScope), (1, .ext (.user (.targetState vis))),
           (2, .ext (.modifier [])), (3, .ext (.alignment "TopStart")),
           (4, .ext .animationSpec), (5, .ext (.lambda "contentSlot" 0)),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          { forceCompose := false, user := default }) =
        some (.unit, endSt) ∧
      endSt.heap.skipped = true ∧ endSt.heap.rootNodes = []) := by
  cases vis <;> exact ⟨runComposeUi_skipping (hasUpd := true) rfl rfl, runComposeUi_skipping (hasUpd := true) rfl rfl⟩

/-- UI Theorem 6: `updateScope` recomposition lambdas (`lambda$1` and `lambda$3`) re-invoke `AnimatedVisibility`. -/
theorem animatedVisibility_updateScope_lambdas_equiv :
    (∃ endSt,
      Jvm.runJvmRes avLeafHooks 30 AnimatedVisibilityKt_AnimatedVisibility_lambda_1_prog
        (initComposeState
          [(0, .ext (.user (.targetState true))), (1, .ext (.modifier [])),
           (2, .ext (.alignment "TopStart")), (3, .ext .animationSpec),
           (4, .ext (.lambda "contentSlot" 0)), (5, .i32 0), (6, .i32 0), (7, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) ∧
    (∃ endSt,
      Jvm.runJvmRes avLeafHooks 30 AnimatedVisibilityKt_AnimatedVisibility_lambda_3_prog
        (initComposeState
          [(0, .ext .columnScope), (1, .ext (.user (.targetState true))),
           (2, .ext (.modifier [])), (3, .ext (.alignment "TopStart")),
           (4, .ext .animationSpec), (5, .ext (.lambda "contentSlot" 0)),
           (6, .i32 0), (7, .i32 0), (8, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

end UiCommon.KotlinJvmVerification

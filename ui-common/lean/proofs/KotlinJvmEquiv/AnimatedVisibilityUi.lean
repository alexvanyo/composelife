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

set_option maxRecDepth 16000
set_option maxHeartbeats 600000

/-- Domain extension for `AnimatedVisibilityKt` Compose UI bytecode verification. -/
inductive AvUserExt where
  | targetState (visible : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap for `AnimatedVisibilityKt`: tracks content emission. -/
structure AvUserHeap where
  contentNodes : List UiNode := [.text "child" []]
  deriving BEq, Repr, Inhabited

abbrev AvExt := ComposeExt AvUserExt
abbrev AvHeap := ComposeHeap AvUserExt AvUserHeap
abbrev AvVal := Jvm.JvmVal AvExt
abbrev AvState := Jvm.JvmState AvExt AvHeap

/-- Base (non-recursive) hooks for executing `AnimatedVisibilityKt` inner lambdas (`lambda$0`, `lambda$2`)
    and recomposition lambdas (`lambda$1`, `lambda$3`). -/
def avLeafHooks : Jvm.JvmHooks AvExt AvHeap :=
  mkComposeHooks
    (descArity := liftedDescArity)
    (invokeComposableLambda := fun target _ _ jh hp =>
      if target == "contentSlot" then
        let hp' :=
          match hp.frameStack with
          | f :: rest => { hp with frameStack := { f with children := f.children ++ hp.user.contentNodes } :: rest }
          | [] => { hp with rootNodes := hp.rootNodes ++ hp.user.contentNodes }
        some (jh, hp')
      else none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt", "AnimatedVisibility" =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | _, _ => none)

private def avLambda0Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt.AnimatedVisibility$lambda$0:(Lkotlin/jvm/functions/Function2;ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def avLambda2Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt.AnimatedVisibility$lambda$2:(Lkotlin/jvm/functions/Function2;ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Active composer heap for standalone composable lambda invocation (inside an active parent group). -/
def avLambdaInitHeap (contentNodes : List UiNode) : AvHeap :=
  { composer := Compose.startRestartGroup {} 0
    lambdas := [(0, ("contentSlot", []))]
    nextLambdaId := 1
    user := { contentNodes := contentNodes } }

/-- Compositional outer hooks for `AnimatedVisibility` and `ColumnScope.AnimatedVisibility`.
    Looks up captured arguments via `getLambda? st.heap capId`, threads `(st.jvmHeap, st.heap)` through
    `runInner`, and fails closed (`none`) if the capture lookup or child execution fails. -/
def avOuterHooks
    (runInner : String → List AvVal → Bool → Jvm.JvmHeap AvExt → AvHeap →
      Option (List UiNode × Jvm.JvmHeap AvExt × AvHeap)) :
    Jvm.JvmHooks AvExt AvHeap :=
  mkComposeHooks
    (descArity := liftedDescArity)
    (userEqualsModeled := fun _ => true)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt", "AnimatedContent",
          [.ext (.user (.targetState vis)), modVal, _, _, _, _, _, _, _, lamVal,
            .ext .composer, .i32 _, .i32 dfltMask] =>
        if (dfltMask &&& 513) != 0 then none
        else
          match extractDefaultedMods? dfltMask 2 modVal, lamVal with
          | some ms, .ext (.composableLambda _ target capId _) =>
            match getLambda? st.heap capId with
            | some (_, caps) =>
              match runInner target caps vis st.jvmHeap st.heap with
              | some (innerNodes, jh', hp') =>
                let node := UiNode.animatedVisibility vis ms innerNodes
                some (none, jh', emitNode hp' node)
              | none => none
            | none => none
          | _, _ => none
      | _, _, _ => none)

/-- Actual lifted execution of `AnimatedVisibility`'s inner composable lambda (`lambda$0` or `lambda$2`),
    passing the real captured `content` lambda from `caps`, threading `(jh, hp)`, and failing closed
    (`none`) on mismatched capture arity/type, unknown target, or execution failure. -/
def avExecInnerLambda (contentNodes : List UiNode) (target : String) (caps : List AvVal) (vis : Bool)
    (jh : Jvm.JvmHeap AvExt) (hp : AvHeap) : Option (List UiNode × Jvm.JvmHeap AvExt × AvHeap) :=
  match caps with
  | [contentLam] =>
    match contentLam with
    | .ext (.lambda _ _ _) | .ext (.composableLambda _ _ _ _) =>
      let innerHp : AvHeap := { hp with frameStack := [], rootNodes := [], user := { contentNodes := contentNodes } }
      let prog? : Option (List Jvm.JvmInstr) :=
        if target == avLambda0Sig then some AnimatedVisibilityKt_AnimatedVisibility_lambda_0_prog
        else if target == avLambda2Sig then some AnimatedVisibilityKt_AnimatedVisibility_lambda_2_prog
        else none
      match prog? with
      | none => none
      | some prog =>
        match Jvm.runJvmRes avLeafHooks 100 prog
            (initComposeState
              [(0, contentLam), (1, .i32 (if vis then 1 else 0)),
               (2, .ext .composer), (3, .i32 0)]
              innerHp jh) with
        | some (_, endSt) =>
          let hp' : AvHeap :=
            { hp with
              composer := endSt.heap.composer
              lambdas := endSt.heap.lambdas
              nextLambdaId := endSt.heap.nextLambdaId }
          some (endSt.heap.rootNodes, endSt.jvmHeap, hp')
        | none => none
    | _ => none
  | _ => none

/-- UI Theorem 1: Top-level `AnimatedVisibility` inner lambda emits `contentNodes` iff `isVisible = true`. -/
theorem animatedVisibility_lambda0_ui_equiv (isVisible : Bool) (contentNodes : List UiNode) :
    ∃ endSt,
      Jvm.runJvmRes avLeafHooks 100 AnimatedVisibilityKt_AnimatedVisibility_lambda_0_prog
        (initComposeState
          [(0, .ext (.lambda "contentSlot" 0 2)), (1, .i32 (if isVisible then 1 else 0)),
           (2, .ext .composer), (3, .i32 0)]
          (avLambdaInitHeap contentNodes)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = animatedVisibilityInnerUi isVisible contentNodes := by
  cases isVisible <;> exact ⟨_, rfl, rfl⟩

/-- UI Theorem 2: `ColumnScope.AnimatedVisibility` inner lambda emits `contentNodes` iff visible,
    and emits a `fillMaxWidth` `Spacer` placeholder when hidden. -/
theorem columnAnimatedVisibility_lambda2_ui_equiv (isVisible : Bool) (contentNodes : List UiNode) :
    ∃ endSt,
      Jvm.runJvmRes avLeafHooks 100 AnimatedVisibilityKt_AnimatedVisibility_lambda_2_prog
        (initComposeState
          [(0, .ext (.lambda "contentSlot" 0 2)), (1, .i32 (if isVisible then 1 else 0)),
           (2, .ext .composer), (3, .i32 0)]
          (avLambdaInitHeap contentNodes)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = columnAnimatedVisibilityInnerUi isVisible contentNodes := by
  cases isVisible <;> exact ⟨_, rfl, rfl⟩

/-- Initial heap for end-to-end `AnimatedVisibility` with `"contentSlot"` registered at `capId = 0`. -/
def avEndToEndInitHeap : AvHeap :=
  { lambdas := [(0, ("contentSlot", []))], nextLambdaId := 1, user := default }

/-- UI Theorem 3: End-to-end top-level `AnimatedVisibility` composes its real lifted inner lambda
    (threading JVM and Compose heaps) and emits `contentNodes` iff `vis = true`. -/
theorem animatedVisibility_endToEnd_ui_equiv (vis : Bool) (contentNodes : List UiNode) :
    ∃ endSt,
      Jvm.runJvmRes (avOuterHooks (avExecInnerLambda contentNodes)) 250 AnimatedVisibilityKt_AnimatedVisibility_prog
        (initComposeState
          [(0, .ext (.user (.targetState vis))), (1, .ext (.modifier [])),
           (2, .ext (.alignment "TopStart")), (3, .ext .animationSpec),
           (4, .ext (.lambda "contentSlot" 0 2)), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
          avEndToEndInitHeap) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.animatedVisibility vis [] (animatedVisibilityInnerUi vis contentNodes)] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases vis <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

/-- UI Theorem 4: End-to-end `ColumnScope.AnimatedVisibility` composes its real lifted inner lambda
    (threading JVM and Compose heaps), emitting `Spacer(fillMaxWidth)` when hidden and `contentNodes` when visible. -/
theorem columnAnimatedVisibility_endToEnd_ui_equiv (vis : Bool) (contentNodes : List UiNode) :
    ∃ endSt,
      Jvm.runJvmRes (avOuterHooks (avExecInnerLambda contentNodes)) 260 AnimatedVisibilityKt_AnimatedVisibility_1_prog
        (initComposeState
          [(0, .ext .columnScope), (1, .ext (.user (.targetState vis))),
           (2, .ext (.modifier [])), (3, .ext (.alignment "TopStart")),
           (4, .ext .animationSpec), (5, .ext (.lambda "contentSlot" 0 2)),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
          avEndToEndInitHeap) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.animatedVisibility vis [] (columnAnimatedVisibilityInnerUi vis contentNodes)] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases vis <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

private def avTopInitState (vis : Bool) (hp : AvHeap := avEndToEndInitHeap)
    (jh : Jvm.JvmHeap AvExt := {}) : Jvm.JvmState AvExt AvHeap :=
  initComposeState
    [(0, .ext (.user (.targetState vis))), (1, .ext (.modifier [])),
     (2, .ext (.alignment "TopStart")), (3, .ext .animationSpec),
     (4, .ext (.lambda "contentSlot" 0 2)), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
    hp jh

private def avColInitState (vis : Bool) (hp : AvHeap := avEndToEndInitHeap)
    (jh : Jvm.JvmHeap AvExt := {}) : Jvm.JvmState AvExt AvHeap :=
  initComposeState
    [(0, .ext .columnScope), (1, .ext (.user (.targetState vis))),
     (2, .ext (.modifier [])), (3, .ext (.alignment "TopStart")),
     (4, .ext .animationSpec), (5, .ext (.lambda "contentSlot" 0 2)),
     (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
    hp jh

private def avRunTopSkip (nodes : List UiNode) (vis : Bool) :
    Option (AvVal × AvVal × Bool × List UiNode) :=
  let hooks := avOuterHooks (avExecInnerLambda nodes)
  match Jvm.runJvmResFast hooks 250 AnimatedVisibilityKt_AnimatedVisibility_prog 0
      AnimatedVisibilityKt_AnimatedVisibility_prog (avTopInitState vis) with
  | none => none
  | some (r1, st1) =>
    match Jvm.runJvmResFast hooks 250 AnimatedVisibilityKt_AnimatedVisibility_prog 0
        AnimatedVisibilityKt_AnimatedVisibility_prog (avTopInitState vis (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => none
    | some (r2, st2) => some (r1, r2, st2.heap.skipped, st2.heap.rootNodes)

private def avRunColSkip (nodes : List UiNode) (vis : Bool) :
    Option (AvVal × AvVal × Bool × List UiNode) :=
  let hooks := avOuterHooks (avExecInnerLambda nodes)
  match Jvm.runJvmResFast hooks 260 AnimatedVisibilityKt_AnimatedVisibility_1_prog 0
      AnimatedVisibilityKt_AnimatedVisibility_1_prog (avColInitState vis) with
  | none => none
  | some (rc1, sc1) =>
    match Jvm.runJvmResFast hooks 260 AnimatedVisibilityKt_AnimatedVisibility_1_prog 0
        AnimatedVisibilityKt_AnimatedVisibility_1_prog
        (avColInitState vis (beginRecomposeHeap sc1.heap) sc1.jvmHeap) with
    | none => none
    | some (rc2, sc2) => some (rc1, rc2, sc2.heap.skipped, sc2.heap.rootNodes)

private theorem avTopSkip_of_eval (nodes : List UiNode) (vis : Bool)
    (heval : avRunTopSkip nodes vis = some (.unit, .unit, true, [])) :
    let hooks := avOuterHooks (avExecInnerLambda nodes)
    ∃ st1 st2,
      Jvm.runJvmRes hooks 250 AnimatedVisibilityKt_AnimatedVisibility_prog
        (avTopInitState vis) = some (.unit, st1) ∧
      Jvm.runJvmRes hooks 250 AnimatedVisibilityKt_AnimatedVisibility_prog
        (avTopInitState vis (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  unfold avRunTopSkip at heval
  dsimp only at heval ⊢
  cases h1 : Jvm.runJvmResFast (avOuterHooks (avExecInnerLambda nodes)) 250 AnimatedVisibilityKt_AnimatedVisibility_prog 0
      AnimatedVisibilityKt_AnimatedVisibility_prog (avTopInitState vis) with
  | none => simp [h1] at heval
  | some p1 =>
    cases p1 with
    | mk r1 st1 =>
      simp only [h1] at heval
      cases h2 : Jvm.runJvmResFast (avOuterHooks (avExecInnerLambda nodes)) 250 AnimatedVisibilityKt_AnimatedVisibility_prog 0
          AnimatedVisibilityKt_AnimatedVisibility_prog (avTopInitState vis (beginRecomposeHeap st1.heap) st1.jvmHeap) with
      | none => simp [h2] at heval
      | some p2 =>
        cases p2 with
        | mk r2 st2 =>
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, hsk2, hn2⟩
          exact ⟨st1, st2,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h2, hsk2, hn2⟩

private theorem avColSkip_of_eval (nodes : List UiNode) (vis : Bool)
    (heval : avRunColSkip nodes vis = some (.unit, .unit, true, [])) :
    let hooks := avOuterHooks (avExecInnerLambda nodes)
    ∃ sc1 sc2,
      Jvm.runJvmRes hooks 260 AnimatedVisibilityKt_AnimatedVisibility_1_prog
        (avColInitState vis) = some (.unit, sc1) ∧
      Jvm.runJvmRes hooks 260 AnimatedVisibilityKt_AnimatedVisibility_1_prog
        (avColInitState vis (beginRecomposeHeap sc1.heap) sc1.jvmHeap) = some (.unit, sc2) ∧
      sc2.heap.skipped = true ∧ sc2.heap.rootNodes = [] := by
  unfold avRunColSkip at heval
  dsimp only at heval ⊢
  cases hc1 : Jvm.runJvmResFast (avOuterHooks (avExecInnerLambda nodes)) 260 AnimatedVisibilityKt_AnimatedVisibility_1_prog 0
      AnimatedVisibilityKt_AnimatedVisibility_1_prog (avColInitState vis) with
  | none => simp [hc1] at heval
  | some pc1 =>
    cases pc1 with
    | mk rc1 sc1 =>
      simp only [hc1] at heval
      cases hc2 : Jvm.runJvmResFast (avOuterHooks (avExecInnerLambda nodes)) 260 AnimatedVisibilityKt_AnimatedVisibility_1_prog 0
          AnimatedVisibilityKt_AnimatedVisibility_1_prog
          (avColInitState vis (beginRecomposeHeap sc1.heap) sc1.jvmHeap) with
      | none => simp [hc2] at heval
      | some pc2 =>
        cases pc2 with
        | mk rc2 sc2 =>
          simp only [hc2, Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, hskc2, hnc2⟩
          exact ⟨sc1, sc2,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hc1,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hc2, hskc2, hnc2⟩

private def avLambda1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt.AnimatedVisibility$lambda$1:(Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/Alignment;Landroidx/compose/animation/core/FiniteAnimationSpec;Lkotlin/jvm/functions/Function2;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def avLambda3Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt.AnimatedVisibility$lambda$3:(Landroidx/compose/foundation/layout/ColumnScope;Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/ui/Modifier;Landroidx/compose/ui/Alignment;Landroidx/compose/animation/core/FiniteAnimationSpec;Lkotlin/jvm/functions/Function2;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def avTopPass1Heap (vis : Bool) : AvHeap :=
  let childKey : Int32 := if vis then 161671268 else 161702981
  let rootKey : Int32 := 2135203721
  { composer :=
      { inserting := false
        groups :=
          [ { path := [(0, rootKey)], key := rootKey
              slots :=
                [ .ext (.user (.targetState vis)), .ext (.modifier []), .ext (.alignment "TopStart")
                , .ext .animationSpec, .ext (.lambda "contentSlot" 0 2)
                , .ext (.composableLambda 3177511357 avLambda0Sig 1 3)
                , .i32 (if vis then 1 else 0) ]
              restartClosure? := some (.ext (.lambda avLambda1Sig 2 2)) }
          , { path := [(0, childKey), (0, rootKey)], key := childKey } ] }
    lambdas :=
      [ (2, (avLambda1Sig,
          [ .ext (.user (.targetState vis)), .ext (.modifier []), .ext (.alignment "TopStart")
          , .ext .animationSpec, .ext (.lambda "contentSlot" 0 2), .i32 0, .i32 0 ]))
      , (1, (avLambda0Sig, [.ext (.lambda "contentSlot" 0 2)]))
      , (0, ("contentSlot", [])) ]
    nextLambdaId := 3
    updateScopeLambda := some avLambda1Sig
    user := default }

private def avColPass1Heap (vis : Bool) : AvHeap :=
  let childKey : Int32 := if vis then -1571578668 else -1571539298
  let rootKey : Int32 := -1320194279
  { composer :=
      { inserting := false
        groups :=
          [ { path := [(0, rootKey)], key := rootKey
              slots :=
                [ .ext (.user (.targetState vis)), .ext (.modifier []), .ext (.alignment "TopStart")
                , .ext .animationSpec, .ext (.lambda "contentSlot" 0 2)
                , .ext (.composableLambda 1112939341 avLambda2Sig 1 3)
                , .i32 (if vis then 1 else 0) ]
              restartClosure? := some (.ext (.lambda avLambda3Sig 2 2)) }
          , { path := [(0, childKey), (0, rootKey)], key := childKey } ] }
    lambdas :=
      [ (2, (avLambda3Sig,
          [ .ext .columnScope, .ext (.user (.targetState vis)), .ext (.modifier []), .ext (.alignment "TopStart")
          , .ext .animationSpec, .ext (.lambda "contentSlot" 0 2), .i32 0, .i32 0 ]))
      , (1, (avLambda2Sig, [.ext (.lambda "contentSlot" 0 2)]))
      , (0, ("contentSlot", [])) ]
    nextLambdaId := 3
    updateScopeLambda := some avLambda3Sig
    user := default }

private theorem avTopPass1_recompHeap (nodes : List UiNode) (vis : Bool) :
    (Jvm.runJvmResFast (avOuterHooks (avExecInnerLambda nodes)) 250 AnimatedVisibilityKt_AnimatedVisibility_prog 0
        AnimatedVisibilityKt_AnimatedVisibility_prog (avTopInitState vis)).map
      (fun (r, s) => (r, beginRecomposeHeap s.heap, s.jvmHeap)) =
    some (.unit, avTopPass1Heap vis, {}) := by
  cases vis <;> rfl

private theorem avColPass1_recompHeap (nodes : List UiNode) (vis : Bool) :
    (Jvm.runJvmResFast (avOuterHooks (avExecInnerLambda nodes)) 260 AnimatedVisibilityKt_AnimatedVisibility_1_prog 0
        AnimatedVisibilityKt_AnimatedVisibility_1_prog (avColInitState vis)).map
      (fun (r, s) => (r, beginRecomposeHeap s.heap, s.jvmHeap)) =
    some (.unit, avColPass1Heap vis, {}) := by
  cases vis <;> rfl

private theorem avRunTopSkip_eq (nodes : List UiNode) (vis : Bool) :
    avRunTopSkip nodes vis =
      match Jvm.runJvmResFast (avOuterHooks (avExecInnerLambda nodes)) 250 AnimatedVisibilityKt_AnimatedVisibility_prog 0
          AnimatedVisibilityKt_AnimatedVisibility_prog (avTopInitState vis (avTopPass1Heap vis) {}) with
      | none => none
      | some (r2, st2) => some (.unit, r2, st2.heap.skipped, st2.heap.rootNodes) := by
  have h1 := avTopPass1_recompHeap nodes vis
  unfold avRunTopSkip
  cases hN : Jvm.runJvmResFast (avOuterHooks (avExecInnerLambda nodes)) 250 AnimatedVisibilityKt_AnimatedVisibility_prog 0
      AnimatedVisibilityKt_AnimatedVisibility_prog (avTopInitState vis) with
  | none => simp [hN] at h1
  | some p1 =>
    rcases p1 with ⟨r1, st1⟩
    simp only [hN, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, hhp, hjh⟩
    dsimp only
    rw [hN]
    dsimp only
    rw [hhp, hjh]

private theorem avRunColSkip_eq (nodes : List UiNode) (vis : Bool) :
    avRunColSkip nodes vis =
      match Jvm.runJvmResFast (avOuterHooks (avExecInnerLambda nodes)) 260 AnimatedVisibilityKt_AnimatedVisibility_1_prog 0
          AnimatedVisibilityKt_AnimatedVisibility_1_prog (avColInitState vis (avColPass1Heap vis) {}) with
      | none => none
      | some (r2, st2) => some (.unit, r2, st2.heap.skipped, st2.heap.rootNodes) := by
  have h1 := avColPass1_recompHeap nodes vis
  unfold avRunColSkip
  cases hN : Jvm.runJvmResFast (avOuterHooks (avExecInnerLambda nodes)) 260 AnimatedVisibilityKt_AnimatedVisibility_1_prog 0
      AnimatedVisibilityKt_AnimatedVisibility_1_prog (avColInitState vis) with
  | none => simp [hN] at h1
  | some p1 =>
    rcases p1 with ⟨r1, st1⟩
    simp only [hN, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, hhp, hjh⟩
    dsimp only
    rw [hN]
    dsimp only
    rw [hhp, hjh]

private theorem avTopSkip_false (nodes : List UiNode) :
    avRunTopSkip nodes false = some (.unit, .unit, true, []) := by
  rw [avRunTopSkip_eq]; rfl

private theorem avTopSkip_true (nodes : List UiNode) :
    avRunTopSkip nodes true = some (.unit, .unit, true, []) := by
  rw [avRunTopSkip_eq]; rfl

private theorem avColSkip_false (nodes : List UiNode) :
    avRunColSkip nodes false = some (.unit, .unit, true, []) := by
  rw [avRunColSkip_eq]; rfl

private theorem avColSkip_true (nodes : List UiNode) :
    avRunColSkip nodes true = some (.unit, .unit, true, []) := by
  rw [avRunColSkip_eq]; rfl

/-- UI Theorem 5: Slot-table recomposition skipping soundness — after an initial composition pass populates the
    restart group's slot table (executing the real lifted inner lambda via `avExecInnerLambda`), recomposing both
    `AnimatedVisibility` overloads with unchanged inputs via `beginRecomposeHeap` hits matching slots
    (`changed` returns 0, `shouldExecute` returns false), calls `skipToGroupEnd()`, and emits zero UI nodes. -/
theorem animatedVisibility_skipping_soundness (nodes : List UiNode) (vis : Bool) :
    let hooks := avOuterHooks (avExecInnerLambda nodes)
    (∃ st1 st2,
      Jvm.runJvmRes hooks 250 AnimatedVisibilityKt_AnimatedVisibility_prog
        (avTopInitState vis) = some (.unit, st1) ∧
      Jvm.runJvmRes hooks 250 AnimatedVisibilityKt_AnimatedVisibility_prog
        (avTopInitState vis (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = []) ∧
    (∃ sc1 sc2,
      Jvm.runJvmRes hooks 260 AnimatedVisibilityKt_AnimatedVisibility_1_prog
        (avColInitState vis) = some (.unit, sc1) ∧
      Jvm.runJvmRes hooks 260 AnimatedVisibilityKt_AnimatedVisibility_1_prog
        (avColInitState vis (beginRecomposeHeap sc1.heap) sc1.jvmHeap) = some (.unit, sc2) ∧
      sc2.heap.skipped = true ∧ sc2.heap.rootNodes = []) := by
  cases vis
  · exact ⟨avTopSkip_of_eval nodes false (avTopSkip_false nodes),
      avColSkip_of_eval nodes false (avColSkip_false nodes)⟩
  · exact ⟨avTopSkip_of_eval nodes true (avTopSkip_true nodes),
      avColSkip_of_eval nodes true (avColSkip_true nodes)⟩

/-- UI Theorem 6: `updateScope` recomposition lambdas (`lambda$1` and `lambda$3`) re-invoke `AnimatedVisibility`
    with exact parameter, `updateChangedFlags(changed ||| 1)`, and `$default` forwarding. -/
theorem animatedVisibility_updateScope_lambdas_equiv (vis : Bool) (changed defMask : UInt32) :
    (∃ endSt,
      Jvm.runJvmRes avLeafHooks 30 AnimatedVisibilityKt_AnimatedVisibility_lambda_1_prog
        (initComposeState
          [(0, .ext (.user (.targetState vis))), (1, .ext (.modifier [])),
           (2, .ext (.alignment "TopStart")), (3, .ext .animationSpec),
           (4, .ext (.lambda "contentSlot" 0 2)), (5, .i32 changed), (6, .i32 defMask), (7, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.targetState vis)), .ext (.modifier []), .ext (.alignment "TopStart"),
          .ext .animationSpec, .ext (.lambda "contentSlot" 0 2), .ext .composer,
          .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) ∧
    (∃ endSt,
      Jvm.runJvmRes avLeafHooks 30 AnimatedVisibilityKt_AnimatedVisibility_lambda_3_prog
        (initComposeState
          [(0, .ext .columnScope), (1, .ext (.user (.targetState vis))),
           (2, .ext (.modifier [])), (3, .ext (.alignment "TopStart")),
           (4, .ext .animationSpec), (5, .ext (.lambda "contentSlot" 0 2)),
           (6, .i32 changed), (7, .i32 defMask), (8, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext .columnScope, .ext (.user (.targetState vis)), .ext (.modifier []),
          .ext (.alignment "TopStart"), .ext .animationSpec, .ext (.lambda "contentSlot" 0 2),
          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) :=
  ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

end UiCommon.KotlinJvmVerification

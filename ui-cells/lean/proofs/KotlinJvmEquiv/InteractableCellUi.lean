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

import ComposeLife.UiCells.Contract
import proofs.KotlinJvmEquiv.InteractableCellUiBase
import proofs.KotlinJvmEquiv.InteractableCellUiAlive
import proofs.KotlinJvmEquiv.InteractableCellUiPendingAlive
import proofs.KotlinJvmEquiv.InteractableCellUiDead
import proofs.KotlinJvmEquiv.InteractableCellUiPendingDead
import proofs.KotlinJvmEquiv.InteractableCellUiSkipAlive
import proofs.KotlinJvmEquiv.InteractableCellUiSkipDead

namespace UiCells.KotlinJvmVerification
open UiCells.KotlinJvmBytecode
open UiCells.InteractableCellUiModel
open ComposeJvm

/-- UI Theorem 1: `InteractableCell` emits a `Canvas` with `semantics(desc)`, `combinedClickable(Role.Switch)`,
    and `semantics(toggleableState)`, and captures the exact arguments for all 4 inner lambdas across
    symbolic `contentDescription : String`, `sizeFraction : Float32`, `cornerFraction : Float32`,
    every `CellDrawState`, and `hasLongClick`. -/
theorem interactableCell_ui_tree_equiv (drawState : CellDrawState) (contentDesc : String)
    (sizeFraction cornerFraction : Float32) (hasLongClick : Bool) :
    let longOpt : Option String := if hasLongClick then some "onLongClick" else none
    ∃ endSt,
      Jvm.runJvmRes cellUiHooks 600 InteractableCellKt_InteractableCell_prog
        (cellInitState drawState contentDesc sizeFraction cornerFraction hasLongClick) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        interactableCellUi cellLam00Sig cellLam10Sig cellLam20Sig cellLam30Sig longOpt ∧
      endSt.heap.updateScopeLambda.isSome = true ∧
      expectedCellCaptures drawState contentDesc sizeFraction cornerFraction endSt = true := by
  cases drawState
  · exact interactableCell_ui_tree_case .alive contentDesc sizeFraction cornerFraction hasLongClick
      (interactableCell_ui_alive contentDesc sizeFraction cornerFraction hasLongClick)
  · exact interactableCell_ui_tree_case .pendingAlive contentDesc sizeFraction cornerFraction hasLongClick
      (interactableCell_ui_pendingAlive contentDesc sizeFraction cornerFraction hasLongClick)
  · exact interactableCell_ui_tree_case .dead contentDesc sizeFraction cornerFraction hasLongClick
      (interactableCell_ui_dead contentDesc sizeFraction cornerFraction hasLongClick)
  · exact interactableCell_ui_tree_case .pendingDead contentDesc sizeFraction cornerFraction hasLongClick
      (interactableCell_ui_pendingDead contentDesc sizeFraction cornerFraction hasLongClick)

/-- UI Theorem 1b: Recomposition skipping soundness for `InteractableCell`. -/
theorem interactableCell_skipping_soundness (drawState : CellDrawState) :
    ∃ st1 st2,
      Jvm.runJvmRes cellUiHooks 600 InteractableCellKt_InteractableCell_prog
        (cellInitState drawState "Cell (0, 0)" 0.9 0.25 false) = some (.unit, st1) ∧
      Jvm.runJvmRes cellUiHooks 600 InteractableCellKt_InteractableCell_prog
        (cellInitState drawState "Cell (0, 0)" 0.9 0.25 false (beginRecomposeHeap st1.heap) st1.jvmHeap) =
        some (.unit, st2) ∧
      st2.heap.skipped = true ∧
      st2.heap.rootNodes = [] := by
  cases drawState
  · exact interactableCell_skipping_case .alive cellRunTwoPass_alive
  · exact interactableCell_skipping_case .pendingAlive cellRunTwoPass_pendingAlive
  · exact interactableCell_skipping_case .dead cellRunTwoPass_dead
  · exact interactableCell_skipping_case .pendingDead cellRunTwoPass_pendingDead

/-- Discharges `InteractableCellCalleeContract` against compiled `InteractableCellKt` click-toggle bytecode. -/
theorem interactableCell_satisfies_contract :
    ComposeLife.UiCells.Contract.InteractableCellCalleeContract
      (fun (hp : CellUiHeap) => hp.user.toggledTo)
      (fun isAlive =>
        (Jvm.runJvmRes cellUiHooks 25 InteractableCellKt_InteractableCell_lambda_0_0_prog
          (initComposeState [(0, .ext (.user .onValueChangeFn)), (1, .i32 (if isAlive then 1 else 0))])).map
          fun (ret, endSt) => (ret, endSt.jvmHeap, endSt.heap)) := by
  intro isAlive
  cases isAlive with
  | false =>
    rcases interactableCell_onClick_flips_alive .dead with ⟨endSt, hrun, htog⟩
    simp only [CellDrawState.isAliveValue, Bool.false_eq_true, ↓reduceIte] at hrun htog
    exact ⟨.ext .unitObj, endSt.jvmHeap, endSt.heap, by simp [hrun], htog⟩
  | true =>
    rcases interactableCell_onClick_flips_alive .alive with ⟨endSt, hrun, htog⟩
    simp only [CellDrawState.isAliveValue, ↓reduceIte] at hrun htog
    exact ⟨.ext .unitObj, endSt.jvmHeap, endSt.heap, by simp [hrun], htog⟩

end UiCells.KotlinJvmVerification

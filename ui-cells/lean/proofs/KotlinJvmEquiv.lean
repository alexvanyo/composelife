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

import Jvm.Audit
import ComposeLife.UiCells.Contract
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.ViewportMath
import proofs.KotlinJvmEquiv.SelectionAndDrop
import proofs.KotlinJvmEquiv.InteractableCellUi
import proofs.KotlinJvmEquiv.CellsOverlaysAndRendererUi
import proofs.KotlinJvmEquiv.SelectionHandleUi
import proofs.KotlinJvmEquiv.CellsEnumsAndCoil
import proofs.KotlinJvmEquiv.SelectionStateData
import proofs.KotlinJvmEquiv.SelectionStateHolderAndHandles
import proofs.KotlinJvmEquiv.ViewportSurrogateAndCompanions
import proofs.KotlinJvmEquiv.NonInteractableCellsRenderers
import proofs.KotlinJvmEquiv.CellWindowViewportState
import proofs.KotlinJvmEquiv.CellsRendererDisplayProofs

namespace UiCells.KotlinJvmVerification

open UiCells.KotlinJvmBytecode
open ComposeJvm

/-- Bundled cross-module contract discharge for `:ui-cells` combining
    `InteractableCellCalleeContract` and `SelectionStateCalleeContract`. -/
theorem uiCells_satisfies_contract (hp : SelDataHeap) :
    ComposeLife.UiCells.Contract.UiCellsCalleeContract
      (ComposeLife.UiCells.Contract.InteractableCellCalleeContract
        (fun (h : CellUiHeap) => h.user.toggledTo)
        (fun isAlive =>
          (Jvm.runJvmRes cellUiHooks 25 InteractableCellKt_InteractableCell_lambda_0_0_prog
            (initComposeState [(0, .ext (.user .onValueChangeFn)), (1, .i32 (if isAlive then 1 else 0))])).map
            fun (ret, endSt) => (ret, endSt.jvmHeap, endSt.heap)))
      (ComposeLife.UiCells.Contract.SelectionStateCalleeContract
        (fun (v : SelVal) => match v with | .ext (.rect r) => some r | _ => none)
        (fun (v : SelVal) => match v with | .ext (.cellState cs) => some cs | _ => none)
        (fun (v : SelVal) => match v with | .ext (.sessionValue sv) => some sv | _ => none)
        selGetField?
        (selContractNoSelectionToString hp)
        (selContractTransientBoxInit hp)
        (selContractTransientBoxGetRect hp)
        (selContractFixedBoxInit hp)
        (selContractFixedBoxGetTopLeft hp)
        (selContractFixedBoxGetWidth hp)
        (selContractFixedBoxGetHeight hp)
        (selContractSelectionInit hp)
        (selContractSelectionGetCellState hp)
        (selContractSelectionGetOffset hp)
        (selContractHolderGetSessionState hp)) :=
  ⟨interactableCell_satisfies_contract, selectionState_satisfies_contract hp⟩

end UiCells.KotlinJvmVerification

set_option maxRecDepth 2048 in
#audit_jvm_equiv_axioms UiCells.KotlinJvmVerification UiCells.KotlinJvmBytecode

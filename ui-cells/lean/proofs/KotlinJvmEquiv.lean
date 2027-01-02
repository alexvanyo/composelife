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
import proofs.KotlinJvmEquiv.CellWindowEquiv
import proofs.KotlinJvmEquiv.SelectionOverlayCoreEquiv
import proofs.KotlinJvmEquiv.SelectionOverlayUiEquiv
import proofs.KotlinJvmEquiv.ImageLoadingDiEquiv
import proofs.KotlinJvmEquiv.ViewportStateComposablesEquiv
import proofs.KotlinJvmEquiv.CellsMetroFactoriesEquiv
import proofs.KotlinJvmEquiv.CellsGeneratedCallablesPart1
import proofs.KotlinJvmEquiv.CellsGeneratedCallablesPart2
import proofs.KotlinJvmEquiv.CellsDropStateEquiv
import proofs.KotlinJvmEquiv.SelectingBoxOverlaysEquiv
import proofs.KotlinJvmEquiv.SelectingBoxOverlaysColdEquiv
import proofs.KotlinJvmEquiv.CellsLeafSerializersEquiv
import proofs.KotlinJvmEquiv.DragAndDropSessionEquiv
import proofs.KotlinJvmEquiv.DropStateUpdateCoroutinesEquiv
import proofs.KotlinJvmEquiv.NonInteractableAndSelectionBoxEquiv
import proofs.KotlinJvmEquiv.CellWindowImplEquiv
import proofs.KotlinJvmEquiv.InteractableCellsEquiv
import proofs.KotlinJvmEquiv.RecompositionSkipSoundnessEquiv
import proofs.KotlinJvmEquiv.ThemeContrastAndRolesEquiv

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

/-- Cross-module contract discharge for `CellWindowKt.getSelectedCellState` and
    `SelectionOverlayKt.isDraggingOrAnimating`. -/
theorem uiCells_cellWindow_and_selectionOverlay_satisfy_contracts :
    ComposeLife.UiCells.Contract.CellWindowGetSelectedCellStateContract
      (fun (v : CwDataVal) => match v with | .ext (.cellState cs) => some cs | _ => none)
      (fun board tlX tlY w h =>
        let jh0 : Jvm.JvmHeap CwDataExt :=
          { objects := #[.instance
              "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox"
              [("topLeft", .i64 (cwPackIntOffset tlX tlY)),
               ("width", .i32 w.toUInt32),
               ("height", .i32 h.toUInt32)]] }
        (Jvm.runJvmRes cwDataHooks1 120 CellWindowKt_getSelectedCellState_prog
          (initCwDataState [(0, .ext (.cellState board)), (1, .heapRef 0)] {} jh0)).map Prod.fst) ∧
    ComposeLife.UiCells.Contract.SelectionOverlayIsDraggingContract
      (fun anchorPos currentOffset =>
        (Jvm.runJvmRes soCoreBaseHooks 25 SelectionOverlayKt_isDraggingOrAnimating_prog
          (initSoCoreState [(0, .ext (.draggableState anchorPos currentOffset 0))])).map Prod.fst) :=
  ⟨cellWindowGetSelectedCellState_satisfies_contract,
   selectionOverlayIsDragging_satisfies_contract⟩

end UiCells.KotlinJvmVerification

set_option maxRecDepth 2048 in
#audit_jvm_equiv_axioms UiCells.KotlinJvmVerification UiCells.KotlinJvmBytecode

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

import ComposeLife.Geometry.Extensions
import ComposeLife.Algorithm.Model
import ComposeLife.SessionValue.Model

namespace UiCells.SelectionDropModel

/-- Pure model of `CellWindowViewport(offset, scale)`. -/
structure ViewportModel where
  offset : UInt64
  scale : Float32
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `CellWindowViewport.hashCode`. -/
def viewportHashCode (offsetHash : UInt64 → UInt32) (floatHash : Float32 → UInt32) (v : ViewportModel) : UInt32 :=
  offsetHash v.offset * 31 + floatHash v.scale

/-- Pure model of `CellStateDropState.DropPreview(offset, cellState)`. -/
structure DropPreviewModel where
  offset : UInt64
  cellStateId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `DropPreview.hashCode`. -/
def dropPreviewHashCode (offsetHash : UInt64 → UInt32) (csHash : Nat → UInt32) (d : DropPreviewModel) : UInt32 :=
  offsetHash d.offset * 31 + csHash d.cellStateId

/-- Pure model of default syncable list resolution (`mask &&& bit != 0 → []`). -/
def resolveDefaultSyncable {α : Type} (xs : List α) (mask bit : UInt32) : List α :=
  if (mask &&& bit) != 0 then [] else xs

end UiCells.SelectionDropModel

namespace UiCells.Model

open ComposeLife.Algorithm.Model

/-- Canonical pure model of `com.alexvanyo.composelife.ui.cells.SelectionState`. -/
inductive SelectionStateModel where
  | noSelection
  | transientSelectingBox
  | fixedSelectingBox (topLeft : Int × Int) (width height : Int)
  | selection (cells : List ComposeLife.Algorithm.Model.Coord) (offset : Int × Int)
  deriving DecidableEq, Repr, Inhabited

/-- Whether coordinate `c` lies inside the half-open axis-aligned box spanned by `topLeft` and
    `(topLeft.1 + width, topLeft.2 + height)` (supporting negative `width` or `height`). -/
def inFixedBox (topLeft : Int × Int) (width height : Int) (c : Coord) : Bool :=
  let minX := min topLeft.1 (topLeft.1 + width)
  let maxX := max topLeft.1 (topLeft.1 + width)
  let minY := min topLeft.2 (topLeft.2 + height)
  let maxY := max topLeft.2 (topLeft.2 + height)
  decide (minX ≤ c.1 ∧ c.1 < maxX ∧ minY ≤ c.2 ∧ c.2 < maxY)

/-- Pure model of extracting the selected live cells from `board` under `sel`:
    - `noSelection` / `transientSelectingBox`: empty list `[]`
    - `fixedSelectingBox topLeft width height`: live cells of `board` inside the fixed box
    - `selection cells offset`: `cells` translated by `offset`. -/
def getSelectedCellsModel (board : List Coord) : SelectionStateModel → List Coord
  | .noSelection => []
  | .transientSelectingBox => []
  | .fixedSelectingBox topLeft width height => board.filter (inFixedBox topLeft width height)
  | .selection cells offset => translateCells offset.1 offset.2 cells

/-- Pure model of applying a paste of `sel` onto `board`:
    for `.selection cells offset`, takes the union of `board` and `cells` translated by `offset`;
    for all other selection states, leaves `board` unchanged. -/
def applyPasteCellsModel (board : List Coord) : SelectionStateModel → List Coord
  | .selection cells offset => unionCells board (translateCells offset.1 offset.2 cells)
  | _ => board

/-- Pure model of cutting the cells selected by `sel` out of `board`. -/
def cutSelectedCellsModel (board : List Coord) (sel : SelectionStateModel) : List Coord :=
  subtractCells board (getSelectedCellsModel board sel)

/-- Characteristic grid function of `getSelectedCellsModel` on a `.selection` equals the translated
    selection grid. -/
theorem getSelectedCellsModel_selection_grid
    (board cells : List Coord) (offset : Int × Int) (c : Coord) :
    gridOfCells (getSelectedCellsModel board (.selection cells offset)) c =
      translateGridFn offset.1 offset.2 (gridOfCells cells) c := by
  unfold getSelectedCellsModel
  rw [gridOfCells_translate]

/-- Characteristic grid function of `getSelectedCellsModel` on a `.fixedSelectingBox` equals the
    intersection of `board` with `inFixedBox`. -/
theorem getSelectedCellsModel_fixedBox_grid
    (board : List Coord) (topLeft : Int × Int) (width height : Int) (c : Coord) :
    gridOfCells (getSelectedCellsModel board (.fixedSelectingBox topLeft width height)) c =
      (gridOfCells board c && inFixedBox topLeft width height c) := by
  unfold getSelectedCellsModel gridOfCells
  apply Bool.eq_iff_iff.mpr
  simp

/-- Pasting a `.selection cells offset` onto `board` yields the exact grid union of `board` and
    the translated selection cells. -/
theorem applyPasteCellsModel_grid
    (board cells : List Coord) (offset : Int × Int) (c : Coord) :
    gridOfCells (applyPasteCellsModel board (.selection cells offset)) c =
      (gridOfCells board c || translateGridFn offset.1 offset.2 (gridOfCells cells) c) := by
  unfold applyPasteCellsModel
  rw [gridOfCells_union, gridOfCells_translate]

/-- Cutting `sel` out of `board` yields the exact grid set difference of `board` minus
    `getSelectedCellsModel board sel`. -/
theorem cutSelectedCellsModel_grid
    (board : List Coord) (sel : SelectionStateModel) (c : Coord) :
    gridOfCells (cutSelectedCellsModel board sel) c =
      (gridOfCells board c && !gridOfCells (getSelectedCellsModel board sel) c) :=
  gridOfCells_subtract board (getSelectedCellsModel board sel) c

/-- Cutting a `.fixedSelectingBox` out of `board` clears exactly the live cells inside the box
    while preserving every cell outside it. -/
theorem cutSelectedCellsModel_fixedBox_grid
    (board : List Coord) (topLeft : Int × Int) (width height : Int) (c : Coord) :
    gridOfCells (cutSelectedCellsModel board (.fixedSelectingBox topLeft width height)) c =
      (gridOfCells board c && !inFixedBox topLeft width height c) := by
  rw [cutSelectedCellsModel_grid, getSelectedCellsModel_fixedBox_grid]
  cases gridOfCells board c <;> cases inFixedBox topLeft width height c <;> rfl

end UiCells.Model

namespace ComposeLife.UiCells.Model

export _root_.UiCells.SelectionDropModel
  (ViewportModel viewportHashCode DropPreviewModel dropPreviewHashCode resolveDefaultSyncable)

export _root_.UiCells.Model
  (SelectionStateModel inFixedBox getSelectedCellsModel applyPasteCellsModel cutSelectedCellsModel
   getSelectedCellsModel_selection_grid getSelectedCellsModel_fixedBox_grid
   applyPasteCellsModel_grid cutSelectedCellsModel_grid cutSelectedCellsModel_fixedBox_grid)

end ComposeLife.UiCells.Model

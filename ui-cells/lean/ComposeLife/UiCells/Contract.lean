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

import Jvm.Semantics
import ComposeLife.Algorithm.Model
import ComposeLife.SessionValue.Model
import ComposeLife.UiCells.Model

namespace ComposeLife.UiCells.Contract

open ComposeLife.Algorithm.Model

/-- Exact JVM class, method, and descriptor strings for `InteractableCellKt` and `SelectionState`. -/
def interactableCellClass : String :=
  "com/alexvanyo/composelife/ui/cells/InteractableCellKt"
def interactableCellClickLambdaMethod : String := "InteractableCell$lambda$0$0"
def interactableCellClickLambdaDesc : String :=
  "(Lkotlin/jvm/functions/Function1;Z)Lkotlin/Unit;"

def selectionStateClass : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState"
def noSelectionClass : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$NoSelection"
def transientSelectingBoxClass : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox"
def fixedSelectingBoxClass : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox"
def selectionClass : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$Selection"
def selectionStateHolderImpl1Class : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionStateKt$SelectionStateHolder$1"

/-- Cross-module assume-guarantee contract for `InteractableCell`'s click toggle callback:
    clicking a cell with current alive state `isAlive` invokes `onValueChange(!isAlive)`, flipping
    the exact cell in `CellState`. -/
def InteractableCellCalleeContract {Ext Heap : Type}
    (extractToggledTo : Heap → Option Bool)
    (invokeOnClick : Bool → Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap)) : Prop :=
  ∀ (isAlive : Bool),
    ∃ ret jh' hp',
      invokeOnClick isAlive = some (ret, jh', hp') ∧
      extractToggledTo hp' = some (!isAlive)

/-- Applying the toggled boolean guaranteed by `InteractableCellCalleeContract` to `CellState` via
    `withCell` flips the exact clicked coordinate `c` while preserving all other coordinates. -/
theorem InteractableCellCalleeContract.flips_exact_cell {Ext Heap : Type}
    {extractToggledTo : Heap → Option Bool}
    {invokeOnClick : Bool → Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap)}
    (h : InteractableCellCalleeContract extractToggledTo invokeOnClick)
    (cells : List Coord) (c target : Coord) :
    ∃ newAlive ret jh' hp',
      invokeOnClick (gridOfCells cells c) = some (ret, jh', hp') ∧
      extractToggledTo hp' = some newAlive ∧
      gridOfCells (withCell cells c newAlive) target =
        if target == c then !gridOfCells cells c else gridOfCells cells target := by
  rcases h (gridOfCells cells c) with ⟨ret, jh', hp', hrun, htog⟩
  exact ⟨!gridOfCells cells c, ret, jh', hp', hrun, htog, gridOfCells_withCell cells c target _⟩

/-- Cross-module assume-guarantee contract for `SelectionState` constructors, getters, and
    selection extraction (`NoSelection`, `TransientSelectingBox`, `FixedSelectingBox`, `Selection`,
    and `SelectionStateHolder`). Discharged against compiled `:ui-cells` JVM bytecode in
    `ui-cells/lean/proofs/KotlinJvmEquiv/`. -/
structure SelectionStateCalleeContract {Ext : Type}
    (extractRect : Jvm.JvmVal Ext → Option Nat)
    (extractCellState : Jvm.JvmVal Ext → Option Nat)
    (extractSessionValue : Jvm.JvmVal Ext → Option Nat)
    (readField : Jvm.JvmHeap Ext → Nat → String → Option (Jvm.JvmVal Ext))
    (invokeNoSelectionToString : Option (Jvm.JvmVal Ext))
    (invokeTransientBoxInit : Nat → Option (Jvm.JvmHeap Ext))
    (invokeTransientBoxGetRect : Nat → Option (Jvm.JvmVal Ext))
    (invokeFixedBoxInit : UInt64 → UInt32 → UInt32 → Nat → Option (Jvm.JvmHeap Ext))
    (invokeFixedBoxGetTopLeft : UInt64 → UInt32 → UInt32 → Nat → Option (Jvm.JvmVal Ext))
    (invokeFixedBoxGetWidth : UInt64 → UInt32 → UInt32 → Nat → Option (Jvm.JvmVal Ext))
    (invokeFixedBoxGetHeight : UInt64 → UInt32 → UInt32 → Nat → Option (Jvm.JvmVal Ext))
    (invokeSelectionInit : Nat → UInt64 → Option (Jvm.JvmHeap Ext))
    (invokeSelectionGetCellState : Nat → UInt64 → Option (Jvm.JvmVal Ext))
    (invokeSelectionGetOffset : Nat → UInt64 → Option (Jvm.JvmVal Ext))
    (invokeHolderGetSessionState : Nat → Option (Jvm.JvmVal Ext)) : Prop where
  noSelectionToString :
    invokeNoSelectionToString = some (.str "NoSelection")
  transientBoxInit :
    ∀ r, ∃ jh', invokeTransientBoxInit r = some jh' ∧
      (readField jh' 0 "rect").bind extractRect = some r
  transientBoxGetRect :
    ∀ r, ∃ ret, invokeTransientBoxGetRect r = some ret ∧ extractRect ret = some r
  fixedBoxInit :
    ∀ tl w h r, ∃ jh', invokeFixedBoxInit tl w h r = some jh' ∧
      readField jh' 0 "topLeft" = some (.i64 tl) ∧
      readField jh' 0 "width" = some (.i32 w) ∧
      readField jh' 0 "height" = some (.i32 h)
  fixedBoxGetters :
    ∀ tl w h r,
      invokeFixedBoxGetTopLeft tl w h r = some (.i64 tl) ∧
      invokeFixedBoxGetWidth tl w h r = some (.i32 w) ∧
      invokeFixedBoxGetHeight tl w h r = some (.i32 h)
  selectionInit :
    ∀ cs off, ∃ jh', invokeSelectionInit cs off = some jh' ∧
      (readField jh' 0 "cellState").bind extractCellState = some cs ∧
      readField jh' 0 "offset" = some (.i64 off)
  selectionGetters :
    ∀ cs off,
      (∃ ret, invokeSelectionGetCellState cs off = some ret ∧ extractCellState ret = some cs) ∧
      invokeSelectionGetOffset cs off = some (.i64 off)
  holderGetSessionState :
    ∀ svId, ∃ ret, invokeHolderGetSessionState svId = some ret ∧ extractSessionValue ret = some svId

/-- Bundled cross-module assume-guarantee contract for `:ui-cells` combining
    `InteractableCellCalleeContract` and `SelectionStateCalleeContract`. -/
def UiCellsCalleeContract (interactableCellContract selectionStateContract : Prop) : Prop :=
  interactableCellContract ∧ selectionStateContract

/-- Exact JVM class, method, and descriptor strings for `CellWindowKt.getSelectedCellState`
    and `SelectionOverlayKt.isDraggingOrAnimating`. -/
def cellWindowKtClass : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowKt"
def getSelectedCellStateMethod : String := "getSelectedCellState"
def getSelectedCellStateDesc : String :=
  "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox;)Lcom/alexvanyo/composelife/model/CellState;"

def selectionOverlayKtClass : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt"
def isDraggingOrAnimatingMethod : String := "isDraggingOrAnimating"
def isDraggingOrAnimatingDesc : String :=
  "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;)Z"

/-- Exact Kotlin `CellWindowKt.getSelectedCellState` signed-box normalization `(left, top, right, bottom)`:
    - `width < 0` → `left = tlX + width + 1`, `right = tlX + 1`; otherwise `left = tlX`, `right = tlX + width`
    - `height < 0` → `top = tlY + height + 1`, `bottom = tlY + 1`; otherwise `top = tlY`, `bottom = tlY + height`. -/
def fixedBoxNormalizedBounds (tlX tlY w h : Int) : Int × Int × Int × Int :=
  let left := if w < 0 then tlX + w + 1 else tlX
  let right := if w < 0 then tlX + 1 else tlX + w
  let top := if h < 0 then tlY + h + 1 else tlY
  let bottom := if h < 0 then tlY + 1 else tlY + h
  (left, top, right, bottom)

/-- Whether cell coordinate `c` lies inside the half-open `CellWindow` produced by
    `CellWindowKt.getSelectedCellState` for a `FixedSelectingBox(topLeft = (tlX, tlY), width = w, height = h)`. -/
def inNormalizedFixedBox (tlX tlY w h : Int) (c : Coord) : Bool :=
  let (left, top, right, bottom) := fixedBoxNormalizedBounds tlX tlY w h
  decide (left ≤ c.1 ∧ c.1 < right ∧ top ≤ c.2 ∧ c.2 < bottom)

/-- Cross-module assume-guarantee contract for `CellWindowKt.getSelectedCellState`:
    for any board `cells` and non-overflowing signed 32-bit `FixedSelectingBox` `(tlX, tlY, w, h)`,
    invoking `getSelectedCellState` succeeds and returns the exact cropped `CellState` containing
    every live cell inside `inNormalizedFixedBox tlX tlY w h` with coordinates preserved verbatim. -/
def CellWindowGetSelectedCellStateContract {Ext : Type}
    (extractCells : Jvm.JvmVal Ext → Option (List Coord))
    (invokeGetSelectedCellState : List Coord → Int32 → Int32 → Int32 → Int32 → Option (Jvm.JvmVal Ext)) :
    Prop :=
  ∀ (board : List Coord) (tlX tlY w h : Int32),
    (-2147483648 : Int) ≤ tlX.toInt + w.toInt + 1 ∧ tlX.toInt + w.toInt + 1 ≤ 2147483647 →
    (-2147483648 : Int) ≤ tlX.toInt + 1 ∧ tlX.toInt + 1 ≤ 2147483647 →
    (-2147483648 : Int) ≤ tlX.toInt + w.toInt ∧ tlX.toInt + w.toInt ≤ 2147483647 →
    (-2147483648 : Int) ≤ tlY.toInt + h.toInt + 1 ∧ tlY.toInt + h.toInt + 1 ≤ 2147483647 →
    (-2147483648 : Int) ≤ tlY.toInt + 1 ∧ tlY.toInt + 1 ≤ 2147483647 →
    (-2147483648 : Int) ≤ tlY.toInt + h.toInt ∧ tlY.toInt + h.toInt ≤ 2147483647 →
    ∃ ret cropped,
      invokeGetSelectedCellState board tlX tlY w h = some ret ∧
      extractCells ret = some cropped ∧
      ∀ c : Coord,
        gridOfCells cropped c =
          (gridOfCells board c && inNormalizedFixedBox tlX.toInt tlY.toInt w.toInt h.toInt c)

/-- Cross-module assume-guarantee contract for `SelectionOverlayKt.isDraggingOrAnimating`:
    returns `true` (`.i32 1`) iff `anchors.positionOf(currentValue) ≠ requireOffset()`. -/
def SelectionOverlayIsDraggingContract {Ext : Type}
    (invokeIsDragging : UInt64 → UInt64 → Option (Jvm.JvmVal Ext)) : Prop :=
  ∀ (anchorPos currentOffset : UInt64),
    invokeIsDragging anchorPos currentOffset =
      some (.i32 (if anchorPos != currentOffset then 1 else 0))

end ComposeLife.UiCells.Contract

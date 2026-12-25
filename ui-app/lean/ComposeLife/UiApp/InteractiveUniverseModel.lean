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

import ComposeLife.UiApp.NavigationModel
import ComposeLife.UiCells.Model
import ComposeLife.Algorithm.Model
import ComposeLife.Navigation.Model

namespace ComposeLife.UiApp.InteractiveUniverseModel

open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiCells.Model
open ComposeLife.Algorithm.Model
open Navigation.Model

/-! ### Inline Action Card Navigation & Card Mutual Exclusion -/

/-- The 3 inline tabs inside `CellUniverseActionCard` (`InlineActionCardNavigation`). -/
inductive InlineTab where
  | speed
  | edit
  | settings
  deriving DecidableEq, Repr, Inhabited

/-- Stable deterministic `EntryId` matching `InlineActionCardNavigation.*.entryId`. -/
def InlineTab.entryId : InlineTab → EntryId
  | .speed => 0
  | .edit => 1
  | .settings => 2

/-- Pure model of the interactive card expansion & inline navigation state from
    `InteractiveCellUniverseState.kt` and `CellUniverseActionCardState.kt`. -/
structure InteractiveCardsState where
  isInfoCardExpanded : Bool := false
  isActionCardExpanded : Bool := false
  isActionCardTopCard : Bool := true
  inlineTab : InlineTab := .speed
  deriving DecidableEq, Repr, Inhabited

/-- Initial card state (`rememberSaveable` defaults in `InteractiveCellUniverseState.kt:187-190`
    and `CellUniverseActionCardState.kt:130-132`). -/
def initialCardsState : InteractiveCardsState := {}

/-- Exact model of `setIsInfoCardExpanded` (`InteractiveCellUniverseState.kt:193-199`). -/
def setIsInfoCardExpanded (c : InteractiveCardsState) (value : Bool) : InteractiveCardsState :=
  if value then
    { c with
      isInfoCardExpanded := true
      isActionCardExpanded := false
      isActionCardTopCard := false }
  else
    { c with isInfoCardExpanded := false }

/-- Exact model of `setIsActionCardExpanded` (`InteractiveCellUniverseState.kt:202-208`). -/
def setIsActionCardExpanded (c : InteractiveCardsState) (value : Bool) : InteractiveCardsState :=
  if value then
    { c with
      isActionCardExpanded := true
      isInfoCardExpanded := false
      isActionCardTopCard := true }
  else
    { c with isActionCardExpanded := false }

/-- Switching inline tab (`onSpeedClicked`, `onEditClicked`, `onSettingsClicked`). -/
def setInlineTab (c : InteractiveCardsState) (tab : InlineTab) : InteractiveCardsState :=
  { c with inlineTab := tab }

/-- Exact model of `CellUniverseActionCardState.canNavigateBack`
    (`CellUniverseActionCardState.kt:296-299`), where `enableBackHandler = isActionCardTopCard`
    and `expandedTargetState.current = isActionCardExpanded`. -/
def actionCardCanNavigateBack (c : InteractiveCardsState) : Bool :=
  c.isActionCardTopCard && c.isActionCardExpanded && (c.inlineTab != .speed)

/-- Exact model of `CellUniverseActionCardState.inlineOnBackPressed`
    (`CellUniverseActionCardState.kt:146-158`): returns `none` iff called on `Speed`
    (matching `error("Shouldn't be navigating back from speed")`). -/
def inlineOnBackPressed (c : InteractiveCardsState) : Option InteractiveCardsState :=
  match c.inlineTab with
  | .edit | .settings => some { c with inlineTab := .speed }
  | .speed => none

/-- Layer 2 `NavigationBackHandler` enablement (`InteractiveCellUniverseState.kt:239`). -/
def actionCardBackEnabled (c : InteractiveCardsState) : Bool :=
  c.isActionCardExpanded

/-- Layer 3 `NavigationBackHandler` enablement (`InteractiveCellUniverseState.kt:225`). -/
def infoCardBackEnabled (c : InteractiveCardsState) : Bool :=
  c.isInfoCardExpanded && !c.isActionCardTopCard

/-- Structural invariant on `InteractiveCardsState`:
    1. Mutual exclusion: info card and action card are never simultaneously expanded.
    2. Top-card consistency: an expanded card is always the top card (`!isActionCardTopCard` for info,
       `isActionCardTopCard` for action). -/
structure CardsValid (c : InteractiveCardsState) : Prop where
  mutex : ¬(c.isInfoCardExpanded = true ∧ c.isActionCardExpanded = true)
  infoTop : c.isInfoCardExpanded = true → c.isActionCardTopCard = false
  actionTop : c.isActionCardExpanded = true → c.isActionCardTopCard = true

/-- User UI actions on the interactive cards. -/
inductive CardAction where
  | expandInfo (value : Bool)
  | expandAction (value : Bool)
  | selectTab (tab : InlineTab)
  deriving DecidableEq, Repr, Inhabited

/-- Apply a card UI action. -/
def stepCardAction (c : InteractiveCardsState) : CardAction → InteractiveCardsState
  | .expandInfo v => setIsInfoCardExpanded c v
  | .expandAction v => setIsActionCardExpanded c v
  | .selectTab t => setInlineTab c t

/-! ### 5-Layer Universal Back-Handler Stack -/

/-- Combined app navigation backstack + interactive universe cards state. -/
structure FullBackState where
  nav : AppBackstackState
  cards : InteractiveCardsState
  deriving DecidableEq, Repr, Inhabited

/-- Initial whole-app back state: root `[CellUniverse]` with both cards collapsed on `Speed`. -/
def initialFullBackState : FullBackState :=
  { nav := initialAppBackstack, cards := initialCardsState }

/-- Combined invariant: top-level backstack valid AND interactive cards valid. -/
structure FullBackValid (s : FullBackState) : Prop where
  navValid : AppBackstackValid s.nav
  cardsValid : CardsValid s.cards

/-- Outcome of pressing the system/hardware Back button through the 5-layer stack. -/
inductive BackOutcome where
  | handled (next : FullBackState)
  | exitApp
  | crashed
  deriving DecidableEq, Repr, Inhabited

/-- Linear termination rank bounding the exact number of in-app back presses before `exitApp`:
    `(nav.depth - 1) + 1[any card expanded] + 1[action card expanded ∧ tab ≠ Speed]`.
    Always bounded by `nav.depth + 1`. -/
def backRank (s : FullBackState) : Nat :=
  (s.nav.depth - 1) +
  (if s.cards.isInfoCardExpanded || s.cards.isActionCardExpanded then 1 else 0) +
  (if s.cards.isActionCardExpanded && (s.cards.inlineTab != .speed) then 1 else 0)

/-- Exact 5-layer LIFO back-button dispatch when `CellUniversePane` is active at root (`nav.depth = 1`)
    and Settings/DeserializationInfo panes cover the screen at `nav.depth > 1`:
    - If `nav.canNavigateBack` (Layer 4): pop app backstack (`ComposeLifeAppUiWithLoadedPreferences`).
    - Else if Layer 1 (`actionCardCanNavigateBack`): pop inline tab to `Speed` (`CellUniverseActionCard`).
    - Else if Layer 2 (`actionCardBackEnabled`): collapse ActionCard (`InteractiveCellUniverseState`).
    - Else if Layer 3 (`infoCardBackEnabled`): collapse InfoCard (`InteractiveCellUniverseState`).
    - Else (Layer 5): `exitApp` (`desktop-app/Main.kt` `onBackCompletedFallback = exitApplication`). -/
def stepFiveLayerBack (w : WindowMetrics) (s : FullBackState) : BackOutcome :=
  if s.nav.canNavigateBack then
    match stepAppNav s.nav (.onBackPressed w) with
    | some nav' => .handled { s with nav := nav' }
    | none => .crashed
  else if actionCardCanNavigateBack s.cards then
    match inlineOnBackPressed s.cards with
    | some cards' => .handled { s with cards := cards' }
    | none => .crashed
  else if actionCardBackEnabled s.cards then
    .handled { s with cards := setIsActionCardExpanded s.cards false }
  else if infoCardBackEnabled s.cards then
    .handled { s with cards := setIsInfoCardExpanded s.cards false }
  else
    .exitApp

/-- Alternative 5-layer LIFO dispatch modeling a dialog destination (`isDialog = true`) where
    `CellUniversePane` remains composed beneath the dialog and Layers 1–3 preempt Layer 4:
    Layer 1 → Layer 2 → Layer 3 → Layer 4 → Layer 5 (`exitApp`). -/
def stepFiveLayerBackWithBackgroundPane (w : WindowMetrics) (s : FullBackState) : BackOutcome :=
  if actionCardCanNavigateBack s.cards then
    match inlineOnBackPressed s.cards with
    | some cards' => .handled { s with cards := cards' }
    | none => .crashed
  else if actionCardBackEnabled s.cards then
    .handled { s with cards := setIsActionCardExpanded s.cards false }
  else if infoCardBackEnabled s.cards then
    .handled { s with cards := setIsInfoCardExpanded s.cards false }
  else if s.nav.canNavigateBack then
    match stepAppNav s.nav (.onBackPressed w) with
    | some nav' => .handled { s with nav := nav' }
    | none => .crashed
  else
    .exitApp

/-- Iterated execution of a single-step back dispatcher until `exitApp` or `k` presses elapse. -/
def pressBackUntilExit (step : FullBackState → BackOutcome) : Nat → FullBackState → BackOutcome
  | 0, s => .handled s
  | k + 1, s =>
    match step s with
    | .handled s' => pressBackUntilExit step k s'
    | .exitApp => .exitApp
    | .crashed => .crashed

/-! ### Interactive Universe Editing, ActionControlRow & Keyboard Shortcuts -/

/-- Pure model of the mutable editing/simulation state manipulated by
    `InteractiveCellUniverseEditingState`, `ActionControlRowState`, and `onKeyEvent`. -/
structure UniverseEditingState where
  board : CellGrid
  selection : SelectionStateModel
  isRunning : Bool
  clipboard : Option CellGrid
  deriving DecidableEq, Repr, Inhabited

/-- Exact model of `InteractiveCellUniverseEditingState.onCopy(isCut)`
    (`InteractiveCellUniverseState.kt:258-287`), reusing `ComposeLife.UiCells.Model` directly. -/
def editingOnCopyCut (isCut : Bool) (st : UniverseEditingState) : Bool × UniverseEditingState :=
  match st.selection with
  | .fixedSelectingBox topLeft width height =>
    if width != 0 && height != 0 then
      let selected := getSelectedCellsModel st.board (.fixedSelectingBox topLeft width height)
      let board' := if isCut then subtractCells st.board selected else st.board
      (true, { st with board := board', clipboard := some selected })
    else
      (false, st)
  | .noSelection | .transientSelectingBox | .selection _ _ => (false, st)

/-- Exact model of `editingState.onCopy()`. -/
def editingOnCopy (st : UniverseEditingState) : Bool × UniverseEditingState :=
  editingOnCopyCut false st

/-- Exact model of `editingState.onCut()`. -/
def editingOnCut (st : UniverseEditingState) : Bool × UniverseEditingState :=
  editingOnCopyCut true st

/-- Exact model of `editingState.setSelectionToCellState(cellState)` at a target offset. -/
def editingSetSelectionToCellState (st : UniverseEditingState) (cells : CellGrid) (offset : Int × Int) :
    UniverseEditingState :=
  { st with selection := .selection cells offset }

/-- Exact model of `editingState.onPaste()` given successful clipboard parse at target `pasteOffset`. -/
def editingOnPaste (st : UniverseEditingState) (pasteOffset : Int × Int) : UniverseEditingState :=
  match st.clipboard with
  | some cells => editingSetSelectionToCellState st cells pasteOffset
  | none => st

/-- Exact model of `editingState.onApplyPaste()` (`InteractiveCellUniverseState.kt:306-328`):
    translates `cells` by `offset - boundingBox.topLeft`, unions into `board`, and clears selection. -/
def editingOnApplyPaste (st : UniverseEditingState) : Bool × UniverseEditingState :=
  match st.selection with
  | .selection cells offset =>
    let bb := boundingBoxCells cells
    let dx := offset.1 - bb.1
    let dy := offset.2 - bb.2.1
    let board' := unionCells st.board (translateCells dx dy cells)
    (true, { st with board := board', selection := .noSelection })
  | .noSelection | .transientSelectingBox | .fixedSelectingBox _ _ _ => (false, st)

/-- Exact model of `editingState.onSelectAll()` (`InteractiveCellUniverseState.kt:330-342`).
    Note: Kotlin `IntRect.width = right - left`, and `onSelectAll` passes `width = boundingBox.width + 1`,
    `height = boundingBox.height + 1`. -/
def editingOnSelectAll (st : UniverseEditingState) : UniverseEditingState :=
  let bb := boundingBoxCells st.board
  let w := (bb.2.2.1 - bb.1) + 1
  let h := (bb.2.2.2 - bb.2.1) + 1
  { st with selection := .fixedSelectingBox (bb.1, bb.2.1) w h }

/-- Exact model of `editingState.onClearSelection()` (`InteractiveCellUniverseState.kt:344-347`). -/
def editingOnClearSelection (st : UniverseEditingState) : UniverseEditingState :=
  { st with selection := .noSelection }

/-- Pure model of `ActionControlRowState.isElevated` (`CellUniverseActionCardState.kt:224-227`). -/
def actionControlRowIsElevated (isInProgress currentExpanded canScrollForward : Bool) : Bool :=
  !isInProgress && currentExpanded && canScrollForward

/-- Keyboard key types handled by `InteractiveCellUniverse.kt:98-144`. -/
inductive AppKey where
  | spacebar
  | keyA
  | keyC
  | keyV
  | keyX
  | escape
  | other (keyCode : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- Key event model (`KeyEventType.KeyDown` vs other, `key`, `isCtrlPressed`). -/
structure KeyEventModel where
  isKeyDown : Bool
  key : AppKey
  isCtrlPressed : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Exact model of `InteractiveCellUniverse.kt:98-144` `onKeyEvent` lambda. -/
def handleKeyEvent (st : UniverseEditingState) (ev : KeyEventModel) (pasteOffset : Int × Int) :
    Bool × UniverseEditingState :=
  if !ev.isKeyDown then
    (false, st)
  else
    match ev.key with
    | .spacebar => (true, { st with isRunning := !st.isRunning })
    | .keyA =>
      if ev.isCtrlPressed then (true, editingOnSelectAll st) else (false, st)
    | .keyC =>
      if ev.isCtrlPressed then editingOnCopy st else (false, st)
    | .keyV =>
      if ev.isCtrlPressed then (true, editingOnPaste st pasteOffset) else (false, st)
    | .keyX =>
      if ev.isCtrlPressed then editingOnCut st else (false, st)
    | .escape => (true, editingOnClearSelection st)
    | .other _ => (false, st)

/-- Predicate identifying key events that `InteractiveCellUniverse`'s `onKeyEvent` must ignore. -/
def isUnhandledKeyEvent (ev : KeyEventModel) : Bool :=
  if !ev.isKeyDown then true
  else
    match ev.key with
    | .spacebar | .escape => false
    | .keyA | .keyC | .keyV | .keyX => !ev.isCtrlPressed
    | .other _ => true

end ComposeLife.UiApp.InteractiveUniverseModel

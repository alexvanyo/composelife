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

import ComposeJvmSemantics

namespace UiCells.InteractableCellUiModel
open ComposeJvm

/-- The 4 visual/logical cell states in `InteractableCellKt.DrawState`. -/
inductive CellDrawState where
  | alive
  | pendingAlive
  | dead
  | pendingDead
  deriving DecidableEq, Repr, Inhabited

/-- Logical toggle value of a `CellDrawState` (`true` for `Alive` / `PendingAlive`). -/
def CellDrawState.isAliveValue : CellDrawState → Bool
  | .alive | .pendingAlive => true
  | .dead | .pendingDead => false

/-- ToggleableState label corresponding to `CellDrawState`. -/
def CellDrawState.toggleableStateName (s : CellDrawState) : String :=
  if s.isAliveValue then "On" else "Off"

/-- Expected drawn color (`none` for `Dead`, since `Color.Unspecified` is not drawn). -/
def CellDrawState.drawnColor? (aliveColor pendingAliveColor pendingDeadColor : UInt64) :
    CellDrawState → Option UInt64
  | .alive => some aliveColor
  | .pendingAlive => some pendingAliveColor
  | .dead => none
  | .pendingDead => some pendingDeadColor

/-- Pure UI-tree specification of `InteractableCell`. -/
def interactableCellUi (onClickTarget descTarget toggleTarget drawTarget : String)
    (onLongClickOpt : Option String) : List UiNode :=
  [ .canvas drawTarget
      [ .semanticsLambda false descTarget,
        .combinedClickable (some "Switch") onClickTarget onLongClickOpt,
        .semanticsLambda false toggleTarget ] ]

end UiCells.InteractableCellUiModel

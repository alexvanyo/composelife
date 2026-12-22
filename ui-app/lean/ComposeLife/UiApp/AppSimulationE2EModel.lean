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

import ComposeLife.UiApp.InteractiveUniverseModel
import ComposeLife.UiCells.Model
import ComposeLife.UiCells.Contract
import ComposeLife.Algorithm.Model
import ComposeLife.Algorithm.Contract
import ComposeLife.Preferences.Model
import ComposeLife.Database.Model
import ComposeLife.Database.Contract

namespace ComposeLife.UiApp.AppSimulationE2EModel

open ComposeLife.Algorithm.Model
open ComposeLife.Algorithm.Contract
open ComposeLife.UiCells.Model
open ComposeLife.UiCells.Contract
open ComposeLife.UiApp.InteractiveUniverseModel
open Preferences.Model
open Database.Model

/-- Enter a finite pattern `pattern : CellGrid` onto `board` by toggling each coordinate alive
    via `:algorithm`'s `withCell` (matching clicking each `InteractableCell`). -/
def enterPatternByToggles (board : CellGrid) (pattern : CellGrid) : CellGrid :=
  pattern.foldl (fun acc c => withCell acc c true) board

/-- Pure model of a single step of `TemporalGameOfLifeState` parameterized by a verified
    algorithm stepper `stepAlgo : AlgorithmTypeModel → CellGrid → Nat → CellGrid`. -/
def stepSimulationOnce (stepAlgo : AlgorithmTypeModel → CellGrid → Nat → CellGrid)
    (alg : AlgorithmTypeModel) (generationsPerStep : Nat) (board : CellGrid) : CellGrid :=
  stepAlgo alg board generationsPerStep

/-- Iterated `k` simulation steps with `generationsPerStep` generations per step under `alg`. -/
def stepSimulationN (stepAlgo : AlgorithmTypeModel → CellGrid → Nat → CellGrid)
    (alg : AlgorithmTypeModel) (generationsPerStep : Nat) : Nat → CellGrid → CellGrid
  | 0, board => board
  | k + 1, board =>
    stepSimulationN stepAlgo alg generationsPerStep k
      (stepSimulationOnce stepAlgo alg generationsPerStep board)

/-- Predicate that a stepper implementation `stepAlgo` satisfies the mathematical B3/S23 Conway
    specification for EVERY `AlgorithmTypeModel` (`hashLife`, `leanHashLife`, `flatLeanHashLife`,
    `naive`), matching `:algorithm`'s discharged `StepCellStateContract`. -/
def AlgorithmStepperSound (stepAlgo : AlgorithmTypeModel → CellGrid → Nat → CellGrid) : Prop :=
  ∀ (alg : AlgorithmTypeModel) (board : CellGrid) (g : Nat),
    gridOfCells (stepAlgo alg board g) = conwayIterate g (gridOfCells board)

/-- Pure model of `TemporalGameOfLifeState` initialized on cold start by
    `rememberCellUniversePaneState`. -/
structure ColdStartTemporalState where
  seedCellState : CellGrid
  isRunning : Bool
  metadataId : Option CellStateIdModel
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `CellUniversePaneStateKt$rememberCellUniversePaneState$1$1`:
    queries `Database.Model.getAutosavedCellStates db`; if an autosaved row exists (taking the
    most recent autosaved row) and deserializes via `decodeRle`, initializes `TemporalGameOfLifeState`
    with that pattern and `isRunning = false`; otherwise falls back to `gosperGliderGunCells`
    with `metadataId = none` and `isRunning = false`. -/
def coldStartTemporalState (decodeRle : String → Option CellGrid) (db : DatabaseState) :
    ColdStartTemporalState :=
  match (getAutosavedCellStates db).reverse with
  | row :: _ =>
    match row.serializedCellState.bind decodeRle with
    | some cells => { seedCellState := cells, isRunning := false, metadataId := some row.id }
    | none => { seedCellState := gosperGliderGunCells, isRunning := false, metadataId := none }
  | [] =>
    { seedCellState := gosperGliderGunCells, isRunning := false, metadataId := none }

/-- Pure model of `CellUniversePaneState` lifecycle phases (`LoadingCellState` vs `LoadedCellState`). -/
inductive CellUniversePanePhase where
  | loading
  | loaded (temporal : ColdStartTemporalState)
  deriving DecidableEq, Repr, Inhabited

/-- Exact phase transition of `rememberCellUniversePaneState`: returns `.loading` whenever either
    retained slot is `none`, and `.loaded` once both slots are populated. -/
def resolvePanePhase (retainedInitial : Option CellGrid)
    (retainedTemporal : Option ColdStartTemporalState) : CellUniversePanePhase :=
  match retainedInitial, retainedTemporal with
  | some _, some t => .loaded t
  | _, _ => .loading

end ComposeLife.UiApp.AppSimulationE2EModel

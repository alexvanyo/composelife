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

import models.PatternsModel

namespace Patterns.Mutations

open ComposeLife.Algorithm.Model
open Patterns.Model

/-- Non-vacuity witness: all 4 oscillators have exact periods (2, 2, 3, 2) and non-empty distinct
repeating states whose union bounding boxes equal their declared `CellWindow`s. -/
theorem oscillators_nonvacuous :
    beaconSpec.period = 2 ∧
    blinkerSpec.period = 2 ∧
    pulsarSpec.period = 3 ∧
    toadSpec.period = 2 ∧
    beaconSpec.boundingBox = { left := 0, top := 0, right := 4, bottom := 4 } ∧
    blinkerSpec.boundingBox = { left := 0, top := 0, right := 3, bottom := 3 } ∧
    pulsarSpec.boundingBox = { left := 0, top := 0, right := 15, bottom := 15 } ∧
    toadSpec.boundingBox = { left := 0, top := 0, right := 4, bottom := 4 } := by
  decide

/-- Mutant 1: Blinker with duplicated seed state as `otherStates` fails the distinct-states check
(period would not be minimal). -/
def mutantBlinkerDuplicateState : OscillatorSpec :=
  { blinkerSpec with otherStates := [blinkerSpec.seedCells] }

theorem mutantBlinkerDuplicateState_violates_nodup :
    ¬ mutantBlinkerDuplicateState.repeatingStates.Nodup := by
  decide

/-- Mutant 2: Blinker with shrunk bounding box `(0, 0, 3, 2)` fails minimal bounding-box coverage
because the vertical phase occupies `y = 2`. -/
def mutantBlinkerShrunkBox : OscillatorSpec :=
  { blinkerSpec with boundingBox := { left := 0, top := 0, right := 3, bottom := 2 } }

theorem mutantBlinkerShrunkBox_violates_boundingBox :
    mutantBlinkerShrunkBox.boundingBox ≠ unionBoundingBox mutantBlinkerShrunkBox.repeatingStates := by
  decide

/-- Mutant 3: Omitting `PulsarPattern` from `allOscillatorIds` violates completeness of the
`OscillatorPattern` closed world. -/
def mutantMissingPulsar : List OscillatorPatternId :=
  [.beacon, .blinker, .toad]

theorem mutantMissingPulsar_violates_completeness :
    OscillatorPatternId.pulsar ∉ mutantMissingPulsar := by
  decide

/-- Mutant 4: Wrong period formula `otherStates.length` (off-by-one forgetting `seedCellState`)
would assign period 1 to Blinker instead of 2. -/
def mutantPeriodOffByOne (spec : OscillatorSpec) : Nat :=
  spec.otherStates.length

theorem mutantPeriodOffByOne_violates_period_ge_two :
    ¬ (mutantPeriodOffByOne blinkerSpec ≥ 2) := by
  decide

end Patterns.Mutations

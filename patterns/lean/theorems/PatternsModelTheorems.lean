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
import proofs.PatternsModelProofs

namespace Patterns

open ComposeLife.Algorithm.Model
open Patterns.Model

theorem blinker_oscillates_period_two :
    let s0 := blinkerSpec.seedCells
    let s1 := parsePlaintextCells blinkerOther0Raw
    blinkerSpec.period = 2 ∧
    s0 ≠ s1 ∧
    conwayNextGen (gridOfCells s0) = gridOfCells s1 ∧
    conwayNextGen (gridOfCells s1) = gridOfCells s0 ∧
    conwayIterate 2 (gridOfCells s0) = gridOfCells s0 :=
  blinker_oscillates_period_two_Impl

theorem toad_oscillates_period_two :
    let s0 := toadSpec.seedCells
    let s1 := parsePlaintextCells toadOther0Raw
    toadSpec.period = 2 ∧
    s0 ≠ s1 ∧
    conwayNextGen (gridOfCells s0) = gridOfCells s1 ∧
    conwayNextGen (gridOfCells s1) = gridOfCells s0 ∧
    conwayIterate 2 (gridOfCells s0) = gridOfCells s0 :=
  toad_oscillates_period_two_Impl

theorem beacon_oscillates_period_two :
    let s0 := beaconSpec.seedCells
    let s1 := parsePlaintextCells beaconOther0Raw
    beaconSpec.period = 2 ∧
    s0 ≠ s1 ∧
    conwayNextGen (gridOfCells s0) = gridOfCells s1 ∧
    conwayNextGen (gridOfCells s1) = gridOfCells s0 ∧
    conwayIterate 2 (gridOfCells s0) = gridOfCells s0 :=
  beacon_oscillates_period_two_Impl

theorem pulsar_oscillates_period_three :
    let s0 := pulsarSpec.seedCells
    let s1 := pulsarOther0Cells
    let s2 := pulsarOther1Cells
    parsePlaintextCells pulsarSeedRaw = s0 ∧
    parsePlaintextCells pulsarOther0Raw = s1 ∧
    parsePlaintextCells pulsarOther1Raw = s2 ∧
    pulsarSpec.period = 3 ∧
    s0 ≠ s1 ∧ s1 ≠ s2 ∧ s0 ≠ s2 ∧
    conwayNextGen (gridOfCells s0) = gridOfCells s1 ∧
    conwayNextGen (gridOfCells s1) = gridOfCells s2 ∧
    conwayNextGen (gridOfCells s2) = gridOfCells s0 ∧
    conwayIterate 3 (gridOfCells s0) = gridOfCells s0 :=
  pulsar_oscillates_period_three_Impl

theorem all_oscillators_period_and_distinct :
    allOscillators.length = 4 ∧
    (∀ spec ∈ allOscillators,
      spec.period ≥ 2 ∧
      spec.repeatingStates.length = spec.period ∧
      spec.repeatingStates.Nodup) :=
  all_oscillators_period_and_distinct_Impl

theorem all_oscillators_bounding_box_minimal :
    ∀ spec ∈ allOscillators,
      spec.boundingBox = unionBoundingBox spec.repeatingStates ∧
      spec.boundingBox.left < spec.boundingBox.right ∧
      spec.boundingBox.top < spec.boundingBox.bottom :=
  all_oscillators_bounding_box_minimal_Impl

theorem oscillator_generation_periodic (spec : OscillatorSpec) (gen : Nat) :
    spec.generationState (gen + spec.period) = spec.generationState gen :=
  oscillator_generation_periodic_Impl spec gen

theorem oscillator_kotlinListEntry_matches_generationState (spec : OscillatorSpec) (idx : Nat) :
    spec.kotlinListEntry idx = spec.generationState (idx + 1) :=
  oscillator_kotlinListEntry_matches_generationState_Impl spec idx

theorem still_lifes_are_fixed_points :
    ∀ spec ∈ allStillLifes,
      conwayNextGen (gridOfCells spec.seedCells) = gridOfCells spec.seedCells :=
  still_lifes_are_fixed_points_Impl

theorem glider_translates_period_four :
    let s0 := gliderSpec.seedCells
    let s1 := parsePlaintextCells gliderOther0Raw
    let s2 := parsePlaintextCells gliderOther1Raw
    let s3 := parsePlaintextCells gliderOther2Raw
    gliderSpec.period = 4 ∧
    conwayNextGen (gridOfCells s0) = gridOfCells s1 ∧
    conwayNextGen (gridOfCells s1) = gridOfCells s2 ∧
    conwayNextGen (gridOfCells s2) = gridOfCells s3 ∧
    conwayNextGen (gridOfCells s3) = translateGridFn 1 1 (gridOfCells s0) ∧
    conwayIterate 4 (gridOfCells s0) = translateGridFn 1 1 (gridOfCells s0) :=
  glider_translates_period_four_Impl

theorem lightweightSpaceship_translates_period_four :
    let s0 := lightweightSpaceshipSpec.seedCells
    let s1 := parsePlaintextCells lwssOther0Raw
    let s2 := parsePlaintextCells lwssOther1Raw
    let s3 := parsePlaintextCells lwssOther2Raw
    lightweightSpaceshipSpec.period = 4 ∧
    conwayNextGen (gridOfCells s0) = gridOfCells s1 ∧
    conwayNextGen (gridOfCells s1) = gridOfCells s2 ∧
    conwayNextGen (gridOfCells s2) = gridOfCells s3 ∧
    conwayNextGen (gridOfCells s3) = translateGridFn (-2) 0 (gridOfCells s0) ∧
    conwayIterate 4 (gridOfCells s0) = translateGridFn (-2) 0 (gridOfCells s0) :=
  lightweightSpaceship_translates_period_four_Impl

theorem gosperGliderGun_seed_matches_algorithm_model :
    parsePlaintextCells gosperGliderGunSeedRaw = gosperGliderGunCells :=
  gosperGliderGun_seed_matches_algorithm_model_Impl

theorem oscillatorSealedEnum_bijection :
    allOscillatorIds.length = 4 ∧
    allOscillatorIds.Nodup ∧
    (∀ p : OscillatorPatternId,
      p ∈ allOscillatorIds ∧
      allOscillatorIds[p.ordinal]? = some p ∧
      OscillatorPatternId.fromName? p.sealedName = some p) :=
  oscillatorSealedEnum_bijection_Impl

theorem methuselahSealedEnum_bijection :
    allMethuselahIds.length = 3 ∧
    allMethuselahIds.Nodup ∧
    (∀ p : MethuselahPatternId,
      p ∈ allMethuselahIds ∧
      allMethuselahIds[p.ordinal]? = some p ∧
      MethuselahPatternId.fromName? p.sealedName = some p) :=
  methuselahSealedEnum_bijection_Impl

theorem gameOfLifeTestPatternSealedEnum_bijection :
    allGameOfLifeTestPatternIds.length = 19 ∧
    allGameOfLifeTestPatternIds.Nodup ∧
    (∀ p : GameOfLifeTestPatternId,
      p ∈ allGameOfLifeTestPatternIds ∧
      allGameOfLifeTestPatternIds[p.ordinal]? = some p ∧
      GameOfLifeTestPatternId.fromName? p.sealedName = some p) :=
  gameOfLifeTestPatternSealedEnum_bijection_Impl

end Patterns

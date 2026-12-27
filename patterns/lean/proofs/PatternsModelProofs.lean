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

namespace Patterns

open ComposeLife.Algorithm.Model
open Patterns.Model

/-!
# Proofs of `:patterns` Model Theorems

Proves exact Conway's Game of Life B3/S23 evolution (oscillation periods, still-life fixed
points, spaceship translations), bounding-box minimality, Gosper Glider Gun alignment with
`:algorithm`, and `SealedEnum` bijections.
-/

-- =========================================================================
-- Bounded-Box Conway Next-Generation Equivalence Helper
-- =========================================================================

/-- Whether every coordinate in `cells` lies strictly inside `[xMin, xMax] × [yMin, yMax]`. -/
private def allInBounds (cells : List Coord) (xMin xMax yMin yMax : Int) : Bool :=
  cells.all fun (x, y) => decide (xMin ≤ x ∧ x ≤ xMax ∧ yMin ≤ y ∧ y ≤ yMax)

private theorem mem_bounds_of_allInBounds {cells : List Coord} {xMin xMax yMin yMax : Int}
    (h : allInBounds cells xMin xMax yMin yMax = true) {c : Coord} (hc : gridOfCells cells c = true) :
    xMin ≤ c.1 ∧ c.1 ≤ xMax ∧ yMin ≤ c.2 ∧ c.2 ≤ yMax := by
  unfold gridOfCells at hc
  rw [List.contains_iff_mem] at hc
  unfold allInBounds at h
  rw [List.all_eq_true] at h
  have h1 := h c hc
  simpa using h1

private theorem gridOfCells_false_outside {cells : List Coord} {xMin xMax yMin yMax : Int}
    (h : allInBounds cells xMin xMax yMin yMax = true) {c : Coord}
    (hout : c.1 < xMin ∨ xMax < c.1 ∨ c.2 < yMin ∨ yMax < c.2) :
    gridOfCells cells c = false := by
  cases hg : gridOfCells cells c with
  | false => rfl
  | true =>
    have hb := mem_bounds_of_allInBounds h hg
    omega

private theorem neighborCount_zero_far_outside {cells : List Coord} {xMin xMax yMin yMax : Int}
    (h : allInBounds cells xMin xMax yMin yMax = true) {c : Coord}
    (hout : c.1 < xMin - 1 ∨ xMax + 1 < c.1 ∨ c.2 < yMin - 1 ∨ yMax + 1 < c.2) :
    neighborCount (gridOfCells cells) c = 0 := by
  unfold neighborCount
  have hnil : (mooreNeighbors c).filter (gridOfCells cells) = [] := by
    rw [List.filter_eq_nil_iff]
    intro n hn
    unfold mooreNeighbors mooreOffsets at hn
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with ⟨⟨dx, dy⟩, hmem, rfl⟩
    have hnb : gridOfCells cells (c.1 + dx, c.2 + dy) = false := by
      apply gridOfCells_false_outside h
      rcases hmem with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
        cases h1 <;> omega
    simp [hnb]
  simp [hnil]

/-- Check `conwayNextGen (gridOfCells a) c == gridOfCells b c` on every cell in the integer box
`[x0, x0 + w) × [y0, y0 + h)`. -/
private def checkNextGenBox (a b : List Coord) (x0 y0 : Int) (w h : Nat) : Bool :=
  (List.range h).all fun dy =>
    (List.range w).all fun dx =>
      let c : Coord := (x0 + (dx : Int), y0 + (dy : Int))
      conwayNextGen (gridOfCells a) c == gridOfCells b c

private theorem checkNextGenBox_sound {a b : List Coord} {x0 y0 : Int} {w h : Nat}
    (hchk : checkNextGenBox a b x0 y0 w h = true) {c : Coord}
    (hx1 : x0 ≤ c.1) (hx2 : c.1 < x0 + (w : Int))
    (hy1 : y0 ≤ c.2) (hy2 : c.2 < y0 + (h : Int)) :
    conwayNextGen (gridOfCells a) c = gridOfCells b c := by
  unfold checkNextGenBox at hchk
  rw [List.all_eq_true] at hchk
  have hdy : (c.2 - y0).toNat ∈ List.range h := by
    rw [List.mem_range]; omega
  have hrow := hchk (c.2 - y0).toNat hdy
  rw [List.all_eq_true] at hrow
  have hdx : (c.1 - x0).toNat ∈ List.range w := by
    rw [List.mem_range]; omega
  have hcell := hrow (c.1 - x0).toNat hdx
  have hxEq : x0 + ((c.1 - x0).toNat : Int) = c.1 := by omega
  have hyEq : y0 + ((c.2 - y0).toNat : Int) = c.2 := by omega
  have hcEq : (x0 + ((c.1 - x0).toNat : Int), y0 + ((c.2 - y0).toNat : Int)) = c :=
    Prod.ext hxEq hyEq
  rw [hcEq, beq_iff_eq] at hcell
  exact hcell

/-- General exact-evolution lemma: if `a` is supported in `[x0+1, x0+w-2] × [y0+1, y0+h-2]`,
`b` is supported in `[x0, x0+w-1] × [y0, y0+h-1]`, and `checkNextGenBox` succeeds, then
`conwayNextGen (gridOfCells a) = gridOfCells b` on the ENTIRE unbounded `ℤ × ℤ` lattice. -/
private theorem conwayNextGen_eq_of_box {a b : List Coord} (x0 y0 : Int) (w h : Nat)
    (ha : allInBounds a (x0 + 1) (x0 + (w : Int) - 2) (y0 + 1) (y0 + (h : Int) - 2) = true)
    (hb : allInBounds b x0 (x0 + (w : Int) - 1) y0 (y0 + (h : Int) - 1) = true)
    (hchk : checkNextGenBox a b x0 y0 w h = true) :
    conwayNextGen (gridOfCells a) = gridOfCells b := by
  funext c
  by_cases hin : x0 ≤ c.1 ∧ c.1 < x0 + (w : Int) ∧ y0 ≤ c.2 ∧ c.2 < y0 + (h : Int)
  · exact checkNextGenBox_sound hchk hin.1 hin.2.1 hin.2.2.1 hin.2.2.2
  · have houtB : c.1 < x0 ∨ x0 + (w : Int) - 1 < c.1 ∨ c.2 < y0 ∨ y0 + (h : Int) - 1 < c.2 := by
      omega
    have houtA : c.1 < x0 + 1 ∨ x0 + (w : Int) - 2 < c.1 ∨
        c.2 < y0 + 1 ∨ y0 + (h : Int) - 2 < c.2 := by omega
    have hfarA : c.1 < (x0 + 1) - 1 ∨ (x0 + (w : Int) - 2) + 1 < c.1 ∨
        c.2 < (y0 + 1) - 1 ∨ (y0 + (h : Int) - 2) + 1 < c.2 := by omega
    have hga : gridOfCells a c = false := gridOfCells_false_outside ha houtA
    have hgb : gridOfCells b c = false := gridOfCells_false_outside hb houtB
    have hnc : neighborCount (gridOfCells a) c = 0 := neighborCount_zero_far_outside ha hfarA
    unfold conwayNextGen
    rw [hga, hnc, hgb]
    rfl

-- =========================================================================
-- Oscillator Evolution & Periodicity Proofs
-- =========================================================================

theorem blinker_oscillates_period_two_Impl :
    let s0 := blinkerSpec.seedCells
    let s1 := parsePlaintextCells blinkerOther0Raw
    blinkerSpec.period = 2 ∧
    s0 ≠ s1 ∧
    conwayNextGen (gridOfCells s0) = gridOfCells s1 ∧
    conwayNextGen (gridOfCells s1) = gridOfCells s0 ∧
    conwayIterate 2 (gridOfCells s0) = gridOfCells s0 := by
  have h1 : conwayNextGen (gridOfCells blinkerSpec.seedCells) =
      gridOfCells (parsePlaintextCells blinkerOther0Raw) :=
    conwayNextGen_eq_of_box (-1) (-1) 5 5 rfl rfl rfl
  have h2 : conwayNextGen (gridOfCells (parsePlaintextCells blinkerOther0Raw)) =
      gridOfCells blinkerSpec.seedCells :=
    conwayNextGen_eq_of_box (-1) (-1) 5 5 rfl rfl rfl
  refine ⟨rfl, by decide, h1, h2, ?_⟩
  simp [conwayIterate, h1, h2]

theorem toad_oscillates_period_two_Impl :
    let s0 := toadSpec.seedCells
    let s1 := parsePlaintextCells toadOther0Raw
    toadSpec.period = 2 ∧
    s0 ≠ s1 ∧
    conwayNextGen (gridOfCells s0) = gridOfCells s1 ∧
    conwayNextGen (gridOfCells s1) = gridOfCells s0 ∧
    conwayIterate 2 (gridOfCells s0) = gridOfCells s0 := by
  have h1 : conwayNextGen (gridOfCells toadSpec.seedCells) =
      gridOfCells (parsePlaintextCells toadOther0Raw) :=
    conwayNextGen_eq_of_box (-1) (-1) 6 6 rfl rfl rfl
  have h2 : conwayNextGen (gridOfCells (parsePlaintextCells toadOther0Raw)) =
      gridOfCells toadSpec.seedCells :=
    conwayNextGen_eq_of_box (-1) (-1) 6 6 rfl rfl rfl
  refine ⟨rfl, by decide, h1, h2, ?_⟩
  simp [conwayIterate, h1, h2]

theorem beacon_oscillates_period_two_Impl :
    let s0 := beaconSpec.seedCells
    let s1 := parsePlaintextCells beaconOther0Raw
    beaconSpec.period = 2 ∧
    s0 ≠ s1 ∧
    conwayNextGen (gridOfCells s0) = gridOfCells s1 ∧
    conwayNextGen (gridOfCells s1) = gridOfCells s0 ∧
    conwayIterate 2 (gridOfCells s0) = gridOfCells s0 := by
  have h1 : conwayNextGen (gridOfCells beaconSpec.seedCells) =
      gridOfCells (parsePlaintextCells beaconOther0Raw) :=
    conwayNextGen_eq_of_box (-1) (-1) 6 6 rfl rfl rfl
  have h2 : conwayNextGen (gridOfCells (parsePlaintextCells beaconOther0Raw)) =
      gridOfCells beaconSpec.seedCells :=
    conwayNextGen_eq_of_box (-1) (-1) 6 6 rfl rfl rfl
  refine ⟨rfl, by decide, h1, h2, ?_⟩
  simp [conwayIterate, h1, h2]

private def pulsarSeedMask : Array UInt32 :=
  #[0, 3640, 0, 8514, 8514, 8514, 3640, 0, 3640, 8514, 8514, 8514, 0, 3640, 0]

private def pulsarOther0Mask : Array UInt32 :=
  #[1040, 1040, 1584, 0, 29543, 5460, 1584, 0, 1584, 5460, 29543, 0, 1584, 1040, 1040]

private def pulsarOther1Mask : Array UInt32 :=
  #[0, 3096, 1584, 9554, 15214, 5460, 3640, 0, 3640, 5460, 15214, 9554, 1584, 3096, 0]

private def maskGet15 (m : Array UInt32) (c : Coord) : Bool :=
  if 0 ≤ c.1 ∧ c.1 < 15 ∧ 0 ≤ c.2 ∧ c.2 < 15 then
    match m[c.2.toNat]? with
    | some row => ((row >>> c.1.toNat.toUInt32) &&& 1) != 0
    | none => false
  else false

private def checkMaskEq15 (cells : List Coord) (m : Array UInt32) : Bool :=
  (List.range 15).all fun y =>
    (List.range 15).all fun x =>
      gridOfCells cells ((x : Int), (y : Int)) == maskGet15 m ((x : Int), (y : Int))

private theorem gridOfCells_eq_maskGet15 {cells : List Coord} {m : Array UInt32}
    (hb : allInBounds cells 0 14 0 14 = true)
    (heq : checkMaskEq15 cells m = true) :
    gridOfCells cells = maskGet15 m := by
  funext c
  by_cases hin : 0 ≤ c.1 ∧ c.1 < 15 ∧ 0 ≤ c.2 ∧ c.2 < 15
  · unfold checkMaskEq15 at heq
    rw [List.all_eq_true] at heq
    have hy : c.2.toNat ∈ List.range 15 := by rw [List.mem_range]; omega
    have hrow := heq c.2.toNat hy
    rw [List.all_eq_true] at hrow
    have hx : c.1.toNat ∈ List.range 15 := by rw [List.mem_range]; omega
    have hcell := hrow c.1.toNat hx
    have hcEq : ((c.1.toNat : Int), (c.2.toNat : Int)) = c := Prod.ext (by omega) (by omega)
    rw [hcEq, beq_iff_eq] at hcell
    exact hcell
  · have hout : c.1 < 0 ∨ 14 < c.1 ∨ c.2 < 0 ∨ 14 < c.2 := by omega
    rw [gridOfCells_false_outside hb hout]
    unfold maskGet15
    simp [hin]

private def checkNextGenBoxMask15 (ma mb : Array UInt32) : Bool :=
  (List.range 17).all fun dy =>
    (List.range 17).all fun dx =>
      let c : Coord := (-1 + (dx : Int), -1 + (dy : Int))
      conwayNextGen (maskGet15 ma) c == maskGet15 mb c

private theorem conwayNextGen_eq_of_mask15 {a b : List Coord} {ma mb : Array UInt32}
    (ha : allInBounds a 0 14 0 14 = true)
    (hb : allInBounds b 0 14 0 14 = true)
    (hga : gridOfCells a = maskGet15 ma)
    (hgb : gridOfCells b = maskGet15 mb)
    (hchk : checkNextGenBoxMask15 ma mb = true) :
    conwayNextGen (gridOfCells a) = gridOfCells b := by
  funext c
  by_cases hin : -1 ≤ c.1 ∧ c.1 < 16 ∧ -1 ≤ c.2 ∧ c.2 < 16
  · rw [hga, hgb]
    unfold checkNextGenBoxMask15 at hchk
    rw [List.all_eq_true] at hchk
    have hdy : (c.2 + 1).toNat ∈ List.range 17 := by rw [List.mem_range]; omega
    have hrow := hchk (c.2 + 1).toNat hdy
    rw [List.all_eq_true] at hrow
    have hdx : (c.1 + 1).toNat ∈ List.range 17 := by rw [List.mem_range]; omega
    have hcell := hrow (c.1 + 1).toNat hdx
    have hcEq : (-1 + ((c.1 + 1).toNat : Int), -1 + ((c.2 + 1).toNat : Int)) = c :=
      Prod.ext (by omega) (by omega)
    rw [hcEq, beq_iff_eq] at hcell
    exact hcell
  · have houtA : c.1 < 0 ∨ 14 < c.1 ∨ c.2 < 0 ∨ 14 < c.2 := by omega
    have hfarA : c.1 < 0 - 1 ∨ 14 + 1 < c.1 ∨ c.2 < 0 - 1 ∨ 14 + 1 < c.2 := by omega
    have h1 : gridOfCells a c = false := gridOfCells_false_outside ha houtA
    have h2 : gridOfCells b c = false := gridOfCells_false_outside hb houtA
    have hnc : neighborCount (gridOfCells a) c = 0 := neighborCount_zero_far_outside ha hfarA
    unfold conwayNextGen
    rw [h1, hnc, h2]
    rfl

private theorem pulsarSeed_mask : gridOfCells pulsarSeedCells = maskGet15 pulsarSeedMask :=
  gridOfCells_eq_maskGet15 (by decide +kernel) (by decide +kernel)

private theorem pulsarOther0_mask : gridOfCells pulsarOther0Cells = maskGet15 pulsarOther0Mask :=
  gridOfCells_eq_maskGet15 (by decide +kernel) (by decide +kernel)

private theorem pulsarOther1_mask : gridOfCells pulsarOther1Cells = maskGet15 pulsarOther1Mask :=
  gridOfCells_eq_maskGet15 (by decide +kernel) (by decide +kernel)

private theorem pulsarSeed_parse : parsePlaintextCells pulsarSeedRaw = pulsarSeedCells := by
  decide +kernel

private theorem pulsarOther0_parse : parsePlaintextCells pulsarOther0Raw = pulsarOther0Cells := by
  decide +kernel

private theorem pulsarOther1_parse : parsePlaintextCells pulsarOther1Raw = pulsarOther1Cells := by
  decide +kernel

private theorem pulsar_step_0_1 :
    conwayNextGen (gridOfCells pulsarSpec.seedCells) = gridOfCells pulsarOther0Cells :=
  conwayNextGen_eq_of_mask15 (by decide +kernel) (by decide +kernel)
    pulsarSeed_mask pulsarOther0_mask (by decide +kernel)

private theorem pulsar_step_1_2 :
    conwayNextGen (gridOfCells pulsarOther0Cells) = gridOfCells pulsarOther1Cells :=
  conwayNextGen_eq_of_mask15 (by decide +kernel) (by decide +kernel)
    pulsarOther0_mask pulsarOther1_mask (by decide +kernel)

private theorem pulsar_step_2_0 :
    conwayNextGen (gridOfCells pulsarOther1Cells) = gridOfCells pulsarSpec.seedCells :=
  conwayNextGen_eq_of_mask15 (by decide +kernel) (by decide +kernel)
    pulsarOther1_mask pulsarSeed_mask (by decide +kernel)

theorem pulsar_oscillates_period_three_Impl :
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
    conwayIterate 3 (gridOfCells s0) = gridOfCells s0 := by
  refine ⟨pulsarSeed_parse, pulsarOther0_parse, pulsarOther1_parse,
    rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    pulsar_step_0_1, pulsar_step_1_2, pulsar_step_2_0, ?_⟩
  simp [conwayIterate, pulsar_step_0_1, pulsar_step_1_2, pulsar_step_2_0]

theorem all_oscillators_period_and_distinct_Impl :
    allOscillators.length = 4 ∧
    (∀ spec ∈ allOscillators,
      spec.period ≥ 2 ∧
      spec.repeatingStates.length = spec.period ∧
      spec.repeatingStates.Nodup) := by
  decide +kernel

theorem all_oscillators_bounding_box_minimal_Impl :
    ∀ spec ∈ allOscillators,
      spec.boundingBox = unionBoundingBox spec.repeatingStates ∧
      spec.boundingBox.left < spec.boundingBox.right ∧
      spec.boundingBox.top < spec.boundingBox.bottom := by
  decide +kernel

theorem oscillator_generation_periodic_Impl (spec : OscillatorSpec) (gen : Nat) :
    spec.generationState (gen + spec.period) = spec.generationState gen := by
  unfold OscillatorSpec.generationState OscillatorSpec.repeatingStates OscillatorSpec.period
  simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte]
  simp only [Nat.add_mod_right]

theorem oscillator_kotlinListEntry_matches_generationState_Impl (spec : OscillatorSpec) (idx : Nat) :
    spec.kotlinListEntry idx = spec.generationState (idx + 1) := by
  unfold OscillatorSpec.kotlinListEntry OscillatorSpec.generationState
    OscillatorSpec.kotlinCycleStates OscillatorSpec.repeatingStates
  have hlen : (spec.otherStates ++ [spec.seedCells]).length = spec.otherStates.length + 1 := by
    simp
  have hne1 : (spec.otherStates ++ [spec.seedCells]).length ≠ 0 := by omega
  have hne2 : (spec.seedCells :: spec.otherStates).length ≠ 0 := by simp
  simp only [hne1, hne2, ↓reduceDIte]
  by_cases hlast : idx % (spec.otherStates.length + 1) = spec.otherStates.length
  · have hmod1 : (idx + 1) % (spec.otherStates.length + 1) = 0 := by
      rw [Nat.add_mod, hlast]
      cases h0 : spec.otherStates.length with
      | zero => simp
      | succ m =>
        have h1 : 1 % (m + 1 + 1) = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        exact Nat.mod_self (m + 1 + 1)
    simp only [List.length_cons, hlen, hlast, hmod1]
    simp [List.getElem_append_right]
  · have hlt : idx % (spec.otherStates.length + 1) < spec.otherStates.length := by
      have hpos : 0 < spec.otherStates.length + 1 := by omega
      have hml := Nat.mod_lt idx hpos
      omega
    have hmod1 : (idx + 1) % (spec.otherStates.length + 1) =
        idx % (spec.otherStates.length + 1) + 1 := by
      rw [Nat.add_mod]
      have h1 : 1 % (spec.otherStates.length + 1) = 1 := by
        cases h0 : spec.otherStates.length with
        | zero => omega
        | succ m => exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [List.length_cons, hlen, hmod1]
    rw [List.getElem_append_left hlt]
    rfl

-- =========================================================================
-- Still-Life Fixed-Point Proofs
-- =========================================================================

theorem still_lifes_are_fixed_points_Impl :
    ∀ spec ∈ allStillLifes,
      conwayNextGen (gridOfCells spec.seedCells) = gridOfCells spec.seedCells := by
  intro spec hmem
  simp only [allStillLifes, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact conwayNextGen_eq_of_box (-1) (-1) 3 3 rfl rfl rfl
  · exact conwayNextGen_eq_of_box (-1) (-1) 4 4 rfl rfl rfl
  · exact conwayNextGen_eq_of_box (-1) (-1) 5 5 rfl rfl rfl
  · exact conwayNextGen_eq_of_box (-1) (-1) 6 5 rfl rfl rfl
  · exact conwayNextGen_eq_of_box (-1) (-1) 6 6 rfl rfl rfl
  · exact conwayNextGen_eq_of_box (-1) (-1) 7 6 rfl rfl rfl
  · exact conwayNextGen_eq_of_box (-1) (-1) 8 7 rfl rfl rfl

-- =========================================================================
-- Spaceship Translation Proofs
-- =========================================================================

theorem glider_translates_period_four_Impl :
    let s0 := gliderSpec.seedCells
    let s1 := parsePlaintextCells gliderOther0Raw
    let s2 := parsePlaintextCells gliderOther1Raw
    let s3 := parsePlaintextCells gliderOther2Raw
    gliderSpec.period = 4 ∧
    conwayNextGen (gridOfCells s0) = gridOfCells s1 ∧
    conwayNextGen (gridOfCells s1) = gridOfCells s2 ∧
    conwayNextGen (gridOfCells s2) = gridOfCells s3 ∧
    conwayNextGen (gridOfCells s3) = translateGridFn 1 1 (gridOfCells s0) ∧
    conwayIterate 4 (gridOfCells s0) = translateGridFn 1 1 (gridOfCells s0) := by
  have h1 : conwayNextGen (gridOfCells gliderSpec.seedCells) =
      gridOfCells (parsePlaintextCells gliderOther0Raw) :=
    conwayNextGen_eq_of_box (-1) (-1) 6 6 rfl rfl rfl
  have h2 : conwayNextGen (gridOfCells (parsePlaintextCells gliderOther0Raw)) =
      gridOfCells (parsePlaintextCells gliderOther1Raw) :=
    conwayNextGen_eq_of_box (-1) (-1) 7 7 rfl rfl rfl
  have h3 : conwayNextGen (gridOfCells (parsePlaintextCells gliderOther1Raw)) =
      gridOfCells (parsePlaintextCells gliderOther2Raw) :=
    conwayNextGen_eq_of_box (-1) (-1) 7 7 rfl rfl rfl
  have h4' : conwayNextGen (gridOfCells (parsePlaintextCells gliderOther2Raw)) =
      gridOfCells (translateCells 1 1 gliderSpec.seedCells) :=
    conwayNextGen_eq_of_box (-1) (-1) 7 7 rfl rfl rfl
  have h4 : conwayNextGen (gridOfCells (parsePlaintextCells gliderOther2Raw)) =
      translateGridFn 1 1 (gridOfCells gliderSpec.seedCells) := by
    rw [h4', gridOfCells_translate]
  refine ⟨rfl, h1, h2, h3, h4, ?_⟩
  simp [conwayIterate, h1, h2, h3, h4]

theorem lightweightSpaceship_translates_period_four_Impl :
    let s0 := lightweightSpaceshipSpec.seedCells
    let s1 := parsePlaintextCells lwssOther0Raw
    let s2 := parsePlaintextCells lwssOther1Raw
    let s3 := parsePlaintextCells lwssOther2Raw
    lightweightSpaceshipSpec.period = 4 ∧
    conwayNextGen (gridOfCells s0) = gridOfCells s1 ∧
    conwayNextGen (gridOfCells s1) = gridOfCells s2 ∧
    conwayNextGen (gridOfCells s2) = gridOfCells s3 ∧
    conwayNextGen (gridOfCells s3) = translateGridFn (-2) 0 (gridOfCells s0) ∧
    conwayIterate 4 (gridOfCells s0) = translateGridFn (-2) 0 (gridOfCells s0) := by
  have h1 : conwayNextGen (gridOfCells lightweightSpaceshipSpec.seedCells) =
      gridOfCells (parsePlaintextCells lwssOther0Raw) :=
    conwayNextGen_eq_of_box (-1) (-1) 9 7 rfl rfl rfl
  have h2 : conwayNextGen (gridOfCells (parsePlaintextCells lwssOther0Raw)) =
      gridOfCells (parsePlaintextCells lwssOther1Raw) :=
    conwayNextGen_eq_of_box (-1) (-1) 9 7 rfl rfl rfl
  have h3 : conwayNextGen (gridOfCells (parsePlaintextCells lwssOther1Raw)) =
      gridOfCells (parsePlaintextCells lwssOther2Raw) :=
    conwayNextGen_eq_of_box (-1) (-1) 9 7 rfl rfl rfl
  have h4' : conwayNextGen (gridOfCells (parsePlaintextCells lwssOther2Raw)) =
      gridOfCells (translateCells (-2) 0 lightweightSpaceshipSpec.seedCells) :=
    conwayNextGen_eq_of_box (-1) (-1) 9 7 rfl rfl rfl
  have h4 : conwayNextGen (gridOfCells (parsePlaintextCells lwssOther2Raw)) =
      translateGridFn (-2) 0 (gridOfCells lightweightSpaceshipSpec.seedCells) := by
    rw [h4', gridOfCells_translate]
  refine ⟨rfl, h1, h2, h3, h4, ?_⟩
  simp [conwayIterate, h1, h2, h3, h4]

-- =========================================================================
-- Gosper Glider Gun Alignment & SealedEnum Bijection Proofs
-- =========================================================================

theorem gosperGliderGun_seed_matches_algorithm_model_Impl :
    parsePlaintextCells gosperGliderGunSeedRaw = gosperGliderGunCells := by
  decide +kernel

theorem oscillatorSealedEnum_bijection_Impl :
    allOscillatorIds.length = 4 ∧
    allOscillatorIds.Nodup ∧
    (∀ p : OscillatorPatternId,
      p ∈ allOscillatorIds ∧
      allOscillatorIds[p.ordinal]? = some p ∧
      OscillatorPatternId.fromName? p.sealedName = some p) := by
  refine ⟨rfl, by decide, ?_⟩
  intro p
  cases p <;> decide

theorem methuselahSealedEnum_bijection_Impl :
    allMethuselahIds.length = 3 ∧
    allMethuselahIds.Nodup ∧
    (∀ p : MethuselahPatternId,
      p ∈ allMethuselahIds ∧
      allMethuselahIds[p.ordinal]? = some p ∧
      MethuselahPatternId.fromName? p.sealedName = some p) := by
  refine ⟨rfl, by decide, ?_⟩
  intro p
  cases p <;> decide

theorem gameOfLifeTestPatternSealedEnum_bijection_Impl :
    allGameOfLifeTestPatternIds.length = 19 ∧
    allGameOfLifeTestPatternIds.Nodup ∧
    (∀ p : GameOfLifeTestPatternId,
      p ∈ allGameOfLifeTestPatternIds ∧
      allGameOfLifeTestPatternIds[p.ordinal]? = some p ∧
      GameOfLifeTestPatternId.fromName? p.sealedName = some p) := by
  refine ⟨rfl, by decide, ?_⟩
  intro p
  cases p <;> decide

end Patterns

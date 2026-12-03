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

import GeometryTheorems
import Jvm.Semantics
import theorems.SpiralRingModelTheorems

namespace Geometry

/-!
# Mutation proofs for `geometry`

The first two theorems show that the preconditions of the compiled refinement theorems (`InRange` and
`PathInRange`) hold for real calls, so those theorems are not vacuous. Each mutant after them is a plausible
buggy variant of the compiled ray march `rayMarchSegmentCoords`; for each one, we prove that it violates the
property the corresponding master theorem in `GeometryTheorems.lean` proves for the real march.
-/

/-- A horizontal segment ten cells long, marched as `cellIntersections` in `LineSegment.kt` marches it. -/
theorem inRange_sample :
    InRange ⟨0.5, 0.5⟩ ⟨10.5, 0.5⟩ 0.5 0.5 10.5 0.5 0 0 10 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold Point32.isFinite) <;> (try unfold inCoordBounds) <;> decide +kernel

/-- A two-segment polyline, marched segment by segment as `cellIntersections(points)` marches it. -/
theorem pathInRange_sample :
    PathInRange [⟨0.5, 0.5⟩, ⟨10.5, 0.5⟩, ⟨10.5, 5.25⟩]
      [⟨0.5, 0.5, 10.5, 0.5, 0, 0, 10, 0⟩, ⟨10.5, 0.5, 10.5, 5.25, 10, 0, 10, 5⟩] := by
  refine ⟨?_, ?_, trivial⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold Point32.isFinite) <;> (try unfold inCoordBounds) <;>
    decide +kernel

/-- Mutant 1: a march that returns only the two endpoint cells. -/
def mutantEndpointsMarch (_sx _sy _ex _ey : Float) (cx cy ex' ey' : Int32) : Array (Int32 × Int32) :=
  #[(cx, cy), (ex', ey')]

/-- Mutant 1 violates `rayMarchSegmentCoords_hausdorff_bound`: it skips the cells between the endpoints. -/
theorem mutantEndpointsMarch_violates_hausdorff_bound :
    ¬ ∀ (A B : Point32) (sx sy ex ey : Float) (cx cy ex' ey' : Int32), InRange A B sx sy ex ey cx cy ex' ey' →
      cellHausdorffDistanceLe (dedupCells (toCells (mutantEndpointsMarch sx sy ex ey cx cy ex' ey')))
        (cellIntersectionsSegment A.toPoint B.toPoint) 1 := by
  intro h
  have := (h _ _ _ _ _ _ _ _ _ _ inRange_sample).2 ⟨5, 0⟩ (by decide +kernel)
  revert this
  decide +kernel

/-- Mutant 2: a march that stops before the end cell (an off-by-one loop bound). -/
def mutantNoEndMarch (_sx _sy _ex _ey : Float) (cx cy _ex' _ey' : Int32) : Array (Int32 × Int32) :=
  #[(cx, cy)]

/-- Mutant 2 violates `rayMarchSegmentCoords_connected`: its cells cannot form a path to the end cell. -/
theorem mutantNoEndMarch_violates_connected :
    ¬ ∀ (A B : Point32) (sx sy ex ey : Float) (cx cy ex' ey' : Int32), InRange A B sx sy ex ey cx cy ex' ey' →
      ∃ path : List Cell, path.head? = some (floorPoint32 A) ∧ path.getLast? = some (floorPoint32 B) ∧
        CellPathConnected path ∧
        ∀ c, c ∈ path ↔ c ∈ toCells (mutantNoEndMarch sx sy ex ey cx cy ex' ey') := by
  intro h
  obtain ⟨path, _, hlast, _, hmem⟩ := h _ _ _ _ _ _ _ _ _ _ inRange_sample
  have hend : floorPoint32 ⟨10.5, 0.5⟩ ∈ path := List.mem_of_getLast? hlast
  have := (hmem _).mp hend
  revert this
  decide +kernel

/-!
## Non-vacuity and Int32 overflow boundary witnesses for `toRingOffsetModel`

These witnesses validate the tightened `r ≤ 5792` bound in `SpiralRingModelTheorems.lean`:
- `toRingOffsetModel_hshell_nonvacuous_witness` proves that the `hshell` precondition of
  `toRingOffsetModel_eq_math_and_roundtrip` holds AND `toRingOffsetModel` round-trips through
  `toRingIndexModel` for representative shells `r = 1` (`idx = 1`), `r = 10` (`idx = 361`), and
  the maximum valid shell `r = 5792` (`idx = 134165889`).
- `toRingOffsetModel_shell5793_int32_overflow` proves that at shell `r = 5793`, the radicand
  `16 - 16 * (1 - idx)` in `OffsetExtensions.kt:89` overflows signed `Int32` to `-2147483648` at
  `idx = 2^27 = 134217728` (and `-2147483632`, with `16 * (1 - idx) = -2147483648`, at
  `idx = 2^27 + 1 = 134217729`), making the square root `NaN` so `toRingOffsetModel` returns `none`
  and `hshell` is unsatisfiable.
-/

private theorem natSqrt_ring_of_bounds {n r : Nat}
    (hr : 1 ≤ r)
    (hlo : (2 * r - 1) * (2 * r - 1) ≤ n)
    (hhi : n < (2 * r + 1) * (2 * r + 1)) :
    (Nat.sqrt n + 1) / 2 = r := by
  have h1 : 2 * r - 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr hlo
  have h2 : Nat.sqrt n < 2 * r + 1 := Nat.sqrt_lt.mpr hhi
  omega

private theorem toRingOffset_witness_step
    (idx r : Int32) (rNat : Nat)
    (hidx_nn : 0 ≤ idx.toInt)
    (hrNat : (Nat.sqrt idx.toInt.toNat + 1) / 2 = rNat)
    (hrNat_le : rNat ≤ 5792)
    (hr_eq : r.toInt = (rNat : Int))
    (hpre :
      ((((-4 : Int32).toFloat) + Float.sqrt (((16 : Int32) - (16 : Int32) * ((1 : Int32) - idx)).toFloat)) /
        ((8 : Int32).toFloat)) = (r - 1).toFloat)
    (hd2i : (Jvm.floatToI32 (r - 1).toFloat).toInt32 = r - 1)
    (hfloorInt : ∀ k : Int32, 0 ≤ k.toInt → k.toInt ≤ 5792 → Float.floor k.toFloat = k.toFloat)
    (hrsub_lo : 0 ≤ (r - 1).toInt) (hrsub_hi : (r - 1).toInt ≤ 5792) :
    let d2i : Float → Int32 := fun d => (Jvm.floatToI32 d).toInt32
    (idx ≠ 0 →
      let rN := (Nat.sqrt idx.toInt.toNat + 1) / 2
      rN ≤ 5792 ∧ (d2i (KotlinModel.toRingOffsetRingD idx) + 1).toInt = (rN : Int)) ∧
    (∃ packed : UInt64,
      KotlinModel.toRingOffsetModel d2i idx = some packed ∧
      KotlinModel.toRingIndexModel (KotlinModel.offsetX packed) (KotlinModel.offsetY packed) = some idx) := by
  intro d2i
  have hringD : KotlinModel.toRingOffsetRingD idx = (r - 1).toFloat := by
    unfold KotlinModel.toRingOffsetRingD
    dsimp only
    rw [hpre, hfloorInt (r - 1) hrsub_lo hrsub_hi]
  have hd2i_ring : d2i (KotlinModel.toRingOffsetRingD idx) + 1 = r := by
    change (Jvm.floatToI32 (KotlinModel.toRingOffsetRingD idx)).toInt32 + 1 = r
    rw [hringD, hd2i]
    exact Int32.sub_add_cancel r 1
  have hshell : idx ≠ 0 →
      let rN := (Nat.sqrt idx.toInt.toNat + 1) / 2
      rN ≤ 5792 ∧ (d2i (KotlinModel.toRingOffsetRingD idx) + 1).toInt = (rN : Int) := by
    intro _
    dsimp only
    rw [hrNat, hd2i_ring, hr_eq]
    exact ⟨hrNat_le, rfl⟩
  rcases KotlinModel.toRingOffsetModel_eq_math_and_roundtrip d2i idx hidx_nn hshell with
    ⟨packed, hmod, _, _, hrt⟩
  exact ⟨hshell, packed, hmod, hrt⟩

/-- Non-vacuity witness for `toRingOffsetModel_eq_math_and_roundtrip` on shells `r = 1`, `r = 10`,
and `r = 5792` under the JVM `Jvm.floatToI32` conversion (assuming only IEEE-754 `Math.floor`
fixes small non-negative integers). -/
theorem toRingOffsetModel_hshell_nonvacuous_witness
    (hfloorInt : ∀ k : Int32, 0 ≤ k.toInt → k.toInt ≤ 5792 → Float.floor k.toFloat = k.toFloat) :
    let d2i : Float → Int32 := fun d => (Jvm.floatToI32 d).toInt32
    ((∀ idx r : Int32, (idx, r) ∈ [(1, 1), (361, 10), (134165889, 5792)] →
      (idx ≠ 0 →
        let rN := (Nat.sqrt idx.toInt.toNat + 1) / 2
        rN ≤ 5792 ∧ (d2i (KotlinModel.toRingOffsetRingD idx) + 1).toInt = (rN : Int)) ∧
      (∃ packed : UInt64,
        KotlinModel.toRingOffsetModel d2i idx = some packed ∧
        KotlinModel.toRingIndexModel (KotlinModel.offsetX packed) (KotlinModel.offsetY packed) = some idx))) := by
  intro d2i idx r hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact toRingOffset_witness_step 1 1 1 (by decide)
      (natSqrt_ring_of_bounds (by decide) (by decide) (by decide)) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hfloorInt (by decide) (by decide)
  · exact toRingOffset_witness_step 361 10 10 (by decide)
      (natSqrt_ring_of_bounds (by decide) (by decide) (by decide)) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hfloorInt (by decide) (by decide)
  · exact toRingOffset_witness_step 134165889 5792 5792 (by decide)
      (natSqrt_ring_of_bounds (by decide) (by decide) (by decide)) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hfloorInt (by decide) (by decide)

private theorem toRingOffset_nan_returns_none
    (idx : Int32) (hidx_ne0 : (idx == 0) = false) (hidx_ge9 : ¬ (idx < (9 : Int32)))
    (hpreNaN :
      ((((-4 : Int32).toFloat) + Float.sqrt (((16 : Int32) - (16 : Int32) * ((1 : Int32) - idx)).toFloat)) /
        ((8 : Int32).toFloat)).isNaN = true)
    (hfloorNaN : ∀ x : Float, x.isNaN = true → (Float.floor x).isNaN = true) :
    let d2i : Float → Int32 := fun d => (Jvm.floatToI32 d).toInt32
    KotlinModel.toRingOffsetModel d2i idx = none ∧
    (d2i (KotlinModel.toRingOffsetRingD idx) + 1).toInt = 1 := by
  intro d2i
  have hringNaN : (KotlinModel.toRingOffsetRingD idx).isNaN = true := hfloorNaN _ hpreNaN
  have hd2i0 : d2i (KotlinModel.toRingOffsetRingD idx) = 0 := by
    change (Jvm.floatToI32 (KotlinModel.toRingOffsetRingD idx)).toInt32 = 0
    unfold Jvm.floatToI32
    rw [hringNaN]
    rfl
  refine ⟨?_, ?_⟩
  · unfold KotlinModel.toRingOffsetModel
    rw [ite_eq_right (fun h => by simp [hidx_ne0] at h), hd2i0]
    have hge3 : ¬ (idx < (3 : Int32)) := fun h => hidx_ge9 (Int32.lt_trans h (by decide))
    have hge5 : ¬ (idx < (5 : Int32)) := fun h => hidx_ge9 (Int32.lt_trans h (by decide))
    have hge7 : ¬ (idx < (7 : Int32)) := fun h => hidx_ge9 (Int32.lt_trans h (by decide))
    change (if ((9 : Int32) == (9 : Int32)) = true then
        if idx < (3 : Int32) then some (KotlinModel.packOffset (-1 + idx - 1) (-1))
        else if idx < (5 : Int32) then some (KotlinModel.packOffset 1 (-1 + idx - 3))
        else if idx < (7 : Int32) then some (KotlinModel.packOffset (1 - idx + 5) 1)
        else if idx < (9 : Int32) then some (KotlinModel.packOffset (-1) (1 - idx + 7))
        else none
      else none) = none
    simp [hge3, hge5, hge7, hidx_ge9]
  · rw [hd2i0]
    decide

/-- Shell `r = 5793` overflow boundary witness: in `OffsetExtensions.kt:89`, `16 - 16 * (1 - idx)`
overflows signed `Int32` to `-2147483648` at `idx = 2^27 = 134217728` (and at `idx = 2^27 + 1 = 134217729`,
`16 * (1 - idx) = -2147483648` and `16 - 16 * (1 - idx) = -2147483632`). In both cases the square root is
`NaN`, so under IEEE-754 `NaN`-propagating `Float.floor`, `d2i` yields `0` (`ring = 1`), `hshell` fails,
and `toRingOffsetModel` returns `none` (trapping at `check(this < ringMax)`). -/
theorem toRingOffsetModel_shell5793_int32_overflow
    (hfloorNaN : ∀ x : Float, x.isNaN = true → (Float.floor x).isNaN = true) :
    let d2i : Float → Int32 := fun d => (Jvm.floatToI32 d).toInt32
    ((Nat.sqrt (134217728 : Int32).toInt.toNat + 1) / 2 = 5793 ∧
      (16 : Int32) - (16 : Int32) * ((1 : Int32) - (134217728 : Int32)) = (-2147483648 : Int32) ∧
      KotlinModel.toRingOffsetModel d2i 134217728 = none ∧
      (d2i (KotlinModel.toRingOffsetRingD 134217728) + 1).toInt ≠ 5793) ∧
    ((Nat.sqrt (134217729 : Int32).toInt.toNat + 1) / 2 = 5793 ∧
      (16 : Int32) * ((1 : Int32) - (134217729 : Int32)) = (-2147483648 : Int32) ∧
      (16 : Int32) - (16 : Int32) * ((1 : Int32) - (134217729 : Int32)) = (-2147483632 : Int32) ∧
      KotlinModel.toRingOffsetModel d2i 134217729 = none ∧
      (d2i (KotlinModel.toRingOffsetRingD 134217729) + 1).toInt ≠ 5793) := by
  intro d2i
  have h128 := toRingOffset_nan_returns_none 134217728 (by decide) (by decide) (by decide +kernel) hfloorNaN
  have h129 := toRingOffset_nan_returns_none 134217729 (by decide) (by decide) (by decide +kernel) hfloorNaN
  refine ⟨⟨natSqrt_ring_of_bounds (by decide) (by decide) (by decide), by decide, h128.1, by rw [h128.2]; decide⟩,
    ⟨natSqrt_ring_of_bounds (by decide) (by decide) (by decide), by decide, by decide, h129.1,
      by rw [h129.2]; decide⟩⟩

end Geometry

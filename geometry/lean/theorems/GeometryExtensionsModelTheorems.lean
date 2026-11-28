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

import proofs.GeometryExtensionsModelProofs

namespace Geometry.KotlinModel

/-- Signed Chebyshev distance equals `max |x| |y|` when `x, y ≠ Int32.minValue`. -/
theorem chebyshevDistanceModel_eq_natMax (p : UInt64)
    (hx : offsetX p ≠ Int32.minValue) (hy : offsetY p ≠ Int32.minValue) :
    (chebyshevDistanceModel p).toInt32.toInt =
      max (offsetX p).toInt.natAbs (offsetY p).toInt.natAbs ∧
    (chebyshevDistanceModel p).toBitVec.slt 0#32 = false :=
  chebyshevDistanceModel_eq_natMax_Impl p hx hy

/-- Signed Manhattan distance equals `|x| + |y|` when `|x| + |y| < 2^31`. -/
theorem manhattanDistanceModel_eq_natAdd (p : UInt64)
    (hx : offsetX p ≠ Int32.minValue) (hy : offsetY p ≠ Int32.minValue)
    (hsum : (offsetX p).toInt.natAbs + (offsetY p).toInt.natAbs < 2 ^ 31) :
    (manhattanDistanceModel p).toInt32.toInt =
      ((offsetX p).toInt.natAbs + (offsetY p).toInt.natAbs : Nat) ∧
    (manhattanDistanceModel p).toBitVec.slt 0#32 = false :=
  manhattanDistanceModel_eq_natAdd_Impl p hx hy hsum

/-- `chebyshevDistanceModel` symmetry under negation `-(x, y)`. -/
theorem chebyshevDistanceModel_neg (x y : Int32) :
    chebyshevDistanceModel (packOffset (-x) (-y)) = chebyshevDistanceModel (packOffset x y) :=
  chebyshevDistanceModel_neg_Impl x y

/-- `manhattanDistanceModel` symmetry under negation `-(x, y)`. -/
theorem manhattanDistanceModel_neg (x y : Int32) :
    manhattanDistanceModel (packOffset (-x) (-y)) = manhattanDistanceModel (packOffset x y) :=
  manhattanDistanceModel_neg_Impl x y

/-- `chebyshevDistanceModel` axis symmetry `(x, y) ↔ (y, x)`. -/
theorem chebyshevDistanceModel_swap (x y : Int32) :
    chebyshevDistanceModel (packOffset x y) = chebyshevDistanceModel (packOffset y x) :=
  chebyshevDistanceModel_swap_Impl x y

/-- `manhattanDistanceModel` axis symmetry `(x, y) ↔ (y, x)`. -/
theorem manhattanDistanceModel_swap (x y : Int32) :
    manhattanDistanceModel (packOffset x y) = manhattanDistanceModel (packOffset y x) :=
  manhattanDistanceModel_swap_Impl x y

/-- Zero-distance characterization (`L∞(p) = 0 ↔ p = 0`) when coordinates are not `Int32.minValue`. -/
theorem chebyshevDistanceModel_eq_zero_iff (p : UInt64)
    (hx : offsetX p ≠ Int32.minValue) (hy : offsetY p ≠ Int32.minValue) :
    chebyshevDistanceModel p = 0 ↔ p = 0 :=
  chebyshevDistanceModel_eq_zero_iff_Impl p hx hy

/-- Norm equivalence `L∞ ≤ L1 ≤ 2 · L∞` on 2D grid offsets within non-overflowing signed `Int32` range. -/
theorem norm_equivalence (p : UInt64)
    (hx : offsetX p ≠ Int32.minValue) (hy : offsetY p ≠ Int32.minValue)
    (hsum : (offsetX p).toInt.natAbs + (offsetY p).toInt.natAbs < 2 ^ 31) :
    (chebyshevDistanceModel p).toInt32.toInt ≤ (manhattanDistanceModel p).toInt32.toInt ∧
    (manhattanDistanceModel p).toInt32.toInt ≤ 2 * (chebyshevDistanceModel p).toInt32.toInt :=
  norm_equivalence_Impl p hx hy hsum

/-- Triangle inequality for `manhattanDistanceModel` in the non-overflowing quarter-range. -/
theorem manhattanDistanceModel_triangle (a b : UInt64)
    (hax : -((2 ^ 28 : Int)) ≤ (offsetX a).toInt ∧ (offsetX a).toInt ≤ 2 ^ 28)
    (hay : -((2 ^ 28 : Int)) ≤ (offsetY a).toInt ∧ (offsetY a).toInt ≤ 2 ^ 28)
    (hbx : -((2 ^ 28 : Int)) ≤ (offsetX b).toInt ∧ (offsetX b).toInt ≤ 2 ^ 28)
    (hby : -((2 ^ 28 : Int)) ≤ (offsetY b).toInt ∧ (offsetY b).toInt ≤ 2 ^ 28) :
    (manhattanDistanceModel (addPackedOffset a b)).toInt32.toInt ≤
      (manhattanDistanceModel a).toInt32.toInt + (manhattanDistanceModel b).toInt32.toInt :=
  manhattanDistanceModel_triangle_Impl a b hax hay hbx hby

/-- Every neighbor produced by `getMooreNeighborsModel o` lies at Chebyshev distance `1` from `o`. -/
theorem getMooreNeighborsModel_chebyshev_one (o : UInt64) :
    ∀ n ∈ getMooreNeighborsModel o, chebyshevDistanceModel (subPackedOffset n o) = 1 :=
  getMooreNeighborsModel_chebyshev_one_Impl o

/-- Every neighbor produced by `getVonNeumannNeighborsModel o` lies at Manhattan distance `1` from `o`. -/
theorem getVonNeumannNeighborsModel_manhattan_one (o : UInt64) :
    ∀ n ∈ getVonNeumannNeighborsModel o, manhattanDistanceModel (subPackedOffset n o) = 1 :=
  getVonNeumannNeighborsModel_manhattan_one_Impl o

/-- Moore neighborhoods contain 8 distinct cells (`Nodup` and `length = 8`). -/
theorem getMooreNeighborsModel_length_and_nodup (o : UInt64) :
    (getMooreNeighborsModel o).length = 8 ∧ (getMooreNeighborsModel o).Nodup :=
  getMooreNeighborsModel_length_and_nodup_Impl o

/-- Von Neumann neighborhoods contain 4 distinct cells (`Nodup` and `length = 4`). -/
theorem getVonNeumannNeighborsModel_length_and_nodup (o : UInt64) :
    (getVonNeumannNeighborsModel o).length = 4 ∧ (getVonNeumannNeighborsModel o).Nodup :=
  getVonNeumannNeighborsModel_length_and_nodup_Impl o

/-- Every Von Neumann neighbor is also a Moore neighbor. -/
theorem getVonNeumannNeighborsModel_subset_moore (o : UInt64) :
    ∀ n ∈ getVonNeumannNeighborsModel o, n ∈ getMooreNeighborsModel o :=
  getVonNeumannNeighborsModel_subset_moore_Impl o

/-- `floorModel` unpacks on `x` to the floored `offsetFloatX` coordinate converted to `Int32`. -/
theorem offsetX_floorModel (packed : UInt64) :
    offsetX (floorModel packed) =
      float32ToInt32Model (offsetFloatX packed).toFloat.floor.toFloat32 :=
  offsetX_floorModel_Impl packed

/-- `floorModel` unpacks on `y` to the floored `offsetFloatY` coordinate converted to `Int32`. -/
theorem offsetY_floorModel (packed : UInt64) :
    offsetY (floorModel packed) =
      float32ToInt32Model (offsetFloatY packed).toFloat.floor.toFloat32 :=
  offsetY_floorModel_Impl packed

/-- `signumFloat32` always returns `NaN`, a zero (`±0.0`), `-1.0`, or `1.0`. -/
theorem signumFloat32_range (x : Float32) :
    (signumFloat32 x).isNaN = true ∨
    (signumFloat32 x == 0.0) = true ∨
    signumFloat32 x = (-1.0 : Float32) ∨
    signumFloat32 x = (1.0 : Float32) :=
  signumFloat32_range_Impl x

/-- `sideOfLineModel` always returns `NaN`, a zero (`±0.0`), `-1.0`, or `1.0`. -/
theorem sideOfLineModel_range (point startPt endPt : UInt64) :
    (sideOfLineModel point startPt endPt).isNaN = true ∨
    (sideOfLineModel point startPt endPt == 0.0) = true ∨
    sideOfLineModel point startPt endPt = (-1.0 : Float32) ∨
    sideOfLineModel point startPt endPt = (1.0 : Float32) :=
  sideOfLineModel_range_Impl point startPt endPt

end Geometry.KotlinModel

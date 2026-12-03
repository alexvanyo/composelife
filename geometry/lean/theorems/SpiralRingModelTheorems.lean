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

import proofs.SpiralRingModelProofs

namespace Geometry.KotlinModel

/-- Origin maps to ring index `0`. -/
theorem toRingIndex_origin : toRingIndexModel 0 0 = some 0 :=
  toRingIndex_origin_Impl

/-- No `check` assertions fail and Chebyshev shell bounds `(2r-1)^2 ≤ idx < (2r+1)^2` hold on `|x|,|y| ≤ 23169`. -/
theorem toRingIndex_noCheckFail_and_shellBounds
    (x y : Int32) (hx : x.toInt.natAbs ≤ 23169) (hy : y.toInt.natAbs ≤ 23169) :
    ∃ idx : Int32,
      toRingIndexModel x y = some idx ∧
      idx.toInt = toRingIndexMath x.toInt y.toInt ∧
      (x = 0 ∧ y = 0 → idx = 0) ∧
      (let r : Int := max x.toInt.natAbs y.toInt.natAbs
       1 ≤ r →
       (2 * (r - 1) + 1) * (2 * (r - 1) + 1) ≤ idx.toInt ∧
       idx.toInt < (2 * r + 1) * (2 * r + 1)) :=
  toRingIndex_noCheckFail_and_shellBounds_Impl x y hx hy

/-- Global injectivity of 2D spiral enumeration on `|x|,|y| ≤ 23169`. -/
theorem toRingIndex_injective
    (x1 y1 x2 y2 : Int32) (idx : Int32)
    (hx1 : x1.toInt.natAbs ≤ 23169) (hy1 : y1.toInt.natAbs ≤ 23169)
    (hx2 : x2.toInt.natAbs ≤ 23169) (hy2 : y2.toInt.natAbs ≤ 23169)
    (h1 : toRingIndexModel x1 y1 = some idx)
    (h2 : toRingIndexModel x2 y2 = some idx) :
    x1 = x2 ∧ y1 = y2 :=
  toRingIndex_injective_Impl x1 y1 x2 y2 idx hx1 hy1 hx2 hy2 h1 h2

/-- Pure mathematical left-inverse: `toRingOffsetMath (toRingIndexMath x y) = (x, y)` for all `(x, y)`. -/
theorem toRingOffsetMath_toRingIndexMath (x y : Int) :
    toRingOffsetMath (toRingIndexMath x y) = (x, y) :=
  toRingOffsetMath_toRingIndexMath_Impl x y

/-- Pure mathematical right-inverse: `toRingIndexMath` inverts `toRingOffsetMath` on all `n ≥ 0`. -/
theorem toRingIndexMath_toRingOffsetMath (n : Int) (hn : 0 ≤ n) :
    let p := toRingOffsetMath n
    toRingIndexMath p.1 p.2 = n :=
  toRingIndexMath_toRingOffsetMath_Impl n hn

/-- 32-bit model roundtrip: `toRingOffsetModel` succeeds, agrees with `toRingOffsetMath`, and inverts into
`toRingIndexModel` for all non-negative indices whose shell `r ≤ 5792` is recovered by `d2i`.
(Shells `r ≥ 5793` exceed the signed `Int32` radicand range of `16 - 16 * (1 - idx)` in
`OffsetExtensions.kt:89`, which overflows at `idx = 2^27 = 134217728` and `idx = 2^27 + 1 = 134217729`.) -/
theorem toRingOffsetModel_eq_math_and_roundtrip
    (d2i : Float → Int32) (idx : Int32) (hnn : 0 ≤ idx.toInt)
    (hshell : idx ≠ 0 →
      let rNat := (Nat.sqrt idx.toInt.toNat + 1) / 2
      rNat ≤ 5792 ∧ (d2i (toRingOffsetRingD idx) + 1).toInt = (rNat : Int)) :
    ∃ packed : UInt64,
      toRingOffsetModel d2i idx = some packed ∧
      (offsetX packed).toInt = (toRingOffsetMath idx.toInt).1 ∧
      (offsetY packed).toInt = (toRingOffsetMath idx.toInt).2 ∧
      toRingIndexModel (offsetX packed) (offsetY packed) = some idx :=
  toRingOffsetModel_eq_math_and_roundtrip_Impl d2i idx hnn hshell

/-- 32-bit model left-inverse: `toRingOffsetModel` inverts `toRingIndexModel` on `|x|, |y| ≤ 5792`
whenever `d2i` recovers the Chebyshev shell `max(|x|, |y|)`.
(Tightened from `23169` to `5792` because `16 - 16 * (1 - idx)` in `OffsetExtensions.kt:89` overflows
signed `Int32` starting at `idx = 2^27` / `idx = 2^27 + 1` in shell `r = 5793`.) -/
theorem toRingOffsetModel_toRingIndexModel
    (d2i : Float → Int32) (x y idx : Int32)
    (hx : x.toInt.natAbs ≤ 5792) (hy : y.toInt.natAbs ≤ 5792)
    (hidx : toRingIndexModel x y = some idx)
    (hshell : ¬ (x = 0 ∧ y = 0) →
      d2i (toRingOffsetRingD idx) + 1 =
        (maxI32UInt (absI32UInt x.toUInt32) (absI32UInt y.toUInt32)).toInt32) :
    toRingOffsetModel d2i idx = some (packOffset x y) :=
  toRingOffsetModel_toRingIndexModel_Impl d2i x y idx hx hy hidx hshell

end Geometry.KotlinModel

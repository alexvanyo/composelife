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

import theorems.ExternalDepsModelTheorems

namespace ExternalDeps.Mutations

open ExternalDeps.Model

/-- Mutant packing that forgets the 32-bit shift fails `packIntPair_unpack_roundtrip`. -/
def mutantPackIntPair (hi lo : UInt32) : UInt64 :=
  hi.toUInt64 ||| lo.toUInt64

theorem mutantPackIntPair_fails :
    ¬ (∀ hi lo, unpackHighI32 (mutantPackIntPair hi lo) = hi) := by
  intro h
  have h1 := h 1 0
  revert h1
  decide +kernel

/-- Mutant `IntOffset` negation that leaves the lower lane unnegated fails involution/cancel. -/
def mutantIntOffsetUnaryMinus (a : UInt64) : UInt64 :=
  packIntPair (0 - unpackHighI32 a) (unpackLowI32 a)

theorem mutantIntOffsetUnaryMinus_differs :
    mutantIntOffsetUnaryMinus (packIntPair 1 2) ≠ intOffsetUnaryMinus (packIntPair 1 2) := by
  decide +kernel

end ExternalDeps.Mutations

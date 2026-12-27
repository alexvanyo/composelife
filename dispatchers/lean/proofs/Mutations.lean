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

import models.DispatchersModel

namespace Dispatchers.Mutations
open Dispatchers.Model

/-- Non-vacuity witness: `DefaultComposeLifeDispatchers` exposes all 6 standard contexts and
distinct limited-parallelism IO dispatchers. -/
theorem dispatchers_config_nonvacuous :
    defaultDispatchersConfig.defaultCtx = .default ∧
    defaultDispatchersConfig.mainCtx = .main ∧
    defaultDispatchersConfig.mainImmediateCtx = .mainImmediate ∧
    defaultDispatchersConfig.unconfinedCtx = .unconfined ∧
    defaultDispatchersConfig.ioCtx = .io ∧
    defaultDispatchersConfig.cellTickerCtx = .empty ∧
    defaultIoWithLimitedParallelism 1 ≠ defaultIoWithLimitedParallelism 4 := by
  decide +kernel

/-- Mutant 1: aliasing `MainImmediate` to `Main` violates `DefaultDispatchersSpec` and
`DispatchersPairwiseDistinct`. -/
def mutantAliasMainImmediate : DispatchersConfig :=
  { defaultDispatchersConfig with mainImmediateCtx := .main }

theorem mutantAliasMainImmediate_violates_spec :
    ¬ DefaultDispatchersSpec mutantAliasMainImmediate ∧
    ¬ DispatchersPairwiseDistinct mutantAliasMainImmediate := by
  constructor
  · intro h
    have hmi := h.2.2.1
    cases hmi
  · intro h
    exact h.2.2.2.2.2.1 rfl

/-- Mutant 2: ignoring `parallelism` in `IOWithLimitedParallelism` violates injectivity. -/
def mutantIgnoreParallelism (_p : UInt32) : DispatcherContext := .ioLimited 1

theorem mutantIgnoreParallelism_violates_injective :
    mutantIgnoreParallelism 1 = mutantIgnoreParallelism 4 ∧ (1 : UInt32) ≠ 4 := by
  decide +kernel

/-- Mutant 3: returning `Dispatchers.Default` for `IO` violates `DefaultDispatchersSpec`. -/
def mutantIoIsDefault : DispatchersConfig :=
  { defaultDispatchersConfig with ioCtx := .default }

theorem mutantIoIsDefault_violates_spec :
    ¬ DefaultDispatchersSpec mutantIoIsDefault := by
  intro h
  have hio := h.2.2.2.2.1
  cases hio

end Dispatchers.Mutations

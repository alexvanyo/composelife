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

import models.RandomModel

namespace Random.Mutations
open Random.Model

/-- Non-vacuity witness: full static initialization and factory invocation yields `Random.Default`. -/
theorem random_binding_lifecycle_nonvacuous :
    let s1 := initCompanion {}
    let s2 := initBindings s1
    let s3 := initFactory s2
    s1.companionInitialized = true ∧
    s2.bindingsInitialized = true ∧
    s3.factoryInitialized = true ∧
    isDefaultRandom factoryInvoke = true := by
  decide +kernel

/-- Mutant 1: providing a fixed seeded `Random` instead of `Random.Default` violates
`providesRandom_is_default`. -/
def mutantProvidesSeededRandom : RandomSource := .seeded 42

theorem mutantProvidesSeededRandom_violates_default :
    mutantProvidesSeededRandom ≠ .defaultRandom ∧
    isDefaultRandom mutantProvidesSeededRandom = false := by
  decide +kernel

/-- Mutant 2: marking `RandomBindings.Companion` initialized before `RandomBindings$Companion.<clinit>`
violates `RandomBindingInvariant`. -/
def mutantInitBindingsUnchecked (s : RandomBindingState) : RandomBindingState :=
  { s with bindingsInitialized := true }

theorem mutantInitBindingsUnchecked_violates_invariant :
    ¬ RandomBindingInvariant (mutantInitBindingsUnchecked {}) := by
  intro h
  have hc := h.2 rfl
  cases hc

end Random.Mutations

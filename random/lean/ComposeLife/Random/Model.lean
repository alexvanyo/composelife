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

namespace Random.Model

/-- Domain model of a `kotlin.random.Random` implementation provided via DI. -/
inductive RandomSource where
  | defaultRandom
  | seeded (seed : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Whether a `RandomSource` is the production `Random.Default` singleton. -/
def isDefaultRandom : RandomSource → Bool
  | .defaultRandom => true
  | .seeded _ => false

/-- Abstract initialization and binding state of `RandomBindings` and its Metro factory. -/
structure RandomBindingState where
  companionInitialized : Bool := false
  bindingsInitialized : Bool := false
  factoryInitialized : Bool := false
  providedRandom : RandomSource := .defaultRandom
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `RandomBindings.Companion.providesRandom()`. -/
def providesRandom : RandomSource := .defaultRandom

/-- Pure model of `ProvidesRandomMetroFactory.providesRandom()`. -/
def factoryProvidesRandom : RandomSource := providesRandom

/-- Pure model of `ProvidesRandomMetroFactory.invoke()`. -/
def factoryInvoke : RandomSource := factoryProvidesRandom

/-- Model of `RandomBindings$Companion.<clinit>()`. -/
def initCompanion (s : RandomBindingState) : RandomBindingState :=
  { s with companionInitialized := true }

/-- Model of `RandomBindings.<clinit>()`, which copies `Companion.$$INSTANCE` into `RandomBindings.Companion`. -/
def initBindings (s : RandomBindingState) : RandomBindingState :=
  if s.companionInitialized then
    { s with bindingsInitialized := true }
  else
    s

/-- Model of `ProvidesRandomMetroFactory.<clinit>()`. -/
def initFactory (s : RandomBindingState) : RandomBindingState :=
  { s with factoryInitialized := true }

/-- Full static initialization sequence for `:random` DI bindings. -/
def initAll : RandomBindingState :=
  initFactory (initBindings (initCompanion {}))

/-- Core safety invariant for `:random` DI bindings:
1. The bound random source is always `Random.Default`.
2. `RandomBindings.Companion` is never initialized without `RandomBindings$Companion.$$INSTANCE`. -/
def RandomBindingInvariant (s : RandomBindingState) : Prop :=
  s.providedRandom = .defaultRandom ∧
  (s.bindingsInitialized = true → s.companionInitialized = true)

end Random.Model

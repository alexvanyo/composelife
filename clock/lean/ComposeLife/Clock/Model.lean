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

namespace Clock.Model

/-- Domain model of a `kotlin.time.Clock` implementation provided via DI. -/
inductive ClockSource where
  | system
  | custom (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Whether a `ClockSource` is the production `Clock.System` singleton. -/
def isSystemClock : ClockSource → Bool
  | .system => true
  | .custom _ => false

/-- Abstract initialization and binding state of `ClockBindings` and its Metro factory. -/
structure ClockBindingState where
  companionInitialized : Bool := false
  bindingsInitialized : Bool := false
  factoryInitialized : Bool := false
  providedClock : ClockSource := .system
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `ClockBindings.Companion.providesClock()`. -/
def providesClock : ClockSource := .system

/-- Pure model of `ProvidesClockMetroFactory.providesClock()`. -/
def factoryProvidesClock : ClockSource := providesClock

/-- Pure model of `ProvidesClockMetroFactory.invoke()`. -/
def factoryInvoke : ClockSource := factoryProvidesClock

/-- Model of `ClockBindings$Companion.<clinit>()`. -/
def initCompanion (s : ClockBindingState) : ClockBindingState :=
  { s with companionInitialized := true }

/-- Model of `ClockBindings.<clinit>()`, which copies `Companion.$$INSTANCE` into `ClockBindings.Companion`. -/
def initBindings (s : ClockBindingState) : ClockBindingState :=
  if s.companionInitialized then
    { s with bindingsInitialized := true }
  else
    s

/-- Model of `ProvidesClockMetroFactory.<clinit>()`. -/
def initFactory (s : ClockBindingState) : ClockBindingState :=
  { s with factoryInitialized := true }

/-- Full static initialization sequence for `:clock` DI bindings. -/
def initAll : ClockBindingState :=
  initFactory (initBindings (initCompanion {}))

/-- Core safety invariant for `:clock` DI bindings:
1. The bound clock is always `Clock.System`.
2. `ClockBindings.Companion` is never initialized without `ClockBindings$Companion.$$INSTANCE`. -/
def ClockBindingInvariant (s : ClockBindingState) : Prop :=
  s.providedClock = .system ∧
  (s.bindingsInitialized = true → s.companionInitialized = true)

end Clock.Model

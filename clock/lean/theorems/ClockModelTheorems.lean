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

import models.ClockModel
import proofs.ClockModelProofs

namespace Clock
open Clock.Model

theorem providesClock_is_system :
    providesClock = .system ∧ isSystemClock providesClock = true :=
  providesClock_is_system_Impl

theorem factoryProvidesClock_eq_providesClock :
    factoryProvidesClock = providesClock ∧ factoryProvidesClock = .system :=
  factoryProvidesClock_eq_providesClock_Impl

theorem factoryInvoke_is_system :
    factoryInvoke = .system ∧ isSystemClock factoryInvoke = true :=
  factoryInvoke_is_system_Impl

theorem initAll_fully_initialized :
    initAll.companionInitialized = true ∧
    initAll.bindingsInitialized = true ∧
    initAll.factoryInitialized = true ∧
    initAll.providedClock = .system :=
  initAll_fully_initialized_Impl

theorem clockBindingInvariant_init :
    ClockBindingInvariant {} :=
  clockBindingInvariant_init_Impl

theorem clockBindingInvariant_initCompanion (s : ClockBindingState)
    (h : ClockBindingInvariant s) :
    ClockBindingInvariant (initCompanion s) :=
  clockBindingInvariant_initCompanion_Impl s h

theorem clockBindingInvariant_initBindings (s : ClockBindingState)
    (h : ClockBindingInvariant s) :
    ClockBindingInvariant (initBindings s) :=
  clockBindingInvariant_initBindings_Impl s h

theorem clockBindingInvariant_initFactory (s : ClockBindingState)
    (h : ClockBindingInvariant s) :
    ClockBindingInvariant (initFactory s) :=
  clockBindingInvariant_initFactory_Impl s h

theorem clockBindingInvariant_initAll :
    ClockBindingInvariant initAll :=
  clockBindingInvariant_initAll_Impl

end Clock

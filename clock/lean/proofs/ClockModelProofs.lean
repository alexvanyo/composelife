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

namespace Clock
open Clock.Model

theorem providesClock_is_system_Impl :
    providesClock = .system ∧ isSystemClock providesClock = true := by
  decide +kernel

theorem factoryProvidesClock_eq_providesClock_Impl :
    factoryProvidesClock = providesClock ∧ factoryProvidesClock = .system := by
  decide +kernel

theorem factoryInvoke_is_system_Impl :
    factoryInvoke = .system ∧ isSystemClock factoryInvoke = true := by
  decide +kernel

theorem initAll_fully_initialized_Impl :
    initAll.companionInitialized = true ∧
    initAll.bindingsInitialized = true ∧
    initAll.factoryInitialized = true ∧
    initAll.providedClock = .system := by
  decide +kernel

theorem clockBindingInvariant_init_Impl :
    ClockBindingInvariant {} := by
  simp [ClockBindingInvariant]

theorem clockBindingInvariant_initCompanion_Impl (s : ClockBindingState)
    (h : ClockBindingInvariant s) :
    ClockBindingInvariant (initCompanion s) := by
  rcases h with ⟨hClk, _⟩
  exact ⟨hClk, fun _ => rfl⟩

theorem clockBindingInvariant_initBindings_Impl (s : ClockBindingState)
    (h : ClockBindingInvariant s) :
    ClockBindingInvariant (initBindings s) := by
  rcases h with ⟨hClk, hOrd⟩
  unfold ClockBindingInvariant initBindings
  cases hc : s.companionInitialized with
  | false => exact ⟨hClk, fun hb => by simpa [hc] using hOrd hb⟩
  | true => exact ⟨hClk, fun _ => rfl⟩

theorem clockBindingInvariant_initFactory_Impl (s : ClockBindingState)
    (h : ClockBindingInvariant s) :
    ClockBindingInvariant (initFactory s) := by
  rcases h with ⟨hClk, hOrd⟩
  exact ⟨hClk, hOrd⟩

theorem clockBindingInvariant_initAll_Impl :
    ClockBindingInvariant initAll := by
  exact clockBindingInvariant_initFactory_Impl _
    (clockBindingInvariant_initBindings_Impl _
      (clockBindingInvariant_initCompanion_Impl _ clockBindingInvariant_init_Impl))

end Clock

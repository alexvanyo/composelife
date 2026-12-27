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

namespace Random
open Random.Model

theorem providesRandom_is_default_Impl :
    providesRandom = .defaultRandom ∧ isDefaultRandom providesRandom = true := by
  decide +kernel

theorem factoryProvidesRandom_eq_providesRandom_Impl :
    factoryProvidesRandom = providesRandom ∧ factoryProvidesRandom = .defaultRandom := by
  decide +kernel

theorem factoryInvoke_is_default_Impl :
    factoryInvoke = .defaultRandom ∧ isDefaultRandom factoryInvoke = true := by
  decide +kernel

theorem initAll_fully_initialized_Impl :
    initAll.companionInitialized = true ∧
    initAll.bindingsInitialized = true ∧
    initAll.factoryInitialized = true ∧
    initAll.providedRandom = .defaultRandom := by
  decide +kernel

theorem randomBindingInvariant_init_Impl :
    RandomBindingInvariant {} := by
  simp [RandomBindingInvariant]

theorem randomBindingInvariant_initCompanion_Impl (s : RandomBindingState)
    (h : RandomBindingInvariant s) :
    RandomBindingInvariant (initCompanion s) := by
  rcases h with ⟨hRnd, _⟩
  exact ⟨hRnd, fun _ => rfl⟩

theorem randomBindingInvariant_initBindings_Impl (s : RandomBindingState)
    (h : RandomBindingInvariant s) :
    RandomBindingInvariant (initBindings s) := by
  rcases h with ⟨hRnd, hOrd⟩
  unfold RandomBindingInvariant initBindings
  cases hc : s.companionInitialized with
  | false => exact ⟨hRnd, fun hb => by simpa [hc] using hOrd hb⟩
  | true => exact ⟨hRnd, fun _ => rfl⟩

theorem randomBindingInvariant_initFactory_Impl (s : RandomBindingState)
    (h : RandomBindingInvariant s) :
    RandomBindingInvariant (initFactory s) := by
  rcases h with ⟨hRnd, hOrd⟩
  exact ⟨hRnd, hOrd⟩

theorem randomBindingInvariant_initAll_Impl :
    RandomBindingInvariant initAll := by
  exact randomBindingInvariant_initFactory_Impl _
    (randomBindingInvariant_initBindings_Impl _
      (randomBindingInvariant_initCompanion_Impl _ randomBindingInvariant_init_Impl))

end Random

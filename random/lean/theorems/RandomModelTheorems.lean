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
import proofs.RandomModelProofs

namespace Random
open Random.Model

theorem providesRandom_is_default :
    providesRandom = .defaultRandom ∧ isDefaultRandom providesRandom = true :=
  providesRandom_is_default_Impl

theorem factoryProvidesRandom_eq_providesRandom :
    factoryProvidesRandom = providesRandom ∧ factoryProvidesRandom = .defaultRandom :=
  factoryProvidesRandom_eq_providesRandom_Impl

theorem factoryInvoke_is_default :
    factoryInvoke = .defaultRandom ∧ isDefaultRandom factoryInvoke = true :=
  factoryInvoke_is_default_Impl

theorem initAll_fully_initialized :
    initAll.companionInitialized = true ∧
    initAll.bindingsInitialized = true ∧
    initAll.factoryInitialized = true ∧
    initAll.providedRandom = .defaultRandom :=
  initAll_fully_initialized_Impl

theorem randomBindingInvariant_init :
    RandomBindingInvariant {} :=
  randomBindingInvariant_init_Impl

theorem randomBindingInvariant_initCompanion (s : RandomBindingState)
    (h : RandomBindingInvariant s) :
    RandomBindingInvariant (initCompanion s) :=
  randomBindingInvariant_initCompanion_Impl s h

theorem randomBindingInvariant_initBindings (s : RandomBindingState)
    (h : RandomBindingInvariant s) :
    RandomBindingInvariant (initBindings s) :=
  randomBindingInvariant_initBindings_Impl s h

theorem randomBindingInvariant_initFactory (s : RandomBindingState)
    (h : RandomBindingInvariant s) :
    RandomBindingInvariant (initFactory s) :=
  randomBindingInvariant_initFactory_Impl s h

theorem randomBindingInvariant_initAll :
    RandomBindingInvariant initAll :=
  randomBindingInvariant_initAll_Impl

end Random

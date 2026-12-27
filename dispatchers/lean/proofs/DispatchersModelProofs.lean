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

namespace Dispatchers
open Dispatchers.Model

theorem defaultDispatchers_exposes_standard_contexts_Impl :
    DefaultDispatchersSpec defaultDispatchersConfig := by
  unfold DefaultDispatchersSpec
  decide +kernel

theorem defaultDispatchers_contexts_distinct_Impl :
    DispatchersPairwiseDistinct defaultDispatchersConfig := by
  unfold DispatchersPairwiseDistinct
  decide +kernel

theorem factoryNewInstance_matches_defaultDispatchers_Impl :
    factoryNewInstance = defaultDispatchersConfig ∧
    DefaultDispatchersSpec factoryNewInstance := by
  unfold DefaultDispatchersSpec
  decide +kernel

theorem ioWithLimitedParallelism_injective_Impl (p1 p2 : UInt32)
    (h : defaultIoWithLimitedParallelism p1 = defaultIoWithLimitedParallelism p2) :
    p1 = p2 := by
  injection h

theorem ioWithLimitedParallelism_distinct_from_unbounded_io_Impl (p : UInt32) :
    defaultIoWithLimitedParallelism p ≠ defaultDispatchersConfig.ioCtx := by
  intro h
  cases h

theorem defaultDispatchers_spec_implies_distinct_Impl (cfg : DispatchersConfig)
    (h : DefaultDispatchersSpec cfg) :
    DispatchersPairwiseDistinct cfg := by
  rcases h with ⟨hDef, hMain, hMainImm, hUnc, hIo, hCell⟩
  rw [DispatchersPairwiseDistinct, hDef, hMain, hMainImm, hUnc, hIo, hCell]
  decide +kernel

end Dispatchers

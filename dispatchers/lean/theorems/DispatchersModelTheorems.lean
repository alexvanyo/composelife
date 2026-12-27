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
import proofs.DispatchersModelProofs

namespace Dispatchers
open Dispatchers.Model

theorem defaultDispatchers_exposes_standard_contexts :
    DefaultDispatchersSpec defaultDispatchersConfig :=
  defaultDispatchers_exposes_standard_contexts_Impl

theorem defaultDispatchers_contexts_distinct :
    DispatchersPairwiseDistinct defaultDispatchersConfig :=
  defaultDispatchers_contexts_distinct_Impl

theorem factoryNewInstance_matches_defaultDispatchers :
    factoryNewInstance = defaultDispatchersConfig ∧
    DefaultDispatchersSpec factoryNewInstance :=
  factoryNewInstance_matches_defaultDispatchers_Impl

theorem ioWithLimitedParallelism_injective (p1 p2 : UInt32)
    (h : defaultIoWithLimitedParallelism p1 = defaultIoWithLimitedParallelism p2) :
    p1 = p2 :=
  ioWithLimitedParallelism_injective_Impl p1 p2 h

theorem ioWithLimitedParallelism_distinct_from_unbounded_io (p : UInt32) :
    defaultIoWithLimitedParallelism p ≠ defaultDispatchersConfig.ioCtx :=
  ioWithLimitedParallelism_distinct_from_unbounded_io_Impl p

theorem defaultDispatchers_spec_implies_distinct (cfg : DispatchersConfig)
    (h : DefaultDispatchersSpec cfg) :
    DispatchersPairwiseDistinct cfg :=
  defaultDispatchers_spec_implies_distinct_Impl cfg h

end Dispatchers

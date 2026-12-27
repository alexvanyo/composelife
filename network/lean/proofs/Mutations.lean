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

import models.NetworkModel

namespace Network.Mutations
open Network.Model

/-- Non-vacuity witness: exercises both branches of `closeHttpClient` (uninitialized skip and
initialized close) alongside desktop `OkHttp` client configuration and logging. -/
theorem network_full_lifecycle_nonvacuous :
    let s0 : LazyHttpClientState := {}
    let s1 := closeHttpClient s0
    let s2 := initHttpClient s1
    let s3 := closeHttpClient s2
    let cfg := buildNetworkHttpClient desktopDefaultEngineFactory
    s1 = s0 ∧
    s2.isInitialized = true ∧
    s2.initCount = 1 ∧
    s3.isClosed = true ∧
    s3.closeCount = 1 ∧
    cfg.engineName = "OkHttp" ∧
    cfg.appliedSteps = [.engineDispatcher 4, .installLogging "HttpClient"] := by
  decide +kernel

/-- Mutant 1: omitting the `if (httpClient.isInitialized())` guard forces `Lazy.value`
initialization during shutdown, violating `closeHttpClient_uninitialized_is_noop`. -/
def mutantCloseAlwaysForcesInit (s : LazyHttpClientState) : LazyHttpClientState :=
  let s1 := initHttpClient s
  { s1 with isClosed := true, closeCount := s1.closeCount + 1 }

theorem mutantCloseAlwaysForcesInit_violates_uninitialized_noop :
    let s0 : LazyHttpClientState := {}
    let s1 := mutantCloseAlwaysForcesInit s0
    s1.isInitialized ≠ false ∧ s1.initCount ≠ 0 ∧ s1.closeCount ≠ 0 := by
  decide +kernel

/-- Mutant 2: omitting `httpClient.value.close()` leaves an initialized client open,
violating `closeHttpClient_initialized_closes`. -/
def mutantCloseNoOp (s : LazyHttpClientState) : LazyHttpClientState := s

theorem mutantCloseNoOp_violates_initialized_close :
    let s1 := initHttpClient {}
    let s2 := mutantCloseNoOp s1
    s2.isClosed ≠ true ∧ s2.closeCount ≠ 1 := by
  decide +kernel

/-- Mutant 3: reversing config block composition order (caller block before engine factory block)
violates `buildHttpClientConfig_preserves_order`. -/
def mutantConfigReversedOrder (ef : EngineFactoryWithConfigModel)
    (callerSteps : List ConfigStep) : HttpClientConfigModel :=
  { engineName := ef.engineName
    appliedSteps := callerSteps ++ ef.baseSteps }

theorem mutantConfigReversedOrder_violates_order :
    let ef : EngineFactoryWithConfigModel := { engineName := "OkHttp", baseSteps := [.custom 1] }
    let callerSteps : List ConfigStep := [.custom 2]
    (mutantConfigReversedOrder ef callerSteps).appliedSteps ≠
      (buildHttpClientConfig ef callerSteps).appliedSteps := by
  decide +kernel

/-- Mutant 4: configuring the Ktor engine with IO parallelism `1` instead of `4` violates
`buildNetworkHttpClient_desktop_defaults`. -/
def mutantWrongParallelism (ef : EngineFactoryWithConfigModel) : HttpClientConfigModel :=
  buildHttpClientConfig ef [.engineDispatcher 1, .installLogging "HttpClient"]

theorem mutantWrongParallelism_violates_desktop_defaults :
    mutantWrongParallelism desktopDefaultEngineFactory ≠
      buildNetworkHttpClient desktopDefaultEngineFactory := by
  decide +kernel

end Network.Mutations

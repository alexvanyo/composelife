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

namespace Network
open Network.Model

theorem closeHttpClient_uninitialized_is_noop_Impl (s : LazyHttpClientState)
    (hUninit : s.isInitialized = false) :
    let s' := closeHttpClient s
    s' = s ∧
    s'.isInitialized = false ∧
    s'.initCount = s.initCount ∧
    s'.closeCount = s.closeCount := by
  simp [closeHttpClient, hUninit]

theorem closeHttpClient_initialized_closes_Impl (s : LazyHttpClientState)
    (hInit : s.isInitialized = true) :
    let s' := closeHttpClient s
    s'.isInitialized = true ∧
    s'.isClosed = true ∧
    s'.initCount = s.initCount ∧
    s'.closeCount = s.closeCount + 1 := by
  simp [closeHttpClient, hInit]

theorem init_then_closeHttpClient_lifecycle_Impl :
    let s1 := initHttpClient {}
    let s2 := closeHttpClient s1
    s1.isInitialized = true ∧
    s1.isClosed = false ∧
    s1.initCount = 1 ∧
    s1.closeCount = 0 ∧
    s2.isInitialized = true ∧
    s2.isClosed = true ∧
    s2.initCount = 1 ∧
    s2.closeCount = 1 := by
  decide +kernel

theorem initHttpClient_idempotent_Impl (s : LazyHttpClientState)
    (hInit : s.isInitialized = true) :
    initHttpClient s = s := by
  simp [initHttpClient, hInit]

theorem lifecycleInvariant_init_Impl :
    HttpClientLifecycleInvariant {} := by
  simp [HttpClientLifecycleInvariant]

theorem lifecycleInvariant_initHttpClient_Impl (s : LazyHttpClientState)
    (h : HttpClientLifecycleInvariant s) :
    HttpClientLifecycleInvariant (initHttpClient s) := by
  rcases h with ⟨hUninit, hInit⟩
  unfold initHttpClient HttpClientLifecycleInvariant
  cases hState : s.isInitialized with
  | true =>
    simp [hState, hInit hState]
  | false =>
    have ⟨_, _, hCnt⟩ := hUninit hState
    simp [hCnt]

theorem lifecycleInvariant_closeHttpClient_Impl (s : LazyHttpClientState)
    (h : HttpClientLifecycleInvariant s) :
    HttpClientLifecycleInvariant (closeHttpClient s) := by
  rcases h with ⟨hUninit, hInit⟩
  unfold closeHttpClient HttpClientLifecycleInvariant
  cases hState : s.isInitialized with
  | true =>
    simp [hInit hState]
  | false =>
    simp [hState, hUninit hState]

theorem buildHttpClientConfig_preserves_order_Impl
    (ef : EngineFactoryWithConfigModel) (callerSteps : List ConfigStep) :
    let cfg := buildHttpClientConfig ef callerSteps
    cfg.engineName = ef.engineName ∧
    cfg.appliedSteps = ef.baseSteps ++ callerSteps := by
  simp [buildHttpClientConfig]

theorem buildNetworkHttpClient_desktop_defaults_Impl :
    let cfg := buildNetworkHttpClient desktopDefaultEngineFactory
    cfg.engineName = "OkHttp" ∧
    cfg.appliedSteps = [.engineDispatcher 4, .installLogging "HttpClient"] := by
  decide +kernel

theorem httpClientLogEntry_preserves_tag_and_message_Impl (msg : String) :
    httpClientLogEntry msg = ("HttpClient", msg) := by
  rfl

end Network

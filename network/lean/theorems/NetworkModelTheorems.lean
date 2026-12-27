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
import proofs.NetworkModelProofs

namespace Network
open Network.Model

theorem closeHttpClient_uninitialized_is_noop (s : LazyHttpClientState)
    (hUninit : s.isInitialized = false) :
    let s' := closeHttpClient s
    s' = s ∧
    s'.isInitialized = false ∧
    s'.initCount = s.initCount ∧
    s'.closeCount = s.closeCount :=
  closeHttpClient_uninitialized_is_noop_Impl s hUninit

theorem closeHttpClient_initialized_closes (s : LazyHttpClientState)
    (hInit : s.isInitialized = true) :
    let s' := closeHttpClient s
    s'.isInitialized = true ∧
    s'.isClosed = true ∧
    s'.initCount = s.initCount ∧
    s'.closeCount = s.closeCount + 1 :=
  closeHttpClient_initialized_closes_Impl s hInit

theorem init_then_closeHttpClient_lifecycle :
    let s1 := initHttpClient {}
    let s2 := closeHttpClient s1
    s1.isInitialized = true ∧
    s1.isClosed = false ∧
    s1.initCount = 1 ∧
    s1.closeCount = 0 ∧
    s2.isInitialized = true ∧
    s2.isClosed = true ∧
    s2.initCount = 1 ∧
    s2.closeCount = 1 :=
  init_then_closeHttpClient_lifecycle_Impl

theorem initHttpClient_idempotent (s : LazyHttpClientState)
    (hInit : s.isInitialized = true) :
    initHttpClient s = s :=
  initHttpClient_idempotent_Impl s hInit

theorem lifecycleInvariant_init :
    HttpClientLifecycleInvariant {} :=
  lifecycleInvariant_init_Impl

theorem lifecycleInvariant_initHttpClient (s : LazyHttpClientState)
    (h : HttpClientLifecycleInvariant s) :
    HttpClientLifecycleInvariant (initHttpClient s) :=
  lifecycleInvariant_initHttpClient_Impl s h

theorem lifecycleInvariant_closeHttpClient (s : LazyHttpClientState)
    (h : HttpClientLifecycleInvariant s) :
    HttpClientLifecycleInvariant (closeHttpClient s) :=
  lifecycleInvariant_closeHttpClient_Impl s h

theorem buildHttpClientConfig_preserves_order
    (ef : EngineFactoryWithConfigModel) (callerSteps : List ConfigStep) :
    let cfg := buildHttpClientConfig ef callerSteps
    cfg.engineName = ef.engineName ∧
    cfg.appliedSteps = ef.baseSteps ++ callerSteps :=
  buildHttpClientConfig_preserves_order_Impl ef callerSteps

theorem buildNetworkHttpClient_desktop_defaults :
    let cfg := buildNetworkHttpClient desktopDefaultEngineFactory
    cfg.engineName = "OkHttp" ∧
    cfg.appliedSteps = [.engineDispatcher 4, .installLogging "HttpClient"] :=
  buildNetworkHttpClient_desktop_defaults_Impl

theorem httpClientLogEntry_preserves_tag_and_message (msg : String) :
    httpClientLogEntry msg = ("HttpClient", msg) :=
  httpClientLogEntry_preserves_tag_and_message_Impl msg

end Network

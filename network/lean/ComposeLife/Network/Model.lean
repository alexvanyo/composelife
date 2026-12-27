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

namespace Network.Model

/-- State of a `Lazy<HttpClient>` managed by `HttpClientLifecycle.closeHttpClient`.

Models:
- `isInitialized`: whether `Lazy.isInitialized()` is true (the `HttpClient` has been created).
- `isClosed`: whether `HttpClient.close()` has been invoked on the created client.
- `initCount`: cumulative number of times `HttpClient` creation was triggered.
- `closeCount`: cumulative number of times `HttpClient.close()` was invoked.
-/
structure LazyHttpClientState where
  isInitialized : Bool := false
  isClosed : Bool := false
  initCount : Nat := 0
  closeCount : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Initializes the `Lazy<HttpClient>` if not already initialized, mirroring Kotlin's `Lazy.value`
memoization semantics. -/
def initHttpClient (s : LazyHttpClientState) : LazyHttpClientState :=
  if s.isInitialized then s
  else { s with isInitialized := true, initCount := s.initCount + 1 }

/-- Model of `HttpClientLifecycle.closeHttpClient(httpClient: Lazy<HttpClient>)`:
checks `httpClient.isInitialized()` before accessing `httpClient.value.close()`, avoiding spurious
initialization during graph shutdown. -/
def closeHttpClient (s : LazyHttpClientState) : LazyHttpClientState :=
  if s.isInitialized then
    { s with isClosed := true, closeCount := s.closeCount + 1 }
  else
    s

/-- Lifecycle safety invariant of `Lazy<HttpClient>`:
1. An uninitialized `Lazy<HttpClient>` has never been initialized (`initCount = 0`) and never closed
   (`isClosed = false ∧ closeCount = 0`).
2. An initialized `Lazy<HttpClient>` was initialized exactly once (`initCount = 1`). -/
def HttpClientLifecycleInvariant (s : LazyHttpClientState) : Prop :=
  (s.isInitialized = false → s.isClosed = false ∧ s.closeCount = 0 ∧ s.initCount = 0) ∧
  (s.isInitialized = true → s.initCount = 1)

/-- Individual configuration steps applied to a Ktor `HttpClientConfig`. -/
inductive ConfigStep where
  | engineDispatcher (parallelism : Nat)
  | installLogging (logTag : String)
  | custom (tag : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Model of `EngineFactoryWithConfigBlock<T>`. -/
structure EngineFactoryWithConfigModel where
  engineName : String
  baseSteps : List ConfigStep
  deriving DecidableEq, Repr, Inhabited

/-- Resulting Ktor `HttpClient` configuration produced by `HttpClient(engineFactoryWithConfig, block)`. -/
structure HttpClientConfigModel where
  engineName : String
  appliedSteps : List ConfigStep
  deriving DecidableEq, Repr, Inhabited

/-- Model of `EngineFactoryWithConfigBlockKt.HttpClient`:
constructs an `HttpClient` using `ef.engineFactory` and applies `ef.baseSteps` first,
followed by `callerSteps`. -/
def buildHttpClientConfig (ef : EngineFactoryWithConfigModel) (callerSteps : List ConfigStep) :
    HttpClientConfigModel :=
  { engineName := ef.engineName
    appliedSteps := ef.baseSteps ++ callerSteps }

/-- Desktop `EngineFactoryBindings.providesEngineFactoryWithConfigBlock()` default:
uses the `OkHttp` engine with an empty base configuration block. -/
def desktopDefaultEngineFactory : EngineFactoryWithConfigModel :=
  { engineName := "OkHttp", baseSteps := [] }

/-- Configuration steps applied by `NetworkBindings.providesHttpClient`:
1. `engine { dispatcher = dispatchers.IOWithLimitedParallelism(4) }`
2. `install(Logging) { logger = ... tag "HttpClient" ... }` -/
def networkBindingsHttpClientSteps : List ConfigStep :=
  [.engineDispatcher 4, .installLogging "HttpClient"]

/-- Full `NetworkBindings.providesHttpClient` configuration model. -/
def buildNetworkHttpClient (ef : EngineFactoryWithConfigModel) : HttpClientConfigModel :=
  buildHttpClientConfig ef networkBindingsHttpClientSteps

/-- Tag used by the Ktor `Logging` adapter in `NetworkBindings.providesHttpClient`. -/
def httpClientLogTag : String := "HttpClient"

/-- Model of `NetworkBindings$Companion$providesHttpClient$1$2$1.log(message)`:
forwards `message` verbatim to `Logger.d(tag = "HttpClient", message = { message })`. -/
def httpClientLogEntry (message : String) : String × String :=
  (httpClientLogTag, message)

end Network.Model

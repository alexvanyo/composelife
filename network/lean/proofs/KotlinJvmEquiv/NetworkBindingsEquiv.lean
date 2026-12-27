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

import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.DispatchHooks

namespace Network.KotlinJvmVerification
open Network.JvmVerification
open Network.KotlinJvmBytecode

set_option maxRecDepth 8000

local instance : Jvm.HasDefaultIsZero networkBaseHooks := ⟨rfl⟩
local instance (d : Nat) : Jvm.HasDefaultIsZero (networkDispatchHooks d) := by
  cases d <;> exact ⟨rfl⟩

/-! ### `NetworkBindings` & `NetworkBindings$Companion` (7 methods) -/

theorem networkBindings_Companion_init_equiv (hp : NetworkHeap) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsNetworkBindingsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 10 NetworkBindings_Companion_init_prog
        (initNetworkJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step

theorem networkBindings_Companion_clinit_equiv (hp : NetworkHeap) :
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 1) 15 NetworkBindings_Companion_clinit_prog
        (initNetworkJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsNetworkBindingsCompanion "$$INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem networkBindings_clinit_equiv (hp : NetworkHeap) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsNetworkBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsNetworkBindingsCompanion "$$INSTANCE" (.heapRef 0)
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 10 NetworkBindings_clinit_prog
        (initNetworkJvmState [] hp jh1) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsNetworkBindings "Companion" = some (.heapRef 0) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `NetworkBindings$Companion.providesHttpClient$ComposeLife_network` validates all 3 inputs
non-null and builds the `HttpClient` via `EngineFactoryWithConfigBlockKt.HttpClient` with
`engineFactoryWithConfigBlock` and `networkConfigLambda(dispId, loggerId)`. -/
theorem networkBindings_Companion_providesHttpClient_equiv (dispId loggerId efId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsNetworkBindingsCompanion [])).2
    let jh1 := (jh0.allocFast (.instance clsEngineFactoryWithConfigBlock
      [("engineFactory", .ext (.engineFactory efId)),
       ("block", .ext .noopConfigLambda)])).2
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 2) 30
        NetworkBindings_Companion_providesHttpClient_ComposeLife_network_prog
        (initNetworkJvmState
          [(0, .heapRef 0),
           (1, .ext (.dispatchers dispId)),
           (2, .ext (.appLogger loggerId)),
           (3, .heapRef 1)] {} jh1) =
        some (.ext (.httpClient 0), endSt) ∧
      endSt.heap.createdClients =
        [(0, .engineFactory efId, .combinedConfigLambda 1 (.networkConfigLambda dispId loggerId))] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `providesHttpClient$lambda$0` configures both the engine block (capturing `dispatchers`) and
installs Ktor's `Logging` plugin (capturing `logger`). -/
theorem networkBindings_Companion_providesHttpClient_lambda_0_equiv
    (dispId loggerId cfgId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 25
        NetworkBindings_Companion_providesHttpClient_lambda_0_prog
        (initNetworkJvmState
          [(0, .ext (.dispatchers dispId)),
           (1, .ext (.appLogger loggerId)),
           (2, .ext (.httpClientConfig cfgId))] {} {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.engineConfigLambdas = [(cfgId, .engineConfigLambda dispId)] ∧
      endSt.heap.installedPlugins = [(cfgId, .loggingPlugin, .loggingConfigLambda loggerId)] := by
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-- `providesHttpClient$lambda$0$0` configures the Ktor engine dispatcher using
`dispatchers.IOWithLimitedParallelism(4)`. -/
theorem networkBindings_Companion_providesHttpClient_lambda_0_0_equiv
    (dispId ecId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 20
        NetworkBindings_Companion_providesHttpClient_lambda_0_0_prog
        (initNetworkJvmState
          [(0, .ext (.dispatchers dispId)),
           (1, .ext (.httpClientEngineConfig ecId))] {} {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.engineDispatchers = [(ecId, dispId, 4)] := by
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `providesHttpClient$lambda$0$1` constructs the Ktor `Logger` adapter wrapping `logger` and
installs it via `LoggingConfig.setLogger`. -/
theorem networkBindings_Companion_providesHttpClient_lambda_0_1_equiv
    (loggerId lcId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 1) 25
        NetworkBindings_Companion_providesHttpClient_lambda_0_1_prog
        (initNetworkJvmState
          [(0, .ext (.appLogger loggerId)),
           (1, .ext (.loggingConfig lcId))] {} {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.loggingLoggers = [(lcId, 0)] ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$logger" = some (.ext (.appLogger loggerId)) := by
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-! ### `NetworkBindings$Companion$providesHttpClient$1$2$1` Ktor Logger Adapter (3 methods) -/

theorem ktorLoggerAdapter_init_equiv (loggerId : Nat) (hp : NetworkHeap) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsKtorLoggerAdapter [])).2
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 15 NetworkBindings_Companion_providesHttpClient_1_2_1_init_prog
        (initNetworkJvmState [(0, .heapRef 0), (1, .ext (.appLogger loggerId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$logger" = some (.ext (.appLogger loggerId)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `providesHttpClient$1$2$1.log(message)` forwards `message` to `Logger.d$default` with
tag `"HttpClient"` and default mask `1` (`throwable = null`). -/
theorem ktorLoggerAdapter_log_equiv (loggerId : Nat) (msg : String) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsKtorLoggerAdapter [("$logger", .ext (.appLogger loggerId))])).2
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 25 NetworkBindings_Companion_providesHttpClient_1_2_1_log_prog
        (initNetworkJvmState [(0, .heapRef 0), (1, .str msg)] {} jh0) =
        some (.unit, endSt) ∧
      endSt.heap.loggedMessages = [(loggerId, "HttpClient", msg, 1)] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `providesHttpClient$1$2$1.log$lambda$0(message)` returns `message` verbatim. -/
theorem ktorLoggerAdapter_log_lambda_0_equiv (msg : String) (hp : NetworkHeap)
    (jh : Jvm.JvmHeap NetworkExt) :
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 5
        NetworkBindings_Companion_providesHttpClient_1_2_1_log_lambda_0_prog
        (initNetworkJvmState [(0, .str msg)] hp jh) =
        some (.str msg, endSt) := by
  jvm_to_fast
  dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step

/-! ### `NetworkBindings$Companion$ProvidesHttpClientMetroFactory` & `$Companion` (10 methods) -/

/-- Canonical heap with `NetworkBindings$Companion.$$INSTANCE` (addr 0),
`ProvidesHttpClientMetroFactory.Companion` (addr 1), and an `EngineFactoryWithConfigBlock`
backed by `OkHttp.INSTANCE` (addr 2). -/
def mkNetworkMetroHeap : Jvm.JvmHeap NetworkExt :=
  let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
    (.instance clsNetworkBindingsCompanion [])).2
  let jh1 := (jh0.allocFast (.instance clsProvidesHttpClientMetroFactoryCompanion [])).2
  let jh2 := (jh1.allocFast (.instance clsEngineFactoryWithConfigBlock
    [("engineFactory", .ext .okHttpEngineFactory),
     ("block", .ext .noopConfigLambda)])).2
  let jh3 := jh2.setStatic clsNetworkBindingsCompanion "$$INSTANCE" (.heapRef 0)
  jh3.setStatic clsProvidesHttpClientMetroFactory "Companion" (.heapRef 1)

theorem providesHttpClientMetroFactory_Companion_init_equiv (hp : NetworkHeap) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsProvidesHttpClientMetroFactoryCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 10
        NetworkBindings_Companion_ProvidesHttpClientMetroFactory_Companion_init_prog
        (initNetworkJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step

theorem providesHttpClientMetroFactory_clinit_equiv (hp : NetworkHeap) :
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 1) 15
        NetworkBindings_Companion_ProvidesHttpClientMetroFactory_clinit_prog
        (initNetworkJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsProvidesHttpClientMetroFactory "Companion" =
        some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesHttpClientMetroFactory_init_equiv (p1 p2 p3 : Nat) (hp : NetworkHeap) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsProvidesHttpClientMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 20
        NetworkBindings_Companion_ProvidesHttpClientMetroFactory_init_prog
        (initNetworkJvmState
          [(0, .heapRef 0),
           (1, .ext (.provider p1)),
           (2, .ext (.provider p2)),
           (3, .ext (.provider p3))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.provider p1)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "logger" = some (.ext (.provider p2)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "engineFactoryWithConfigBlock" =
        some (.ext (.provider p3)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl⟩

theorem providesHttpClientMetroFactory_init_synthetic_equiv (p1 p2 p3 : Nat) (hp : NetworkHeap) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsProvidesHttpClientMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 1) 15
        NetworkBindings_Companion_ProvidesHttpClientMetroFactory_init_1_prog
        (initNetworkJvmState
          [(0, .heapRef 0),
           (1, .ext (.provider p1)),
           (2, .ext (.provider p2)),
           (3, .ext (.provider p3)),
           (4, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.provider p1)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "logger" = some (.ext (.provider p2)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "engineFactoryWithConfigBlock" =
        some (.ext (.provider p3)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl⟩

/-- `ProvidesHttpClientMetroFactory$Companion.create` validates all 3 providers non-null and
constructs a `ProvidesHttpClientMetroFactory` storing all 3 providers. -/
theorem providesHttpClientMetroFactory_Companion_create_equiv (p1 p2 p3 : Nat) (hp : NetworkHeap) :
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 2) 30
        NetworkBindings_Companion_ProvidesHttpClientMetroFactory_Companion_create_prog
        (initNetworkJvmState
          [(0, .heapRef 1),
           (1, .ext (.provider p1)),
           (2, .ext (.provider p2)),
           (3, .ext (.provider p3))] hp mkNetworkMetroHeap) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "dispatchers" = some (.ext (.provider p1)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "logger" = some (.ext (.provider p2)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "engineFactoryWithConfigBlock" =
        some (.ext (.provider p3)) := by
  dsimp only [mkNetworkMetroHeap]
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl⟩

/-- Static `ProvidesHttpClientMetroFactory.create` delegates to `Companion.create`, returning a
`ProvidesHttpClientMetroFactory` initialized with all 3 exact providers. -/
theorem providesHttpClientMetroFactory_create_equiv (p1 p2 p3 : Nat) (hp : NetworkHeap) :
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 3) 20
        NetworkBindings_Companion_ProvidesHttpClientMetroFactory_create_prog
        (initNetworkJvmState
          [(0, .ext (.provider p1)),
           (1, .ext (.provider p2)),
           (2, .ext (.provider p3))] hp mkNetworkMetroHeap) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "dispatchers" = some (.ext (.provider p1)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "logger" = some (.ext (.provider p2)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "engineFactoryWithConfigBlock" =
        some (.ext (.provider p3)) := by
  dsimp only [mkNetworkMetroHeap]
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl⟩

/-- `ProvidesHttpClientMetroFactory$Companion.providesHttpClient` delegates to
`NetworkBindings$Companion.providesHttpClient$ComposeLife_network`, creating the `OkHttp`-backed
`HttpClient` with `networkConfigLambda(dispId, loggerId)`. -/
theorem providesHttpClientMetroFactory_Companion_providesHttpClient_equiv
    (dispId loggerId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 3) 30
        NetworkBindings_Companion_ProvidesHttpClientMetroFactory_Companion_providesHttpClient_prog
        (initNetworkJvmState
          [(0, .heapRef 1),
           (1, .ext (.dispatchers dispId)),
           (2, .ext (.appLogger loggerId)),
           (3, .heapRef 2)] {} mkNetworkMetroHeap) =
        some (.ext (.httpClient 0), endSt) ∧
      endSt.heap.createdClients =
        [(0, .okHttpEngineFactory, .combinedConfigLambda 2 (.networkConfigLambda dispId loggerId))] := by
  dsimp only [mkNetworkMetroHeap]
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- Static `ProvidesHttpClientMetroFactory.providesHttpClient` delegates to
`Companion.providesHttpClient`, producing the configured `HttpClient`. -/
theorem providesHttpClientMetroFactory_providesHttpClient_equiv (dispId loggerId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 4) 20
        NetworkBindings_Companion_ProvidesHttpClientMetroFactory_providesHttpClient_prog
        (initNetworkJvmState
          [(0, .ext (.dispatchers dispId)),
           (1, .ext (.appLogger loggerId)),
           (2, .heapRef 2)] {} mkNetworkMetroHeap) =
        some (.ext (.httpClient 0), endSt) ∧
      endSt.heap.createdClients =
        [(0, .okHttpEngineFactory, .combinedConfigLambda 2 (.networkConfigLambda dispId loggerId))] := by
  dsimp only [mkNetworkMetroHeap]
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `ProvidesHttpClientMetroFactory.invoke()` invokes all 3 stored Metro `Provider`s (`dispatchers`,
`logger`, `engineFactoryWithConfigBlock`) and constructs the exact configured `HttpClient`
end-to-end through all lifted callees. -/
theorem providesHttpClientMetroFactory_invoke_equiv (dispId loggerId : Nat) :
    let jh := (mkNetworkMetroHeap.allocFast (.instance clsProvidesHttpClientMetroFactory
      [("dispatchers", .ext (.provider 0)),
       ("logger", .ext (.provider 1)),
       ("engineFactoryWithConfigBlock", .ext (.provider 2))])).2
    let hp : NetworkHeap := {
      providerTargets :=
        [(0, .dispatchers dispId),
         (1, .appLogger loggerId),
         (2, .engineFactoryRef 2)] }
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 4) 30
        NetworkBindings_Companion_ProvidesHttpClientMetroFactory_invoke_prog
        (initNetworkJvmState [(0, .heapRef 3)] hp jh) =
        some (.ext (.httpClient 0), endSt) ∧
      endSt.heap.createdClients =
        [(0, .okHttpEngineFactory, .combinedConfigLambda 2 (.networkConfigLambda dispId loggerId))] := by
  dsimp only [mkNetworkMetroHeap]
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- Bridge `ProvidesHttpClientMetroFactory.invoke()Ljava/lang/Object;` delegates to `invoke()`,
producing the exact configured `HttpClient`. -/
theorem providesHttpClientMetroFactory_invoke_bridge_equiv (dispId loggerId : Nat) :
    let jh := (mkNetworkMetroHeap.allocFast (.instance clsProvidesHttpClientMetroFactory
      [("dispatchers", .ext (.provider 0)),
       ("logger", .ext (.provider 1)),
       ("engineFactoryWithConfigBlock", .ext (.provider 2))])).2
    let hp : NetworkHeap := {
      providerTargets :=
        [(0, .dispatchers dispId),
         (1, .appLogger loggerId),
         (2, .engineFactoryRef 2)] }
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 5) 20
        NetworkBindings_Companion_ProvidesHttpClientMetroFactory_invoke_1_prog
        (initNetworkJvmState [(0, .heapRef 3)] hp jh) =
        some (.ext (.httpClient 0), endSt) ∧
      endSt.heap.createdClients =
        [(0, .okHttpEngineFactory, .combinedConfigLambda 2 (.networkConfigLambda dispId loggerId))] := by
  dsimp only [mkNetworkMetroHeap]
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### Metro AppScope Hint Classes (3 methods) -/

theorem metroHint_engineFactoryBindings_throws_neverCalled (tag : Nat) (hp : NetworkHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers networkBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeNetworkDiEngineFactoryBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initNetworkJvmState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem metroHint_httpClientLifecycle_throws_neverCalled (tag : Nat) (hp : NetworkHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers networkBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeNetworkDiHttpClientLifecycleDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initNetworkJvmState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem metroHint_networkBindings_throws_neverCalled (tag : Nat) (hp : NetworkHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers networkBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeNetworkDiNetworkBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initNetworkJvmState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

end Network.KotlinJvmVerification

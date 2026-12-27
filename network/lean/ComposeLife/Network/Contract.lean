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

import Jvm.Semantics
import ComposeLife.Network.Model

namespace ComposeLife.Network.Contract

open Network.Model

/-- Exact JVM class, method, and descriptor strings for `:network`. -/
def engineFactoryWithConfigBlockClass : String :=
  "com/alexvanyo/composelife/network/EngineFactoryWithConfigBlock"
def engineFactoryWithConfigBlockKtClass : String :=
  "com/alexvanyo/composelife/network/EngineFactoryWithConfigBlockKt"
def engineFactoryBindingsClass : String :=
  "com/alexvanyo/composelife/network/di/EngineFactoryBindings"
def engineFactoryBindingsCompanionClass : String :=
  "com/alexvanyo/composelife/network/di/EngineFactoryBindings$Companion"
def providesEngineFactoryMetroFactoryClass : String :=
  "com/alexvanyo/composelife/network/di/EngineFactoryBindings$Companion$ProvidesEngineFactoryWithConfigBlockMetroFactory"
def httpClientLifecycleClass : String :=
  "com/alexvanyo/composelife/network/di/HttpClientLifecycle"
def httpClientLifecycleDefaultImplsClass : String :=
  "com/alexvanyo/composelife/network/di/HttpClientLifecycle$DefaultImpls"
def closeHttpClientMethod : String := "closeHttpClient"
def closeHttpClientDesc : String := "(Lkotlin/Lazy;)V"
def accessCloseHttpClientJdMethod : String := "access$closeHttpClient$jd"
def accessCloseHttpClientJdDesc : String :=
  "(Lcom/alexvanyo/composelife/network/di/HttpClientLifecycle;Lkotlin/Lazy;)V"
def networkBindingsClass : String :=
  "com/alexvanyo/composelife/network/di/NetworkBindings"
def networkBindingsCompanionClass : String :=
  "com/alexvanyo/composelife/network/di/NetworkBindings$Companion"
def providesHttpClientMetroFactoryClass : String :=
  "com/alexvanyo/composelife/network/di/NetworkBindings$Companion$ProvidesHttpClientMetroFactory"
def providesHttpClientMetroFactoryCompanionClass : String :=
  "com/alexvanyo/composelife/network/di/NetworkBindings$Companion$ProvidesHttpClientMetroFactory$Companion"
def ktorLoggerAdapterClass : String :=
  "com/alexvanyo/composelife/network/di/NetworkBindings$Companion$providesHttpClient$1$2$1"

/-- Cross-module assume-guarantee contract for `HttpClientLifecycle.closeHttpClient(Lazy<HttpClient>)`
exported to downstream DI graph modules (e.g., `:desktop-app`'s `DesktopApplicationGraph`):
- `closeSkipsUninitialized`: when `httpClient.isInitialized() == false`, `closeHttpClient` returns
  immediately without calling `Lazy.getValue()` (no spurious initialization on shutdown) and
  without calling `HttpClient.close()`.
- `closeClosesInitialized`: when `httpClient.isInitialized() == true`, `closeHttpClient` reads
  `httpClient.value` once and calls `HttpClient.close()` on that exact client.

Discharged against compiled `:network` JVM bytecode in
`network/lean/proofs/KotlinJvmEquiv/HttpClientLifecycleEquiv.lean`. -/
structure HttpClientLifecycleContract {Heap : Type}
    (lazyIsInitializedOf : Heap → Nat → Bool)
    (lazyGetValueCallsOf : Heap → Nat)
    (closedClientIdsOf : Heap → List Nat)
    (clientIdOfLazy : Heap → Nat → Nat)
    (invokeCloseHttpClient : Nat → Heap → Option Heap) : Prop where
  closeSkipsUninitialized :
    ∀ (lazyId : Nat) (hp : Heap),
      lazyIsInitializedOf hp lazyId = false →
      ∃ hp',
        invokeCloseHttpClient lazyId hp = some hp' ∧
        lazyIsInitializedOf hp' lazyId = false ∧
        lazyGetValueCallsOf hp' = lazyGetValueCallsOf hp ∧
        closedClientIdsOf hp' = closedClientIdsOf hp
  closeClosesInitialized :
    ∀ (lazyId : Nat) (hp : Heap),
      lazyIsInitializedOf hp lazyId = true →
      ∃ hp',
        invokeCloseHttpClient lazyId hp = some hp' ∧
        lazyGetValueCallsOf hp' = lazyGetValueCallsOf hp + 1 ∧
        closedClientIdsOf hp' = closedClientIdsOf hp ++ [clientIdOfLazy hp lazyId]

end ComposeLife.Network.Contract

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

import Jvm
import models.NetworkModel

namespace Network.JvmVerification

export Jvm (JvmInstr setLocal)

/-- Domain-specific JVM extension values for `:network`. -/
inductive NetworkExt where
  | unit
  | okHttpEngineFactory
  | engineFactory (id : Nat)
  | configBlock (id : Nat)
  | noopConfigLambda
  | combinedConfigLambda (efAddr : Nat) (callerBlock : NetworkExt)
  | networkConfigLambda (dispId : Nat) (loggerId : Nat)
  | engineConfigLambda (dispId : Nat)
  | loggingConfigLambda (loggerId : Nat)
  | logMessageLambda (msg : String)
  | httpClient (id : Nat)
  | httpClientConfig (id : Nat)
  | httpClientEngineConfig (id : Nat)
  | loggingPlugin
  | loggingConfig (id : Nat)
  | dispatchers (id : Nat)
  | coroutineDispatcher (dispId : Nat) (parallelism : UInt32)
  | appLogger (id : Nat)
  | lazyHttpClient (lazyId : Nat)
  | provider (provId : Nat)
  | anyRef (tag : Nat)
  deriving Repr, Inhabited

/-- Typed return targets for Metro `Provider.invoke()` in `:network`. -/
inductive ProviderTarget where
  | dispatchers (id : Nat)
  | appLogger (id : Nat)
  | engineFactoryRef (addr : Nat)
  deriving Repr, Inhabited

/-- Auxiliary heap capturing `Lazy<HttpClient>` initialization/close state, Ktor client/engine/logging
configuration effects, app logger calls, and Metro `Provider` bindings. -/
structure NetworkHeap where
  lazyEntries : List (Nat × Bool × Nat) := []
  lazyGetValueCalls : Nat := 0
  closedClientIds : List Nat := []
  nextClientId : Nat := 0
  createdClients : List (Nat × NetworkExt × NetworkExt) := []
  invokedConfigBlocks : List (Nat × Nat) := []
  engineConfigLambdas : List (Nat × NetworkExt) := []
  installedPlugins : List (Nat × NetworkExt × NetworkExt) := []
  engineDispatchers : List (Nat × Nat × UInt32) := []
  loggingLoggers : List (Nat × Nat) := []
  loggedMessages : List (Nat × String × String × UInt32) := []
  providerTargets : List (Nat × ProviderTarget) := []
  deriving Repr, Inhabited

abbrev NetworkVal := Jvm.JvmVal NetworkExt
abbrev NetworkState := Jvm.JvmState NetworkExt NetworkHeap

def clsEngineFactoryWithConfigBlock : String :=
  "com/alexvanyo/composelife/network/EngineFactoryWithConfigBlock"
def clsEngineFactoryWithConfigBlockKt : String :=
  "com/alexvanyo/composelife/network/EngineFactoryWithConfigBlockKt"
def clsEngineFactoryBindings : String :=
  "com/alexvanyo/composelife/network/di/EngineFactoryBindings"
def clsEngineFactoryBindingsCompanion : String :=
  "com/alexvanyo/composelife/network/di/EngineFactoryBindings$Companion"
def clsProvidesEngineFactoryMetroFactory : String :=
  "com/alexvanyo/composelife/network/di/EngineFactoryBindings$Companion$ProvidesEngineFactoryWithConfigBlockMetroFactory"
def clsHttpClientLifecycle : String :=
  "com/alexvanyo/composelife/network/di/HttpClientLifecycle"
def clsHttpClientLifecycleDefaultImpls : String :=
  "com/alexvanyo/composelife/network/di/HttpClientLifecycle$DefaultImpls"
def clsNetworkBindings : String :=
  "com/alexvanyo/composelife/network/di/NetworkBindings"
def clsNetworkBindingsCompanion : String :=
  "com/alexvanyo/composelife/network/di/NetworkBindings$Companion"
def clsProvidesHttpClientMetroFactory : String :=
  "com/alexvanyo/composelife/network/di/NetworkBindings$Companion$ProvidesHttpClientMetroFactory"
def clsProvidesHttpClientMetroFactoryCompanion : String :=
  "com/alexvanyo/composelife/network/di/NetworkBindings$Companion$ProvidesHttpClientMetroFactory$Companion"
def clsKtorLoggerAdapter : String :=
  "com/alexvanyo/composelife/network/di/NetworkBindings$Companion$providesHttpClient$1$2$1"

def initNetworkJvmState (slots : List (Nat × NetworkVal))
    (hp : NetworkHeap := {}) (jh : Jvm.JvmHeap NetworkExt := {}) : NetworkState :=
  Jvm.initJvmState slots (.i32 0) hp jh

/-- Helper: check whether `Lazy<HttpClient>` entry `lazyId` is initialized. -/
def NetworkHeap.isLazyInitialized (hp : NetworkHeap) (lazyId : Nat) : Bool :=
  match hp.lazyEntries.find? (fun e => e.1 == lazyId) with
  | some (_, inited, _) => inited
  | none => false

/-- Helper: look up the `HttpClient` id backed by `Lazy<HttpClient>` entry `lazyId`. -/
def NetworkHeap.lazyClientId (hp : NetworkHeap) (lazyId : Nat) : Nat :=
  match hp.lazyEntries.find? (fun e => e.1 == lazyId) with
  | some (_, _, cid) => cid
  | none => 0

/-- Helper: look up the Metro `Provider` target for `provId`. -/
def NetworkHeap.lookupProviderTarget? (hp : NetworkHeap) (provId : Nat) : Option ProviderTarget :=
  match hp.providerTargets.find? (fun e => e.1 == provId) with
  | some (_, t) => some t
  | none => none

def networkIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/network/di/NetworkBindings$Companion$providesHttpClient$1$2$1",
      "io/ktor/client/plugins/logging/Logger"
  | "com/alexvanyo/composelife/network/di/EngineFactoryBindings$Companion$ProvidesEngineFactoryWithConfigBlockMetroFactory",
      "dev/zacsweers/metro/internal/Factory"
  | "com/alexvanyo/composelife/network/di/EngineFactoryBindings$Companion$ProvidesEngineFactoryWithConfigBlockMetroFactory",
      "dev/zacsweers/metro/Provider"
  | "com/alexvanyo/composelife/network/di/NetworkBindings$Companion$ProvidesHttpClientMetroFactory",
      "dev/zacsweers/metro/internal/Factory"
  | "com/alexvanyo/composelife/network/di/NetworkBindings$Companion$ProvidesHttpClientMetroFactory",
      "dev/zacsweers/metro/Provider"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

def networkCheckInstanceOf (cls : String) (v : NetworkVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c ext =>
    match c, ext with
    | "kotlin/Unit", .unit => true
    | "io/ktor/client/engine/HttpClientEngineFactory", .okHttpEngineFactory => true
    | "io/ktor/client/engine/HttpClientEngineFactory", .engineFactory _ => true
    | "io/ktor/client/engine/okhttp/OkHttp", .okHttpEngineFactory => true
    | "kotlin/jvm/functions/Function1", .configBlock _ => true
    | "kotlin/jvm/functions/Function1", .noopConfigLambda => true
    | "kotlin/jvm/functions/Function1", .combinedConfigLambda _ _ => true
    | "kotlin/jvm/functions/Function1", .networkConfigLambda _ _ => true
    | "kotlin/jvm/functions/Function1", .engineConfigLambda _ => true
    | "kotlin/jvm/functions/Function1", .loggingConfigLambda _ => true
    | "kotlin/jvm/functions/Function0", .logMessageLambda _ => true
    | "io/ktor/client/HttpClient", .httpClient _ => true
    | "io/ktor/client/HttpClientConfig", .httpClientConfig _ => true
    | "io/ktor/client/engine/HttpClientEngineConfig", .httpClientEngineConfig _ => true
    | "io/ktor/client/plugins/HttpClientPlugin", .loggingPlugin => true
    | "io/ktor/client/plugins/api/ClientPlugin", .loggingPlugin => true
    | "io/ktor/client/plugins/logging/LoggingConfig", .loggingConfig _ => true
    | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .dispatchers _ => true
    | "kotlinx/coroutines/CoroutineDispatcher", .coroutineDispatcher _ _ => true
    | "com/alexvanyo/composelife/logging/Logger", .appLogger _ => true
    | "kotlin/Lazy", .lazyHttpClient _ => true
    | "dev/zacsweers/metro/Provider", .provider _ => true
    | "java/lang/Object", _ => true
    | _, _ => false) cls v

def networkCheckCast (cls : String) (v : NetworkVal) : Option NetworkVal :=
  Jvm.defaultCheckCast (fun c ext =>
    match c, ext with
    | "kotlin/Unit", .unit => some (.ext ext)
    | "io/ktor/client/engine/HttpClientEngineFactory", .okHttpEngineFactory => some (.ext ext)
    | "io/ktor/client/engine/HttpClientEngineFactory", .engineFactory _ => some (.ext ext)
    | "io/ktor/client/engine/okhttp/OkHttp", .okHttpEngineFactory => some (.ext ext)
    | "kotlin/jvm/functions/Function1", .configBlock _ => some (.ext ext)
    | "kotlin/jvm/functions/Function1", .noopConfigLambda => some (.ext ext)
    | "kotlin/jvm/functions/Function1", .combinedConfigLambda _ _ => some (.ext ext)
    | "kotlin/jvm/functions/Function1", .networkConfigLambda _ _ => some (.ext ext)
    | "kotlin/jvm/functions/Function1", .engineConfigLambda _ => some (.ext ext)
    | "kotlin/jvm/functions/Function1", .loggingConfigLambda _ => some (.ext ext)
    | "kotlin/jvm/functions/Function0", .logMessageLambda _ => some (.ext ext)
    | "io/ktor/client/HttpClient", .httpClient _ => some (.ext ext)
    | "io/ktor/client/HttpClientConfig", .httpClientConfig _ => some (.ext ext)
    | "io/ktor/client/engine/HttpClientEngineConfig", .httpClientEngineConfig _ => some (.ext ext)
    | "io/ktor/client/plugins/HttpClientPlugin", .loggingPlugin => some (.ext ext)
    | "io/ktor/client/plugins/api/ClientPlugin", .loggingPlugin => some (.ext ext)
    | "io/ktor/client/plugins/logging/LoggingConfig", .loggingConfig _ => some (.ext ext)
    | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .dispatchers _ => some (.ext ext)
    | "kotlinx/coroutines/CoroutineDispatcher", .coroutineDispatcher _ _ => some (.ext ext)
    | "com/alexvanyo/composelife/logging/Logger", .appLogger _ => some (.ext ext)
    | "kotlin/Lazy", .lazyHttpClient _ => some (.ext ext)
    | "dev/zacsweers/metro/Provider", .provider _ => some (.ext ext)
    | "java/lang/Object", _ => some (.ext ext)
    | _, _ => none) cls v

/-- Tiny sentinel-only reference equality on `NetworkExt`. -/
def beqRefNetworkExt : NetworkExt → NetworkExt → Option Bool
  | .unit, .unit => some true
  | .okHttpEngineFactory, .okHttpEngineFactory => some true
  | .loggingPlugin, .loggingPlugin => some true
  | .httpClient a, .httpClient b => some (a == b)
  | .lazyHttpClient a, .lazyHttpClient b => some (a == b)
  | _, _ => none

/-- 2-level `invokespecial` dispatcher for `:network` external base hooks. -/
def networkStepInvokeSpecial (st : NetworkState) (cls method desc : String) :
    Sum (Option NetworkState) (Option NetworkVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/lang/IllegalStateException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalStateException" _) =>
        let jh' := st.jvmHeap.writeField addr "message" (.str msg)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokestatic` dispatcher for `:network` external base hooks. -/
def networkStepInvokeStatic (st : NetworkState) (cls method desc : String) :
    Sum (Option NetworkState) (Option NetworkVal) :=
  match cls with
  | "io/ktor/client/HttpClientKt" =>
    match method, desc, st.stack with
    | "HttpClient",
        "(Lio/ktor/client/engine/HttpClientEngineFactory;Lkotlin/jvm/functions/Function1;)Lio/ktor/client/HttpClient;",
        .ext cfgFn :: .ext ef :: rest =>
      let cid := st.heap.nextClientId
      let hp' := { st.heap with
        nextClientId := cid + 1
        createdClients := st.heap.createdClients ++ [(cid, ef, cfgFn)] }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.httpClient cid) :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "io/ktor/client/plugins/logging/LoggingKt" =>
    match method, desc, st.stack with
    | "getLogging", "()Lio/ktor/client/plugins/api/ClientPlugin;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .loggingPlugin :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/logging/Logger" =>
    match method, desc, st.stack with
    | "d$default",
        "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
        _marker :: .i32 mask :: .ext (.logMessageLambda msg) :: .str tag :: _throwable :: .ext (.appLogger lid) :: rest =>
      let hp' := { st.heap with
        loggedMessages := st.heap.loggedMessages ++ [(lid, tag, msg, mask)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokeinterface` dispatcher for `:network` external base hooks. -/
def networkStepInvokeInterface (st : NetworkState) (cls method desc : String) :
    Sum (Option NetworkState) (Option NetworkVal) :=
  match cls with
  | "kotlin/Lazy" =>
    match method, desc, st.stack with
    | "isInitialized", "()Z", .ext (.lazyHttpClient lazyId) :: rest =>
      let inited := st.heap.isLazyInitialized lazyId
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if inited then 1 else 0) :: rest })
    | "getValue", "()Ljava/lang/Object;", .ext (.lazyHttpClient lazyId) :: rest =>
      let cid := st.heap.lazyClientId lazyId
      let hp' := { st.heap with lazyGetValueCalls := st.heap.lazyGetValueCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.httpClient cid) :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "kotlin/jvm/functions/Function1" =>
    match method, desc, st.stack with
    | "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.httpClientConfig cfgId) :: .ext (.configBlock bid) :: rest =>
      let hp' := { st.heap with
        invokedConfigBlocks := st.heap.invokedConfigBlocks ++ [(cfgId, bid)] }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" =>
    match method, desc, st.stack with
    | "IOWithLimitedParallelism", "(I)Lkotlinx/coroutines/CoroutineDispatcher;",
        .i32 parallelism :: .ext (.dispatchers dispId) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.coroutineDispatcher dispId parallelism) :: rest })
    | _, _, _ => .inr none
  | "dev/zacsweers/metro/Provider" =>
    match method, desc, st.stack with
    | "invoke", "()Ljava/lang/Object;", .ext (.provider provId) :: rest =>
      match st.heap.lookupProviderTarget? provId with
      | some (.dispatchers did) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.dispatchers did) :: rest })
      | some (.appLogger lid) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.appLogger lid) :: rest })
      | some (.engineFactoryRef addr) =>
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokevirtual` dispatcher for `:network` external base hooks. -/
def networkStepInvokeVirtual (st : NetworkState) (cls method desc : String) :
    Sum (Option NetworkState) (Option NetworkVal) :=
  match cls with
  | "io/ktor/client/HttpClient" =>
    match method, desc, st.stack with
    | "close", "()V", .ext (.httpClient cid) :: rest =>
      let hp' := { st.heap with closedClientIds := st.heap.closedClientIds ++ [cid] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "io/ktor/client/HttpClientConfig" =>
    match method, desc, st.stack with
    | "engine", "(Lkotlin/jvm/functions/Function1;)V",
        .ext fnExt :: .ext (.httpClientConfig cfgId) :: rest =>
      let hp' := { st.heap with
        engineConfigLambdas := st.heap.engineConfigLambdas ++ [(cfgId, fnExt)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "install", "(Lio/ktor/client/plugins/HttpClientPlugin;Lkotlin/jvm/functions/Function1;)V",
        .ext fnExt :: .ext pluginExt :: .ext (.httpClientConfig cfgId) :: rest =>
      let hp' := { st.heap with
        installedPlugins := st.heap.installedPlugins ++ [(cfgId, pluginExt, fnExt)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "io/ktor/client/engine/HttpClientEngineConfig" =>
    match method, desc, st.stack with
    | "setDispatcher", "(Lkotlinx/coroutines/CoroutineDispatcher;)V",
        .ext (.coroutineDispatcher dispId parallelism) :: .ext (.httpClientEngineConfig ecId) :: rest =>
      let hp' := { st.heap with
        engineDispatchers := st.heap.engineDispatchers ++ [(ecId, dispId, parallelism)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "io/ktor/client/plugins/logging/LoggingConfig" =>
    match method, desc, st.stack with
    | "setLogger", "(Lio/ktor/client/plugins/logging/Logger;)V",
        .heapRef loggerAddr :: .ext (.loggingConfig lcId) :: rest =>
      let hp' := { st.heap with
        loggingLoggers := st.heap.loggingLoggers ++ [(lcId, loggerAddr)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Fast O(1)-length `invokedynamic` dispatcher for all 6 `LambdaMetafactory` sites in `:network`. -/
def networkStepInvokeDynamic (st : NetworkState) (_bsm _name desc : String) :
    Sum (Option NetworkState) (Option NetworkVal) :=
  match desc.utf8ByteSize, st.stack with
  | 34, rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .noopConfigLambda :: rest })
  | 52, .str msg :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.logMessageLambda msg) :: rest })
  | 76, .ext (.appLogger lid) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.loggingConfigLambda lid) :: rest })
  | 96, .ext (.dispatchers did) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.engineConfigLambda did) :: rest })
  | 130, .ext callerBlock :: .heapRef efAddr :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext (.combinedConfigLambda efAddr callerBlock) :: rest })
  | 138, .ext (.appLogger lid) :: .ext (.dispatchers did) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext (.networkConfigLambda did lid) :: rest })
  | _, _ => .inr none

/-- Non-recursive base hooks for `:network` external operations. -/
def networkBaseHooks : Jvm.JvmHooks NetworkExt NetworkHeap where
  isSubtypeOf := networkIsSubtypeOf
  checkInstanceOf := networkCheckInstanceOf
  checkCast := networkCheckCast
  beqRefExt := beqRefNetworkExt
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unit)
    | "io/ktor/client/engine/okhttp/OkHttp", "INSTANCE" => some (.ext .okHttpEngineFactory)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := networkStepInvokeSpecial
  stepInvokeStatic := networkStepInvokeStatic
  stepInvokeInterface := networkStepInvokeInterface
  stepInvokeVirtual := networkStepInvokeVirtual
  stepInvokeDynamic := networkStepInvokeDynamic

end Network.JvmVerification

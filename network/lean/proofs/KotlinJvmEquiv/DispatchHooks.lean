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

namespace Network.KotlinJvmVerification
open Network.JvmVerification
open Network.KotlinJvmBytecode

/-- Execute a void self-lifted callee program and propagate `heap` and `jvmHeap`. -/
def runCalleeVoid (subHooks : Jvm.JvmHooks NetworkExt NetworkHeap) (fuel : Nat)
    (prog : List JvmInstr) (args : List (Nat × NetworkVal)) (st : NetworkState)
    (rest : List NetworkVal) : Sum (Option NetworkState) (Option NetworkVal) :=
  match Jvm.runJvmRes subHooks fuel prog (initNetworkJvmState args st.heap st.jvmHeap) with
  | some (.unit, endSt) =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := endSt.heap
      jvmHeap := endSt.jvmHeap })
  | _ => .inr none

/-- Execute a value-returning self-lifted callee program and propagate `heap` and `jvmHeap`. -/
def runCalleeVal (subHooks : Jvm.JvmHooks NetworkExt NetworkHeap) (fuel : Nat)
    (prog : List JvmInstr) (args : List (Nat × NetworkVal)) (st : NetworkState)
    (rest : List NetworkVal) : Sum (Option NetworkState) (Option NetworkVal) :=
  match Jvm.runJvmRes subHooks fuel prog (initNetworkJvmState args st.heap st.jvmHeap) with
  | some (retVal, endSt) =>
    .inl (some { st with
      pc := st.pc + 1
      stack := retVal :: rest
      heap := endSt.heap
      jvmHeap := endSt.jvmHeap })
  | _ => .inr none

/-- 2-level `invokespecial` dispatcher executing self-lifted `:network` callees via real bytecode. -/
def networkDispatchInvokeSpecial (subHooks : Jvm.JvmHooks NetworkExt NetworkHeap)
    (st : NetworkState) (cls method desc : String) :
    Sum (Option NetworkState) (Option NetworkVal) :=
  match cls with
  | "com/alexvanyo/composelife/network/EngineFactoryWithConfigBlock" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lio/ktor/client/engine/HttpClientEngineFactory;Lkotlin/jvm/functions/Function1;)V",
        blockVal :: efVal :: thisVal :: rest =>
      runCalleeVoid subHooks 25 EngineFactoryWithConfigBlock_init_prog
        [(0, thisVal), (1, efVal), (2, blockVal)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/network/di/EngineFactoryBindings$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", thisVal :: rest =>
      runCalleeVoid subHooks 10 EngineFactoryBindings_Companion_init_prog
        [(0, thisVal)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/network/di/EngineFactoryBindings$Companion$ProvidesEngineFactoryWithConfigBlockMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "()V", thisVal :: rest =>
      runCalleeVoid subHooks 10
        EngineFactoryBindings_Companion_ProvidesEngineFactoryWithConfigBlockMetroFactory_init_prog
        [(0, thisVal)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/network/di/HttpClientLifecycle" =>
    match method, desc, st.stack with
    | "closeHttpClient", "(Lkotlin/Lazy;)V", lazyVal :: thisVal :: rest =>
      runCalleeVoid subHooks 25 HttpClientLifecycle_closeHttpClient_prog
        [(0, thisVal), (1, lazyVal)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/network/di/NetworkBindings$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", thisVal :: rest =>
      runCalleeVoid subHooks 10 NetworkBindings_Companion_init_prog
        [(0, thisVal)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/network/di/NetworkBindings$Companion$ProvidesHttpClientMetroFactory" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
        efProv :: loggerProv :: dispProv :: thisVal :: rest =>
      runCalleeVoid subHooks 25
        NetworkBindings_Companion_ProvidesHttpClientMetroFactory_init_prog
        [(0, thisVal), (1, dispProv), (2, loggerProv), (3, efProv)] st rest
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: efProv :: loggerProv :: dispProv :: thisVal :: rest =>
      runCalleeVoid subHooks 25
        NetworkBindings_Companion_ProvidesHttpClientMetroFactory_init_1_prog
        [(0, thisVal), (1, dispProv), (2, loggerProv), (3, efProv), (4, marker)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/network/di/NetworkBindings$Companion$ProvidesHttpClientMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", thisVal :: rest =>
      runCalleeVoid subHooks 10
        NetworkBindings_Companion_ProvidesHttpClientMetroFactory_Companion_init_prog
        [(0, thisVal)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/network/di/NetworkBindings$Companion$providesHttpClient$1$2$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/logging/Logger;)V", loggerVal :: thisVal :: rest =>
      runCalleeVoid subHooks 15 NetworkBindings_Companion_providesHttpClient_1_2_1_init_prog
        [(0, thisVal), (1, loggerVal)] st rest
    | _, _, _ => .inr none
  | _ => networkStepInvokeSpecial st cls method desc

/-- 2-level `invokestatic` dispatcher executing self-lifted `:network` callees via real bytecode. -/
def networkDispatchInvokeStatic (subHooks : Jvm.JvmHooks NetworkExt NetworkHeap)
    (st : NetworkState) (cls method desc : String) :
    Sum (Option NetworkState) (Option NetworkVal) :=
  match cls with
  | "com/alexvanyo/composelife/network/EngineFactoryWithConfigBlockKt" =>
    match method, desc, st.stack with
    | "HttpClient",
        "(Lcom/alexvanyo/composelife/network/EngineFactoryWithConfigBlock;Lkotlin/jvm/functions/Function1;)Lio/ktor/client/HttpClient;",
        blockVal :: efVal :: rest =>
      runCalleeVal subHooks 30 EngineFactoryWithConfigBlockKt_HttpClient_prog
        [(0, efVal), (1, blockVal)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/network/di/EngineFactoryBindings$Companion$ProvidesEngineFactoryWithConfigBlockMetroFactory" =>
    match method, desc, st.stack with
    | "providesEngineFactoryWithConfigBlock",
        "()Lcom/alexvanyo/composelife/network/EngineFactoryWithConfigBlock;",
        rest =>
      runCalleeVal subHooks 30
        EngineFactoryBindings_Companion_ProvidesEngineFactoryWithConfigBlockMetroFactory_providesEngineFactoryWithConfigBlock_prog
        [] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/network/di/HttpClientLifecycle" =>
    match method, desc, st.stack with
    | "access$closeHttpClient$jd",
        "(Lcom/alexvanyo/composelife/network/di/HttpClientLifecycle;Lkotlin/Lazy;)V",
        lazyVal :: thisVal :: rest =>
      runCalleeVoid subHooks 25 HttpClientLifecycle_access_closeHttpClient_jd_prog
        [(0, thisVal), (1, lazyVal)] st rest
    | _, _, _ => .inr none
  | _ => networkStepInvokeStatic st cls method desc

/-- 2-level `invokevirtual` dispatcher executing self-lifted `:network` callees via real bytecode. -/
def networkDispatchInvokeVirtual (subHooks : Jvm.JvmHooks NetworkExt NetworkHeap)
    (st : NetworkState) (cls method desc : String) :
    Sum (Option NetworkState) (Option NetworkVal) :=
  match cls with
  | "com/alexvanyo/composelife/network/EngineFactoryWithConfigBlock" =>
    match method, desc, st.stack with
    | "getEngineFactory", "()Lio/ktor/client/engine/HttpClientEngineFactory;", thisVal :: rest =>
      runCalleeVal subHooks 10 EngineFactoryWithConfigBlock_getEngineFactory_prog
        [(0, thisVal)] st rest
    | "getBlock", "()Lkotlin/jvm/functions/Function1;", thisVal :: rest =>
      runCalleeVal subHooks 10 EngineFactoryWithConfigBlock_getBlock_prog
        [(0, thisVal)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/network/di/EngineFactoryBindings$Companion" =>
    match method, desc, st.stack with
    | "providesEngineFactoryWithConfigBlock$ComposeLife_network",
        "()Lcom/alexvanyo/composelife/network/EngineFactoryWithConfigBlock;",
        thisVal :: rest =>
      runCalleeVal subHooks 30
        EngineFactoryBindings_Companion_providesEngineFactoryWithConfigBlock_ComposeLife_network_prog
        [(0, thisVal)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/network/di/EngineFactoryBindings$Companion$ProvidesEngineFactoryWithConfigBlockMetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/network/EngineFactoryWithConfigBlock;",
        thisVal :: rest =>
      runCalleeVal subHooks 30
        EngineFactoryBindings_Companion_ProvidesEngineFactoryWithConfigBlockMetroFactory_invoke_prog
        [(0, thisVal)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/network/di/NetworkBindings$Companion" =>
    match method, desc, st.stack with
    | "providesHttpClient$ComposeLife_network",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/logging/Logger;Lcom/alexvanyo/composelife/network/EngineFactoryWithConfigBlock;)Lio/ktor/client/HttpClient;",
        efVal :: loggerVal :: dispVal :: thisVal :: rest =>
      runCalleeVal subHooks 35
        NetworkBindings_Companion_providesHttpClient_ComposeLife_network_prog
        [(0, thisVal), (1, dispVal), (2, loggerVal), (3, efVal)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/network/di/NetworkBindings$Companion$ProvidesHttpClientMetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lio/ktor/client/HttpClient;", thisVal :: rest =>
      runCalleeVal subHooks 40
        NetworkBindings_Companion_ProvidesHttpClientMetroFactory_invoke_prog
        [(0, thisVal)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/network/di/NetworkBindings$Companion$ProvidesHttpClientMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/network/di/NetworkBindings$Companion$ProvidesHttpClientMetroFactory;",
        efProv :: loggerProv :: dispProv :: thisVal :: rest =>
      runCalleeVal subHooks 35
        NetworkBindings_Companion_ProvidesHttpClientMetroFactory_Companion_create_prog
        [(0, thisVal), (1, dispProv), (2, loggerProv), (3, efProv)] st rest
    | "providesHttpClient",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/logging/Logger;Lcom/alexvanyo/composelife/network/EngineFactoryWithConfigBlock;)Lio/ktor/client/HttpClient;",
        efVal :: loggerVal :: dispVal :: thisVal :: rest =>
      runCalleeVal subHooks 40
        NetworkBindings_Companion_ProvidesHttpClientMetroFactory_Companion_providesHttpClient_prog
        [(0, thisVal), (1, dispVal), (2, loggerVal), (3, efVal)] st rest
    | _, _, _ => .inr none
  | _ => networkStepInvokeVirtual st cls method desc

/-- Fuel-bounded recursive dispatch hooks: executes all self-lifted `:network` callees through their
actual lifted JVM bytecode programs up to call depth `d`. -/
def networkDispatchHooks : Nat → Jvm.JvmHooks NetworkExt NetworkHeap
  | 0 => networkBaseHooks
  | d + 1 =>
    let sub := networkDispatchHooks d
    { networkBaseHooks with
      stepInvokeSpecial := networkDispatchInvokeSpecial sub
      stepInvokeStatic := networkDispatchInvokeStatic sub
      stepInvokeVirtual := networkDispatchInvokeVirtual sub }

end Network.KotlinJvmVerification

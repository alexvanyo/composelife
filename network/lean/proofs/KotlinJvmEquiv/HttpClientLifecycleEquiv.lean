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
import ComposeLife.Network.Contract
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.DispatchHooks

namespace Network.KotlinJvmVerification
open Network.JvmVerification
open Network.KotlinJvmBytecode
open ComposeLife.Network.Contract

set_option maxRecDepth 4000

local instance : Jvm.HasDefaultIsZero networkBaseHooks := ⟨rfl⟩
local instance (d : Nat) : Jvm.HasDefaultIsZero (networkDispatchHooks d) := by
  cases d <;> exact ⟨rfl⟩

/-! ### `HttpClientLifecycle` & `HttpClientLifecycle$DefaultImpls` (3 methods) -/

/-- When `httpClient.isInitialized()` is `false`, `HttpClientLifecycle.closeHttpClient` returns
immediately without calling `Lazy.getValue()` (no spurious initialization on shutdown) and
without calling `HttpClient.close()`. -/
theorem httpClientLifecycle_closeHttpClient_uninitialized_equiv
    (selfTag lazyId : Nat) (hp : NetworkHeap) (jh : Jvm.JvmHeap NetworkExt)
    (hUninit : hp.isLazyInitialized lazyId = false) :
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 25 HttpClientLifecycle_closeHttpClient_prog
        (initNetworkJvmState [(0, .ext (.anyRef selfTag)), (1, .ext (.lazyHttpClient lazyId))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.isLazyInitialized lazyId = false ∧
      endSt.heap.lazyGetValueCalls = hp.lazyGetValueCalls ∧
      endSt.heap.closedClientIds = hp.closedClientIds := by
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]
    jvm_auto_step 6
    dsimp only
    rw [hUninit]
    jvm_auto_step
  · exact ⟨hUninit, rfl, rfl⟩

/-- When `httpClient.isInitialized()` is `true`, `HttpClientLifecycle.closeHttpClient` calls
`Lazy.getValue()` once, casts the value to `HttpClient`, and invokes `HttpClient.close()`. -/
theorem httpClientLifecycle_closeHttpClient_initialized_equiv
    (selfTag lazyId : Nat) (hp : NetworkHeap) (jh : Jvm.JvmHeap NetworkExt)
    (hInit : hp.isLazyInitialized lazyId = true) :
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 25 HttpClientLifecycle_closeHttpClient_prog
        (initNetworkJvmState [(0, .ext (.anyRef selfTag)), (1, .ext (.lazyHttpClient lazyId))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.lazyGetValueCalls = hp.lazyGetValueCalls + 1 ∧
      endSt.heap.closedClientIds = hp.closedClientIds ++ [hp.lazyClientId lazyId] := by
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]
    jvm_auto_step 6
    dsimp only
    rw [hInit]
    jvm_auto_step
  · exact ⟨rfl, rfl⟩

private theorem stepInvokeSpecial_closeHttpClient
    (selfTag lazyId : Nat) (hp : NetworkHeap) (jh : Jvm.JvmHeap NetworkExt)
    (subSt : NetworkState)
    (hSub : Jvm.runJvmRes networkBaseHooks 25 HttpClientLifecycle_closeHttpClient_prog
      (initNetworkJvmState [(0, .ext (.anyRef selfTag)), (1, .ext (.lazyHttpClient lazyId))] hp jh) =
      some (.unit, subSt))
    (pc : Nat) (locs : Nat → NetworkVal) :
    Jvm.stepInvokeSpecialGeneric (networkDispatchHooks 1)
      ⟨pc, [.ext (.lazyHttpClient lazyId), .ext (.anyRef selfTag)], locs, jh, hp⟩
      "com/alexvanyo/composelife/network/di/HttpClientLifecycle" "closeHttpClient" "(Lkotlin/Lazy;)V" =
    .inl (some ⟨pc + 1, [], locs, subSt.jvmHeap, subSt.heap⟩) := by
  change runCalleeVoid networkBaseHooks 25 HttpClientLifecycle_closeHttpClient_prog
      [(0, .ext (.anyRef selfTag)), (1, .ext (.lazyHttpClient lazyId))]
      ⟨pc, [.ext (.lazyHttpClient lazyId), .ext (.anyRef selfTag)], locs, jh, hp⟩ [] = _
  unfold runCalleeVoid
  rw [hSub]

private theorem stepInvokeStatic_access_closeHttpClient_jd
    (selfTag lazyId : Nat) (hp : NetworkHeap) (jh : Jvm.JvmHeap NetworkExt)
    (subSt : NetworkState)
    (hSub : Jvm.runJvmRes (networkDispatchHooks 1) 25 HttpClientLifecycle_access_closeHttpClient_jd_prog
      (initNetworkJvmState [(0, .ext (.anyRef selfTag)), (1, .ext (.lazyHttpClient lazyId))] hp jh) =
      some (.unit, subSt))
    (pc : Nat) (locs : Nat → NetworkVal) :
    Jvm.stepInvokeStaticGeneric (networkDispatchHooks 2)
      ⟨pc, [.ext (.lazyHttpClient lazyId), .ext (.anyRef selfTag)], locs, jh, hp⟩
      "com/alexvanyo/composelife/network/di/HttpClientLifecycle" "access$closeHttpClient$jd"
      "(Lcom/alexvanyo/composelife/network/di/HttpClientLifecycle;Lkotlin/Lazy;)V" =
    .inl (some ⟨pc + 1, [], locs, subSt.jvmHeap, subSt.heap⟩) := by
  change runCalleeVoid (networkDispatchHooks 1) 25 HttpClientLifecycle_access_closeHttpClient_jd_prog
      [(0, .ext (.anyRef selfTag)), (1, .ext (.lazyHttpClient lazyId))]
      ⟨pc, [.ext (.lazyHttpClient lazyId), .ext (.anyRef selfTag)], locs, jh, hp⟩ [] = _
  unfold runCalleeVoid
  rw [hSub]

/-- `HttpClientLifecycle.access$closeHttpClient$jd` delegates to `HttpClientLifecycle.closeHttpClient`,
preserving the exact uninitialized-skip semantics via lifted bytecode dispatch. -/
theorem httpClientLifecycle_access_closeHttpClient_jd_uninitialized_equiv
    (selfTag lazyId : Nat) (hp : NetworkHeap) (jh : Jvm.JvmHeap NetworkExt)
    (hUninit : hp.isLazyInitialized lazyId = false) :
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 1) 25 HttpClientLifecycle_access_closeHttpClient_jd_prog
        (initNetworkJvmState [(0, .ext (.anyRef selfTag)), (1, .ext (.lazyHttpClient lazyId))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.isLazyInitialized lazyId = false ∧
      endSt.heap.lazyGetValueCalls = hp.lazyGetValueCalls ∧
      endSt.heap.closedClientIds = hp.closedClientIds := by
  have ⟨subSt, hSub, hU', hGet, hClose⟩ :=
    httpClientLifecycle_closeHttpClient_uninitialized_equiv selfTag lazyId hp jh hUninit
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]
    jvm_auto_step 2
    simp only [List.foldl, setLocal, ↓reduceIte, Nat.reduceEqDiff]
    rw [Jvm.runJvmResFast_invokespecial_step (hooks := networkDispatchHooks 1) (f := 22)
      (stepInvokeSpecial_closeHttpClient selfTag lazyId hp jh subSt hSub 2 _)]
    jvm_auto_step
  · exact ⟨hU', hGet, hClose⟩

/-- `HttpClientLifecycle.access$closeHttpClient$jd` delegates to `HttpClientLifecycle.closeHttpClient`,
preserving the exact initialized-close semantics via lifted bytecode dispatch. -/
theorem httpClientLifecycle_access_closeHttpClient_jd_initialized_equiv
    (selfTag lazyId : Nat) (hp : NetworkHeap) (jh : Jvm.JvmHeap NetworkExt)
    (hInit : hp.isLazyInitialized lazyId = true) :
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 1) 25 HttpClientLifecycle_access_closeHttpClient_jd_prog
        (initNetworkJvmState [(0, .ext (.anyRef selfTag)), (1, .ext (.lazyHttpClient lazyId))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.lazyGetValueCalls = hp.lazyGetValueCalls + 1 ∧
      endSt.heap.closedClientIds = hp.closedClientIds ++ [hp.lazyClientId lazyId] := by
  have ⟨subSt, hSub, hGet, hClose⟩ :=
    httpClientLifecycle_closeHttpClient_initialized_equiv selfTag lazyId hp jh hInit
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]
    jvm_auto_step 2
    simp only [List.foldl, setLocal, ↓reduceIte, Nat.reduceEqDiff]
    rw [Jvm.runJvmResFast_invokespecial_step (hooks := networkDispatchHooks 1) (f := 22)
      (stepInvokeSpecial_closeHttpClient selfTag lazyId hp jh subSt hSub 2 _)]
    jvm_auto_step
  · exact ⟨hGet, hClose⟩

/-- `HttpClientLifecycle$DefaultImpls.closeHttpClient` checks `httpClient` non-null and delegates
through `access$closeHttpClient$jd` to `HttpClientLifecycle.closeHttpClient` (uninitialized case). -/
theorem httpClientLifecycle_DefaultImpls_closeHttpClient_uninitialized_equiv
    (selfTag lazyId : Nat) (hp : NetworkHeap) (jh : Jvm.JvmHeap NetworkExt)
    (hUninit : hp.isLazyInitialized lazyId = false) :
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 2) 25 HttpClientLifecycle_DefaultImpls_closeHttpClient_prog
        (initNetworkJvmState [(0, .ext (.anyRef selfTag)), (1, .ext (.lazyHttpClient lazyId))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.isLazyInitialized lazyId = false ∧
      endSt.heap.lazyGetValueCalls = hp.lazyGetValueCalls ∧
      endSt.heap.closedClientIds = hp.closedClientIds := by
  have ⟨subSt, hSub, hU', hGet, hClose⟩ :=
    httpClientLifecycle_access_closeHttpClient_jd_uninitialized_equiv selfTag lazyId hp jh hUninit
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]
    jvm_auto_step 5
    simp only [List.foldl, setLocal, ↓reduceIte, Nat.reduceEqDiff]
    rw [Jvm.runJvmResFast_invokestatic_step (hooks := networkDispatchHooks 2) (f := 19)
      (stepInvokeStatic_access_closeHttpClient_jd selfTag lazyId hp jh subSt hSub 5 _)]
    jvm_auto_step
  · exact ⟨hU', hGet, hClose⟩

/-- `HttpClientLifecycle$DefaultImpls.closeHttpClient` checks `httpClient` non-null and delegates
through `access$closeHttpClient$jd` to `HttpClientLifecycle.closeHttpClient` (initialized case). -/
theorem httpClientLifecycle_DefaultImpls_closeHttpClient_initialized_equiv
    (selfTag lazyId : Nat) (hp : NetworkHeap) (jh : Jvm.JvmHeap NetworkExt)
    (hInit : hp.isLazyInitialized lazyId = true) :
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 2) 25 HttpClientLifecycle_DefaultImpls_closeHttpClient_prog
        (initNetworkJvmState [(0, .ext (.anyRef selfTag)), (1, .ext (.lazyHttpClient lazyId))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.lazyGetValueCalls = hp.lazyGetValueCalls + 1 ∧
      endSt.heap.closedClientIds = hp.closedClientIds ++ [hp.lazyClientId lazyId] := by
  have ⟨subSt, hSub, hGet, hClose⟩ :=
    httpClientLifecycle_access_closeHttpClient_jd_initialized_equiv selfTag lazyId hp jh hInit
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]
    jvm_auto_step 5
    simp only [List.foldl, setLocal, ↓reduceIte, Nat.reduceEqDiff]
    rw [Jvm.runJvmResFast_invokestatic_step (hooks := networkDispatchHooks 2) (f := 19)
      (stepInvokeStatic_access_closeHttpClient_jd selfTag lazyId hp jh subSt hSub 5 _)]
    jvm_auto_step
  · exact ⟨hGet, hClose⟩

/-- Discharges the exported `ComposeLife.Network.Contract.HttpClientLifecycleContract` directly
against the compiled JVM bytecode of `HttpClientLifecycle.closeHttpClient(Lazy<HttpClient>)`. -/
theorem httpClientLifecycle_contract_discharged :
    HttpClientLifecycleContract
      NetworkHeap.isLazyInitialized
      NetworkHeap.lazyGetValueCalls
      NetworkHeap.closedClientIds
      NetworkHeap.lazyClientId
      (fun lazyId hp =>
        match Jvm.runJvmRes networkBaseHooks 25 HttpClientLifecycle_closeHttpClient_prog
            (initNetworkJvmState [(0, .ext (.anyRef 0)), (1, .ext (.lazyHttpClient lazyId))] hp {}) with
        | some (.unit, endSt) => some endSt.heap
        | _ => none) := by
  refine ⟨?_, ?_⟩
  · intro lazyId hp hUninit
    obtain ⟨endSt, hRun, hU', hGet, hClose⟩ :=
      httpClientLifecycle_closeHttpClient_uninitialized_equiv 0 lazyId hp {} hUninit
    exact ⟨endSt.heap, by rw [hRun], hU', hGet, hClose⟩
  · intro lazyId hp hInit
    obtain ⟨endSt, hRun, hGet, hClose⟩ :=
      httpClientLifecycle_closeHttpClient_initialized_equiv 0 lazyId hp {} hInit
    exact ⟨endSt.heap, by rw [hRun], hGet, hClose⟩

end Network.KotlinJvmVerification

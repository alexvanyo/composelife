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

set_option maxRecDepth 6000

local instance : Jvm.HasDefaultIsZero networkBaseHooks := ⟨rfl⟩
local instance (d : Nat) : Jvm.HasDefaultIsZero (networkDispatchHooks d) := by
  cases d <;> exact ⟨rfl⟩

/-! ### `EngineFactoryWithConfigBlock` (3 methods) -/

/-- `EngineFactoryWithConfigBlock.<init>` checks parameters non-null and stores `engineFactory`
and `block` in fields. -/
theorem engineFactoryWithConfigBlock_init_equiv (efId blockId : Nat) (hp : NetworkHeap) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsEngineFactoryWithConfigBlock [])).2
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 25 EngineFactoryWithConfigBlock_init_prog
        (initNetworkJvmState
          [(0, .heapRef 0), (1, .ext (.engineFactory efId)), (2, .ext (.configBlock blockId))]
          hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "engineFactory" = some (.ext (.engineFactory efId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "block" = some (.ext (.configBlock blockId)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-- `EngineFactoryWithConfigBlock.getEngineFactory()` returns the stored `engineFactory` field. -/
theorem engineFactoryWithConfigBlock_getEngineFactory_equiv (efId : Nat) (hp : NetworkHeap) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsEngineFactoryWithConfigBlock
        [("engineFactory", .ext (.engineFactory efId))])).2
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 10 EngineFactoryWithConfigBlock_getEngineFactory_prog
        (initNetworkJvmState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.engineFactory efId), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step

/-- `EngineFactoryWithConfigBlock.getBlock()` returns the stored `block` field. -/
theorem engineFactoryWithConfigBlock_getBlock_equiv (blockId : Nat) (hp : NetworkHeap) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsEngineFactoryWithConfigBlock
        [("block", .ext (.configBlock blockId))])).2
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 10 EngineFactoryWithConfigBlock_getBlock_prog
        (initNetworkJvmState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.configBlock blockId), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step

/-! ### `EngineFactoryWithConfigBlockKt` (2 methods) -/

/-- `EngineFactoryWithConfigBlockKt.HttpClient` reads `engineFactory` via `getEngineFactory()`,
wraps `(engineFactoryWithConfig, block)` into the combined config lambda, and constructs the
Ktor `HttpClient` via `HttpClientKt.HttpClient`. -/
theorem engineFactoryWithConfigBlockKt_HttpClient_equiv (efId baseBlockId callerBlockId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsEngineFactoryWithConfigBlock
        [("engineFactory", .ext (.engineFactory efId)),
         ("block", .ext (.configBlock baseBlockId))])).2
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 1) 30 EngineFactoryWithConfigBlockKt_HttpClient_prog
        (initNetworkJvmState
          [(0, .heapRef 0), (1, .ext (.configBlock callerBlockId))] {} jh0) =
        some (.ext (.httpClient 0), endSt) ∧
      endSt.heap.createdClients =
        [(0, .engineFactory efId, .combinedConfigLambda 0 (.configBlock callerBlockId))] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `EngineFactoryWithConfigBlockKt.HttpClient$lambda$0` invokes `engineFactoryWithConfig.block`
FIRST and the caller `block` SECOND on the same `HttpClientConfig`, then returns `Unit.INSTANCE`. -/
theorem engineFactoryWithConfigBlockKt_HttpClient_lambda_0_equiv
    (baseBlockId callerBlockId cfgId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsEngineFactoryWithConfigBlock
        [("block", .ext (.configBlock baseBlockId))])).2
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 1) 30 EngineFactoryWithConfigBlockKt_HttpClient_lambda_0_prog
        (initNetworkJvmState
          [(0, .heapRef 0),
           (1, .ext (.configBlock callerBlockId)),
           (2, .ext (.httpClientConfig cfgId))] {} jh0) =
        some (.ext .unit, endSt) ∧
      endSt.heap.invokedConfigBlocks = [(cfgId, baseBlockId), (cfgId, callerBlockId)] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### `EngineFactoryBindings` & `EngineFactoryBindings$Companion` (5 methods) -/

/-- `EngineFactoryBindings$Companion.<init>` initializes cleanly. -/
theorem engineFactoryBindings_Companion_init_equiv (hp : NetworkHeap) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsEngineFactoryBindingsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 10 EngineFactoryBindings_Companion_init_prog
        (initNetworkJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step

/-- `EngineFactoryBindings$Companion.<clinit>` allocates the singleton and stores `$$INSTANCE`. -/
theorem engineFactoryBindings_Companion_clinit_equiv (hp : NetworkHeap) :
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 1) 15 EngineFactoryBindings_Companion_clinit_prog
        (initNetworkJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsEngineFactoryBindingsCompanion "$$INSTANCE" =
        some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `EngineFactoryBindings.<clinit>` copies `EngineFactoryBindings$Companion.$$INSTANCE` into
`EngineFactoryBindings.Companion`. -/
theorem engineFactoryBindings_clinit_equiv (hp : NetworkHeap) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsEngineFactoryBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsEngineFactoryBindingsCompanion "$$INSTANCE" (.heapRef 0)
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 10 EngineFactoryBindings_clinit_prog
        (initNetworkJvmState [] hp jh1) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsEngineFactoryBindings "Companion" = some (.heapRef 0) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `EngineFactoryBindings$Companion.providesEngineFactoryWithConfigBlock$lambda$0` validates the
receiver non-null and returns `Unit.INSTANCE` with no side effects. -/
theorem engineFactoryBindings_Companion_providesEngineFactory_lambda_0_equiv
    (cfgId : Nat) (hp : NetworkHeap) :
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 10
        EngineFactoryBindings_Companion_providesEngineFactoryWithConfigBlock_lambda_0_prog
        (initNetworkJvmState [(0, .ext (.httpClientConfig cfgId))] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap = hp := by
  jvm_prove

/-- `EngineFactoryBindings$Companion.providesEngineFactoryWithConfigBlock$ComposeLife_network`
constructs an `EngineFactoryWithConfigBlock` backed by `OkHttp.INSTANCE` and the no-op config
lambda via real lifted `<init>` bytecode. -/
theorem engineFactoryBindings_Companion_providesEngineFactory_equiv (hp : NetworkHeap) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsEngineFactoryBindingsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 1) 25
        EngineFactoryBindings_Companion_providesEngineFactoryWithConfigBlock_ComposeLife_network_prog
        (initNetworkJvmState [(0, .heapRef 0)] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "engineFactory" = some (.ext .okHttpEngineFactory) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "block" = some (.ext .noopConfigLambda) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-! ### `EngineFactoryBindings$Companion$ProvidesEngineFactoryWithConfigBlockMetroFactory` (6 methods) -/

/-- Canonical heap with `EngineFactoryBindings$Companion.$$INSTANCE` (addr 0) and
`ProvidesEngineFactoryWithConfigBlockMetroFactory.INSTANCE` (addr 1) initialized. -/
def mkEngineFactoryMetroHeap : Jvm.JvmHeap NetworkExt :=
  let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
    (.instance clsEngineFactoryBindingsCompanion [])).2
  let jh1 := (jh0.allocFast (.instance clsProvidesEngineFactoryMetroFactory [])).2
  let jh2 := jh1.setStatic clsEngineFactoryBindingsCompanion "$$INSTANCE" (.heapRef 0)
  jh2.setStatic clsProvidesEngineFactoryMetroFactory "INSTANCE" (.heapRef 1)

theorem providesEngineFactoryMetroFactory_init_equiv (hp : NetworkHeap) :
    let jh0 := (({} : Jvm.JvmHeap NetworkExt).allocFast
      (.instance clsProvidesEngineFactoryMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 10
        EngineFactoryBindings_Companion_ProvidesEngineFactoryWithConfigBlockMetroFactory_init_prog
        (initNetworkJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step

theorem providesEngineFactoryMetroFactory_clinit_equiv (hp : NetworkHeap) :
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 1) 15
        EngineFactoryBindings_Companion_ProvidesEngineFactoryWithConfigBlockMetroFactory_clinit_prog
        (initNetworkJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsProvidesEngineFactoryMetroFactory "INSTANCE" =
        some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `ProvidesEngineFactoryWithConfigBlockMetroFactory.create()` returns singleton `INSTANCE`. -/
theorem providesEngineFactoryMetroFactory_create_equiv (hp : NetworkHeap) :
    ∃ endSt,
      Jvm.runJvmRes networkBaseHooks 10
        EngineFactoryBindings_Companion_ProvidesEngineFactoryWithConfigBlockMetroFactory_create_prog
        (initNetworkJvmState [] hp mkEngineFactoryMetroHeap) =
        some (.heapRef 1, endSt) := by
  dsimp only [mkEngineFactoryMetroHeap]
  jvm_to_fast
  dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step

/-- Static `ProvidesEngineFactoryWithConfigBlockMetroFactory.providesEngineFactoryWithConfigBlock()`
constructs the exact `EngineFactoryWithConfigBlock(OkHttp, {})` target via real lifted bytecode. -/
theorem providesEngineFactoryMetroFactory_provides_equiv (hp : NetworkHeap) :
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 2) 20
        EngineFactoryBindings_Companion_ProvidesEngineFactoryWithConfigBlockMetroFactory_providesEngineFactoryWithConfigBlock_prog
        (initNetworkJvmState [] hp mkEngineFactoryMetroHeap) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "engineFactory" = some (.ext .okHttpEngineFactory) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "block" = some (.ext .noopConfigLambda) := by
  dsimp only [mkEngineFactoryMetroHeap]
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-- `ProvidesEngineFactoryWithConfigBlockMetroFactory.invoke()` executes end-to-end through all
lifted callees to return `EngineFactoryWithConfigBlock(OkHttp, {})`. -/
theorem providesEngineFactoryMetroFactory_invoke_equiv (hp : NetworkHeap) :
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 3) 20
        EngineFactoryBindings_Companion_ProvidesEngineFactoryWithConfigBlockMetroFactory_invoke_prog
        (initNetworkJvmState [(0, .heapRef 1)] hp mkEngineFactoryMetroHeap) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "engineFactory" = some (.ext .okHttpEngineFactory) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "block" = some (.ext .noopConfigLambda) := by
  dsimp only [mkEngineFactoryMetroHeap]
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-- Bridge `ProvidesEngineFactoryWithConfigBlockMetroFactory.invoke()Ljava/lang/Object;` delegates
to `invoke()`, constructing `EngineFactoryWithConfigBlock(OkHttp, {})`. -/
theorem providesEngineFactoryMetroFactory_invoke_bridge_equiv (hp : NetworkHeap) :
    ∃ endSt,
      Jvm.runJvmRes (networkDispatchHooks 4) 20
        EngineFactoryBindings_Companion_ProvidesEngineFactoryWithConfigBlockMetroFactory_invoke_1_prog
        (initNetworkJvmState [(0, .heapRef 1)] hp mkEngineFactoryMetroHeap) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "engineFactory" = some (.ext .okHttpEngineFactory) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "block" = some (.ext .noopConfigLambda) := by
  dsimp only [mkEngineFactoryMetroHeap]
  jvm_to_fast
  · dsimp only [initNetworkJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

end Network.KotlinJvmVerification

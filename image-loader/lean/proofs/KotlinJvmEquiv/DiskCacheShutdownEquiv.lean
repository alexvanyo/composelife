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
import Jvm.Coroutines
import JvmSemantics
import ComposeLife.ImageLoader.Contract
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.DispatchHooks
import proofs.KotlinJvmEquiv.LifecycleAndCaches

namespace ImageLoader.KotlinJvmVerification
open ImageLoader.JvmVerification
open ImageLoader.KotlinJvmBytecode

set_option maxRecDepth 8000

local instance : Jvm.HasDefaultIsZero imageLoaderBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero imageLoaderL1Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero imageLoaderL2Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero imageLoaderL3Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero imageLoaderL4Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero imageLoaderDispatchHooks := ⟨rfl⟩

/-! ### `ProvidesDiskCacheShutdownIntoUpdatableMetroFactory` & Binding Companion (11 methods) -/

theorem imageLoaderDiskCacheBindings_providesShutdownUpdatable_equiv
    (dcId ioId mainId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderDiskCacheBindingsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 25
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_ComposeLife_image_loader_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.lazyDiskCache dcId)), (2, .ext (.dispatchers ioId mainId))]
          hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$dispatchers" =
        some (.ext (.dispatchers ioId mainId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$diskCache" =
        some (.ext (.lazyDiskCache dcId)) ∧
      endSt.heap.diskCacheGetCount = hp.diskCacheGetCount := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl⟩

theorem providesDiskCacheShutdownMetroFactory_companion_init_equiv (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesDiskCacheShutdownMetroFactoryCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheShutdownIntoUpdatableMetroFactory_Companion_init_prog
        (initImageLoaderJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem providesDiskCacheShutdownMetroFactory_clinit_equiv (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 15
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheShutdownIntoUpdatableMetroFactory_clinit_prog
        (initImageLoaderJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsProvidesDiskCacheShutdownMetroFactory "Companion" =
        some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesDiskCacheShutdownMetroFactory_init_equiv (dcProv dispProv : Nat)
    (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesDiskCacheShutdownMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 20
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheShutdownIntoUpdatableMetroFactory_init_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.provider dcProv)), (2, .ext (.provider dispProv))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "diskCache" = some (.ext (.provider dcProv)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.provider dispProv)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem providesDiskCacheShutdownMetroFactory_init_1_equiv (dcProv dispProv : Nat)
    (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesDiskCacheShutdownMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 20
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheShutdownIntoUpdatableMetroFactory_init_1_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.provider dcProv)), (2, .ext (.provider dispProv)), (3, .null)]
          hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "diskCache" = some (.ext (.provider dcProv)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.provider dispProv)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem providesDiskCacheShutdownMetroFactory_companion_create_equiv (dcProv dispProv : Nat)
    (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesDiskCacheShutdownMetroFactoryCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL2Hooks 30
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheShutdownIntoUpdatableMetroFactory_Companion_create_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.provider dcProv)), (2, .ext (.provider dispProv))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "diskCache" = some (.ext (.provider dcProv)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.provider dispProv)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem providesDiskCacheShutdownMetroFactory_create_equiv (dcProv dispProv : Nat)
    (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesDiskCacheShutdownMetroFactoryCompanion [])).2
    let jh1 := jh0.setStatic clsProvidesDiskCacheShutdownMetroFactory "Companion" (.heapRef 0)
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL3Hooks 30
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheShutdownIntoUpdatableMetroFactory_create_prog
        (initImageLoaderJvmState [(0, .ext (.provider dcProv)), (1, .ext (.provider dispProv))]
          hp jh1) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "diskCache" = some (.ext (.provider dcProv)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.provider dispProv)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem providesDiskCacheShutdownMetroFactory_companion_provides_equiv
    (dcId ioId mainId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderDiskCacheBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderDiskCacheBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesDiskCacheShutdownMetroFactoryCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL2Hooks 25
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheShutdownIntoUpdatableMetroFactory_Companion_providesDiskCacheShutdownIntoUpdatable_prog
        (initImageLoaderJvmState
          [(0, .heapRef 1), (1, .ext (.lazyDiskCache dcId)), (2, .ext (.dispatchers ioId mainId))]
          hp jh2) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$diskCache" = some (.ext (.lazyDiskCache dcId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$dispatchers" =
        some (.ext (.dispatchers ioId mainId)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem providesDiskCacheShutdownMetroFactory_provides_equiv
    (dcId ioId mainId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderDiskCacheBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderDiskCacheBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesDiskCacheShutdownMetroFactoryCompanion [])).2
    let jh3 := jh2.setStatic clsProvidesDiskCacheShutdownMetroFactory "Companion" (.heapRef 1)
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL3Hooks 25
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheShutdownIntoUpdatableMetroFactory_providesDiskCacheShutdownIntoUpdatable_prog
        (initImageLoaderJvmState
          [(0, .ext (.lazyDiskCache dcId)), (1, .ext (.dispatchers ioId mainId))] hp jh3) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$diskCache" = some (.ext (.lazyDiskCache dcId)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesDiskCacheShutdownMetroFactory_invoke_equiv (dcId ioId mainId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderDiskCacheBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderDiskCacheBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesDiskCacheShutdownMetroFactoryCompanion [])).2
    let jh3 := jh2.setStatic clsProvidesDiskCacheShutdownMetroFactory "Companion" (.heapRef 1)
    let jh4 := (jh3.allocFast (.instance clsProvidesDiskCacheShutdownMetroFactory
      [("diskCache", .ext (.provider 0)), ("dispatchers", .ext (.provider 1))])).2
    let hp0 : ImageLoaderHeap :=
      { providerValues := [(0, .diskCache dcId), (1, .dispatchers ioId mainId)] }
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL3Hooks 30
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheShutdownIntoUpdatableMetroFactory_invoke_prog
        (initImageLoaderJvmState [(0, .heapRef 2)] hp0 jh4) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "$diskCache" = some (.ext (.lazyDiskCache dcId)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "$dispatchers" =
        some (.ext (.dispatchers ioId mainId)) ∧
      endSt.heap.diskCacheGetCount = 0 := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl⟩

theorem providesDiskCacheShutdownMetroFactory_invoke_1_equiv (dcId ioId mainId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderDiskCacheBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderDiskCacheBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesDiskCacheShutdownMetroFactoryCompanion [])).2
    let jh3 := jh2.setStatic clsProvidesDiskCacheShutdownMetroFactory "Companion" (.heapRef 1)
    let jh4 := (jh3.allocFast (.instance clsProvidesDiskCacheShutdownMetroFactory
      [("diskCache", .ext (.provider 0)), ("dispatchers", .ext (.provider 1))])).2
    let hp0 : ImageLoaderHeap :=
      { providerValues := [(0, .diskCache dcId), (1, .dispatchers ioId mainId)] }
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL4Hooks 30
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheShutdownIntoUpdatableMetroFactory_invoke_1_prog
        (initImageLoaderJvmState [(0, .heapRef 2)] hp0 jh4) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "$diskCache" = some (.ext (.lazyDiskCache dcId)) ∧
      endSt.heap.diskCacheGetCount = 0 := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-! ### Disk-Cache Shutdown `Updatable` Implementation & Coroutines (9 methods) -/

theorem diskCacheShutdownUpdatable_init_equiv (ioId mainId dcId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsDiskCacheShutdownUpdatable [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 20
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_init_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.dispatchers ioId mainId)), (2, .ext (.lazyDiskCache dcId))]
          hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$dispatchers" =
        some (.ext (.dispatchers ioId mainId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$diskCache" =
        some (.ext (.lazyDiskCache dcId)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-- Calling `update(cont)` on the disk-cache shutdown `Updatable` allocates its `$update$1`
continuation and `$update$2` suspend lambda, dispatches `withContext(dispatchers.IO, ...)`,
and suspends with `COROUTINE_SUSPENDED` (`label = 1`). -/
theorem diskCacheShutdownUpdatable_update_dispatches_io_and_suspends
    (ioId mainId dcId contId : Nat) (hp : ImageLoaderHeap)
    (hsusp : hp.withContextSuspends = true) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsDiskCacheShutdownUpdatable
        [("$dispatchers", .ext (.dispatchers ioId mainId)),
         ("$diskCache", .ext (.lazyDiskCache dcId))])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 80
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_prog
        (initImageLoaderJvmState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      endSt.heap.withContextCount = hp.withContextCount + 1 ∧
      endSt.heap.lastWithContextCtxId = some ioId ∧
      endSt.heap.lastWithContextFnAddr = some 2 ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$diskCache" = some (.ext (.lazyDiskCache dcId)) := by
  rcases hp with ⟨li, lic, isc, lsi, mgc, dgc, dsc, lsd, nmc, bmc, ndc, bdc, nil, bil, nreg, rk,
    pv, ss, nit, its, nli, al, wcs, wcc, lwcc, lwcf, acs, acc⟩
  dsimp only at hsusp; subst hsusp
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- If `withContext` in `update()` ever resumes with a normal value (`Nothing` cannot return
normally), `update()` throws `KotlinNothingValueException`. -/
theorem diskCacheShutdownUpdatable_update_resume_normal_throws_nothing
    (ioId mainId dcId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsDiskCacheShutdownUpdatable
        [("$dispatchers", .ext (.dispatchers ioId mainId)),
         ("$diskCache", .ext (.lazyDiskCache dcId))])).2
    let jh1 := (jh0.allocFast
      (.instance clsDiskCacheShutdownUpdateCont
        [("this$0", .heapRef 0), ("label", .i32 (1 ||| 2147483648)), ("result", .ext .unit)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers imageLoaderL1Hooks [] imageLoaderThrowHook 80
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_prog
        (initImageLoaderJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) =
        some (.thrown (.heapRef 2), endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance "kotlin/KotlinNothingValueException" []) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem diskCacheShutdownUpdate_1_init_equiv (contId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsDiskCacheShutdownUpdatable [])).2
    let jh1 := (jh0.allocFast (.instance clsDiskCacheShutdownUpdateCont [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 20
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_1_init_prog
        (initImageLoaderJvmState
          [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.continuation contId))] hp jh1) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "this$0" = some (.heapRef 0) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem diskCacheShutdownUpdate_1_invokeSuspend_equiv
    (ioId mainId dcId : Nat) (hp : ImageLoaderHeap) (hsusp : hp.withContextSuspends = true) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsDiskCacheShutdownUpdatable
        [("$dispatchers", .ext (.dispatchers ioId mainId)),
         ("$diskCache", .ext (.lazyDiskCache dcId))])).2
    let jh1 := (jh0.allocFast
      (.instance clsDiskCacheShutdownUpdateCont [("this$0", .heapRef 0), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL2Hooks 30
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_1_invokeSuspend_prog
        (initImageLoaderJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      endSt.heap.withContextCount = hp.withContextCount + 1 := by
  rcases hp with ⟨li, lic, isc, lsi, mgc, dgc, dsc, lsd, nmc, bmc, ndc, bdc, nil, bil, nreg, rk,
    pv, ss, nit, its, nli, al, wcs, wcc, lwcc, lwcf, acs, acc⟩
  dsimp only at hsusp; subst hsusp
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem diskCacheShutdownUpdate_2_init_equiv (dcId contId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsDiskCacheShutdownUpdateBody [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 20
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_init_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.lazyDiskCache dcId)), (2, .ext (.continuation contId))]
          hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$diskCache" = some (.ext (.lazyDiskCache dcId)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem diskCacheShutdownUpdate_2_create_equiv (dcId scopeId contId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsDiskCacheShutdownUpdateBody [("$diskCache", .ext (.lazyDiskCache dcId))])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 20
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_create_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$diskCache" = some (.ext (.lazyDiskCache dcId)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- Entering the `withContext(dispatchers.IO)` body (`$update$2.invokeSuspend` at `label = 0`)
evaluates `val cache = diskCache.value`, saves `cache` in `L$0`, transitions `label` `0 → 1`,
calls `awaitCancellation()`, and suspends with `COROUTINE_SUSPENDED` without shutting down the
disk cache prematurely. -/
theorem diskCacheShutdownUpdate_2_invokeSuspend_suspends (dcId : Nat) (hp : ImageLoaderHeap)
    (hsusp : hp.awaitCancellationSuspends = true) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsDiskCacheShutdownUpdateBody
        [("$diskCache", .ext (.lazyDiskCache dcId)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers imageLoaderBaseHooks
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_invokeSuspend_handlers
        imageLoaderThrowHook 40
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_invokeSuspend_prog
        (initImageLoaderJvmState [(0, .heapRef 0), (1, .ext .unit)] hp jh0) =
        some (.returned (.ext .coroutineSuspended), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$0" = some (.ext (.diskCache dcId)) ∧
      endSt.heap.diskCacheGetCount = hp.diskCacheGetCount + 1 ∧
      endSt.heap.awaitCancellationCount = hp.awaitCancellationCount + 1 ∧
      endSt.heap.diskCacheShutdownCount = hp.diskCacheShutdownCount := by
  rcases hp with ⟨li, lic, isc, lsi, mgc, dgc, dsc, lsd, nmc, bmc, ndc, bdc, nil, bil, nreg, rk,
    pv, ss, nit, its, nli, al, wcs, wcc, lwcc, lwcf, acs, acc⟩
  dsimp only at hsusp; subst hsusp
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Cancelling `$update$2.invokeSuspend` while suspended at `awaitCancellation()` (`label = 1`)
delivers `CancellationException` via `ResultKt.throwOnFailure` into the lifted JVM exception table
(`..._update_2_invokeSuspend_handlers`), executes the `finally` block invoking
`cache.shutdown()` (`diskCacheShutdownCount + 1`, `lastShutdownDiskCacheId = some dcId`), and
rethrows `CancellationException`. -/
theorem diskCacheShutdownUpdate_2_cancellation_shuts_down_diskCache (dcId : Nat)
    (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsDiskCacheShutdownUpdateBody
        [("$diskCache", .ext (.lazyDiskCache dcId)),
         ("L$0", .ext (.diskCache dcId)),
         ("label", .i32 1)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers imageLoaderBaseHooks
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_invokeSuspend_handlers
        imageLoaderThrowHook 40
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_invokeSuspend_prog
        (initImageLoaderJvmState [(0, .heapRef 0), (1, .ext (.resultFailure .cancelEx))] hp jh0) =
        some (.thrown (.ext .cancelEx), endSt) ∧
      endSt.heap.diskCacheShutdownCount = hp.diskCacheShutdownCount + 1 ∧
      endSt.heap.lastShutdownDiskCacheId = some dcId := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-- Even if `awaitCancellation()` unexpectedly returned normally (`awaitCancellationSuspends = false`),
the `KotlinNothingValueException` is STILL intercepted by the lifted `finally` handler so
`cache.shutdown()` STILL executes before rethrowing `KotlinNothingValueException`. -/
theorem diskCacheShutdownUpdate_2_abnormal_return_still_shuts_down_diskCache (dcId : Nat)
    (hp : ImageLoaderHeap) (hNoSusp : hp.awaitCancellationSuspends = false) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsDiskCacheShutdownUpdateBody
        [("$diskCache", .ext (.lazyDiskCache dcId)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers imageLoaderBaseHooks
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_invokeSuspend_handlers
        imageLoaderThrowHook 60
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_invokeSuspend_prog
        (initImageLoaderJvmState [(0, .heapRef 0), (1, .ext .unit)] hp jh0) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance "kotlin/KotlinNothingValueException" []) ∧
      endSt.heap.diskCacheShutdownCount = hp.diskCacheShutdownCount + 1 ∧
      endSt.heap.lastShutdownDiskCacheId = some dcId := by
  rcases hp with ⟨li, lic, isc, lsi, mgc, dgc, dsc, lsd, nmc, bmc, ndc, bdc, nil, bil, nreg, rk,
    pv, ss, nit, its, nli, al, wcs, wcc, lwcc, lwcf, acs, acc⟩
  dsimp only at hNoSusp; subst hNoSusp
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl⟩

theorem diskCacheShutdownUpdate_2_invoke_equiv (dcId scopeId contId : Nat) (hp : ImageLoaderHeap)
    (hsusp : hp.awaitCancellationSuspends = true) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsDiskCacheShutdownUpdateBody [("$diskCache", .ext (.lazyDiskCache dcId))])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL2Hooks 25
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_invoke_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.diskCacheGetCount = hp.diskCacheGetCount + 1 ∧
      endSt.heap.diskCacheShutdownCount = hp.diskCacheShutdownCount := by
  rcases hp with ⟨li, lic, isc, lsi, mgc, dgc, dsc, lsd, nmc, bmc, ndc, bdc, nil, bil, nreg, rk,
    pv, ss, nit, its, nli, al, wcs, wcc, lwcc, lwcf, acs, acc⟩
  dsimp only at hsusp; subst hsusp
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem diskCacheShutdownUpdate_2_invoke_1_equiv (dcId scopeId contId : Nat) (hp : ImageLoaderHeap)
    (hsusp : hp.awaitCancellationSuspends = true) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsDiskCacheShutdownUpdateBody [("$diskCache", .ext (.lazyDiskCache dcId))])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL3Hooks 25
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_invoke_1_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.diskCacheGetCount = hp.diskCacheGetCount + 1 ∧
      endSt.heap.diskCacheShutdownCount = hp.diskCacheShutdownCount := by
  rcases hp with ⟨li, lic, isc, lsi, mgc, dgc, dsc, lsd, nmc, bmc, ndc, bdc, nil, bil, nreg, rk,
    pv, ss, nit, its, nli, al, wcs, wcc, lwcc, lwcf, acs, acc⟩
  dsimp only at hsusp; subst hsusp
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-! ### Exported Cross-Module Contract Discharges (`ComposeLife.ImageLoader.Contract`) -/

private def contractInvokeShutdownImageLoader (ilId : Nat) (hp : ImageLoaderHeap) :
    Option ImageLoaderHeap :=
  (Jvm.runJvmRes imageLoaderBaseHooks 25 ImageLoaderLifecycle_shutdownImageLoader_prog
    (initImageLoaderJvmState [(0, .ext (.anyRef 0)), (1, .ext (.lazyImageLoader ilId))] hp {})).map
    (fun (_, st) => st.heap)

/-- Discharges `ComposeLife.ImageLoader.Contract.ImageLoaderLifecycleContract` directly from the
lifted JVM bytecode proofs for `ImageLoaderLifecycle.shutdownImageLoader`. -/
theorem imageLoaderLifecycle_contract_discharge (ilId : Nat) :
    ComposeLife.ImageLoader.Contract.ImageLoaderLifecycleContract
      (Heap := ImageLoaderHeap)
      (isInitializedOf := fun hp => hp.lazyImageLoaderInitialized)
      (initCountOf := fun hp => hp.lazyImageLoaderInitCount)
      (shutdownCountOf := fun hp => hp.imageLoaderShutdownCount)
      (invokeShutdownImageLoader := contractInvokeShutdownImageLoader ilId) := by
  refine { uninitializedSkipsShutdown := ?_, initializedShutsDown := ?_ }
  · intro hp hUninit
    obtain ⟨endSt, hrun, hStill, hInit, hShut⟩ :=
      imageLoaderLifecycle_shutdown_uninitialized_skips_init_and_shutdown 0 ilId hp hUninit
    refine ⟨endSt.heap, ?_, hStill, hInit, hShut⟩
    unfold contractInvokeShutdownImageLoader
    rw [hrun]; rfl
  · intro hp hInit
    obtain ⟨endSt, hrun, _, hInitCnt, hShutCnt, _⟩ :=
      imageLoaderLifecycle_shutdown_initialized_shuts_down 0 ilId hp hInit
    refine ⟨endSt.heap, ?_, hInitCnt, hShutCnt⟩
    unfold contractInvokeShutdownImageLoader
    rw [hrun]; rfl

private def contractInvokeDiskCacheUpdateEnter (ioId mainId dcId : Nat) (hp : ImageLoaderHeap) :
    Option (ImageLoaderVal × ImageLoaderHeap) :=
  let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
    (.instance clsDiskCacheShutdownUpdatable
      [("$dispatchers", .ext (.dispatchers ioId mainId)),
       ("$diskCache", .ext (.lazyDiskCache dcId))])).2
  (Jvm.runJvmRes imageLoaderL1Hooks 80
    ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_prog
    (initImageLoaderJvmState [(0, .heapRef 0), (1, .ext (.continuation 0))]
      { hp with withContextSuspends := true } jh0)).map (fun (v, st) => (v, st.heap))

private def contractInvokeDiskCacheBodyEnter (dcId : Nat) (hp : ImageLoaderHeap) :
    Option (ImageLoaderVal × ImageLoaderHeap) :=
  let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
    (.instance clsDiskCacheShutdownUpdateBody
      [("$diskCache", .ext (.lazyDiskCache dcId)), ("label", .i32 0)])).2
  match Jvm.runJvmResWithHandlers imageLoaderBaseHooks
      ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_invokeSuspend_handlers
      imageLoaderThrowHook 40
      ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_invokeSuspend_prog
      (initImageLoaderJvmState [(0, .heapRef 0), (1, .ext .unit)]
        { hp with awaitCancellationSuspends := true } jh0) with
  | some (.returned v, st) => some (v, st.heap)
  | _ => none

private def contractInvokeDiskCacheBodyCancel (dcId : Nat) (hp : ImageLoaderHeap) :
    Option (ImageLoaderVal × ImageLoaderHeap) :=
  let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
    (.instance clsDiskCacheShutdownUpdateBody
      [("$diskCache", .ext (.lazyDiskCache dcId)),
       ("L$0", .ext (.diskCache dcId)),
       ("label", .i32 1)])).2
  match Jvm.runJvmResWithHandlers imageLoaderBaseHooks
      ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_invokeSuspend_handlers
      imageLoaderThrowHook 40
      ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_invokeSuspend_prog
      (initImageLoaderJvmState [(0, .heapRef 0), (1, .ext (.resultFailure .cancelEx))] hp jh0) with
  | some (.thrown ex, st) => some (ex, st.heap)
  | _ => none

/-- Discharges `ComposeLife.ImageLoader.Contract.DiskCacheShutdownUpdatableContract` directly from
the lifted JVM bytecode proofs for the concrete `Updatable` implementation
`ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1`. -/
theorem diskCacheShutdownUpdatable_contract_discharge (ioId mainId dcId : Nat) :
    ComposeLife.ImageLoader.Contract.DiskCacheShutdownUpdatableContract
      (Ext := ImageLoaderExt)
      (Heap := ImageLoaderHeap)
      (ioDispatchedCountOf := fun hp => hp.withContextCount)
      (diskCacheGetCountOf := fun hp => hp.diskCacheGetCount)
      (diskCacheShutdownCountOf := fun hp => hp.diskCacheShutdownCount)
      (invokeUpdateEnter := contractInvokeDiskCacheUpdateEnter ioId mainId dcId)
      (invokeBodyEnter := contractInvokeDiskCacheBodyEnter dcId)
      (invokeBodyCancel := contractInvokeDiskCacheBodyCancel dcId)
      (suspendedVal := .ext .coroutineSuspended)
      (cancelExVal := .ext .cancelEx) := by
  refine
    { updateDispatchesOnIoAndSuspends := ?_
      bodyRealizesCacheAndSuspends := ?_
      bodyCancellationShutsDownCache := ?_ }
  · intro hp
    obtain ⟨endSt, hrun, _, hWc, _, _, _⟩ :=
      diskCacheShutdownUpdatable_update_dispatches_io_and_suspends ioId mainId dcId 0
        { hp with withContextSuspends := true } rfl
    refine ⟨endSt.heap, ?_, hWc⟩
    unfold contractInvokeDiskCacheUpdateEnter
    dsimp only
    rw [hrun]; rfl
  · intro hp
    obtain ⟨endSt, hrun, _, _, hGet, _, hShut⟩ :=
      diskCacheShutdownUpdate_2_invokeSuspend_suspends dcId
        { hp with awaitCancellationSuspends := true } rfl
    refine ⟨endSt.heap, ?_, hGet, hShut⟩
    unfold contractInvokeDiskCacheBodyEnter
    dsimp only
    rw [hrun]
  · intro hp
    obtain ⟨endSt, hrun, hShut, _⟩ :=
      diskCacheShutdownUpdate_2_cancellation_shuts_down_diskCache dcId hp
    refine ⟨endSt.heap, ?_, hShut⟩
    unfold contractInvokeDiskCacheBodyCancel
    dsimp only
    rw [hrun]

end ImageLoader.KotlinJvmVerification

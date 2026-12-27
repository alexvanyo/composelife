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

/-! ### `ImageLoaderLifecycle` (3 methods) -/

/-- When `imageLoader.isInitialized()` is `false`, `ImageLoaderLifecycle.shutdownImageLoader`
returns normally without calling `imageLoader.value` (zero spurious initialization) and without
calling `ImageLoader.shutdown()`. -/
theorem imageLoaderLifecycle_shutdown_uninitialized_skips_init_and_shutdown
    (selfTag ilId : Nat) (hp : ImageLoaderHeap)
    (hUninit : hp.lazyImageLoaderInitialized = false) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 25 ImageLoaderLifecycle_shutdownImageLoader_prog
        (initImageLoaderJvmState [(0, .ext (.anyRef selfTag)), (1, .ext (.lazyImageLoader ilId))]
          hp {}) = some (.unit, endSt) ∧
      endSt.heap.lazyImageLoaderInitialized = false ∧
      endSt.heap.lazyImageLoaderInitCount = hp.lazyImageLoaderInitCount ∧
      endSt.heap.imageLoaderShutdownCount = hp.imageLoaderShutdownCount := by
  rcases hp with ⟨li, lic, isc, lsi, mgc, dgc, dsc, lsd, nmc, bmc, ndc, bdc, nil, bil, nreg, rk,
    pv, ss, nit, its, nli, al, wcs, wcc, lwcc, lwcf, acs, acc⟩
  dsimp only at hUninit; subst hUninit
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl⟩

/-- When `imageLoader.isInitialized()` is `true`, `ImageLoaderLifecycle.shutdownImageLoader`
retrieves the already-initialized `ImageLoader` without re-initializing it and invokes
`ImageLoader.shutdown()` once. -/
theorem imageLoaderLifecycle_shutdown_initialized_shuts_down
    (selfTag ilId : Nat) (hp : ImageLoaderHeap)
    (hInit : hp.lazyImageLoaderInitialized = true) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 25 ImageLoaderLifecycle_shutdownImageLoader_prog
        (initImageLoaderJvmState [(0, .ext (.anyRef selfTag)), (1, .ext (.lazyImageLoader ilId))]
          hp {}) = some (.unit, endSt) ∧
      endSt.heap.lazyImageLoaderInitialized = true ∧
      endSt.heap.lazyImageLoaderInitCount = hp.lazyImageLoaderInitCount ∧
      endSt.heap.imageLoaderShutdownCount = hp.imageLoaderShutdownCount + 1 ∧
      endSt.heap.lastShutdownImageLoaderId = some ilId := by
  rcases hp with ⟨li, lic, isc, lsi, mgc, dgc, dsc, lsd, nmc, bmc, ndc, bdc, nil, bil, nreg, rk,
    pv, ss, nit, its, nli, al, wcs, wcc, lwcc, lwcf, acs, acc⟩
  dsimp only at hInit; subst hInit
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem imageLoaderLifecycle_access_jd_uninitialized (selfTag ilId : Nat) (hp : ImageLoaderHeap)
    (hUninit : hp.lazyImageLoaderInitialized = false) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 15 ImageLoaderLifecycle_access_shutdownImageLoader_jd_prog
        (initImageLoaderJvmState [(0, .ext (.anyRef selfTag)), (1, .ext (.lazyImageLoader ilId))]
          hp {}) = some (.unit, endSt) ∧
      endSt.heap.lazyImageLoaderInitCount = hp.lazyImageLoaderInitCount ∧
      endSt.heap.imageLoaderShutdownCount = hp.imageLoaderShutdownCount := by
  rcases hp with ⟨li, lic, isc, lsi, mgc, dgc, dsc, lsd, nmc, bmc, ndc, bdc, nil, bil, nreg, rk,
    pv, ss, nit, its, nli, al, wcs, wcc, lwcc, lwcf, acs, acc⟩
  dsimp only at hUninit; subst hUninit
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem imageLoaderLifecycle_defaultImpls_initialized (selfTag ilId : Nat) (hp : ImageLoaderHeap)
    (hInit : hp.lazyImageLoaderInitialized = true) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL2Hooks 20 ImageLoaderLifecycle_DefaultImpls_shutdownImageLoader_prog
        (initImageLoaderJvmState [(0, .ext (.anyRef selfTag)), (1, .ext (.lazyImageLoader ilId))]
          hp {}) = some (.unit, endSt) ∧
      endSt.heap.lazyImageLoaderInitCount = hp.lazyImageLoaderInitCount ∧
      endSt.heap.imageLoaderShutdownCount = hp.imageLoaderShutdownCount + 1 ∧
      endSt.heap.lastShutdownImageLoaderId = some ilId := by
  rcases hp with ⟨li, lic, isc, lsi, mgc, dgc, dsc, lsd, nmc, bmc, ndc, bdc, nil, bil, nreg, rk,
    pv, ss, nit, its, nli, al, wcs, wcc, lwcc, lwcf, acs, acc⟩
  dsimp only at hInit; subst hInit
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl⟩

/-! ### `MemoryCache` & `ProvidesMemoryCacheMetroFactory` (11 methods) -/

theorem imageLoaderBindings_providesMemoryCache_equiv (ctxId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderBindingsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 25
        ImageLoaderBindings_Companion_providesMemoryCache_ComposeLife_image_loader_prog
        (initImageLoaderJvmState [(0, .heapRef 0), (1, .ext (.platformContext ctxId))] hp jh0) =
        some (.ext (.memoryCache hp.nextMemoryCacheId), endSt) ∧
      endSt.heap.builtMemoryCaches =
        { id := hp.nextMemoryCacheId, contextId := some ctxId } :: hp.builtMemoryCaches := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesMemoryCacheMetroFactory_companion_init_equiv (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesMemoryCacheMetroFactoryCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10
        ImageLoaderBindings_Companion_ProvidesMemoryCacheMetroFactory_Companion_init_prog
        (initImageLoaderJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem providesMemoryCacheMetroFactory_clinit_equiv (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 15
        ImageLoaderBindings_Companion_ProvidesMemoryCacheMetroFactory_clinit_prog
        (initImageLoaderJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsProvidesMemoryCacheMetroFactory "Companion" =
        some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesMemoryCacheMetroFactory_init_equiv (ctxProv : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesMemoryCacheMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 15
        ImageLoaderBindings_Companion_ProvidesMemoryCacheMetroFactory_init_prog
        (initImageLoaderJvmState [(0, .heapRef 0), (1, .ext (.provider ctxProv))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "context" = some (.ext (.provider ctxProv)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesMemoryCacheMetroFactory_init_1_equiv (ctxProv : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesMemoryCacheMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 15
        ImageLoaderBindings_Companion_ProvidesMemoryCacheMetroFactory_init_1_prog
        (initImageLoaderJvmState [(0, .heapRef 0), (1, .ext (.provider ctxProv)), (2, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "context" = some (.ext (.provider ctxProv)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesMemoryCacheMetroFactory_companion_create_equiv (ctxProv : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesMemoryCacheMetroFactoryCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL2Hooks 25
        ImageLoaderBindings_Companion_ProvidesMemoryCacheMetroFactory_Companion_create_prog
        (initImageLoaderJvmState [(0, .heapRef 0), (1, .ext (.provider ctxProv))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "context" = some (.ext (.provider ctxProv)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesMemoryCacheMetroFactory_create_equiv (ctxProv : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesMemoryCacheMetroFactoryCompanion [])).2
    let jh1 := jh0.setStatic clsProvidesMemoryCacheMetroFactory "Companion" (.heapRef 0)
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL3Hooks 25
        ImageLoaderBindings_Companion_ProvidesMemoryCacheMetroFactory_create_prog
        (initImageLoaderJvmState [(0, .ext (.provider ctxProv))] hp jh1) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "context" = some (.ext (.provider ctxProv)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesMemoryCacheMetroFactory_companion_provides_equiv (ctxId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesMemoryCacheMetroFactoryCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 20
        ImageLoaderBindings_Companion_ProvidesMemoryCacheMetroFactory_Companion_providesMemoryCache_prog
        (initImageLoaderJvmState [(0, .heapRef 1), (1, .ext (.platformContext ctxId))] hp jh2) =
        some (.ext (.memoryCache hp.nextMemoryCacheId), endSt) ∧
      endSt.heap.builtMemoryCaches =
        { id := hp.nextMemoryCacheId, contextId := some ctxId } :: hp.builtMemoryCaches := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesMemoryCacheMetroFactory_provides_equiv (ctxId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesMemoryCacheMetroFactoryCompanion [])).2
    let jh3 := jh2.setStatic clsProvidesMemoryCacheMetroFactory "Companion" (.heapRef 1)
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL2Hooks 20
        ImageLoaderBindings_Companion_ProvidesMemoryCacheMetroFactory_providesMemoryCache_prog
        (initImageLoaderJvmState [(0, .ext (.platformContext ctxId))] hp jh3) =
        some (.ext (.memoryCache hp.nextMemoryCacheId), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem providesMemoryCacheMetroFactory_invoke_equiv (ctxId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesMemoryCacheMetroFactoryCompanion [])).2
    let jh3 := jh2.setStatic clsProvidesMemoryCacheMetroFactory "Companion" (.heapRef 1)
    let jh4 := (jh3.allocFast (.instance clsProvidesMemoryCacheMetroFactory
      [("context", .ext (.provider 0))])).2
    let hp0 : ImageLoaderHeap := { providerValues := [(0, .platformContext ctxId)] }
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL3Hooks 25
        ImageLoaderBindings_Companion_ProvidesMemoryCacheMetroFactory_invoke_prog
        (initImageLoaderJvmState [(0, .heapRef 2)] hp0 jh4) =
        some (.ext (.memoryCache 0), endSt) ∧
      endSt.heap.builtMemoryCaches = [{ id := 0, contextId := some ctxId }] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesMemoryCacheMetroFactory_invoke_1_equiv (ctxId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesMemoryCacheMetroFactoryCompanion [])).2
    let jh3 := jh2.setStatic clsProvidesMemoryCacheMetroFactory "Companion" (.heapRef 1)
    let jh4 := (jh3.allocFast (.instance clsProvidesMemoryCacheMetroFactory
      [("context", .ext (.provider 0))])).2
    let hp0 : ImageLoaderHeap := { providerValues := [(0, .platformContext ctxId)] }
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL4Hooks 25
        ImageLoaderBindings_Companion_ProvidesMemoryCacheMetroFactory_invoke_1_prog
        (initImageLoaderJvmState [(0, .heapRef 2)] hp0 jh4) =
        some (.ext (.memoryCache 0), endSt) ∧
      endSt.heap.builtMemoryCaches = [{ id := 0, contextId := some ctxId }] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### `DiskCache` & `ProvidesDiskCacheMetroFactory` (11 methods) -/

/-- `ImageLoaderDiskCacheBindings.providesDiskCache` builds a Coil `DiskCache` rooted at
`SYSTEM_TEMPORARY_DIRECTORY / "coil3_disk_cache"`, backed by `fileSystem`, with
`cleanupCoroutineContext = dispatchers.IO`. -/
theorem imageLoaderDiskCacheBindings_providesDiskCache_equiv
    (ioId mainId fsId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderDiskCacheBindingsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 35
        ImageLoaderDiskCacheBindings_Companion_providesDiskCache_ComposeLife_image_loader_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.dispatchers ioId mainId)), (2, .ext (.fileSystem fsId))]
          hp jh0) =
        some (.ext (.diskCache hp.nextDiskCacheId), endSt) ∧
      endSt.heap.builtDiskCaches =
        { id := hp.nextDiskCacheId
          directory := some "/tmp/coil3_disk_cache"
          fileSystemId := some fsId
          cleanupContextId := some ioId } :: hp.builtDiskCaches := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesDiskCacheMetroFactory_companion_init_equiv (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesDiskCacheMetroFactoryCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheMetroFactory_Companion_init_prog
        (initImageLoaderJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem providesDiskCacheMetroFactory_clinit_equiv (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 15
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheMetroFactory_clinit_prog
        (initImageLoaderJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsProvidesDiskCacheMetroFactory "Companion" =
        some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesDiskCacheMetroFactory_init_equiv (dispProv fsProv : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesDiskCacheMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 20
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheMetroFactory_init_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.provider dispProv)), (2, .ext (.provider fsProv))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.provider dispProv)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "fileSystem" = some (.ext (.provider fsProv)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem providesDiskCacheMetroFactory_init_1_equiv (dispProv fsProv : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesDiskCacheMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 20
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheMetroFactory_init_1_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.provider dispProv)), (2, .ext (.provider fsProv)), (3, .null)]
          hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.provider dispProv)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "fileSystem" = some (.ext (.provider fsProv)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem providesDiskCacheMetroFactory_companion_create_equiv (dispProv fsProv : Nat)
    (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesDiskCacheMetroFactoryCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL2Hooks 30
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheMetroFactory_Companion_create_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.provider dispProv)), (2, .ext (.provider fsProv))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.provider dispProv)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "fileSystem" = some (.ext (.provider fsProv)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem providesDiskCacheMetroFactory_create_equiv (dispProv fsProv : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesDiskCacheMetroFactoryCompanion [])).2
    let jh1 := jh0.setStatic clsProvidesDiskCacheMetroFactory "Companion" (.heapRef 0)
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL3Hooks 30
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheMetroFactory_create_prog
        (initImageLoaderJvmState [(0, .ext (.provider dispProv)), (1, .ext (.provider fsProv))]
          hp jh1) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.provider dispProv)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "fileSystem" = some (.ext (.provider fsProv)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem providesDiskCacheMetroFactory_companion_provides_equiv (ioId mainId fsId : Nat)
    (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderDiskCacheBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderDiskCacheBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesDiskCacheMetroFactoryCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 25
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheMetroFactory_Companion_providesDiskCache_prog
        (initImageLoaderJvmState
          [(0, .heapRef 1), (1, .ext (.dispatchers ioId mainId)), (2, .ext (.fileSystem fsId))]
          hp jh2) =
        some (.ext (.diskCache hp.nextDiskCacheId), endSt) ∧
      endSt.heap.builtDiskCaches =
        { id := hp.nextDiskCacheId
          directory := some "/tmp/coil3_disk_cache"
          fileSystemId := some fsId
          cleanupContextId := some ioId } :: hp.builtDiskCaches := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesDiskCacheMetroFactory_provides_equiv (ioId mainId fsId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderDiskCacheBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderDiskCacheBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesDiskCacheMetroFactoryCompanion [])).2
    let jh3 := jh2.setStatic clsProvidesDiskCacheMetroFactory "Companion" (.heapRef 1)
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL2Hooks 25
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheMetroFactory_providesDiskCache_prog
        (initImageLoaderJvmState
          [(0, .ext (.dispatchers ioId mainId)), (1, .ext (.fileSystem fsId))] hp jh3) =
        some (.ext (.diskCache hp.nextDiskCacheId), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem providesDiskCacheMetroFactory_invoke_equiv (ioId mainId fsId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderDiskCacheBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderDiskCacheBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesDiskCacheMetroFactoryCompanion [])).2
    let jh3 := jh2.setStatic clsProvidesDiskCacheMetroFactory "Companion" (.heapRef 1)
    let jh4 := (jh3.allocFast (.instance clsProvidesDiskCacheMetroFactory
      [("dispatchers", .ext (.provider 0)), ("fileSystem", .ext (.provider 1))])).2
    let hp0 : ImageLoaderHeap :=
      { providerValues := [(0, .dispatchers ioId mainId), (1, .fileSystem fsId)] }
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL3Hooks 30
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheMetroFactory_invoke_prog
        (initImageLoaderJvmState [(0, .heapRef 2)] hp0 jh4) =
        some (.ext (.diskCache 0), endSt) ∧
      endSt.heap.builtDiskCaches =
        [{ id := 0
           directory := some "/tmp/coil3_disk_cache"
           fileSystemId := some fsId
           cleanupContextId := some ioId }] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesDiskCacheMetroFactory_invoke_1_equiv (ioId mainId fsId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderDiskCacheBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderDiskCacheBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesDiskCacheMetroFactoryCompanion [])).2
    let jh3 := jh2.setStatic clsProvidesDiskCacheMetroFactory "Companion" (.heapRef 1)
    let jh4 := (jh3.allocFast (.instance clsProvidesDiskCacheMetroFactory
      [("dispatchers", .ext (.provider 0)), ("fileSystem", .ext (.provider 1))])).2
    let hp0 : ImageLoaderHeap :=
      { providerValues := [(0, .dispatchers ioId mainId), (1, .fileSystem fsId)] }
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL4Hooks 30
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheMetroFactory_invoke_1_prog
        (initImageLoaderJvmState [(0, .heapRef 2)] hp0 jh4) =
        some (.ext (.diskCache 0), endSt) ∧
      endSt.heap.builtDiskCaches =
        [{ id := 0
           directory := some "/tmp/coil3_disk_cache"
           fileSystemId := some fsId
           cleanupContextId := some ioId }] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### `ImageLoader` Property Refs, Lambdas & `ProvidesImageLoaderMetroFactory` (17 methods) -/

theorem providesImageLoader_1_init_equiv (mcId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesImageLoader1 [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 15
        ImageLoaderBindings_Companion_providesImageLoader_1_init_prog
        (initImageLoaderJvmState [(0, .heapRef 0), (1, .ext (.lazyMemoryCache mcId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext (.lazyMemoryCache mcId)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesImageLoader_1_get_equiv (mcId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesImageLoader1 [("receiver", .ext (.lazyMemoryCache mcId))])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 15
        ImageLoaderBindings_Companion_providesImageLoader_1_get_prog
        (initImageLoaderJvmState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.memoryCache mcId), endSt) ∧
      endSt.heap.memoryCacheGetCount = hp.memoryCacheGetCount + 1 := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesImageLoader_2_init_equiv (dcId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesImageLoader2 [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 15
        ImageLoaderBindings_Companion_providesImageLoader_2_init_prog
        (initImageLoaderJvmState [(0, .heapRef 0), (1, .ext (.lazyDiskCache dcId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext (.lazyDiskCache dcId)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesImageLoader_2_get_equiv (dcId : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesImageLoader2 [("receiver", .ext (.lazyDiskCache dcId))])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 15
        ImageLoaderBindings_Companion_providesImageLoader_2_get_prog
        (initImageLoaderJvmState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.diskCache dcId), endSt) ∧
      endSt.heap.diskCacheGetCount = hp.diskCacheGetCount + 1 := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `providesImageLoader$lambda$0$0` maps every `FetcherFactoryWithType` in the set to a
`Pair(fetcherFactory, type)` in order inside a freshly allocated `ArrayList`. -/
theorem providesImageLoader_lambda_0_0_equiv (fid1 fid2 : Nat) (k1 k2 : String) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsFetcherFactoryWithType
        [("type", .ext (.kClass k1)), ("fetcherFactory", .ext (.fetcherFactory fid1))])).2
    let jh1 := (jh0.allocFast
      (.instance clsFetcherFactoryWithType
        [("type", .ext (.kClass k2)), ("fetcherFactory", .ext (.fetcherFactory fid2))])).2
    let hp0 : ImageLoaderHeap := { sets := [(0, [.heapRef 0, .heapRef 1])] }
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 120
        ImageLoaderBindings_Companion_providesImageLoader_lambda_0_0_prog
        (initImageLoaderJvmState [(0, .ext (.setRef 0))] hp0 jh1) =
        some (.heapRef 2, endSt) ∧
      endSt.heap.getArrayList 0 =
        [.pair (.ext (.fetcherFactory fid1)) (.ext (.kClass k1)),
         .pair (.ext (.fetcherFactory fid2)) (.ext (.kClass k2))] := by
  dsimp only
  jvm_prove

/-- `providesImageLoader$lambda$1` resolves `dispatchers.MainImmediate`. -/
theorem providesImageLoader_lambda_1_equiv (ioId mainId : Nat) (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10
        ImageLoaderBindings_Companion_providesImageLoader_lambda_1_prog
        (initImageLoaderJvmState [(0, .ext (.dispatchers ioId mainId))] hp {}) =
        some (.ext (.coroutineContext mainId), endSt) := by
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

/-- `ImageLoaderBindings.providesImageLoader` configures `fileSystem`, lazy `memoryCache`/`diskCache`
providers WITHOUT eagerly invoking either `Lazy`, registers fetcher factories and every keyer via
lifted `ImageLoaderKeyerBindingsKt.addTo`, and wires `dispatchers.IO` and `MainImmediate`. -/
theorem imageLoaderBindings_providesImageLoader_equiv
    (ctxId mcId dcId ioId mainId fsId kid : Nat) (kname : String) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderBindingsCompanion [])).2
    let jh1 := (jh0.allocFast
      (.instance clsKeyerWithType
        [("type", .ext (.kClass kname)), ("keyer", .ext (.keyer kid))])).2
    let hp0 : ImageLoaderHeap := { sets := [(0, []), (1, [.heapRef 1])] }
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL2Hooks 160
        ImageLoaderBindings_Companion_providesImageLoader_ComposeLife_image_loader_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0),
           (1, .ext (.platformContext ctxId)),
           (2, .ext (.lazyMemoryCache mcId)),
           (3, .ext (.lazyDiskCache dcId)),
           (4, .ext (.setRef 0)),
           (5, .ext (.setRef 1)),
           (6, .ext (.dispatchers ioId mainId)),
           (7, .ext (.fileSystem fsId))] hp0 jh1) =
        some (.ext (.imageLoader 0), endSt) ∧
      endSt.heap.memoryCacheGetCount = 0 ∧
      endSt.heap.diskCacheGetCount = 0 ∧
      endSt.heap.getRegKeyers 0 = [(kid, kname)] ∧
      endSt.heap.builtImageLoaders =
        [{ id := 0
           contextId := some ctxId
           fileSystemId := some fsId
           memoryCacheFnAddr := some 3
           diskCacheFnAddr := some 4
           componentsAddr := some 6
           coroutineContextId := some ioId
           mainContextLambda := some (ioId, mainId) }] := by
  dsimp only
  jvm_prove

theorem providesImageLoaderMetroFactory_companion_init_equiv (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesImageLoaderMetroFactoryCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10
        ImageLoaderBindings_Companion_ProvidesImageLoaderMetroFactory_Companion_init_prog
        (initImageLoaderJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem providesImageLoaderMetroFactory_clinit_equiv (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 15
        ImageLoaderBindings_Companion_ProvidesImageLoaderMetroFactory_clinit_prog
        (initImageLoaderJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsProvidesImageLoaderMetroFactory "Companion" =
        some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesImageLoaderMetroFactory_init_equiv (p1 p2 p3 p4 p5 p6 p7 : Nat)
    (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesImageLoaderMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 35
        ImageLoaderBindings_Companion_ProvidesImageLoaderMetroFactory_init_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.provider p1)), (2, .ext (.provider p2)),
           (3, .ext (.provider p3)), (4, .ext (.provider p4)), (5, .ext (.provider p5)),
           (6, .ext (.provider p6)), (7, .ext (.provider p7))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "context" = some (.ext (.provider p1)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "memoryCache" = some (.ext (.provider p2)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "diskCache" = some (.ext (.provider p3)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "fetcherFactoriesWithType" = some (.ext (.provider p4)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "keyers" = some (.ext (.provider p5)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.provider p6)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "fileSystem" = some (.ext (.provider p7)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem providesImageLoaderMetroFactory_init_1_equiv (p1 p2 p3 p4 p5 p6 p7 : Nat)
    (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesImageLoaderMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 25
        ImageLoaderBindings_Companion_ProvidesImageLoaderMetroFactory_init_1_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.provider p1)), (2, .ext (.provider p2)),
           (3, .ext (.provider p3)), (4, .ext (.provider p4)), (5, .ext (.provider p5)),
           (6, .ext (.provider p6)), (7, .ext (.provider p7)), (8, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "context" = some (.ext (.provider p1)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "fileSystem" = some (.ext (.provider p7)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem providesImageLoaderMetroFactory_companion_create_equiv (p1 p2 p3 p4 p5 p6 p7 : Nat)
    (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesImageLoaderMetroFactoryCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL2Hooks 50
        ImageLoaderBindings_Companion_ProvidesImageLoaderMetroFactory_Companion_create_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.provider p1)), (2, .ext (.provider p2)),
           (3, .ext (.provider p3)), (4, .ext (.provider p4)), (5, .ext (.provider p5)),
           (6, .ext (.provider p6)), (7, .ext (.provider p7))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "context" = some (.ext (.provider p1)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "fileSystem" = some (.ext (.provider p7)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem providesImageLoaderMetroFactory_create_equiv (p1 p2 p3 p4 p5 p6 p7 : Nat)
    (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesImageLoaderMetroFactoryCompanion [])).2
    let jh1 := jh0.setStatic clsProvidesImageLoaderMetroFactory "Companion" (.heapRef 0)
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL3Hooks 50
        ImageLoaderBindings_Companion_ProvidesImageLoaderMetroFactory_create_prog
        (initImageLoaderJvmState
          [(0, .ext (.provider p1)), (1, .ext (.provider p2)), (2, .ext (.provider p3)),
           (3, .ext (.provider p4)), (4, .ext (.provider p5)), (5, .ext (.provider p6)),
           (6, .ext (.provider p7))] hp jh1) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "context" = some (.ext (.provider p1)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "fileSystem" = some (.ext (.provider p7)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem providesImageLoaderMetroFactory_companion_provides_equiv
    (ctxId mcId dcId ioId mainId fsId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesImageLoaderMetroFactoryCompanion [])).2
    let hp0 : ImageLoaderHeap := { sets := [(0, []), (1, [])] }
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL3Hooks 45
        ImageLoaderBindings_Companion_ProvidesImageLoaderMetroFactory_Companion_providesImageLoader_prog
        (initImageLoaderJvmState
          [(0, .heapRef 1),
           (1, .ext (.platformContext ctxId)),
           (2, .ext (.lazyMemoryCache mcId)),
           (3, .ext (.lazyDiskCache dcId)),
           (4, .ext (.setRef 0)),
           (5, .ext (.setRef 1)),
           (6, .ext (.dispatchers ioId mainId)),
           (7, .ext (.fileSystem fsId))] hp0 jh2) =
        some (.ext (.imageLoader 0), endSt) ∧
      endSt.heap.memoryCacheGetCount = 0 ∧
      endSt.heap.diskCacheGetCount = 0 := by
  dsimp only
  jvm_prove

theorem providesImageLoaderMetroFactory_provides_equiv
    (ctxId mcId dcId ioId mainId fsId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesImageLoaderMetroFactoryCompanion [])).2
    let jh3 := jh2.setStatic clsProvidesImageLoaderMetroFactory "Companion" (.heapRef 1)
    let hp0 : ImageLoaderHeap := { sets := [(0, []), (1, [])] }
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL4Hooks 45
        ImageLoaderBindings_Companion_ProvidesImageLoaderMetroFactory_providesImageLoader_prog
        (initImageLoaderJvmState
          [(0, .ext (.platformContext ctxId)),
           (1, .ext (.lazyMemoryCache mcId)),
           (2, .ext (.lazyDiskCache dcId)),
           (3, .ext (.setRef 0)),
           (4, .ext (.setRef 1)),
           (5, .ext (.dispatchers ioId mainId)),
           (6, .ext (.fileSystem fsId))] hp0 jh3) =
        some (.ext (.imageLoader 0), endSt) := by
  dsimp only
  jvm_prove

theorem providesImageLoaderMetroFactory_invoke_equiv
    (ctxId mcId dcId ioId mainId fsId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesImageLoaderMetroFactoryCompanion [])).2
    let jh3 := jh2.setStatic clsProvidesImageLoaderMetroFactory "Companion" (.heapRef 1)
    let jh4 := (jh3.allocFast (.instance clsProvidesImageLoaderMetroFactory
      [("context", .ext (.provider 0)),
       ("memoryCache", .ext (.provider 1)),
       ("diskCache", .ext (.provider 2)),
       ("fetcherFactoriesWithType", .ext (.provider 3)),
       ("keyers", .ext (.provider 4)),
       ("dispatchers", .ext (.provider 5)),
       ("fileSystem", .ext (.provider 6))])).2
    let hp0 : ImageLoaderHeap :=
      { providerValues :=
          [(0, .platformContext ctxId),
           (1, .memoryCache mcId),
           (2, .diskCache dcId),
           (3, .setRef 0),
           (4, .setRef 1),
           (5, .dispatchers ioId mainId),
           (6, .fileSystem fsId)]
        sets := [(0, []), (1, [])] }
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL4Hooks 50
        ImageLoaderBindings_Companion_ProvidesImageLoaderMetroFactory_invoke_prog
        (initImageLoaderJvmState [(0, .heapRef 2)] hp0 jh4) =
        some (.ext (.imageLoader 0), endSt) ∧
      endSt.heap.memoryCacheGetCount = 0 ∧
      endSt.heap.diskCacheGetCount = 0 := by
  dsimp only
  jvm_prove

theorem providesImageLoaderMetroFactory_invoke_1_equiv
    (ctxId mcId dcId ioId mainId fsId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesImageLoaderMetroFactoryCompanion [])).2
    let jh3 := jh2.setStatic clsProvidesImageLoaderMetroFactory "Companion" (.heapRef 1)
    let jh4 := (jh3.allocFast (.instance clsProvidesImageLoaderMetroFactory
      [("context", .ext (.provider 0)),
       ("memoryCache", .ext (.provider 1)),
       ("diskCache", .ext (.provider 2)),
       ("fetcherFactoriesWithType", .ext (.provider 3)),
       ("keyers", .ext (.provider 4)),
       ("dispatchers", .ext (.provider 5)),
       ("fileSystem", .ext (.provider 6))])).2
    let hp0 : ImageLoaderHeap :=
      { providerValues :=
          [(0, .platformContext ctxId),
           (1, .memoryCache mcId),
           (2, .diskCache dcId),
           (3, .setRef 0),
           (4, .setRef 1),
           (5, .dispatchers ioId mainId),
           (6, .fileSystem fsId)]
        sets := [(0, []), (1, [])] }
    ∃ endSt,
      Jvm.runJvmRes imageLoaderDispatchHooks 50
        ImageLoaderBindings_Companion_ProvidesImageLoaderMetroFactory_invoke_1_prog
        (initImageLoaderJvmState [(0, .heapRef 2)] hp0 jh4) =
        some (.ext (.imageLoader 0), endSt) ∧
      endSt.heap.memoryCacheGetCount = 0 ∧
      endSt.heap.diskCacheGetCount = 0 := by
  dsimp only
  jvm_prove

end ImageLoader.KotlinJvmVerification

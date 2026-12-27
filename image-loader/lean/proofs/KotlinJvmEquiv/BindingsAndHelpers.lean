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

set_option maxRecDepth 4000

local instance : Jvm.HasDefaultIsZero imageLoaderBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero imageLoaderL1Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero imageLoaderL2Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero imageLoaderL3Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero imageLoaderL4Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero imageLoaderDispatchHooks := ⟨rfl⟩

/-! ### Metro AppScope Contribution Hints (6 methods) -/

theorem metroHint_imageLoaderBindings_throws_neverCalled (tag : Nat) (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers imageLoaderBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeImageloaderDiImageLoaderBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initImageLoaderJvmState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem metroHint_imageLoaderDiskCacheBindings_throws_neverCalled (tag : Nat) (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers imageLoaderBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeImageloaderDiImageLoaderDiskCacheBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initImageLoaderJvmState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem metroHint_imageLoaderFetcherFactoryBindings_throws_neverCalled (tag : Nat) (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers imageLoaderBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeImageloaderDiImageLoaderFetcherFactoryBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initImageLoaderJvmState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem metroHint_imageLoaderKeyerBindings_throws_neverCalled (tag : Nat) (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers imageLoaderBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeImageloaderDiImageLoaderKeyerBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initImageLoaderJvmState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem metroHint_imageLoaderLifecycle_throws_neverCalled (tag : Nat) (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers imageLoaderBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeImageloaderDiImageLoaderLifecycleDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initImageLoaderJvmState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem metroHint_platformContextBindings_throws_neverCalled (tag : Nat) (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers imageLoaderBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeImageloaderDiPlatformContextBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initImageLoaderJvmState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### `@Multibinds` Annotation Stubs (2 methods) -/

theorem fetcherFactoryBindings_annotations_equiv (hp : ImageLoaderHeap)
    (jh : Jvm.JvmHeap ImageLoaderExt) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 5
        ImageLoaderFetcherFactoryBindings_DefaultImpls_getFetcherFactoriesWithType_annotations_prog
        (initImageLoaderJvmState [] hp jh) = some (.unit, endSt) := by
  jvm_prove

theorem keyerBindings_annotations_equiv (hp : ImageLoaderHeap)
    (jh : Jvm.JvmHeap ImageLoaderExt) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 5
        ImageLoaderKeyerBindings_DefaultImpls_getKeyers_annotations_prog
        (initImageLoaderJvmState [] hp jh) = some (.unit, endSt) := by
  jvm_prove

/-! ### `FetcherFactoryWithType` & `KeyerWithType` + Extension Helpers (9 methods) -/

theorem fetcherFactoryWithType_init_equiv (kname : String) (fid : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast (.instance clsFetcherFactoryWithType [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 25 FetcherFactoryWithType_init_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.kClass kname)), (2, .ext (.fetcherFactory fid))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "type" = some (.ext (.kClass kname)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "fetcherFactory" = some (.ext (.fetcherFactory fid)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem fetcherFactoryWithType_getType_equiv (kname : String) (fid : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsFetcherFactoryWithType
        [("type", .ext (.kClass kname)), ("fetcherFactory", .ext (.fetcherFactory fid))])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10 FetcherFactoryWithType_getType_prog
        (initImageLoaderJvmState [(0, .heapRef 0)] hp jh0) = some (.ext (.kClass kname), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem fetcherFactoryWithType_getFetcherFactory_equiv (kname : String) (fid : Nat)
    (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsFetcherFactoryWithType
        [("type", .ext (.kClass kname)), ("fetcherFactory", .ext (.fetcherFactory fid))])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10 FetcherFactoryWithType_getFetcherFactory_prog
        (initImageLoaderJvmState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.fetcherFactory fid), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem fetcherFactoryBindingsKt_withType_equiv (fid : Nat) (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 25 ImageLoaderFetcherFactoryBindingsKt_withType_prog
        (initImageLoaderJvmState [(0, .ext (.fetcherFactory fid))] hp {}) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "type" = some (.ext (.kClass "java/lang/Object")) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "fetcherFactory" =
        some (.ext (.fetcherFactory fid)) := by
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem keyerWithType_init_equiv (kname : String) (kid : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast (.instance clsKeyerWithType [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 25 KeyerWithType_init_prog
        (initImageLoaderJvmState
          [(0, .heapRef 0), (1, .ext (.kClass kname)), (2, .ext (.keyer kid))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "type" = some (.ext (.kClass kname)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "keyer" = some (.ext (.keyer kid)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem keyerWithType_getType_equiv (kname : String) (kid : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsKeyerWithType
        [("type", .ext (.kClass kname)), ("keyer", .ext (.keyer kid))])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10 KeyerWithType_getType_prog
        (initImageLoaderJvmState [(0, .heapRef 0)] hp jh0) = some (.ext (.kClass kname), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem keyerWithType_getKeyer_equiv (kname : String) (kid : Nat) (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsKeyerWithType
        [("type", .ext (.kClass kname)), ("keyer", .ext (.keyer kid))])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10 KeyerWithType_getKeyer_prog
        (initImageLoaderJvmState [(0, .heapRef 0)] hp jh0) = some (.ext (.keyer kid), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem keyerBindingsKt_addTo_equiv (kname : String) (kid : Nat) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsKeyerWithType
        [("type", .ext (.kClass kname)), ("keyer", .ext (.keyer kid))])).2
    let jh1 := (jh0.allocFast
      (.instance clsComponentRegistryBuilder [("regId", .i32 0)])).2
    let hp0 : ImageLoaderHeap := { nextRegistryId := 1, registeredKeyers := [(0, [])] }
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 25 ImageLoaderKeyerBindingsKt_addTo_prog
        (initImageLoaderJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp0 jh1) =
        some (.unit, endSt) ∧
      endSt.heap.getRegKeyers 0 = [(kid, kname)] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem keyerBindingsKt_withType_equiv (kid : Nat) (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 25 ImageLoaderKeyerBindingsKt_withType_prog
        (initImageLoaderJvmState [(0, .ext (.keyer kid))] hp {}) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "type" = some (.ext (.kClass "java/lang/Object")) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "keyer" = some (.ext (.keyer kid)) := by
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-! ### `PlatformContextBindings` & `ProvidesPlatformContextMetroFactory` (10 methods) -/

theorem platformContextBindings_companion_init_equiv (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsPlatformContextBindingsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10 PlatformContextBindings_Companion_init_prog
        (initImageLoaderJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem platformContextBindings_companion_provides_equiv (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsPlatformContextBindingsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10
        PlatformContextBindings_Companion_providesPlatformContext_ComposeLife_image_loader_prog
        (initImageLoaderJvmState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.platformContext 0), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem platformContextBindings_companion_clinit_equiv (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 15 PlatformContextBindings_Companion_clinit_prog
        (initImageLoaderJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsPlatformContextBindingsCompanion "$$INSTANCE" =
        some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem platformContextBindings_clinit_equiv (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsPlatformContextBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsPlatformContextBindingsCompanion "$$INSTANCE" (.heapRef 0)
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10 PlatformContextBindings_clinit_prog
        (initImageLoaderJvmState [] hp jh1) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsPlatformContextBindings "Companion" = some (.heapRef 0) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesPlatformContextMetroFactory_init_equiv (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesPlatformContextMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10
        PlatformContextBindings_Companion_ProvidesPlatformContextMetroFactory_init_prog
        (initImageLoaderJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem providesPlatformContextMetroFactory_clinit_equiv (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 15
        PlatformContextBindings_Companion_ProvidesPlatformContextMetroFactory_clinit_prog
        (initImageLoaderJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsProvidesPlatformContextMetroFactory "INSTANCE" =
        some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem providesPlatformContextMetroFactory_create_equiv (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsProvidesPlatformContextMetroFactory [])).2
    let jh1 := jh0.setStatic clsProvidesPlatformContextMetroFactory "INSTANCE" (.heapRef 0)
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10
        PlatformContextBindings_Companion_ProvidesPlatformContextMetroFactory_create_prog
        (initImageLoaderJvmState [] hp jh1) = some (.heapRef 0, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem providesPlatformContextMetroFactory_provides_equiv (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsPlatformContextBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsPlatformContextBindingsCompanion "$$INSTANCE" (.heapRef 0)
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 15
        PlatformContextBindings_Companion_ProvidesPlatformContextMetroFactory_providesPlatformContext_prog
        (initImageLoaderJvmState [] hp jh1) = some (.ext (.platformContext 0), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem providesPlatformContextMetroFactory_invoke_equiv (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsPlatformContextBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsPlatformContextBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesPlatformContextMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL2Hooks 15
        PlatformContextBindings_Companion_ProvidesPlatformContextMetroFactory_invoke_prog
        (initImageLoaderJvmState [(0, .heapRef 1)] hp jh2) =
        some (.ext (.platformContext 0), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem providesPlatformContextMetroFactory_invoke_1_equiv (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsPlatformContextBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsPlatformContextBindingsCompanion "$$INSTANCE" (.heapRef 0)
    let jh2 := (jh1.allocFast (.instance clsProvidesPlatformContextMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL3Hooks 15
        PlatformContextBindings_Companion_ProvidesPlatformContextMetroFactory_invoke_1_prog
        (initImageLoaderJvmState [(0, .heapRef 1)] hp jh2) =
        some (.ext (.platformContext 0), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

/-! ### `ImageLoaderBindings` & `ImageLoaderDiskCacheBindings` `<clinit>` / `Companion.<init>` (6 methods) -/

theorem imageLoaderBindings_companion_init_equiv (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderBindingsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10 ImageLoaderBindings_Companion_init_prog
        (initImageLoaderJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem imageLoaderBindings_companion_clinit_equiv (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 15 ImageLoaderBindings_Companion_clinit_prog
        (initImageLoaderJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsImageLoaderBindingsCompanion "$$INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem imageLoaderBindings_clinit_equiv (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderBindingsCompanion "$$INSTANCE" (.heapRef 0)
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10 ImageLoaderBindings_clinit_prog
        (initImageLoaderJvmState [] hp jh1) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsImageLoaderBindings "Companion" = some (.heapRef 0) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem imageLoaderDiskCacheBindings_companion_init_equiv (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderDiskCacheBindingsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10 ImageLoaderDiskCacheBindings_Companion_init_prog
        (initImageLoaderJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step

theorem imageLoaderDiskCacheBindings_companion_clinit_equiv (hp : ImageLoaderHeap) :
    ∃ endSt,
      Jvm.runJvmRes imageLoaderL1Hooks 15 ImageLoaderDiskCacheBindings_Companion_clinit_prog
        (initImageLoaderJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsImageLoaderDiskCacheBindingsCompanion "$$INSTANCE" =
        some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem imageLoaderDiskCacheBindings_clinit_equiv (hp : ImageLoaderHeap) :
    let jh0 := (({} : Jvm.JvmHeap ImageLoaderExt).allocFast
      (.instance clsImageLoaderDiskCacheBindingsCompanion [])).2
    let jh1 := jh0.setStatic clsImageLoaderDiskCacheBindingsCompanion "$$INSTANCE" (.heapRef 0)
    ∃ endSt,
      Jvm.runJvmRes imageLoaderBaseHooks 10 ImageLoaderDiskCacheBindings_clinit_prog
        (initImageLoaderJvmState [] hp jh1) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsImageLoaderDiskCacheBindings "Companion" = some (.heapRef 0) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initImageLoaderJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

end ImageLoader.KotlinJvmVerification

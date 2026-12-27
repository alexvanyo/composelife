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

import models.ImageLoaderModel

namespace ImageLoader
open ImageLoader.Model

theorem shutdownImageLoader_uninitialized_no_init_no_shutdown_Impl (s : LazyImageLoaderState)
    (hUninit : s.initialized = false) :
    let s' := shutdownImageLoader s
    s' = s ∧
    s'.initialized = false ∧
    s'.initCount = s.initCount ∧
    s'.shutdownCount = s.shutdownCount := by
  simp [shutdownImageLoader, hUninit]

theorem shutdownImageLoader_initialized_shuts_down_Impl (s : LazyImageLoaderState)
    (hInit : s.initialized = true) :
    let s' := shutdownImageLoader s
    s'.initialized = true ∧
    s'.initCount = s.initCount ∧
    s'.shutdownCount = s.shutdownCount + 1 := by
  simp [shutdownImageLoader, hInit]

theorem lazyGetValue_then_shutdown_shuts_down_Impl (s : LazyImageLoaderState)
    (hUninit : s.initialized = false) :
    let s1 := lazyGetValue s
    let s2 := shutdownImageLoader s1
    s1.initialized = true ∧
    s1.initCount = s.initCount + 1 ∧
    s2.initCount = s.initCount + 1 ∧
    s2.shutdownCount = s.shutdownCount + 1 := by
  simp [lazyGetValue, shutdownImageLoader, hUninit]

theorem lazyGetValue_idempotent_Impl (s : LazyImageLoaderState) :
    lazyGetValue (lazyGetValue s) = lazyGetValue s := by
  cases h : s.initialized <;> simp [lazyGetValue, h]

theorem lazyLifecycleInvariant_init_Impl :
    LazyLifecycleInvariant {} := by
  simp [LazyLifecycleInvariant]

theorem lazyLifecycleInvariant_lazyGetValue_Impl (s : LazyImageLoaderState)
    (h : LazyLifecycleInvariant s) :
    LazyLifecycleInvariant (lazyGetValue s) := by
  cases hi : s.initialized with
  | false => simp [LazyLifecycleInvariant, lazyGetValue, hi]
  | true =>
    simp only [lazyGetValue, hi, ↓reduceIte]
    exact h

theorem lazyLifecycleInvariant_shutdown_Impl (s : LazyImageLoaderState)
    (h : LazyLifecycleInvariant s) :
    LazyLifecycleInvariant (shutdownImageLoader s) := by
  cases hi : s.initialized with
  | false =>
    simp only [shutdownImageLoader, hi, Bool.false_eq_true, ↓reduceIte]
    exact h
  | true =>
    simp [LazyLifecycleInvariant, shutdownImageLoader, hi]

theorem enterDiskCacheShutdownUpdate_initializes_and_suspends_Impl (s : DiskCacheShutdownState) :
    let s' := enterDiskCacheShutdownUpdate s
    s'.ioDispatched = true ∧
    s'.diskCacheInitialized = true ∧
    s'.suspended = true ∧
    s'.diskCacheShutdownCount = s.diskCacheShutdownCount := by
  simp [enterDiskCacheShutdownUpdate]

theorem cancelDiskCacheShutdownUpdate_runs_finally_shutdown_Impl (s : DiskCacheShutdownState)
    (hSusp : s.suspended = true) :
    let s' := cancelDiskCacheShutdownUpdate s
    s'.suspended = false ∧
    s'.diskCacheInitialized = s.diskCacheInitialized ∧
    s'.diskCacheShutdownCount = s.diskCacheShutdownCount + 1 := by
  simp [cancelDiskCacheShutdownUpdate, hSusp]

theorem enter_then_cancel_shuts_down_once_Impl (s : DiskCacheShutdownState) :
    let s1 := enterDiskCacheShutdownUpdate s
    let s2 := cancelDiskCacheShutdownUpdate s1
    s1.suspended = true ∧
    s1.diskCacheInitialized = true ∧
    s1.diskCacheShutdownCount = s.diskCacheShutdownCount ∧
    s2.suspended = false ∧
    s2.diskCacheInitialized = true ∧
    s2.diskCacheShutdownCount = s.diskCacheShutdownCount + 1 := by
  simp [enterDiskCacheShutdownUpdate, cancelDiskCacheShutdownUpdate]

theorem diskCacheShutdownInvariant_init_Impl :
    DiskCacheShutdownInvariant {} := by
  simp [DiskCacheShutdownInvariant]

theorem diskCacheShutdownInvariant_enter_Impl (s : DiskCacheShutdownState)
    (_h : DiskCacheShutdownInvariant s) :
    DiskCacheShutdownInvariant (enterDiskCacheShutdownUpdate s) := by
  simp [DiskCacheShutdownInvariant, enterDiskCacheShutdownUpdate]

theorem diskCacheShutdownInvariant_cancel_Impl (s : DiskCacheShutdownState)
    (h : DiskCacheShutdownInvariant s) :
    DiskCacheShutdownInvariant (cancelDiskCacheShutdownUpdate s) := by
  rcases h with ⟨hSusp, hShut⟩
  unfold DiskCacheShutdownInvariant cancelDiskCacheShutdownUpdate
  cases hs : s.suspended with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hSusp, hShut⟩
  | true =>
    have hInit : s.diskCacheInitialized = true := (hSusp hs).2
    simp [hInit]

theorem mapFetcherFactories_length_Impl (entries : List FetcherFactoryEntry) :
    (mapFetcherFactories entries).length = entries.length := by
  simp [mapFetcherFactories]

theorem registerKeyers_length_Impl (entries : List KeyerEntry) :
    (registerKeyers entries).length = entries.length := by
  simp [registerKeyers]

theorem buildDiskCacheConfig_uses_coil3_subdir_Impl (tempDir : String) (ioId fsId : Nat) :
    let cfg := buildDiskCacheConfig tempDir ioId fsId
    cfg.directoryBase = tempDir ∧
    cfg.directorySubpath = "coil3_disk_cache" ∧
    cfg.fileSystemId = fsId ∧
    cfg.cleanupContextId = ioId := by
  simp [buildDiskCacheConfig, diskCacheSubpath]

theorem buildImageLoaderConfig_preserves_components_Impl
    (ctxId memId diskId ioId mainId fsId : Nat)
    (fetchers : List FetcherFactoryEntry) (keyers : List KeyerEntry) :
    let cfg := buildImageLoaderConfig ctxId memId diskId fetchers keyers ioId mainId fsId
    cfg.platformContextId = ctxId ∧
    cfg.fileSystemId = fsId ∧
    cfg.memoryCacheLazyId = memId ∧
    cfg.diskCacheLazyId = diskId ∧
    cfg.fetcherFactories.length = fetchers.length ∧
    cfg.keyers.length = keyers.length ∧
    cfg.coroutineContextId = ioId ∧
    cfg.mainCoroutineContextId = mainId := by
  simp [buildImageLoaderConfig, mapFetcherFactories, registerKeyers]

end ImageLoader

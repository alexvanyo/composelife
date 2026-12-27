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
import proofs.ImageLoaderModelProofs

namespace ImageLoader
open ImageLoader.Model

theorem shutdownImageLoader_uninitialized_no_init_no_shutdown (s : LazyImageLoaderState)
    (hUninit : s.initialized = false) :
    let s' := shutdownImageLoader s
    s' = s ∧
    s'.initialized = false ∧
    s'.initCount = s.initCount ∧
    s'.shutdownCount = s.shutdownCount :=
  shutdownImageLoader_uninitialized_no_init_no_shutdown_Impl s hUninit

theorem shutdownImageLoader_initialized_shuts_down (s : LazyImageLoaderState)
    (hInit : s.initialized = true) :
    let s' := shutdownImageLoader s
    s'.initialized = true ∧
    s'.initCount = s.initCount ∧
    s'.shutdownCount = s.shutdownCount + 1 :=
  shutdownImageLoader_initialized_shuts_down_Impl s hInit

theorem lazyGetValue_then_shutdown_shuts_down (s : LazyImageLoaderState)
    (hUninit : s.initialized = false) :
    let s1 := lazyGetValue s
    let s2 := shutdownImageLoader s1
    s1.initialized = true ∧
    s1.initCount = s.initCount + 1 ∧
    s2.initCount = s.initCount + 1 ∧
    s2.shutdownCount = s.shutdownCount + 1 :=
  lazyGetValue_then_shutdown_shuts_down_Impl s hUninit

theorem lazyGetValue_idempotent (s : LazyImageLoaderState) :
    lazyGetValue (lazyGetValue s) = lazyGetValue s :=
  lazyGetValue_idempotent_Impl s

theorem lazyLifecycleInvariant_init :
    LazyLifecycleInvariant {} :=
  lazyLifecycleInvariant_init_Impl

theorem lazyLifecycleInvariant_lazyGetValue (s : LazyImageLoaderState)
    (h : LazyLifecycleInvariant s) :
    LazyLifecycleInvariant (lazyGetValue s) :=
  lazyLifecycleInvariant_lazyGetValue_Impl s h

theorem lazyLifecycleInvariant_shutdown (s : LazyImageLoaderState)
    (h : LazyLifecycleInvariant s) :
    LazyLifecycleInvariant (shutdownImageLoader s) :=
  lazyLifecycleInvariant_shutdown_Impl s h

theorem enterDiskCacheShutdownUpdate_initializes_and_suspends (s : DiskCacheShutdownState) :
    let s' := enterDiskCacheShutdownUpdate s
    s'.ioDispatched = true ∧
    s'.diskCacheInitialized = true ∧
    s'.suspended = true ∧
    s'.diskCacheShutdownCount = s.diskCacheShutdownCount :=
  enterDiskCacheShutdownUpdate_initializes_and_suspends_Impl s

theorem cancelDiskCacheShutdownUpdate_runs_finally_shutdown (s : DiskCacheShutdownState)
    (hSusp : s.suspended = true) :
    let s' := cancelDiskCacheShutdownUpdate s
    s'.suspended = false ∧
    s'.diskCacheInitialized = s.diskCacheInitialized ∧
    s'.diskCacheShutdownCount = s.diskCacheShutdownCount + 1 :=
  cancelDiskCacheShutdownUpdate_runs_finally_shutdown_Impl s hSusp

theorem enter_then_cancel_shuts_down_once (s : DiskCacheShutdownState) :
    let s1 := enterDiskCacheShutdownUpdate s
    let s2 := cancelDiskCacheShutdownUpdate s1
    s1.suspended = true ∧
    s1.diskCacheInitialized = true ∧
    s1.diskCacheShutdownCount = s.diskCacheShutdownCount ∧
    s2.suspended = false ∧
    s2.diskCacheInitialized = true ∧
    s2.diskCacheShutdownCount = s.diskCacheShutdownCount + 1 :=
  enter_then_cancel_shuts_down_once_Impl s

theorem diskCacheShutdownInvariant_init :
    DiskCacheShutdownInvariant {} :=
  diskCacheShutdownInvariant_init_Impl

theorem diskCacheShutdownInvariant_enter (s : DiskCacheShutdownState)
    (h : DiskCacheShutdownInvariant s) :
    DiskCacheShutdownInvariant (enterDiskCacheShutdownUpdate s) :=
  diskCacheShutdownInvariant_enter_Impl s h

theorem diskCacheShutdownInvariant_cancel (s : DiskCacheShutdownState)
    (h : DiskCacheShutdownInvariant s) :
    DiskCacheShutdownInvariant (cancelDiskCacheShutdownUpdate s) :=
  diskCacheShutdownInvariant_cancel_Impl s h

theorem mapFetcherFactories_length (entries : List FetcherFactoryEntry) :
    (mapFetcherFactories entries).length = entries.length :=
  mapFetcherFactories_length_Impl entries

theorem registerKeyers_length (entries : List KeyerEntry) :
    (registerKeyers entries).length = entries.length :=
  registerKeyers_length_Impl entries

theorem buildDiskCacheConfig_uses_coil3_subdir (tempDir : String) (ioId fsId : Nat) :
    let cfg := buildDiskCacheConfig tempDir ioId fsId
    cfg.directoryBase = tempDir ∧
    cfg.directorySubpath = "coil3_disk_cache" ∧
    cfg.fileSystemId = fsId ∧
    cfg.cleanupContextId = ioId :=
  buildDiskCacheConfig_uses_coil3_subdir_Impl tempDir ioId fsId

theorem buildImageLoaderConfig_preserves_components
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
    cfg.mainCoroutineContextId = mainId :=
  buildImageLoaderConfig_preserves_components_Impl ctxId memId diskId ioId mainId fsId fetchers keyers

end ImageLoader

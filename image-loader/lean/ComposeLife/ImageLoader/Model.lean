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

namespace ImageLoader.Model

/-- Typed fetcher factory registration mirroring `FetcherFactoryWithType<T>`. -/
structure FetcherFactoryEntry where
  typeId : Nat
  factoryId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Typed keyer registration mirroring `KeyerWithType<T>`. -/
structure KeyerEntry where
  typeId : Nat
  keyerId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Abstract state of `Lazy<ImageLoader>` observed by `ImageLoaderLifecycle.shutdownImageLoader`.

Models:
- `initialized`: whether the underlying `Lazy<ImageLoader>` has been evaluated (`isInitialized()`).
- `initCount`: total number of times `Lazy<ImageLoader>.value` was first materialized.
- `shutdownCount`: total number of times `ImageLoader.shutdown()` has been invoked. -/
structure LazyImageLoaderState where
  initialized : Bool := false
  initCount : Nat := 0
  shutdownCount : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Model of reading `lazyImageLoader.value`: initializes on first access, idempotent thereafter. -/
def lazyGetValue (s : LazyImageLoaderState) : LazyImageLoaderState :=
  if s.initialized then s
  else { s with initialized := true, initCount := s.initCount + 1 }

/-- Model of `ImageLoaderLifecycle.shutdownImageLoader(imageLoader: Lazy<ImageLoader>)`:
guards `imageLoader.value.shutdown()` behind `if (imageLoader.isInitialized())` so closing the
application graph never triggers a spurious initialization of an unused `ImageLoader`. -/
def shutdownImageLoader (s : LazyImageLoaderState) : LazyImageLoaderState :=
  if s.initialized then
    { s with shutdownCount := s.shutdownCount + 1 }
  else
    s

/-- Safety invariant for `LazyImageLoaderState`: an uninitialized loader has never been initialized
and has never been shut down. -/
def LazyLifecycleInvariant (s : LazyImageLoaderState) : Prop :=
  s.initialized = false → s.initCount = 0 ∧ s.shutdownCount = 0

/-- Abstract state machine for the Coil disk-cache shutdown `Updatable` returned by
`ImageLoaderDiskCacheBindings.providesDiskCacheShutdownIntoUpdatable`.

Models:
- `ioDispatched`: whether `update()` switched onto `dispatchers.IO` via `withContext(dispatchers.IO)`.
- `diskCacheInitialized`: whether `val cache = diskCache.value` has materialized the `DiskCache`.
- `suspended`: whether the coroutine is currently suspended at `awaitCancellation()`.
- `diskCacheShutdownCount`: total number of times `cache.shutdown()` was invoked in `finally`. -/
structure DiskCacheShutdownState where
  ioDispatched : Bool := false
  diskCacheInitialized : Bool := false
  suspended : Bool := false
  diskCacheShutdownCount : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Entering `update()` dispatches on `dispatchers.IO`, realizes `val cache = diskCache.value`,
and suspends indefinitely at `awaitCancellation()` without shutting down prematurely. -/
def enterDiskCacheShutdownUpdate (s : DiskCacheShutdownState) : DiskCacheShutdownState :=
  { s with
    ioDispatched := true
    diskCacheInitialized := true
    suspended := true }

/-- Cancelling the suspended `awaitCancellation()` coroutine executes the `finally` handler,
invoking `cache.shutdown()` and leaving the `Updatable` no longer suspended. -/
def cancelDiskCacheShutdownUpdate (s : DiskCacheShutdownState) : DiskCacheShutdownState :=
  if s.suspended then
    { s with
      suspended := false
      diskCacheShutdownCount := s.diskCacheShutdownCount + 1 }
  else
    s

/-- Safety invariant for the disk-cache shutdown `Updatable`:
1. While suspended, `dispatchers.IO` was entered and the disk cache was materialized.
2. `cache.shutdown()` can only have run after the disk cache was materialized. -/
def DiskCacheShutdownInvariant (s : DiskCacheShutdownState) : Prop :=
  (s.suspended = true → s.ioDispatched = true ∧ s.diskCacheInitialized = true) ∧
  (s.diskCacheShutdownCount > 0 → s.diskCacheInitialized = true)

/-- Modeled configuration produced by `ImageLoaderDiskCacheBindings.providesDiskCache`. -/
structure DiskCacheConfig where
  directoryBase : String
  directorySubpath : String
  fileSystemId : Nat
  cleanupContextId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Canonical disk cache directory name under `FileSystem.SYSTEM_TEMPORARY_DIRECTORY`. -/
def diskCacheSubpath : String := "coil3_disk_cache"

/-- Model of `ImageLoaderDiskCacheBindings.providesDiskCache(dispatchers, fileSystem)`. -/
def buildDiskCacheConfig (tempDir : String) (ioContextId fileSystemId : Nat) : DiskCacheConfig :=
  { directoryBase := tempDir
    directorySubpath := diskCacheSubpath
    fileSystemId := fileSystemId
    cleanupContextId := ioContextId }

/-- Modeled configuration produced by `ImageLoaderBindings.providesMemoryCache`. -/
structure MemoryCacheConfig where
  platformContextId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Model of `ImageLoaderBindings.providesMemoryCache(context)`. -/
def buildMemoryCacheConfig (platformContextId : Nat) : MemoryCacheConfig :=
  { platformContextId := platformContextId }

/-- Model of `fetcherFactoriesWithType.map { it.fetcherFactory to it.type }`. -/
def mapFetcherFactories (entries : List FetcherFactoryEntry) : List (Nat × Nat) :=
  entries.map (fun e => (e.factoryId, e.typeId))

/-- Model of `keyers.forEach { it.addTo(this) }` producing `(keyer, type)` registrations. -/
def registerKeyers (entries : List KeyerEntry) : List (Nat × Nat) :=
  entries.map (fun e => (e.keyerId, e.typeId))

/-- Modeled configuration produced by `ImageLoaderBindings.providesImageLoader`. -/
structure ImageLoaderConfig where
  platformContextId : Nat
  fileSystemId : Nat
  memoryCacheLazyId : Nat
  diskCacheLazyId : Nat
  fetcherFactories : List (Nat × Nat)
  keyers : List (Nat × Nat)
  coroutineContextId : Nat
  mainCoroutineContextId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Model of `ImageLoaderBindings.providesImageLoader(...)`. -/
def buildImageLoaderConfig
    (platformContextId memoryCacheLazyId diskCacheLazyId : Nat)
    (fetchers : List FetcherFactoryEntry)
    (keyers : List KeyerEntry)
    (ioContextId mainImmediateContextId fileSystemId : Nat) : ImageLoaderConfig :=
  { platformContextId := platformContextId
    fileSystemId := fileSystemId
    memoryCacheLazyId := memoryCacheLazyId
    diskCacheLazyId := diskCacheLazyId
    fetcherFactories := mapFetcherFactories fetchers
    keyers := registerKeyers keyers
    coroutineContextId := ioContextId
    mainCoroutineContextId := mainImmediateContextId }

end ImageLoader.Model

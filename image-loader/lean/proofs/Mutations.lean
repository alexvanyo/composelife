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

namespace ImageLoader.Mutations
open ImageLoader.Model

/-- Non-vacuity witness: closing an uninitialized `Lazy<ImageLoader>` skips both init and shutdown,
while materializing and then closing shuts it down once; similarly, entering and cancelling the
disk-cache shutdown `Updatable` shuts down the disk cache exactly once. -/
theorem imageLoader_full_lifecycle_nonvacuous :
    let l0 : LazyImageLoaderState := {}
    let l1 := shutdownImageLoader l0
    let l2 := lazyGetValue l1
    let l3 := shutdownImageLoader l2
    let d0 : DiskCacheShutdownState := {}
    let d1 := enterDiskCacheShutdownUpdate d0
    let d2 := cancelDiskCacheShutdownUpdate d1
    l1.initialized = false ∧
    l1.initCount = 0 ∧
    l1.shutdownCount = 0 ∧
    l3.initialized = true ∧
    l3.initCount = 1 ∧
    l3.shutdownCount = 1 ∧
    d1.suspended = true ∧
    d1.diskCacheShutdownCount = 0 ∧
    d2.suspended = false ∧
    d2.diskCacheShutdownCount = 1 := by
  decide +kernel

/-- Mutant 1: `shutdownImageLoader` forgetting the `isInitialized()` guard spuriously initializes
and shuts down an unused `ImageLoader` on graph close. -/
def mutantShutdownUnchecked (s : LazyImageLoaderState) : LazyImageLoaderState :=
  let s1 := lazyGetValue s
  { s1 with shutdownCount := s1.shutdownCount + 1 }

theorem mutantShutdownUnchecked_violates_no_spurious_init :
    let l0 : LazyImageLoaderState := {}
    let l1 := mutantShutdownUnchecked l0
    l1.initialized ≠ false ∧ l1.initCount ≠ 0 ∧ l1.shutdownCount ≠ 0 := by
  decide +kernel

/-- Mutant 2: `shutdownImageLoader` dropping `shutdown()` leaves an initialized `ImageLoader`
unclosed on graph close. -/
def mutantShutdownNoOp (s : LazyImageLoaderState) : LazyImageLoaderState := s

theorem mutantShutdownNoOp_violates_initialized_shutdown :
    let l0 := lazyGetValue {}
    let l1 := mutantShutdownNoOp l0
    l1.shutdownCount ≠ l0.shutdownCount + 1 := by
  decide +kernel

/-- Mutant 3: omitting `finally { cache.shutdown() }` in the disk-cache shutdown `Updatable`
violates `cancelDiskCacheShutdownUpdate_runs_finally_shutdown`. -/
def mutantCancelNoShutdown (s : DiskCacheShutdownState) : DiskCacheShutdownState :=
  { s with suspended := false }

theorem mutantCancelNoShutdown_violates_finally_shutdown :
    let d1 := enterDiskCacheShutdownUpdate {}
    let d2 := mutantCancelNoShutdown d1
    d2.diskCacheShutdownCount ≠ d1.diskCacheShutdownCount + 1 := by
  decide +kernel

end ImageLoader.Mutations

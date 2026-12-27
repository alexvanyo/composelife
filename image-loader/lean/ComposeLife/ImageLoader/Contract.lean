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

import Jvm.Semantics
import ComposeLife.ImageLoader.Model
import ComposeLife.Updatable.Contract

namespace ComposeLife.ImageLoader.Contract

open ImageLoader.Model

/-- Exact JVM class, method, and descriptor strings for `:image-loader`. -/
def imageLoaderLifecycleClass : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderLifecycle"
def imageLoaderLifecycleDefaultImplsClass : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderLifecycle$DefaultImpls"
def shutdownImageLoaderMethod : String := "shutdownImageLoader"
def shutdownImageLoaderDesc : String := "(Lkotlin/Lazy;)V"

def imageLoaderBindingsClass : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings"
def imageLoaderBindingsCompanionClass : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion"
def imageLoaderDiskCacheBindingsClass : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings"
def imageLoaderDiskCacheBindingsCompanionClass : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion"
def platformContextBindingsClass : String :=
  "com/alexvanyo/composelife/imageloader/di/PlatformContextBindings"
def platformContextBindingsCompanionClass : String :=
  "com/alexvanyo/composelife/imageloader/di/PlatformContextBindings$Companion"

/-- Exact JVM class name of the concrete Coil disk-cache shutdown `Updatable` implementation
contributed into `AppScope` (for downstream closed-world `Updatable` dispatch). -/
def diskCacheShutdownUpdatableClass : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1"

/-- Exact JVM class names of all five Metro DI factories in `:image-loader`. -/
def providesImageLoaderMetroFactoryClass : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesImageLoaderMetroFactory"
def providesMemoryCacheMetroFactoryClass : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesMemoryCacheMetroFactory"
def providesDiskCacheMetroFactoryClass : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheMetroFactory"
def providesDiskCacheShutdownIntoUpdatableMetroFactoryClass : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheShutdownIntoUpdatableMetroFactory"
def providesPlatformContextMetroFactoryClass : String :=
  "com/alexvanyo/composelife/imageloader/di/PlatformContextBindings$Companion$ProvidesPlatformContextMetroFactory"

/-- Cross-module assume-guarantee contract for `ImageLoaderLifecycle.shutdownImageLoader` exported
to downstream modules (`:desktop-app`):
- `uninitializedSkipsShutdown`: when `imageLoader.isInitialized()` is `false`, calling
  `shutdownImageLoader(imageLoader)` returns normally without materializing `imageLoader.value`
  (zero spurious initialization) and without calling `ImageLoader.shutdown()`.
- `initializedShutsDown`: when `imageLoader.isInitialized()` is `true`, calling
  `shutdownImageLoader(imageLoader)` reads the already-initialized `ImageLoader` and invokes
  `shutdown()` once without triggering any new initialization.

Discharged against compiled `:image-loader` JVM bytecode in
`image-loader/lean/proofs/KotlinJvmEquiv/DiskCacheShutdownEquiv.lean`. -/
structure ImageLoaderLifecycleContract {Heap : Type}
    (isInitializedOf : Heap → Bool)
    (initCountOf : Heap → Nat)
    (shutdownCountOf : Heap → Nat)
    (invokeShutdownImageLoader : Heap → Option Heap) : Prop where
  uninitializedSkipsShutdown :
    ∀ hp,
      isInitializedOf hp = false →
      ∃ hp',
        invokeShutdownImageLoader hp = some hp' ∧
        isInitializedOf hp' = false ∧
        initCountOf hp' = initCountOf hp ∧
        shutdownCountOf hp' = shutdownCountOf hp
  initializedShutsDown :
    ∀ hp,
      isInitializedOf hp = true →
      ∃ hp',
        invokeShutdownImageLoader hp = some hp' ∧
        initCountOf hp' = initCountOf hp ∧
        shutdownCountOf hp' = shutdownCountOf hp + 1

/-- Cross-module assume-guarantee contract for the Coil disk-cache shutdown `Updatable`
(`ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1`) exported to
downstream modules (`:desktop-app`):
- `updateDispatchesOnIoAndSuspends`: calling `update(cont)` switches to `dispatchers.IO` via
  `withContext` and suspends with `COROUTINE_SUSPENDED` without returning normally.
- `bodyRealizesCacheAndSuspends`: entering the `withContext` body (`label = 0`) evaluates
  `diskCache.value`, stores the resolved `DiskCache`, and suspends at `awaitCancellation()`
  without prematurely shutting down the disk cache.
- `bodyCancellationShutsDownCache`: cancelling the suspended `awaitCancellation()` coroutine runs
  the lifted `finally` exception handler, invoking `DiskCache.shutdown()` once and rethrowing
  `CancellationException`.

Discharged against compiled `:image-loader` JVM bytecode in
`image-loader/lean/proofs/KotlinJvmEquiv/DiskCacheShutdownEquiv.lean`. -/
structure DiskCacheShutdownUpdatableContract {Ext Heap : Type}
    (ioDispatchedCountOf : Heap → Nat)
    (diskCacheGetCountOf : Heap → Nat)
    (diskCacheShutdownCountOf : Heap → Nat)
    (invokeUpdateEnter : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeBodyEnter : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeBodyCancel : Heap → Option (Jvm.JvmVal Ext × Heap))
    (suspendedVal : Jvm.JvmVal Ext)
    (cancelExVal : Jvm.JvmVal Ext) : Prop where
  updateDispatchesOnIoAndSuspends :
    ∀ hp,
      ∃ hp',
        invokeUpdateEnter hp = some (suspendedVal, hp') ∧
        ioDispatchedCountOf hp' = ioDispatchedCountOf hp + 1
  bodyRealizesCacheAndSuspends :
    ∀ hp,
      ∃ hp',
        invokeBodyEnter hp = some (suspendedVal, hp') ∧
        diskCacheGetCountOf hp' = diskCacheGetCountOf hp + 1 ∧
        diskCacheShutdownCountOf hp' = diskCacheShutdownCountOf hp
  bodyCancellationShutsDownCache :
    ∀ hp,
      ∃ hp',
        invokeBodyCancel hp = some (cancelExVal, hp') ∧
        diskCacheShutdownCountOf hp' = diskCacheShutdownCountOf hp + 1

end ComposeLife.ImageLoader.Contract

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

namespace ImageLoader.KotlinJvmVerification
open ImageLoader.JvmVerification
open ImageLoader.KotlinJvmBytecode

/-!
# Layered Intra-Module JVM Bytecode Dispatch Hooks for `:image-loader`

Every intra-module call between `:image-loader` classes (constructors, getters, helper functions,
Metro factories, `ImageLoaderLifecycle`, and the disk-cache shutdown `Updatable` coroutines) is
dispatched directly to its real lifted `*_prog` bytecode program in strict DAG order (Layers 1–5),
eliminating all intra-module mocks.
-/

private def runVoidSub (hooks : Jvm.JvmHooks ImageLoaderExt ImageLoaderHeap) (fuel : Nat)
    (prog : List JvmInstr) (slots : List (Nat × ImageLoaderVal))
    (st : ImageLoaderState) (rest : List ImageLoaderVal) :
    Sum (Option ImageLoaderState) (Option ImageLoaderVal) :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (initImageLoaderJvmState slots st.heap st.jvmHeap) with
  | some (.unit, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
  | _ => .inr none

private def runValSub (hooks : Jvm.JvmHooks ImageLoaderExt ImageLoaderHeap) (fuel : Nat)
    (prog : List JvmInstr) (slots : List (Nat × ImageLoaderVal))
    (st : ImageLoaderState) (rest : List ImageLoaderVal) :
    Sum (Option ImageLoaderState) (Option ImageLoaderVal) :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (initImageLoaderJvmState slots st.heap st.jvmHeap) with
  | some (rv, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
  | none => .inr none

/-! ### Layer 1: Leaf Intra-Module Constructors, Getters & Leaf Providers -/

def imageLoaderL1StepInvokeSpecial (st : ImageLoaderState) (cls method desc : String) :
    Sum (Option ImageLoaderState) (Option ImageLoaderVal) :=
  match cls with
  | "com/alexvanyo/composelife/imageloader/di/FetcherFactoryWithType" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/reflect/KClass;Lcoil3/fetch/Fetcher$Factory;)V",
        ff :: ty :: self :: rest =>
      runVoidSub imageLoaderBaseHooks 25 FetcherFactoryWithType_init_prog
        [(0, self), (1, ty), (2, ff)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/KeyerWithType" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/reflect/KClass;Lcoil3/key/Keyer;)V",
        kr :: ty :: self :: rest =>
      runVoidSub imageLoaderBaseHooks 25 KeyerWithType_init_prog
        [(0, self), (1, ty), (2, kr)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      runVoidSub imageLoaderBaseHooks 10 ImageLoaderBindings_Companion_init_prog
        [(0, self)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$providesImageLoader$1" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/Object;)V", recv :: self :: rest =>
      runVoidSub imageLoaderBaseHooks 15 ImageLoaderBindings_Companion_providesImageLoader_1_init_prog
        [(0, self), (1, recv)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$providesImageLoader$2" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/Object;)V", recv :: self :: rest =>
      runVoidSub imageLoaderBaseHooks 15 ImageLoaderBindings_Companion_providesImageLoader_2_init_prog
        [(0, self), (1, recv)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesImageLoaderMetroFactory" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
        p7 :: p6 :: p5 :: p4 :: p3 :: p2 :: p1 :: self :: rest =>
      runVoidSub imageLoaderBaseHooks 35 ImageLoaderBindings_Companion_ProvidesImageLoaderMetroFactory_init_prog
        [(0, self), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5), (6, p6), (7, p7)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesImageLoaderMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      runVoidSub imageLoaderBaseHooks 10
        ImageLoaderBindings_Companion_ProvidesImageLoaderMetroFactory_Companion_init_prog
        [(0, self)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesMemoryCacheMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: self :: rest =>
      runVoidSub imageLoaderBaseHooks 15 ImageLoaderBindings_Companion_ProvidesMemoryCacheMetroFactory_init_prog
        [(0, self), (1, p1)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesMemoryCacheMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      runVoidSub imageLoaderBaseHooks 10
        ImageLoaderBindings_Companion_ProvidesMemoryCacheMetroFactory_Companion_init_prog
        [(0, self)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      runVoidSub imageLoaderBaseHooks 10 ImageLoaderDiskCacheBindings_Companion_init_prog
        [(0, self)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
        p2 :: p1 :: self :: rest =>
      runVoidSub imageLoaderBaseHooks 20
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheMetroFactory_init_prog
        [(0, self), (1, p1), (2, p2)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      runVoidSub imageLoaderBaseHooks 10
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheMetroFactory_Companion_init_prog
        [(0, self)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheShutdownIntoUpdatableMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
        p2 :: p1 :: self :: rest =>
      runVoidSub imageLoaderBaseHooks 20
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheShutdownIntoUpdatableMetroFactory_init_prog
        [(0, self), (1, p1), (2, p2)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheShutdownIntoUpdatableMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      runVoidSub imageLoaderBaseHooks 10
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheShutdownIntoUpdatableMetroFactory_Companion_init_prog
        [(0, self)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lkotlin/Lazy;)V",
        dc :: disp :: self :: rest =>
      runVoidSub imageLoaderBaseHooks 20
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_init_prog
        [(0, self), (1, disp), (2, dc)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1$update$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1;Lkotlin/coroutines/Continuation;)V",
        cont :: this0 :: self :: rest =>
      runVoidSub imageLoaderBaseHooks 20
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_1_init_prog
        [(0, self), (1, this0), (2, cont)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1$update$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/Lazy;Lkotlin/coroutines/Continuation;)V",
        cont :: dc :: self :: rest =>
      runVoidSub imageLoaderBaseHooks 20
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_init_prog
        [(0, self), (1, dc), (2, cont)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/PlatformContextBindings$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      runVoidSub imageLoaderBaseHooks 10 PlatformContextBindings_Companion_init_prog
        [(0, self)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/PlatformContextBindings$Companion$ProvidesPlatformContextMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      runVoidSub imageLoaderBaseHooks 10
        PlatformContextBindings_Companion_ProvidesPlatformContextMetroFactory_init_prog
        [(0, self)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderLifecycle" =>
    match method, desc, st.stack with
    | "shutdownImageLoader", "(Lkotlin/Lazy;)V", lazyIl :: self :: rest =>
      runVoidSub imageLoaderBaseHooks 25 ImageLoaderLifecycle_shutdownImageLoader_prog
        [(0, self), (1, lazyIl)] st rest
    | _, _, _ => .inr none
  | _ => imageLoaderBaseHooks.stepInvokeSpecial st cls method desc

def imageLoaderL1StepInvokeVirtual (st : ImageLoaderState) (cls method desc : String) :
    Sum (Option ImageLoaderState) (Option ImageLoaderVal) :=
  match cls with
  | "com/alexvanyo/composelife/imageloader/di/FetcherFactoryWithType" =>
    match method, desc, st.stack with
    | "getType", "()Lkotlin/reflect/KClass;", self :: rest =>
      runValSub imageLoaderBaseHooks 10 FetcherFactoryWithType_getType_prog [(0, self)] st rest
    | "getFetcherFactory", "()Lcoil3/fetch/Fetcher$Factory;", self :: rest =>
      runValSub imageLoaderBaseHooks 10 FetcherFactoryWithType_getFetcherFactory_prog [(0, self)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/KeyerWithType" =>
    match method, desc, st.stack with
    | "getType", "()Lkotlin/reflect/KClass;", self :: rest =>
      runValSub imageLoaderBaseHooks 10 KeyerWithType_getType_prog [(0, self)] st rest
    | "getKeyer", "()Lcoil3/key/Keyer;", self :: rest =>
      runValSub imageLoaderBaseHooks 10 KeyerWithType_getKeyer_prog [(0, self)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/PlatformContextBindings$Companion" =>
    match method, desc, st.stack with
    | "providesPlatformContext$ComposeLife_image_loader", "()Lcoil3/PlatformContext;", self :: rest =>
      runValSub imageLoaderBaseHooks 10
        PlatformContextBindings_Companion_providesPlatformContext_ComposeLife_image_loader_prog
        [(0, self)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion" =>
    match method, desc, st.stack with
    | "providesMemoryCache$ComposeLife_image_loader", "(Lcoil3/PlatformContext;)Lcoil3/memory/MemoryCache;",
        ctx :: self :: rest =>
      runValSub imageLoaderBaseHooks 25
        ImageLoaderBindings_Companion_providesMemoryCache_ComposeLife_image_loader_prog
        [(0, self), (1, ctx)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion" =>
    match method, desc, st.stack with
    | "providesDiskCache$ComposeLife_image_loader",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lokio/FileSystem;)Lcoil3/disk/DiskCache;",
        fs :: disp :: self :: rest =>
      runValSub imageLoaderBaseHooks 35
        ImageLoaderDiskCacheBindings_Companion_providesDiskCache_ComposeLife_image_loader_prog
        [(0, self), (1, disp), (2, fs)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1$update$2" =>
    match method, desc, st.stack with
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: self :: rest =>
      runValSub imageLoaderBaseHooks 40
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_invokeSuspend_prog
        [(0, self), (1, arg)] st rest
    | _, _, _ => .inr none
  | _ => imageLoaderBaseHooks.stepInvokeVirtual st cls method desc

def imageLoaderL1Hooks : Jvm.JvmHooks ImageLoaderExt ImageLoaderHeap :=
  { imageLoaderBaseHooks with
    stepInvokeSpecial := imageLoaderL1StepInvokeSpecial
    stepInvokeVirtual := imageLoaderL1StepInvokeVirtual }

/-! ### Layer 2: Synthetic Constructors, Helper Calls, Companion Methods & Coroutine Dispatch -/

def imageLoaderL2StepInvokeSpecial (st : ImageLoaderState) (cls method desc : String) :
    Sum (Option ImageLoaderState) (Option ImageLoaderVal) :=
  match cls with
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesImageLoaderMetroFactory" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: p7 :: p6 :: p5 :: p4 :: p3 :: p2 :: p1 :: self :: rest =>
      runVoidSub imageLoaderL1Hooks 20
        ImageLoaderBindings_Companion_ProvidesImageLoaderMetroFactory_init_1_prog
        [(0, self), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5), (6, p6), (7, p7), (8, marker)] st rest
    | _, _, _ => imageLoaderL1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesMemoryCacheMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: p1 :: self :: rest =>
      runVoidSub imageLoaderL1Hooks 20
        ImageLoaderBindings_Companion_ProvidesMemoryCacheMetroFactory_init_1_prog
        [(0, self), (1, p1), (2, marker)] st rest
    | _, _, _ => imageLoaderL1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: p2 :: p1 :: self :: rest =>
      runVoidSub imageLoaderL1Hooks 20
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheMetroFactory_init_1_prog
        [(0, self), (1, p1), (2, p2), (3, marker)] st rest
    | _, _, _ => imageLoaderL1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheShutdownIntoUpdatableMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: p2 :: p1 :: self :: rest =>
      runVoidSub imageLoaderL1Hooks 20
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheShutdownIntoUpdatableMetroFactory_init_1_prog
        [(0, self), (1, p1), (2, p2), (3, marker)] st rest
    | _, _, _ => imageLoaderL1StepInvokeSpecial st cls method desc
  | _ => imageLoaderL1StepInvokeSpecial st cls method desc

def imageLoaderL2StepInvokeStatic (st : ImageLoaderState) (cls method desc : String) :
    Sum (Option ImageLoaderState) (Option ImageLoaderVal) :=
  match cls with
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderKeyerBindingsKt" =>
    match method, desc, st.stack with
    | "addTo", "(Lcom/alexvanyo/composelife/imageloader/di/KeyerWithType;Lcoil3/ComponentRegistry$Builder;)V",
        builder :: kwt :: rest =>
      runVoidSub imageLoaderL1Hooks 25 ImageLoaderKeyerBindingsKt_addTo_prog
        [(0, kwt), (1, builder)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderLifecycle" =>
    match method, desc, st.stack with
    | "access$shutdownImageLoader$jd", "(Lcom/alexvanyo/composelife/imageloader/di/ImageLoaderLifecycle;Lkotlin/Lazy;)V",
        lazyIl :: self :: rest =>
      runVoidSub imageLoaderL1Hooks 15 ImageLoaderLifecycle_access_shutdownImageLoader_jd_prog
        [(0, self), (1, lazyIl)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/PlatformContextBindings$Companion$ProvidesPlatformContextMetroFactory" =>
    match method, desc, st.stack with
    | "providesPlatformContext", "()Lcoil3/PlatformContext;", rest =>
      runValSub imageLoaderL1Hooks 15
        PlatformContextBindings_Companion_ProvidesPlatformContextMetroFactory_providesPlatformContext_prog
        [] st rest
    | _, _, _ => .inr none
  | _ => imageLoaderBaseHooks.stepInvokeStatic st cls method desc

def imageLoaderL2StepInvokeVirtual (st : ImageLoaderState) (cls method desc : String) :
    Sum (Option ImageLoaderState) (Option ImageLoaderVal) :=
  match cls with
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion" =>
    match method, desc, st.stack with
    | "providesDiskCacheShutdownIntoUpdatable$ComposeLife_image_loader",
        "(Lkotlin/Lazy;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;)Lcom/alexvanyo/composelife/updatable/Updatable;",
        disp :: dc :: self :: rest =>
      runValSub imageLoaderL1Hooks 25
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_ComposeLife_image_loader_prog
        [(0, self), (1, dc), (2, disp)] st rest
    | _, _, _ => imageLoaderL1StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1" =>
    match method, desc, st.stack with
    | "update", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;", cont :: self :: rest =>
      runValSub imageLoaderL1Hooks 80
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_prog
        [(0, self), (1, cont)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1$update$2" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: recv :: self :: rest =>
      runValSub imageLoaderL1Hooks 20
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_create_prog
        [(0, self), (1, recv), (2, cont)] st rest
    | _, _, _ => imageLoaderL1StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesMemoryCacheMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "providesMemoryCache", "(Lcoil3/PlatformContext;)Lcoil3/memory/MemoryCache;",
        ctx :: self :: rest =>
      runValSub imageLoaderL1Hooks 20
        ImageLoaderBindings_Companion_ProvidesMemoryCacheMetroFactory_Companion_providesMemoryCache_prog
        [(0, self), (1, ctx)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "providesDiskCache",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lokio/FileSystem;)Lcoil3/disk/DiskCache;",
        fs :: disp :: self :: rest =>
      runValSub imageLoaderL1Hooks 25
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheMetroFactory_Companion_providesDiskCache_prog
        [(0, self), (1, disp), (2, fs)] st rest
    | _, _, _ => .inr none
  | _ => imageLoaderL1StepInvokeVirtual st cls method desc

def imageLoaderL2Hooks : Jvm.JvmHooks ImageLoaderExt ImageLoaderHeap :=
  { imageLoaderL1Hooks with
    stepInvokeSpecial := imageLoaderL2StepInvokeSpecial
    stepInvokeStatic := imageLoaderL2StepInvokeStatic
    stepInvokeVirtual := imageLoaderL2StepInvokeVirtual }

/-! ### Layer 3: Full `providesImageLoader`, Factory `Companion.create`, and `$update$2.invoke` -/

def imageLoaderL3StepInvokeVirtual (st : ImageLoaderState) (cls method desc : String) :
    Sum (Option ImageLoaderState) (Option ImageLoaderVal) :=
  match cls with
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion" =>
    match method, desc, st.stack with
    | "providesImageLoader$ComposeLife_image_loader",
        "(Lcoil3/PlatformContext;Lkotlin/Lazy;Lkotlin/Lazy;Ljava/util/Set;Ljava/util/Set;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lokio/FileSystem;)Lcoil3/ImageLoader;",
        fs :: disp :: keyers :: fetchers :: dc :: mc :: ctx :: self :: rest =>
      runValSub imageLoaderL2Hooks 160
        ImageLoaderBindings_Companion_providesImageLoader_ComposeLife_image_loader_prog
        [(0, self), (1, ctx), (2, mc), (3, dc), (4, fetchers), (5, keyers), (6, disp), (7, fs)] st rest
    | _, _, _ => imageLoaderL2StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesImageLoaderMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesImageLoaderMetroFactory;",
        p7 :: p6 :: p5 :: p4 :: p3 :: p2 :: p1 :: self :: rest =>
      runValSub imageLoaderL2Hooks 50
        ImageLoaderBindings_Companion_ProvidesImageLoaderMetroFactory_Companion_create_prog
        [(0, self), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5), (6, p6), (7, p7)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesMemoryCacheMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create",
        "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesMemoryCacheMetroFactory;",
        p1 :: self :: rest =>
      runValSub imageLoaderL2Hooks 25
        ImageLoaderBindings_Companion_ProvidesMemoryCacheMetroFactory_Companion_create_prog
        [(0, self), (1, p1)] st rest
    | _, _, _ => imageLoaderL2StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheMetroFactory;",
        p2 :: p1 :: self :: rest =>
      runValSub imageLoaderL2Hooks 30
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheMetroFactory_Companion_create_prog
        [(0, self), (1, p1), (2, p2)] st rest
    | _, _, _ => imageLoaderL2StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheShutdownIntoUpdatableMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheShutdownIntoUpdatableMetroFactory;",
        p2 :: p1 :: self :: rest =>
      runValSub imageLoaderL2Hooks 30
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheShutdownIntoUpdatableMetroFactory_Companion_create_prog
        [(0, self), (1, p1), (2, p2)] st rest
    | "providesDiskCacheShutdownIntoUpdatable",
        "(Lkotlin/Lazy;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;)Lcom/alexvanyo/composelife/updatable/Updatable;",
        disp :: dc :: self :: rest =>
      runValSub imageLoaderL2Hooks 25
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheShutdownIntoUpdatableMetroFactory_Companion_providesDiskCacheShutdownIntoUpdatable_prog
        [(0, self), (1, dc), (2, disp)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/PlatformContextBindings$Companion$ProvidesPlatformContextMetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcoil3/PlatformContext;", self :: rest =>
      runValSub imageLoaderL2Hooks 15
        PlatformContextBindings_Companion_ProvidesPlatformContextMetroFactory_invoke_prog
        [(0, self)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1$update$2" =>
    match method, desc, st.stack with
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: self :: rest =>
      runValSub imageLoaderL2Hooks 25
        ImageLoaderDiskCacheBindings_Companion_providesDiskCacheShutdownIntoUpdatable_1_update_2_invoke_prog
        [(0, self), (1, scope), (2, cont)] st rest
    | _, _, _ => imageLoaderL2StepInvokeVirtual st cls method desc
  | _ => imageLoaderL2StepInvokeVirtual st cls method desc

def imageLoaderL3Hooks : Jvm.JvmHooks ImageLoaderExt ImageLoaderHeap :=
  { imageLoaderL2Hooks with stepInvokeVirtual := imageLoaderL3StepInvokeVirtual }

/-! ### Layer 4: `ProvidesImageLoaderMetroFactory$Companion.providesImageLoader` & Factory `invoke` -/

def imageLoaderL4StepInvokeVirtual (st : ImageLoaderState) (cls method desc : String) :
    Sum (Option ImageLoaderState) (Option ImageLoaderVal) :=
  match cls with
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesImageLoaderMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "providesImageLoader",
        "(Lcoil3/PlatformContext;Lkotlin/Lazy;Lkotlin/Lazy;Ljava/util/Set;Ljava/util/Set;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lokio/FileSystem;)Lcoil3/ImageLoader;",
        fs :: disp :: keyers :: fetchers :: dc :: mc :: ctx :: self :: rest =>
      runValSub imageLoaderL3Hooks 45
        ImageLoaderBindings_Companion_ProvidesImageLoaderMetroFactory_Companion_providesImageLoader_prog
        [(0, self), (1, ctx), (2, mc), (3, dc), (4, fetchers), (5, keyers), (6, disp), (7, fs)] st rest
    | _, _, _ => imageLoaderL3StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesMemoryCacheMetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcoil3/memory/MemoryCache;", self :: rest =>
      runValSub imageLoaderL3Hooks 25
        ImageLoaderBindings_Companion_ProvidesMemoryCacheMetroFactory_invoke_prog
        [(0, self)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheMetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcoil3/disk/DiskCache;", self :: rest =>
      runValSub imageLoaderL3Hooks 30
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheMetroFactory_invoke_prog
        [(0, self)] st rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheShutdownIntoUpdatableMetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/updatable/Updatable;", self :: rest =>
      runValSub imageLoaderL3Hooks 30
        ImageLoaderDiskCacheBindings_Companion_ProvidesDiskCacheShutdownIntoUpdatableMetroFactory_invoke_prog
        [(0, self)] st rest
    | _, _, _ => .inr none
  | _ => imageLoaderL3StepInvokeVirtual st cls method desc

def imageLoaderL4Hooks : Jvm.JvmHooks ImageLoaderExt ImageLoaderHeap :=
  { imageLoaderL3Hooks with stepInvokeVirtual := imageLoaderL4StepInvokeVirtual }

/-! ### Layer 5: Top-Level `ProvidesImageLoaderMetroFactory.invoke` Bridge Dispatch -/

def imageLoaderDispatchStepInvokeVirtual (st : ImageLoaderState) (cls method desc : String) :
    Sum (Option ImageLoaderState) (Option ImageLoaderVal) :=
  match cls with
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesImageLoaderMetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcoil3/ImageLoader;", self :: rest =>
      runValSub imageLoaderL4Hooks 50
        ImageLoaderBindings_Companion_ProvidesImageLoaderMetroFactory_invoke_prog
        [(0, self)] st rest
    | _, _, _ => .inr none
  | _ => imageLoaderL4StepInvokeVirtual st cls method desc

/-- Complete intra-module dispatch hooks for `:image-loader`. -/
def imageLoaderDispatchHooks : Jvm.JvmHooks ImageLoaderExt ImageLoaderHeap :=
  { imageLoaderL4Hooks with stepInvokeVirtual := imageLoaderDispatchStepInvokeVirtual }

end ImageLoader.KotlinJvmVerification

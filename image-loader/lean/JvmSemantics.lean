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

import Jvm
import Jvm.Coroutines
import ComposeLife.ExternalDeps.Contract
import models.ImageLoaderModel

namespace ImageLoader.JvmVerification

export Jvm (JvmInstr setLocal)

/-- Domain-specific JVM extension values for `:image-loader`. -/
inductive ImageLoaderExt where
  | unit
  | coroutineSuspended
  | coroutineContext (id : Nat)
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | platformContext (id : Nat)
  | fileSystem (id : Nat)
  | okioPath (path : String)
  | dispatchers (ioCtxId : Nat) (mainImmediateCtxId : Nat)
  | kClass (name : String)
  | fetcherFactory (id : Nat)
  | keyer (id : Nat)
  | memoryCache (id : Nat)
  | diskCache (id : Nat)
  | imageLoader (id : Nat)
  | lazyMemoryCache (id : Nat)
  | lazyDiskCache (id : Nat)
  | lazyImageLoader (id : Nat)
  | provider (id : Nat)
  | doubleCheckCompanion
  | iter (id : Nat)
  | setRef (id : Nat)
  | fetcherFactoriesLambda (setId : Nat)
  | mainContextLambda (ioCtxId : Nat) (mainImmediateCtxId : Nat)
  | cancelEx
  | resultFailure (ex : ImageLoaderExt)
  | anyRef (tag : Nat)
  deriving Repr, Inhabited

/-- Record of a `MemoryCache` constructed by `MemoryCache.Builder.build()`. -/
structure BuiltMemoryCache where
  id : Nat
  contextId : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- Record of a `DiskCache` constructed by `DiskCache.Builder.build()`. -/
structure BuiltDiskCache where
  id : Nat
  directory : Option String
  fileSystemId : Option Nat
  cleanupContextId : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- Record of an `ImageLoader` constructed by `ImageLoader.Builder.build()`. -/
structure BuiltImageLoader where
  id : Nat
  contextId : Option Nat
  fileSystemId : Option Nat
  memoryCacheFnAddr : Option Nat
  diskCacheFnAddr : Option Nat
  componentsAddr : Option Nat
  coroutineContextId : Option Nat
  mainContextLambda : Option (Nat × Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Auxiliary heap capturing Coil builders, `Lazy<ImageLoader>` / `Lazy<DiskCache>` lifecycle
state, Metro `Provider` bindings, collections/iterators, and coroutine dispatch effects. -/
structure ImageLoaderHeap where
  -- Lazy<ImageLoader> lifecycle
  lazyImageLoaderInitialized : Bool := false
  lazyImageLoaderInitCount : Nat := 0
  imageLoaderShutdownCount : Nat := 0
  lastShutdownImageLoaderId : Option Nat := none
  -- Lazy<MemoryCache> / Lazy<DiskCache> lifecycle
  memoryCacheGetCount : Nat := 0
  diskCacheGetCount : Nat := 0
  diskCacheShutdownCount : Nat := 0
  lastShutdownDiskCacheId : Option Nat := none
  -- Built Coil artifacts
  nextMemoryCacheId : Nat := 0
  builtMemoryCaches : List BuiltMemoryCache := []
  nextDiskCacheId : Nat := 0
  builtDiskCaches : List BuiltDiskCache := []
  nextImageLoaderId : Nat := 0
  builtImageLoaders : List BuiltImageLoader := []
  nextRegistryId : Nat := 0
  registeredKeyers : List (Nat × List (Nat × String)) := []
  -- Metro providers
  providerValues : List (Nat × ImageLoaderExt) := []
  -- Collections & iterators
  sets : List (Nat × List (Jvm.JvmVal ImageLoaderExt)) := []
  nextIterId : Nat := 0
  iters : List (Nat × List (Jvm.JvmVal ImageLoaderExt)) := []
  nextListId : Nat := 0
  arrayLists : List (Nat × List (Jvm.JvmVal ImageLoaderExt)) := []
  -- Coroutine dispatch
  withContextSuspends : Bool := true
  withContextCount : Nat := 0
  lastWithContextCtxId : Option Nat := none
  lastWithContextFnAddr : Option Nat := none
  awaitCancellationSuspends : Bool := true
  awaitCancellationCount : Nat := 0
  deriving Inhabited

abbrev ImageLoaderVal := Jvm.JvmVal ImageLoaderExt
abbrev ImageLoaderState := Jvm.JvmState ImageLoaderExt ImageLoaderHeap

/-! ### Exact JVM Class Names -/

def clsFetcherFactoryWithType : String :=
  "com/alexvanyo/composelife/imageloader/di/FetcherFactoryWithType"
def clsKeyerWithType : String :=
  "com/alexvanyo/composelife/imageloader/di/KeyerWithType"
def clsImageLoaderBindings : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings"
def clsImageLoaderBindingsCompanion : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion"
def clsProvidesImageLoader1 : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$providesImageLoader$1"
def clsProvidesImageLoader2 : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$providesImageLoader$2"
def clsProvidesImageLoaderMetroFactory : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesImageLoaderMetroFactory"
def clsProvidesImageLoaderMetroFactoryCompanion : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesImageLoaderMetroFactory$Companion"
def clsProvidesMemoryCacheMetroFactory : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesMemoryCacheMetroFactory"
def clsProvidesMemoryCacheMetroFactoryCompanion : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesMemoryCacheMetroFactory$Companion"
def clsImageLoaderDiskCacheBindings : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings"
def clsImageLoaderDiskCacheBindingsCompanion : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion"
def clsProvidesDiskCacheMetroFactory : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheMetroFactory"
def clsProvidesDiskCacheMetroFactoryCompanion : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheMetroFactory$Companion"
def clsProvidesDiskCacheShutdownMetroFactory : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheShutdownIntoUpdatableMetroFactory"
def clsProvidesDiskCacheShutdownMetroFactoryCompanion : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheShutdownIntoUpdatableMetroFactory$Companion"
def clsDiskCacheShutdownUpdatable : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1"
def clsDiskCacheShutdownUpdateCont : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1$update$1"
def clsDiskCacheShutdownUpdateBody : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1$update$2"
def clsImageLoaderLifecycle : String :=
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderLifecycle"
def clsPlatformContextBindings : String :=
  "com/alexvanyo/composelife/imageloader/di/PlatformContextBindings"
def clsPlatformContextBindingsCompanion : String :=
  "com/alexvanyo/composelife/imageloader/di/PlatformContextBindings$Companion"
def clsProvidesPlatformContextMetroFactory : String :=
  "com/alexvanyo/composelife/imageloader/di/PlatformContextBindings$Companion$ProvidesPlatformContextMetroFactory"
def clsComponentRegistryBuilder : String := "coil3/ComponentRegistry$Builder"
def clsComponentRegistry : String := "coil3/ComponentRegistry"
def clsImageLoaderBuilder : String := "coil3/ImageLoader$Builder"
def clsMemoryCacheBuilder : String := "coil3/memory/MemoryCache$Builder"
def clsDiskCacheBuilder : String := "coil3/disk/DiskCache$Builder"
def clsArrayList : String := "java/util/ArrayList"

def initImageLoaderJvmState (slots : List (Nat × ImageLoaderVal))
    (hp : ImageLoaderHeap := {}) (jh : Jvm.JvmHeap ImageLoaderExt := {}) : ImageLoaderState :=
  Jvm.initJvmState slots (.i32 0) hp jh

/-! ### Auxiliary Heap Helpers -/

def ImageLoaderHeap.getProviderVal? (hp : ImageLoaderHeap) (pid : Nat) : Option ImageLoaderExt :=
  (hp.providerValues.find? (fun p => p.1 == pid)).map Prod.snd

def ImageLoaderHeap.getSetElems (hp : ImageLoaderHeap) (sid : Nat) : List ImageLoaderVal :=
  match hp.sets.find? (fun p => p.1 == sid) with
  | some (_, xs) => xs
  | none => []

def ImageLoaderHeap.getIter (hp : ImageLoaderHeap) (iid : Nat) : List ImageLoaderVal :=
  match hp.iters.find? (fun p => p.1 == iid) with
  | some (_, xs) => xs
  | none => []

def ImageLoaderHeap.setIter (hp : ImageLoaderHeap) (iid : Nat) (xs : List ImageLoaderVal) :
    ImageLoaderHeap :=
  { hp with iters := (iid, xs) :: hp.iters.filter (fun p => p.1 != iid) }

def ImageLoaderHeap.getArrayList (hp : ImageLoaderHeap) (lid : Nat) : List ImageLoaderVal :=
  match hp.arrayLists.find? (fun p => p.1 == lid) with
  | some (_, xs) => xs
  | none => []

def ImageLoaderHeap.setArrayList (hp : ImageLoaderHeap) (lid : Nat) (xs : List ImageLoaderVal) :
    ImageLoaderHeap :=
  { hp with arrayLists := (lid, xs) :: hp.arrayLists.filter (fun p => p.1 != lid) }

def ImageLoaderHeap.getRegKeyers (hp : ImageLoaderHeap) (rid : Nat) : List (Nat × String) :=
  match hp.registeredKeyers.find? (fun p => p.1 == rid) with
  | some (_, ks) => ks
  | none => []

def ImageLoaderHeap.setRegKeyers (hp : ImageLoaderHeap) (rid : Nat) (ks : List (Nat × String)) :
    ImageLoaderHeap :=
  { hp with registeredKeyers := (rid, ks) :: hp.registeredKeyers.filter (fun p => p.1 != rid) }

def getArrayListId? (jh : Jvm.JvmHeap ImageLoaderExt) (v : ImageLoaderVal) : Option Nat :=
  match jh.readField? v "listId" with
  | some (.i32 lid) => some lid.toNat
  | _ => none

def getRegId? (jh : Jvm.JvmHeap ImageLoaderExt) (v : ImageLoaderVal) : Option Nat :=
  match jh.readField? v "regId" with
  | some (.i32 rid) => some rid.toNat
  | _ => none

/-! ### Subtype, InstanceOf, CheckCast & Reference Equality -/

def imageLoaderIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$providesImageLoader$1",
      "kotlin/jvm/functions/Function0"
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$providesImageLoader$1",
      "kotlin/jvm/internal/PropertyReference0Impl"
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$providesImageLoader$2",
      "kotlin/jvm/functions/Function0"
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$providesImageLoader$2",
      "kotlin/jvm/internal/PropertyReference0Impl"
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1",
      "com/alexvanyo/composelife/updatable/Updatable"
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1$update$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1$update$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1$update$2",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1$update$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1$update$2",
      "kotlin/jvm/functions/Function2"
  | "java/util/ArrayList", "java/util/List"
  | "java/util/ArrayList", "java/util/Collection"
  | "java/util/ArrayList", "java/lang/Iterable"
  | "java/util/concurrent/CancellationException", "java/lang/IllegalStateException"
  | "java/util/concurrent/CancellationException", "java/lang/RuntimeException"
  | "java/util/concurrent/CancellationException", "java/lang/Exception"
  | "java/util/concurrent/CancellationException", "java/lang/Throwable"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "kotlin/KotlinNothingValueException", "java/lang/RuntimeException"
  | "kotlin/KotlinNothingValueException", "java/lang/Exception"
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

def imageLoaderCheckInstanceOf (cls : String) (v : ImageLoaderVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c ext =>
    match c, ext with
    | "kotlin/Unit", .unit => true
    | "kotlin/coroutines/CoroutineContext", .coroutineContext _ => true
    | "kotlinx/coroutines/CoroutineScope", .coroutineScope _ => true
    | "kotlin/coroutines/Continuation", .continuation _ => true
    | "coil3/PlatformContext", .platformContext _ => true
    | "okio/FileSystem", .fileSystem _ => true
    | "okio/Path", .okioPath _ => true
    | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .dispatchers _ _ => true
    | "kotlin/reflect/KClass", .kClass _ => true
    | "coil3/fetch/Fetcher$Factory", .fetcherFactory _ => true
    | "coil3/key/Keyer", .keyer _ => true
    | "coil3/memory/MemoryCache", .memoryCache _ => true
    | "coil3/disk/DiskCache", .diskCache _ => true
    | "coil3/ImageLoader", .imageLoader _ => true
    | "kotlin/Lazy", .lazyMemoryCache _ => true
    | "kotlin/Lazy", .lazyDiskCache _ => true
    | "kotlin/Lazy", .lazyImageLoader _ => true
    | "dev/zacsweers/metro/Provider", .provider _ => true
    | "dev/zacsweers/metro/internal/DoubleCheck$Companion", .doubleCheckCompanion => true
    | "java/util/Iterator", .iter _ => true
    | "java/util/Set", .setRef _ => true
    | "java/util/Collection", .setRef _ => true
    | "java/lang/Iterable", .setRef _ => true
    | "kotlin/jvm/functions/Function0", .fetcherFactoriesLambda _ => true
    | "kotlin/jvm/functions/Function0", .mainContextLambda _ _ => true
    | "java/util/concurrent/CancellationException", .cancelEx => true
    | "java/lang/Throwable", .cancelEx => true
    | "java/lang/Object", _ => true
    | _, _ => false) cls v

def imageLoaderCheckCast (cls : String) (v : ImageLoaderVal) : Option ImageLoaderVal :=
  Jvm.defaultCheckCast (fun c ext =>
    match c, ext with
    | "kotlin/Unit", .unit => some (.ext ext)
    | "kotlin/coroutines/CoroutineContext", .coroutineContext _ => some (.ext ext)
    | "kotlinx/coroutines/CoroutineScope", .coroutineScope _ => some (.ext ext)
    | "kotlin/coroutines/Continuation", .continuation _ => some (.ext ext)
    | "coil3/PlatformContext", .platformContext _ => some (.ext ext)
    | "okio/FileSystem", .fileSystem _ => some (.ext ext)
    | "okio/Path", .okioPath _ => some (.ext ext)
    | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .dispatchers _ _ => some (.ext ext)
    | "kotlin/reflect/KClass", .kClass _ => some (.ext ext)
    | "coil3/fetch/Fetcher$Factory", .fetcherFactory _ => some (.ext ext)
    | "coil3/key/Keyer", .keyer _ => some (.ext ext)
    | "coil3/memory/MemoryCache", .memoryCache _ => some (.ext ext)
    | "coil3/disk/DiskCache", .diskCache _ => some (.ext ext)
    | "coil3/ImageLoader", .imageLoader _ => some (.ext ext)
    | "kotlin/Lazy", .lazyMemoryCache _ => some (.ext ext)
    | "kotlin/Lazy", .lazyDiskCache _ => some (.ext ext)
    | "kotlin/Lazy", .lazyImageLoader _ => some (.ext ext)
    | "dev/zacsweers/metro/Provider", .provider _ => some (.ext ext)
    | "dev/zacsweers/metro/internal/DoubleCheck$Companion", .doubleCheckCompanion => some (.ext ext)
    | "java/util/Iterator", .iter _ => some (.ext ext)
    | "java/util/Set", .setRef _ => some (.ext ext)
    | "java/util/Collection", .setRef _ => some (.ext ext)
    | "java/lang/Iterable", .setRef _ => some (.ext ext)
    | "kotlin/jvm/functions/Function0", .fetcherFactoriesLambda _ => some (.ext ext)
    | "kotlin/jvm/functions/Function0", .mainContextLambda _ _ => some (.ext ext)
    | "java/util/concurrent/CancellationException", .cancelEx => some (.ext ext)
    | "java/lang/Throwable", .cancelEx => some (.ext ext)
    | "java/lang/Object", _ => some (.ext ext)
    | _, _ => none) cls v

/-- Tiny sentinel-only reference equality on `ImageLoaderExt` (avoids `DecidableEq` blowup). -/
def beqRefImageLoaderExt : ImageLoaderExt → ImageLoaderExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, .unit | .unit, .coroutineSuspended => some false
  | .coroutineSuspended, .resultFailure _ | .resultFailure _, .coroutineSuspended => some false
  | .unit, .unit => some true
  | _, _ => none

def imageLoaderExtDisjointFromHeap : ImageLoaderExt → Bool
  | .coroutineSuspended => true
  | _ => false

/-- Failure extractor for `Jvm.Coroutines.coroThrowOnFailureHook`. -/
def imageLoaderExtractFailure? : ImageLoaderVal → Option ImageLoaderVal
  | .ext (.resultFailure ex) => some (.ext ex)
  | _ => none

/-- `ResultKt.throwOnFailure` throw hook for disk-cache shutdown `finally` handler proofs. -/
def imageLoaderThrowHook : Jvm.JvmThrowHook ImageLoaderExt ImageLoaderHeap :=
  Jvm.Coroutines.coroThrowOnFailureHook imageLoaderExtractFailure?

/-! ### 2-Level Hook Dispatchers (External Runtime & Coil/Okio/Metro Boundaries Only) -/

/-- 2-level `invokespecial` dispatcher for `:image-loader` base hooks. -/
def imageLoaderStepInvokeSpecial (st : ImageLoaderState) (cls method desc : String) :
    Sum (Option ImageLoaderState) (Option ImageLoaderVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/lang/IllegalStateException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalStateException" _) =>
        let jh' := st.jvmHeap.writeField addr "message" (.str msg)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/KotlinNothingValueException" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlin/KotlinNothingValueException" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/jvm/internal/PropertyReference0Impl" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/Object;Ljava/lang/Class;Ljava/lang/String;Ljava/lang/String;I)V",
        _flags :: _sig :: _name :: _owner :: recv :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if imageLoaderIsSubtypeOf objCls "kotlin/jvm/internal/PropertyReference0Impl" then
          let jh' := st.jvmHeap.writeField addr "receiver" recv
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/ContinuationImpl" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/coroutines/Continuation;)V", _cont :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if imageLoaderIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/ContinuationImpl" then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
    match method, desc, st.stack with
    | "<init>", "(ILkotlin/coroutines/Continuation;)V", _cont :: _arity :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if imageLoaderIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/SuspendLambda" then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/util/ArrayList" =>
    match method, desc, st.stack with
    | "<init>", "(I)V", .i32 _cap :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/util/ArrayList" _) =>
        let lid := st.heap.nextListId
        let hp' := { st.heap.setArrayList lid [] with nextListId := lid + 1 }
        let jh' := st.jvmHeap.writeField addr "listId" (.i32 lid.toUInt32)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "coil3/memory/MemoryCache$Builder" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "coil3/memory/MemoryCache$Builder" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "coil3/disk/DiskCache$Builder" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "coil3/disk/DiskCache$Builder" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "coil3/ComponentRegistry$Builder" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "coil3/ComponentRegistry$Builder" _) =>
        let rid := st.heap.nextRegistryId
        let hp' := { st.heap.setRegKeyers rid [] with nextRegistryId := rid + 1 }
        let jh' := st.jvmHeap.writeField addr "regId" (.i32 rid.toUInt32)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "coil3/ImageLoader$Builder" =>
    match method, desc, st.stack with
    | "<init>", "(Lcoil3/PlatformContext;)V", ctx :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "coil3/ImageLoader$Builder" _) =>
        let jh' := st.jvmHeap.writeField addr "context" ctx
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokestatic` dispatcher for `:image-loader` base hooks. -/
def imageLoaderStepInvokeStatic (st : ImageLoaderState) (cls method desc : String) :
    Sum (Option ImageLoaderState) (Option ImageLoaderVal) :=
  match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
  | some res => res
  | none =>
    match ComposeLife.ExternalDeps.Contract.stepVerifiedComposeUnitStatic st cls method desc with
    | some res => res
    | none =>
      match cls with
      | "kotlin/jvm/internal/Intrinsics" =>
        match method, desc, st.stack with
        | "reifiedOperationMarker", "(ILjava/lang/String;)V", .str _ :: .i32 _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "kotlin/jvm/internal/Reflection" =>
        match method, desc, st.stack with
        | "getOrCreateKotlinClass", "(Ljava/lang/Class;)Lkotlin/reflect/KClass;",
            .classRef name :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.kClass name) :: rest })
        | _, _, _ => .inr none
      | "kotlin/collections/CollectionsKt" =>
        match method, desc, st.stack with
        | "collectionSizeOrDefault", "(Ljava/lang/Iterable;I)I",
            .i32 _def :: .ext (.setRef sid) :: rest =>
          let sz := (st.heap.getSetElems sid).length.toUInt32
          .inl (some { st with pc := st.pc + 1, stack := .i32 sz :: rest })
        | _, _, _ => .inr none
      | "coil3/memory/MemoryCache$Builder" =>
        match method, desc, st.stack with
        | "maxSizePercent$default",
            "(Lcoil3/memory/MemoryCache$Builder;Lcoil3/PlatformContext;DILjava/lang/Object;)Lcoil3/memory/MemoryCache$Builder;",
            _marker :: _mask :: _pct :: ctx :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "context" ctx
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
        | _, _, _ => .inr none
      | "kotlinx/coroutines/BuildersKt" =>
        match method, desc, st.stack with
        | "withContext",
            "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            _cont :: fnVal :: .ext (.coroutineContext ctxId) :: rest =>
          let fnAddr? := match fnVal with | .heapRef a => some a | _ => none
          let ret : ImageLoaderVal :=
            if st.heap.withContextSuspends then .ext .coroutineSuspended else .ext .unit
          let hp' := { st.heap with
            withContextCount := st.heap.withContextCount + 1
            lastWithContextCtxId := some ctxId
            lastWithContextFnAddr := fnAddr? }
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
        | _, _, _ => .inr none
      | "kotlinx/coroutines/DelayKt" =>
        match method, desc, st.stack with
        | "awaitCancellation", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            _cont :: rest =>
          let ret : ImageLoaderVal :=
            if st.heap.awaitCancellationSuspends then .ext .coroutineSuspended else .ext .unit
          let hp' := { st.heap with awaitCancellationCount := st.heap.awaitCancellationCount + 1 }
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
        | _, _, _ => .inr none
      | _ => .inr none

/-- 2-level `invokeinterface` dispatcher for `:image-loader` base hooks. -/
def imageLoaderStepInvokeInterface (st : ImageLoaderState) (cls method desc : String) :
    Sum (Option ImageLoaderState) (Option ImageLoaderVal) :=
  match cls with
  | "kotlin/Lazy" =>
    match method, desc, st.stack with
    | "isInitialized", "()Z", .ext (.lazyImageLoader _) :: rest =>
      let b : UInt32 := if st.heap.lazyImageLoaderInitialized then 1 else 0
      .inl (some { st with pc := st.pc + 1, stack := .i32 b :: rest })
    | "getValue", "()Ljava/lang/Object;", .ext (.lazyImageLoader id) :: rest =>
      let hp' :=
        if st.heap.lazyImageLoaderInitialized then st.heap
        else { st.heap with
          lazyImageLoaderInitialized := true
          lazyImageLoaderInitCount := st.heap.lazyImageLoaderInitCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.imageLoader id) :: rest, heap := hp' })
    | "getValue", "()Ljava/lang/Object;", .ext (.lazyMemoryCache id) :: rest =>
      let hp' := { st.heap with memoryCacheGetCount := st.heap.memoryCacheGetCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.memoryCache id) :: rest, heap := hp' })
    | "getValue", "()Ljava/lang/Object;", .ext (.lazyDiskCache id) :: rest =>
      let hp' := { st.heap with diskCacheGetCount := st.heap.diskCacheGetCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.diskCache id) :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "coil3/ImageLoader" =>
    match method, desc, st.stack with
    | "shutdown", "()V", .ext (.imageLoader id) :: rest =>
      let hp' := { st.heap with
        imageLoaderShutdownCount := st.heap.imageLoaderShutdownCount + 1
        lastShutdownImageLoaderId := some id }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "coil3/disk/DiskCache" =>
    match method, desc, st.stack with
    | "shutdown", "()V", .ext (.diskCache id) :: rest =>
      let hp' := { st.heap with
        diskCacheShutdownCount := st.heap.diskCacheShutdownCount + 1
        lastShutdownDiskCacheId := some id }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" =>
    match method, desc, st.stack with
    | "getIO", "()Lkotlin/coroutines/CoroutineContext;",
        .ext (.dispatchers ioId _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineContext ioId) :: rest })
    | "getMainImmediate", "()Lkotlin/coroutines/CoroutineContext;",
        .ext (.dispatchers _ mainId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineContext mainId) :: rest })
    | _, _, _ => .inr none
  | "dev/zacsweers/metro/Provider" =>
    match method, desc, st.stack with
    | "invoke", "()Ljava/lang/Object;", .ext (.provider pid) :: rest =>
      match st.heap.getProviderVal? pid with
      | some v => .inl (some { st with pc := st.pc + 1, stack := .ext v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "java/lang/Iterable" =>
    match method, desc, st.stack with
    | "iterator", "()Ljava/util/Iterator;", .ext (.setRef sid) :: rest =>
      let iid := st.heap.nextIterId
      let elems := st.heap.getSetElems sid
      let hp' := { st.heap.setIter iid elems with nextIterId := iid + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.iter iid) :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "java/util/Iterator" =>
    match method, desc, st.stack with
    | "hasNext", "()Z", .ext (.iter iid) :: rest =>
      let has := !(st.heap.getIter iid).isEmpty
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if has then 1 else 0) :: rest })
    | "next", "()Ljava/lang/Object;", .ext (.iter iid) :: rest =>
      match st.heap.getIter iid with
      | hd :: tl =>
        let hp' := st.heap.setIter iid tl
        .inl (some { st with pc := st.pc + 1, stack := hd :: rest, heap := hp' })
      | [] => .inr none
    | _, _, _ => .inr none
  | "java/util/Collection" =>
    match method, desc, st.stack with
    | "add", "(Ljava/lang/Object;)Z", elem :: listVal :: rest =>
      match getArrayListId? st.jvmHeap listVal with
      | some lid =>
        let cur := st.heap.getArrayList lid
        let hp' := st.heap.setArrayList lid (cur ++ [elem])
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := hp' })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokevirtual` dispatcher for `:image-loader` base hooks. -/
def imageLoaderStepInvokeVirtual (st : ImageLoaderState) (cls method desc : String) :
    Sum (Option ImageLoaderState) (Option ImageLoaderVal) :=
  match cls with
  | "dev/zacsweers/metro/internal/DoubleCheck$Companion" =>
    match method, desc, st.stack with
    | "lazy", "(Ldev/zacsweers/metro/Provider;)Lkotlin/Lazy;",
        .ext (.provider pid) :: .ext .doubleCheckCompanion :: rest =>
      let lazyVal : ImageLoaderExt :=
        match st.heap.getProviderVal? pid with
        | some (.memoryCache mid) => .lazyMemoryCache mid
        | some (.diskCache did) => .lazyDiskCache did
        | _ => .lazyDiskCache pid
      .inl (some { st with pc := st.pc + 1, stack := .ext lazyVal :: rest })
    | _, _, _ => .inr none
  | "okio/Path" =>
    match method, desc, st.stack with
    | "resolve", "(Ljava/lang/String;)Lokio/Path;",
        .str child :: .ext (.okioPath base) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioPath (base ++ "/" ++ child)) :: rest })
    | _, _, _ => .inr none
  | "coil3/memory/MemoryCache$Builder" =>
    match method, desc, st.stack with
    | "build", "()Lcoil3/memory/MemoryCache;", .heapRef addr :: rest =>
      let ctxId? :=
        match st.jvmHeap.readField? (.heapRef addr) "context" with
        | some (.ext (.platformContext cid)) => some cid
        | _ => none
      let mcid := st.heap.nextMemoryCacheId
      let entry : BuiltMemoryCache := { id := mcid, contextId := ctxId? }
      let hp' := { st.heap with
        nextMemoryCacheId := mcid + 1
        builtMemoryCaches := entry :: st.heap.builtMemoryCaches }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.memoryCache mcid) :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "coil3/disk/DiskCache$Builder" =>
    match method, desc, st.stack with
    | "directory", "(Lokio/Path;)Lcoil3/disk/DiskCache$Builder;",
        pathVal :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "directory" pathVal
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | "fileSystem", "(Lokio/FileSystem;)Lcoil3/disk/DiskCache$Builder;",
        fsVal :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "fileSystem" fsVal
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | "cleanupCoroutineContext", "(Lkotlin/coroutines/CoroutineContext;)Lcoil3/disk/DiskCache$Builder;",
        ctxVal :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "cleanupCoroutineContext" ctxVal
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | "build", "()Lcoil3/disk/DiskCache;", .heapRef addr :: rest =>
      let dir? :=
        match st.jvmHeap.readField? (.heapRef addr) "directory" with
        | some (.ext (.okioPath p)) => some p
        | _ => none
      let fsId? :=
        match st.jvmHeap.readField? (.heapRef addr) "fileSystem" with
        | some (.ext (.fileSystem fid)) => some fid
        | _ => none
      let ctxId? :=
        match st.jvmHeap.readField? (.heapRef addr) "cleanupCoroutineContext" with
        | some (.ext (.coroutineContext cid)) => some cid
        | _ => none
      let dcid := st.heap.nextDiskCacheId
      let entry : BuiltDiskCache :=
        { id := dcid, directory := dir?, fileSystemId := fsId?, cleanupContextId := ctxId? }
      let hp' := { st.heap with
        nextDiskCacheId := dcid + 1
        builtDiskCaches := entry :: st.heap.builtDiskCaches }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.diskCache dcid) :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "coil3/ComponentRegistry$Builder" =>
    match method, desc, st.stack with
    | "addFetcherFactories", "(Lkotlin/jvm/functions/Function0;)Lcoil3/ComponentRegistry$Builder;",
        fnVal :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "fetcherFactoriesFn" fnVal
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | "add", "(Lcoil3/key/Keyer;Lkotlin/reflect/KClass;)Lcoil3/ComponentRegistry$Builder;",
        .ext (.kClass kname) :: .ext (.keyer kid) :: .heapRef addr :: rest =>
      match getRegId? st.jvmHeap (.heapRef addr) with
      | some rid =>
        let cur := st.heap.getRegKeyers rid
        let hp' := st.heap.setRegKeyers rid (cur ++ [(kid, kname)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, heap := hp' })
      | none => .inr none
    | "build", "()Lcoil3/ComponentRegistry;", .heapRef addr :: rest =>
      let regIdVal := (st.jvmHeap.readField? (.heapRef addr) "regId").getD (.i32 0)
      let fnVal := (st.jvmHeap.readField? (.heapRef addr) "fetcherFactoriesFn").getD .null
      let (regAddr, jh') := st.jvmHeap.allocFast
        (.instance clsComponentRegistry [("regId", regIdVal), ("fetcherFactoriesFn", fnVal)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef regAddr :: rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "coil3/ImageLoader$Builder" =>
    match method, desc, st.stack with
    | "fileSystem", "(Lokio/FileSystem;)Lcoil3/ImageLoader$Builder;",
        fsVal :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "fileSystem" fsVal
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | "memoryCache", "(Lkotlin/jvm/functions/Function0;)Lcoil3/ImageLoader$Builder;",
        fnVal :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "memoryCacheFn" fnVal
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | "diskCache", "(Lkotlin/jvm/functions/Function0;)Lcoil3/ImageLoader$Builder;",
        fnVal :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "diskCacheFn" fnVal
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | "components", "(Lcoil3/ComponentRegistry;)Lcoil3/ImageLoader$Builder;",
        compVal :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "components" compVal
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | "coroutineContext", "(Lkotlin/coroutines/CoroutineContext;)Lcoil3/ImageLoader$Builder;",
        ctxVal :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "coroutineContext" ctxVal
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | "mainCoroutineContext", "(Lkotlin/jvm/functions/Function0;)Lcoil3/ImageLoader$Builder;",
        fnVal :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "mainCoroutineContextFn" fnVal
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | "build", "()Lcoil3/ImageLoader;", .heapRef addr :: rest =>
      let ctxId? :=
        match st.jvmHeap.readField? (.heapRef addr) "context" with
        | some (.ext (.platformContext cid)) => some cid
        | _ => none
      let fsId? :=
        match st.jvmHeap.readField? (.heapRef addr) "fileSystem" with
        | some (.ext (.fileSystem fid)) => some fid
        | _ => none
      let memAddr? :=
        match st.jvmHeap.readField? (.heapRef addr) "memoryCacheFn" with
        | some (.heapRef a) => some a
        | _ => none
      let diskAddr? :=
        match st.jvmHeap.readField? (.heapRef addr) "diskCacheFn" with
        | some (.heapRef a) => some a
        | _ => none
      let compAddr? :=
        match st.jvmHeap.readField? (.heapRef addr) "components" with
        | some (.heapRef a) => some a
        | _ => none
      let coroCtxId? :=
        match st.jvmHeap.readField? (.heapRef addr) "coroutineContext" with
        | some (.ext (.coroutineContext cid)) => some cid
        | _ => none
      let mainLam? :=
        match st.jvmHeap.readField? (.heapRef addr) "mainCoroutineContextFn" with
        | some (.ext (.mainContextLambda ioId mainId)) => some (ioId, mainId)
        | _ => none
      let ilId := st.heap.nextImageLoaderId
      let entry : BuiltImageLoader :=
        { id := ilId
          contextId := ctxId?
          fileSystemId := fsId?
          memoryCacheFnAddr := memAddr?
          diskCacheFnAddr := diskAddr?
          componentsAddr := compAddr?
          coroutineContextId := coroCtxId?
          mainContextLambda := mainLam? }
      let hp' := { st.heap with
        nextImageLoaderId := ilId + 1
        builtImageLoaders := entry :: st.heap.builtImageLoaders }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.imageLoader ilId) :: rest, heap := hp' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Non-recursive base hooks for `:image-loader` external runtime boundaries. -/
def imageLoaderBaseHooks : Jvm.JvmHooks ImageLoaderExt ImageLoaderHeap where
  isSubtypeOf := imageLoaderIsSubtypeOf
  checkInstanceOf := imageLoaderCheckInstanceOf
  checkCast := imageLoaderCheckCast
  beqRefExt := beqRefImageLoaderExt
  extDisjointFromHeap := imageLoaderExtDisjointFromHeap
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unit)
    | "coil3/PlatformContext", "INSTANCE" => some (.ext (.platformContext 0))
    | "okio/FileSystem", "SYSTEM_TEMPORARY_DIRECTORY" => some (.ext (.okioPath "/tmp"))
    | "dev/zacsweers/metro/internal/DoubleCheck", "Companion" => some (.ext .doubleCheckCompanion)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let initFields : List (String × ImageLoaderVal) :=
      if cls == clsDiskCacheShutdownUpdateCont then
        [("label", .i32 0), ("result", .null)]
      else if cls == clsDiskCacheShutdownUpdateBody then
        [("label", .i32 0), ("L$0", .null)]
      else []
    let (addr, h') := st.jvmHeap.allocFast (.instance cls initFields)
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := imageLoaderStepInvokeSpecial
  stepInvokeStatic := imageLoaderStepInvokeStatic
  stepInvokeInterface := imageLoaderStepInvokeInterface
  stepInvokeVirtual := imageLoaderStepInvokeVirtual
  stepInvokeDynamic st _bsm _name _desc :=
    match st.stack with
    | .ext (.setRef sid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fetcherFactoriesLambda sid) :: rest })
    | .ext (.dispatchers ioId mainId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.mainContextLambda ioId mainId) :: rest })
    | _ => .inr none

end ImageLoader.JvmVerification

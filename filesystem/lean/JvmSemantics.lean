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
import models.FileSystemModel

namespace FileSystem.JvmVerification

export Jvm (JvmInstr setLocal)

/-- Domain-specific JVM extension values for `:filesystem`. -/
inductive FileSystemExt where
  | unit
  | coroutineSuspended
  | coroutineContext (id : Nat)
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | dispatchers (ioCtxId : Nat)
  | okioFileSystem (id : Nat)
  | okioPath (name : String)
  | okioMetadata (path : String)
  | okioPathList (dir : String)
  | okioPathSeq (dir : String) (followSymlinks : Bool)
  | okioFileHandle (file : String) (writable : Bool) (mustCreate : Bool) (mustExist : Bool)
  | okioSource (file : String)
  | okioBufferedSource (file : String)
  | okioSink (file : String) (mustCreate : Bool) (append : Bool)
  | okioBufferedSink (file : String) (mustCreate : Bool)
  | provider (val : FileSystemExt)
  | readerAction (id : Nat)
  | writerAction (id : Nat)
  | actionResult (actionId : Nat) (file : String)
  | ioException (msg : String)
  | closeException (msg : String)
  | anyRef (tag : Nat)
  deriving Repr, Inhabited

/-- Auxiliary heap tracking `withContext` dispatches, underlying `okio/FileSystem` delegations,
`AsyncFileSystem` default-argument forwarding, `Closeable.close()` invocations, and suppressed
exceptions from Okio's inlined `use` blocks. -/
structure FileSystemHeap where
  withContextCalls : List (Nat × Nat) := []
  withContextSuspends : Bool := false
  withContextReturn : FileSystemExt := .unit
  okioCalls : List (Nat × FileSystem.Model.FsOp) := []
  existingPaths : List String := []
  nextZipFsId : Nat := 100
  closeCount : Nat := 0
  closedFileSystems : List Nat := []
  suppressedPairs : List (String × String) := []
  asyncFsCalls : List FileSystem.Model.FsOp := []
  deriving Repr, Inhabited

abbrev FileSystemVal := Jvm.JvmVal FileSystemExt
abbrev FileSystemState := Jvm.JvmState FileSystemExt FileSystemHeap

def clsAsyncFileSystem : String :=
  "com/alexvanyo/composelife/filesystem/AsyncFileSystem"
def clsAsyncFileSystemDefaultImpls : String :=
  "com/alexvanyo/composelife/filesystem/AsyncFileSystem$DefaultImpls"
def clsOkioAsyncFileSystem : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem"
def clsOkioMetroFactory : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroFactory"
def clsOkioMetroFactoryCompanion : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroFactory$Companion"
def clsOkioMetroContribution : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroContributionToDevzacsweersmetroappScopeocf15"
def clsFileSystemBindings : String :=
  "com/alexvanyo/composelife/filesystem/di/FileSystemBindings"
def clsFileSystemBindingsCompanion : String :=
  "com/alexvanyo/composelife/filesystem/di/FileSystemBindings$Companion"
def clsProvidesFileSystemFactory : String :=
  "com/alexvanyo/composelife/filesystem/di/FileSystemBindings$Companion$ProvidesFileSystemMetroFactory"
def clsPersistedDataPathBindings : String :=
  "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings"
def clsPersistedDataPathBindingsCompanion : String :=
  "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings$Companion"
def clsProvidesPersistedDataPathFactory : String :=
  "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings$Companion$ProvidesPersistedDataPathMetroFactory"

def clsAppendingSink2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$appendingSink$2"
def clsAtomicMove2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$atomicMove$2"
def clsCanonicalize2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$canonicalize$2"
def clsCopy2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$copy$2"
def clsCreateDirectories2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createDirectories$2"
def clsCreateDirectory2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createDirectory$2"
def clsCreateSymlink2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createSymlink$2"
def clsDelete2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$delete$2"
def clsDeleteRecursively2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$deleteRecursively$2"
def clsExists2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$exists$2"
def clsList2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$list$2"
def clsListOrNull2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$listOrNull$2"
def clsListRecursively2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$listRecursively$2"
def clsMetadata2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$metadata$2"
def clsMetadataOrNull2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$metadataOrNull$2"
def clsOpenReadOnly2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openReadOnly$2"
def clsOpenReadWrite2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openReadWrite$2"
def clsOpenZip2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openZip$2"
def clsRead2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$read$2"
def clsSink2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$sink$2"
def clsSource2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$source$2"
def clsWrite2 : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$write$2"

def initFileSystemJvmState (slots : List (Nat × FileSystemVal))
    (hp : FileSystemHeap := {}) (jh : Jvm.JvmHeap FileSystemExt := {}) : FileSystemState :=
  Jvm.initJvmState slots (.i32 0) hp jh

/-- Predicate matching all 22 `OkioAsyncFileSystem$<op>$2` `SuspendLambda` inner classes. -/
def isOkioSuspendLambdaClass (cls : String) : Bool :=
  match cls with
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$appendingSink$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$atomicMove$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$canonicalize$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$copy$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createDirectories$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createDirectory$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createSymlink$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$delete$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$deleteRecursively$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$exists$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$list$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$listOrNull$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$listRecursively$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$metadata$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$metadataOrNull$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openReadOnly$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openReadWrite$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openZip$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$read$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$sink$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$source$2"
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$write$2" => true
  | _ => false

def fileSystemIsSubtypeOf (subCls supCls : String) : Bool :=
  if isOkioSuspendLambdaClass subCls &&
      (supCls == "kotlin/coroutines/jvm/internal/SuspendLambda" ||
       supCls == "kotlin/coroutines/Continuation" ||
       supCls == "kotlin/jvm/functions/Function2") then
    true
  else
    match subCls, supCls with
    | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem",
        "com/alexvanyo/composelife/filesystem/AsyncFileSystem"
    | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem", "java/io/Closeable"
    | "com/alexvanyo/composelife/filesystem/AsyncFileSystem", "java/io/Closeable"
    | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroFactory",
        "dev/zacsweers/metro/Provider"
    | "com/alexvanyo/composelife/filesystem/di/FileSystemBindings$Companion$ProvidesFileSystemMetroFactory",
        "dev/zacsweers/metro/Provider"
    | "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings$Companion$ProvidesPersistedDataPathMetroFactory",
        "dev/zacsweers/metro/Provider"
    | "okio/BufferedSource", "java/io/Closeable"
    | "okio/BufferedSink", "java/io/Closeable"
    | "java/lang/IllegalStateException", "java/lang/RuntimeException"
    | "java/lang/IllegalStateException", "java/lang/Exception"
    | "java/lang/IllegalStateException", "java/lang/Throwable"
    | "java/lang/UnsupportedOperationException", "java/lang/RuntimeException"
    | "java/lang/UnsupportedOperationException", "java/lang/Exception"
    | "java/lang/UnsupportedOperationException", "java/lang/Throwable" => true
    | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

def fileSystemCheckInstanceOf (cls : String) (v : FileSystemVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c ext =>
    match c, ext with
    | "kotlin/Unit", .unit => true
    | "kotlin/coroutines/CoroutineContext", .coroutineContext _ => true
    | "kotlinx/coroutines/CoroutineScope", .coroutineScope _ => true
    | "kotlin/coroutines/Continuation", .continuation _ => true
    | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .dispatchers _ => true
    | "okio/FileSystem", .okioFileSystem _ => true
    | "okio/Path", .okioPath _ => true
    | "okio/FileMetadata", .okioMetadata _ => true
    | "java/util/List", .okioPathList _ => true
    | "kotlin/sequences/Sequence", .okioPathSeq _ _ => true
    | "okio/FileHandle", .okioFileHandle _ _ _ _ => true
    | "okio/Source", .okioSource _ => true
    | "okio/BufferedSource", .okioBufferedSource _ => true
    | "okio/Sink", .okioSink _ _ _ => true
    | "okio/BufferedSink", .okioBufferedSink _ _ => true
    | "java/io/Closeable", .okioBufferedSource _ => true
    | "java/io/Closeable", .okioBufferedSink _ _ => true
    | "java/io/Closeable", .okioSource _ => true
    | "java/io/Closeable", .okioSink _ _ _ => true
    | "java/io/Closeable", .okioFileSystem _ => true
    | "java/io/Closeable", .okioFileHandle _ _ _ _ => true
    | "kotlin/jvm/functions/Function1", .readerAction _ => true
    | "kotlin/jvm/functions/Function1", .writerAction _ => true
    | "dev/zacsweers/metro/Provider", .provider _ => true
    | "java/lang/Throwable", .ioException _ => true
    | "java/lang/Throwable", .closeException _ => true
    | "java/lang/Object", _ => true
    | _, _ => false) cls v

def fileSystemCheckCast (cls : String) (v : FileSystemVal) : Option FileSystemVal :=
  Jvm.defaultCheckCast (fun c ext =>
    match c, ext with
    | "kotlin/Unit", .unit => some (.ext ext)
    | "kotlin/coroutines/CoroutineContext", .coroutineContext _ => some (.ext ext)
    | "kotlinx/coroutines/CoroutineScope", .coroutineScope _ => some (.ext ext)
    | "kotlin/coroutines/Continuation", .continuation _ => some (.ext ext)
    | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .dispatchers _ => some (.ext ext)
    | "okio/FileSystem", .okioFileSystem _ => some (.ext ext)
    | "okio/Path", .okioPath _ => some (.ext ext)
    | "okio/FileMetadata", .okioMetadata _ => some (.ext ext)
    | "java/util/List", .okioPathList _ => some (.ext ext)
    | "kotlin/sequences/Sequence", .okioPathSeq _ _ => some (.ext ext)
    | "okio/FileHandle", .okioFileHandle _ _ _ _ => some (.ext ext)
    | "okio/Source", .okioSource _ => some (.ext ext)
    | "okio/BufferedSource", .okioBufferedSource _ => some (.ext ext)
    | "okio/Sink", .okioSink _ _ _ => some (.ext ext)
    | "okio/BufferedSink", .okioBufferedSink _ _ => some (.ext ext)
    | "java/io/Closeable", .okioBufferedSource _ => some (.ext ext)
    | "java/io/Closeable", .okioBufferedSink _ _ => some (.ext ext)
    | "java/io/Closeable", .okioSource _ => some (.ext ext)
    | "java/io/Closeable", .okioSink _ _ _ => some (.ext ext)
    | "java/io/Closeable", .okioFileSystem _ => some (.ext ext)
    | "java/io/Closeable", .okioFileHandle _ _ _ _ => some (.ext ext)
    | "kotlin/jvm/functions/Function1", .readerAction _ => some (.ext ext)
    | "kotlin/jvm/functions/Function1", .writerAction _ => some (.ext ext)
    | "dev/zacsweers/metro/Provider", .provider _ => some (.ext ext)
    | "java/lang/Throwable", .ioException _ => some (.ext ext)
    | "java/lang/Throwable", .closeException _ => some (.ext ext)
    | "java/lang/Object", _ => some (.ext ext)
    | _, _ => none) cls v

/-- Tiny sentinel-only reference equality on `FileSystemExt` (avoids large `DecidableEq` blowup). -/
def beqRefFileSystemExt : FileSystemExt → FileSystemExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, .unit | .unit, .coroutineSuspended => some false
  | .coroutineSuspended, .okioPath _ | .okioPath _, .coroutineSuspended => some false
  | .coroutineSuspended, .okioMetadata _ | .okioMetadata _, .coroutineSuspended => some false
  | .coroutineSuspended, .okioPathList _ | .okioPathList _, .coroutineSuspended => some false
  | .coroutineSuspended, .okioPathSeq _ _ | .okioPathSeq _ _, .coroutineSuspended => some false
  | .coroutineSuspended, .okioFileHandle _ _ _ _ | .okioFileHandle _ _ _ _, .coroutineSuspended => some false
  | .coroutineSuspended, .okioSource _ | .okioSource _, .coroutineSuspended => some false
  | .coroutineSuspended, .okioSink _ _ _ | .okioSink _ _ _, .coroutineSuspended => some false
  | .coroutineSuspended, .okioFileSystem _ | .okioFileSystem _, .coroutineSuspended => some false
  | .coroutineSuspended, .actionResult _ _ | .actionResult _ _, .coroutineSuspended => some false
  | .unit, .unit => some true
  | _, _ => none

def fileSystemExtDisjointFromHeap : FileSystemExt → Bool
  | .coroutineSuspended => true
  | _ => false

def extractThrowableMsg? : FileSystemVal → Option String
  | .ext (.ioException msg) => some msg
  | .ext (.closeException msg) => some msg
  | _ => none

def FileSystemHeap.recordOkio (hp : FileSystemHeap) (fsId : Nat) (op : FileSystem.Model.FsOp) : FileSystemHeap :=
  { hp with okioCalls := hp.okioCalls ++ [(fsId, op)] }

def FileSystemHeap.recordAsyncFs (hp : FileSystemHeap) (op : FileSystem.Model.FsOp) : FileSystemHeap :=
  { hp with asyncFsCalls := hp.asyncFsCalls ++ [op] }

/-- 2-level `invokespecial` dispatcher for `:filesystem` base hooks. -/
def fileSystemStepInvokeSpecial (st : FileSystemState) (cls method desc : String) :
    Sum (Option FileSystemState) (Option FileSystemVal) :=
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
  | "java/lang/UnsupportedOperationException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/UnsupportedOperationException" _) =>
        let jh' := st.jvmHeap.writeField addr "message" (.str msg)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
    match method, desc, st.stack with
    | "<init>", "(ILkotlin/coroutines/Continuation;)V", _cont :: _arity :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if fileSystemIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/SuspendLambda" then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lokio/FileSystem;)V",
        fs :: disp :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsOkioAsyncFileSystem
        [("dispatchers", disp), ("fileSystem", fs)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
        fsProv :: dispProv :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsOkioMetroFactory
        [("dispatchers", dispProv), ("fileSystem", fsProv)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: fsProv :: dispProv :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsOkioMetroFactory
        [("dispatchers", dispProv), ("fileSystem", fsProv)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/di/FileSystemBindings$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/di/FileSystemBindings$Companion$ProvidesFileSystemMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings$Companion$ProvidesPersistedDataPathMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$canonicalize$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;Lkotlin/coroutines/Continuation;)V",
        _cont :: path :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsCanonicalize2
        [("this$0", this0), ("$path", path), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$metadata$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;Lkotlin/coroutines/Continuation;)V",
        _cont :: path :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsMetadata2
        [("this$0", this0), ("$path", path), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$metadataOrNull$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;Lkotlin/coroutines/Continuation;)V",
        _cont :: path :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsMetadataOrNull2
        [("this$0", this0), ("$path", path), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$exists$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;Lkotlin/coroutines/Continuation;)V",
        _cont :: path :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsExists2
        [("this$0", this0), ("$path", path), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$list$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;Lkotlin/coroutines/Continuation;)V",
        _cont :: dir :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsList2
        [("this$0", this0), ("$dir", dir), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$listOrNull$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;Lkotlin/coroutines/Continuation;)V",
        _cont :: dir :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsListOrNull2
        [("this$0", this0), ("$dir", dir), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$listRecursively$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;)V",
        _cont :: follow :: dir :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsListRecursively2
        [("this$0", this0), ("$dir", dir), ("$followSymlinks", follow), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openReadOnly$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;Lkotlin/coroutines/Continuation;)V",
        _cont :: file :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsOpenReadOnly2
        [("this$0", this0), ("$file", file), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openReadWrite$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;ZZLkotlin/coroutines/Continuation;)V",
        _cont :: me :: mc :: file :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsOpenReadWrite2
        [("this$0", this0), ("$file", file), ("$mustCreate", mc), ("$mustExist", me), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$source$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;Lkotlin/coroutines/Continuation;)V",
        _cont :: file :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsSource2
        [("this$0", this0), ("$file", file), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$read$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)V",
        _cont :: act :: file :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsRead2
        [("this$0", this0), ("$file", file), ("$readerAction", act), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$sink$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;)V",
        _cont :: mc :: file :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsSink2
        [("this$0", this0), ("$file", file), ("$mustCreate", mc), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$write$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;ZLkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)V",
        _cont :: act :: mc :: file :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsWrite2
        [("this$0", this0), ("$file", file), ("$mustCreate", mc), ("$writerAction", act), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$appendingSink$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;)V",
        _cont :: me :: file :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsAppendingSink2
        [("this$0", this0), ("$file", file), ("$mustExist", me), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createDirectory$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;)V",
        _cont :: mc :: dir :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsCreateDirectory2
        [("this$0", this0), ("$dir", dir), ("$mustCreate", mc), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createDirectories$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;)V",
        _cont :: mc :: dir :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsCreateDirectories2
        [("this$0", this0), ("$dir", dir), ("$mustCreate", mc), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$atomicMove$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;Lokio/Path;Lkotlin/coroutines/Continuation;)V",
        _cont :: target :: src :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsAtomicMove2
        [("this$0", this0), ("$source", src), ("$target", target), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$copy$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;Lokio/Path;Lkotlin/coroutines/Continuation;)V",
        _cont :: target :: src :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsCopy2
        [("this$0", this0), ("$source", src), ("$target", target), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$delete$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;)V",
        _cont :: me :: path :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsDelete2
        [("this$0", this0), ("$path", path), ("$mustExist", me), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$deleteRecursively$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;)V",
        _cont :: me :: path :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsDeleteRecursively2
        [("this$0", this0), ("$fileOrDirectory", path), ("$mustExist", me), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createSymlink$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;Lokio/Path;Lkotlin/coroutines/Continuation;)V",
        _cont :: target :: src :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsCreateSymlink2
        [("this$0", this0), ("$source", src), ("$target", target), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openZip$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;Lokio/Path;Lkotlin/coroutines/Continuation;)V",
        _cont :: zipPath :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsOpenZip2
        [("this$0", this0), ("$zipPath", zipPath), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokestatic` dispatcher for `:filesystem` base hooks (short-circuiting hot coroutine
helpers via `Jvm.kotlinCoroStdStaticStep`). -/
def fileSystemStepInvokeStatic (st : FileSystemState) (cls method desc : String) :
    Sum (Option FileSystemState) (Option FileSystemVal) :=
  match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
  | some res => res
  | none =>
    match cls with
    | "kotlin/coroutines/jvm/internal/Boxing" =>
      match method, desc, st.stack with
      | "boxBoolean", "(Z)Ljava/lang/Boolean;", v :: rest =>
        match v.asI32? with
        | some b => .inl (some { st with pc := st.pc + 1, stack := .boxedBool (b != 0) :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | "kotlin/ExceptionsKt" =>
      match method, desc, st.stack with
      | "addSuppressed", "(Ljava/lang/Throwable;Ljava/lang/Throwable;)V", supEx :: primEx :: rest =>
        match extractThrowableMsg? primEx, extractThrowableMsg? supEx with
        | some pMsg, some sMsg =>
          let hp' := { st.heap with suppressedPairs := st.heap.suppressedPairs ++ [(pMsg, sMsg)] }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _ => .inr none
      | _, _, _ => .inr none
    | "kotlinx/coroutines/BuildersKt" =>
      match method, desc, st.stack with
      | "withContext",
          "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: .heapRef blockAddr :: .ext (.coroutineContext ctxId) :: rest =>
        let hp' := { st.heap with withContextCalls := st.heap.withContextCalls ++ [(ctxId, blockAddr)] }
        let ret : FileSystemVal :=
          if st.heap.withContextSuspends then .ext .coroutineSuspended else .ext st.heap.withContextReturn
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "okio/Okio" =>
      match method, desc, st.stack with
      | "buffer", "(Lokio/Source;)Lokio/BufferedSource;", .ext (.okioSource f) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.okioBufferedSource f) :: rest })
      | "buffer", "(Lokio/Sink;)Lokio/BufferedSink;", .ext (.okioSink f mc _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.okioBufferedSink f mc) :: rest })
      | "openZip", "(Lokio/FileSystem;Lokio/Path;)Lokio/FileSystem;",
          .ext (.okioPath zp) :: .ext (.okioFileSystem fsId) :: rest =>
        let zipFsId := st.heap.nextZipFsId
        let hp' := { st.heap.recordOkio fsId (.openZip zp) with nextZipFsId := zipFsId + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.okioFileSystem zipFsId) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem" =>
      match method, desc, st.stack with
      | "access$getFileSystem$p",
          "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;)Lokio/FileSystem;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "fileSystem" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "access$getDispatchers$p",
          "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "dispatchers" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | _ => .inr none

/-- 2-level `invokeinterface` dispatcher for `:filesystem` base hooks. -/
def fileSystemStepInvokeInterface (st : FileSystemState) (cls method desc : String) :
    Sum (Option FileSystemState) (Option FileSystemVal) :=
  match cls with
  | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" =>
    match method, desc, st.stack with
    | "getIO", "()Lkotlin/coroutines/CoroutineContext;", .ext (.dispatchers ioCtxId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineContext ioCtxId) :: rest })
    | _, _, _ => .inr none
  | "dev/zacsweers/metro/Provider" =>
    match method, desc, st.stack with
    | "invoke", "()Ljava/lang/Object;", .ext (.provider v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext v :: rest })
    | _, _, _ => .inr none
  | "java/io/Closeable" =>
    match method, desc, st.stack with
    | "close", "()V", _closeable :: rest =>
      let hp' := { st.heap with closeCount := st.heap.closeCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "kotlin/jvm/functions/Function1" =>
    match method, desc, st.stack with
    | "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.okioBufferedSource f) :: .ext (.readerAction aid) :: rest =>
      let hp' := st.heap.recordOkio 0 (.read f aid)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.actionResult aid f) :: rest, heap := hp' })
    | "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.okioBufferedSink f mc) :: .ext (.writerAction aid) :: rest =>
      let hp' := st.heap.recordOkio 0 (.write f mc aid)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.actionResult aid f) :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/AsyncFileSystem" =>
    match method, desc, st.stack with
    | "listRecursively", "(Lokio/Path;ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i32 follow :: .ext (.okioPath dir) :: _recv :: rest =>
      let f := follow != 0
      let hp' := st.heap.recordAsyncFs (.listRecursively dir f)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioPathSeq dir f) :: rest, heap := hp' })
    | "openReadWrite", "(Lokio/Path;ZZLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i32 me :: .i32 mc :: .ext (.okioPath file) :: _recv :: rest =>
      let bmc := mc != 0
      let bme := me != 0
      let hp' := st.heap.recordAsyncFs (.openReadWrite file bmc bme)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioFileHandle file true bmc bme) :: rest, heap := hp' })
    | "sink", "(Lokio/Path;ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i32 mc :: .ext (.okioPath file) :: _recv :: rest =>
      let bmc := mc != 0
      let hp' := st.heap.recordAsyncFs (.sink file bmc)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioSink file bmc false) :: rest, heap := hp' })
    | "write", "(Lokio/Path;ZLkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.writerAction aid) :: .i32 mc :: .ext (.okioPath file) :: _recv :: rest =>
      let bmc := mc != 0
      let hp' := st.heap.recordAsyncFs (.write file bmc aid)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.actionResult aid file) :: rest, heap := hp' })
    | "appendingSink", "(Lokio/Path;ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i32 me :: .ext (.okioPath file) :: _recv :: rest =>
      let bme := me != 0
      let hp' := st.heap.recordAsyncFs (.appendingSink file bme)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioSink file false true) :: rest, heap := hp' })
    | "createDirectory", "(Lokio/Path;ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i32 mc :: .ext (.okioPath dir) :: _recv :: rest =>
      let hp' := st.heap.recordAsyncFs (.createDirectory dir (mc != 0))
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest, heap := hp' })
    | "createDirectories", "(Lokio/Path;ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i32 mc :: .ext (.okioPath dir) :: _recv :: rest =>
      let hp' := st.heap.recordAsyncFs (.createDirectories dir (mc != 0))
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest, heap := hp' })
    | "delete", "(Lokio/Path;ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i32 me :: .ext (.okioPath path) :: _recv :: rest =>
      let hp' := st.heap.recordAsyncFs (.delete path (me != 0))
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest, heap := hp' })
    | "deleteRecursively", "(Lokio/Path;ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i32 me :: .ext (.okioPath path) :: _recv :: rest =>
      let hp' := st.heap.recordAsyncFs (.deleteRecursively path (me != 0))
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest, heap := hp' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokevirtual` dispatcher for `:filesystem` base hooks (models `okio/FileSystem`). -/
def fileSystemStepInvokeVirtual (st : FileSystemState) (cls method desc : String) :
    Sum (Option FileSystemState) (Option FileSystemVal) :=
  match cls with
  | "okio/FileSystem" =>
    match method, desc, st.stack with
    | "canonicalize", "(Lokio/Path;)Lokio/Path;", .ext (.okioPath p) :: .ext (.okioFileSystem fsId) :: rest =>
      let hp' := st.heap.recordOkio fsId (.canonicalize p)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioPath ("canonical:" ++ p)) :: rest, heap := hp' })
    | "metadata", "(Lokio/Path;)Lokio/FileMetadata;", .ext (.okioPath p) :: .ext (.okioFileSystem fsId) :: rest =>
      let hp' := st.heap.recordOkio fsId (.metadata p)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioMetadata p) :: rest, heap := hp' })
    | "metadataOrNull", "(Lokio/Path;)Lokio/FileMetadata;", .ext (.okioPath p) :: .ext (.okioFileSystem fsId) :: rest =>
      let hp' := st.heap.recordOkio fsId (.metadataOrNull p)
      let ret : FileSystemVal := if st.heap.existingPaths.contains p then .ext (.okioMetadata p) else .null
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | "exists", "(Lokio/Path;)Z", .ext (.okioPath p) :: .ext (.okioFileSystem fsId) :: rest =>
      let hp' := st.heap.recordOkio fsId (.exists p)
      let ret : FileSystemVal := .i32 (if st.heap.existingPaths.contains p then 1 else 0)
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | "list", "(Lokio/Path;)Ljava/util/List;", .ext (.okioPath d) :: .ext (.okioFileSystem fsId) :: rest =>
      let hp' := st.heap.recordOkio fsId (.list d)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioPathList d) :: rest, heap := hp' })
    | "listOrNull", "(Lokio/Path;)Ljava/util/List;", .ext (.okioPath d) :: .ext (.okioFileSystem fsId) :: rest =>
      let hp' := st.heap.recordOkio fsId (.listOrNull d)
      let ret : FileSystemVal := if st.heap.existingPaths.contains d then .ext (.okioPathList d) else .null
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | "listRecursively", "(Lokio/Path;Z)Lkotlin/sequences/Sequence;",
        .i32 follow :: .ext (.okioPath d) :: .ext (.okioFileSystem fsId) :: rest =>
      let f := follow != 0
      let hp' := st.heap.recordOkio fsId (.listRecursively d f)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioPathSeq d f) :: rest, heap := hp' })
    | "openReadOnly", "(Lokio/Path;)Lokio/FileHandle;", .ext (.okioPath f) :: .ext (.okioFileSystem fsId) :: rest =>
      let hp' := st.heap.recordOkio fsId (.openReadOnly f)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioFileHandle f false false true) :: rest, heap := hp' })
    | "openReadWrite", "(Lokio/Path;ZZ)Lokio/FileHandle;",
        .i32 me :: .i32 mc :: .ext (.okioPath f) :: .ext (.okioFileSystem fsId) :: rest =>
      let bmc := mc != 0
      let bme := me != 0
      let hp' := st.heap.recordOkio fsId (.openReadWrite f bmc bme)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioFileHandle f true bmc bme) :: rest, heap := hp' })
    | "source", "(Lokio/Path;)Lokio/Source;", .ext (.okioPath f) :: .ext (.okioFileSystem fsId) :: rest =>
      let hp' := st.heap.recordOkio fsId (.source f)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioSource f) :: rest, heap := hp' })
    | "sink", "(Lokio/Path;Z)Lokio/Sink;", .i32 mc :: .ext (.okioPath f) :: .ext (.okioFileSystem fsId) :: rest =>
      let bmc := mc != 0
      let hp' := st.heap.recordOkio fsId (.sink f bmc)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioSink f bmc false) :: rest, heap := hp' })
    | "appendingSink", "(Lokio/Path;Z)Lokio/Sink;", .i32 me :: .ext (.okioPath f) :: .ext (.okioFileSystem fsId) :: rest =>
      let bme := me != 0
      let hp' := st.heap.recordOkio fsId (.appendingSink f bme)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioSink f false true) :: rest, heap := hp' })
    | "createDirectory", "(Lokio/Path;Z)V", .i32 mc :: .ext (.okioPath d) :: .ext (.okioFileSystem fsId) :: rest =>
      let hp' := st.heap.recordOkio fsId (.createDirectory d (mc != 0))
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "createDirectories", "(Lokio/Path;Z)V", .i32 mc :: .ext (.okioPath d) :: .ext (.okioFileSystem fsId) :: rest =>
      let hp' := st.heap.recordOkio fsId (.createDirectories d (mc != 0))
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "atomicMove", "(Lokio/Path;Lokio/Path;)V",
        .ext (.okioPath t) :: .ext (.okioPath s) :: .ext (.okioFileSystem fsId) :: rest =>
      let hp' := st.heap.recordOkio fsId (.atomicMove s t)
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "copy", "(Lokio/Path;Lokio/Path;)V",
        .ext (.okioPath t) :: .ext (.okioPath s) :: .ext (.okioFileSystem fsId) :: rest =>
      let hp' := st.heap.recordOkio fsId (.copy s t)
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "delete", "(Lokio/Path;Z)V", .i32 me :: .ext (.okioPath p) :: .ext (.okioFileSystem fsId) :: rest =>
      let hp' := st.heap.recordOkio fsId (.delete p (me != 0))
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "deleteRecursively", "(Lokio/Path;Z)V", .i32 me :: .ext (.okioPath p) :: .ext (.okioFileSystem fsId) :: rest =>
      let hp' := st.heap.recordOkio fsId (.deleteRecursively p (me != 0))
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "createSymlink", "(Lokio/Path;Lokio/Path;)V",
        .ext (.okioPath t) :: .ext (.okioPath s) :: .ext (.okioFileSystem fsId) :: rest =>
      let hp' := st.heap.recordOkio fsId (.createSymlink s t)
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "close", "()V", .ext (.okioFileSystem fsId) :: rest =>
      let hp' := { st.heap.recordOkio fsId .close with
        closedFileSystems := st.heap.closedFileSystems ++ [fsId] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Non-recursive base hooks for `:filesystem` leaf operations. -/
def fileSystemBaseHooks : Jvm.JvmHooks FileSystemExt FileSystemHeap where
  isSubtypeOf := fileSystemIsSubtypeOf
  checkInstanceOf := fileSystemCheckInstanceOf
  checkCast := fileSystemCheckCast
  beqRefExt := beqRefFileSystemExt
  extDisjointFromHeap := fileSystemExtDisjointFromHeap
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unit)
    | "okio/FileSystem", "SYSTEM" => some (.ext (.okioFileSystem 0))
    | "okio/FileSystem", "SYSTEM_TEMPORARY_DIRECTORY" => some (.ext (.okioPath "/tmp"))
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := fileSystemStepInvokeSpecial
  stepInvokeStatic := fileSystemStepInvokeStatic
  stepInvokeInterface := fileSystemStepInvokeInterface
  stepInvokeVirtual := fileSystemStepInvokeVirtual

end FileSystem.JvmVerification

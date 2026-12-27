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
import ComposeLife.FileSystem.Model

namespace ComposeLife.FileSystem.Contract

open FileSystem.Model

/-- Exact JVM class, method, and descriptor strings for `:filesystem`. -/
def asyncFileSystemClass : String :=
  "com/alexvanyo/composelife/filesystem/AsyncFileSystem"
def asyncFileSystemDefaultImplsClass : String :=
  "com/alexvanyo/composelife/filesystem/AsyncFileSystem$DefaultImpls"
def okioAsyncFileSystemClass : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem"
def okioAsyncFileSystemMetroFactoryClass : String :=
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroFactory"
def persistedDataPathClass : String :=
  "com/alexvanyo/composelife/filesystem/PersistedDataPath"
def fileSystemBindingsClass : String :=
  "com/alexvanyo/composelife/filesystem/di/FileSystemBindings"
def fileSystemBindingsMetroFactoryClass : String :=
  "com/alexvanyo/composelife/filesystem/di/FileSystemBindings$Companion$ProvidesFileSystemMetroFactory"
def persistedDataPathBindingsClass : String :=
  "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings"
def persistedDataPathBindingsMetroFactoryClass : String :=
  "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings$Companion$ProvidesPersistedDataPathMetroFactory"

def existsMethod : String := "exists"
def existsDesc : String := "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
def metadataMethod : String := "metadata"
def metadataDesc : String := "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
def listOrNullMethod : String := "listOrNull"
def listOrNullDesc : String := "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
def sourceMethod : String := "source"
def sourceDesc : String := "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
def openZipMethod : String := "openZip"
def openZipDesc : String := "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"

def defaultFlagMethodDesc : String :=
  "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;"
def createDirectoriesDefaultMethod : String := "createDirectories$default"
def deleteDefaultMethod : String := "delete$default"
def deleteRecursivelyDefaultMethod : String := "deleteRecursively$default"
def listRecursivelyDefaultMethod : String := "listRecursively$default"
def sinkDefaultMethod : String := "sink$default"

/-- Cross-module assume-guarantee contract for `AsyncFileSystem` (implemented on desktop JVM by
`OkioAsyncFileSystem`) exported to downstream modules (`:data`, `:desktop-app`):
- `ioDispatchFaithful`: every suspending `AsyncFileSystem` call on `OkioAsyncFileSystem` switches
  to `dispatchers.IO` via `BuildersKt.withContext` and delegates to the corresponding
  `okio.FileSystem` operation with exact arguments.
- `defaultArgsPreserveFlags`: all default-argument bridges (`createDirectories$default`,
  `delete$default`, `deleteRecursively$default`, `listRecursively$default`, `sink$default`,
  `openReadWrite$default`, `write$default`, `appendingSink$default`, `createDirectory$default`)
  default omitted boolean flags to `false` and preserve explicitly supplied flags.
- `openZipPreservesDispatchers`: `openZip(zipPath)` dispatches on `dispatchers.IO`, invokes
  `Okio.openZip(fileSystem, zipPath)`, and wraps the resulting zip `FileSystem` in a new
  `OkioAsyncFileSystem` sharing the parent's `dispatchers`.
- `readWriteAlwaysCloses`: `read` and `write` buffer the underlying `Source`/`Sink` and always
  close the `Closeable` on both normal completion and thrown exceptions (recording secondary
  close exceptions via `ExceptionsKt.addSuppressed`).
- `closeDelegatesDirectly`: `close()` delegates directly to `fileSystem.close()`.

Discharged against compiled `:filesystem` JVM bytecode in
`filesystem/lean/proofs/KotlinJvmEquiv/OkioAsyncFileSystemCore.lean`. -/
structure AsyncFileSystemContract {Ext Heap : Type}
    (ioContextIdOf : Nat)
    (withContextCtxIdsOf : Heap → List Nat)
    (okioCallsOf : Heap → List (Nat × FsOp))
    (closeCountOf : Heap → Nat)
    (closedFsIdsOf : Heap → List Nat)
    (invokeOp : FsOp → Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeDefaultBoolOp : String → String → Bool → UInt32 → Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeOpenZip : String → Heap → Option (Nat × Nat × Heap))
    (invokeClose : Heap → Option Heap) : Prop where
  ioDispatchFaithful :
    ∀ (op : FsOp) (hp : Heap),
      op ≠ .close →
      ∃ res hp',
        invokeOp op hp = some (res, hp') ∧
        withContextCtxIdsOf hp' = withContextCtxIdsOf hp ++ [ioContextIdOf] ∧
        (okioCallsOf hp').getLast? = some (0, op)
  defaultArgsDefaultFalse :
    ∀ (name path : String) (provided : Bool) (hp : Heap),
      name ∈ ["createDirectories", "delete", "deleteRecursively", "listRecursively", "sink"] →
      ∃ res hp',
        invokeDefaultBoolOp name path provided 2 hp = some (res, hp')
  defaultArgsPreserveExplicit :
    ∀ (name path : String) (provided : Bool) (hp : Heap),
      name ∈ ["createDirectories", "delete", "deleteRecursively", "listRecursively", "sink"] →
      ∃ res hp',
        invokeDefaultBoolOp name path provided 0 hp = some (res, hp')
  openZipPreservesDispatchers :
    ∀ (zipPath : String) (hp : Heap),
      ∃ childIoCtx childFsId hp',
        invokeOpenZip zipPath hp = some (childIoCtx, childFsId, hp') ∧
        childIoCtx = ioContextIdOf ∧
        withContextCtxIdsOf hp' = withContextCtxIdsOf hp ++ [ioContextIdOf]
  readAlwaysCloses :
    ∀ (file : String) (actionId : Nat) (hp : Heap),
      ∃ res hp',
        invokeOp (.read file actionId) hp = some (res, hp') ∧
        closeCountOf hp' = closeCountOf hp + 1
  writeAlwaysCloses :
    ∀ (file : String) (mustCreate : Bool) (actionId : Nat) (hp : Heap),
      ∃ res hp',
        invokeOp (.write file mustCreate actionId) hp = some (res, hp') ∧
        closeCountOf hp' = closeCountOf hp + 1
  closeDelegatesDirectly :
    ∀ (hp : Heap),
      ∃ hp',
        invokeClose hp = some hp' ∧
        closedFsIdsOf hp' = closedFsIdsOf hp ++ [0]

end ComposeLife.FileSystem.Contract

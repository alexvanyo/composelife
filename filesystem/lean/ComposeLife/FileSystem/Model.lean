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

namespace FileSystem.Model

/-- All 23 operations exposed by `AsyncFileSystem` (22 suspending IO operations + `close`). -/
inductive FsOp where
  | canonicalize (path : String)
  | metadata (path : String)
  | metadataOrNull (path : String)
  | exists (path : String)
  | list (dir : String)
  | listOrNull (dir : String)
  | listRecursively (dir : String) (followSymlinks : Bool)
  | openReadOnly (file : String)
  | openReadWrite (file : String) (mustCreate : Bool) (mustExist : Bool)
  | source (file : String)
  | read (file : String) (actionId : Nat)
  | sink (file : String) (mustCreate : Bool)
  | write (file : String) (mustCreate : Bool) (actionId : Nat)
  | appendingSink (file : String) (mustExist : Bool)
  | createDirectory (dir : String) (mustCreate : Bool)
  | createDirectories (dir : String) (mustCreate : Bool)
  | atomicMove (source : String) (target : String)
  | copy (source : String) (target : String)
  | delete (path : String) (mustExist : Bool)
  | deleteRecursively (fileOrDirectory : String) (mustExist : Bool)
  | createSymlink (source : String) (target : String)
  | openZip (zipPath : String)
  | close
  deriving DecidableEq, Repr, Inhabited

/-- Abstract outcome of an Okio `Closeable.use` block (`read` / `write`):
- `ok`: resource opened, action returned `result`, resource closed cleanly.
- `failed`: action or close threw `primaryEx`, with optional `suppressedEx` recorded via
  `ExceptionsKt.addSuppressed` when both action and close threw. -/
inductive UseOutcome where
  | ok (result : Nat) (closed : Bool)
  | failed (primaryEx : String) (suppressedEx : Option String) (closed : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of Okio's inlined `Closeable.use` block inside `OkioAsyncFileSystem.read` and `write`.
Always closes the resource; if the action throws `primaryEx` and `close()` also throws `closeEx`,
`primaryEx` is rethrown with `closeEx` attached via `addSuppressed`. -/
def runUseBlock (actionResult : Except String Nat) (closeError : Option String) : UseOutcome :=
  match actionResult with
  | .ok v =>
    match closeError with
    | none => .ok v true
    | some cerr => .failed cerr none true
  | .error aerr =>
    match closeError with
    | none => .failed aerr none true
    | some cerr => .failed aerr (some cerr) true

/-- Resolve a Kotlin default boolean parameter from the compiler's default-argument bitmask.
Every optional boolean flag on `AsyncFileSystem` defaults to `false` when its mask bit is set. -/
def resolveDefaultBool (provided : Bool) (mask : UInt32) (bit : UInt32) : Bool :=
  if (mask &&& bit) != 0 then false else provided

/-- Resolve both optional boolean flags (`mustCreate`, `mustExist`) for `AsyncFileSystem.openReadWrite$default`
(bit 2 controls `mustCreate`, bit 4 controls `mustExist`). -/
def resolveOpenReadWriteFlags (mustCreate mustExist : Bool) (mask : UInt32) : Bool × Bool :=
  (resolveDefaultBool mustCreate mask 2, resolveDefaultBool mustExist mask 4)

/-- Abstract state of an `OkioAsyncFileSystem` instance wrapping an Okio `FileSystem` (`fsId`)
and dispatching suspending operations onto `dispatchers.IO` (`ioContextId`). -/
structure OkioFsState where
  fsId : Nat := 0
  ioContextId : Nat := 1
  closed : Bool := false
  dispatchLog : List (Nat × FsOp) := []
  nextZipFsId : Nat := 100
  deriving DecidableEq, Repr, Inhabited

/-- Model of dispatching a suspending `OkioAsyncFileSystem` operation via `withContext(dispatchers.IO)`. -/
def dispatchOnIo (s : OkioFsState) (op : FsOp) : OkioFsState :=
  { s with dispatchLog := s.dispatchLog ++ [(s.ioContextId, op)] }

/-- Model of `OkioAsyncFileSystem.openZip(zipPath)`: logs the IO-dispatched `openZip` call on the
parent filesystem and returns a child `OkioAsyncFileSystem` preserving `ioContextId` with a fresh
underlying Okio zip filesystem id. -/
def openZipModel (s : OkioFsState) (zipPath : String) : OkioFsState × OkioFsState :=
  let zipFsId := s.nextZipFsId
  let parent' := {
    dispatchOnIo s (.openZip zipPath) with
    nextZipFsId := zipFsId + 1
  }
  let child : OkioFsState := {
    fsId := zipFsId
    ioContextId := s.ioContextId
    closed := false
    dispatchLog := []
    nextZipFsId := zipFsId + 1
  }
  (parent', child)

/-- Model of `OkioAsyncFileSystem.close()`: delegates synchronously to `fileSystem.close()`. -/
def closeModel (s : OkioFsState) : OkioFsState :=
  { s with closed := true }

/-- Safety invariant: every suspending IO operation logged by `OkioAsyncFileSystem` was dispatched
on `s.ioContextId` (`dispatchers.IO`). -/
def AllIoDispatchedOnIoContext (s : OkioFsState) : Prop :=
  ∀ entry ∈ s.dispatchLog, entry.1 = s.ioContextId

end FileSystem.Model

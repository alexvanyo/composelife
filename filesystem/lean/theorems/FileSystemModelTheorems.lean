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

import models.FileSystemModel
import proofs.FileSystemModelProofs

namespace FileSystem
open FileSystem.Model

theorem default_flag_omitted_is_false (provided : Bool) :
    resolveDefaultBool provided 2 2 = false :=
  default_flag_omitted_is_false_Impl provided

theorem default_flag_explicit_preserved (provided : Bool) :
    resolveDefaultBool provided 0 2 = provided :=
  default_flag_explicit_preserved_Impl provided

theorem openReadWrite_defaults_independent (mustCreate mustExist : Bool) :
    resolveOpenReadWriteFlags mustCreate mustExist 0 = (mustCreate, mustExist) ∧
    resolveOpenReadWriteFlags mustCreate mustExist 2 = (false, mustExist) ∧
    resolveOpenReadWriteFlags mustCreate mustExist 4 = (mustCreate, false) ∧
    resolveOpenReadWriteFlags mustCreate mustExist 6 = (false, false) :=
  openReadWrite_defaults_independent_Impl mustCreate mustExist

theorem allIoDispatchedOnIoContext_init (fsId ioCtxId : Nat) :
    AllIoDispatchedOnIoContext { fsId := fsId, ioContextId := ioCtxId } :=
  allIoDispatchedOnIoContext_init_Impl fsId ioCtxId

theorem dispatchOnIo_preserves_io_context_invariant (s : OkioFsState) (op : FsOp)
    (hInv : AllIoDispatchedOnIoContext s) :
    AllIoDispatchedOnIoContext (dispatchOnIo s op) :=
  dispatchOnIo_preserves_io_context_invariant_Impl s op hInv

theorem dispatchOnIo_appends_exact_op (s : OkioFsState) (op : FsOp) :
    (dispatchOnIo s op).dispatchLog.getLast? = some (s.ioContextId, op) ∧
    (dispatchOnIo s op).ioContextId = s.ioContextId ∧
    (dispatchOnIo s op).fsId = s.fsId :=
  dispatchOnIo_appends_exact_op_Impl s op

theorem openZip_preserves_dispatchers_and_distinct_fs (s : OkioFsState) (zipPath : String)
    (hFresh : s.fsId < s.nextZipFsId) (hInv : AllIoDispatchedOnIoContext s) :
    let (parent', child) := openZipModel s zipPath
    child.ioContextId = s.ioContextId ∧
    child.fsId ≠ s.fsId ∧
    child.closed = false ∧
    parent'.nextZipFsId = s.nextZipFsId + 1 ∧
    parent'.dispatchLog.getLast? = some (s.ioContextId, .openZip zipPath) ∧
    AllIoDispatchedOnIoContext parent' ∧
    AllIoDispatchedOnIoContext child :=
  openZip_preserves_dispatchers_and_distinct_fs_Impl s zipPath hFresh hInv

theorem close_marks_closed_without_changing_dispatch_log (s : OkioFsState) :
    (closeModel s).closed = true ∧
    (closeModel s).dispatchLog = s.dispatchLog ∧
    (closeModel s).ioContextId = s.ioContextId :=
  close_marks_closed_without_changing_dispatch_log_Impl s

theorem use_block_always_closes_on_success (v : Nat) :
    runUseBlock (.ok v) none = .ok v true :=
  use_block_always_closes_on_success_Impl v

theorem use_block_always_closes_on_close_error (v : Nat) (closeErr : String) :
    runUseBlock (.ok v) (some closeErr) = .failed closeErr none true :=
  use_block_always_closes_on_close_error_Impl v closeErr

theorem use_block_always_closes_on_exception (actionErr : String) :
    runUseBlock (.error actionErr) none = .failed actionErr none true :=
  use_block_always_closes_on_exception_Impl actionErr

theorem use_block_suppresses_close_exception_when_primary_threw (actionErr closeErr : String) :
    runUseBlock (.error actionErr) (some closeErr) = .failed actionErr (some closeErr) true :=
  use_block_suppresses_close_exception_when_primary_threw_Impl actionErr closeErr

end FileSystem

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

namespace FileSystem
open FileSystem.Model

theorem default_flag_omitted_is_false_Impl (provided : Bool) :
    resolveDefaultBool provided 2 2 = false := by
  cases provided <;> decide +kernel

theorem default_flag_explicit_preserved_Impl (provided : Bool) :
    resolveDefaultBool provided 0 2 = provided := by
  cases provided <;> decide +kernel

theorem openReadWrite_defaults_independent_Impl (mustCreate mustExist : Bool) :
    resolveOpenReadWriteFlags mustCreate mustExist 0 = (mustCreate, mustExist) ∧
    resolveOpenReadWriteFlags mustCreate mustExist 2 = (false, mustExist) ∧
    resolveOpenReadWriteFlags mustCreate mustExist 4 = (mustCreate, false) ∧
    resolveOpenReadWriteFlags mustCreate mustExist 6 = (false, false) := by
  cases mustCreate <;> cases mustExist <;> decide +kernel

theorem allIoDispatchedOnIoContext_init_Impl (fsId ioCtxId : Nat) :
    AllIoDispatchedOnIoContext { fsId := fsId, ioContextId := ioCtxId } := by
  intro entry hMem
  simp at hMem

theorem dispatchOnIo_preserves_io_context_invariant_Impl (s : OkioFsState) (op : FsOp)
    (hInv : AllIoDispatchedOnIoContext s) :
    AllIoDispatchedOnIoContext (dispatchOnIo s op) := by
  intro entry hMem
  simp only [dispatchOnIo, List.mem_append, List.mem_singleton] at hMem
  rcases hMem with hOld | hNew
  · exact hInv entry hOld
  · subst hNew; rfl

theorem dispatchOnIo_appends_exact_op_Impl (s : OkioFsState) (op : FsOp) :
    (dispatchOnIo s op).dispatchLog.getLast? = some (s.ioContextId, op) ∧
    (dispatchOnIo s op).ioContextId = s.ioContextId ∧
    (dispatchOnIo s op).fsId = s.fsId := by
  simp [dispatchOnIo]

theorem openZip_preserves_dispatchers_and_distinct_fs_Impl (s : OkioFsState) (zipPath : String)
    (hFresh : s.fsId < s.nextZipFsId) (hInv : AllIoDispatchedOnIoContext s) :
    let (parent', child) := openZipModel s zipPath
    child.ioContextId = s.ioContextId ∧
    child.fsId ≠ s.fsId ∧
    child.closed = false ∧
    parent'.nextZipFsId = s.nextZipFsId + 1 ∧
    parent'.dispatchLog.getLast? = some (s.ioContextId, .openZip zipPath) ∧
    AllIoDispatchedOnIoContext parent' ∧
    AllIoDispatchedOnIoContext child := by
  refine ⟨rfl, by dsimp only; omega, rfl, rfl, ?_, ?_, ?_⟩
  · simp [dispatchOnIo]
  · intro entry hMem
    simp only [dispatchOnIo, List.mem_append, List.mem_singleton] at hMem
    rcases hMem with hOld | hNew
    · exact hInv entry hOld
    · subst hNew; rfl
  · intro entry hMem
    simp at hMem

theorem close_marks_closed_without_changing_dispatch_log_Impl (s : OkioFsState) :
    (closeModel s).closed = true ∧
    (closeModel s).dispatchLog = s.dispatchLog ∧
    (closeModel s).ioContextId = s.ioContextId := by
  simp [closeModel]

theorem use_block_always_closes_on_success_Impl (v : Nat) :
    runUseBlock (.ok v) none = .ok v true := by
  rfl

theorem use_block_always_closes_on_close_error_Impl (v : Nat) (closeErr : String) :
    runUseBlock (.ok v) (some closeErr) = .failed closeErr none true := by
  rfl

theorem use_block_always_closes_on_exception_Impl (actionErr : String) :
    runUseBlock (.error actionErr) none = .failed actionErr none true := by
  rfl

theorem use_block_suppresses_close_exception_when_primary_threw_Impl (actionErr closeErr : String) :
    runUseBlock (.error actionErr) (some closeErr) = .failed actionErr (some closeErr) true := by
  rfl

end FileSystem

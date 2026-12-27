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

namespace FileSystem.Mutations
open FileSystem.Model

/-- Non-vacuity witness exercising default resolution, IO dispatch, `openZip`, `use` resource
cleanup/suppression, and `close`. -/
theorem filesystem_lifecycle_nonvacuous :
    let s0 : OkioFsState := { fsId := 0, ioContextId := 7 }
    let s1 := dispatchOnIo s0 (.createDirectories "/tmp/patterns" (resolveDefaultBool true 2 2))
    let (s2, zipFs) := openZipModel s1 "/tmp/patterns/archive.zip"
    let s3 := closeModel s2
    s1.dispatchLog = [(7, .createDirectories "/tmp/patterns" false)] ∧
    zipFs.ioContextId = 7 ∧
    zipFs.fsId = 100 ∧
    s3.closed = true ∧
    runUseBlock (.ok 42) none = .ok 42 true ∧
    runUseBlock (.error "read failed") (some "close failed") =
      .failed "read failed" (some "close failed") true := by
  decide +kernel

/-- Mutant 1: defaulting omitted boolean flags to `true` instead of `false` violates
`default_flag_omitted_is_false`. -/
def mutantResolveDefaultTrue (provided : Bool) (mask : UInt32) (bit : UInt32) : Bool :=
  if (mask &&& bit) != 0 then true else provided

theorem mutantResolveDefaultTrue_violates_default_false :
    mutantResolveDefaultTrue false 2 2 ≠ false := by
  decide +kernel

/-- Mutant 2: dispatching an IO operation on a hardcoded wrong context id (`0`) violates
`AllIoDispatchedOnIoContext`. -/
def mutantDispatchWrongContext (s : OkioFsState) (op : FsOp) : OkioFsState :=
  { s with dispatchLog := s.dispatchLog ++ [(0, op)] }

theorem mutantDispatchWrongContext_violates_io_invariant :
    let s0 : OkioFsState := { fsId := 0, ioContextId := 7 }
    let s1 := mutantDispatchWrongContext s0 (.exists "/a")
    ¬ AllIoDispatchedOnIoContext s1 := by
  dsimp only
  intro h
  have hBad := h (0, .exists "/a") (by simp [mutantDispatchWrongContext])
  simp [mutantDispatchWrongContext] at hBad

/-- Mutant 3: `openZip` dropping `ioContextId` violates `openZip_preserves_dispatchers_and_distinct_fs`. -/
def mutantOpenZipWrongContext (s : OkioFsState) (zipPath : String) : OkioFsState × OkioFsState :=
  let (parent', child) := openZipModel s zipPath
  (parent', { child with ioContextId := s.ioContextId + 1 })

theorem mutantOpenZipWrongContext_violates_dispatcher_preservation :
    let s0 : OkioFsState := { fsId := 0, ioContextId := 7 }
    (mutantOpenZipWrongContext s0 "/a.zip").2.ioContextId ≠ s0.ioContextId := by
  decide +kernel

/-- Mutant 4: `use` block failing to close resource when action throws violates
`use_block_always_closes_on_exception`. -/
def mutantUseLeaksOnException (actionResult : Except String Nat) (closeError : Option String) : UseOutcome :=
  match actionResult with
  | .ok v => runUseBlock (.ok v) closeError
  | .error aerr => .failed aerr none false

theorem mutantUseLeaksOnException_violates_close :
    mutantUseLeaksOnException (.error "io") none ≠ .failed "io" none true := by
  decide +kernel

/-- Mutant 5: `use` block overwriting the primary exception with the close exception instead of
suppressing it violates `use_block_suppresses_close_exception_when_primary_threw`. -/
def mutantUseOverwritesPrimary (actionResult : Except String Nat) (closeError : Option String) : UseOutcome :=
  match actionResult, closeError with
  | .error _, some cerr => .failed cerr none true
  | _, _ => runUseBlock actionResult closeError

theorem mutantUseOverwritesPrimary_violates_suppression :
    mutantUseOverwritesPrimary (.error "primary") (some "close") ≠
      .failed "primary" (some "close") true := by
  decide +kernel

end FileSystem.Mutations

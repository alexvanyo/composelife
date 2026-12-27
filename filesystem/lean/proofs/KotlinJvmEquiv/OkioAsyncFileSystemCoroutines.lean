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

namespace FileSystem.KotlinJvmVerification
open FileSystem.JvmVerification
open FileSystem.KotlinJvmBytecode

set_option maxRecDepth 8000

local instance : Jvm.HasDefaultIsZero fileSystemBaseHooks := ⟨rfl⟩

/-- Canonical heap containing an initialized `OkioAsyncFileSystem` at `addr 0`. -/
def mkOkioFsHeap (ioCtxId fsId : Nat) : Jvm.JvmHeap FileSystemExt :=
  (({} : Jvm.JvmHeap FileSystemExt).allocFast (.instance clsOkioAsyncFileSystem
    [("dispatchers", .ext (.dispatchers ioCtxId)), ("fileSystem", .ext (.okioFileSystem fsId))])).2

/-- Lookup lifted `create` program for any of the 22 `OkioAsyncFileSystem$<op>$2` classes. -/
def okioLambdaCreateProg? (cls : String) : Option (List JvmInstr) :=
  match cls with
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$canonicalize$2" =>
    some OkioAsyncFileSystem_canonicalize_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$metadata$2" =>
    some OkioAsyncFileSystem_metadata_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$metadataOrNull$2" =>
    some OkioAsyncFileSystem_metadataOrNull_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$exists$2" =>
    some OkioAsyncFileSystem_exists_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$list$2" =>
    some OkioAsyncFileSystem_list_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$listOrNull$2" =>
    some OkioAsyncFileSystem_listOrNull_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$listRecursively$2" =>
    some OkioAsyncFileSystem_listRecursively_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openReadOnly$2" =>
    some OkioAsyncFileSystem_openReadOnly_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openReadWrite$2" =>
    some OkioAsyncFileSystem_openReadWrite_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$source$2" =>
    some OkioAsyncFileSystem_source_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$read$2" =>
    some OkioAsyncFileSystem_read_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$sink$2" =>
    some OkioAsyncFileSystem_sink_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$write$2" =>
    some OkioAsyncFileSystem_write_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$appendingSink$2" =>
    some OkioAsyncFileSystem_appendingSink_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createDirectory$2" =>
    some OkioAsyncFileSystem_createDirectory_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createDirectories$2" =>
    some OkioAsyncFileSystem_createDirectories_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$atomicMove$2" =>
    some OkioAsyncFileSystem_atomicMove_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$copy$2" =>
    some OkioAsyncFileSystem_copy_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$delete$2" =>
    some OkioAsyncFileSystem_delete_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$deleteRecursively$2" =>
    some OkioAsyncFileSystem_deleteRecursively_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createSymlink$2" =>
    some OkioAsyncFileSystem_createSymlink_2_create_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openZip$2" =>
    some OkioAsyncFileSystem_openZip_2_create_prog
  | _ => none

/-- Lookup lifted `invokeSuspend` program for any of the 22 `OkioAsyncFileSystem$<op>$2` classes. -/
def okioLambdaInvokeSuspendProg? (cls : String) : Option (List JvmInstr) :=
  match cls with
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$canonicalize$2" =>
    some OkioAsyncFileSystem_canonicalize_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$metadata$2" =>
    some OkioAsyncFileSystem_metadata_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$metadataOrNull$2" =>
    some OkioAsyncFileSystem_metadataOrNull_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$exists$2" =>
    some OkioAsyncFileSystem_exists_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$list$2" =>
    some OkioAsyncFileSystem_list_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$listOrNull$2" =>
    some OkioAsyncFileSystem_listOrNull_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$listRecursively$2" =>
    some OkioAsyncFileSystem_listRecursively_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openReadOnly$2" =>
    some OkioAsyncFileSystem_openReadOnly_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openReadWrite$2" =>
    some OkioAsyncFileSystem_openReadWrite_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$source$2" =>
    some OkioAsyncFileSystem_source_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$read$2" =>
    some OkioAsyncFileSystem_read_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$sink$2" =>
    some OkioAsyncFileSystem_sink_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$write$2" =>
    some OkioAsyncFileSystem_write_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$appendingSink$2" =>
    some OkioAsyncFileSystem_appendingSink_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createDirectory$2" =>
    some OkioAsyncFileSystem_createDirectory_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createDirectories$2" =>
    some OkioAsyncFileSystem_createDirectories_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$atomicMove$2" =>
    some OkioAsyncFileSystem_atomicMove_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$copy$2" =>
    some OkioAsyncFileSystem_copy_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$delete$2" =>
    some OkioAsyncFileSystem_delete_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$deleteRecursively$2" =>
    some OkioAsyncFileSystem_deleteRecursively_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createSymlink$2" =>
    some OkioAsyncFileSystem_createSymlink_2_invokeSuspend_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openZip$2" =>
    some OkioAsyncFileSystem_openZip_2_invokeSuspend_prog
  | _ => none

/-- Lookup lifted `invoke` program for any of the 22 `OkioAsyncFileSystem$<op>$2` classes. -/
def okioLambdaInvokeProg? (cls : String) : Option (List JvmInstr) :=
  match cls with
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$canonicalize$2" =>
    some OkioAsyncFileSystem_canonicalize_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$metadata$2" =>
    some OkioAsyncFileSystem_metadata_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$metadataOrNull$2" =>
    some OkioAsyncFileSystem_metadataOrNull_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$exists$2" =>
    some OkioAsyncFileSystem_exists_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$list$2" =>
    some OkioAsyncFileSystem_list_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$listOrNull$2" =>
    some OkioAsyncFileSystem_listOrNull_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$listRecursively$2" =>
    some OkioAsyncFileSystem_listRecursively_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openReadOnly$2" =>
    some OkioAsyncFileSystem_openReadOnly_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openReadWrite$2" =>
    some OkioAsyncFileSystem_openReadWrite_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$source$2" =>
    some OkioAsyncFileSystem_source_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$read$2" =>
    some OkioAsyncFileSystem_read_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$sink$2" =>
    some OkioAsyncFileSystem_sink_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$write$2" =>
    some OkioAsyncFileSystem_write_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$appendingSink$2" =>
    some OkioAsyncFileSystem_appendingSink_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createDirectory$2" =>
    some OkioAsyncFileSystem_createDirectory_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createDirectories$2" =>
    some OkioAsyncFileSystem_createDirectories_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$atomicMove$2" =>
    some OkioAsyncFileSystem_atomicMove_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$copy$2" =>
    some OkioAsyncFileSystem_copy_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$delete$2" =>
    some OkioAsyncFileSystem_delete_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$deleteRecursively$2" =>
    some OkioAsyncFileSystem_deleteRecursively_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$createSymlink$2" =>
    some OkioAsyncFileSystem_createSymlink_2_invoke_prog
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$openZip$2" =>
    some OkioAsyncFileSystem_openZip_2_invoke_prog
  | _ => none

/-- Non-recursive dispatch hooks for `OkioAsyncFileSystem$<op>$2.invoke`: executes the real lifted
`create` and `invokeSuspend` bytecode programs. -/
def coroBaseDispatchHooks : Jvm.JvmHooks FileSystemExt FileSystemHeap :=
  { fileSystemBaseHooks with
    stepInvokeVirtual := fun st cls method desc =>
      match method, desc, st.stack with
      | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          cont :: arg :: recv :: rest =>
        match okioLambdaCreateProg? cls with
        | some prog =>
          match Jvm.runJvmResFast fileSystemBaseHooks 30 prog 0 prog
              (initFileSystemJvmState [(0, recv), (1, arg), (2, cont)] st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | none => .inr none
        | none => fileSystemBaseHooks.stepInvokeVirtual st cls method desc
      | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: recv :: rest =>
        match okioLambdaInvokeSuspendProg? cls with
        | some prog =>
          match Jvm.runJvmResFast fileSystemBaseHooks 120 prog 0 prog
              (initFileSystemJvmState [(0, recv), (1, arg)] st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | none => .inr none
        | none => fileSystemBaseHooks.stepInvokeVirtual st cls method desc
      | _, _, _ => fileSystemBaseHooks.stepInvokeVirtual st cls method desc
  }

/-- Non-recursive dispatch hooks for `OkioAsyncFileSystem$<op>$2.invoke_1` (Function2 bridge):
executes the real lifted `invoke` bytecode program under `coroBaseDispatchHooks`. -/
def coroInvoke1DispatchHooks : Jvm.JvmHooks FileSystemExt FileSystemHeap :=
  { coroBaseDispatchHooks with
    stepInvokeVirtual := fun st cls method desc =>
      match method, desc, st.stack with
      | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: scope :: recv :: rest =>
        match okioLambdaInvokeProg? cls with
        | some prog =>
          match Jvm.runJvmResFast coroBaseDispatchHooks 40 prog 0 prog
              (initFileSystemJvmState [(0, recv), (1, scope), (2, cont)] st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | none => .inr none
        | none => coroBaseDispatchHooks.stepInvokeVirtual st cls method desc
      | _, _, _ => coroBaseDispatchHooks.stepInvokeVirtual st cls method desc
  }

local instance : Jvm.HasDefaultIsZero coroBaseDispatchHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero coroInvoke1DispatchHooks := ⟨rfl⟩

/-- Configurable throw hook for testing all 4 `Closeable.use` exception-table paths in
`OkioAsyncFileSystem$read$2.invokeSuspend` and `OkioAsyncFileSystem$write$2.invokeSuspend`. -/
def useBlockThrowHook (actionErr? closeErr? : Option String) :
    Jvm.JvmThrowHook FileSystemExt FileSystemHeap :=
  fun st instr =>
    match instr with
    | .invokeinterface "kotlin/jvm/functions/Function1" "invoke" _ =>
      match actionErr? with
      | some msg => some (.ext (.ioException msg), st.jvmHeap, st.heap)
      | none => none
    | .invokeinterface "java/io/Closeable" "close" "()V" =>
      match closeErr? with
      | some msg =>
        let hp' := { st.heap with closeCount := st.heap.closeCount + 1 }
        some (.ext (.closeException msg), st.jvmHeap, hp')
      | none => none
    | _ => none

/-! ### 1-Path Read-Only Operations (`canonicalize`, `metadata`, `metadataOrNull`, `exists`,
`list`, `listOrNull`, `openReadOnly`, `source`) — 40 methods -/

theorem okioLambda_canonicalize_equiv (ioCtxId fsId scopeId contId : Nat) (path : String) (hp : FileSystemHeap) :
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsCanonicalize2
      [("this$0", .heapRef 0), ("$path", .ext (.okioPath path)), ("label", .i32 0)])).2
    let jhBad := (jh0.allocFast (.instance clsCanonicalize2
      [("this$0", .heapRef 0), ("$path", .ext (.okioPath path)), ("label", .i32 1)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_canonicalize_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath path)),
        (3, .ext (.continuation contId))] hp jh1) = some (.unit, e) ∧
      e.jvmHeap.readField? (.heapRef 1) "$path" = some (.ext (.okioPath path))) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_canonicalize_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e) ∧
      e.jvmHeap.readField? (.heapRef 2) "$path" = some (.ext (.okioPath path))) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_canonicalize_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.ext (.okioPath ("canonical:" ++ path)), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .canonicalize path)]) ∧
    (∃ e, Jvm.runJvmResWithHandlers fileSystemBaseHooks [] (fun _ _ => none) 30
      OkioAsyncFileSystem_canonicalize_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jhBad) =
      some (.thrown (.heapRef 2), e)) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_canonicalize_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioPath ("canonical:" ++ path)), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .canonicalize path)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_canonicalize_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioPath ("canonical:" ++ path)), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .canonicalize path)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

theorem okioLambda_metadata_equiv (ioCtxId fsId scopeId contId : Nat) (path : String) (hp : FileSystemHeap) :
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsMetadata2
      [("this$0", .heapRef 0), ("$path", .ext (.okioPath path)), ("label", .i32 0)])).2
    let jhBad := (jh0.allocFast (.instance clsMetadata2
      [("this$0", .heapRef 0), ("$path", .ext (.okioPath path)), ("label", .i32 1)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_metadata_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath path)),
        (3, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_metadata_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_metadata_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.ext (.okioMetadata path), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .metadata path)]) ∧
    (∃ e, Jvm.runJvmResWithHandlers fileSystemBaseHooks [] (fun _ _ => none) 30
      OkioAsyncFileSystem_metadata_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jhBad) =
      some (.thrown (.heapRef 2), e)) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_metadata_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioMetadata path), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .metadata path)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_metadata_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioMetadata path), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .metadata path)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

theorem okioLambda_metadataOrNull_equiv (ioCtxId fsId scopeId contId : Nat) (path : String) (hp : FileSystemHeap) :
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsMetadataOrNull2
      [("this$0", .heapRef 0), ("$path", .ext (.okioPath path)), ("label", .i32 0)])).2
    let expected : FileSystemVal := if hp.existingPaths.contains path then .ext (.okioMetadata path) else .null
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_metadataOrNull_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath path)),
        (3, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_metadataOrNull_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_metadataOrNull_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) = some (expected, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .metadataOrNull path)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_metadataOrNull_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (expected, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .metadataOrNull path)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_metadataOrNull_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (expected, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .metadataOrNull path)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

theorem okioLambda_exists_equiv (ioCtxId fsId scopeId contId : Nat) (path : String) (hp : FileSystemHeap) :
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsExists2
      [("this$0", .heapRef 0), ("$path", .ext (.okioPath path)), ("label", .i32 0)])).2
    let expected : FileSystemVal := .boxedBool (hp.existingPaths.contains path)
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_exists_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath path)),
        (3, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_exists_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_exists_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) = some (expected, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .exists path)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_exists_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (expected, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .exists path)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_exists_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (expected, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .exists path)]) := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · cases hEx : ep.contains path <;> (
      jvm_to_fast
      · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step 25
        simp only [hEx]; rfl
      · rfl)
  · cases hEx : ep.contains path <;> (
      jvm_to_fast
      · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step 25
        simp only [initFileSystemJvmState, Jvm.initJvmState, hEx]; rfl
      · rfl)
  · cases hEx : ep.contains path <;> (
      jvm_to_fast
      · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step 25
        simp only [initFileSystemJvmState, Jvm.initJvmState, hEx]; rfl
      · rfl)

theorem okioLambda_list_equiv (ioCtxId fsId scopeId contId : Nat) (dir : String) (hp : FileSystemHeap) :
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsList2
      [("this$0", .heapRef 0), ("$dir", .ext (.okioPath dir)), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_list_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath dir)),
        (3, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_list_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_list_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.ext (.okioPathList dir), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .list dir)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_list_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioPathList dir), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .list dir)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_list_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioPathList dir), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .list dir)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

theorem okioLambda_listOrNull_equiv (ioCtxId fsId scopeId contId : Nat) (dir : String) (hp : FileSystemHeap) :
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsListOrNull2
      [("this$0", .heapRef 0), ("$dir", .ext (.okioPath dir)), ("label", .i32 0)])).2
    let expected : FileSystemVal := if hp.existingPaths.contains dir then .ext (.okioPathList dir) else .null
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_listOrNull_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath dir)),
        (3, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_listOrNull_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_listOrNull_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) = some (expected, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .listOrNull dir)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_listOrNull_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (expected, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .listOrNull dir)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_listOrNull_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (expected, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .listOrNull dir)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

theorem okioLambda_openReadOnly_equiv (ioCtxId fsId scopeId contId : Nat) (file : String) (hp : FileSystemHeap) :
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsOpenReadOnly2
      [("this$0", .heapRef 0), ("$file", .ext (.okioPath file)), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_openReadOnly_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath file)),
        (3, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_openReadOnly_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_openReadOnly_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.ext (.okioFileHandle file false false true), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .openReadOnly file)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_openReadOnly_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioFileHandle file false false true), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .openReadOnly file)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_openReadOnly_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioFileHandle file false false true), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .openReadOnly file)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

theorem okioLambda_source_equiv (ioCtxId fsId scopeId contId : Nat) (file : String) (hp : FileSystemHeap) :
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsSource2
      [("this$0", .heapRef 0), ("$file", .ext (.okioPath file)), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_source_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath file)),
        (3, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_source_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_source_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.ext (.okioSource file), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .source file)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_source_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioSource file), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .source file)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_source_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioSource file), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .source file)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

/-! ### Flagged & Multi-Arg Operations (`listRecursively`, `openReadWrite`, `sink`, `appendingSink`,
`createDirectory`, `createDirectories`, `delete`, `deleteRecursively`, `atomicMove`, `copy`,
`createSymlink`) — 55 methods -/

theorem okioLambda_listRecursively_equiv (ioCtxId fsId scopeId contId : Nat) (dir : String) (follow : Bool)
    (hp : FileSystemHeap) :
    let bVal : FileSystemVal := .i32 (if follow then 1 else 0)
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsListRecursively2
      [("this$0", .heapRef 0), ("$dir", .ext (.okioPath dir)), ("$followSymlinks", bVal), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_listRecursively_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath dir)),
        (3, bVal), (4, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_listRecursively_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_listRecursively_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.ext (.okioPathSeq dir follow), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .listRecursively dir follow)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_listRecursively_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioPathSeq dir follow), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .listRecursively dir follow)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_listRecursively_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioPathSeq dir follow), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .listRecursively dir follow)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases follow <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases follow <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases follow <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases follow <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases follow <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)

theorem okioLambda_openReadWrite_equiv (ioCtxId fsId scopeId contId : Nat) (file : String) (mc me : Bool)
    (hp : FileSystemHeap) :
    let vmc : FileSystemVal := .i32 (if mc then 1 else 0)
    let vme : FileSystemVal := .i32 (if me then 1 else 0)
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsOpenReadWrite2
      [("this$0", .heapRef 0), ("$file", .ext (.okioPath file)), ("$mustCreate", vmc),
       ("$mustExist", vme), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 25 OkioAsyncFileSystem_openReadWrite_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath file)),
        (3, vmc), (4, vme), (5, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_openReadWrite_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_openReadWrite_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.ext (.okioFileHandle file true mc me), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .openReadWrite file mc me)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_openReadWrite_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioFileHandle file true mc me), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .openReadWrite file mc me)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_openReadWrite_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioFileHandle file true mc me), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .openReadWrite file mc me)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases mc <;> cases me <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases mc <;> cases me <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases mc <;> cases me <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases mc <;> cases me <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases mc <;> cases me <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)

theorem okioLambda_sink_equiv (ioCtxId fsId scopeId contId : Nat) (file : String) (mc : Bool)
    (hp : FileSystemHeap) :
    let vmc : FileSystemVal := .i32 (if mc then 1 else 0)
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsSink2
      [("this$0", .heapRef 0), ("$file", .ext (.okioPath file)), ("$mustCreate", vmc), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_sink_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath file)),
        (3, vmc), (4, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_sink_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_sink_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.ext (.okioSink file mc false), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .sink file mc)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_sink_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioSink file mc false), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .sink file mc)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_sink_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioSink file mc false), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .sink file mc)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases mc <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases mc <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases mc <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases mc <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases mc <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)

theorem okioLambda_appendingSink_equiv (ioCtxId fsId scopeId contId : Nat) (file : String) (me : Bool)
    (hp : FileSystemHeap) :
    let vme : FileSystemVal := .i32 (if me then 1 else 0)
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsAppendingSink2
      [("this$0", .heapRef 0), ("$file", .ext (.okioPath file)), ("$mustExist", vme), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_appendingSink_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath file)),
        (3, vme), (4, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_appendingSink_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_appendingSink_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.ext (.okioSink file false true), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .appendingSink file me)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_appendingSink_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioSink file false true), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .appendingSink file me)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_appendingSink_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.okioSink file false true), e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .appendingSink file me)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases me <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases me <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases me <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases me <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases me <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)

theorem okioLambda_createDirectory_equiv (ioCtxId fsId scopeId contId : Nat) (dir : String) (mc : Bool)
    (hp : FileSystemHeap) :
    let vmc : FileSystemVal := .i32 (if mc then 1 else 0)
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsCreateDirectory2
      [("this$0", .heapRef 0), ("$dir", .ext (.okioPath dir)), ("$mustCreate", vmc), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_createDirectory_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath dir)),
        (3, vmc), (4, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_createDirectory_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_createDirectory_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .createDirectory dir mc)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_createDirectory_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .createDirectory dir mc)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_createDirectory_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .createDirectory dir mc)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases mc <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases mc <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases mc <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases mc <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases mc <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)

theorem okioLambda_createDirectories_equiv (ioCtxId fsId scopeId contId : Nat) (dir : String) (mc : Bool)
    (hp : FileSystemHeap) :
    let vmc : FileSystemVal := .i32 (if mc then 1 else 0)
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsCreateDirectories2
      [("this$0", .heapRef 0), ("$dir", .ext (.okioPath dir)), ("$mustCreate", vmc), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_createDirectories_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath dir)),
        (3, vmc), (4, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_createDirectories_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_createDirectories_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .createDirectories dir mc)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_createDirectories_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .createDirectories dir mc)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_createDirectories_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .createDirectories dir mc)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases mc <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases mc <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases mc <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases mc <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases mc <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)

theorem okioLambda_delete_equiv (ioCtxId fsId scopeId contId : Nat) (path : String) (me : Bool)
    (hp : FileSystemHeap) :
    let vme : FileSystemVal := .i32 (if me then 1 else 0)
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsDelete2
      [("this$0", .heapRef 0), ("$path", .ext (.okioPath path)), ("$mustExist", vme), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_delete_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath path)),
        (3, vme), (4, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_delete_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_delete_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .delete path me)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_delete_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .delete path me)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_delete_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .delete path me)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases me <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases me <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases me <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases me <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases me <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)

theorem okioLambda_deleteRecursively_equiv (ioCtxId fsId scopeId contId : Nat) (path : String) (me : Bool)
    (hp : FileSystemHeap) :
    let vme : FileSystemVal := .i32 (if me then 1 else 0)
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsDeleteRecursively2
      [("this$0", .heapRef 0), ("$fileOrDirectory", .ext (.okioPath path)), ("$mustExist", vme), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_deleteRecursively_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath path)),
        (3, vme), (4, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_deleteRecursively_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_deleteRecursively_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .deleteRecursively path me)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_deleteRecursively_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .deleteRecursively path me)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_deleteRecursively_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .deleteRecursively path me)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases me <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases me <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases me <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases me <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases me <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)

theorem okioLambda_atomicMove_equiv (ioCtxId fsId scopeId contId : Nat) (src tgt : String) (hp : FileSystemHeap) :
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsAtomicMove2
      [("this$0", .heapRef 0), ("$source", .ext (.okioPath src)), ("$target", .ext (.okioPath tgt)),
       ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_atomicMove_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath src)),
        (3, .ext (.okioPath tgt)), (4, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_atomicMove_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_atomicMove_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .atomicMove src tgt)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_atomicMove_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .atomicMove src tgt)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_atomicMove_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .atomicMove src tgt)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

theorem okioLambda_copy_equiv (ioCtxId fsId scopeId contId : Nat) (src tgt : String) (hp : FileSystemHeap) :
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsCopy2
      [("this$0", .heapRef 0), ("$source", .ext (.okioPath src)), ("$target", .ext (.okioPath tgt)),
       ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_copy_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath src)),
        (3, .ext (.okioPath tgt)), (4, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_copy_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_copy_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .copy src tgt)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_copy_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .copy src tgt)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_copy_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .copy src tgt)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

theorem okioLambda_createSymlink_equiv (ioCtxId fsId scopeId contId : Nat) (src tgt : String) (hp : FileSystemHeap) :
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsCreateSymlink2
      [("this$0", .heapRef 0), ("$source", .ext (.okioPath src)), ("$target", .ext (.okioPath tgt)),
       ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_createSymlink_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath src)),
        (3, .ext (.okioPath tgt)), (4, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_createSymlink_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_createSymlink_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .createSymlink src tgt)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 40 OkioAsyncFileSystem_createSymlink_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .createSymlink src tgt)]) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 40 OkioAsyncFileSystem_createSymlink_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.ext .unit, e) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .createSymlink src tgt)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

/-! ### `openZip$2`, `read$2`, and `write$2` (with full `Closeable.use` exception tables) — 15 methods -/

theorem okioLambda_openZip_equiv (ioCtxId fsId scopeId contId : Nat) (zipPath : String) (hp : FileSystemHeap) :
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsOpenZip2
      [("this$0", .heapRef 0), ("$zipPath", .ext (.okioPath zipPath)), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_openZip_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath zipPath)),
        (3, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_openZip_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 35 OkioAsyncFileSystem_openZip_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) = some (.heapRef 2, e) ∧
      e.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers ioCtxId)) ∧
      e.jvmHeap.readField? (.heapRef 2) "fileSystem" = some (.ext (.okioFileSystem hp.nextZipFsId)) ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .openZip zipPath)]) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 45 OkioAsyncFileSystem_openZip_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 3, e) ∧
      e.jvmHeap.readField? (.heapRef 3) "dispatchers" = some (.ext (.dispatchers ioCtxId)) ∧
      e.jvmHeap.readField? (.heapRef 3) "fileSystem" = some (.ext (.okioFileSystem hp.nextZipFsId))) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 45 OkioAsyncFileSystem_openZip_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 3, e) ∧
      e.jvmHeap.readField? (.heapRef 3) "dispatchers" = some (.ext (.dispatchers ioCtxId)) ∧
      e.jvmHeap.readField? (.heapRef 3) "fileSystem" = some (.ext (.okioFileSystem hp.nextZipFsId))) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩

theorem okioLambda_read_equiv (ioCtxId fsId aid scopeId contId : Nat) (file : String) (hp : FileSystemHeap) :
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsRead2
      [("this$0", .heapRef 0), ("$file", .ext (.okioPath file)),
       ("$readerAction", .ext (.readerAction aid)), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_read_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath file)),
        (3, .ext (.readerAction aid)), (4, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_read_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 100 OkioAsyncFileSystem_read_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.ext (.actionResult aid file), e) ∧
      e.heap.closeCount = hp.closeCount + 1) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 120 OkioAsyncFileSystem_read_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.actionResult aid file), e) ∧
      e.heap.closeCount = hp.closeCount + 1) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 120 OkioAsyncFileSystem_read_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.actionResult aid file), e) ∧
      e.heap.closeCount = hp.closeCount + 1) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

/-- Verifies all 4 paths (1 normal + 3 exception paths) of Okio's inlined `Closeable.use`
exception table in `OkioAsyncFileSystem$read$2.invokeSuspend`:
0. Normal action + normal `close()` -> returns `actionResult` and closes once.
1. Normal action + throwing `close()` -> closes once and throws `closeException`.
2. Throwing action + normal `close()` -> closes once and rethrows `ioException`.
3. Throwing action + throwing `close()` -> closes once, attaches `closeException` via
   `ExceptionsKt.addSuppressed`, and rethrows the primary `ioException`. -/
theorem okioLambda_read_use_exception_paths (ioCtxId fsId aid : Nat) (file actErr closeErr : String)
    (hp : FileSystemHeap) :
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsRead2
      [("this$0", .heapRef 0), ("$file", .ext (.okioPath file)),
       ("$readerAction", .ext (.readerAction aid)), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmResWithHandlers fileSystemBaseHooks OkioAsyncFileSystem_read_2_invokeSuspend_handlers
      (useBlockThrowHook none none) 120 OkioAsyncFileSystem_read_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.returned (.ext (.actionResult aid file)), e) ∧
      e.heap.closeCount = hp.closeCount + 1) ∧
    (∃ e, Jvm.runJvmResWithHandlers fileSystemBaseHooks OkioAsyncFileSystem_read_2_invokeSuspend_handlers
      (useBlockThrowHook none (some closeErr)) 120 OkioAsyncFileSystem_read_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.thrown (.ext (.closeException closeErr)), e) ∧
      e.heap.closeCount = hp.closeCount + 1) ∧
    (∃ e, Jvm.runJvmResWithHandlers fileSystemBaseHooks OkioAsyncFileSystem_read_2_invokeSuspend_handlers
      (useBlockThrowHook (some actErr) none) 120 OkioAsyncFileSystem_read_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.thrown (.ext (.ioException actErr)), e) ∧
      e.heap.closeCount = hp.closeCount + 1 ∧
      e.heap.suppressedPairs = hp.suppressedPairs) ∧
    (∃ e, Jvm.runJvmResWithHandlers fileSystemBaseHooks OkioAsyncFileSystem_read_2_invokeSuspend_handlers
      (useBlockThrowHook (some actErr) (some closeErr)) 120 OkioAsyncFileSystem_read_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.thrown (.ext (.ioException actErr)), e) ∧
      e.heap.closeCount = hp.closeCount + 1 ∧
      e.heap.suppressedPairs = hp.suppressedPairs ++ [(actErr, closeErr)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_⟩
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast; · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩

theorem okioLambda_write_equiv (ioCtxId fsId aid scopeId contId : Nat) (file : String) (mc : Bool)
    (hp : FileSystemHeap) :
    let vmc : FileSystemVal := .i32 (if mc then 1 else 0)
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsWrite2
      [("this$0", .heapRef 0), ("$file", .ext (.okioPath file)), ("$mustCreate", vmc),
       ("$writerAction", .ext (.writerAction aid)), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 25 OkioAsyncFileSystem_write_2_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.okioPath file)),
        (3, vmc), (4, .ext (.writerAction aid)), (5, .ext (.continuation contId))] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 30 OkioAsyncFileSystem_write_2_create_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 100 OkioAsyncFileSystem_write_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.ext (.actionResult aid file), e) ∧
      e.heap.closeCount = hp.closeCount + 1) ∧
    (∃ e, Jvm.runJvmRes coroBaseDispatchHooks 120 OkioAsyncFileSystem_write_2_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.actionResult aid file), e) ∧
      e.heap.closeCount = hp.closeCount + 1) ∧
    (∃ e, Jvm.runJvmRes coroInvoke1DispatchHooks 120 OkioAsyncFileSystem_write_2_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh1) =
      some (.ext (.actionResult aid file), e) ∧
      e.heap.closeCount = hp.closeCount + 1) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases mc <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases mc <;> (jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step)
  · cases mc <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases mc <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases mc <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)

/-- Verifies all 4 paths (1 normal + 3 exception paths) of Okio's inlined `Closeable.use`
exception table in `OkioAsyncFileSystem$write$2.invokeSuspend` (matching `read$2`). -/
theorem okioLambda_write_use_exception_paths (ioCtxId fsId aid : Nat) (file actErr closeErr : String)
    (mc : Bool) (hp : FileSystemHeap) :
    let vmc : FileSystemVal := .i32 (if mc then 1 else 0)
    let jh0 := mkOkioFsHeap ioCtxId fsId
    let jh1 := (jh0.allocFast (.instance clsWrite2
      [("this$0", .heapRef 0), ("$file", .ext (.okioPath file)), ("$mustCreate", vmc),
       ("$writerAction", .ext (.writerAction aid)), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmResWithHandlers fileSystemBaseHooks OkioAsyncFileSystem_write_2_invokeSuspend_handlers
      (useBlockThrowHook none none) 120 OkioAsyncFileSystem_write_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.returned (.ext (.actionResult aid file)), e) ∧
      e.heap.closeCount = hp.closeCount + 1) ∧
    (∃ e, Jvm.runJvmResWithHandlers fileSystemBaseHooks OkioAsyncFileSystem_write_2_invokeSuspend_handlers
      (useBlockThrowHook none (some closeErr)) 120 OkioAsyncFileSystem_write_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.thrown (.ext (.closeException closeErr)), e) ∧
      e.heap.closeCount = hp.closeCount + 1) ∧
    (∃ e, Jvm.runJvmResWithHandlers fileSystemBaseHooks OkioAsyncFileSystem_write_2_invokeSuspend_handlers
      (useBlockThrowHook (some actErr) none) 120 OkioAsyncFileSystem_write_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.thrown (.ext (.ioException actErr)), e) ∧
      e.heap.closeCount = hp.closeCount + 1 ∧
      e.heap.suppressedPairs = hp.suppressedPairs) ∧
    (∃ e, Jvm.runJvmResWithHandlers fileSystemBaseHooks OkioAsyncFileSystem_write_2_invokeSuspend_handlers
      (useBlockThrowHook (some actErr) (some closeErr)) 120 OkioAsyncFileSystem_write_2_invokeSuspend_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
      some (.thrown (.ext (.ioException actErr)), e) ∧
      e.heap.closeCount = hp.closeCount + 1 ∧
      e.heap.suppressedPairs = hp.suppressedPairs ++ [(actErr, closeErr)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases mc <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases mc <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases mc <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | exact ⟨rfl, rfl⟩)
  · cases mc <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | exact ⟨rfl, rfl⟩)

end FileSystem.KotlinJvmVerification

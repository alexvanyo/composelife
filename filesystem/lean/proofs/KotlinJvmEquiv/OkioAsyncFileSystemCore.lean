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
import ComposeLife.FileSystem.Contract
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.BindingsAndFactories
import proofs.KotlinJvmEquiv.OkioAsyncFileSystemCoroutines

namespace FileSystem.KotlinJvmVerification
open FileSystem.JvmVerification
open FileSystem.KotlinJvmBytecode
open FileSystem.Model

set_option maxRecDepth 8000

local instance : Jvm.HasDefaultIsZero fileSystemBaseHooks := ⟨rfl⟩

/-- End-to-end `withContext` dispatch hooks: when `OkioAsyncFileSystem.<op>` calls
`BuildersKt.withContext(ioCtx, block, cont)`, records `(ioCtxId, blockAddr)` in
`withContextCalls` AND (when `withContextSuspends = false`) executes the real lifted
`OkioAsyncFileSystem$<op>$2.invokeSuspend(Unit.INSTANCE)` bytecode against `fileSystemBaseHooks`. -/
def okioWithContextHooks : Jvm.JvmHooks FileSystemExt FileSystemHeap :=
  { fileSystemBaseHooks with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "kotlinx/coroutines/BuildersKt" =>
        match method, desc, st.stack with
        | "withContext",
            "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            _cont :: .heapRef blockAddr :: .ext (.coroutineContext ctxId) :: rest =>
          let hp1 := { st.heap with withContextCalls := st.heap.withContextCalls ++ [(ctxId, blockAddr)] }
          if st.heap.withContextSuspends then
            .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest, heap := hp1 })
          else
            match st.jvmHeap.get? blockAddr with
            | some (.instance blockCls _) =>
              match okioLambdaInvokeSuspendProg? blockCls with
              | some prog =>
                match Jvm.runJvmResFast fileSystemBaseHooks 120 prog 0 prog
                    (initFileSystemJvmState [(0, .heapRef blockAddr), (1, .ext .unit)] hp1 st.jvmHeap) with
                | some (v, subEnd) =>
                  .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
                | none => .inr none
              | none => .inr none
            | _ => .inr none
        | _, _, _ => fileSystemBaseHooks.stepInvokeStatic st cls method desc
      | _ => fileSystemBaseHooks.stepInvokeStatic st cls method desc
  }

local instance : Jvm.HasDefaultIsZero okioWithContextHooks := ⟨rfl⟩

private theorem boxBool_ite (b : Bool) :
    ((if b then (1 : UInt32) else 0) != 0) = b := by
  cases b <;> rfl

/-! ### `OkioAsyncFileSystem` Core Methods (`<clinit>`, `<init>`, accessors, `close`) — 5 methods -/

theorem okioAsyncFileSystem_core_methods_equiv (ioCtxId fsId : Nat) (hp : FileSystemHeap) :
    let jhBlank := (({} : Jvm.JvmHeap FileSystemExt).allocFast (.instance clsOkioAsyncFileSystem [])).2
    let jhInit := mkOkioFsHeap ioCtxId fsId
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10 OkioAsyncFileSystem_clinit_prog
      (initFileSystemJvmState [] hp {}) = some (.unit, e) ∧
      e.jvmHeap.getStatic? clsOkioAsyncFileSystem "$stable" = some (.i32 8)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_init_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.dispatchers ioCtxId)),
        (2, .ext (.okioFileSystem fsId))] hp jhBlank) = some (.unit, e) ∧
      e.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.dispatchers ioCtxId)) ∧
      e.jvmHeap.readField? (.heapRef 0) "fileSystem" = some (.ext (.okioFileSystem fsId))) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10 OkioAsyncFileSystem_access_getDispatchers_p_prog
      (initFileSystemJvmState [(0, .heapRef 0)] hp jhInit) = some (.ext (.dispatchers ioCtxId), e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10 OkioAsyncFileSystem_access_getFileSystem_p_prog
      (initFileSystemJvmState [(0, .heapRef 0)] hp jhInit) = some (.ext (.okioFileSystem fsId), e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 15 OkioAsyncFileSystem_close_prog
      (initFileSystemJvmState [(0, .heapRef 0)] hp jhInit) = some (.unit, e) ∧
      e.heap.closedFileSystems = hp.closedFileSystems ++ [fsId] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .close)]) := by
  dsimp only [mkOkioFsHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### All 22 Suspending `OkioAsyncFileSystem` Operations: End-to-End IO Dispatch & Delegation -/

theorem okioAsyncFileSystem_canonicalize_equiv (ioCtxId fsId contId : Nat) (p : String)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 60 OkioAsyncFileSystem_canonicalize_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath p)), (2, .ext (.continuation contId))]
        hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext (.okioPath ("canonical:" ++ p)), e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .canonicalize p)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  jvm_prove

theorem okioAsyncFileSystem_metadata_equiv (ioCtxId fsId contId : Nat) (p : String)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 60 OkioAsyncFileSystem_metadata_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath p)), (2, .ext (.continuation contId))]
        hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext (.okioMetadata p), e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .metadata p)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  jvm_prove

theorem okioAsyncFileSystem_metadataOrNull_equiv (ioCtxId fsId contId : Nat) (p : String)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 60 OkioAsyncFileSystem_metadataOrNull_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath p)), (2, .ext (.continuation contId))]
        hp (mkOkioFsHeap ioCtxId fsId)) =
      some (if hp.existingPaths.contains p then .ext (.okioMetadata p) else .null, e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .metadataOrNull p)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  jvm_prove

theorem okioAsyncFileSystem_exists_equiv (ioCtxId fsId contId : Nat) (p : String)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 60 OkioAsyncFileSystem_exists_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath p)), (2, .ext (.continuation contId))]
        hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.boxedBool (hp.existingPaths.contains p), e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .exists p)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  rw [← boxBool_ite (ep.contains p)]
  jvm_prove

theorem okioAsyncFileSystem_list_equiv (ioCtxId fsId contId : Nat) (d : String)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 60 OkioAsyncFileSystem_list_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath d)), (2, .ext (.continuation contId))]
        hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext (.okioPathList d), e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .list d)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  jvm_prove

theorem okioAsyncFileSystem_listOrNull_equiv (ioCtxId fsId contId : Nat) (d : String)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 60 OkioAsyncFileSystem_listOrNull_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath d)), (2, .ext (.continuation contId))]
        hp (mkOkioFsHeap ioCtxId fsId)) =
      some (if hp.existingPaths.contains d then .ext (.okioPathList d) else .null, e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .listOrNull d)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  jvm_prove

theorem okioAsyncFileSystem_listRecursively_equiv (ioCtxId fsId contId : Nat) (d : String) (follow : Bool)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_listRecursively_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath d)),
        (2, .i32 (if follow then 1 else 0)), (3, .ext (.continuation contId))]
        hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext (.okioPathSeq d follow), e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .listRecursively d follow)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  cases follow <;> jvm_prove

theorem okioAsyncFileSystem_openReadOnly_equiv (ioCtxId fsId contId : Nat) (f : String)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 60 OkioAsyncFileSystem_openReadOnly_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath f)), (2, .ext (.continuation contId))]
        hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext (.okioFileHandle f false false true), e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .openReadOnly f)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  jvm_prove

theorem okioAsyncFileSystem_openReadWrite_equiv (ioCtxId fsId contId : Nat) (f : String) (mc me : Bool)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 90 OkioAsyncFileSystem_openReadWrite_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath f)),
        (2, .i32 (if mc then 1 else 0)), (3, .i32 (if me then 1 else 0)),
        (4, .ext (.continuation contId))] hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext (.okioFileHandle f true mc me), e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .openReadWrite f mc me)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  cases mc <;> cases me <;> jvm_prove

theorem okioAsyncFileSystem_source_equiv (ioCtxId fsId contId : Nat) (f : String)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 60 OkioAsyncFileSystem_source_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath f)), (2, .ext (.continuation contId))]
        hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext (.okioSource f), e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .source f)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  jvm_prove

theorem okioAsyncFileSystem_read_equiv (ioCtxId fsId aid contId : Nat) (f : String)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_read_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath f)), (2, .ext (.readerAction aid)),
        (3, .ext (.continuation contId))] hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext (.actionResult aid f), e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .source f)] ++ [(0, .read f aid)] ∧
      e.heap.closeCount = hp.closeCount + 1 := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  jvm_prove

theorem okioAsyncFileSystem_sink_equiv (ioCtxId fsId contId : Nat) (f : String) (mc : Bool)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_sink_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath f)),
        (2, .i32 (if mc then 1 else 0)), (3, .ext (.continuation contId))]
        hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext (.okioSink f mc false), e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .sink f mc)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  cases mc <;> jvm_prove

theorem okioAsyncFileSystem_write_equiv (ioCtxId fsId aid contId : Nat) (f : String) (mc : Bool)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 90 OkioAsyncFileSystem_write_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath f)),
        (2, .i32 (if mc then 1 else 0)), (3, .ext (.writerAction aid)),
        (4, .ext (.continuation contId))] hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext (.actionResult aid f), e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .sink f mc)] ++ [(0, .write f mc aid)] ∧
      e.heap.closeCount = hp.closeCount + 1 := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  cases mc <;> jvm_prove

theorem okioAsyncFileSystem_appendingSink_equiv (ioCtxId fsId contId : Nat) (f : String) (me : Bool)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_appendingSink_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath f)),
        (2, .i32 (if me then 1 else 0)), (3, .ext (.continuation contId))]
        hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext (.okioSink f false true), e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .appendingSink f me)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  cases me <;> jvm_prove

theorem okioAsyncFileSystem_createDirectory_equiv (ioCtxId fsId contId : Nat) (d : String) (mc : Bool)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_createDirectory_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath d)),
        (2, .i32 (if mc then 1 else 0)), (3, .ext (.continuation contId))]
        hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext .unit, e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .createDirectory d mc)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  cases mc <;> jvm_prove

theorem okioAsyncFileSystem_createDirectories_equiv (ioCtxId fsId contId : Nat) (d : String) (mc : Bool)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_createDirectories_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath d)),
        (2, .i32 (if mc then 1 else 0)), (3, .ext (.continuation contId))]
        hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext .unit, e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .createDirectories d mc)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  cases mc <;> jvm_prove

theorem okioAsyncFileSystem_atomicMove_equiv (ioCtxId fsId contId : Nat) (s t : String)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_atomicMove_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath s)), (2, .ext (.okioPath t)),
        (3, .ext (.continuation contId))] hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext .unit, e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .atomicMove s t)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  jvm_prove

theorem okioAsyncFileSystem_copy_equiv (ioCtxId fsId contId : Nat) (s t : String)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_copy_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath s)), (2, .ext (.okioPath t)),
        (3, .ext (.continuation contId))] hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext .unit, e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .copy s t)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  jvm_prove

theorem okioAsyncFileSystem_delete_equiv (ioCtxId fsId contId : Nat) (p : String) (me : Bool)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_delete_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath p)),
        (2, .i32 (if me then 1 else 0)), (3, .ext (.continuation contId))]
        hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext .unit, e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .delete p me)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  cases me <;> jvm_prove

theorem okioAsyncFileSystem_deleteRecursively_equiv (ioCtxId fsId contId : Nat) (p : String) (me : Bool)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_deleteRecursively_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath p)),
        (2, .i32 (if me then 1 else 0)), (3, .ext (.continuation contId))]
        hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext .unit, e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .deleteRecursively p me)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  cases me <;> jvm_prove

theorem okioAsyncFileSystem_createSymlink_equiv (ioCtxId fsId contId : Nat) (s t : String)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_createSymlink_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath s)), (2, .ext (.okioPath t)),
        (3, .ext (.continuation contId))] hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext .unit, e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .createSymlink s t)] := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  jvm_prove

theorem okioAsyncFileSystem_openZip_equiv (ioCtxId fsId contId : Nat) (zp : String)
    (hp : FileSystemHeap) (hNoSusp : hp.withContextSuspends = false) :
    ∃ e, Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_openZip_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath zp)),
        (2, .ext (.continuation contId))] hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.heapRef 3, e) ∧
      e.heap.withContextCalls = hp.withContextCalls ++ [(ioCtxId, 1)] ∧
      e.heap.okioCalls = hp.okioCalls ++ [(fsId, .openZip zp)] ∧
      e.jvmHeap.readField? (.heapRef 3) "dispatchers" = some (.ext (.dispatchers ioCtxId)) ∧
      e.jvmHeap.readField? (.heapRef 3) "fileSystem" = some (.ext (.okioFileSystem hp.nextZipFsId)) := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hNoSusp; subst hNoSusp
  jvm_prove

/-- Verifies that Unit-returning suspending methods propagate `COROUTINE_SUSPENDED` unchanged when
`BuildersKt.withContext` suspends (covering the `if_acmpne` suspension branch). -/
theorem okioAsyncFileSystem_unitOps_propagate_suspended (ioCtxId fsId contId : Nat) (p : String)
    (hp : FileSystemHeap) (hSusp : hp.withContextSuspends = true) :
    (∃ e, Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_createDirectories_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath p)), (2, .i32 0),
        (3, .ext (.continuation contId))] hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext .coroutineSuspended, e)) ∧
    (∃ e, Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_delete_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath p)), (2, .i32 0),
        (3, .ext (.continuation contId))] hp (mkOkioFsHeap ioCtxId fsId)) =
      some (.ext .coroutineSuspended, e)) := by
  rcases hp with ⟨wc, wcs, wcr, oc, ep, nz, cc, cfs, sp, afc⟩
  dsimp only at hSusp; subst hSusp
  refine ⟨?_, ?_⟩ <;> jvm_prove

end FileSystem.KotlinJvmVerification

namespace FileSystem.ContractVerification
open FileSystem.JvmVerification
open FileSystem.KotlinJvmBytecode
open FileSystem.KotlinJvmVerification
open FileSystem.Model

set_option maxRecDepth 8000

/-! ### Discharging `ComposeLife.FileSystem.Contract.AsyncFileSystemContract` -/

/-- Uniform end-to-end bytecode runner dispatching any `FsOp` to its corresponding lifted
`OkioAsyncFileSystem` program (running `withContext` into the lifted `$<op>$2.invokeSuspend` body). -/
def runOkioFsOp (ioCtxId : Nat) (op : FsOp) (hp : FileSystemHeap) :
    Option (FileSystemVal × FileSystemHeap) :=
  let jh := mkOkioFsHeap ioCtxId 0
  let hp' := { hp with withContextSuspends := false }
  let res? : Option (FileSystemVal × FileSystemState) :=
    match op with
    | .canonicalize p =>
      Jvm.runJvmRes okioWithContextHooks 60 OkioAsyncFileSystem_canonicalize_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath p)), (2, .ext (.continuation 0))] hp' jh)
    | .metadata p =>
      Jvm.runJvmRes okioWithContextHooks 60 OkioAsyncFileSystem_metadata_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath p)), (2, .ext (.continuation 0))] hp' jh)
    | .metadataOrNull p =>
      Jvm.runJvmRes okioWithContextHooks 60 OkioAsyncFileSystem_metadataOrNull_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath p)), (2, .ext (.continuation 0))] hp' jh)
    | .exists p =>
      Jvm.runJvmRes okioWithContextHooks 60 OkioAsyncFileSystem_exists_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath p)), (2, .ext (.continuation 0))] hp' jh)
    | .list d =>
      Jvm.runJvmRes okioWithContextHooks 60 OkioAsyncFileSystem_list_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath d)), (2, .ext (.continuation 0))] hp' jh)
    | .listOrNull d =>
      Jvm.runJvmRes okioWithContextHooks 60 OkioAsyncFileSystem_listOrNull_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath d)), (2, .ext (.continuation 0))] hp' jh)
    | .listRecursively d f =>
      Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_listRecursively_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath d)),
          (2, .i32 (if f then 1 else 0)), (3, .ext (.continuation 0))] hp' jh)
    | .openReadOnly f =>
      Jvm.runJvmRes okioWithContextHooks 60 OkioAsyncFileSystem_openReadOnly_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath f)), (2, .ext (.continuation 0))] hp' jh)
    | .openReadWrite f mc me =>
      Jvm.runJvmRes okioWithContextHooks 90 OkioAsyncFileSystem_openReadWrite_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath f)),
          (2, .i32 (if mc then 1 else 0)), (3, .i32 (if me then 1 else 0)),
          (4, .ext (.continuation 0))] hp' jh)
    | .source f =>
      Jvm.runJvmRes okioWithContextHooks 60 OkioAsyncFileSystem_source_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath f)), (2, .ext (.continuation 0))] hp' jh)
    | .read f aid =>
      Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_read_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath f)),
          (2, .ext (.readerAction aid)), (3, .ext (.continuation 0))] hp' jh)
    | .sink f mc =>
      Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_sink_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath f)),
          (2, .i32 (if mc then 1 else 0)), (3, .ext (.continuation 0))] hp' jh)
    | .write f mc aid =>
      Jvm.runJvmRes okioWithContextHooks 90 OkioAsyncFileSystem_write_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath f)),
          (2, .i32 (if mc then 1 else 0)), (3, .ext (.writerAction aid)),
          (4, .ext (.continuation 0))] hp' jh)
    | .appendingSink f me =>
      Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_appendingSink_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath f)),
          (2, .i32 (if me then 1 else 0)), (3, .ext (.continuation 0))] hp' jh)
    | .createDirectory d mc =>
      Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_createDirectory_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath d)),
          (2, .i32 (if mc then 1 else 0)), (3, .ext (.continuation 0))] hp' jh)
    | .createDirectories d mc =>
      Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_createDirectories_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath d)),
          (2, .i32 (if mc then 1 else 0)), (3, .ext (.continuation 0))] hp' jh)
    | .atomicMove s t =>
      Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_atomicMove_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath s)),
          (2, .ext (.okioPath t)), (3, .ext (.continuation 0))] hp' jh)
    | .copy s t =>
      Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_copy_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath s)),
          (2, .ext (.okioPath t)), (3, .ext (.continuation 0))] hp' jh)
    | .delete p me =>
      Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_delete_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath p)),
          (2, .i32 (if me then 1 else 0)), (3, .ext (.continuation 0))] hp' jh)
    | .deleteRecursively p me =>
      Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_deleteRecursively_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath p)),
          (2, .i32 (if me then 1 else 0)), (3, .ext (.continuation 0))] hp' jh)
    | .createSymlink s t =>
      Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_createSymlink_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath s)),
          (2, .ext (.okioPath t)), (3, .ext (.continuation 0))] hp' jh)
    | .openZip zp =>
      Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_openZip_prog
        (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath zp)),
          (2, .ext (.continuation 0))] hp' jh)
    | .close =>
      Jvm.runJvmRes fileSystemBaseHooks 15 OkioAsyncFileSystem_close_prog
        (initFileSystemJvmState [(0, .heapRef 0)] hp' jh)
  res?.map (fun (v, st) => (v, st.heap))

/-- Runner for the 5 `AsyncFileSystem` default-argument bridges used by `:data`. -/
def runDefaultBoolOp (name path : String) (provided : Bool) (mask : UInt32) (hp : FileSystemHeap) :
    Option (FileSystemVal × FileSystemHeap) :=
  let slots : List (Nat × FileSystemVal) :=
    [(0, .ext (.anyRef 0)), (1, .ext (.okioPath path)),
     (2, .i32 (if provided then 1 else 0)), (3, .ext (.continuation 0)),
     (4, .i32 mask), (5, .null)]
  let prog? : Option (List JvmInstr) :=
    match name with
    | "createDirectories" => some AsyncFileSystem_createDirectories_default_prog
    | "delete" => some AsyncFileSystem_delete_default_prog
    | "deleteRecursively" => some AsyncFileSystem_deleteRecursively_default_prog
    | "listRecursively" => some AsyncFileSystem_listRecursively_default_prog
    | "sink" => some AsyncFileSystem_sink_default_prog
    | _ => none
  match prog? with
  | some prog =>
    (Jvm.runJvmRes fileSystemBaseHooks 30 prog (initFileSystemJvmState slots hp {})).map
      (fun (v, st) => (v, st.heap))
  | none => none

/-- Runner for `OkioAsyncFileSystem.openZip` extracting the child's `(ioContextId, fsId, heap)`. -/
def runOkioOpenZip (ioCtxId : Nat) (zipPath : String) (hp : FileSystemHeap) :
    Option (Nat × Nat × FileSystemHeap) :=
  let hp' := { hp with withContextSuspends := false }
  match Jvm.runJvmRes okioWithContextHooks 80 OkioAsyncFileSystem_openZip_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext (.okioPath zipPath)),
        (2, .ext (.continuation 0))] hp' (mkOkioFsHeap ioCtxId 0)) with
  | some (childRef, endSt) =>
    match endSt.jvmHeap.readField? childRef "dispatchers",
          endSt.jvmHeap.readField? childRef "fileSystem" with
    | some (.ext (.dispatchers childIo)), some (.ext (.okioFileSystem childFs)) =>
      some (childIo, childFs, endSt.heap)
    | _, _ => none
  | none => none

/-- Runner for `OkioAsyncFileSystem.close()`. -/
def runOkioClose (ioCtxId : Nat) (hp : FileSystemHeap) : Option FileSystemHeap :=
  match Jvm.runJvmRes fileSystemBaseHooks 15 OkioAsyncFileSystem_close_prog
      (initFileSystemJvmState [(0, .heapRef 0)] hp (mkOkioFsHeap ioCtxId 0)) with
  | some (_, endSt) => some endSt.heap
  | none => none

/-- Discharges the exported `ComposeLife.FileSystem.Contract.AsyncFileSystemContract` directly
from the verified desktop JVM bytecode of `OkioAsyncFileSystem` and `AsyncFileSystem`. -/
theorem okioAsyncFileSystem_satisfies_contract (ioCtxId : Nat) :
    ComposeLife.FileSystem.Contract.AsyncFileSystemContract (Ext := FileSystemExt) (Heap := FileSystemHeap)
      ioCtxId
      (fun hp => hp.withContextCalls.map Prod.fst)
      (fun hp => hp.okioCalls)
      (fun hp => hp.closeCount)
      (fun hp => hp.closedFileSystems)
      (runOkioFsOp ioCtxId)
      runDefaultBoolOp
      (runOkioOpenZip ioCtxId)
      (runOkioClose ioCtxId) where
  ioDispatchFaithful := by
    intro op hp hNotClose
    let hp' : FileSystemHeap := { hp with withContextSuspends := false }
    cases op with
    | canonicalize p =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_canonicalize_equiv ioCtxId 0 0 p hp' rfl
      exact ⟨.ext (.okioPath ("canonical:" ++ p)), e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | metadata p =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_metadata_equiv ioCtxId 0 0 p hp' rfl
      exact ⟨.ext (.okioMetadata p), e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | metadataOrNull p =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_metadataOrNull_equiv ioCtxId 0 0 p hp' rfl
      exact ⟨if hp.existingPaths.contains p then .ext (.okioMetadata p) else .null, e.heap,
        by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | «exists» p =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_exists_equiv ioCtxId 0 0 p hp' rfl
      exact ⟨.boxedBool (hp.existingPaths.contains p), e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | list d =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_list_equiv ioCtxId 0 0 d hp' rfl
      exact ⟨.ext (.okioPathList d), e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | listOrNull d =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_listOrNull_equiv ioCtxId 0 0 d hp' rfl
      exact ⟨if hp.existingPaths.contains d then .ext (.okioPathList d) else .null, e.heap,
        by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | listRecursively d f =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_listRecursively_equiv ioCtxId 0 0 d f hp' rfl
      exact ⟨.ext (.okioPathSeq d f), e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | openReadOnly f =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_openReadOnly_equiv ioCtxId 0 0 f hp' rfl
      exact ⟨.ext (.okioFileHandle f false false true), e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | openReadWrite f mc me =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_openReadWrite_equiv ioCtxId 0 0 f mc me hp' rfl
      exact ⟨.ext (.okioFileHandle f true mc me), e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | source f =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_source_equiv ioCtxId 0 0 f hp' rfl
      exact ⟨.ext (.okioSource f), e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | read f aid =>
      obtain ⟨e, hRun, hWc, hOkio, _⟩ := okioAsyncFileSystem_read_equiv ioCtxId 0 aid 0 f hp' rfl
      exact ⟨.ext (.actionResult aid f), e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | sink f mc =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_sink_equiv ioCtxId 0 0 f mc hp' rfl
      exact ⟨.ext (.okioSink f mc false), e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | write f mc aid =>
      obtain ⟨e, hRun, hWc, hOkio, _⟩ := okioAsyncFileSystem_write_equiv ioCtxId 0 aid 0 f mc hp' rfl
      exact ⟨.ext (.actionResult aid f), e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | appendingSink f me =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_appendingSink_equiv ioCtxId 0 0 f me hp' rfl
      exact ⟨.ext (.okioSink f false true), e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | createDirectory d mc =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_createDirectory_equiv ioCtxId 0 0 d mc hp' rfl
      exact ⟨.ext .unit, e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | createDirectories d mc =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_createDirectories_equiv ioCtxId 0 0 d mc hp' rfl
      exact ⟨.ext .unit, e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | atomicMove s t =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_atomicMove_equiv ioCtxId 0 0 s t hp' rfl
      exact ⟨.ext .unit, e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | copy s t =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_copy_equiv ioCtxId 0 0 s t hp' rfl
      exact ⟨.ext .unit, e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | delete p me =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_delete_equiv ioCtxId 0 0 p me hp' rfl
      exact ⟨.ext .unit, e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | deleteRecursively p me =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_deleteRecursively_equiv ioCtxId 0 0 p me hp' rfl
      exact ⟨.ext .unit, e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | createSymlink s t =>
      obtain ⟨e, hRun, hWc, hOkio⟩ := okioAsyncFileSystem_createSymlink_equiv ioCtxId 0 0 s t hp' rfl
      exact ⟨.ext .unit, e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | openZip zp =>
      obtain ⟨e, hRun, hWc, hOkio, _, _⟩ := okioAsyncFileSystem_openZip_equiv ioCtxId 0 0 zp hp' rfl
      exact ⟨.heapRef 3, e.heap, by simp [runOkioFsOp, hp', hRun], by simp [hWc, hp'], by simp [hOkio, hp']⟩
    | close => exact absurd rfl hNotClose
  defaultArgsDefaultFalse := by
    intro name path provided hp hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨e, hRun, _⟩ := (asyncFileSystem_createDirectories_default_equiv path provided 0 hp).1
      exact ⟨.ext .unit, e.heap, by simp [runDefaultBoolOp, hRun]⟩
    · obtain ⟨e, hRun, _⟩ := (asyncFileSystem_delete_default_equiv path provided 0 hp).1
      exact ⟨.ext .unit, e.heap, by simp [runDefaultBoolOp, hRun]⟩
    · obtain ⟨e, hRun, _⟩ := (asyncFileSystem_deleteRecursively_default_equiv path provided 0 hp).1
      exact ⟨.ext .unit, e.heap, by simp [runDefaultBoolOp, hRun]⟩
    · obtain ⟨e, hRun, _⟩ := (asyncFileSystem_listRecursively_default_equiv path provided 0 hp).1
      exact ⟨.ext (.okioPathSeq path false), e.heap, by simp [runDefaultBoolOp, hRun]⟩
    · obtain ⟨e, hRun, _⟩ := (asyncFileSystem_sink_default_equiv path provided 0 hp).1
      exact ⟨.ext (.okioSink path false false), e.heap, by simp [runDefaultBoolOp, hRun]⟩
  defaultArgsPreserveExplicit := by
    intro name path provided hp hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨e, hRun, _⟩ := (asyncFileSystem_createDirectories_default_equiv path provided 0 hp).2.1
      exact ⟨.ext .unit, e.heap, by simp [runDefaultBoolOp, hRun]⟩
    · obtain ⟨e, hRun, _⟩ := (asyncFileSystem_delete_default_equiv path provided 0 hp).2.1
      exact ⟨.ext .unit, e.heap, by simp [runDefaultBoolOp, hRun]⟩
    · obtain ⟨e, hRun, _⟩ := (asyncFileSystem_deleteRecursively_default_equiv path provided 0 hp).2.1
      exact ⟨.ext .unit, e.heap, by simp [runDefaultBoolOp, hRun]⟩
    · obtain ⟨e, hRun, _⟩ := (asyncFileSystem_listRecursively_default_equiv path provided 0 hp).2.1
      exact ⟨.ext (.okioPathSeq path provided), e.heap, by simp [runDefaultBoolOp, hRun]⟩
    · obtain ⟨e, hRun, _⟩ := (asyncFileSystem_sink_default_equiv path provided 0 hp).2.1
      exact ⟨.ext (.okioSink path provided false), e.heap, by simp [runDefaultBoolOp, hRun]⟩
  openZipPreservesDispatchers := by
    intro zipPath hp
    let hp' : FileSystemHeap := { hp with withContextSuspends := false }
    obtain ⟨e, hRun, hWc, _, hDisp, hFs⟩ := okioAsyncFileSystem_openZip_equiv ioCtxId 0 0 zipPath hp' rfl
    exact ⟨ioCtxId, hp.nextZipFsId, e.heap, by simp [runOkioOpenZip, hp', hRun, hDisp, hFs], rfl, by simp [hWc, hp']⟩
  readAlwaysCloses := by
    intro file aid hp
    let hp' : FileSystemHeap := { hp with withContextSuspends := false }
    obtain ⟨e, hRun, _, _, hClose⟩ := okioAsyncFileSystem_read_equiv ioCtxId 0 aid 0 file hp' rfl
    exact ⟨.ext (.actionResult aid file), e.heap, by simp [runOkioFsOp, hp', hRun], hClose⟩
  writeAlwaysCloses := by
    intro file mc aid hp
    let hp' : FileSystemHeap := { hp with withContextSuspends := false }
    obtain ⟨e, hRun, _, _, hClose⟩ := okioAsyncFileSystem_write_equiv ioCtxId 0 aid 0 file mc hp' rfl
    exact ⟨.ext (.actionResult aid file), e.heap, by simp [runOkioFsOp, hp', hRun], hClose⟩
  closeDelegatesDirectly := by
    intro hp
    obtain ⟨e, hRun, hClosed, _⟩ := (okioAsyncFileSystem_core_methods_equiv ioCtxId 0 hp).2.2.2.2
    exact ⟨e.heap, by simp [runOkioClose, hRun], hClosed⟩

end FileSystem.ContractVerification

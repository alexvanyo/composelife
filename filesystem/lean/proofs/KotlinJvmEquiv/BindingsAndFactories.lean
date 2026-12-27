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

set_option maxRecDepth 4000

local instance : Jvm.HasDefaultIsZero fileSystemBaseHooks := ⟨rfl⟩

/-- Intra-module dispatch hooks for `AsyncFileSystem` `$default` bridges, Metro factories,
DI binding companions, and Metro contributions, executing the real lifted bytecode for every
intra-module call. -/
def bindingsDispatchHooks : Jvm.JvmHooks FileSystemExt FileSystemHeap :=
  { fileSystemBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroContributionToDevzacsweersmetroappScopeocf15" =>
        match method, desc, st.stack with
        | "bindsAsAsyncFileSystem",
            "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;)Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;",
            inst :: recv :: rest =>
          match Jvm.runJvmResWithHandlers fileSystemBaseHooks [] (fun _ _ => none) 25
              OkioAsyncFileSystem_MetroContributionToDevzacsweersmetroappScopeocf15_bindsAsAsyncFileSystem_prog
              (initFileSystemJvmState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
          | some (.returned v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | _, _, _ => fileSystemBaseHooks.stepInvokeSpecial st cls method desc
      | _ => fileSystemBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/filesystem/AsyncFileSystem" =>
        match method, st.stack with
        | "listRecursively$default", marker :: mask :: cont :: follow :: dir :: recv :: rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 40 AsyncFileSystem_listRecursively_default_prog
              (initFileSystemJvmState
                [(0, recv), (1, dir), (2, follow), (3, cont), (4, mask), (5, marker)]
                st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | "openReadWrite$default", marker :: mask :: cont :: me :: mc :: file :: recv :: rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 40 AsyncFileSystem_openReadWrite_default_prog
              (initFileSystemJvmState
                [(0, recv), (1, file), (2, mc), (3, me), (4, cont), (5, mask), (6, marker)]
                st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | "sink$default", marker :: mask :: cont :: mc :: file :: recv :: rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 40 AsyncFileSystem_sink_default_prog
              (initFileSystemJvmState
                [(0, recv), (1, file), (2, mc), (3, cont), (4, mask), (5, marker)]
                st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | "write$default", marker :: mask :: cont :: act :: mc :: file :: recv :: rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 40 AsyncFileSystem_write_default_prog
              (initFileSystemJvmState
                [(0, recv), (1, file), (2, mc), (3, act), (4, cont), (5, mask), (6, marker)]
                st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | "appendingSink$default", marker :: mask :: cont :: me :: file :: recv :: rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 40 AsyncFileSystem_appendingSink_default_prog
              (initFileSystemJvmState
                [(0, recv), (1, file), (2, me), (3, cont), (4, mask), (5, marker)]
                st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | "createDirectory$default", marker :: mask :: cont :: mc :: dir :: recv :: rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 40 AsyncFileSystem_createDirectory_default_prog
              (initFileSystemJvmState
                [(0, recv), (1, dir), (2, mc), (3, cont), (4, mask), (5, marker)]
                st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | "createDirectories$default", marker :: mask :: cont :: mc :: dir :: recv :: rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 40 AsyncFileSystem_createDirectories_default_prog
              (initFileSystemJvmState
                [(0, recv), (1, dir), (2, mc), (3, cont), (4, mask), (5, marker)]
                st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | "delete$default", marker :: mask :: cont :: me :: path :: recv :: rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 40 AsyncFileSystem_delete_default_prog
              (initFileSystemJvmState
                [(0, recv), (1, path), (2, me), (3, cont), (4, mask), (5, marker)]
                st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | "deleteRecursively$default", marker :: mask :: cont :: me :: path :: recv :: rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 40 AsyncFileSystem_deleteRecursively_default_prog
              (initFileSystemJvmState
                [(0, recv), (1, path), (2, me), (3, cont), (4, mask), (5, marker)]
                st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | _, _ => fileSystemBaseHooks.stepInvokeStatic st cls method desc
      | "com/alexvanyo/composelife/filesystem/di/FileSystemBindings$Companion$ProvidesFileSystemMetroFactory" =>
        match method, desc, st.stack with
        | "providesFileSystem", "()Lokio/FileSystem;", rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 15
              FileSystemBindings_Companion_providesFileSystem_ComposeLife_filesystem_prog
              (initFileSystemJvmState [] st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | _, _, _ => fileSystemBaseHooks.stepInvokeStatic st cls method desc
      | "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings$Companion$ProvidesPersistedDataPathMetroFactory" =>
        match method, desc, st.stack with
        | "providesPersistedDataPath", "()Lokio/Path;", rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 15
              PersistedDataPathBindings_Companion_providesPersistedDataPath_ComposeLife_filesystem_prog
              (initFileSystemJvmState [] st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | _, _, _ => fileSystemBaseHooks.stepInvokeStatic st cls method desc
      | _ => fileSystemBaseHooks.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/filesystem/di/FileSystemBindings$Companion" =>
        match method, desc, st.stack with
        | "providesFileSystem$ComposeLife_filesystem", "()Lokio/FileSystem;", recv :: rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 10
              FileSystemBindings_Companion_providesFileSystem_ComposeLife_filesystem_prog
              (initFileSystemJvmState [(0, recv)] st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | _, _, _ => fileSystemBaseHooks.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/filesystem/di/FileSystemBindings$Companion$ProvidesFileSystemMetroFactory" =>
        match method, desc, st.stack with
        | "invoke", "()Lokio/FileSystem;", _recv :: rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 10
              FileSystemBindings_Companion_providesFileSystem_ComposeLife_filesystem_prog
              (initFileSystemJvmState [] st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | _, _, _ => fileSystemBaseHooks.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings$Companion" =>
        match method, desc, st.stack with
        | "providesPersistedDataPath$ComposeLife_filesystem", "()Lokio/Path;", recv :: rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 10
              PersistedDataPathBindings_Companion_providesPersistedDataPath_ComposeLife_filesystem_prog
              (initFileSystemJvmState [(0, recv)] st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | _, _, _ => fileSystemBaseHooks.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings$Companion$ProvidesPersistedDataPathMetroFactory" =>
        match method, desc, st.stack with
        | "invoke", "()Lokio/Path;", _recv :: rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 10
              PersistedDataPathBindings_Companion_providesPersistedDataPath_ComposeLife_filesystem_prog
              (initFileSystemJvmState [] st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | _, _, _ => fileSystemBaseHooks.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "create",
            "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroFactory;",
            fsProv :: dispProv :: recv :: rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 25 OkioAsyncFileSystem_MetroFactory_Companion_create_prog
              (initFileSystemJvmState [(0, recv), (1, dispProv), (2, fsProv)] st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | "newInstance",
            "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lokio/FileSystem;)Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;",
            fs :: disp :: recv :: rest =>
          match Jvm.runJvmRes fileSystemBaseHooks 25 OkioAsyncFileSystem_MetroFactory_Companion_newInstance_prog
              (initFileSystemJvmState [(0, recv), (1, disp), (2, fs)] st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | _ => .inr none
        | _, _, _ => fileSystemBaseHooks.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroFactory" =>
        match method, desc, st.stack with
        | "invoke", "()Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;", recv :: rest =>
          match st.jvmHeap.readField? recv "dispatchers", st.jvmHeap.readField? recv "fileSystem" with
          | some (.ext (.provider dispVal)), some (.ext (.provider fsVal)) =>
            let (addr, jh') := st.jvmHeap.allocFast (.instance clsOkioAsyncFileSystem
              [("dispatchers", .ext dispVal), ("fileSystem", .ext fsVal)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
          | _, _ => .inr none
        | _, _, _ => fileSystemBaseHooks.stepInvokeVirtual st cls method desc
      | _ => fileSystemBaseHooks.stepInvokeVirtual st cls method desc
  }

local instance : Jvm.HasDefaultIsZero bindingsDispatchHooks := ⟨rfl⟩

/-- Throw hook propagating `IllegalStateException("Never called")` from `bindsAsAsyncFileSystem`. -/
def metroContributionThrowHook : Jvm.JvmThrowHook FileSystemExt FileSystemHeap :=
  fun st instr =>
    match instr with
    | .invokespecial
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroContributionToDevzacsweersmetroappScopeocf15"
        "bindsAsAsyncFileSystem" _ =>
      match st.stack with
      | inst :: recv :: _ =>
        match Jvm.runJvmResWithHandlersFast fileSystemBaseHooks [] (fun _ _ => none) 25
            OkioAsyncFileSystem_MetroContributionToDevzacsweersmetroappScopeocf15_bindsAsAsyncFileSystem_prog 0
            OkioAsyncFileSystem_MetroContributionToDevzacsweersmetroappScopeocf15_bindsAsAsyncFileSystem_prog
            (initFileSystemJvmState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
        | some (.thrown ex, subEnd) => some (ex, subEnd.jvmHeap, subEnd.heap)
        | _ => none
      | _ => none
    | .invokestatic
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroContributionToDevzacsweersmetroappScopeocf15"
        "access$bindsAsAsyncFileSystem$jd" _ =>
      match st.stack with
      | inst :: recv :: _ =>
        match Jvm.runJvmResWithHandlersFast fileSystemBaseHooks [] (fun _ _ => none) 25
            OkioAsyncFileSystem_MetroContributionToDevzacsweersmetroappScopeocf15_bindsAsAsyncFileSystem_prog 0
            OkioAsyncFileSystem_MetroContributionToDevzacsweersmetroappScopeocf15_bindsAsAsyncFileSystem_prog
            (initFileSystemJvmState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
        | some (.thrown ex, subEnd) => some (ex, subEnd.jvmHeap, subEnd.heap)
        | _ => none
      | _ => none
    | _ => none

/-! ### `AsyncFileSystem` Default-Argument Bridges (9 methods) -/

theorem asyncFileSystem_listRecursively_default_equiv (dir : String) (provided : Bool) (contId : Nat)
    (hp : FileSystemHeap) :
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 30 AsyncFileSystem_listRecursively_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath dir)), (2, .i32 (if provided then 1 else 0)),
           (3, .ext (.continuation contId)), (4, .i32 2), (5, .null)] hp {}) =
        some (.ext (.okioPathSeq dir false), endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.listRecursively dir false]) ∧
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 30 AsyncFileSystem_listRecursively_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath dir)), (2, .i32 (if provided then 1 else 0)),
           (3, .ext (.continuation contId)), (4, .i32 0), (5, .null)] hp {}) =
        some (.ext (.okioPathSeq dir provided), endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.listRecursively dir provided]) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers fileSystemBaseHooks [] (fun _ _ => none) 30
        AsyncFileSystem_listRecursively_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath dir)), (2, .i32 0),
           (3, .ext (.continuation contId)), (4, .i32 0), (5, .ext (.anyRef 1))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" =
        some (.str "Super calls with default arguments not supported in this target, function: listRecursively")) := by
  refine ⟨?_, ?_, ?_⟩
  · cases provided <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases provided <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

theorem asyncFileSystem_openReadWrite_default_equiv (file : String) (mc me : Bool) (contId : Nat)
    (hp : FileSystemHeap) :
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 40 AsyncFileSystem_openReadWrite_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath file)),
           (2, .i32 (if mc then 1 else 0)), (3, .i32 (if me then 1 else 0)),
           (4, .ext (.continuation contId)), (5, .i32 0), (6, .null)] hp {}) =
        some (.ext (.okioFileHandle file true mc me), endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.openReadWrite file mc me]) ∧
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 40 AsyncFileSystem_openReadWrite_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath file)),
           (2, .i32 (if mc then 1 else 0)), (3, .i32 (if me then 1 else 0)),
           (4, .ext (.continuation contId)), (5, .i32 2), (6, .null)] hp {}) =
        some (.ext (.okioFileHandle file true false me), endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.openReadWrite file false me]) ∧
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 40 AsyncFileSystem_openReadWrite_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath file)),
           (2, .i32 (if mc then 1 else 0)), (3, .i32 (if me then 1 else 0)),
           (4, .ext (.continuation contId)), (5, .i32 4), (6, .null)] hp {}) =
        some (.ext (.okioFileHandle file true mc false), endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.openReadWrite file mc false]) ∧
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 40 AsyncFileSystem_openReadWrite_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath file)),
           (2, .i32 (if mc then 1 else 0)), (3, .i32 (if me then 1 else 0)),
           (4, .ext (.continuation contId)), (5, .i32 6), (6, .null)] hp {}) =
        some (.ext (.okioFileHandle file true false false), endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.openReadWrite file false false]) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers fileSystemBaseHooks [] (fun _ _ => none) 30
        AsyncFileSystem_openReadWrite_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath file)), (2, .i32 0), (3, .i32 0),
           (4, .ext (.continuation contId)), (5, .i32 0), (6, .ext (.anyRef 1))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" =
        some (.str "Super calls with default arguments not supported in this target, function: openReadWrite")) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases mc <;> cases me <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases mc <;> cases me <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases mc <;> cases me <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases mc <;> cases me <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

theorem asyncFileSystem_sink_default_equiv (file : String) (provided : Bool) (contId : Nat)
    (hp : FileSystemHeap) :
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 30 AsyncFileSystem_sink_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath file)), (2, .i32 (if provided then 1 else 0)),
           (3, .ext (.continuation contId)), (4, .i32 2), (5, .null)] hp {}) =
        some (.ext (.okioSink file false false), endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.sink file false]) ∧
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 30 AsyncFileSystem_sink_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath file)), (2, .i32 (if provided then 1 else 0)),
           (3, .ext (.continuation contId)), (4, .i32 0), (5, .null)] hp {}) =
        some (.ext (.okioSink file provided false), endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.sink file provided]) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers fileSystemBaseHooks [] (fun _ _ => none) 30
        AsyncFileSystem_sink_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath file)), (2, .i32 0),
           (3, .ext (.continuation contId)), (4, .i32 0), (5, .ext (.anyRef 1))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" =
        some (.str "Super calls with default arguments not supported in this target, function: sink")) := by
  refine ⟨?_, ?_, ?_⟩
  · cases provided <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases provided <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

theorem asyncFileSystem_write_default_equiv (file : String) (provided : Bool) (aid contId : Nat)
    (hp : FileSystemHeap) :
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 30 AsyncFileSystem_write_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath file)), (2, .i32 (if provided then 1 else 0)),
           (3, .ext (.writerAction aid)), (4, .ext (.continuation contId)), (5, .i32 2), (6, .null)] hp {}) =
        some (.ext (.actionResult aid file), endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.write file false aid]) ∧
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 30 AsyncFileSystem_write_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath file)), (2, .i32 (if provided then 1 else 0)),
           (3, .ext (.writerAction aid)), (4, .ext (.continuation contId)), (5, .i32 0), (6, .null)] hp {}) =
        some (.ext (.actionResult aid file), endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.write file provided aid]) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers fileSystemBaseHooks [] (fun _ _ => none) 30
        AsyncFileSystem_write_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath file)), (2, .i32 0),
           (3, .ext (.writerAction aid)), (4, .ext (.continuation contId)), (5, .i32 0), (6, .ext (.anyRef 1))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" =
        some (.str "Super calls with default arguments not supported in this target, function: write")) := by
  refine ⟨?_, ?_, ?_⟩
  · cases provided <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases provided <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

theorem asyncFileSystem_appendingSink_default_equiv (file : String) (provided : Bool) (contId : Nat)
    (hp : FileSystemHeap) :
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 30 AsyncFileSystem_appendingSink_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath file)), (2, .i32 (if provided then 1 else 0)),
           (3, .ext (.continuation contId)), (4, .i32 2), (5, .null)] hp {}) =
        some (.ext (.okioSink file false true), endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.appendingSink file false]) ∧
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 30 AsyncFileSystem_appendingSink_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath file)), (2, .i32 (if provided then 1 else 0)),
           (3, .ext (.continuation contId)), (4, .i32 0), (5, .null)] hp {}) =
        some (.ext (.okioSink file false true), endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.appendingSink file provided]) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers fileSystemBaseHooks [] (fun _ _ => none) 30
        AsyncFileSystem_appendingSink_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath file)), (2, .i32 0),
           (3, .ext (.continuation contId)), (4, .i32 0), (5, .ext (.anyRef 1))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" =
        some (.str "Super calls with default arguments not supported in this target, function: appendingSink")) := by
  refine ⟨?_, ?_, ?_⟩
  · cases provided <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases provided <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

theorem asyncFileSystem_createDirectory_default_equiv (dir : String) (provided : Bool) (contId : Nat)
    (hp : FileSystemHeap) :
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 30 AsyncFileSystem_createDirectory_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath dir)), (2, .i32 (if provided then 1 else 0)),
           (3, .ext (.continuation contId)), (4, .i32 2), (5, .null)] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.createDirectory dir false]) ∧
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 30 AsyncFileSystem_createDirectory_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath dir)), (2, .i32 (if provided then 1 else 0)),
           (3, .ext (.continuation contId)), (4, .i32 0), (5, .null)] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.createDirectory dir provided]) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers fileSystemBaseHooks [] (fun _ _ => none) 30
        AsyncFileSystem_createDirectory_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath dir)), (2, .i32 0),
           (3, .ext (.continuation contId)), (4, .i32 0), (5, .ext (.anyRef 1))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" =
        some (.str "Super calls with default arguments not supported in this target, function: createDirectory")) := by
  refine ⟨?_, ?_, ?_⟩
  · cases provided <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases provided <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

theorem asyncFileSystem_createDirectories_default_equiv (dir : String) (provided : Bool) (contId : Nat)
    (hp : FileSystemHeap) :
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 30 AsyncFileSystem_createDirectories_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath dir)), (2, .i32 (if provided then 1 else 0)),
           (3, .ext (.continuation contId)), (4, .i32 2), (5, .null)] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.createDirectories dir false]) ∧
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 30 AsyncFileSystem_createDirectories_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath dir)), (2, .i32 (if provided then 1 else 0)),
           (3, .ext (.continuation contId)), (4, .i32 0), (5, .null)] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.createDirectories dir provided]) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers fileSystemBaseHooks [] (fun _ _ => none) 30
        AsyncFileSystem_createDirectories_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath dir)), (2, .i32 0),
           (3, .ext (.continuation contId)), (4, .i32 0), (5, .ext (.anyRef 1))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" =
        some (.str "Super calls with default arguments not supported in this target, function: createDirectories")) := by
  refine ⟨?_, ?_, ?_⟩
  · cases provided <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases provided <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

theorem asyncFileSystem_delete_default_equiv (path : String) (provided : Bool) (contId : Nat)
    (hp : FileSystemHeap) :
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 30 AsyncFileSystem_delete_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath path)), (2, .i32 (if provided then 1 else 0)),
           (3, .ext (.continuation contId)), (4, .i32 2), (5, .null)] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.delete path false]) ∧
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 30 AsyncFileSystem_delete_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath path)), (2, .i32 (if provided then 1 else 0)),
           (3, .ext (.continuation contId)), (4, .i32 0), (5, .null)] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.delete path provided]) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers fileSystemBaseHooks [] (fun _ _ => none) 30
        AsyncFileSystem_delete_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath path)), (2, .i32 0),
           (3, .ext (.continuation contId)), (4, .i32 0), (5, .ext (.anyRef 1))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" =
        some (.str "Super calls with default arguments not supported in this target, function: delete")) := by
  refine ⟨?_, ?_, ?_⟩
  · cases provided <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases provided <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

theorem asyncFileSystem_deleteRecursively_default_equiv (path : String) (provided : Bool) (contId : Nat)
    (hp : FileSystemHeap) :
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 30 AsyncFileSystem_deleteRecursively_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath path)), (2, .i32 (if provided then 1 else 0)),
           (3, .ext (.continuation contId)), (4, .i32 2), (5, .null)] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.deleteRecursively path false]) ∧
    (∃ endSt,
      Jvm.runJvmRes fileSystemBaseHooks 30 AsyncFileSystem_deleteRecursively_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath path)), (2, .i32 (if provided then 1 else 0)),
           (3, .ext (.continuation contId)), (4, .i32 0), (5, .null)] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.asyncFsCalls = hp.asyncFsCalls ++ [.deleteRecursively path provided]) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers fileSystemBaseHooks [] (fun _ _ => none) 30
        AsyncFileSystem_deleteRecursively_default_prog
        (initFileSystemJvmState
          [(0, .ext (.anyRef 0)), (1, .ext (.okioPath path)), (2, .i32 0),
           (3, .ext (.continuation contId)), (4, .i32 0), (5, .ext (.anyRef 1))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" =
        some (.str "Super calls with default arguments not supported in this target, function: deleteRecursively")) := by
  refine ⟨?_, ?_, ?_⟩
  · cases provided <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · cases provided <;> (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl

/-! ### `AsyncFileSystem$DefaultImpls` Forwarding Bridges (9 methods) -/

theorem asyncFileSystem_defaultImpls_all_forward (p : String) (aid contId : Nat) (hp : FileSystemHeap) :
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 20 AsyncFileSystem_DefaultImpls_listRecursively_default_prog
      (initFileSystemJvmState [(0, .ext (.anyRef 0)), (1, .ext (.okioPath p)), (2, .i32 1),
        (3, .ext (.continuation contId)), (4, .i32 2), (5, .null)] hp {}) =
      some (.ext (.okioPathSeq p false), e) ∧
      e.heap.asyncFsCalls = hp.asyncFsCalls ++ [.listRecursively p false]) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 20 AsyncFileSystem_DefaultImpls_openReadWrite_default_prog
      (initFileSystemJvmState [(0, .ext (.anyRef 0)), (1, .ext (.okioPath p)), (2, .i32 1), (3, .i32 1),
        (4, .ext (.continuation contId)), (5, .i32 6), (6, .null)] hp {}) =
      some (.ext (.okioFileHandle p true false false), e) ∧
      e.heap.asyncFsCalls = hp.asyncFsCalls ++ [.openReadWrite p false false]) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 20 AsyncFileSystem_DefaultImpls_sink_default_prog
      (initFileSystemJvmState [(0, .ext (.anyRef 0)), (1, .ext (.okioPath p)), (2, .i32 1),
        (3, .ext (.continuation contId)), (4, .i32 2), (5, .null)] hp {}) =
      some (.ext (.okioSink p false false), e) ∧
      e.heap.asyncFsCalls = hp.asyncFsCalls ++ [.sink p false]) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 20 AsyncFileSystem_DefaultImpls_write_default_prog
      (initFileSystemJvmState [(0, .ext (.anyRef 0)), (1, .ext (.okioPath p)), (2, .i32 1),
        (3, .ext (.writerAction aid)), (4, .ext (.continuation contId)), (5, .i32 2), (6, .null)] hp {}) =
      some (.ext (.actionResult aid p), e) ∧
      e.heap.asyncFsCalls = hp.asyncFsCalls ++ [.write p false aid]) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 20 AsyncFileSystem_DefaultImpls_appendingSink_default_prog
      (initFileSystemJvmState [(0, .ext (.anyRef 0)), (1, .ext (.okioPath p)), (2, .i32 1),
        (3, .ext (.continuation contId)), (4, .i32 2), (5, .null)] hp {}) =
      some (.ext (.okioSink p false true), e) ∧
      e.heap.asyncFsCalls = hp.asyncFsCalls ++ [.appendingSink p false]) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 20 AsyncFileSystem_DefaultImpls_createDirectory_default_prog
      (initFileSystemJvmState [(0, .ext (.anyRef 0)), (1, .ext (.okioPath p)), (2, .i32 1),
        (3, .ext (.continuation contId)), (4, .i32 2), (5, .null)] hp {}) =
      some (.ext .unit, e) ∧
      e.heap.asyncFsCalls = hp.asyncFsCalls ++ [.createDirectory p false]) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 20 AsyncFileSystem_DefaultImpls_createDirectories_default_prog
      (initFileSystemJvmState [(0, .ext (.anyRef 0)), (1, .ext (.okioPath p)), (2, .i32 1),
        (3, .ext (.continuation contId)), (4, .i32 2), (5, .null)] hp {}) =
      some (.ext .unit, e) ∧
      e.heap.asyncFsCalls = hp.asyncFsCalls ++ [.createDirectories p false]) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 20 AsyncFileSystem_DefaultImpls_delete_default_prog
      (initFileSystemJvmState [(0, .ext (.anyRef 0)), (1, .ext (.okioPath p)), (2, .i32 1),
        (3, .ext (.continuation contId)), (4, .i32 2), (5, .null)] hp {}) =
      some (.ext .unit, e) ∧
      e.heap.asyncFsCalls = hp.asyncFsCalls ++ [.delete p false]) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 20 AsyncFileSystem_DefaultImpls_deleteRecursively_default_prog
      (initFileSystemJvmState [(0, .ext (.anyRef 0)), (1, .ext (.okioPath p)), (2, .i32 1),
        (3, .ext (.continuation contId)), (4, .i32 2), (5, .null)] hp {}) =
      some (.ext .unit, e) ∧
      e.heap.asyncFsCalls = hp.asyncFsCalls ++ [.deleteRecursively p false]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl)

/-! ### `FileSystemBindings` & `ProvidesFileSystemMetroFactory` (10 methods) -/

theorem fileSystemBindings_and_factory_equiv (hp : FileSystemHeap) :
    let jh0 := (({} : Jvm.JvmHeap FileSystemExt).allocFast (.instance clsFileSystemBindingsCompanion [])).2
    let jh1 := (jh0.allocFast (.instance clsProvidesFileSystemFactory [])).2
    let jhStat :=
      (jh1.setStatic clsFileSystemBindingsCompanion "$$INSTANCE" (.heapRef 0)).setStatic
        clsProvidesFileSystemFactory "INSTANCE" (.heapRef 1)
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10 FileSystemBindings_Companion_init_prog
      (initFileSystemJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10 FileSystemBindings_Companion_clinit_prog
      (initFileSystemJvmState [] hp {}) = some (.unit, e) ∧
      e.jvmHeap.getStatic? clsFileSystemBindingsCompanion "$$INSTANCE" = some (.heapRef 0)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10 FileSystemBindings_clinit_prog
      (initFileSystemJvmState [] hp jhStat) = some (.unit, e) ∧
      e.jvmHeap.getStatic? clsFileSystemBindings "Companion" = some (.heapRef 0)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10
      FileSystemBindings_Companion_providesFileSystem_ComposeLife_filesystem_prog
      (initFileSystemJvmState [(0, .heapRef 0)] hp jh0) = some (.ext (.okioFileSystem 0), e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10
      FileSystemBindings_Companion_ProvidesFileSystemMetroFactory_init_prog
      (initFileSystemJvmState [(0, .heapRef 1)] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10
      FileSystemBindings_Companion_ProvidesFileSystemMetroFactory_clinit_prog
      (initFileSystemJvmState [] hp {}) = some (.unit, e) ∧
      e.jvmHeap.getStatic? clsProvidesFileSystemFactory "INSTANCE" = some (.heapRef 0)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10
      FileSystemBindings_Companion_ProvidesFileSystemMetroFactory_create_prog
      (initFileSystemJvmState [] hp jhStat) = some (.heapRef 1, e)) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 15
      FileSystemBindings_Companion_ProvidesFileSystemMetroFactory_providesFileSystem_prog
      (initFileSystemJvmState [] hp jhStat) = some (.ext (.okioFileSystem 0), e)) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 15
      FileSystemBindings_Companion_ProvidesFileSystemMetroFactory_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1)] hp jhStat) = some (.ext (.okioFileSystem 0), e)) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 15
      FileSystemBindings_Companion_ProvidesFileSystemMetroFactory_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1)] hp jhStat) = some (.ext (.okioFileSystem 0), e)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step

/-! ### `PersistedDataPathBindings` & `ProvidesPersistedDataPathMetroFactory` (10 methods) -/

theorem persistedDataPathBindings_and_factory_equiv (hp : FileSystemHeap) :
    let jh0 := (({} : Jvm.JvmHeap FileSystemExt).allocFast (.instance clsPersistedDataPathBindingsCompanion [])).2
    let jh1 := (jh0.allocFast (.instance clsProvidesPersistedDataPathFactory [])).2
    let jhStat :=
      (jh1.setStatic clsPersistedDataPathBindingsCompanion "$$INSTANCE" (.heapRef 0)).setStatic
        clsProvidesPersistedDataPathFactory "INSTANCE" (.heapRef 1)
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10 PersistedDataPathBindings_Companion_init_prog
      (initFileSystemJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10 PersistedDataPathBindings_Companion_clinit_prog
      (initFileSystemJvmState [] hp {}) = some (.unit, e) ∧
      e.jvmHeap.getStatic? clsPersistedDataPathBindingsCompanion "$$INSTANCE" = some (.heapRef 0)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10 PersistedDataPathBindings_clinit_prog
      (initFileSystemJvmState [] hp jhStat) = some (.unit, e) ∧
      e.jvmHeap.getStatic? clsPersistedDataPathBindings "Companion" = some (.heapRef 0)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10
      PersistedDataPathBindings_Companion_providesPersistedDataPath_ComposeLife_filesystem_prog
      (initFileSystemJvmState [(0, .heapRef 0)] hp jh0) = some (.ext (.okioPath "/tmp"), e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10
      PersistedDataPathBindings_Companion_ProvidesPersistedDataPathMetroFactory_init_prog
      (initFileSystemJvmState [(0, .heapRef 1)] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10
      PersistedDataPathBindings_Companion_ProvidesPersistedDataPathMetroFactory_clinit_prog
      (initFileSystemJvmState [] hp {}) = some (.unit, e) ∧
      e.jvmHeap.getStatic? clsProvidesPersistedDataPathFactory "INSTANCE" = some (.heapRef 0)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10
      PersistedDataPathBindings_Companion_ProvidesPersistedDataPathMetroFactory_create_prog
      (initFileSystemJvmState [] hp jhStat) = some (.heapRef 1, e)) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 15
      PersistedDataPathBindings_Companion_ProvidesPersistedDataPathMetroFactory_providesPersistedDataPath_prog
      (initFileSystemJvmState [] hp jhStat) = some (.ext (.okioPath "/tmp"), e)) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 15
      PersistedDataPathBindings_Companion_ProvidesPersistedDataPathMetroFactory_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1)] hp jhStat) = some (.ext (.okioPath "/tmp"), e)) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 15
      PersistedDataPathBindings_Companion_ProvidesPersistedDataPathMetroFactory_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1)] hp jhStat) = some (.ext (.okioPath "/tmp"), e)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step

/-! ### `OkioAsyncFileSystem$MetroFactory` & `$Companion` (11 methods) -/

theorem okioAsyncFileSystem_metroFactory_equiv (ioCtxId fsId : Nat) (hp : FileSystemHeap) :
    let dispVal : FileSystemExt := .dispatchers ioCtxId
    let fsVal : FileSystemExt := .okioFileSystem fsId
    let dispProv : FileSystemVal := .ext (.provider dispVal)
    let fsProv : FileSystemVal := .ext (.provider fsVal)
    let jh0 := (({} : Jvm.JvmHeap FileSystemExt).allocFast (.instance clsOkioMetroFactoryCompanion [])).2
    let jh1 := (jh0.allocFast (.instance clsOkioMetroFactory
      [("dispatchers", dispProv), ("fileSystem", fsProv)])).2
    let jhStat := jh1.setStatic clsOkioMetroFactory "Companion" (.heapRef 0)
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10 OkioAsyncFileSystem_MetroFactory_Companion_init_prog
      (initFileSystemJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 10 OkioAsyncFileSystem_MetroFactory_Companion_init_1_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 15 OkioAsyncFileSystem_MetroFactory_clinit_prog
      (initFileSystemJvmState [] hp {}) = some (.unit, e) ∧
      e.jvmHeap.getStatic? clsOkioMetroFactory "Companion" = some (.heapRef 0)) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 15 OkioAsyncFileSystem_MetroFactory_init_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, dispProv), (2, fsProv)] hp jh1) = some (.unit, e) ∧
      e.jvmHeap.readField? (.heapRef 1) "dispatchers" = some dispProv ∧
      e.jvmHeap.readField? (.heapRef 1) "fileSystem" = some fsProv) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 15 OkioAsyncFileSystem_MetroFactory_init_1_prog
      (initFileSystemJvmState [(0, .heapRef 1), (1, dispProv), (2, fsProv), (3, .null)] hp jh1) = some (.unit, e) ∧
      e.jvmHeap.readField? (.heapRef 1) "dispatchers" = some dispProv ∧
      e.jvmHeap.readField? (.heapRef 1) "fileSystem" = some fsProv) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_MetroFactory_Companion_create_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, dispProv), (2, fsProv)] hp jh0) = some (.heapRef 1, e) ∧
      e.jvmHeap.readField? (.heapRef 1) "dispatchers" = some dispProv ∧
      e.jvmHeap.readField? (.heapRef 1) "fileSystem" = some fsProv) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 25 OkioAsyncFileSystem_MetroFactory_create_prog
      (initFileSystemJvmState [(0, dispProv), (1, fsProv)] hp jhStat) = some (.heapRef 2, e) ∧
      e.jvmHeap.readField? (.heapRef 2) "dispatchers" = some dispProv ∧
      e.jvmHeap.readField? (.heapRef 2) "fileSystem" = some fsProv) ∧
    (∃ e, Jvm.runJvmRes fileSystemBaseHooks 20 OkioAsyncFileSystem_MetroFactory_Companion_newInstance_prog
      (initFileSystemJvmState [(0, .heapRef 0), (1, .ext dispVal), (2, .ext fsVal)] hp jh0) = some (.heapRef 1, e) ∧
      e.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext dispVal) ∧
      e.jvmHeap.readField? (.heapRef 1) "fileSystem" = some (.ext fsVal)) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 25 OkioAsyncFileSystem_MetroFactory_newInstance_prog
      (initFileSystemJvmState [(0, .ext dispVal), (1, .ext fsVal)] hp jhStat) = some (.heapRef 2, e) ∧
      e.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext dispVal) ∧
      e.jvmHeap.readField? (.heapRef 2) "fileSystem" = some (.ext fsVal)) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 30 OkioAsyncFileSystem_MetroFactory_invoke_prog
      (initFileSystemJvmState [(0, .heapRef 1)] hp jhStat) = some (.heapRef 2, e) ∧
      e.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext dispVal) ∧
      e.jvmHeap.readField? (.heapRef 2) "fileSystem" = some (.ext fsVal)) ∧
    (∃ e, Jvm.runJvmRes bindingsDispatchHooks 30 OkioAsyncFileSystem_MetroFactory_invoke_1_prog
      (initFileSystemJvmState [(0, .heapRef 1)] hp jhStat) = some (.heapRef 2, e) ∧
      e.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext dispVal) ∧
      e.jvmHeap.readField? (.heapRef 2) "fileSystem" = some (.ext fsVal)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩

/-! ### Metro Contribution & AppScope Hint Stubs (6 methods) -/

theorem metroContribution_and_hints_throw_neverCalled (tag : Nat) (hp : FileSystemHeap) :
    (∃ e, Jvm.runJvmResWithHandlers fileSystemBaseHooks [] (fun _ _ => none) 20
      OkioAsyncFileSystem_MetroContributionToDevzacsweersmetroappScopeocf15_bindsAsAsyncFileSystem_prog
      (initFileSystemJvmState [(0, .ext (.anyRef tag)), (1, .ext (.anyRef tag))] hp {}) =
      some (.thrown (.heapRef 0), e) ∧
      e.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called")) ∧
    (∃ e, Jvm.runJvmResWithHandlers fileSystemBaseHooks [] metroContributionThrowHook 20
      OkioAsyncFileSystem_MetroContributionToDevzacsweersmetroappScopeocf15_access_bindsAsAsyncFileSystem_jd_prog
      (initFileSystemJvmState [(0, .ext (.anyRef tag)), (1, .ext (.anyRef tag))] hp {}) =
      some (.thrown (.heapRef 0), e) ∧
      e.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called")) ∧
    (∃ e, Jvm.runJvmResWithHandlers fileSystemBaseHooks [] metroContributionThrowHook 20
      OkioAsyncFileSystem_MetroContributionToDevzacsweersmetroappScopeocf15_DefaultImpls_bindsAsAsyncFileSystem_prog
      (initFileSystemJvmState [(0, .ext (.anyRef tag)), (1, .ext (.anyRef tag))] hp {}) =
      some (.thrown (.heapRef 0), e) ∧
      e.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called")) ∧
    (∃ e, Jvm.runJvmResWithHandlers fileSystemBaseHooks [] (fun _ _ => none) 20
      ComAlexvanyoComposelifeFilesystemDiFileSystemBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
      (initFileSystemJvmState [(0, .ext (.anyRef tag))] hp {}) =
      some (.thrown (.heapRef 0), e) ∧
      e.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called")) ∧
    (∃ e, Jvm.runJvmResWithHandlers fileSystemBaseHooks [] (fun _ _ => none) 20
      ComAlexvanyoComposelifeFilesystemDiPersistedDataPathBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
      (initFileSystemJvmState [(0, .ext (.anyRef tag))] hp {}) =
      some (.thrown (.heapRef 0), e) ∧
      e.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called")) ∧
    (∃ e, Jvm.runJvmResWithHandlers fileSystemBaseHooks [] (fun _ _ => none) 20
      ComAlexvanyoComposelifeFilesystemOkioAsyncFileSystemDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
      (initFileSystemJvmState [(0, .ext (.anyRef tag))] hp {}) =
      some (.thrown (.heapRef 0), e) ∧
      e.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called")) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl
  · jvm_prove
  · jvm_prove
  · jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl
  · jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl
  · jvm_to_fast <;> first | (dsimp only [initFileSystemJvmState, Jvm.initJvmState]; jvm_auto_step) | rfl

/-- Forwarding hooks for Metro `@Binds` bridge stubs (`access$bindsAsAsyncFileSystem$jd` and
`DefaultImpls.bindsAsAsyncFileSystem`): models the interface binding returning the `OkioAsyncFileSystem`
instance as `AsyncFileSystem`. -/
def metroBindsForwardHooks : Jvm.JvmHooks FileSystemExt FileSystemHeap :=
  { fileSystemBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroContributionToDevzacsweersmetroappScopeocf15" =>
        match method, desc, st.stack with
        | "bindsAsAsyncFileSystem",
            "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;)Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;",
            inst :: _recv :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := inst :: rest })
        | _, _, _ => fileSystemBaseHooks.stepInvokeSpecial st cls method desc
      | _ => fileSystemBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroContributionToDevzacsweersmetroappScopeocf15" =>
        match method, desc, st.stack with
        | "access$bindsAsAsyncFileSystem$jd",
            "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroContributionToDevzacsweersmetroappScopeocf15;Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;)Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;",
            inst :: recv :: rest =>
          match Jvm.runJvmResFast
              { fileSystemBaseHooks with
                stepInvokeSpecial := fun s c m d =>
                  match c with
                  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroContributionToDevzacsweersmetroappScopeocf15" =>
                    match m, d, s.stack with
                    | "bindsAsAsyncFileSystem",
                        "(Lcom/alexvanyo/composelife/filesystem/OkioAsyncFileSystem;)Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;",
                        i :: _r :: rs =>
                      .inl (some { s with pc := s.pc + 1, stack := i :: rs })
                    | _, _, _ => fileSystemBaseHooks.stepInvokeSpecial s c m d
                  | _ => fileSystemBaseHooks.stepInvokeSpecial s c m d }
              10
              OkioAsyncFileSystem_MetroContributionToDevzacsweersmetroappScopeocf15_access_bindsAsAsyncFileSystem_jd_prog
              0
              OkioAsyncFileSystem_MetroContributionToDevzacsweersmetroappScopeocf15_access_bindsAsAsyncFileSystem_jd_prog
              (initFileSystemJvmState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
          | some (v, subEnd) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := subEnd.heap, jvmHeap := subEnd.jvmHeap })
          | none => .inr none
        | _, _, _ => fileSystemBaseHooks.stepInvokeStatic st cls method desc
      | _ => fileSystemBaseHooks.stepInvokeStatic st cls method desc
  }

local instance : Jvm.HasDefaultIsZero metroBindsForwardHooks := ⟨rfl⟩

/-- Verifies that `access$bindsAsAsyncFileSystem$jd` and `DefaultImpls.bindsAsAsyncFileSystem`
forward the non-null `OkioAsyncFileSystem` instance through to `bindsAsAsyncFileSystem`. -/
theorem metroContribution_bridges_forward_instance (tag : Nat) (hp : FileSystemHeap) :
    (∃ e, Jvm.runJvmRes metroBindsForwardHooks 15
      OkioAsyncFileSystem_MetroContributionToDevzacsweersmetroappScopeocf15_access_bindsAsAsyncFileSystem_jd_prog
      (initFileSystemJvmState [(0, .ext (.anyRef tag)), (1, .ext (.anyRef (tag + 1)))] hp {}) =
      some (.ext (.anyRef (tag + 1)), e)) ∧
    (∃ e, Jvm.runJvmRes metroBindsForwardHooks 20
      OkioAsyncFileSystem_MetroContributionToDevzacsweersmetroappScopeocf15_DefaultImpls_bindsAsAsyncFileSystem_prog
      (initFileSystemJvmState [(0, .ext (.anyRef tag)), (1, .ext (.anyRef (tag + 1)))] hp {}) =
      some (.ext (.anyRef (tag + 1)), e)) := by
  refine ⟨?_, ?_⟩ <;> jvm_prove

end FileSystem.KotlinJvmVerification

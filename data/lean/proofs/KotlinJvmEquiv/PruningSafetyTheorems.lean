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
import ComposeLife.Data.Contract
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.ModelsAndBindings
import proofs.KotlinJvmEquiv.CellStateRepositoryEquiv

namespace Data.KotlinJvmVerification
open Data.JvmVerification
open Data.KotlinJvmBytecode

set_option maxRecDepth 20000

/-!
# Autosave & Pruning Safety Verification for `CellStateRepositoryImpl`

This module proves end-to-end database + filesystem safety theorems directly over the **real lifted
JVM bytecode** of `com.alexvanyo.composelife.data.CellStateRepositoryImpl` (`autosaveCellState`,
`pruneUnusedAutosavedCellStates`, public `pruneUnusedCellStates`, `getAutosavedCellState`, and the
lifted `catch (exception: Exception)` exception-table handler).

## Scope, Modeling Fidelity, and Trust Boundaries
- **Sequential / single-threaded model**: All theorems hold for arbitrary sequential interleavings
  of repository operations. Concurrent interleaved execution across multiple threads or coroutines
  (including TOCTOU races between `getAutosavedCellStates`, `listOrNull`, `metadata`, and `delete`)
  is outside the single-threaded JVM operational semantics.
- **Cross-module `:database` SQLite coupling**: `CellStateQueriesWrapper` hooks in
  `data/lean/JvmSemantics.lean` model the SQLite queries defined in
  `database/src/commonMain/sqldelight/com/alexvanyo/composelife/database/CellState.sq` and
  `CellStateQueriesWrapper.kt` (`ORDER BY id DESC LIMIT 1`, primary-key uniqueness, `INSERT` on
  `id = null`, and in-place `UPDATE ... WHERE id = :id` touching 0 rows when the ID is absent).
  Keeping those hooks aligned with `CellState.sq` is an explicit cross-module trust boundary.
- **Filesystem, time, and fault semantics**: `writeFileLines` / `sink$default` / `parentOf` derive
  directory and filename segments via `splitLastSlash` (so newly autosaved files live in
  `"/data/AutosavedCellStates"` and are genuinely visited by `listOrNull` during pruning).
  `Instant.minus` and `Duration.compareTo` use signed 64-bit two's-complement millisecond
  arithmetic (`i64Slt`), retaining future-dated files under clock skew. `IOException` deletion
  faults are verified under `Jvm.runJvmResWithHandlers` against the real lifted exception table.
-/

/-! ### Database + Filesystem Integrity Invariants for Autosave & Pruning Safety -/

def psBasePath : String := "/data"
def psAutosaveDir : String := "/data/AutosavedCellStates"

/-- Paths of all files currently present on disk in `DataHeap`. -/
def psExistingFiles (hp : DataHeap) : List String :=
  hp.files.map (·.path)

/-- Relative paths referenced by all autosaved database rows (`wasAutosaved = true`). -/
def psAutosavedRelPaths (db : List (Nat × DbCellStateRec)) : List String :=
  (db.filter (fun p => p.2.wasAutosaved)).filterMap (fun p => p.2.serializedCellStateFile)

/-- Most recent autosaved database row matching SQLite
`SELECT * FROM cellState WHERE wasAutosaved=1 ORDER BY id DESC LIMIT 1`. -/
def psMostRecentAutosaved (hp : DataHeap) : Option (Nat × DbCellStateRec) :=
  hp.mostRecentAutosaved?

/-- All pattern-collection database rows (`patternCollectionId != none`). -/
def psPatternCollectionRows (hp : DataHeap) : List (Nat × DbCellStateRec) :=
  hp.dbCellStates.filter (fun p => p.2.patternCollectionId.isSome)

/-- **No Dangling File Paths Invariant**: every retained database row referencing a file
(`serializedCellStateFile = some relPath`) has its resolved full path present in
`psExistingFiles hp`. -/
def NoDanglingFilePaths (hp : DataHeap) : Prop :=
  ∀ entry ∈ hp.dbCellStates, ∀ relPath,
    entry.2.serializedCellStateFile = some relPath →
    resolvePathStr psBasePath relPath ∈ psExistingFiles hp

/-- **No Orphan Autosave Files Invariant**: every file inside `AutosavedCellStates` strictly older
than `maxAge` under signed 64-bit duration comparison (`i64Slt maxAge (clockNowMs - lastModMs)`)
is referenced by an autosaved database row. Future-dated files (`lastModMs > clockNowMs` under
clock skew) have negative age and are legitimately retained rather than treated as orphans. -/
def NoOrphanAutosaveFiles (maxAge : UInt64) (hp : DataHeap) : Prop :=
  ∀ f ∈ hp.files,
    f.dir = psAutosaveDir →
    i64Slt maxAge (hp.clockNowMs - f.lastModMs?.getD hp.clockNowMs) = true →
    hp.relativeOf f.path psBasePath ∈ psAutosavedRelPaths hp.dbCellStates

/-- **Most Recent Autosave Retained Invariant**: the most recent autosaved database row is
unchanged, and if it is file-backed, its backing file record on disk is identically preserved. -/
def MostRecentAutosaveRetained (hpBefore hpAfter : DataHeap) : Prop :=
  psMostRecentAutosaved hpAfter = psMostRecentAutosaved hpBefore ∧
  ∀ rid row relPath,
    psMostRecentAutosaved hpBefore = some (rid, row) →
    row.serializedCellStateFile = some relPath →
    hpAfter.findFile? (resolvePathStr psBasePath relPath) =
      hpBefore.findFile? (resolvePathStr psBasePath relPath)

/-- **Pattern Collection Entries Retained Invariant**: every pattern-collection database row
(`patternCollectionId != none`) is retained intact, and every file-backed pattern-collection entry
has its backing file record on disk identically preserved. -/
def PatternCollectionEntriesRetained (hpBefore hpAfter : DataHeap) : Prop :=
  psPatternCollectionRows hpAfter = psPatternCollectionRows hpBefore ∧
  ∀ entry ∈ hpBefore.dbCellStates,
    entry.2.patternCollectionId ≠ none →
    entry ∈ hpAfter.dbCellStates ∧
    ∀ relPath, entry.2.serializedCellStateFile = some relPath →
      hpAfter.findFile? (resolvePathStr psBasePath relPath) =
        hpBefore.findFile? (resolvePathStr psBasePath relPath)

/-- Structural well-formedness of a `DataHeap` backing `CellStateRepositoryImpl` at
`persistedDataPath = "/data"`:
1. `lazyValues` resolves delegate `0` to `okioPath "/data"`.
2. Database row handles are pairwise distinct and bounded by `nextDbCellStateRef`.
3. SQLite primary keys (`DbCellStateRec.id`) are pairwise distinct and strictly bounded by
   `nextCellStateId` (enforcing `INTEGER PRIMARY KEY AUTOINCREMENT`).
4. File paths on disk are pairwise distinct and distinct from the directory path itself.
5. `relativeOf` is the left inverse of `resolvePathStr "/data"` on existing files.
6. Non-autosaved DB rows (including pattern-collection entries) resolve to paths outside
   `/data/AutosavedCellStates` (both syntactically via `parentPathStr` and on any existing file
   record). -/
structure PsHeapWellFormed (hp : DataHeap) : Prop where
  persistedPath : hp.lazyValues.find? (fun p => p.1 == 0) = some (0, .ext (.okioPath psBasePath))
  dbKeysUnique : (hp.dbCellStates.map Prod.fst).Nodup
  dbKeysBound : ∀ entry ∈ hp.dbCellStates, entry.1 < hp.nextDbCellStateRef
  dbIdsUnique : (hp.dbCellStates.map (fun p => p.2.id)).Nodup
  dbIdsBound : ∀ entry ∈ hp.dbCellStates, entry.2.id < hp.nextCellStateId
  filePathsUnique : (hp.files.map (·.path)).Nodup
  autosaveDirNotFile : ∀ f ∈ hp.files, f.path ≠ psAutosaveDir
  pathLinksConsistent :
    ∀ f ∈ hp.files, ∀ relPath,
      f.path = resolvePathStr psBasePath relPath →
      hp.relativeOf f.path psBasePath = relPath
  nonAutosavedOutsideAutosaveDir :
    ∀ entry ∈ hp.dbCellStates,
      entry.2.wasAutosaved = false →
      ∀ relPath, entry.2.serializedCellStateFile = some relPath →
      parentPathStr (resolvePathStr psBasePath relPath) ≠ some psAutosaveDir ∧
      ∀ f ∈ hp.files, f.path = resolvePathStr psBasePath relPath →
      f.dir ≠ psAutosaveDir

/-- Predicate identifying the exact files that `pruneUnusedAutosavedCellStates(maxAge)` deletes:
files in `AutosavedCellStates` that are unreferenced by any autosaved DB row and strictly older
than `maxAge` under signed 64-bit duration comparison (`i64Slt`). -/
def psShouldDeleteFile (hp : DataHeap) (maxAge : UInt64) (f : HeapFileRec) : Bool :=
  f.dir == psAutosaveDir &&
  !(psAutosavedRelPaths hp.dbCellStates).contains (hp.relativeOf f.path psBasePath) &&
  i64Slt maxAge (hp.clockNowMs - f.lastModMs?.getD hp.clockNowMs)

/-! ### Fuel-Parameterized 2-Level Repository Hooks (Matching `csRepoHooks`) -/

def psFileStepInvokeStatic (writeFuel readFuel : Nat) (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "kotlinx/coroutines/BuildersKt" =>
    match method, desc, st.stack with
    | "withContext",
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .heapRef fnAddr :: _ctx :: rest =>
      match st.jvmHeap.get? fnAddr with
      | some (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" _) =>
        match Jvm.runJvmResFast dataBaseHooks writeFuel
            CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog 0
            CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog
            (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | some (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" _) =>
        match Jvm.runJvmResFast dataBaseHooks readFuel
            CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog 0
            CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog
            (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _ => dataBaseHooks.stepInvokeStatic st cls method desc
    | _, _, _ => dataBaseHooks.stepInvokeStatic st cls method desc
  | _ => dataBaseHooks.stepInvokeStatic st cls method desc

def psFileHooks (writeFuel readFuel : Nat) : Jvm.JvmHooks DataExt DataHeap :=
  { dataBaseHooks with
    stepInvokeStatic := psFileStepInvokeStatic writeFuel readFuel }

def psMidStepInvokeStatic (writeFuel readFuel : Nat) (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt" =>
    match method, desc, st.stack with
    | "readCellStateFromFile",
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: fmt :: file :: ser :: disp :: fs :: rest =>
      match Jvm.runJvmResFast (psFileHooks writeFuel readFuel) 100
          CellStateRepositoryImplKt_readCellStateFromFile_prog 0
          CellStateRepositoryImplKt_readCellStateFromFile_prog
          (initDataJvmState [(0, fs), (1, disp), (2, ser), (3, file), (4, fmt), (5, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$readCellStateFromFile",
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: fmt :: file :: ser :: disp :: fs :: rest =>
      match Jvm.runJvmResFast (psFileHooks writeFuel readFuel) 100
          CellStateRepositoryImplKt_readCellStateFromFile_prog 0
          CellStateRepositoryImplKt_readCellStateFromFile_prog
          (initDataJvmState [(0, fs), (1, disp), (2, ser), (3, file), (4, fmt), (5, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "writeCellStateToFile",
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellState;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: fmt :: file :: cs :: ser :: disp :: fs :: rest =>
      match Jvm.runJvmResFast (psFileHooks writeFuel readFuel) 120
          CellStateRepositoryImplKt_writeCellStateToFile_prog 0
          CellStateRepositoryImplKt_writeCellStateToFile_prog
          (initDataJvmState [(0, fs), (1, disp), (2, ser), (3, cs), (4, file), (5, fmt), (6, cont)]
            st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$writeCellStateToFile",
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellState;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: fmt :: file :: cs :: ser :: disp :: fs :: rest =>
      match Jvm.runJvmResFast (psFileHooks writeFuel readFuel) 120
          CellStateRepositoryImplKt_writeCellStateToFile_prog 0
          CellStateRepositoryImplKt_writeCellStateToFile_prog
          (initDataJvmState [(0, fs), (1, disp), (2, ser), (3, cs), (4, file), (5, fmt), (6, cont)]
            st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => (psFileHooks writeFuel readFuel).stepInvokeStatic st cls method desc
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl" =>
    match method, desc, st.stack with
    | "access$saveSaveableCellState-Ut4daYg",
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lcom/alexvanyo/composelife/data/model/SaveableCellState;Ljava/lang/String;Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: file :: ext :: scs :: self :: rest =>
      match Jvm.runJvmResFast dataBaseHooks 80 CellStateRepositoryImpl_saveSaveableCellState_prog 0
          CellStateRepositoryImpl_saveSaveableCellState_prog
          (initDataJvmState [(0, self), (1, scs), (2, ext), (3, file), (4, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => (psFileHooks writeFuel readFuel).stepInvokeStatic st cls method desc
  | _ => (psFileHooks writeFuel readFuel).stepInvokeStatic st cls method desc

def psMidHooks (writeFuel readFuel : Nat) : Jvm.JvmHooks DataExt DataHeap :=
  { psFileHooks writeFuel readFuel with
    stepInvokeStatic := psMidStepInvokeStatic writeFuel readFuel }

def psRepoStepInvokeStatic (writeFuel readFuel autosaveFuel convFuel pruneFuel : Nat)
    (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "kotlinx/coroutines/BuildersKt" =>
    match method, desc, st.stack with
    | "withContext",
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .heapRef fnAddr :: _ctx :: rest =>
      match st.jvmHeap.get? fnAddr with
      | some (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" _) =>
        match Jvm.runJvmResFast (psMidHooks writeFuel readFuel) autosaveFuel
            CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog 0
            CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog
            (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | some (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" _) =>
        match Jvm.runJvmResFast (psMidHooks writeFuel readFuel) convFuel
            CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog 0
            CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog
            (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | some (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" _) =>
        let jh1 := st.jvmHeap.writeField fnAddr "L$0" (.ext (.coroutineScope 0))
        match Jvm.runJvmResFast (psMidHooks writeFuel readFuel) pruneFuel
            CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 0
            CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
            (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] st.heap jh1) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _ => (psMidHooks writeFuel readFuel).stepInvokeStatic st cls method desc
    | _, _, _ => (psMidHooks writeFuel readFuel).stepInvokeStatic st cls method desc
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl" =>
    match method, desc, st.stack with
    | "pruneUnusedAutosavedCellStates-VtjQ1oo$default",
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;JLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
        marker :: mask :: cont :: maxAge :: self :: rest =>
      let hDef : Jvm.JvmHooks DataExt DataHeap :=
        { psMidHooks writeFuel readFuel with
          stepInvokeSpecial := fun st' c m d =>
            match c with
            | "com/alexvanyo/composelife/data/CellStateRepositoryImpl" =>
              match m, d, st'.stack with
              | "pruneUnusedAutosavedCellStates-VtjQ1oo",
                  "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
                  c0 :: ma0 :: s0 :: r0 =>
                let hPrune : Jvm.JvmHooks DataExt DataHeap :=
                  { psMidHooks writeFuel readFuel with
                    stepInvokeStatic := fun st2 c2 m2 d2 =>
                      match c2 with
                      | "kotlinx/coroutines/BuildersKt" =>
                        match m2, d2, st2.stack with
                        | "withContext",
                            "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
                            _c2 :: .heapRef fnA :: _ctx2 :: r2 =>
                          match st2.jvmHeap.get? fnA with
                          | some (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" _) =>
                            let jh1 := st2.jvmHeap.writeField fnA "L$0" (.ext (.coroutineScope 0))
                            match Jvm.runJvmResFast (psMidHooks writeFuel readFuel) pruneFuel
                                CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 0
                                CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
                                (initDataJvmState [(0, .heapRef fnA), (1, .ext .unit)] st2.heap jh1) with
                            | some (rv, endSt) =>
                              .inl (some { st2 with pc := st2.pc + 1, stack := rv :: r2, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
                            | none => .inr none
                          | _ => (psMidHooks writeFuel readFuel).stepInvokeStatic st2 c2 m2 d2
                        | _, _, _ => (psMidHooks writeFuel readFuel).stepInvokeStatic st2 c2 m2 d2
                      | _ => (psMidHooks writeFuel readFuel).stepInvokeStatic st2 c2 m2 d2 }
                match Jvm.runJvmResFast hPrune 40
                    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
                    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
                    (initDataJvmState [(0, s0), (1, ma0), (3, c0)] st'.heap st'.jvmHeap) with
                | some (rv, endSt) =>
                  .inl (some { st' with pc := st'.pc + 1, stack := rv :: r0, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
                | none => .inr none
              | _, _, _ => (psMidHooks writeFuel readFuel).stepInvokeSpecial st' c m d
            | _ => (psMidHooks writeFuel readFuel).stepInvokeSpecial st' c m d }
      match Jvm.runJvmResFast hDef 20
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_VtjQ1oo_default_prog 0
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_VtjQ1oo_default_prog
          (initDataJvmState [(0, self), (1, maxAge), (3, cont), (4, mask), (5, marker)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => (psMidHooks writeFuel readFuel).stepInvokeStatic st cls method desc
  | _ => (psMidHooks writeFuel readFuel).stepInvokeStatic st cls method desc

def psRepoStepInvokeSpecial (writeFuel readFuel autosaveFuel convFuel pruneFuel : Nat)
    (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl" =>
    match method, desc, st.stack with
    | "convertCellStateToSaveableCellState",
        "(Lcom/alexvanyo/composelife/database/CellState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: dbCs :: self :: rest =>
      let hConv : Jvm.JvmHooks DataExt DataHeap :=
        { psMidHooks writeFuel readFuel with
          stepInvokeStatic := psRepoStepInvokeStatic writeFuel readFuel autosaveFuel convFuel pruneFuel }
      match Jvm.runJvmResFast hConv 80
          CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog 0
          CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog
          (initDataJvmState [(0, self), (1, dbCs), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => (psMidHooks writeFuel readFuel).stepInvokeSpecial st cls method desc
  | _ => (psMidHooks writeFuel readFuel).stepInvokeSpecial st cls method desc

def psRepoHooks (writeFuel readFuel autosaveFuel convFuel pruneFuel : Nat) :
    Jvm.JvmHooks DataExt DataHeap :=
  { psMidHooks writeFuel readFuel with
    stepInvokeStatic := psRepoStepInvokeStatic writeFuel readFuel autosaveFuel convFuel pruneFuel
    stepInvokeSpecial := psRepoStepInvokeSpecial writeFuel readFuel autosaveFuel convFuel pruneFuel }

def psPruneInnerFuel (hp : DataHeap) : Nat :=
  200 + 40 * hp.dbCellStates.length + 180 * hp.files.length

def psWriteInnerFuel (nLines : Nat) : Nat :=
  180 + 45 * nLines

local instance : Jvm.HasDefaultIsZero dataBaseHooks := ⟨rfl⟩
local instance (wf rf : Nat) : Jvm.HasDefaultIsZero (psFileHooks wf rf) := ⟨rfl⟩
local instance (wf rf : Nat) : Jvm.HasDefaultIsZero (psMidHooks wf rf) := ⟨rfl⟩
local instance (wf rf af cf pf : Nat) : Jvm.HasDefaultIsZero (psRepoHooks wf rf af cf pf) := ⟨rfl⟩

/-- Structural characterization of any `:data` hook table extending `dataBaseHooks` without altering
base leaf operations (satisfied by `rfl` for `dataBaseHooks`, `csFileHooks`, `csMidHooks`,
`csRepoHooks`, `psFileHooks`, `psMidHooks`, and `psRepoHooks`). Parameterizing symbolic JVM loop
proofs over an abstract `h` with `PsBaseHookCompat h` keeps `h` completely opaque during kernel
reduction so proofs check in milliseconds and instantiate directly to both `csRepoHooks` and
`psRepoHooks`. -/
structure PsBaseHookCompat (h : Jvm.JvmHooks DataExt DataHeap) : Prop where
  isZero?_eq : h.isZero? = fun v => v.asI32?.map (· == 0)
  checkCast_eq : h.checkCast = dataCheckCast
  isSubtypeOf_eq : h.isSubtypeOf = dataIsSubtypeOf
  checkInstanceOf_eq : h.checkInstanceOf = dataCheckInstanceOf
  beqRefExt_eq : h.beqRefExt = beqRefDataExt
  extDisjoint_eq : h.extDisjointFromHeap = dataExtDisjointFromHeap
  resolveStatic_eq : h.resolveStatic = dataBaseHooks.resolveStatic
  stepNewClass_eq : h.stepNewClass = dataBaseHooks.stepNewClass
  stepInvokeInterface_eq : h.stepInvokeInterface = dataStepInvokeInterface
  stepInvokeDynamic_eq : h.stepInvokeDynamic = dataStepInvokeDynamic
  formatConcatArgExt_eq : h.formatConcatArgExt = dataFormatConcatArgExt

/-- Hook compatibility for `pruneUnusedAutosavedCellStates$2.invokeSuspend` (also preserves base
`invokespecial`, `invokevirtual`, and all `invokestatic` calls outside `CellStateRepositoryImplKt`
and `CellStateRepositoryImpl.access$saveSaveableCellState`). -/
structure PsPrune2HookCompat (h : Jvm.JvmHooks DataExt DataHeap) : Prop extends PsBaseHookCompat h where
  stepInvokeSpecial_eq : h.stepInvokeSpecial = dataStepInvokeSpecial
  stepInvokeVirtual_base : ∀ st cls m d,
    cls ≠ "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2$1$1" →
    cls ≠ "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" →
    cls ≠ "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" →
    cls ≠ "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" →
    cls ≠ "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" →
    cls ≠ "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" →
    cls ≠ "com/alexvanyo/composelife/data/CellStateRepositoryImpl" →
    h.stepInvokeVirtual st cls m d = dataStepInvokeVirtual st cls m d
  stepInvokeStatic_base : ∀ st cls m d,
    cls ≠ "kotlinx/coroutines/BuildersKt" →
    cls ≠ "com/alexvanyo/composelife/data/CellStateRepositoryImplKt" →
    m ≠ "access$saveSaveableCellState-Ut4daYg" →
    m ≠ "pruneUnusedAutosavedCellStates-VtjQ1oo$default" →
    h.stepInvokeStatic st cls m d = dataStepInvokeStatic st cls m d

theorem ps_prune2Compat_psMidHooks (wf rf : Nat) :
    PsPrune2HookCompat (psMidHooks wf rf) where
  isZero?_eq := rfl
  checkCast_eq := rfl
  isSubtypeOf_eq := rfl
  checkInstanceOf_eq := rfl
  beqRefExt_eq := rfl
  extDisjoint_eq := rfl
  resolveStatic_eq := rfl
  stepNewClass_eq := rfl
  stepInvokeInterface_eq := rfl
  stepInvokeDynamic_eq := rfl
  formatConcatArgExt_eq := rfl
  stepInvokeSpecial_eq := rfl
  stepInvokeVirtual_base _ _ _ _ _ _ _ _ _ _ _ := rfl
  stepInvokeStatic_base st cls m d h1 h2 h3 _ := by
    have hFile : psFileStepInvokeStatic wf rf st cls m d = dataStepInvokeStatic st cls m d := by
      unfold psFileStepInvokeStatic
      split
      · exact absurd rfl h1
      · rfl
    change psMidStepInvokeStatic wf rf st cls m d = dataStepInvokeStatic st cls m d
    unfold psMidStepInvokeStatic
    split
    · exact absurd rfl h2
    · split
      · exact absurd rfl h3
      · exact hFile
    · exact hFile

/-- Canonical field list of `CellStateRepositoryImpl` matching `mkCellStateRepoJvmHeap`. -/
def psRepoFields : List (String × DataVal) :=
  [("flexibleCellStateSerializer", .ext (.flexibleSerializer 0)),
   ("cellStateQueriesWrapper", .ext (.cellStateQueriesWrapper 0)),
   ("dispatchers", .ext (.dispatchers 0)),
   ("fileSystem", .ext (.fileSystem 0)),
   ("persistedDataPath$delegate", .ext (.lazyRef 0)),
   ("logger", .ext (.logger 0)),
   ("clock", .ext (.clock 0))]

/-- Predicate asserting that `jh` holds a valid `CellStateRepositoryImpl` instance at `repoAddr`
with clean static table (no overridden companion statics). -/
def PsRepoOnJvmHeap (jh : Jvm.JvmHeap DataExt) (repoAddr : Nat) : Prop :=
  jh.get? repoAddr = some (.instance clsCellStateRepositoryImpl psRepoFields) ∧
  jh.statics = []

private theorem ps_repoOnJvmHeap_mk : PsRepoOnJvmHeap mkCellStateRepoJvmHeap 0 := ⟨rfl, rfl⟩

theorem ps_repoOnJvmHeap_alloc {jh : Jvm.JvmHeap DataExt} {repoAddr : Nat}
    (hRepo : PsRepoOnJvmHeap jh repoAddr) (obj : Jvm.HeapObj DataExt) :
    PsRepoOnJvmHeap (jh.alloc obj).2 repoAddr := by
  have hlt : repoAddr < jh.objects.size := Jvm.jvmHeap_get?_some_lt hRepo.1
  exact ⟨by simpa [Jvm.jvmHeap_get?_alloc_old jh obj hlt] using hRepo.1, hRepo.2⟩

theorem ps_repoOnJvmHeap_set_ne {jh : Jvm.JvmHeap DataExt} {repoAddr a : Nat}
    (hRepo : PsRepoOnJvmHeap jh repoAddr) (obj : Jvm.HeapObj DataExt) (hne : repoAddr ≠ a) :
    PsRepoOnJvmHeap (jh.set a obj) repoAddr := by
  refine ⟨by simpa [Jvm.jvmHeap_get?_set_ne jh obj hne] using hRepo.1, ?_⟩
  rcases jh with ⟨objs, statics⟩
  simp only [Jvm.JvmHeap.set]
  split <;> exact hRepo.2

theorem ps_getStatic?_eq_none_of_statics_nil {jh : Jvm.JvmHeap DataExt}
    (hSt : jh.statics = []) (cls field : String) :
    jh.getStatic? cls field = none := by
  simp [Jvm.JvmHeap.getStatic?, hSt]

theorem ps_allocFast_get?_self {Ext : Type} (jh : Jvm.JvmHeap Ext) (obj : Jvm.HeapObj Ext) :
    (jh.allocFast obj).2.get? jh.objects.size = some obj := by
  simp [Jvm.JvmHeap.allocFast, Jvm.JvmHeap.get?]

private theorem ps_allocFast_get?_old {Ext : Type} (jh : Jvm.JvmHeap Ext) (obj : Jvm.HeapObj Ext)
    {a : Nat} (hlt : a < jh.objects.size) :
    (jh.allocFast obj).2.get? a = jh.get? a := by
  simp [Jvm.JvmHeap.allocFast, Jvm.JvmHeap.get?, List.getElem?_append_left, hlt]

private theorem ps_allocFast_fst {Ext : Type} (jh : Jvm.JvmHeap Ext) (obj : Jvm.HeapObj Ext) :
    (jh.allocFast obj).1 = jh.objects.size := rfl

private theorem ps_repoOnJvmHeap_allocFast {jh : Jvm.JvmHeap DataExt} {repoAddr : Nat}
    (hRepo : PsRepoOnJvmHeap jh repoAddr) (obj : Jvm.HeapObj DataExt) :
    PsRepoOnJvmHeap (jh.allocFast obj).2 repoAddr := by
  have hlt : repoAddr < jh.objects.size := Jvm.jvmHeap_get?_some_lt hRepo.1
  exact ⟨by simpa [ps_allocFast_get?_old jh obj hlt] using hRepo.1, hRepo.2⟩

theorem ps_setFast_eq_set {Ext : Type} (jh : Jvm.JvmHeap Ext) (addr : Nat)
    (obj : Jvm.HeapObj Ext) :
    jh.setFast addr obj = jh.set addr obj := by
  rcases jh with ⟨objs, statics⟩
  simp only [Jvm.JvmHeap.setFast, Jvm.JvmHeap.set]
  split
  · rfl
  · next hge =>
    have hle : objs.toList.length ≤ addr := by simpa using Nat.le_of_not_lt hge
    simp [List.set_eq_of_length_le hle]

/-! ### Generic `DataHeap` & `JvmHeap` Helper Lemmas -/

theorem ps_getList_setList_self (hp : DataHeap) (lid : Nat) (xs : List DataVal) :
    (hp.setList lid xs).getList lid = xs := by
  simp [DataHeap.getList, DataHeap.setList]

theorem ps_getIter_setIter_self (hp : DataHeap) (iid : Nat) (xs : List DataVal) :
    (hp.setIter iid xs).getIter iid = xs := by
  simp [DataHeap.getIter, DataHeap.setIter]

theorem ps_getSet_setSet_self (hp : DataHeap) (sid : Nat) (xs : List DataVal) :
    (hp.setSet sid xs).getSet sid = xs := by
  simp [DataHeap.getSet, DataHeap.setSet]

theorem ps_getDbCellState?_of_mem_nodup {db : List (Nat × DbCellStateRec)}
    (hNodup : (db.map Prod.fst).Nodup) {rid : Nat} {row : DbCellStateRec}
    (hMem : (rid, row) ∈ db) :
    (db.find? (fun p => p.1 == rid)).map Prod.snd = some row := by
  induction db with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    rcases List.mem_cons.mp hMem with rfl | hTl
    · simp
    · have hne : hd.1 ≠ rid := by
        intro heq
        apply hNodup.1
        rw [heq]
        exact List.mem_map.mpr ⟨(rid, row), hTl, rfl⟩
      have hbeq : (hd.1 == rid) = false := beq_false_of_ne hne
      simp only [List.find?_cons, hbeq]
      exact ih hNodup.2 hTl

private theorem ps_findFile?_of_mem_nodup {files : List HeapFileRec}
    (hNodup : (files.map (·.path)).Nodup) {f : HeapFileRec} (hMem : f ∈ files) :
    files.find? (fun x => x.path == f.path) = some f := by
  induction files with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    rcases List.mem_cons.mp hMem with rfl | hTl
    · simp
    · have hne : hd.path ≠ f.path := by
        intro heq
        apply hNodup.1
        rw [heq]
        exact List.mem_map.mpr ⟨f, hTl, rfl⟩
      have hbeq : (hd.path == f.path) = false := beq_false_of_ne hne
      simp only [List.find?_cons, hbeq]
      exact ih hNodup.2 hTl

theorem ps_str_any_dataValEq (jh : Jvm.JvmHeap DataExt) (xs : List String) (s : String) :
    (xs.map Jvm.JvmVal.str).any (dataValEq jh (.str s)) = xs.contains s := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.any_cons, List.contains_cons, dataValEq, ih]

theorem ps_durationCompare_sle (age maxAge : UInt64) :
    (if i64Slt age maxAge then (4294967295 : UInt32) else if age == maxAge then 0 else 1).toBitVec.sle 0#32 =
      !(i64Slt maxAge age) := by
  cases h1 : i64Slt age maxAge with
  | true =>
    have hlt : age.toBitVec.toInt < maxAge.toBitVec.toInt := by
      simpa [i64Slt, BitVec.slt] using h1
    have h2 : i64Slt maxAge age = false := by
      simp only [i64Slt, BitVec.slt, decide_eq_false_iff_not]; omega
    simp [h2]
  | false =>
    have hge : ¬ (age.toBitVec.toInt < maxAge.toBitVec.toInt) := by
      simpa [i64Slt, BitVec.slt] using h1
    cases hEq : (age == maxAge) with
    | true =>
      have hA : age = maxAge := LawfulBEq.eq_of_beq hEq
      subst hA
      have h2 : i64Slt age age = false := by simp [i64Slt, BitVec.slt]
      simp [h2]
    | false =>
      have hne : age ≠ maxAge := fun h => by rw [h] at hEq; simp at hEq
      have hneInt : age.toBitVec.toInt ≠ maxAge.toBitVec.toInt := fun h =>
        hne (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toInt_eq h))
      have h2 : i64Slt maxAge age = true := by
        simp only [i64Slt, BitVec.slt, decide_eq_true_eq]; omega
      simp [h2]

theorem ps_i64Slt_future_false {clockNowMs lastModMs maxAge : UInt64}
    (hNow : clockNowMs.toNat < 2 ^ 63) (hMod : lastModMs.toNat < 2 ^ 63)
    (hMax : maxAge.toNat < 2 ^ 63) (hFuture : clockNowMs < lastModMs) :
    i64Slt maxAge (clockNowMs - lastModMs) = false := by
  have hLtNat : clockNowMs.toNat < lastModMs.toNat := UInt64.lt_iff_toNat_lt.mp hFuture
  have hSubNat : (clockNowMs - lastModMs).toBitVec.toNat = 2 ^ 64 + clockNowMs.toNat - lastModMs.toNat := by
    have h1 : (clockNowMs - lastModMs).toBitVec = clockNowMs.toBitVec - lastModMs.toBitVec := rfl
    rw [h1, BitVec.toNat_sub]
    have hC : clockNowMs.toBitVec.toNat = clockNowMs.toNat := rfl
    have hM : lastModMs.toBitVec.toNat = lastModMs.toNat := rfl
    rw [hC, hM]
    omega
  have hSubInt : (clockNowMs - lastModMs).toBitVec.toInt < 0 := by
    rw [BitVec.toInt, hSubNat]
    split <;> omega
  have hMaxInt : 0 ≤ maxAge.toBitVec.toInt := by
    rw [BitVec.toInt]
    have hM : maxAge.toBitVec.toNat = maxAge.toNat := rfl
    rw [hM]; split <;> omega
  simp only [i64Slt, BitVec.slt, decide_eq_false_iff_not]
  omega

private theorem ps_digitChar_ne_slash (n : Nat) : Nat.digitChar n ≠ '/' := by
  unfold Nat.digitChar
  by_cases h0 : n = 0; · simp [h0]
  by_cases h1 : n = 1; · simp [h1]
  by_cases h2 : n = 2; · simp [h2]
  by_cases h3 : n = 3; · simp [h3]
  by_cases h4 : n = 4; · simp [h4]
  by_cases h5 : n = 5; · simp [h5]
  by_cases h6 : n = 6; · simp [h6]
  by_cases h7 : n = 7; · simp [h7]
  by_cases h8 : n = 8; · simp [h8]
  by_cases h9 : n = 9; · simp [h9]
  by_cases h10 : n = 10; · simp [h10]
  by_cases h11 : n = 11; · simp [h11]
  by_cases h12 : n = 12; · simp [h12]
  by_cases h13 : n = 13; · simp [h13]
  by_cases h14 : n = 14; · simp [h14]
  by_cases h15 : n = 15; · simp [h15]
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem ps_toDigitsCore_no_slash (base fuel n : Nat) (ds : List Char) (hds : '/' ∉ ds) :
    '/' ∉ Nat.toDigitsCore base fuel n ds := by
  induction fuel generalizing n ds with
  | zero => exact hds
  | succ f ih =>
    unfold Nat.toDigitsCore
    dsimp only
    split
    · intro hm
      rcases List.mem_cons.mp hm with hEq | hIn
      · exact ps_digitChar_ne_slash _ hEq.symm
      · exact hds hIn
    · apply ih
      intro hm
      rcases List.mem_cons.mp hm with hEq | hIn
      · exact ps_digitChar_ne_slash _ hEq.symm
      · exact hds hIn

private theorem ps_nat_toString_no_slash (n : Nat) : '/' ∉ (toString n).toList := by
  change '/' ∉ (String.ofList (Nat.toDigits 10 n)).toList
  rw [String.toList_ofList]
  exact ps_toDigitsCore_no_slash 10 (n + 1) n [] (by simp)

private theorem ps_splitLastSlashGo_prefix_no_slash (rev rest acc : List Char) (hNo : '/' ∉ rev) :
    splitLastSlashGo (rev ++ '/' :: rest) acc =
      if rest.isEmpty && (rev.reverse ++ acc).isEmpty then none
      else some (if rest.reverse.isEmpty then ['/'] else rest.reverse, rev.reverse ++ acc) := by
  induction rev generalizing acc with
  | nil => simp [splitLastSlashGo]
  | cons c cs ih =>
    have hNe : (c == '/') = false := beq_false_of_ne (fun h => hNo (h ▸ List.mem_cons_self ..))
    have hNoCs : '/' ∉ cs := fun h => hNo (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, splitLastSlashGo, hNe, Bool.false_eq_true, ↓reduceIte]
    rw [ih (c :: acc) hNoCs]
    simp [List.reverse_cons, List.append_assoc]

private theorem ps_splitLastSlash_autosave (uid : Nat) :
    splitLastSlash s!"/data/AutosavedCellStates/uuid-{uid}.rle" =
      some (psAutosaveDir, s!"uuid-{uid}.rle") := by
  let dir := psAutosaveDir
  let name := s!"uuid-{uid}.rle"
  have hStr : s!"/data/AutosavedCellStates/uuid-{uid}.rle" = dir ++ "/" ++ name := by
    change "/data/AutosavedCellStates/uuid-" ++ toString uid ++ ".rle" =
      "/data/AutosavedCellStates" ++ "/" ++ ("uuid-" ++ toString uid ++ ".rle")
    simp only [← String.append_assoc]; rfl
  have hNoSlash : '/' ∉ name.toList := by
    change '/' ∉ ("uuid-" ++ toString uid ++ ".rle").toList
    simp only [String.toList_append, List.mem_append, not_or]
    refine ⟨⟨by decide, ps_nat_toString_no_slash uid⟩, by decide⟩
  have hNoSlashRev : '/' ∉ name.toList.reverse := by
    rwa [List.mem_reverse]
  rw [hStr]
  unfold splitLastSlash
  have hRev : (dir ++ "/" ++ name).toList.reverse = name.toList.reverse ++ '/' :: dir.toList.reverse := by
    simp only [String.toList_append, List.reverse_append]
    rfl
  rw [hRev, ps_splitLastSlashGo_prefix_no_slash _ _ [] hNoSlashRev]
  have hDirRevNonEmpty : dir.toList.reverse.isEmpty = false := by decide
  have hDirNonEmpty : dir.toList.isEmpty = false := by decide
  simp only [hDirRevNonEmpty, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    List.reverse_reverse, hDirNonEmpty, List.append_nil, String.ofList_toList]
  rfl

private theorem ps_parentPathStr_autosave (uid : Nat) :
    parentPathStr s!"/data/AutosavedCellStates/uuid-{uid}.rle" = some psAutosaveDir := by
  unfold parentPathStr
  rw [ps_splitLastSlash_autosave]
  rfl

private theorem ps_fileNameStr_autosave (uid : Nat) :
    fileNameStr s!"/data/AutosavedCellStates/uuid-{uid}.rle" = s!"uuid-{uid}.rle" := by
  unfold fileNameStr
  rw [ps_splitLastSlash_autosave]

private theorem ps_maxByCellStateId?_foldl_mem {rows : List (Nat × DbCellStateRec)}
    {acc : Option (Nat × DbCellStateRec)} {x : Nat × DbCellStateRec}
    (h : rows.foldl (fun best cur =>
      match best with
      | none => some cur
      | some b => if b.2.id < cur.2.id then some cur else some b) acc = some x) :
    acc = some x ∨ x ∈ rows := by
  induction rows generalizing acc with
  | nil => exact Or.inl h
  | cons hd tl ih =>
    simp only [List.foldl_cons] at h
    rcases ih h with hAcc | hTl
    · cases acc with
      | none =>
        simp only at hAcc
        exact Or.inr (Option.some.inj hAcc ▸ List.mem_cons_self ..)
      | some b =>
        dsimp only at hAcc
        split at hAcc
        · exact Or.inr (Option.some.inj hAcc ▸ List.mem_cons_self ..)
        · exact Or.inl hAcc
    · exact Or.inr (List.mem_cons_of_mem _ hTl)

theorem ps_mem_of_maxByCellStateId?_eq_some {rows : List (Nat × DbCellStateRec)}
    {x : Nat × DbCellStateRec} (h : maxByCellStateId? rows = some x) : x ∈ rows := by
  rcases ps_maxByCellStateId?_foldl_mem h with hNone | hMem
  · cases hNone
  · exact hMem

private theorem ps_maxByCellStateId?_foldl_le {rows : List (Nat × DbCellStateRec)}
    {acc : Option (Nat × DbCellStateRec)} {x : Nat × DbCellStateRec}
    (h : rows.foldl (fun best cur =>
      match best with
      | none => some cur
      | some b => if b.2.id < cur.2.id then some cur else some b) acc = some x) :
    (∀ b, acc = some b → b.2.id ≤ x.2.id) ∧ ∀ y ∈ rows, y.2.id ≤ x.2.id := by
  induction rows generalizing acc with
  | nil =>
    simp only [List.foldl_nil] at h
    refine ⟨fun b hb => ?_, fun _ hy => nomatch hy⟩
    rw [hb] at h; cases Option.some.inj h; exact UInt64.le_refl _
  | cons hd tl ih =>
    simp only [List.foldl_cons] at h
    rcases ih h with ⟨hAcc', hTl⟩
    cases acc with
    | none =>
      constructor
      · intro _ hb; cases hb
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hIn
        · exact hAcc' y rfl
        · exact hTl y hIn
    | some b =>
      dsimp only at hAcc'
      by_cases hlt : b.2.id < hd.2.id
      · simp only [hlt, ↓reduceIte] at hAcc'
        have hHdLe : hd.2.id ≤ x.2.id := hAcc' hd rfl
        have hBLe : b.2.id ≤ x.2.id := by
          rw [UInt64.le_iff_toNat_le] at hHdLe ⊢
          rw [UInt64.lt_iff_toNat_lt] at hlt; omega
        refine ⟨fun b' hb' => Option.some.inj hb' ▸ hBLe, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hIn
        · exact hHdLe
        · exact hTl y hIn
      · simp only [hlt, ↓reduceIte] at hAcc'
        have hBLe : b.2.id ≤ x.2.id := hAcc' b rfl
        have hHdLe : hd.2.id ≤ x.2.id := by
          rw [UInt64.le_iff_toNat_le] at hBLe ⊢
          rw [UInt64.lt_iff_toNat_lt] at hlt; omega
        refine ⟨fun b' hb' => Option.some.inj hb' ▸ hBLe, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hIn
        · exact hHdLe
        · exact hTl y hIn

private theorem ps_le_of_maxByCellStateId?_eq_some {rows : List (Nat × DbCellStateRec)}
    {x : Nat × DbCellStateRec} (h : maxByCellStateId? rows = some x) :
    ∀ y ∈ rows, y.2.id ≤ x.2.id :=
  (ps_maxByCellStateId?_foldl_le h).2

private theorem ps_maxByCellStateId?_eq_some_of_mem_max {rows : List (Nat × DbCellStateRec)}
    (hIdsNodup : (rows.map (fun p => p.2.id)).Nodup)
    {x : Nat × DbCellStateRec} (hMem : x ∈ rows) (hMax : ∀ y ∈ rows, y.2.id ≤ x.2.id) :
    maxByCellStateId? rows = some x := by
  cases h : maxByCellStateId? rows with
  | none =>
    cases rows with
    | nil => cases hMem
    | cons hd tl =>
      have : ∀ (rs : List (Nat × DbCellStateRec)) (b : Nat × DbCellStateRec),
          rs.foldl (fun best cur =>
            match best with
            | none => some cur
            | some b => if b.2.id < cur.2.id then some cur else some b) (some b) ≠ none := by
        intro rs
        induction rs with
        | nil => intro b; simp
        | cons r rt ih =>
          intro b; simp only [List.foldl_cons]
          split <;> exact ih _
      simp only [maxByCellStateId?, List.foldl_cons] at h
      exact absurd h (this tl hd)
  | some m =>
    have hmMem : m ∈ rows := ps_mem_of_maxByCellStateId?_eq_some h
    have hLe1 : m.2.id ≤ x.2.id := hMax m hmMem
    have hLe2 : x.2.id ≤ m.2.id := ps_le_of_maxByCellStateId?_eq_some h x hMem
    have hIdEq : m.2.id = x.2.id := by
      rw [UInt64.le_iff_toNat_le] at hLe1 hLe2
      exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
        change m.2.id.toNat = x.2.id.toNat; omega))
    have hEq : m = x := by
      have hAux : ∀ (rs : List (Nat × DbCellStateRec)), (rs.map (fun p => p.2.id)).Nodup →
          ∀ a b, a ∈ rs → b ∈ rs → a.2.id = b.2.id → a = b := by
        intro rs
        induction rs with
        | nil => intro _ _ _ ha; cases ha
        | cons hd tl ih =>
          intro hNd a b ha hb hEqId
          simp only [List.map_cons, List.nodup_cons] at hNd
          rcases List.mem_cons.mp ha with rfl | haTl
          · rcases List.mem_cons.mp hb with rfl | hbTl
            · rfl
            · exfalso; apply hNd.1; rw [hEqId]; exact List.mem_map.mpr ⟨b, hbTl, rfl⟩
          · rcases List.mem_cons.mp hb with rfl | hbTl
            · exfalso; apply hNd.1; rw [← hEqId]; exact List.mem_map.mpr ⟨a, haTl, rfl⟩
            · exact ih hNd.2 a b haTl hbTl hEqId
      exact hAux rows hIdsNodup m x hmMem hMem hIdEq
    rw [hEq]

private theorem ps_maxByCellStateId?_append_gt {rows : List (Nat × DbCellStateRec)} {y : Nat × DbCellStateRec}
    (hGt : ∀ z ∈ rows, z.2.id < y.2.id) :
    maxByCellStateId? (rows ++ [y]) = some y := by
  unfold maxByCellStateId?
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases h : maxByCellStateId? rows with
  | none =>
    change (match maxByCellStateId? rows with
      | none => some y | some b => if b.2.id < y.2.id then some y else some b) = _
    rw [h]
  | some b =>
    have hbMem : b ∈ rows := ps_mem_of_maxByCellStateId?_eq_some h
    have hlt : b.2.id < y.2.id := hGt b hbMem
    change (match maxByCellStateId? rows with
      | none => some y | some b => if b.2.id < y.2.id then some y else some b) = _
    rw [h]
    simp [hlt]

private theorem ps_maxByCellStateId?_map_preserves_id
    (f : Nat × DbCellStateRec → Nat × DbCellStateRec)
    (hf : ∀ x, (f x).2.id = x.2.id)
    (rows : List (Nat × DbCellStateRec)) :
    maxByCellStateId? (rows.map f) = (maxByCellStateId? rows).map f := by
  suffices ∀ (acc : Option (Nat × DbCellStateRec)),
      (rows.map f).foldl (fun best cur =>
        match best with
        | none => some cur
        | some b => if b.2.id < cur.2.id then some cur else some b) (acc.map f) =
      (rows.foldl (fun best cur =>
        match best with
        | none => some cur
        | some b => if b.2.id < cur.2.id then some cur else some b) acc).map f from
    this none
  induction rows with
  | nil => intro acc; rfl
  | cons hd tl ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons]
    cases acc with
    | none => exact ih (some hd)
    | some b =>
      simp only [Option.map_some, hf]
      split
      · exact ih (some hd)
      · exact ih (some b)

private theorem ps_relativeOf_cons_dir (hp : DataHeap) (p : String) (hne : p ≠ psAutosaveDir) :
    ({ hp with pathLinks := (psAutosaveDir, psBasePath, "AutosavedCellStates") :: hp.pathLinks }).relativeOf
      p psBasePath = hp.relativeOf p psBasePath := by
  have hbeq : (psAutosaveDir == p) = false := beq_false_of_ne (Ne.symm hne)
  simp [DataHeap.relativeOf, DataHeap.findFile?, hbeq]

private theorem ps_relativeOf_files_eq (hp : DataHeap) (files' : List HeapFileRec) (p : String)
    (hFind : files'.find? (fun f => f.path == p) = hp.files.find? (fun f => f.path == p)) :
    ({ hp with files := files' }).relativeOf p psBasePath = hp.relativeOf p psBasePath := by
  simp [DataHeap.relativeOf, DataHeap.findFile?, hFind]

theorem ps_find?_filter_ne (files : List HeapFileRec) (p q : String) (hne : q ≠ p) :
    (files.filter (fun f => f.path != p)).find? (fun f => f.path == q) =
      files.find? (fun f => f.path == q) := by
  induction files with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.filter_cons]
    by_cases hfp : f.path = p
    · simp only [hfp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      rw [show (p == q) = false from beq_false_of_ne (Ne.symm hne)]
      exact ih
    · have hne' : (f.path != p) = true := by simp [bne_iff_ne, hfp]
      simp only [hne', ↓reduceIte, List.find?_cons]
      cases (f.path == q)
      · exact ih
      · rfl

/-! ### Universal Symbolic Bytecode Execution of `pruneUnusedAutosavedCellStates` -/

/-- Pure functional recurrence matching Loop 2 of
`CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2.invokeSuspend`. -/
def psPruneStepFiles (refPaths : List String) (clockNowMs maxAge : UInt64)
    (pathLinks : List (String × String × String))
    (rem : List HeapFileRec) (files : List HeapFileRec) (deletedPaths : List String) :
    List HeapFileRec × List String :=
  match rem with
  | [] => (files, deletedPaths)
  | f :: rest =>
    let rel :=
      match pathLinks.find? (fun t => t.1 == f.path && t.2.1 == psBasePath) with
      | some (_, _, child) => child
      | none => if f.relPath == "" then f.path else f.relPath
    if refPaths.contains rel then
      psPruneStepFiles refPaths clockNowMs maxAge pathLinks rest files deletedPaths
    else
      let age := clockNowMs - f.lastModMs?.getD clockNowMs
      if i64Slt maxAge age then
        psPruneStepFiles refPaths clockNowMs maxAge pathLinks rest
          (files.filter (fun x => x.path != f.path)) (f.path :: deletedPaths)
      else
        psPruneStepFiles refPaths clockNowMs maxAge pathLinks rest files deletedPaths

theorem ps_toUInt32_toNat_of_lt {n : Nat} (hn : n < 2 ^ 32) :
    n.toUInt32.toNat = n := by
  change (UInt32.ofNat n).toNat = n
  exact Nat.mod_eq_of_lt hn

theorem ps_prune2_drop64 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 64 =
    .aload 12 ::
    .invokeinterface "java/util/Iterator" "hasNext" "()Z" ::
    .ifeq 94 ::
    .aload 12 ::
    .invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;" ::
    .astore 13 :: .aload 13 :: .astore 14 :: .iconst 0 :: .istore 15 ::
    .aload 14 :: .checkcast "com/alexvanyo/composelife/database/CellState" ::
    .astore 16 :: .iconst 0 :: .istore 17 :: .aload 16 ::
    .invokevirtual "com/alexvanyo/composelife/database/CellState" "getSerializedCellStateFile" "()Ljava/lang/String;" ::
    .dup :: .ifnull 91 :: .astore 18 :: .iconst 0 :: .istore 19 ::
    .aload 8 :: .aload 18 ::
    .invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
    .pop :: .goto 92 :: .pop :: .nop :: .goto 64 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 94 := by
  jvm_rfl

theorem ps_prune2_drop91 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 91 =
    .pop :: .nop :: .goto 64 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 94 := by
  jvm_rfl

theorem ps_prune2_drop92 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 92 =
    .nop :: .goto 64 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 94 := by
  jvm_rfl

theorem ps_step_aload {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 idx : Nat}
    {prog rest : List JvmInstr} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f + 1) prog pc (.aload idx :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, locs idx :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) rfl rfl

theorem ps_step_iload {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 idx : Nat}
    {prog rest : List JvmInstr} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f + 1) prog pc (.iload idx :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, locs idx :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) rfl rfl

theorem ps_step_lload {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 idx : Nat}
    {prog rest : List JvmInstr} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f + 1) prog pc (.lload idx :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, locs idx :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) rfl rfl

private theorem ps_step_astore {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 idx : Nat}
    {prog rest : List JvmInstr} {v : DataVal} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f + 1) prog pc (.astore idx :: rest) ⟨pc0, v :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, stk, setLocal locs idx v, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) rfl rfl

private theorem ps_step_istore {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 idx : Nat}
    {prog rest : List JvmInstr} {v : DataVal} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f + 1) prog pc (.istore idx :: rest) ⟨pc0, v :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, stk, setLocal locs idx v, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) rfl rfl

theorem ps_step_lstore {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 idx : Nat}
    {prog rest : List JvmInstr} {v : DataVal} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f + 1) prog pc (.lstore idx :: rest) ⟨pc0, v :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, stk, setLocal locs idx v, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) rfl rfl

theorem ps_step_iconst {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 : Nat} {n : UInt32}
    {prog rest : List JvmInstr} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f + 1) prog pc (.iconst n :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, .i32 n :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) rfl rfl

theorem ps_step_ldcStr {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 : Nat} {s : String}
    {prog rest : List JvmInstr} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f + 1) prog pc (.ldcStr s :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, .str s :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) rfl rfl

theorem ps_step_aconstNull {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 : Nat}
    {prog rest : List JvmInstr} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f + 1) prog pc (.aconstNull :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, .null :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) rfl rfl

theorem ps_step_dup {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 : Nat}
    {prog rest : List JvmInstr} {v : DataVal} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} (hv : v.isCat2 = false := by rfl) :
    Jvm.runJvmResFast h (f + 1) prog pc (.dup :: rest) ⟨pc0, v :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, v :: v :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) (by
    change (if v.isCat2 = true then _ else _) = _; rw [hv]; rfl) rfl

private theorem ps_step_pop {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 : Nat}
    {prog rest : List JvmInstr} {v : DataVal} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} (hv : v.isCat2 = false := by rfl) :
    Jvm.runJvmResFast h (f + 1) prog pc (.pop :: rest) ⟨pc0, v :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) (by
    change (if v.isCat2 = true then _ else _) = _; rw [hv]; rfl) rfl

private theorem ps_step_nop {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 : Nat}
    {prog rest : List JvmInstr} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f + 1) prog pc (.nop :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) rfl rfl

theorem ps_step_checkcast {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 : Nat}
    {cls : String} {prog rest : List JvmInstr} {v v' : DataVal} {stk : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hc : Jvm.evalCheckCast h jh cls v = some v') :
    Jvm.runJvmResFast h (f + 1) prog pc (.checkcast cls :: rest) ⟨pc0, v :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, v' :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) (by
    unfold Jvm.stepInstr; dsimp only; rw [hc]) rfl

private theorem ps_step_instanceof {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 : Nat}
    {cls : String} {prog rest : List JvmInstr} {v : DataVal} {res : Bool} {stk : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hi : Jvm.evalInstanceOf? h jh cls v = some res) :
    Jvm.runJvmResFast h (f + 1) prog pc (.instanceof cls :: rest) ⟨pc0, v :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, .i32 (if res then 1 else 0) :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) (by
    unfold Jvm.stepInstr; dsimp only; rw [hi]) rfl

private theorem ps_step_ifnull_branch {h : Jvm.JvmHooks DataExt DataHeap} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {pc0 : Nat} {s : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f1 + 1) prog pc (.ifnull target :: rest) ⟨pc0, .null :: s, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f1 prog target (prog.drop target) ⟨target, s, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons h f1 prog pc (.ifnull target) rest _ rfl,
    Jvm.evalResBranchInstrCons_ifnull]
  rfl

private theorem ps_step_ifnull_fallthrough {h : Jvm.JvmHooks DataExt DataHeap} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {pc0 : Nat} {v : DataVal} {s : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} (hv : v.isNull = false) :
    Jvm.runJvmResFast h (f1 + 1) prog pc (.ifnull target :: rest) ⟨pc0, v :: s, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f1 prog (pc + 1) rest ⟨pc + 1, s, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons h f1 prog pc (.ifnull target) rest _ rfl,
    Jvm.evalResBranchInstrCons_ifnull, hv]
  rfl

private theorem ps_step_if_acmpne_branch {h : Jvm.JvmHooks DataExt DataHeap} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {pc0 : Nat} {a b : DataVal} {s : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hne : Jvm.JvmVal.refEq? h.beqRefExt a b h.extDisjointFromHeap = some false) :
    Jvm.runJvmResFast h (f1 + 1) prog pc (.if_acmpne target :: rest) ⟨pc0, b :: a :: s, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f1 prog target (prog.drop target) ⟨target, s, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons h f1 prog pc (.if_acmpne target) rest _ rfl]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, hne]

theorem ps_step_getstatic {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 : Nat}
    {cls field desc : String} {prog rest : List JvmInstr} {v : DataVal} {stk : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hno : jh.getStatic? cls field = none)
    (hs : h.resolveStatic ⟨pc, stk, locs, jh, hp⟩ cls field desc = some v) :
    Jvm.runJvmResFast h (f + 1) prog pc (.getstatic cls field desc :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) (by
    unfold Jvm.stepInstr; dsimp only; rw [hno, hs]) rfl

theorem ps_step_getfield {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 addr : Nat}
    {cls field desc objCls : String} {fields : List (String × DataVal)}
    {prog rest : List JvmInstr} {v : DataVal} {stk : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (objCls == cls || h.isSubtypeOf objCls cls) = true)
    (hval : (fields.find? (fun p => p.1 == field)).map Prod.snd = some v) :
    Jvm.runJvmResFast h (f + 1) prog pc (.getfield cls field desc :: rest)
        ⟨pc0, .heapRef addr :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) (by
    unfold Jvm.stepInstr; dsimp only
    rw [hget]
    simp only [hsub, ↓reduceIte, hval]) rfl

private theorem ps_step_putfield {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 addr : Nat}
    {cls field desc objCls : String} {fields : List (String × DataVal)}
    {prog rest : List JvmInstr} {v : DataVal} {stk : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (objCls == cls || h.isSubtypeOf objCls cls) = true)
    (hvn : Jvm.narrowForFieldDesc desc v = v := by rfl) :
    Jvm.runJvmResFast h (f + 1) prog pc (.putfield cls field desc :: rest)
        ⟨pc0, v :: .heapRef addr :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest
        ⟨pc + 1, stk, locs,
          jh.set addr (.instance objCls ((field, v) :: fields.filter (fun (fn, _) => fn != field))), hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp)
    (Jvm.stepInstr_putfield_instance h hget hsub hvn) rfl

theorem ps_step_areturn {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 : Nat}
    {prog rest : List JvmInstr} {v : DataVal} {stk : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f + 1) prog pc (.areturn :: rest) ⟨pc0, v :: stk, locs, jh, hp⟩ =
      some (v, ⟨pc, v :: stk, locs, jh, hp⟩) := by
  rw [Jvm.runJvmResFast_step_nonbranch h f prog pc .areturn rest _ rfl (by simp)]
  rfl

theorem ps_setLocal_self (locs : Nat → DataVal) (k : Nat) (v : DataVal) :
    setLocal locs k v k = v := by simp [setLocal]

theorem ps_setLocal_ne (locs : Nat → DataVal) (k j : Nat) (v : DataVal) (h : j ≠ k) :
    setLocal locs k v j = locs j := by simp [setLocal, h]

theorem ps_readField?_of_get? {jh : Jvm.JvmHeap DataExt} {addr : Nat} {cls : String}
    {fields : List (String × DataVal)} (hget : jh.get? addr = some (.instance cls fields))
    (field : String) :
    jh.readField? (.heapRef addr) field = (fields.find? (fun p => p.1 == field)).map Prod.snd := by
  have hget' : jh.objects.toList[addr]? = some (.instance cls fields) := by
    simpa [Jvm.JvmHeap.get?] using hget
  simp [Jvm.JvmHeap.readField?, hget']

theorem ps_evalCheckCast_ext {h : Jvm.JvmHooks DataExt DataHeap} (hh : PsBaseHookCompat h)
    (jh : Jvm.JvmHeap DataExt) (cls : String) (e : DataExt) (v' : DataVal)
    (hc : dataCheckCast cls (.ext e) = some v') :
    Jvm.evalCheckCast h jh cls (.ext e) = some v' := by
  unfold Jvm.evalCheckCast; rw [hh.checkCast_eq]; exact hc

theorem ps_invokeInterface_hasNext_nil {h : Jvm.JvmHooks DataExt DataHeap}
    (hh : PsBaseHookCompat h) {pc iid : Nat} {rest : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hIter : hp.getIter iid = []) :
    Jvm.stepInvokeInterfaceGeneric h ⟨pc, .ext (.iterRef iid) :: rest, locs, jh, hp⟩
      "java/util/Iterator" "hasNext" "()Z" =
      .inl (some ⟨pc + 1, .i32 0 :: rest, locs, jh, hp⟩) := by
  change h.stepInvokeInterface _ _ _ _ = _; rw [hh.stepInvokeInterface_eq]
  change (let has := !(hp.getIter iid).isEmpty
    Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i32 (if has then 1 else 0) :: rest) locs jh hp))) = _
  dsimp only; rw [hIter]; rfl

theorem ps_invokeInterface_hasNext_cons {h : Jvm.JvmHooks DataExt DataHeap}
    (hh : PsBaseHookCompat h) {pc iid : Nat} {hd : DataVal} {tl rest : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hIter : hp.getIter iid = hd :: tl) :
    Jvm.stepInvokeInterfaceGeneric h ⟨pc, .ext (.iterRef iid) :: rest, locs, jh, hp⟩
      "java/util/Iterator" "hasNext" "()Z" =
      .inl (some ⟨pc + 1, .i32 1 :: rest, locs, jh, hp⟩) := by
  change h.stepInvokeInterface _ _ _ _ = _; rw [hh.stepInvokeInterface_eq]
  change (let has := !(hp.getIter iid).isEmpty
    Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i32 (if has then 1 else 0) :: rest) locs jh hp))) = _
  dsimp only; rw [hIter]; rfl

theorem ps_invokeInterface_next_cons {h : Jvm.JvmHooks DataExt DataHeap}
    (hh : PsBaseHookCompat h) {pc iid : Nat} {hd : DataVal} {tl rest : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hIter : hp.getIter iid = hd :: tl) :
    Jvm.stepInvokeInterfaceGeneric h ⟨pc, .ext (.iterRef iid) :: rest, locs, jh, hp⟩
      "java/util/Iterator" "next" "()Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, hd :: rest, locs, jh, hp.setIter iid tl⟩) := by
  change h.stepInvokeInterface _ _ _ _ = _; rw [hh.stepInvokeInterface_eq]
  change (match hp.getIter iid with
    | x :: xs => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (x :: rest) locs jh (hp.setIter iid xs)))
    | [] => Sum.inr none) = _
  rw [hIter]

private theorem ps_invokeInterface_collection_add {h : Jvm.JvmHooks DataExt DataHeap}
    (hh : PsBaseHookCompat h) {pc arrAddr lid : Nat} {elem : DataVal} {rest acc : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hArr : jh.get? arrAddr = some (.instance "java/util/ArrayList" [("listId", .i32 lid.toUInt32)]))
    (hLidNat : lid.toUInt32.toNat = lid)
    (hList : hp.getList lid = acc) :
    Jvm.stepInvokeInterfaceGeneric h ⟨pc, elem :: .heapRef arrAddr :: rest, locs, jh, hp⟩
      "java/util/Collection" "add" "(Ljava/lang/Object;)Z" =
      .inl (some ⟨pc + 1, .i32 1 :: rest, locs, jh, hp.setList lid (acc ++ [elem])⟩) := by
  have hRead : jh.readField? (.heapRef arrAddr) "listId" = some (.i32 lid.toUInt32) := by
    rw [ps_readField?_of_get? hArr]; rfl
  have hCol : getCollectionId? jh (.heapRef arrAddr) = some lid := by
    unfold getCollectionId?; dsimp only; rw [hRead]; simp [hLidNat]
  simp only [Jvm.stepInvokeInterfaceGeneric, hArr, hh.stepInvokeInterface_eq]
  change (match getCollectionId? jh (.heapRef arrAddr) with
    | some lid0 =>
      let cur := hp.getList lid0
      let hp' := hp.setList lid0 (cur ++ [elem])
      Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i32 1 :: rest) locs jh hp'))
    | none => Sum.inr none) = _
  rw [hCol]; dsimp only; rw [hList]

theorem ps_invokeInterface_list_isEmpty {h : Jvm.JvmHooks DataExt DataHeap}
    (hh : PsBaseHookCompat h) {pc lid : Nat} {elems rest : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hGet : hp.getList lid = elems) :
    Jvm.stepInvokeInterfaceGeneric h ⟨pc, .ext (.listRef lid) :: rest, locs, jh, hp⟩
      "java/util/Collection" "isEmpty" "()Z" =
      .inl (some ⟨pc + 1, .i32 (if elems.isEmpty then 1 else 0) :: rest, locs, jh, hp⟩) := by
  change h.stepInvokeInterface _ _ _ _ = _; rw [hh.stepInvokeInterface_eq]
  change (let empty := (hp.getList lid).isEmpty
    Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i32 (if empty then 1 else 0) :: rest) locs jh hp))) = _
  dsimp only; rw [hGet]

theorem ps_invokeInterface_list_iterator {h : Jvm.JvmHooks DataExt DataHeap}
    (hh : PsBaseHookCompat h) {pc lid : Nat} {elems rest : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hGet : hp.getList lid = elems) :
    Jvm.stepInvokeInterfaceGeneric h ⟨pc, .ext (.listRef lid) :: rest, locs, jh, hp⟩
      "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;" =
      .inl (some ⟨pc + 1, .ext (.iterRef hp.nextIterId) :: rest, locs, jh,
        { hp.setIter hp.nextIterId elems with nextIterId := hp.nextIterId + 1 }⟩) := by
  change h.stepInvokeInterface _ _ _ _ = _; rw [hh.stepInvokeInterface_eq]
  change (let elems0 := hp.getList lid
    let iid := hp.nextIterId
    let hp' := { hp.setIter iid elems0 with nextIterId := iid + 1 }
    Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.ext (.iterRef iid) :: rest) locs jh hp'))) = _
  dsimp only; rw [hGet]

private theorem ps_invokeVirtual_getSerializedCellStateFile {h : Jvm.JvmHooks DataExt DataHeap}
    (hh : PsPrune2HookCompat h) {pc : Nat} {rid : Nat} {rest : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} {row : DbCellStateRec}
    (hRow : hp.getDbCellState? rid = some row) :
    Jvm.stepInvokeVirtualGeneric h ⟨pc, .ext (.dbCellState rid) :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/database/CellState" "getSerializedCellStateFile" "()Ljava/lang/String;" =
      .inl (some ⟨pc + 1,
        (match row.serializedCellStateFile with | some s => .str s | none => .null) :: rest,
        locs, jh, hp⟩) := by
  have hVir := hh.stepInvokeVirtual_base ⟨pc, .ext (.dbCellState rid) :: rest, locs, jh, hp⟩
    "com/alexvanyo/composelife/database/CellState" "getSerializedCellStateFile" "()Ljava/lang/String;"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change h.stepInvokeVirtual ⟨pc, .ext (.dbCellState rid) :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/database/CellState" "getSerializedCellStateFile" "()Ljava/lang/String;" = _
  rw [hVir]
  change (match hp.getDbCellState? rid with
    | some r => Sum.inl (some (Jvm.JvmState.mk (pc + 1)
        ((match r.serializedCellStateFile with | some s => .str s | none => .null) :: rest)
        locs jh hp))
    | none => Sum.inr none) = _
  rw [hRow]

private theorem ps_prune2_loop1 (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h)
    (rem : List (Nat × DbCellStateRec)) (acc : List DataVal)
    (iid0 lid1 arrAddr : Nat) (hLid1 : lid1 < 2 ^ 32)
    (fuel : Nat) (hFuel : 32 * rem.length + 4 ≤ fuel)
    (locs : Nat → DataVal) (jh : Jvm.JvmHeap DataExt) (hp : DataHeap)
    (hLoc12 : locs 12 = .ext (.iterRef iid0))
    (hLoc8 : locs 8 = .heapRef arrAddr)
    (hArr : jh.get? arrAddr = some (.instance "java/util/ArrayList" [("listId", .i32 lid1.toUInt32)]))
    (hDb : ∀ p ∈ rem, hp.getDbCellState? p.1 = some p.2)
    (hIter : hp.getIter iid0 = rem.map (fun p => .ext (.dbCellState p.1)))
    (hList : hp.getList lid1 = acc) :
    ∃ fuel' locs' iters' lists',
      fuel - (32 * rem.length + 4) ≤ fuel' ∧
      (∀ k ≤ 12, locs' k = locs k) ∧
      locs' 22 = locs 22 ∧
      ({ hp with iters := iters', lists := lists' }).getList lid1 =
        acc ++ (rem.filterMap (fun p => p.2.serializedCellStateFile)).map Jvm.JvmVal.str ∧
      Jvm.runJvmResFast h fuel
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 64
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 64)
        ⟨64, [], locs, jh, hp⟩ =
      Jvm.runJvmResFast h fuel'
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 94
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 94)
        ⟨94, [], locs', jh, { hp with iters := iters', lists := lists' }⟩ := by
  haveI : Jvm.HasDefaultIsZero h := ⟨hh.isZero?_eq⟩
  induction rem generalizing acc fuel locs hp with
  | nil =>
    obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 3 := ⟨fuel - 3, by omega⟩
    refine ⟨f0, locs, hp.iters, hp.lists, by simp, fun _ _ => rfl, rfl, by simpa using hList, ?_⟩
    simp only [List.map_nil] at hIter
    rw [ps_prune2_drop64, ps_step_aload, hLoc12]
    rw [Jvm.runJvmResFast_invokeinterface_step h
      (ps_invokeInterface_hasNext_nil hh.toPsBaseHookCompat hIter)]
    rw [Jvm.runJvmResFast_ifeq_branch h (by rfl)]
  | cons hd tl ih =>
    rcases hd with ⟨rid, row⟩
    have hRow : hp.getDbCellState? rid = some row := hDb (rid, row) (List.mem_cons_self ..)
    have hDbTl : ∀ p ∈ tl, hp.getDbCellState? p.1 = some p.2 :=
      fun p hp' => hDb p (List.mem_cons_of_mem _ hp')
    have hLidNat : lid1.toUInt32.toNat = lid1 := ps_toUInt32_toNat_of_lt hLid1
    cases hFile : row.serializedCellStateFile with
    | none =>
      obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 22 := ⟨fuel - 22, by simp at hFuel; omega⟩
      let hp1 : DataHeap := hp.setIter iid0 (tl.map (fun p => .ext (.dbCellState p.1)))
      let locs1 : Nat → DataVal :=
        setLocal (setLocal (setLocal (setLocal (setLocal locs 13 (.ext (.dbCellState rid)))
          14 (.ext (.dbCellState rid))) 15 (.i32 0)) 16 (.ext (.dbCellState rid))) 17 (.i32 0)
      have hStep :
          Jvm.runJvmResFast h (f1 + 22)
            CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 64
            (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 64)
            ⟨64, [], locs, jh, hp⟩ =
          Jvm.runJvmResFast h f1
            CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 64
            (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 64)
            ⟨64, [], locs1, jh, hp1⟩ := by
        have hHasNext : Jvm.stepInvokeInterfaceGeneric h ⟨65, [.ext (.iterRef iid0)], locs, jh, hp⟩
            "java/util/Iterator" "hasNext" "()Z" =
            .inl (some ⟨66, [.i32 1], locs, jh, hp⟩) :=
          ps_invokeInterface_hasNext_cons hh.toPsBaseHookCompat hIter
        have hNext : Jvm.stepInvokeInterfaceGeneric h ⟨68, [.ext (.iterRef iid0)], locs, jh, hp⟩
            "java/util/Iterator" "next" "()Ljava/lang/Object;" =
            .inl (some ⟨69, [.ext (.dbCellState rid)], locs, jh, hp1⟩) :=
          ps_invokeInterface_next_cons hh.toPsBaseHookCompat hIter
        have hCast : Jvm.evalCheckCast h jh "com/alexvanyo/composelife/database/CellState"
            (.ext (.dbCellState rid)) = some (.ext (.dbCellState rid)) :=
          ps_evalCheckCast_ext hh.toPsBaseHookCompat jh _ _ _ rfl
        have hGetFile : Jvm.stepInvokeVirtualGeneric h ⟨80, [.ext (.dbCellState rid)], locs1, jh, hp1⟩
            "com/alexvanyo/composelife/database/CellState" "getSerializedCellStateFile" "()Ljava/lang/String;" =
            .inl (some ⟨81, [.null], locs1, jh, hp1⟩) := by
          have hRow1 : hp1.getDbCellState? rid = some row := by
            simpa [hp1, DataHeap.getDbCellState?, DataHeap.setIter] using hRow
          simpa [hFile] using ps_invokeVirtual_getSerializedCellStateFile hh hRow1
        conv => lhs; rw [ps_prune2_drop64]
        rw [ps_step_aload, hLoc12, Jvm.runJvmResFast_invokeinterface_step h hHasNext,
          Jvm.runJvmResFast_ifeq_fallthrough h (by rfl),
          ps_step_aload, hLoc12, Jvm.runJvmResFast_invokeinterface_step h hNext,
          ps_step_astore, ps_step_aload, ps_setLocal_self,
          ps_step_astore, ps_step_iconst, ps_step_istore, ps_step_aload,
          ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
          ps_step_checkcast hCast,
          ps_step_astore, ps_step_iconst, ps_step_istore, ps_step_aload,
          ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
          Jvm.runJvmResFast_invokevirtual_step h hGetFile,
          ps_step_dup, ps_step_ifnull_branch, ps_prune2_drop91, ps_step_pop, ps_step_nop,
          Jvm.runJvmResFast_goto]
      have hIH := ih acc f1 (by simp at hFuel; omega) locs1 hp1
        (by simp [locs1, setLocal, hLoc12])
        (by simp [locs1, setLocal, hLoc8])
        (fun p hp' => by simpa [hp1, DataHeap.getDbCellState?, DataHeap.setIter] using hDbTl p hp')
        (ps_getIter_setIter_self hp iid0 _)
        (by simpa [hp1, DataHeap.getList, DataHeap.setIter] using hList)
      rcases hIH with ⟨fuel', locs', iters', lists', hF', hL12', hL22', hList', hRun'⟩
      have hHpEq : { hp1 with iters := iters', lists := lists' } = { hp with iters := iters', lists := lists' } := by
        simp [hp1, DataHeap.setIter]
      refine ⟨fuel', locs', iters', lists', by simp at hF' ⊢; omega,
        fun k hk => by
          rw [hL12' k hk]
          simp [locs1, setLocal, show k ≠ 17 by omega, show k ≠ 16 by omega,
            show k ≠ 15 by omega, show k ≠ 14 by omega, show k ≠ 13 by omega],
        by rw [hL22']; simp [locs1, setLocal],
        by rw [← hHpEq]; simpa [hFile] using hList',
        by rw [hStep, hRun', hHpEq]⟩
    | some relStr =>
      obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 29 := ⟨fuel - 29, by simp at hFuel; omega⟩
      let hp0' : DataHeap := hp.setIter iid0 (tl.map (fun p => .ext (.dbCellState p.1)))
      let hp1 : DataHeap := hp0'.setList lid1 (acc ++ [.str relStr])
      let locs1 : Nat → DataVal :=
        setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs
          13 (.ext (.dbCellState rid))) 14 (.ext (.dbCellState rid))) 15 (.i32 0))
          16 (.ext (.dbCellState rid))) 17 (.i32 0)) 18 (.str relStr)) 19 (.i32 0)
      have hStep :
          Jvm.runJvmResFast h (f1 + 29)
            CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 64
            (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 64)
            ⟨64, [], locs, jh, hp⟩ =
          Jvm.runJvmResFast h f1
            CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 64
            (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 64)
            ⟨64, [], locs1, jh, hp1⟩ := by
        let locs0 : Nat → DataVal :=
          setLocal (setLocal (setLocal (setLocal (setLocal locs 13 (.ext (.dbCellState rid)))
            14 (.ext (.dbCellState rid))) 15 (.i32 0)) 16 (.ext (.dbCellState rid))) 17 (.i32 0)
        have hHasNext : Jvm.stepInvokeInterfaceGeneric h ⟨65, [.ext (.iterRef iid0)], locs, jh, hp⟩
            "java/util/Iterator" "hasNext" "()Z" =
            .inl (some ⟨66, [.i32 1], locs, jh, hp⟩) :=
          ps_invokeInterface_hasNext_cons hh.toPsBaseHookCompat hIter
        have hNext : Jvm.stepInvokeInterfaceGeneric h ⟨68, [.ext (.iterRef iid0)], locs, jh, hp⟩
            "java/util/Iterator" "next" "()Ljava/lang/Object;" =
            .inl (some ⟨69, [.ext (.dbCellState rid)], locs, jh, hp0'⟩) :=
          ps_invokeInterface_next_cons hh.toPsBaseHookCompat hIter
        have hCast : Jvm.evalCheckCast h jh "com/alexvanyo/composelife/database/CellState"
            (.ext (.dbCellState rid)) = some (.ext (.dbCellState rid)) :=
          ps_evalCheckCast_ext hh.toPsBaseHookCompat jh _ _ _ rfl
        have hGetFile : Jvm.stepInvokeVirtualGeneric h ⟨80, [.ext (.dbCellState rid)], locs0, jh, hp0'⟩
            "com/alexvanyo/composelife/database/CellState" "getSerializedCellStateFile" "()Ljava/lang/String;" =
            .inl (some ⟨81, [.str relStr], locs0, jh, hp0'⟩) := by
          have hRow0 : hp0'.getDbCellState? rid = some row := by
            simpa [hp0', DataHeap.getDbCellState?, DataHeap.setIter] using hRow
          simpa [hFile] using ps_invokeVirtual_getSerializedCellStateFile hh hRow0
        have hLoc08 : locs0 8 = .heapRef arrAddr := by
          simp [locs0, setLocal, hLoc8]
        have hAdd : Jvm.stepInvokeInterfaceGeneric h ⟨88, [.str relStr, .heapRef arrAddr], locs1, jh, hp0'⟩
            "java/util/Collection" "add" "(Ljava/lang/Object;)Z" =
            .inl (some ⟨89, [.i32 1], locs1, jh, hp1⟩) :=
          ps_invokeInterface_collection_add hh.toPsBaseHookCompat hArr hLidNat
            (by simpa [hp0', DataHeap.getList, DataHeap.setIter] using hList)
        conv => lhs; rw [ps_prune2_drop64]
        rw [ps_step_aload, hLoc12, Jvm.runJvmResFast_invokeinterface_step h hHasNext,
          Jvm.runJvmResFast_ifeq_fallthrough h (by rfl),
          ps_step_aload, hLoc12, Jvm.runJvmResFast_invokeinterface_step h hNext,
          ps_step_astore, ps_step_aload, ps_setLocal_self,
          ps_step_astore, ps_step_iconst, ps_step_istore, ps_step_aload,
          ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
          ps_step_checkcast hCast,
          ps_step_astore, ps_step_iconst, ps_step_istore, ps_step_aload,
          ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
          Jvm.runJvmResFast_invokevirtual_step h hGetFile,
          ps_step_dup, ps_step_ifnull_fallthrough rfl,
          ps_step_astore, ps_step_iconst, ps_step_istore, ps_step_aload,
          ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), hLoc08,
          ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
          Jvm.runJvmResFast_invokeinterface_step h hAdd,
          ps_step_pop, Jvm.runJvmResFast_goto, ps_prune2_drop92, ps_step_nop, Jvm.runJvmResFast_goto]
      have hIH := ih (acc ++ [.str relStr]) f1 (by simp at hFuel; omega) locs1 hp1
        (by simp [locs1, setLocal, hLoc12])
        (by simp [locs1, setLocal, hLoc8])
        (fun p hp' => by simpa [hp1, hp0', DataHeap.getDbCellState?, DataHeap.setIter, DataHeap.setList] using hDbTl p hp')
        (by simpa [hp1, hp0', DataHeap.getIter, DataHeap.setList] using ps_getIter_setIter_self hp iid0 _)
        (ps_getList_setList_self _ lid1 _)
      rcases hIH with ⟨fuel', locs', iters', lists', hF', hL12', hL22', hList', hRun'⟩
      have hHpEq : { hp1 with iters := iters', lists := lists' } = { hp with iters := iters', lists := lists' } := by
        simp [hp1, hp0', DataHeap.setIter, DataHeap.setList]
      refine ⟨fuel', locs', iters', lists', by simp at hF' ⊢; omega,
        fun k hk => by
          rw [hL12' k hk]
          simp [locs1, setLocal, show k ≠ 19 by omega, show k ≠ 18 by omega,
            show k ≠ 17 by omega, show k ≠ 16 by omega, show k ≠ 15 by omega,
            show k ≠ 14 by omega, show k ≠ 13 by omega],
        by rw [hL22']; simp [locs1, setLocal],
        by rw [← hHpEq]; simpa [hFile, List.append_assoc] using hList',
        by rw [hStep, hRun', hHpEq]⟩

/-! #### Loop 2 & Full Execution of `pruneUnusedAutosavedCellStates` -/

theorem ps_jvmHeap_set_set {Ext : Type} (jh : Jvm.JvmHeap Ext) (a : Nat)
    (o1 o2 : Jvm.HeapObj Ext) :
    (jh.set a o1).set a o2 = jh.set a o2 := by
  rcases jh with ⟨objs, statics⟩
  simp only [Jvm.JvmHeap.set]
  by_cases hlt : a < objs.size
  · simp [hlt, Array.set_set]
  · simp [hlt]

theorem ps_step_newClass {h : Jvm.JvmHooks DataExt DataHeap} (hh : PsBaseHookCompat h)
    {f pc pc0 : Nat} {cls : String} {prog rest : List JvmInstr} {stk : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hNotSb : (cls == "java/lang/StringBuilder") = false := by rfl) :
    Jvm.runJvmResFast h (f + 1) prog pc (.newClass cls :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest
        ⟨pc + 1, .heapRef jh.objects.size :: stk, locs, (jh.allocFast (.instance cls [])).2, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) (by
    unfold Jvm.stepInstr; dsimp only; rw [hNotSb]; simp only [Bool.false_eq_true, ↓reduceIte, hh.stepNewClass_eq]; rfl) rfl

private theorem ps_step_tableswitch_0 {h : Jvm.JvmHooks DataExt DataHeap} {f1 pc : Nat}
    {t0 : Nat} {ts : List Nat} {defT : Nat} {prog rest : List JvmInstr}
    {pc0 : Nat} {s : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f1 + 1) prog pc (.tableswitch 0 (t0 :: ts) defT :: rest)
        ⟨pc0, .i32 0 :: s, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f1 prog t0 (prog.drop t0) ⟨t0, s, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons h f1 prog pc (.tableswitch 0 (t0 :: ts) defT) rest _ rfl,
    Jvm.evalResBranchInstrCons_tableswitch]
  simp [Jvm.tableswitchTarget]

-- Additional opaque bytecode slices of `pruneUnusedAutosavedCellStates$2.invokeSuspend`
theorem ps_prune2_drop0 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog =
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$0" "Ljava/lang/Object;" ::
    .checkcast "kotlinx/coroutines/CoroutineScope" ::
    .astore 2 ::
    .invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;" ::
    .astore 22 ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "label" "I" ::
    .tableswitch 0 [9, 36, 130, 234, 354] 427 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 9 := by
  jvm_rfl

theorem ps_prune2_drop9 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 9 =
    .aload 1 ::
    .invokestatic "kotlin/ResultKt" "throwOnFailure" "(Ljava/lang/Object;)V" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "this$0" "Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;" ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getClock$p" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lkotlin/time/Clock;" ::
    .invokeinterface "kotlin/time/Clock" "now" "()Lkotlin/time/Instant;" ::
    .astore 3 ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "this$0" "Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;" ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getCellStateQueriesWrapper$p" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper;" ::
    .aload 0 ::
    .checkcast "kotlin/coroutines/Continuation" ::
    .aload 0 :: .aload 2 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$0" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 3 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$1" "Ljava/lang/Object;" ::
    .aload 0 :: .iconst 1 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "label" "I" ::
    .invokevirtual "com/alexvanyo/composelife/database/CellStateQueriesWrapper" "getAutosavedCellStates" "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .dup :: .aload 22 :: .if_acmpne 43 :: .aload 22 :: .areturn ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 36 := by
  jvm_rfl

theorem ps_prune2_drop43 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 43 =
    .checkcast "java/lang/Iterable" ::
    .astore 5 :: .nop :: .iconst 0 :: .istore 6 :: .aload 5 :: .astore 7 ::
    .newClass "java/util/ArrayList" :: .dup ::
    .invokespecial "java/util/ArrayList" "<init>" "()V" ::
    .checkcast "java/util/Collection" ::
    .astore 8 :: .iconst 0 :: .istore 9 :: .aload 7 :: .astore 10 ::
    .iconst 0 :: .istore 11 :: .aload 10 ::
    .invokeinterface "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;" ::
    .astore 12 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 64 := by
  jvm_rfl

theorem ps_prune2_drop94 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 94 =
    .nop :: .aload 8 :: .checkcast "java/util/List" :: .nop :: .checkcast "java/lang/Iterable" ::
    .invokestatic "kotlin/collections/CollectionsKt" "toSet" "(Ljava/lang/Iterable;)Ljava/util/Set;" ::
    .astore 4 :: .nop ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "this$0" "Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;" ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getFileSystem$p" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "this$0" "Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;" ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getPersistedDataPath" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lokio/Path;" ::
    .ldcStr "AutosavedCellStates" ::
    .invokevirtual "okio/Path" "resolve" "(Ljava/lang/String;)Lokio/Path;" ::
    .aload 0 :: .checkcast "kotlin/coroutines/Continuation" ::
    .aload 0 :: .aload 2 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$0" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 3 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$1" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 4 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$2" "Ljava/lang/Object;" ::
    .aload 0 :: .iconst 2 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "label" "I" ::
    .invokeinterface "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "listOrNull" "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .dup :: .aload 22 :: .if_acmpne 141 :: .aload 22 :: .areturn ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 130 := by
  jvm_rfl

theorem ps_prune2_drop141 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 141 =
    .checkcast "java/util/List" :: .dup :: .ifnonnull 146 :: .pop ::
    .invokestatic "kotlin/collections/CollectionsKt" "emptyList" "()Ljava/util/List;" ::
    .checkcast "java/lang/Iterable" :: .astore 5 ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "this$0" "Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;" ::
    .astore 6 ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "$maxAge" "J" ::
    .lstore 7 :: .nop :: .iconst 0 :: .istore 9 ::
    .aload 5 :: .instanceof "java/util/Collection" :: .ifeq 166 ::
    .aload 5 :: .checkcast "java/util/Collection" ::
    .invokeinterface "java/util/Collection" "isEmpty" "()Z" :: .ifeq 166 ::
    .iconst 1 :: .goto 425 ::
    .aload 5 :: .invokeinterface "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;" ::
    .astore 10 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 169 := by
  jvm_rfl

theorem ps_prune2_drop146 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 146 =
    .checkcast "java/lang/Iterable" :: .astore 5 ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "this$0" "Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;" ::
    .astore 6 ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "$maxAge" "J" ::
    .lstore 7 :: .nop :: .iconst 0 :: .istore 9 ::
    .aload 5 :: .instanceof "java/util/Collection" :: .ifeq 166 ::
    .aload 5 :: .checkcast "java/util/Collection" ::
    .invokeinterface "java/util/Collection" "isEmpty" "()Z" :: .ifeq 166 ::
    .iconst 1 :: .goto 425 ::
    .aload 5 :: .invokeinterface "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;" ::
    .astore 10 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 169 := by
  jvm_rfl

theorem ps_prune2_drop166 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 166 =
    .aload 5 :: .invokeinterface "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;" ::
    .astore 10 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 169 := by
  jvm_rfl

theorem ps_prune2_drop169 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 169 =
    .aload 10 :: .invokeinterface "java/util/Iterator" "hasNext" "()Z" :: .ifeq 424 ::
    .aload 10 :: .invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;" ::
    .astore 11 :: .aload 11 :: .checkcast "okio/Path" :: .astore 12 ::
    .iconst 0 :: .istore 13 :: .nop ::
    .aload 4 :: .aload 12 :: .aload 6 ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getPersistedDataPath" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lokio/Path;" ::
    .invokevirtual "okio/Path" "relativeTo" "(Lokio/Path;)Lokio/Path;" ::
    .invokevirtual "okio/Path" "toString" "()Ljava/lang/String;" ::
    .invokeinterface "java/util/Set" "contains" "(Ljava/lang/Object;)Z" ::
    .ifne 397 ::
    .aload 6 ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getFileSystem$p" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;" ::
    .aload 12 :: .aload 0 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 193 := by
  jvm_rfl

theorem ps_prune2_drop193 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 193 =
    .aload 0 :: .aload 2 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$0" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 3 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$1" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 4 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$2" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 5 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$3" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 6 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$4" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 10 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$5" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 11 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$6" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 12 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$7" "Ljava/lang/Object;" ::
    .aload 0 :: .aconstNull ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$8" "Ljava/lang/Object;" ::
    .aload 0 :: .lload 7 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "J$0" "J" ::
    .aload 0 :: .iconst 3 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "label" "I" ::
    .invokeinterface "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "metadata" "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .dup :: .aload 22 :: .if_acmpne 272 :: .aload 22 :: .areturn ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 234 := by
  jvm_rfl

theorem ps_prune2_drop272 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 272 =
    .checkcast "okio/FileMetadata" ::
    .invokevirtual "okio/FileMetadata" "getLastModifiedAtMillis" "()Ljava/lang/Long;" ::
    .astore 14 :: .aload 14 :: .ifnull 296 ::
    .aload 14 :: .astore 15 ::
    .getstatic "kotlin/time/Instant" "Companion" "Lkotlin/time/Instant$Companion;" ::
    .astore 16 :: .aload 15 :: .checkcast "java/lang/Number" ::
    .invokevirtual "java/lang/Number" "longValue" "()J" ::
    .lstore 17 :: .iconst 0 :: .istore 19 ::
    .aload 16 :: .lload 17 ::
    .invokevirtual "kotlin/time/Instant$Companion" "fromEpochMilliseconds" "(J)Lkotlin/time/Instant;" ::
    .nop :: .astore 20 :: .aload 20 :: .ifnull 296 :: .aload 20 :: .goto 297 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 296 := by
  jvm_rfl

theorem ps_prune2_drop296 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 296 =
    .aload 3 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 297 := by
  jvm_rfl

theorem ps_prune2_drop297 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 297 =
    .astore 21 :: .aload 3 :: .aload 21 ::
    .invokevirtual "kotlin/time/Instant" "minus-UwyO8pc" "(Lkotlin/time/Instant;)J" ::
    .lload 7 ::
    .invokestatic "kotlin/time/Duration" "compareTo-LRDsOJo" "(JJ)I" ::
    .ifle 397 ::
    .aload 6 ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getFileSystem$p" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;" ::
    .aload 12 :: .iconst 0 :: .aload 0 :: .iconst 2 :: .aconstNull ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 311 := by
  jvm_rfl

theorem ps_prune2_drop311 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 311 =
    .aload 0 :: .aload 2 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$0" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 3 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$1" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 4 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$2" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 5 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$3" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 6 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$4" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 10 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$5" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 11 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$6" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 12 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$7" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 21 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "L$8" "Ljava/lang/Object;" ::
    .aload 0 :: .lload 7 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "J$0" "J" ::
    .aload 0 :: .iconst 4 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "label" "I" ::
    .invokestatic "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "delete$default" "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;" ::
    .dup :: .aload 22 :: .if_acmpne 396 :: .aload 22 :: .areturn ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 354 := by
  jvm_rfl

theorem ps_prune2_drop396 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 396 =
    .pop ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 397 := by
  jvm_rfl

theorem ps_prune2_drop397 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 397 =
    .iconst 1 :: .istore 21 :: .goto 415 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 400 := by
  jvm_rfl

theorem ps_prune2_drop415 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 415 =
    .iload 21 :: .ifeq 419 :: .iconst 1 :: .goto 420 :: .iconst 0 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 420 := by
  jvm_rfl

theorem ps_prune2_drop420 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 420 =
    .nop :: .ifne 169 :: .iconst 0 :: .goto 425 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 424 := by
  jvm_rfl

private theorem ps_prune2_drop424 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 424 =
    .iconst 1 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 425 := by
  jvm_rfl

theorem ps_prune2_drop425 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 425 =
    .invokestatic "kotlin/coroutines/jvm/internal/Boxing" "boxBoolean" "(Z)Ljava/lang/Boolean;" ::
    .areturn ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 427 := by
  jvm_rfl

-- Reusable static/virtual/interface step lemmas (avoiding `simp` over large string matchers)
private theorem ps_invokeStatic_base {h : Jvm.JvmHooks DataExt DataHeap} (hh : PsPrune2HookCompat h)
    {st : DataState} {cls m d : String}
    (h1 : cls ≠ "kotlinx/coroutines/BuildersKt")
    (h2 : cls ≠ "com/alexvanyo/composelife/data/CellStateRepositoryImplKt")
    (h3 : m ≠ "access$saveSaveableCellState-Ut4daYg")
    (h4 : m ≠ "pruneUnusedAutosavedCellStates-VtjQ1oo$default")
    (hNotStd : Jvm.stepInvokeStaticGeneric h st cls m d = h.stepInvokeStatic st cls m d) :
    Jvm.stepInvokeStaticGeneric h st cls m d = dataStepInvokeStatic st cls m d := by
  rw [hNotStd, hh.stepInvokeStatic_base st cls m d h1 h2 h3 h4]

theorem ps_invokeStatic_spilling {h : Jvm.JvmHooks DataExt DataHeap} (hh : PsPrune2HookCompat h)
    {pc : Nat} {v : DataVal} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.stepInvokeStaticGeneric h ⟨pc, v :: stk, locs, jh, hp⟩
      "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, .null :: stk, locs, jh, hp⟩) := by
  have hS := hh.stepInvokeStatic_base ⟨pc, v :: stk, locs, jh, hp⟩
    "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;"
    (by decide) (by decide) (by decide) (by decide)
  change h.stepInvokeStatic _ _ _ _ = _
  rw [hS]; rfl

theorem ps_invokeStatic_getSuspended {h : Jvm.JvmHooks DataExt DataHeap} (hh : PsPrune2HookCompat h)
    {pc : Nat} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.stepInvokeStaticGeneric h ⟨pc, stk, locs, jh, hp⟩
      "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, .ext .coroutineSuspended :: stk, locs, jh, hp⟩) := by
  have hS := hh.stepInvokeStatic_base ⟨pc, stk, locs, jh, hp⟩
    "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;"
    (by decide) (by decide) (by decide) (by decide)
  change h.stepInvokeStatic _ _ _ _ = _
  rw [hS]; rfl

theorem ps_invokeStatic_throwOnFailure_unit {h : Jvm.JvmHooks DataExt DataHeap} (hh : PsPrune2HookCompat h)
    {pc : Nat} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.stepInvokeStaticGeneric h ⟨pc, .ext .unit :: stk, locs, jh, hp⟩
      "kotlin/ResultKt" "throwOnFailure" "(Ljava/lang/Object;)V" =
      .inl (some ⟨pc + 1, stk, locs, jh, hp⟩) := by
  have hS := hh.stepInvokeStatic_base ⟨pc, .ext .unit :: stk, locs, jh, hp⟩
    "kotlin/ResultKt" "throwOnFailure" "(Ljava/lang/Object;)V"
    (by decide) (by decide) (by decide) (by decide)
  change h.stepInvokeStatic _ _ _ _ = _
  rw [hS]; rfl

theorem ps_invokeStatic_boxBoolean {h : Jvm.JvmHooks DataExt DataHeap} (hh : PsPrune2HookCompat h)
    {pc : Nat} {b : UInt32} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.stepInvokeStaticGeneric h ⟨pc, .i32 b :: stk, locs, jh, hp⟩
      "kotlin/coroutines/jvm/internal/Boxing" "boxBoolean" "(Z)Ljava/lang/Boolean;" =
      .inl (some ⟨pc + 1, .boxedBool (b != 0) :: stk, locs, jh, hp⟩) := by
  have hS := hh.stepInvokeStatic_base ⟨pc, .i32 b :: stk, locs, jh, hp⟩
    "kotlin/coroutines/jvm/internal/Boxing" "boxBoolean" "(Z)Ljava/lang/Boolean;"
    (by decide) (by decide) (by decide) (by decide)
  change h.stepInvokeStatic _ _ _ _ = _
  rw [hS]; rfl

theorem ps_invokeStatic_accessGetPersistedDataPath {h : Jvm.JvmHooks DataExt DataHeap}
    (hh : PsPrune2HookCompat h) {pc repoAddr : Nat} {stk : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hLazy : hp.lazyValues.find? (fun p => p.1 == 0) = some (0, .ext (.okioPath psBasePath))) :
    Jvm.stepInvokeStaticGeneric h ⟨pc, .heapRef repoAddr :: stk, locs, jh, hp⟩
      "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getPersistedDataPath"
      "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lokio/Path;" =
      .inl (some ⟨pc + 1, .ext (.okioPath psBasePath) :: stk, locs, jh, hp⟩) := by
  have hS := hh.stepInvokeStatic_base ⟨pc, .heapRef repoAddr :: stk, locs, jh, hp⟩
    "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getPersistedDataPath"
    "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lokio/Path;"
    (by decide) (by decide) (by decide) (by decide)
  have hRead : jh.readField? (.heapRef repoAddr) "persistedDataPath$delegate" = some (.ext (.lazyRef 0)) := by
    rw [ps_readField?_of_get? hRepo.1]; rfl
  change h.stepInvokeStatic _ _ _ _ = _
  rw [hS]
  change (match jh.readField? (.heapRef repoAddr) "persistedDataPath$delegate" with
    | some (.ext (.lazyRef lid)) =>
      match hp.lazyValues.find? (fun (p : Nat × DataVal) => p.1 == lid) with
      | some (_, v) => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (v :: stk) locs jh hp))
      | none => Sum.inr none
    | _ => Sum.inr none) = _
  rw [hRead]; dsimp only; rw [hLazy]

theorem ps_invokeStatic_accessGetFileSystem {h : Jvm.JvmHooks DataExt DataHeap}
    (hh : PsPrune2HookCompat h) {pc repoAddr : Nat} {stk : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr) :
    Jvm.stepInvokeStaticGeneric h ⟨pc, .heapRef repoAddr :: stk, locs, jh, hp⟩
      "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getFileSystem$p"
      "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;" =
      .inl (some ⟨pc + 1, .ext (.fileSystem 0) :: stk, locs, jh, hp⟩) := by
  have hS := hh.stepInvokeStatic_base ⟨pc, .heapRef repoAddr :: stk, locs, jh, hp⟩
    "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getFileSystem$p"
    "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;"
    (by decide) (by decide) (by decide) (by decide)
  have hRead : jh.readField? (.heapRef repoAddr) "fileSystem" = some (.ext (.fileSystem 0)) := by
    rw [ps_readField?_of_get? hRepo.1]; rfl
  change h.stepInvokeStatic _ _ _ _ = _
  rw [hS]
  change (match jh.readField? (.heapRef repoAddr) "fileSystem" with
    | some v => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (v :: stk) locs jh hp))
    | none => Sum.inr none) = _
  rw [hRead]

theorem ps_invokeStatic_accessGetClock {h : Jvm.JvmHooks DataExt DataHeap}
    (hh : PsPrune2HookCompat h) {pc repoAddr : Nat} {stk : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr) :
    Jvm.stepInvokeStaticGeneric h ⟨pc, .heapRef repoAddr :: stk, locs, jh, hp⟩
      "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getClock$p"
      "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lkotlin/time/Clock;" =
      .inl (some ⟨pc + 1, .ext (.clock 0) :: stk, locs, jh, hp⟩) := by
  have hS := hh.stepInvokeStatic_base ⟨pc, .heapRef repoAddr :: stk, locs, jh, hp⟩
    "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getClock$p"
    "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lkotlin/time/Clock;"
    (by decide) (by decide) (by decide) (by decide)
  have hRead : jh.readField? (.heapRef repoAddr) "clock" = some (.ext (.clock 0)) := by
    rw [ps_readField?_of_get? hRepo.1]; rfl
  change h.stepInvokeStatic _ _ _ _ = _
  rw [hS]
  change (match jh.readField? (.heapRef repoAddr) "clock" with
    | some v => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (v :: stk) locs jh hp))
    | none => Sum.inr none) = _
  rw [hRead]

theorem ps_invokeStatic_accessGetCellStateQueries {h : Jvm.JvmHooks DataExt DataHeap}
    (hh : PsPrune2HookCompat h) {pc repoAddr : Nat} {stk : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr) :
    Jvm.stepInvokeStaticGeneric h ⟨pc, .heapRef repoAddr :: stk, locs, jh, hp⟩
      "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getCellStateQueriesWrapper$p"
      "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper;" =
      .inl (some ⟨pc + 1, .ext (.cellStateQueriesWrapper 0) :: stk, locs, jh, hp⟩) := by
  have hS := hh.stepInvokeStatic_base ⟨pc, .heapRef repoAddr :: stk, locs, jh, hp⟩
    "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getCellStateQueriesWrapper$p"
    "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper;"
    (by decide) (by decide) (by decide) (by decide)
  have hRead : jh.readField? (.heapRef repoAddr) "cellStateQueriesWrapper" =
      some (.ext (.cellStateQueriesWrapper 0)) := by
    rw [ps_readField?_of_get? hRepo.1]; rfl
  change h.stepInvokeStatic _ _ _ _ = _
  rw [hS]
  change (match jh.readField? (.heapRef repoAddr) "cellStateQueriesWrapper" with
    | some v => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (v :: stk) locs jh hp))
    | none => Sum.inr none) = _
  rw [hRead]

private theorem ps_prune2_loop2_tail397 (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h)
    {f : Nat} {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f + 9)
      CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 397
      (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 397)
      ⟨397, [], locs, jh, hp⟩ =
    Jvm.runJvmResFast h f
      CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 169
      (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 169)
      ⟨169, [], setLocal locs 21 (.i32 1), jh, hp⟩ := by
  haveI : Jvm.HasDefaultIsZero h := ⟨hh.isZero?_eq⟩
  conv => lhs; rw [ps_prune2_drop397]
  rw [ps_step_iconst, ps_step_istore, Jvm.runJvmResFast_goto, ps_prune2_drop415,
    ps_step_iload, ps_setLocal_self, Jvm.runJvmResFast_ifeq_fallthrough h (by rfl),
    ps_step_iconst, Jvm.runJvmResFast_goto, ps_prune2_drop420, ps_step_nop,
    Jvm.runJvmResFast_ifne_branch h (by rfl)]

private theorem ps_step_putfield_set {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 addr : Nat}
    {cls field desc objCls : String} {fields fields0 : List (String × DataVal)}
    {prog rest : List JvmInstr} {v : DataVal} {stk : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hget : jh.get? addr = some (.instance objCls fields0))
    (hsub : (objCls == cls || h.isSubtypeOf objCls cls) = true)
    (hvn : Jvm.narrowForFieldDesc desc v = v := by rfl) :
    Jvm.runJvmResFast h (f + 1) prog pc (.putfield cls field desc :: rest)
        ⟨pc0, v :: .heapRef addr :: stk, locs, jh.set addr (.instance objCls fields), hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest
        ⟨pc + 1, stk, locs,
          jh.set addr (.instance objCls ((field, v) :: fields.filter (fun (fn, _) => fn != field))), hp⟩ := by
  have hget' : (jh.set addr (.instance objCls fields)).get? addr = some (.instance objCls fields) :=
    Jvm.jvmHeap_get?_set_self hget
  rw [ps_step_putfield hget' hsub hvn, ps_jvmHeap_set_set]

private theorem ps_prune2_spill_193 (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h)
    {f fnAddr : Nat} {fnFields : List (String × DataVal)}
    {p : String} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hLoc0 : locs 0 = .heapRef fnAddr)
    (hLoc22 : locs 22 = .ext .coroutineSuspended)
    (hFn : jh.get? fnAddr = some (.instance clsPrune2 fnFields))
    (hFile : hp.findFile? p = some fileRec) :
    ∃ fnFields',
      Jvm.runJvmResFast h (f + 39)
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 193
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 193)
        ⟨193, .heapRef fnAddr :: .ext (.okioPath p) :: .ext (.fileSystem 0) :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 272
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 272)
        ⟨272, .ext (.fileMetadata fileRec.lastModMs? fileRec.isDir) :: stk, locs,
          jh.set fnAddr (.instance clsPrune2 fnFields'), hp⟩ := by
  have hSub : (clsPrune2 == "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" ||
      h.isSubtypeOf clsPrune2 "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2") = true := by
    simp [clsPrune2]
  have hMeta : ∀ jh',
      Jvm.stepInvokeInterfaceGeneric h
        ⟨228, .heapRef fnAddr :: .ext (.okioPath p) :: .ext (.fileSystem 0) :: stk, locs, jh', hp⟩
        "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "metadata"
        "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some ⟨229, .ext (.fileMetadata fileRec.lastModMs? fileRec.isDir) :: stk, locs, jh', hp⟩) := by
    intro jh'
    change h.stepInvokeInterface _ _ _ _ = _
    rw [hh.stepInvokeInterface_eq]
    change Sum.inl (some (Jvm.JvmState.mk 229
      (.ext (match hp.findFile? p with | some f => .fileMetadata f.lastModMs? f.isDir | none => .fileMetadata none false) :: stk)
      locs jh' hp)) = _
    rw [hFile]
  have hNeSusp : Jvm.JvmVal.refEq? h.beqRefExt
      (.ext (.fileMetadata fileRec.lastModMs? fileRec.isDir)) (.ext .coroutineSuspended)
      h.extDisjointFromHeap = some false := by
    rw [hh.beqRefExt_eq]; rfl
  apply Exists.intro
  conv => lhs; rw [ps_prune2_drop193]
  rw [ps_step_aload, hLoc0, ps_step_aload, ps_step_putfield hFn hSub,
    ps_step_aload, hLoc0, ps_step_aload, ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_aload, ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_aload, Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_spilling hh),
    ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_aload, ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_aload, ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_aload, Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_spilling hh),
    ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_aload, ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_aconstNull, ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_lload, ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_iconst, ps_step_putfield_set hFn hSub,
    Jvm.runJvmResFast_invokeinterface_step h (hMeta _),
    ps_step_dup, ps_step_aload, hLoc22, ps_step_if_acmpne_branch hNeSusp]

private theorem ps_prune2_spill_311 (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h)
    {f fnAddr : Nat} {fnFields : List (String × DataVal)}
    {p : String} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hLoc0 : locs 0 = .heapRef fnAddr)
    (hLoc22 : locs 22 = .ext .coroutineSuspended)
    (hFn : jh.get? fnAddr = some (.instance clsPrune2 fnFields)) :
    ∃ fnFields',
      Jvm.runJvmResFast h (f + 41)
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 311
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 311)
        ⟨311, .null :: .i32 2 :: .heapRef fnAddr :: .i32 0 :: .ext (.okioPath p) :: .ext (.fileSystem 0) :: stk,
          locs, jh, hp⟩ =
      Jvm.runJvmResFast h f
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 396
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 396)
        ⟨396, .ext .unit :: stk, locs,
          jh.set fnAddr (.instance clsPrune2 fnFields'),
          { hp with
            files := hp.files.filter (fun x => x.path != p)
            deletedPaths := p :: hp.deletedPaths }⟩ := by
  have hSub : (clsPrune2 == "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" ||
      h.isSubtypeOf clsPrune2 "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2") = true := by
    simp [clsPrune2]
  have hDel : ∀ jh',
      Jvm.stepInvokeStaticGeneric h
        ⟨348, .null :: .i32 2 :: .heapRef fnAddr :: .i32 0 :: .ext (.okioPath p) :: .ext (.fileSystem 0) :: stk,
          locs, jh', hp⟩
        "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "delete$default"
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;" =
      .inl (some ⟨349, .ext .unit :: stk, locs, jh',
        { hp with files := hp.files.filter (fun x => x.path != p), deletedPaths := p :: hp.deletedPaths }⟩) := by
    intro jh'
    have hS := hh.stepInvokeStatic_base
      ⟨348, .null :: .i32 2 :: .heapRef fnAddr :: .i32 0 :: .ext (.okioPath p) :: .ext (.fileSystem 0) :: stk,
        locs, jh', hp⟩
      "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "delete$default"
      "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;"
      (by decide) (by decide) (by decide) (by decide)
    change h.stepInvokeStatic _ _ _ _ = _
    rw [hS]; rfl
  have hNeSusp : Jvm.JvmVal.refEq? h.beqRefExt (.ext .unit) (.ext .coroutineSuspended)
      h.extDisjointFromHeap = some false := by
    rw [hh.beqRefExt_eq]; rfl
  apply Exists.intro
  conv => lhs; rw [ps_prune2_drop311]
  rw [ps_step_aload, hLoc0, ps_step_aload, ps_step_putfield hFn hSub,
    ps_step_aload, hLoc0, ps_step_aload, ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_aload, ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_aload, Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_spilling hh),
    ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_aload, ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_aload, ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_aload, Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_spilling hh),
    ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_aload, Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_spilling hh),
    ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_aload, Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_spilling hh),
    ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_lload, ps_step_putfield_set hFn hSub,
    ps_step_aload, hLoc0, ps_step_iconst, ps_step_putfield_set hFn hSub,
    Jvm.runJvmResFast_invokestatic_step h (hDel _),
    ps_step_dup, ps_step_aload, hLoc22, ps_step_if_acmpne_branch hNeSusp]

private theorem ps_prune2_loop2 (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h)
    (refPaths : List String) (clockNowMs maxAge : UInt64)
    (sid iid1 repoAddr fnAddr : Nat) (hNeAddr : repoAddr ≠ fnAddr)
    (rem : List HeapFileRec) (fuel : Nat) (hFuel : 165 * rem.length + 10 ≤ fuel)
    (locs : Nat → DataVal) (jh : Jvm.JvmHeap DataExt) (hp : DataHeap)
    (fnFields : List (String × DataVal))
    (hLoc0 : locs 0 = .heapRef fnAddr)
    (hLoc3 : locs 3 = .ext (.instant clockNowMs))
    (hLoc4 : locs 4 = .ext (.setRef sid))
    (hLoc6 : locs 6 = .heapRef repoAddr)
    (hLoc7 : locs 7 = .i64 maxAge)
    (hLoc10 : locs 10 = .ext (.iterRef iid1))
    (hLoc22 : locs 22 = .ext .coroutineSuspended)
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hFn : jh.get? fnAddr = some (.instance clsPrune2 fnFields))
    (hLazy : hp.lazyValues.find? (fun p => p.1 == 0) = some (0, .ext (.okioPath psBasePath)))
    (hSet : hp.getSet sid = refPaths.map Jvm.JvmVal.str)
    (hIter : hp.getIter iid1 = rem.map (fun f => .ext (.okioPath f.path)))
    (hRemNodup : (rem.map (·.path)).Nodup)
    (hRemIn : ∀ f ∈ rem, hp.findFile? f.path = some f) :
    ∃ endSt iters',
      Jvm.runJvmResFast h fuel
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 169
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 169)
        ⟨169, [], locs, jh, hp⟩ = some (.boxedBool true, endSt) ∧
      PsRepoOnJvmHeap endSt.jvmHeap repoAddr ∧
      endSt.heap = { hp with
        iters := iters'
        files := (psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks rem hp.files hp.deletedPaths).1
        deletedPaths := (psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks rem hp.files hp.deletedPaths).2 } := by
  haveI : Jvm.HasDefaultIsZero h := ⟨hh.isZero?_eq⟩
  induction rem generalizing fuel locs jh hp fnFields with
  | nil =>
    obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 6 := ⟨fuel - 6, by omega⟩
    simp only [List.map_nil] at hIter
    have hHasNext : Jvm.stepInvokeInterfaceGeneric h ⟨170, [.ext (.iterRef iid1)], locs, jh, hp⟩
        "java/util/Iterator" "hasNext" "()Z" = .inl (some ⟨171, [.i32 0], locs, jh, hp⟩) :=
      ps_invokeInterface_hasNext_nil hh.toPsBaseHookCompat hIter
    refine ⟨⟨426, [.boxedBool true], locs, jh, hp⟩, hp.iters, ?_, hRepo, rfl⟩
    conv => lhs; rw [ps_prune2_drop169]
    rw [ps_step_aload, hLoc10, Jvm.runJvmResFast_invokeinterface_step h hHasNext,
      Jvm.runJvmResFast_ifeq_branch h (by rfl),
      ps_prune2_drop424, ps_step_iconst, ps_prune2_drop425,
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_boxBoolean hh),
      ps_step_areturn]
    rfl
  | cons f rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hRemNodup
    have hF : hp.findFile? f.path = some f := hRemIn f (List.mem_cons_self ..)
    have hRestIn : ∀ g ∈ rest, hp.findFile? g.path = some g :=
      fun g hg => hRemIn g (List.mem_cons_of_mem _ hg)
    let rel : String :=
      match hp.pathLinks.find? (fun t => t.1 == f.path && t.2.1 == psBasePath) with
      | some (_, _, child) => child
      | none => if f.relPath == "" then f.path else f.relPath
    let hp1 : DataHeap := hp.setIter iid1 (rest.map (fun g => .ext (.okioPath g.path)))
    have hRelEq : hp1.relativeOf f.path psBasePath = rel := by
      have hF1 : hp1.findFile? f.path = some f := by simpa [hp1, DataHeap.findFile?, DataHeap.setIter] using hF
      unfold DataHeap.relativeOf
      rw [hF1]
      rfl
    let locs1 : Nat → DataVal :=
      setLocal (setLocal (setLocal locs 11 (.ext (.okioPath f.path))) 12 (.ext (.okioPath f.path))) 13 (.i32 0)
    have hHasNext : Jvm.stepInvokeInterfaceGeneric h ⟨170, [.ext (.iterRef iid1)], locs, jh, hp⟩
        "java/util/Iterator" "hasNext" "()Z" = .inl (some ⟨171, [.i32 1], locs, jh, hp⟩) :=
      ps_invokeInterface_hasNext_cons hh.toPsBaseHookCompat hIter
    have hNext : Jvm.stepInvokeInterfaceGeneric h ⟨173, [.ext (.iterRef iid1)], locs, jh, hp⟩
        "java/util/Iterator" "next" "()Ljava/lang/Object;" =
        .inl (some ⟨174, [.ext (.okioPath f.path)], locs, jh, hp1⟩) :=
      ps_invokeInterface_next_cons hh.toPsBaseHookCompat hIter
    have hCastPath : Jvm.evalCheckCast h jh "okio/Path" (.ext (.okioPath f.path)) =
        some (.ext (.okioPath f.path)) :=
      ps_evalCheckCast_ext hh.toPsBaseHookCompat jh _ _ _ rfl
    have hLazy1 : hp1.lazyValues.find? (fun p => p.1 == 0) = some (0, .ext (.okioPath psBasePath)) := by
      simpa [hp1, DataHeap.setIter] using hLazy
    have hRelTo : Jvm.stepInvokeVirtualGeneric h
        ⟨185, [.ext (.okioPath psBasePath), .ext (.okioPath f.path), .ext (.setRef sid)], locs1, jh, hp1⟩
        "okio/Path" "relativeTo" "(Lokio/Path;)Lokio/Path;" =
        .inl (some ⟨186, [.ext (.okioPath rel), .ext (.setRef sid)], locs1, jh, hp1⟩) := by
      have hVir := hh.stepInvokeVirtual_base
        ⟨185, [.ext (.okioPath psBasePath), .ext (.okioPath f.path), .ext (.setRef sid)], locs1, jh, hp1⟩
        "okio/Path" "relativeTo" "(Lokio/Path;)Lokio/Path;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _
      rw [hVir]
      change Sum.inl (some (Jvm.JvmState.mk 186
        [.ext (.okioPath (hp1.relativeOf f.path psBasePath)), .ext (.setRef sid)] locs1 jh hp1)) = _
      rw [hRelEq]
    have hToStr : Jvm.stepInvokeVirtualGeneric h
        ⟨186, [.ext (.okioPath rel), .ext (.setRef sid)], locs1, jh, hp1⟩
        "okio/Path" "toString" "()Ljava/lang/String;" =
        .inl (some ⟨187, [.str rel, .ext (.setRef sid)], locs1, jh, hp1⟩) := by
      have hVir := hh.stepInvokeVirtual_base
        ⟨186, [.ext (.okioPath rel), .ext (.setRef sid)], locs1, jh, hp1⟩
        "okio/Path" "toString" "()Ljava/lang/String;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _
      rw [hVir]; rfl
    have hContains : Jvm.stepInvokeInterfaceGeneric h
        ⟨187, [.str rel, .ext (.setRef sid)], locs1, jh, hp1⟩
        "java/util/Set" "contains" "(Ljava/lang/Object;)Z" =
        .inl (some ⟨188, [.i32 (if refPaths.contains rel then 1 else 0)], locs1, jh, hp1⟩) := by
      have hSet1 : hp1.getSet sid = refPaths.map Jvm.JvmVal.str := by
        simpa [hp1, DataHeap.getSet, DataHeap.setIter] using hSet
      change h.stepInvokeInterface _ _ _ _ = _
      rw [hh.stepInvokeInterface_eq]
      change Sum.inl (some (Jvm.JvmState.mk 188
        [.i32 (if (hp1.getSet sid).any (dataValEq jh (.str rel)) then 1 else 0)] locs1 jh hp1)) = _
      rw [hSet1, ps_str_any_dataValEq]
    have hLoc1_0 : locs1 0 = .heapRef fnAddr := by simp [locs1, setLocal, hLoc0]
    have hLoc1_3 : locs1 3 = .ext (.instant clockNowMs) := by simp [locs1, setLocal, hLoc3]
    have hLoc1_4 : locs1 4 = .ext (.setRef sid) := by simp [locs1, setLocal, hLoc4]
    have hLoc1_6 : locs1 6 = .heapRef repoAddr := by simp [locs1, setLocal, hLoc6]
    have hLoc1_7 : locs1 7 = .i64 maxAge := by simp [locs1, setLocal, hLoc7]
    have hLoc1_10 : locs1 10 = .ext (.iterRef iid1) := by simp [locs1, setLocal, hLoc10]
    have hLoc1_12 : locs1 12 = .ext (.okioPath f.path) := by simp [locs1, setLocal]
    have hLoc1_22 : locs1 22 = .ext .coroutineSuspended := by simp [locs1, setLocal, hLoc22]
    cases hMem : refPaths.contains rel with
    | true =>
      obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 29 := ⟨fuel - 29, by simp at hFuel; omega⟩
      have hStep :
          Jvm.runJvmResFast h (f1 + 29)
            CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 169
            (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 169)
            ⟨169, [], locs, jh, hp⟩ =
          Jvm.runJvmResFast h f1
            CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 169
            (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 169)
            ⟨169, [], setLocal locs1 21 (.i32 1), jh, hp1⟩ := by
        have hStep1 : setLocal (setLocal (setLocal locs 11 (.ext (.okioPath f.path))) 12 (.ext (.okioPath f.path))) 13 (.i32 0) = locs1 := rfl
        conv => lhs; rw [ps_prune2_drop169]
        rw [ps_step_aload, hLoc10, Jvm.runJvmResFast_invokeinterface_step h hHasNext,
          Jvm.runJvmResFast_ifeq_fallthrough h (by rfl),
          ps_step_aload, hLoc10, Jvm.runJvmResFast_invokeinterface_step h hNext,
          ps_step_astore, ps_step_aload, ps_setLocal_self, ps_step_checkcast hCastPath,
          ps_step_astore, ps_step_iconst, ps_step_istore, hStep1, ps_step_nop,
          ps_step_aload, hLoc1_4, ps_step_aload, hLoc1_12, ps_step_aload, hLoc1_6,
          Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_accessGetPersistedDataPath hh hRepo hLazy1),
          Jvm.runJvmResFast_invokevirtual_step h hRelTo,
          Jvm.runJvmResFast_invokevirtual_step h hToStr,
          Jvm.runJvmResFast_invokeinterface_step h (by rw [hMem] at hContains; simpa using hContains),
          Jvm.runJvmResFast_ifne_branch h (by rfl),
          ps_prune2_loop2_tail397 h hh]
      have hIH := ih f1 (by simp at hFuel; omega) (setLocal locs1 21 (.i32 1)) jh hp1 fnFields
        (by simp [setLocal, hLoc1_0]) (by simp [setLocal, hLoc1_3]) (by simp [setLocal, hLoc1_4])
        (by simp [setLocal, hLoc1_6]) (by simp [setLocal, hLoc1_7]) (by simp [setLocal, hLoc1_10])
        (by simp [setLocal, hLoc1_22]) hRepo hFn hLazy1
        (by simpa [hp1, DataHeap.getSet, DataHeap.setIter] using hSet)
        (ps_getIter_setIter_self hp iid1 _) hRemNodup.2
        (fun g hg => by simpa [hp1, DataHeap.findFile?, DataHeap.setIter] using hRestIn g hg)
      rcases hIH with ⟨endSt, iters', hRun', hRepo', hHp'⟩
      refine ⟨endSt, iters', by rw [hStep, hRun'], hRepo', ?_⟩
      rw [hHp']
      simp only [psPruneStepFiles, show (match hp.pathLinks.find? (fun t => t.1 == f.path && t.2.1 == psBasePath) with
        | some (_, _, child) => child | none => if f.relPath == "" then f.path else f.relPath) = rel from rfl,
        hMem, ↓reduceIte, hp1, DataHeap.setIter]
    | false =>
      have hF1 : hp1.findFile? f.path = some f := by simpa [hp1, DataHeap.findFile?, DataHeap.setIter] using hF
      have hCastMeta : ∀ jh', Jvm.evalCheckCast h jh' "okio/FileMetadata"
          (.ext (.fileMetadata f.lastModMs? f.isDir)) = some (.ext (.fileMetadata f.lastModMs? f.isDir)) :=
        fun jh' => ps_evalCheckCast_ext hh.toPsBaseHookCompat jh' _ _ _ rfl
      have hGetMod : ∀ jh',
          Jvm.stepInvokeVirtualGeneric h
            ⟨273, [.ext (.fileMetadata f.lastModMs? f.isDir)], locs1, jh', hp1⟩
            "okio/FileMetadata" "getLastModifiedAtMillis" "()Ljava/lang/Long;" =
            .inl (some ⟨274, [match f.lastModMs? with | some ms => .boxedLong ms | none => .null],
              locs1, jh', hp1⟩) := by
        intro jh'
        have hVir := hh.stepInvokeVirtual_base
          ⟨273, [.ext (.fileMetadata f.lastModMs? f.isDir)], locs1, jh', hp1⟩
          "okio/FileMetadata" "getLastModifiedAtMillis" "()Ljava/lang/Long;"
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        change h.stepInvokeVirtual _ _ _ _ = _
        rw [hVir]; rfl
      let lastModMs : UInt64 := f.lastModMs?.getD clockNowMs
      let age : UInt64 := clockNowMs - lastModMs
      -- Helper advancing PC 272 -> PC 297 with `.ext (.instant lastModMs)` on stack
      have hMetaTo297 : ∀ (f' : Nat) (jh' : Jvm.JvmHeap DataExt),
          jh'.statics = [] →
          ∃ f2 locs2,
            f' ≤ f2 ∧
            (∀ k ≤ 12, locs2 k = locs1 k) ∧
            locs2 22 = locs1 22 ∧
            Jvm.runJvmResFast h (f' + 24)
              CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 272
              (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 272)
              ⟨272, [.ext (.fileMetadata f.lastModMs? f.isDir)], locs1, jh', hp1⟩ =
            Jvm.runJvmResFast h f2
              CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 297
              (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 297)
              ⟨297, [.ext (.instant lastModMs)], locs2, jh', hp1⟩ := by
        intro f' jh' hSt'
        cases hMod : f.lastModMs? with
        | none =>
          refine ⟨f' + 18, setLocal locs1 14 .null, by omega,
            fun k hk => by simp [setLocal, show k ≠ 14 by omega],
            by simp [setLocal], ?_⟩
          conv => lhs; rw [ps_prune2_drop272]
          rw [ps_step_checkcast (by simpa [hMod] using hCastMeta jh'),
            Jvm.runJvmResFast_invokevirtual_step h (by simpa [hMod] using hGetMod jh'),
            ps_step_astore, ps_step_aload, ps_setLocal_self, ps_step_ifnull_branch,
            ps_prune2_drop296, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hLoc1_3]
          simp [lastModMs, hMod]
        | some ms =>
          let locs2 : Nat → DataVal :=
            setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs1
              14 (.boxedLong ms)) 15 (.boxedLong ms)) 16 (.ext .instantCompanion))
              17 (.i64 ms)) 19 (.i32 0)) 20 (.ext (.instant ms))
          have hCastNum : Jvm.evalCheckCast h jh' "java/lang/Number" (.boxedLong ms) = some (.boxedLong ms) := by
            unfold Jvm.evalCheckCast; rw [hh.checkCast_eq]; rfl
          have hLongVal : ∀ locsA,
              Jvm.stepInvokeVirtualGeneric h ⟨283, [.boxedLong ms], locsA, jh', hp1⟩
                "java/lang/Number" "longValue" "()J" =
                .inl (some ⟨284, [.i64 ms], locsA, jh', hp1⟩) :=
            fun _ => rfl
          have hFromEpoch : ∀ locsA,
              Jvm.stepInvokeVirtualGeneric h ⟨289, [.i64 ms, .ext .instantCompanion], locsA, jh', hp1⟩
                "kotlin/time/Instant$Companion" "fromEpochMilliseconds" "(J)Lkotlin/time/Instant;" =
                .inl (some ⟨290, [.ext (.instant ms)], locsA, jh', hp1⟩) := by
            intro locsA
            have hVir := hh.stepInvokeVirtual_base ⟨289, [.i64 ms, .ext .instantCompanion], locsA, jh', hp1⟩
              "kotlin/time/Instant$Companion" "fromEpochMilliseconds" "(J)Lkotlin/time/Instant;"
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            change h.stepInvokeVirtual _ _ _ _ = _
            rw [hVir]; rfl
          have hResInst : ∀ locsA,
              h.resolveStatic ⟨279, [], locsA, jh', hp1⟩
                "kotlin/time/Instant" "Companion" "Lkotlin/time/Instant$Companion;" =
                some (.ext .instantCompanion) := by
            intro locsA; rw [hh.resolveStatic_eq]; rfl
          refine ⟨f', locs2, by omega,
            fun k hk => by
              simp [locs2, setLocal, show k ≠ 20 by omega, show k ≠ 19 by omega,
                show k ≠ 17 by omega, show k ≠ 16 by omega, show k ≠ 15 by omega, show k ≠ 14 by omega],
            by simp [locs2, setLocal], ?_⟩
          conv => lhs; rw [ps_prune2_drop272]
          rw [ps_step_checkcast (by simpa [hMod] using hCastMeta jh'),
            Jvm.runJvmResFast_invokevirtual_step h (by simpa [hMod] using hGetMod jh'),
            ps_step_astore, ps_step_aload, ps_setLocal_self, ps_step_ifnull_fallthrough rfl,
            ps_step_aload, ps_setLocal_self, ps_step_astore,
            ps_step_getstatic (ps_getStatic?_eq_none_of_statics_nil hSt' _ _) (hResInst _),
            ps_step_astore, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
            ps_step_checkcast hCastNum, Jvm.runJvmResFast_invokevirtual_step h (hLongVal _),
            ps_step_lstore, ps_step_iconst, ps_step_istore,
            ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
            ps_step_lload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
            Jvm.runJvmResFast_invokevirtual_step h (hFromEpoch _),
            ps_step_nop, ps_step_astore, ps_step_aload, ps_setLocal_self,
            ps_step_ifnull_fallthrough rfl, ps_step_aload, ps_setLocal_self,
            Jvm.runJvmResFast_goto]
          simp [lastModMs, hMod, locs2]
      -- Step 1: PC 169 -> PC 272 (calls `metadata`)
      obtain ⟨fA, rfl⟩ : ∃ fA, fuel = fA + 63 := ⟨fuel - 63, by simp at hFuel; omega⟩
      obtain ⟨fnFields1, hSpill1⟩ := ps_prune2_spill_193 h hh (f := fA) (stk := [])
        hLoc1_0 hLoc1_22 hFn hF1
      let jh1 := jh.set fnAddr (.instance clsPrune2 fnFields1)
      have hRepo1 : PsRepoOnJvmHeap jh1 repoAddr := ps_repoOnJvmHeap_set_ne hRepo _ hNeAddr
      have hFn1 : jh1.get? fnAddr = some (.instance clsPrune2 fnFields1) :=
        Jvm.jvmHeap_get?_set_self hFn
      have hPre272 :
          Jvm.runJvmResFast h (fA + 63)
            CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 169
            (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 169)
            ⟨169, [], locs, jh, hp⟩ =
          Jvm.runJvmResFast h fA
            CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 272
            (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 272)
            ⟨272, [.ext (.fileMetadata f.lastModMs? f.isDir)], locs1, jh1, hp1⟩ := by
        have hStep1 : setLocal (setLocal (setLocal locs 11 (.ext (.okioPath f.path))) 12 (.ext (.okioPath f.path))) 13 (.i32 0) = locs1 := rfl
        conv => lhs; rw [ps_prune2_drop169]
        rw [ps_step_aload, hLoc10, Jvm.runJvmResFast_invokeinterface_step h hHasNext,
          Jvm.runJvmResFast_ifeq_fallthrough h (by rfl),
          ps_step_aload, hLoc10, Jvm.runJvmResFast_invokeinterface_step h hNext,
          ps_step_astore, ps_step_aload, ps_setLocal_self, ps_step_checkcast hCastPath,
          ps_step_astore, ps_step_iconst, ps_step_istore, hStep1, ps_step_nop,
          ps_step_aload, hLoc1_4, ps_step_aload, hLoc1_12, ps_step_aload, hLoc1_6,
          Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_accessGetPersistedDataPath hh hRepo hLazy1),
          Jvm.runJvmResFast_invokevirtual_step h hRelTo,
          Jvm.runJvmResFast_invokevirtual_step h hToStr,
          Jvm.runJvmResFast_invokeinterface_step h (by rw [hMem] at hContains; simpa using hContains),
          Jvm.runJvmResFast_ifne_fallthrough h (by rfl),
          ps_step_aload, hLoc1_6,
          Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_accessGetFileSystem hh hRepo),
          ps_step_aload, hLoc1_12, ps_step_aload, hLoc1_0, hSpill1]
      -- Step 2: PC 272 -> PC 297
      obtain ⟨fB, rfl⟩ : ∃ fB, fA = fB + 24 := ⟨fA - 24, by simp at hFuel; omega⟩
      obtain ⟨f2, locs2, hF2, hL2Le, hL2_22, hTo297⟩ := hMetaTo297 fB jh1 hRepo1.2
      have hL2_0 : locs2 0 = .heapRef fnAddr := by rw [hL2Le 0 (by omega)]; exact hLoc1_0
      have hL2_3 : locs2 3 = .ext (.instant clockNowMs) := by rw [hL2Le 3 (by omega)]; exact hLoc1_3
      have hL2_4 : locs2 4 = .ext (.setRef sid) := by rw [hL2Le 4 (by omega)]; exact hLoc1_4
      have hL2_6 : locs2 6 = .heapRef repoAddr := by rw [hL2Le 6 (by omega)]; exact hLoc1_6
      have hL2_7 : locs2 7 = .i64 maxAge := by rw [hL2Le 7 (by omega)]; exact hLoc1_7
      have hL2_10 : locs2 10 = .ext (.iterRef iid1) := by rw [hL2Le 10 (by omega)]; exact hLoc1_10
      have hL2_12 : locs2 12 = .ext (.okioPath f.path) := by rw [hL2Le 12 (by omega)]; exact hLoc1_12
      have hL2_22' : locs2 22 = .ext .coroutineSuspended := by rw [hL2_22]; exact hLoc1_22
      let locs3 := setLocal locs2 21 (.ext (.instant lastModMs))
      have hMinus : Jvm.stepInvokeVirtualGeneric h
          ⟨300, [.ext (.instant lastModMs), .ext (.instant clockNowMs)], locs3, jh1, hp1⟩
          "kotlin/time/Instant" "minus-UwyO8pc" "(Lkotlin/time/Instant;)J" =
          .inl (some ⟨301, [.i64 age], locs3, jh1, hp1⟩) := by
        have hVir := hh.stepInvokeVirtual_base
          ⟨300, [.ext (.instant lastModMs), .ext (.instant clockNowMs)], locs3, jh1, hp1⟩
          "kotlin/time/Instant" "minus-UwyO8pc" "(Lkotlin/time/Instant;)J"
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        change h.stepInvokeVirtual _ _ _ _ = _
        rw [hVir]; rfl
      let cmpVal : UInt32 := if i64Slt age maxAge then 4294967295 else if age == maxAge then 0 else 1
      have hCmp : Jvm.stepInvokeStaticGeneric h
          ⟨302, [.i64 maxAge, .i64 age], locs3, jh1, hp1⟩
          "kotlin/time/Duration" "compareTo-LRDsOJo" "(JJ)I" =
          .inl (some ⟨303, [.i32 cmpVal], locs3, jh1, hp1⟩) := by
        have hS := hh.stepInvokeStatic_base
          ⟨302, [.i64 maxAge, .i64 age], locs3, jh1, hp1⟩
          "kotlin/time/Duration" "compareTo-LRDsOJo" "(JJ)I"
          (by decide) (by decide) (by decide) (by decide)
        change h.stepInvokeStatic _ _ _ _ = _
        rw [hS]; rfl
      cases hOld : i64Slt maxAge age with
      | true =>
        -- Branch B2: `i64Slt maxAge age = true` (signed `age > maxAge`) → delete `f.path`
        have hSleFalse : cmpVal.toBitVec.sle 0#32 = false := by
          dsimp only [cmpVal]; rw [ps_durationCompare_sle, hOld]; rfl
        obtain ⟨fC, rfl⟩ : ∃ fC, f2 = fC + 65 := ⟨f2 - 65, by simp at hFuel; omega⟩
        have hL3_0 : locs3 0 = .heapRef fnAddr := by simp [locs3, setLocal, hL2_0]
        have hL3_6 : locs3 6 = .heapRef repoAddr := by simp [locs3, setLocal, hL2_6]
        have hL3_7 : locs3 7 = .i64 maxAge := by simp [locs3, setLocal, hL2_7]
        have hL3_12 : locs3 12 = .ext (.okioPath f.path) := by simp [locs3, setLocal, hL2_12]
        have hL3_22 : locs3 22 = .ext .coroutineSuspended := by simp [locs3, setLocal, hL2_22']
        obtain ⟨fnFields2, hSpill2⟩ := ps_prune2_spill_311 h hh (f := fC + 10) (p := f.path)
          (stk := []) (locs := locs3) (jh := jh1) (hp := hp1) hL3_0 hL3_22 hFn1
        let jh2 := jh1.set fnAddr (.instance clsPrune2 fnFields2)
        have hRepo2 : PsRepoOnJvmHeap jh2 repoAddr := ps_repoOnJvmHeap_set_ne hRepo1 _ hNeAddr
        have hFn2 : jh2.get? fnAddr = some (.instance clsPrune2 fnFields2) :=
          Jvm.jvmHeap_get?_set_self hFn1
        let hp2 : DataHeap := { hp1 with
          files := hp1.files.filter (fun x => x.path != f.path)
          deletedPaths := f.path :: hp1.deletedPaths }
        have hFrom297 :
            Jvm.runJvmResFast h (fC + 65)
              CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 297
              (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 297)
              ⟨297, [.ext (.instant lastModMs)], locs2, jh1, hp1⟩ =
            Jvm.runJvmResFast h fC
              CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 169
              (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 169)
              ⟨169, [], setLocal locs3 21 (.i32 1), jh2, hp2⟩ := by
          conv => lhs; rw [ps_prune2_drop297]
          rw [ps_step_astore, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL2_3,
            ps_step_aload, ps_setLocal_self, Jvm.runJvmResFast_invokevirtual_step h hMinus,
            ps_step_lload, hL3_7,
            Jvm.runJvmResFast_invokestatic_step h hCmp,
            Jvm.runJvmResFast_ifle_fallthrough h hSleFalse,
            ps_step_aload, hL3_6,
            Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_accessGetFileSystem hh hRepo1),
            ps_step_aload, hL3_12, ps_step_iconst, ps_step_aload, hL3_0,
            ps_step_iconst, ps_step_aconstNull, hSpill2,
            ps_prune2_drop396, ps_step_pop, ps_prune2_loop2_tail397 h hh]
        have hIH := ih fC (by simp at hFuel; omega) (setLocal locs3 21 (.i32 1)) jh2 hp2 fnFields2
          (by simp [locs3, setLocal, hL2_0]) (by simp [locs3, setLocal, hL2_3])
          (by simp [locs3, setLocal, hL2_4]) (by simp [locs3, setLocal, hL2_6])
          (by simp [locs3, setLocal, hL2_7]) (by simp [locs3, setLocal, hL2_10])
          (by simp [locs3, setLocal, hL2_22']) hRepo2 hFn2
          (by simpa [hp2, hp1, DataHeap.setIter] using hLazy)
          (by simpa [hp2, hp1, DataHeap.getSet, DataHeap.setIter] using hSet)
          (by simpa [hp2, DataHeap.getIter] using ps_getIter_setIter_self hp iid1 _)
          hRemNodup.2
          (fun g hg => by
            have hne : g.path ≠ f.path := by
              intro heq; apply hRemNodup.1; rw [← heq]
              exact List.mem_map.mpr ⟨g, hg, rfl⟩
            simp only [hp2, hp1, DataHeap.findFile?, DataHeap.setIter]
            rw [ps_find?_filter_ne hp.files f.path g.path hne]
            exact hRestIn g hg)
        rcases hIH with ⟨endSt, iters', hRun', hRepo', hHp'⟩
        refine ⟨endSt, iters', by rw [hPre272, hTo297, hFrom297, hRun'], hRepo', ?_⟩
        rw [hHp']
        simp only [psPruneStepFiles, show (match hp.pathLinks.find? (fun t => t.1 == f.path && t.2.1 == psBasePath) with
          | some (_, _, child) => child | none => if f.relPath == "" then f.path else f.relPath) = rel from rfl,
          hMem, Bool.false_eq_true, ↓reduceIte,
          show clockNowMs - f.lastModMs?.getD clockNowMs = age from rfl, hOld, hp2, hp1, DataHeap.setIter]
      | false =>
        -- Branch B1: `i64Slt maxAge age = false` (signed `age ≤ maxAge`, including negative future ages) → keep file
        have hSleTrue : cmpVal.toBitVec.sle 0#32 = true := by
          dsimp only [cmpVal]; rw [ps_durationCompare_sle, hOld]; rfl
        obtain ⟨fC, rfl⟩ : ∃ fC, f2 = fC + 16 := ⟨f2 - 16, by simp at hFuel; omega⟩
        have hL3_7 : locs3 7 = .i64 maxAge := by simp [locs3, setLocal, hL2_7]
        have hFrom297 :
            Jvm.runJvmResFast h (fC + 16)
              CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 297
              (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 297)
              ⟨297, [.ext (.instant lastModMs)], locs2, jh1, hp1⟩ =
            Jvm.runJvmResFast h fC
              CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 169
              (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 169)
              ⟨169, [], setLocal locs3 21 (.i32 1), jh1, hp1⟩ := by
          conv => lhs; rw [ps_prune2_drop297]
          rw [ps_step_astore, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL2_3,
            ps_step_aload, ps_setLocal_self, Jvm.runJvmResFast_invokevirtual_step h hMinus,
            ps_step_lload, hL3_7,
            Jvm.runJvmResFast_invokestatic_step h hCmp,
            Jvm.runJvmResFast_ifle_branch h hSleTrue,
            ps_prune2_loop2_tail397 h hh]
        have hIH := ih fC (by simp at hFuel; omega) (setLocal locs3 21 (.i32 1)) jh1 hp1 fnFields1
          (by simp [locs3, setLocal, hL2_0]) (by simp [locs3, setLocal, hL2_3])
          (by simp [locs3, setLocal, hL2_4]) (by simp [locs3, setLocal, hL2_6])
          (by simp [locs3, setLocal, hL2_7]) (by simp [locs3, setLocal, hL2_10])
          (by simp [locs3, setLocal, hL2_22']) hRepo1 hFn1 hLazy1
          (by simpa [hp1, DataHeap.getSet, DataHeap.setIter] using hSet)
          (ps_getIter_setIter_self hp iid1 _) hRemNodup.2
          (fun g hg => by simpa [hp1, DataHeap.findFile?, DataHeap.setIter] using hRestIn g hg)
        rcases hIH with ⟨endSt, iters', hRun', hRepo', hHp'⟩
        refine ⟨endSt, iters', by rw [hPre272, hTo297, hFrom297, hRun'], hRepo', ?_⟩
        rw [hHp']
        simp only [psPruneStepFiles, show (match hp.pathLinks.find? (fun t => t.1 == f.path && t.2.1 == psBasePath) with
          | some (_, _, child) => child | none => if f.relPath == "" then f.path else f.relPath) = rel from rfl,
          hMem, Bool.false_eq_true, ↓reduceIte,
          show clockNowMs - f.lastModMs?.getD clockNowMs = age from rfl, hOld, hp1, DataHeap.setIter]

theorem ps_allocFast_snd_eq_alloc {Ext : Type} (jh : Jvm.JvmHeap Ext) (obj : Jvm.HeapObj Ext) :
    (jh.allocFast obj).2 = (jh.alloc obj).2 := by
  rcases jh with ⟨⟨xs⟩, s⟩
  simp [Jvm.JvmHeap.allocFast, Jvm.JvmHeap.alloc, Array.push]

theorem ps_evalCheckCast_heapRef {h : Jvm.JvmHooks DataExt DataHeap} (hh : PsBaseHookCompat h)
    {jh : Jvm.JvmHeap DataExt} {addr : Nat} {cls objCls : String} {fields : List (String × DataVal)}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (cls == objCls || cls == "java/lang/Object" || dataIsSubtypeOf objCls cls) = true := by rfl) :
    Jvm.evalCheckCast h jh cls (.heapRef addr) = some (.heapRef addr) := by
  unfold Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
  dsimp only
  rw [hget, hh.isSubtypeOf_eq]
  simp only [Jvm.HeapObj.matchesType, hsub, ↓reduceIte]

theorem ps_writeField_eq_set {Ext : Type} {jh : Jvm.JvmHeap Ext} {addr : Nat}
    {cls : String} {fields : List (String × Jvm.JvmVal Ext)}
    (hget : jh.get? addr = some (.instance cls fields)) (fname : String) (v : Jvm.JvmVal Ext) :
    jh.writeField addr fname v =
      jh.set addr (.instance cls ((fname, v) :: fields.filter (fun (f, _) => f != fname))) := by
  have hget' : jh.objects.toList[addr]? = some (.instance cls fields) := by
    simpa [Jvm.JvmHeap.get?] using hget
  simp only [Jvm.JvmHeap.writeField, hget', ps_setFast_eq_set]

theorem ps_find?_of_mem_nodup {files : List HeapFileRec} {f : HeapFileRec}
    (hNodup : (files.map (·.path)).Nodup) (hf : f ∈ files) :
    files.find? (fun x => x.path == f.path) = some f := by
  induction files with
  | nil => cases hf
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    rcases List.mem_cons.mp hf with rfl | htl
    · simp
    · have hne : (hd.path == f.path) = false := by
        apply beq_false_of_ne
        intro heq; apply hNodup.1; rw [heq]; exact List.mem_map.mpr ⟨f, htl, rfl⟩
      simp [hne, ih hNodup.2 htl]

private theorem ps_mem_of_getLast?_eq_some {α : Type} {xs : List α} {x : α}
    (h : xs.getLast? = some x) : x ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons hd tl ih =>
    cases tl with
    | nil => simp at h; subst h; exact List.mem_cons_self ..
    | cons hd2 tl2 =>
      have h' : (hd2 :: tl2).getLast? = some x := by simpa using h
      exact List.mem_cons_of_mem _ (ih h')

theorem ps_step_aastore_obj {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 addr : Nat}
    {idx : UInt32} {v : DataVal} {elems : Array DataVal} {prog rest : List JvmInstr}
    {stk : List DataVal} {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hget : jh.get? addr = some (.objArray "java/lang/Object" elems))
    (hslt : idx.toBitVec.slt 0#32 = false) (hlt : idx.toNat < elems.size)
    (hcompat : Jvm.isArrayElemCompat h jh "java/lang/Object" v = true) :
    Jvm.runJvmResFast h (f + 1) prog pc (.aastore :: rest)
        ⟨pc0, v :: .i32 idx :: .heapRef addr :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh.set addr (.objArray "java/lang/Object" (elems.set idx.toNat v hlt)), hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp)
    (Jvm.stepInstr_aastore h hcompat hget hslt hlt) rfl

private theorem ps_prune2_entry_to_64 (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h)
    {repoAddr fnAddr fuel : Nat} {maxAge : UInt64}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hNeAddr : repoAddr ≠ fnAddr)
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hFn : jh.get? fnAddr = some (.instance clsPrune2
      [("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr),
       ("$maxAge", .i64 maxAge), ("label", .i32 0)]))
    (hFuel : 55 ≤ fuel) :
    let autos := hp.dbCellStates.filter (fun p => p.2.wasAutosaved)
    let lid0 := hp.nextListId
    let lid1 := lid0 + 1
    let iid0 := hp.nextIterId
    let arrAddr := jh.objects.size
    let hp3 : DataHeap :=
      { ((hp.setList lid0 (autos.map (fun p => .ext (.dbCellState p.1)))).setList lid1 []).setIter iid0
          (autos.map (fun p => .ext (.dbCellState p.1))) with
        nextListId := lid1 + 1
        nextIterId := iid0 + 1 }
    ∃ locs64 jh64 fnFields64,
      locs64 0 = .heapRef fnAddr ∧
      locs64 2 = .ext (.coroutineScope 0) ∧
      locs64 3 = .ext (.instant hp.clockNowMs) ∧
      locs64 8 = .heapRef arrAddr ∧
      locs64 12 = .ext (.iterRef iid0) ∧
      locs64 22 = .ext .coroutineSuspended ∧
      PsRepoOnJvmHeap jh64 repoAddr ∧
      jh64.get? fnAddr = some (.instance clsPrune2 fnFields64) ∧
      (fnFields64.find? (fun p => p.1 == "this$0")).map Prod.snd = some (.heapRef repoAddr) ∧
      (fnFields64.find? (fun p => p.1 == "$maxAge")).map Prod.snd = some (.i64 maxAge) ∧
      jh64.get? arrAddr = some (.instance "java/util/ArrayList" [("listId", .i32 lid1.toUInt32)]) ∧
      Jvm.runJvmResFast h fuel
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh) =
      Jvm.runJvmResFast h (fuel - 55)
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 64
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 64)
        ⟨64, [], locs64, jh64, hp3⟩ := by
  haveI : Jvm.HasDefaultIsZero h := ⟨hh.isZero?_eq⟩
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 55 := ⟨fuel - 55, by omega⟩
  dsimp only
  let autos := hp.dbCellStates.filter (fun p => p.2.wasAutosaved)
  let lid0 := hp.nextListId
  let lid1 := lid0 + 1
  let iid0 := hp.nextIterId
  let arrAddr := jh.objects.size
  let locs0 := (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh).locals
  have hL0_0 : locs0 0 = .heapRef fnAddr := rfl
  have hL0_1 : locs0 1 = .ext .unit := rfl
  have hSub : (clsPrune2 == "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" ||
      h.isSubtypeOf clsPrune2 "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2") = true := by
    simp [clsPrune2]
  have hCastScope : Jvm.evalCheckCast h jh "kotlinx/coroutines/CoroutineScope" (.ext (.coroutineScope 0)) =
      some (.ext (.coroutineScope 0)) :=
    ps_evalCheckCast_ext hh.toPsBaseHookCompat jh _ _ _ rfl
  have hCastCont : Jvm.evalCheckCast h jh "kotlin/coroutines/Continuation" (.heapRef fnAddr) =
      some (.heapRef fnAddr) :=
    ps_evalCheckCast_heapRef hh.toPsBaseHookCompat hFn
  have hClockNow : ∀ locsA,
      Jvm.stepInvokeInterfaceGeneric h ⟨14, [.ext (.clock 0)], locsA, jh, hp⟩
        "kotlin/time/Clock" "now" "()Lkotlin/time/Instant;" =
        .inl (some ⟨15, [.ext (.instant hp.clockNowMs)], locsA, jh, hp⟩) := by
    intro locsA
    change h.stepInvokeInterface _ _ _ _ = _
    rw [hh.stepInvokeInterface_eq]; rfl
  let hp1 : DataHeap := { hp.setList lid0 (autos.map (fun p => .ext (.dbCellState p.1))) with nextListId := lid0 + 1 }
  have hGetAutos : ∀ locsA jhA,
      Jvm.stepInvokeVirtualGeneric h ⟨30, [.heapRef fnAddr, .ext (.cellStateQueriesWrapper 0)], locsA, jhA, hp⟩
        "com/alexvanyo/composelife/database/CellStateQueriesWrapper" "getAutosavedCellStates"
        "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
        .inl (some ⟨31, [.ext (.listRef lid0)], locsA, jhA, hp1⟩) := by
    intro locsA jhA
    have hVir := hh.stepInvokeVirtual_base
      ⟨30, [.heapRef fnAddr, .ext (.cellStateQueriesWrapper 0)], locsA, jhA, hp⟩
      "com/alexvanyo/composelife/database/CellStateQueriesWrapper" "getAutosavedCellStates"
      "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change h.stepInvokeVirtual _ _ _ _ = _
    rw [hVir]; rfl
  have hNeSusp : Jvm.JvmVal.refEq? h.beqRefExt (.ext (.listRef lid0)) (.ext .coroutineSuspended)
      h.extDisjointFromHeap = some false := by
    rw [hh.beqRefExt_eq]; rfl
  have hCastIter : ∀ jhA, Jvm.evalCheckCast h jhA "java/lang/Iterable" (.ext (.listRef lid0)) =
      some (.ext (.listRef lid0)) :=
    fun jhA => ps_evalCheckCast_ext hh.toPsBaseHookCompat jhA _ _ _ rfl
  let jh1 := jh.set fnAddr (.instance clsPrune2
    [("label", .i32 1), ("L$1", .ext (.instant hp.clockNowMs)),
     ("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr), ("$maxAge", .i64 maxAge)])
  have hFn1 : jh1.get? fnAddr = some (.instance clsPrune2
      [("label", .i32 1), ("L$1", .ext (.instant hp.clockNowMs)),
       ("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr), ("$maxAge", .i64 maxAge)]) :=
    Jvm.jvmHeap_get?_set_self hFn
  have hSize1 : jh1.objects.size = jh.objects.size := by
    rcases jh with ⟨objs, statics⟩
    simp only [jh1, Jvm.JvmHeap.set]
    split <;> simp
  let jh2 := (jh1.allocFast (.instance "java/util/ArrayList" [])).2
  have hArr2 : jh2.get? arrAddr = some (.instance "java/util/ArrayList" []) := by
    simpa [jh2, arrAddr, hSize1] using ps_allocFast_get?_self jh1 (.instance "java/util/ArrayList" [])
  let jh3 := jh2.writeField arrAddr "listId" (.i32 lid1.toUInt32)
  have hJh3Eq : jh3 = jh2.set arrAddr (.instance "java/util/ArrayList" [("listId", .i32 lid1.toUInt32)]) :=
    ps_writeField_eq_set hArr2 "listId" (.i32 lid1.toUInt32)
  have hArr3 : jh3.get? arrAddr = some (.instance "java/util/ArrayList" [("listId", .i32 lid1.toUInt32)]) := by
    rw [hJh3Eq]; exact Jvm.jvmHeap_get?_set_self hArr2
  have hRepo1 : PsRepoOnJvmHeap jh1 repoAddr := ps_repoOnJvmHeap_set_ne hRepo _ hNeAddr
  have hRepo2 : PsRepoOnJvmHeap jh2 repoAddr := by
    rw [show jh2 = (jh1.alloc (.instance "java/util/ArrayList" [])).2 from ps_allocFast_snd_eq_alloc _ _]
    exact ps_repoOnJvmHeap_alloc hRepo1 (.instance "java/util/ArrayList" [])
  have hRepoNeArr : repoAddr ≠ arrAddr := by
    have hlt := Jvm.jvmHeap_get?_some_lt hRepo.1; omega
  have hFnNeArr : fnAddr ≠ arrAddr := by
    have hlt := Jvm.jvmHeap_get?_some_lt hFn; omega
  have hRepo3 : PsRepoOnJvmHeap jh3 repoAddr := by
    rw [hJh3Eq]; exact ps_repoOnJvmHeap_set_ne hRepo2 _ hRepoNeArr
  have hFn2 : jh2.get? fnAddr = some (.instance clsPrune2
      [("label", .i32 1), ("L$1", .ext (.instant hp.clockNowMs)),
       ("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr), ("$maxAge", .i64 maxAge)]) := by
    have hlt : fnAddr < jh1.objects.size := Jvm.jvmHeap_get?_some_lt hFn1
    rw [show jh2 = (jh1.alloc (.instance "java/util/ArrayList" [])).2 from ps_allocFast_snd_eq_alloc _ _,
      Jvm.jvmHeap_get?_alloc_old jh1 _ hlt]
    exact hFn1
  have hFn3 : jh3.get? fnAddr = some (.instance clsPrune2
      [("label", .i32 1), ("L$1", .ext (.instant hp.clockNowMs)),
       ("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr), ("$maxAge", .i64 maxAge)]) := by
    rw [hJh3Eq, Jvm.jvmHeap_get?_set_ne jh2 _ hFnNeArr]; exact hFn2
  let hp2 : DataHeap := { hp1.setList lid1 [] with nextListId := lid1 + 1 }
  have hArrInit : ∀ locsA,
      Jvm.stepInvokeSpecialGeneric h ⟨52, [.heapRef arrAddr, .heapRef arrAddr], locsA, jh2, hp1⟩
        "java/util/ArrayList" "<init>" "()V" =
        .inl (some ⟨53, [.heapRef arrAddr], locsA, jh3, hp2⟩) := by
    intro locsA
    change h.stepInvokeSpecial _ _ _ _ = _
    rw [hh.stepInvokeSpecial_eq]
    change (match jh2.get? arrAddr with
      | some (.instance "java/util/ArrayList" _) =>
        let lid := hp1.nextListId
        let hp' := { hp1.setList lid [] with nextListId := lid + 1 }
        let jh' := jh2.writeField arrAddr "listId" (.i32 lid.toUInt32)
        Sum.inl (some (Jvm.JvmState.mk 53 [.heapRef arrAddr] locsA jh' hp'))
      | _ => Sum.inr none) = _
    rw [hArr2]; rfl
  have hCastCol : Jvm.evalCheckCast h jh3 "java/util/Collection" (.heapRef arrAddr) =
      some (.heapRef arrAddr) :=
    ps_evalCheckCast_heapRef hh.toPsBaseHookCompat hArr3
  let hp3 : DataHeap :=
    { ((hp.setList lid0 (autos.map (fun p => .ext (.dbCellState p.1)))).setList lid1 []).setIter iid0
        (autos.map (fun p => .ext (.dbCellState p.1))) with
      nextListId := lid1 + 1
      nextIterId := iid0 + 1 }
  have hHp2Get0 : hp2.getList lid0 = autos.map (fun p => .ext (.dbCellState p.1)) := by
    have hne : (lid1 == lid0) = false := beq_false_of_ne (by omega)
    unfold DataHeap.getList
    change (match ((lid1, []) :: ((lid0, autos.map (fun p => .ext (.dbCellState p.1))) ::
        hp.lists.filter (fun p => p.1 != lid0)).filter (fun p => p.1 != lid1)).find? (fun p => p.1 == lid0) with
      | some (_, xs) => xs | none => []) = _
    simp only [List.find?_cons, hne, ↓reduceIte, List.filter_cons,
      show (lid0 != lid1) = true from bne_iff_ne.mpr (by omega), beq_self_eq_true]
  have hIterCall : ∀ locsA,
      Jvm.stepInvokeInterfaceGeneric h ⟨62, [.ext (.listRef lid0)], locsA, jh3, hp2⟩
        "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;" =
        .inl (some ⟨63, [.ext (.iterRef iid0)], locsA, jh3, hp3⟩) := by
    intro locsA
    change h.stepInvokeInterface _ _ _ _ = _
    rw [hh.stepInvokeInterface_eq]
    change (let elems := hp2.getList lid0
      let iid := hp2.nextIterId
      let hp' := { hp2.setIter iid elems with nextIterId := iid + 1 }
      Sum.inl (some (Jvm.JvmState.mk 63 [.ext (.iterRef iid)] locsA jh3 hp'))) = _
    rw [hHp2Get0]
    have hNextIid : hp2.nextIterId = iid0 := rfl
    rw [hNextIid]
    rfl
  let locsA : Nat → DataVal :=
    setLocal (setLocal (setLocal locs0 2 (.ext (.coroutineScope 0))) 22 (.ext .coroutineSuspended))
      3 (.ext (.instant hp.clockNowMs))
  let locs64 : Nat → DataVal :=
    setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locsA
      5 (.ext (.listRef lid0))) 6 (.i32 0)) 7 (.ext (.listRef lid0))) 8 (.heapRef arrAddr))
      9 (.i32 0)) 10 (.ext (.listRef lid0))) 11 (.i32 0)) 12 (.ext (.iterRef iid0))
  refine ⟨locs64, jh3,
    [("label", .i32 1), ("L$1", .ext (.instant hp.clockNowMs)),
     ("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr), ("$maxAge", .i64 maxAge)],
    by simp [locs64, locsA, setLocal, hL0_0],
    by simp [locs64, locsA, setLocal],
    by simp [locs64, locsA, setLocal],
    by simp [locs64, locsA, setLocal]; rfl,
    by simp [locs64, locsA, setLocal]; rfl,
    by simp [locs64, locsA, setLocal],
    hRepo3, hFn3, rfl, rfl, hArr3, ?_⟩
  have hSubFuel : f0 + 55 - 55 = f0 := by omega
  rw [hSubFuel]
  change Jvm.runJvmResFast h (f0 + 55)
      CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 0
      CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
      ⟨0, [], locs0, jh, hp⟩ = _
  conv => lhs; arg 5; rw [ps_prune2_drop0]
  rw [ps_step_aload, hL0_0, ps_step_getfield hFn hSub rfl, ps_step_checkcast hCastScope,
    ps_step_astore, Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_getSuspended hh),
    ps_step_astore, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), hL0_0,
    ps_step_getfield hFn hSub rfl, ps_step_tableswitch_0,
    ps_prune2_drop9, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), hL0_1,
    Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_throwOnFailure_unit hh),
    ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), hL0_0,
    ps_step_getfield hFn hSub rfl,
    Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_accessGetClock hh hRepo),
    Jvm.runJvmResFast_invokeinterface_step h (hClockNow _),
    ps_step_astore,
    show setLocal (setLocal (setLocal locs0 2 (.ext (.coroutineScope 0))) 22 (.ext .coroutineSuspended))
      3 (.ext (.instant hp.clockNowMs)) = locsA from rfl,
    ps_step_aload, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
    ps_step_getfield hFn hSub rfl,
    Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_accessGetCellStateQueries hh hRepo),
    ps_step_aload, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
    ps_step_checkcast hCastCont,
    ps_step_aload, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
    ps_step_aload, show locsA 2 = .ext (.coroutineScope 0) by simp [locsA, setLocal],
    ps_step_putfield hFn hSub,
    ps_step_aload, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
    ps_step_aload, show locsA 3 = .ext (.instant hp.clockNowMs) by simp [locsA, setLocal],
    ps_step_putfield_set hFn hSub,
    ps_step_aload, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
    ps_step_iconst, ps_step_putfield_set hFn hSub,
    show jh.set fnAddr (.instance clsPrune2
      (("label", .i32 1) ::
        (("L$1", .ext (.instant hp.clockNowMs)) ::
          (("L$0", .ext (.coroutineScope 0)) ::
            [("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr),
             ("$maxAge", .i64 maxAge), ("label", .i32 0)].filter (fun x => x.1 != "L$0")).filter
          (fun x => x.1 != "L$1")).filter (fun x => x.1 != "label"))) = jh1 from rfl,
    Jvm.runJvmResFast_invokevirtual_step h (hGetAutos _ _),
    ps_step_dup, ps_step_aload, show locsA 22 = .ext .coroutineSuspended by simp [locsA, setLocal],
    ps_step_if_acmpne_branch hNeSusp,
    ps_prune2_drop43, ps_step_checkcast (hCastIter jh1), ps_step_astore, ps_step_nop,
    ps_step_iconst, ps_step_istore, ps_step_aload,
    ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self, ps_step_astore,
    ps_step_newClass hh.toPsBaseHookCompat,
    show jh1.objects.size = arrAddr from hSize1,
    show (jh1.allocFast (.instance "java/util/ArrayList" [])).2 = jh2 from rfl,
    ps_step_dup, Jvm.runJvmResFast_invokespecial_step h (hArrInit _),
    ps_step_checkcast hCastCol, ps_step_astore, ps_step_iconst, ps_step_istore,
    ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
    ps_step_astore, ps_step_iconst, ps_step_istore,
    ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
    Jvm.runJvmResFast_invokeinterface_step h (hIterCall _),
    ps_step_astore]

private theorem ps_prune2_mid_94_to_end (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h)
    {repoAddr fnAddr arrAddr lid1 fuel : Nat} {maxAge : UInt64}
    {refPaths : List String} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} {fnFields : List (String × DataVal)}
    (hNeAddr : repoAddr ≠ fnAddr)
    (hLid1 : lid1 < 2 ^ 32)
    (hFuel : 165 * (hp.files.filter (fun f => f.dir == psAutosaveDir)).length + 70 ≤ fuel)
    (hLoc0 : locs 0 = .heapRef fnAddr)
    (hLoc2 : locs 2 = .ext (.coroutineScope 0))
    (hLoc3 : locs 3 = .ext (.instant hp.clockNowMs))
    (hLoc8 : locs 8 = .heapRef arrAddr)
    (hLoc22 : locs 22 = .ext .coroutineSuspended)
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hFn : jh.get? fnAddr = some (.instance clsPrune2 fnFields))
    (hFnThis : (fnFields.find? (fun p => p.1 == "this$0")).map Prod.snd = some (.heapRef repoAddr))
    (hFnAge : (fnFields.find? (fun p => p.1 == "$maxAge")).map Prod.snd = some (.i64 maxAge))
    (hArr : jh.get? arrAddr = some (.instance "java/util/ArrayList" [("listId", .i32 lid1.toUInt32)]))
    (hLazy : hp.lazyValues.find? (fun p => p.1 == 0) = some (0, .ext (.okioPath psBasePath)))
    (hList : hp.getList lid1 = refPaths.map Jvm.JvmVal.str)
    (hFilesNodup : (hp.files.map (·.path)).Nodup)
    (hDirNotFile : ∀ f ∈ hp.files, f.path ≠ psAutosaveDir) :
    let matching := hp.files.filter (fun f => f.dir == psAutosaveDir)
    ∃ endSt lists' sets' iters' nextSid' nextIid',
      Jvm.runJvmResFast h fuel
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 94
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 94)
        ⟨94, [], locs, jh, hp⟩ = some (.boxedBool true, endSt) ∧
      PsRepoOnJvmHeap endSt.jvmHeap repoAddr ∧
      endSt.heap = { hp with
        lists := lists', sets := sets', iters := iters'
        pathLinks := (psAutosaveDir, psBasePath, "AutosavedCellStates") :: hp.pathLinks
        nextListId := hp.nextListId + 1, nextSetId := nextSid', nextIterId := nextIid'
        files := (psPruneStepFiles refPaths hp.clockNowMs maxAge hp.pathLinks matching hp.files hp.deletedPaths).1
        deletedPaths := (psPruneStepFiles refPaths hp.clockNowMs maxAge hp.pathLinks matching hp.files hp.deletedPaths).2 } := by
  haveI : Jvm.HasDefaultIsZero h := ⟨hh.isZero?_eq⟩
  dsimp only
  let matching := hp.files.filter (fun f => f.dir == psAutosaveDir)
  let sid := hp.nextSetId
  let hp1 : DataHeap := { hp.setSet sid (refPaths.map Jvm.JvmVal.str) with nextSetId := sid + 1 }
  let hp1b : DataHeap := hp1.recordPathLink psAutosaveDir psBasePath "AutosavedCellStates"
  let lid2 := hp1b.nextListId
  let hp2 : DataHeap :=
    { hp1b.setList lid2 (matching.map (fun f => .ext (.okioPath f.path))) with nextListId := lid2 + 1 }
  have hSub : (clsPrune2 == "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" ||
      h.isSubtypeOf clsPrune2 "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2") = true := by
    simp [clsPrune2]
  have hLidNat : lid1.toUInt32.toNat = lid1 := ps_toUInt32_toNat_of_lt hLid1
  have hCastList : Jvm.evalCheckCast h jh "java/util/List" (.heapRef arrAddr) = some (.heapRef arrAddr) :=
    ps_evalCheckCast_heapRef hh.toPsBaseHookCompat hArr
  have hCastIterArr : Jvm.evalCheckCast h jh "java/lang/Iterable" (.heapRef arrAddr) = some (.heapRef arrAddr) :=
    ps_evalCheckCast_heapRef hh.toPsBaseHookCompat hArr
  have hToSet : Jvm.stepInvokeStaticGeneric h ⟨99, [.heapRef arrAddr], locs, jh, hp⟩
      "kotlin/collections/CollectionsKt" "toSet" "(Ljava/lang/Iterable;)Ljava/util/Set;" =
      .inl (some ⟨100, [.ext (.setRef sid)], locs, jh, hp1⟩) := by
    have hS := hh.stepInvokeStatic_base ⟨99, [.heapRef arrAddr], locs, jh, hp⟩
      "kotlin/collections/CollectionsKt" "toSet" "(Ljava/lang/Iterable;)Ljava/util/Set;"
      (by decide) (by decide) (by decide) (by decide)
    have hRead : jh.readField? (.heapRef arrAddr) "listId" = some (.i32 lid1.toUInt32) := by
      rw [ps_readField?_of_get? hArr]; rfl
    have hExtNone : Jvm.extractListArray? jh arrAddr = none := by
      simp [Jvm.extractListArray?, hArr]
    unfold Jvm.stepInvokeStaticGeneric
    simp only [hExtNone]
    rw [hS]
    change (let elems :=
        match getCollectionId? jh (.heapRef arrAddr) with
        | some lid => hp.getList lid
        | none => []
      let sid0 := hp.nextSetId
      let hp' := { hp.setSet sid0 elems with nextSetId := sid0 + 1 }
      Sum.inl (some (Jvm.JvmState.mk 100 [.ext (.setRef sid0)] locs jh hp'))) = _
    have hColId : getCollectionId? jh (.heapRef arrAddr) = some lid1 := by
      simp only [getCollectionId?, hRead, hLidNat]
    rw [hColId]; dsimp only; rw [hList]
  let locs1 := setLocal locs 4 (.ext (.setRef sid))
  have hL1_0 : locs1 0 = .heapRef fnAddr := by simp [locs1, setLocal, hLoc0]
  have hL1_2 : locs1 2 = .ext (.coroutineScope 0) := by simp [locs1, setLocal, hLoc2]
  have hL1_3 : locs1 3 = .ext (.instant hp.clockNowMs) := by simp [locs1, setLocal, hLoc3]
  have hL1_4 : locs1 4 = .ext (.setRef sid) := by simp [locs1, setLocal]
  have hL1_22 : locs1 22 = .ext .coroutineSuspended := by simp [locs1, setLocal, hLoc22]
  have hLazy1 : hp1.lazyValues.find? (fun p => p.1 == 0) = some (0, .ext (.okioPath psBasePath)) := by
    simpa [hp1, DataHeap.setSet] using hLazy
  have hResolve : Jvm.stepInvokeVirtualGeneric h
      ⟨109, [.str "AutosavedCellStates", .ext (.okioPath psBasePath), .ext (.fileSystem 0)], locs1, jh, hp1⟩
      "okio/Path" "resolve" "(Ljava/lang/String;)Lokio/Path;" =
      .inl (some ⟨110, [.ext (.okioPath psAutosaveDir), .ext (.fileSystem 0)], locs1, jh, hp1b⟩) := by
    have hVir := hh.stepInvokeVirtual_base
      ⟨109, [.str "AutosavedCellStates", .ext (.okioPath psBasePath), .ext (.fileSystem 0)], locs1, jh, hp1⟩
      "okio/Path" "resolve" "(Ljava/lang/String;)Lokio/Path;"
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change h.stepInvokeVirtual _ _ _ _ = _
    rw [hVir]; rfl
  have hCastCont : Jvm.evalCheckCast h jh "kotlin/coroutines/Continuation" (.heapRef fnAddr) =
      some (.heapRef fnAddr) :=
    ps_evalCheckCast_heapRef hh.toPsBaseHookCompat hFn
  let fnFields1 : List (String × DataVal) :=
    ("label", .i32 2) ::
      (("L$2", .ext (.setRef sid)) ::
        (("L$1", .ext (.instant hp.clockNowMs)) ::
          (("L$0", .ext (.coroutineScope 0)) ::
            fnFields.filter (fun p => p.1 != "L$0")).filter
          (fun p => p.1 != "L$1")).filter
        (fun p => p.1 != "L$2")).filter
      (fun p => p.1 != "label")
  let jh1 := jh.set fnAddr (.instance clsPrune2 fnFields1)
  have hRepo1 : PsRepoOnJvmHeap jh1 repoAddr := ps_repoOnJvmHeap_set_ne hRepo _ hNeAddr
  have hFn1 : jh1.get? fnAddr = some (.instance clsPrune2 fnFields1) := Jvm.jvmHeap_get?_set_self hFn
  have hFn1This : (fnFields1.find? (fun p => p.1 == "this$0")).map Prod.snd = some (.heapRef repoAddr) := by
    have hFilt : ∀ (xs : List (String × DataVal)) (k : String), k ≠ "this$0" →
        ((xs.filter (fun p => p.1 != k)).find? (fun p => p.1 == "this$0")).map Prod.snd =
        (xs.find? (fun p => p.1 == "this$0")).map Prod.snd := by
      intro xs k hk
      induction xs with
      | nil => rfl
      | cons hd tl ih =>
        by_cases h1 : hd.1 == "this$0"
        · have hne : (hd.1 != k) = true := by
            have heq : hd.1 = "this$0" := by simpa using h1
            rw [heq]; exact bne_iff_ne.mpr hk.symm
          simp [hne, h1]
        · cases h2 : (hd.1 != k) with
          | true => simp only [List.filter_cons, h2, ↓reduceIte, List.find?_cons, h1, ih]
          | false => simp only [List.filter_cons, h2, Bool.false_eq_true, ↓reduceIte, List.find?_cons, h1, ih]
    simp only [fnFields1, List.find?_cons]
    change (((((fnFields.filter (fun p => p.1 != "L$0")).filter (fun p => p.1 != "L$1")).filter
      (fun p => p.1 != "L$2")).filter (fun p => p.1 != "label")).find?
      (fun p => p.1 == "this$0")).map Prod.snd = _
    rw [hFilt _ _ (by decide), hFilt _ _ (by decide), hFilt _ _ (by decide), hFilt _ _ (by decide)]
    exact hFnThis
  have hFn1Age : (fnFields1.find? (fun p => p.1 == "$maxAge")).map Prod.snd = some (.i64 maxAge) := by
    have hFilt : ∀ (xs : List (String × DataVal)) (k : String), k ≠ "$maxAge" →
        ((xs.filter (fun p => p.1 != k)).find? (fun p => p.1 == "$maxAge")).map Prod.snd =
        (xs.find? (fun p => p.1 == "$maxAge")).map Prod.snd := by
      intro xs k hk
      induction xs with
      | nil => rfl
      | cons hd tl ih =>
        by_cases h1 : hd.1 == "$maxAge"
        · have hne : (hd.1 != k) = true := by
            have heq : hd.1 = "$maxAge" := by simpa using h1
            rw [heq]; exact bne_iff_ne.mpr hk.symm
          simp [hne, h1]
        · cases h2 : (hd.1 != k) with
          | true => simp only [List.filter_cons, h2, ↓reduceIte, List.find?_cons, h1, ih]
          | false => simp only [List.filter_cons, h2, Bool.false_eq_true, ↓reduceIte, List.find?_cons, h1, ih]
    simp only [fnFields1, List.find?_cons]
    change (((((fnFields.filter (fun p => p.1 != "L$0")).filter (fun p => p.1 != "L$1")).filter
      (fun p => p.1 != "L$2")).filter (fun p => p.1 != "label")).find?
      (fun p => p.1 == "$maxAge")).map Prod.snd = _
    rw [hFilt _ _ (by decide), hFilt _ _ (by decide), hFilt _ _ (by decide), hFilt _ _ (by decide)]
    exact hFnAge
  have hListOrNull : Jvm.stepInvokeInterfaceGeneric h
      ⟨124, [.heapRef fnAddr, .ext (.okioPath psAutosaveDir), .ext (.fileSystem 0)], locs1, jh1, hp1b⟩
      "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "listOrNull"
      "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some ⟨125, [.ext (.listRef lid2)], locs1, jh1, hp2⟩) := by
    change h.stepInvokeInterface _ _ _ _ = _
    rw [hh.stepInvokeInterface_eq]
    rfl
  have hNeSusp : Jvm.JvmVal.refEq? h.beqRefExt (.ext (.listRef lid2)) (.ext .coroutineSuspended)
      h.extDisjointFromHeap = some false := by
    rw [hh.beqRefExt_eq]; rfl
  have hCastList2 : Jvm.evalCheckCast h jh1 "java/util/List" (.ext (.listRef lid2)) =
      some (.ext (.listRef lid2)) :=
    ps_evalCheckCast_ext hh.toPsBaseHookCompat jh1 _ _ _ rfl
  have hCastIter2 : Jvm.evalCheckCast h jh1 "java/lang/Iterable" (.ext (.listRef lid2)) =
      some (.ext (.listRef lid2)) :=
    ps_evalCheckCast_ext hh.toPsBaseHookCompat jh1 _ _ _ rfl
  have hCastCol2 : Jvm.evalCheckCast h jh1 "java/util/Collection" (.ext (.listRef lid2)) =
      some (.ext (.listRef lid2)) :=
    ps_evalCheckCast_ext hh.toPsBaseHookCompat jh1 _ _ _ rfl
  have hInstCol2 : Jvm.evalInstanceOf? h jh1 "java/util/Collection" (.ext (.listRef lid2)) = some true := by
    unfold Jvm.evalInstanceOf? Jvm.evalInstanceOf; rw [hh.checkInstanceOf_eq]; rfl
  let locs2 : Nat → DataVal :=
    setLocal (setLocal (setLocal (setLocal locs1 5 (.ext (.listRef lid2)))
      6 (.heapRef repoAddr)) 7 (.i64 maxAge)) 9 (.i32 0)
  have hIsEmpty : Jvm.stepInvokeInterfaceGeneric h
      ⟨162, [.ext (.listRef lid2)], locs2, jh1, hp2⟩
      "java/util/Collection" "isEmpty" "()Z" =
      .inl (some ⟨163, [.i32 (if matching.isEmpty then 1 else 0)], locs2, jh1, hp2⟩) := by
    have hGet2 : hp2.getList lid2 = matching.map (fun f => .ext (.okioPath f.path)) :=
      ps_getList_setList_self hp1b lid2 _
    simpa [List.isEmpty_map] using ps_invokeInterface_list_isEmpty hh.toPsBaseHookCompat hGet2
  -- Advance PC 94 -> PC 163 (just before `ifeq 166`)
  obtain ⟨fMid, rfl⟩ : ∃ fMid, fuel = fMid + 54 := ⟨fuel - 54, by omega⟩
  have hTo163 :
      Jvm.runJvmResFast h (fMid + 54)
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 94
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 94)
        ⟨94, [], locs, jh, hp⟩ =
      Jvm.runJvmResFast h fMid
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 163
        (.ifeq 166 :: .iconst 1 :: .goto 425 :: .aload 5 ::
          .invokeinterface "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;" :: .astore 10 ::
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 169)
        ⟨163, [.i32 (if matching.isEmpty then 1 else 0)], locs2, jh1, hp2⟩ := by
    conv => lhs; rw [ps_prune2_drop94]
    rw [ps_step_nop, ps_step_aload, hLoc8, ps_step_checkcast hCastList, ps_step_nop,
      ps_step_checkcast hCastIterArr, Jvm.runJvmResFast_invokestatic_step h hToSet,
      ps_step_astore, ps_step_nop,
      show setLocal locs 4 (.ext (.setRef sid)) = locs1 from rfl,
      ps_step_aload, hL1_0, ps_step_getfield hFn hSub hFnThis,
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_accessGetFileSystem hh hRepo),
      ps_step_aload, hL1_0, ps_step_getfield hFn hSub hFnThis,
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_accessGetPersistedDataPath hh hRepo hLazy1),
      ps_step_ldcStr, Jvm.runJvmResFast_invokevirtual_step h hResolve,
      ps_step_aload, hL1_0, ps_step_checkcast hCastCont,
      ps_step_aload, hL1_0, ps_step_aload, hL1_2, ps_step_putfield hFn hSub,
      ps_step_aload, hL1_0, ps_step_aload, hL1_3, ps_step_putfield_set hFn hSub,
      ps_step_aload, hL1_0, ps_step_aload, hL1_4, ps_step_putfield_set hFn hSub,
      ps_step_aload, hL1_0, ps_step_iconst, ps_step_putfield_set hFn hSub,
      Jvm.runJvmResFast_invokeinterface_step h hListOrNull,
      ps_step_dup, ps_step_aload, hL1_22, ps_step_if_acmpne_branch hNeSusp,
      ps_prune2_drop141, ps_step_checkcast hCastList2, ps_step_dup,
      Jvm.runJvmResFast_ifnonnull_branch h (by rfl),
      ps_prune2_drop146, ps_step_checkcast hCastIter2, ps_step_astore,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL1_0,
      ps_step_getfield hFn1 hSub hFn1This, ps_step_astore,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), hL1_0,
      ps_step_getfield hFn1 hSub hFn1Age, ps_step_lstore, ps_step_nop, ps_step_iconst, ps_step_istore,
      show setLocal (setLocal (setLocal (setLocal locs1 5 (.ext (.listRef lid2)))
        6 (.heapRef repoAddr)) 7 (.i64 maxAge)) 9 (.i32 0) = locs2 from rfl,
      ps_step_aload, show locs2 5 = .ext (.listRef lid2) by simp [locs2, setLocal],
      ps_step_instanceof hInstCol2, Jvm.runJvmResFast_ifeq_fallthrough h (by rfl),
      ps_step_aload, show locs2 5 = .ext (.listRef lid2) by simp [locs2, setLocal],
      ps_step_checkcast hCastCol2, Jvm.runJvmResFast_invokeinterface_step h hIsEmpty]
  cases hMatch : matching with
  | nil =>
    obtain ⟨fEnd, rfl⟩ : ∃ fEnd, fMid = fEnd + 5 := ⟨fMid - 5, by omega⟩
    refine ⟨⟨426, [.boxedBool true], locs2, jh1, hp2⟩, hp2.lists, hp2.sets, hp2.iters,
      hp2.nextSetId, hp2.nextIterId, ?_, hRepo1, ?_⟩
    · rw [hTo163, hMatch]; simp only [List.isEmpty_nil, ↓reduceIte]
      rw [Jvm.runJvmResFast_ifeq_fallthrough h (by rfl), ps_step_iconst, Jvm.runJvmResFast_goto,
        ps_prune2_drop425, Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_boxBoolean hh),
        ps_step_areturn]
      rfl
    · rw [show hp.files.filter (fun f => f.dir == psAutosaveDir) = [] from hMatch]
      unfold psPruneStepFiles
      simp only [hp2, hp1b, hp1, lid2, DataHeap.recordPathLink, DataHeap.setList, DataHeap.setSet]
  | cons mhd mtl =>
    have hMLen : matching.length = (hp.files.filter (fun f => f.dir == psAutosaveDir)).length := rfl
    obtain ⟨fLoop, rfl⟩ : ∃ fLoop, fMid = fLoop + 4 := ⟨fMid - 4, by simp [matching, hMatch] at hFuel; omega⟩
    let iid1 := hp2.nextIterId
    let hp3 : DataHeap :=
      { hp2.setIter iid1 (matching.map (fun f => .ext (.okioPath f.path))) with nextIterId := iid1 + 1 }
    have hGet2 : hp2.getList lid2 = matching.map (fun f => .ext (.okioPath f.path)) :=
      ps_getList_setList_self hp1b lid2 _
    have hIter2 : Jvm.stepInvokeInterfaceGeneric h
        ⟨167, [.ext (.listRef lid2)], locs2, jh1, hp2⟩
        "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;" =
        .inl (some ⟨168, [.ext (.iterRef iid1)], locs2, jh1, hp3⟩) :=
      ps_invokeInterface_list_iterator hh.toPsBaseHookCompat hGet2
    have hMatchNodup : (matching.map (·.path)).Nodup := by
      have hSub : (hp.files.filter (fun f => f.dir == psAutosaveDir)).Sublist hp.files :=
        List.filter_sublist
      exact hFilesNodup.sublist (hSub.map (·.path))
    have hMatchIn : ∀ f ∈ matching, hp3.findFile? f.path = some f := by
      intro f hf
      have hfMem : f ∈ hp.files := (List.mem_filter.mp hf).1
      simpa [hp3, hp2, hp1b, hp1, DataHeap.findFile?, DataHeap.recordPathLink,
        DataHeap.setIter, DataHeap.setList, DataHeap.setSet] using
        ps_find?_of_mem_nodup hFilesNodup hfMem
    have hLoop := ps_prune2_loop2 h hh refPaths hp.clockNowMs maxAge sid iid1 repoAddr fnAddr
      hNeAddr matching fLoop (by rw [hMLen]; omega) (setLocal locs2 10 (.ext (.iterRef iid1))) jh1 hp3 fnFields1
      (by simp [locs2, setLocal, hL1_0])
      (by simp [locs2, setLocal, hL1_3])
      (by simp [locs2, setLocal, hL1_4])
      (by simp [locs2, setLocal])
      (by simp [locs2, setLocal])
      (by simp [setLocal])
      (by simp [locs2, setLocal, hL1_22])
      hRepo1 hFn1
      (by simpa [hp3, hp2, hp1b, hp1, DataHeap.recordPathLink, DataHeap.setIter, DataHeap.setList, DataHeap.setSet] using hLazy)
      (by simpa [hp3, hp2, hp1b, DataHeap.getSet, DataHeap.recordPathLink, DataHeap.setIter, DataHeap.setList] using
        ps_getSet_setSet_self hp sid _)
      (by simpa [hp3, DataHeap.getIter] using ps_getIter_setIter_self hp2 iid1 _)
      hMatchNodup hMatchIn
    rcases hLoop with ⟨endSt, iters', hRun, hRepo', hHp'⟩
    have hStepLinksEq : ∀ (rem0 : List HeapFileRec) (fs0 : List HeapFileRec) (del0 : List String),
        (∀ f ∈ rem0, f.path ≠ psAutosaveDir) →
        psPruneStepFiles refPaths hp.clockNowMs maxAge
          ((psAutosaveDir, psBasePath, "AutosavedCellStates") :: hp.pathLinks) rem0 fs0 del0 =
        psPruneStepFiles refPaths hp.clockNowMs maxAge hp.pathLinks rem0 fs0 del0 := by
      intro rem0
      induction rem0 with
      | nil => intro _ _ _; rfl
      | cons g gs ih =>
        intro fs0 del0 hNe
        have hgNe : (psAutosaveDir == g.path) = false :=
          beq_false_of_ne (Ne.symm (hNe g (List.mem_cons_self ..)))
        unfold psPruneStepFiles
        dsimp only
        simp only [List.find?_cons, hgNe, Bool.false_and]
        let relG := match hp.pathLinks.find? (fun t => t.1 == g.path && t.2.1 == psBasePath) with
          | some (_, _, child) => child | none => if g.relPath == "" then g.path else g.relPath
        change (if refPaths.contains relG then _ else _) = (if refPaths.contains relG then _ else _)
        split
        · exact ih fs0 del0 (fun x hx => hNe x (List.mem_cons_of_mem _ hx))
        · split
          · exact ih _ _ (fun x hx => hNe x (List.mem_cons_of_mem _ hx))
          · exact ih fs0 del0 (fun x hx => hNe x (List.mem_cons_of_mem _ hx))
    have hLinksEq := hStepLinksEq matching hp.files hp.deletedPaths
      (fun f hf => hDirNotFile f (List.mem_filter.mp hf).1)
    refine ⟨endSt, hp2.lists, hp1.sets, iters', hp1.nextSetId, hp3.nextIterId, ?_, hRepo', ?_⟩
    · rw [hTo163]
      have hNotEmpty : matching.isEmpty = false := by simp [hMatch]
      rw [hNotEmpty]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Jvm.runJvmResFast_ifeq_branch h (by rfl), ps_prune2_drop166,
        ps_step_aload, show locs2 5 = .ext (.listRef lid2) by simp [locs2, setLocal],
        Jvm.runJvmResFast_invokeinterface_step h hIter2, ps_step_astore, hRun]
    · rw [hHp']
      have hLinksEq' :
          psPruneStepFiles refPaths hp.clockNowMs maxAge
            ((psAutosaveDir, psBasePath, "AutosavedCellStates") :: hp.pathLinks) matching hp.files hp.deletedPaths =
          psPruneStepFiles refPaths hp.clockNowMs maxAge hp.pathLinks matching hp.files hp.deletedPaths := hLinksEq
      simp only [hp3, hp2, hp1b, hp1, lid2, DataHeap.recordPathLink,
        DataHeap.setIter, DataHeap.setList, DataHeap.setSet, hLinksEq']
      rfl

theorem ps_prune2_exec (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h)
    {repoAddr fnAddr fuel : Nat} {maxAge : UInt64}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hNeAddr : repoAddr ≠ fnAddr)
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hFn : jh.get? fnAddr = some (.instance clsPrune2
      [("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr),
       ("$maxAge", .i64 maxAge), ("label", .i32 0)]))
    (hWf : PsHeapWellFormed hp)
    (hLid : hp.nextListId + 1 < 2 ^ 32)
    (hFuel : psPruneInnerFuel hp ≤ fuel) :
    let matching := hp.files.filter (fun f => f.dir == psAutosaveDir)
    let refPaths := psAutosavedRelPaths hp.dbCellStates
    ∃ endSt lists' sets' iters' nextSid' nextIid',
      Jvm.runJvmResFast h fuel
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh) =
        some (.boxedBool true, endSt) ∧
      PsRepoOnJvmHeap endSt.jvmHeap repoAddr ∧
      endSt.heap = { hp with
        lists := lists', sets := sets', iters := iters'
        pathLinks := (psAutosaveDir, psBasePath, "AutosavedCellStates") :: hp.pathLinks
        nextListId := hp.nextListId + 3, nextSetId := nextSid', nextIterId := nextIid'
        files := (psPruneStepFiles refPaths hp.clockNowMs maxAge hp.pathLinks matching hp.files hp.deletedPaths).1
        deletedPaths := (psPruneStepFiles refPaths hp.clockNowMs maxAge hp.pathLinks matching hp.files hp.deletedPaths).2 } := by
  dsimp only
  have hAutosLen : (hp.dbCellStates.filter (fun p => p.2.wasAutosaved)).length ≤ hp.dbCellStates.length :=
    List.length_filter_le _ _
  have hMatchLen : (hp.files.filter (fun f => f.dir == psAutosaveDir)).length ≤ hp.files.length :=
    List.length_filter_le _ _
  have hFuelUnfold : 200 + 40 * hp.dbCellStates.length + 180 * hp.files.length ≤ fuel := hFuel
  have hFuel55 : 55 ≤ fuel := by omega
  have hEntry := ps_prune2_entry_to_64 h hh (hp := hp) hNeAddr hRepo hFn hFuel55
  rcases hEntry with ⟨locs64, jh64, fnFields64, hL0, hL2, hL3, hL8, hL12, hL22,
    hRepo64, hFn64, hFnThis, hFnAge, hArr64, hRunEntry⟩
  let autos := hp.dbCellStates.filter (fun p => p.2.wasAutosaved)
  let lid0 := hp.nextListId
  let lid1 := lid0 + 1
  let iid0 := hp.nextIterId
  let hp3 : DataHeap :=
    { ((hp.setList lid0 (autos.map (fun p => .ext (.dbCellState p.1)))).setList lid1 []).setIter iid0
        (autos.map (fun p => .ext (.dbCellState p.1))) with
      nextListId := lid1 + 1
      nextIterId := iid0 + 1 }
  have hDbAutos : ∀ p ∈ autos, hp3.getDbCellState? p.1 = some p.2 := by
    intro p hpMem
    have hMem : p ∈ hp.dbCellStates := (List.mem_filter.mp hpMem).1
    have hFind : ∀ (db : List (Nat × DbCellStateRec)), (db.map Prod.fst).Nodup → p ∈ db →
        db.find? (fun q => q.1 == p.1) = some p := by
      intro db hNodup hm
      induction db with
      | nil => cases hm
      | cons hd tl ih =>
        simp only [List.map_cons, List.nodup_cons] at hNodup
        rcases List.mem_cons.mp hm with rfl | htl
        · simp
        · have hne : (hd.1 == p.1) = false := by
            apply beq_false_of_ne
            intro heq; apply hNodup.1; rw [heq]; exact List.mem_map.mpr ⟨p, htl, rfl⟩
          simp [hne, ih hNodup.2 htl]
    have hF := hFind hp.dbCellStates hWf.dbKeysUnique hMem
    simp [hp3, DataHeap.getDbCellState?, DataHeap.setIter, DataHeap.setList, hF]
  have hAutosLen' : autos.length = (hp.dbCellStates.filter (fun p => p.2.wasAutosaved)).length := rfl
  have hLoop1 := ps_prune2_loop1 h hh autos [] iid0 lid1 jh.objects.size hLid
    (fuel - 55) (by omega) locs64 jh64 hp3 hL12 hL8 hArr64 hDbAutos
    (by simp [hp3, DataHeap.getIter, DataHeap.setIter])
    (by simp [hp3, DataHeap.getList, DataHeap.setIter, DataHeap.setList])
  rcases hLoop1 with ⟨fuel94, locs94, iters94, lists94, hF94, hL94Le, hL94_22, hList94, hRunLoop1⟩
  let hp94 : DataHeap := { hp3 with iters := iters94, lists := lists94 }
  have hMid := ps_prune2_mid_94_to_end h hh (fuel := fuel94) (locs := locs94) (hp := hp94)
    (refPaths := psAutosavedRelPaths hp.dbCellStates) hNeAddr hLid
    (by
      have hF : hp94.files = hp.files := by simp [hp94, hp3, DataHeap.setIter, DataHeap.setList]
      rw [hF]; omega)
    (by rw [hL94Le 0 (by omega)]; exact hL0)
    (by rw [hL94Le 2 (by omega)]; exact hL2)
    (by rw [hL94Le 3 (by omega)]; simpa [hp94, hp3, DataHeap.setIter, DataHeap.setList] using hL3)
    (by rw [hL94Le 8 (by omega)]; exact hL8)
    (by rw [hL94_22]; exact hL22)
    hRepo64 hFn64 hFnThis hFnAge hArr64
    (by simpa [hp94, hp3, DataHeap.setIter, DataHeap.setList] using hWf.persistedPath)
    (by simpa [psAutosavedRelPaths, autos] using hList94)
    (by simpa [hp94, hp3, DataHeap.setIter, DataHeap.setList] using hWf.filePathsUnique)
    (by simpa [hp94, hp3, DataHeap.setIter, DataHeap.setList] using hWf.autosaveDirNotFile)
  rcases hMid with ⟨endSt, lists', sets', iters', nextSid', nextIid', hRunMid, hRepoEnd, hHpEnd⟩
  refine ⟨endSt, lists', sets', iters', nextSid', nextIid', ?_, hRepoEnd, ?_⟩
  · rw [hRunEntry, hRunLoop1, hRunMid]
  · rw [hHpEnd]
    simp only [hp94, hp3, lid1, lid0, DataHeap.setIter, DataHeap.setList, Nat.add_assoc]

/-! #### Pure List-Algebra Equivalence of `psPruneStepFiles` and `psShouldDeleteFile` -/

def psMatchDeletePred (refPaths : List String) (clockNowMs maxAge : UInt64)
    (links : List (String × String × String)) (f : HeapFileRec) : Bool :=
  let rel :=
    match links.find? (fun t => t.1 == f.path && t.2.1 == psBasePath) with
    | some (_, _, child) => child
    | none => if f.relPath == "" then f.path else f.relPath
  !(refPaths.contains rel) && i64Slt maxAge (clockNowMs - f.lastModMs?.getD clockNowMs)

theorem ps_pruneStepFiles_general (refPaths : List String) (clockNowMs maxAge : UInt64)
    (links : List (String × String × String))
    (rem files : List HeapFileRec) (deleted : List String) :
    psPruneStepFiles refPaths clockNowMs maxAge links rem files deleted =
      (files.filter (fun x => !(rem.any (fun r =>
          psMatchDeletePred refPaths clockNowMs maxAge links r && (x.path == r.path)))),
       ((rem.filter (psMatchDeletePred refPaths clockNowMs maxAge links)).map (·.path)).reverse ++ deleted) := by
  induction rem generalizing files deleted with
  | nil =>
    simp only [psPruneStepFiles, List.any_nil, Bool.not_false, List.filter_nil, List.map_nil,
      List.reverse_nil, List.nil_append]
    exact Prod.ext (List.filter_eq_self.mpr (fun _ _ => rfl)).symm rfl
  | cons f rest ih =>
    let rel :=
      match links.find? (fun t => t.1 == f.path && t.2.1 == psBasePath) with
      | some (_, _, child) => child
      | none => if f.relPath == "" then f.path else f.relPath
    have hRelDef : (match links.find? (fun t => t.1 == f.path && t.2.1 == psBasePath) with
      | some (_, _, child) => child | none => if f.relPath == "" then f.path else f.relPath) = rel := rfl
    cases hMem : refPaths.contains rel with
    | true =>
      have hPredF : psMatchDeletePred refPaths clockNowMs maxAge links f = false := by
        unfold psMatchDeletePred; dsimp only; rw [hRelDef, hMem]; rfl
      have hStepF : psPruneStepFiles refPaths clockNowMs maxAge links (f :: rest) files deleted =
          psPruneStepFiles refPaths clockNowMs maxAge links rest files deleted := by
        conv => lhs; unfold psPruneStepFiles
        dsimp only; rw [hRelDef, hMem]; rfl
      rw [hStepF, ih]
      simp only [List.any_cons, hPredF, Bool.false_and, Bool.false_or, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
    | false =>
      cases hOld : i64Slt maxAge (clockNowMs - f.lastModMs?.getD clockNowMs) with
      | true =>
        have hPredF : psMatchDeletePred refPaths clockNowMs maxAge links f = true := by
          unfold psMatchDeletePred; dsimp only; rw [hRelDef, hMem]; simp [hOld]
        have hStepF : psPruneStepFiles refPaths clockNowMs maxAge links (f :: rest) files deleted =
            psPruneStepFiles refPaths clockNowMs maxAge links rest
              (files.filter (fun x => x.path != f.path)) (f.path :: deleted) := by
          conv => lhs; unfold psPruneStepFiles
          dsimp only; rw [hRelDef, hMem]; simp [hOld]
        rw [hStepF, ih]
        simp only [List.any_cons, hPredF, Bool.true_and, List.filter_cons, ↓reduceIte,
          List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        refine Prod.ext ?_ rfl
        rw [List.filter_filter]
        apply List.filter_congr
        intro x _
        cases hEq : (x.path == f.path) <;> simp [bne, hEq]
      | false =>
        have hPredF : psMatchDeletePred refPaths clockNowMs maxAge links f = false := by
          unfold psMatchDeletePred; dsimp only; rw [hRelDef, hMem]; simp [hOld]
        have hStepF : psPruneStepFiles refPaths clockNowMs maxAge links (f :: rest) files deleted =
            psPruneStepFiles refPaths clockNowMs maxAge links rest files deleted := by
          conv => lhs; unfold psPruneStepFiles
          dsimp only; rw [hRelDef, hMem]; simp [hOld]
        rw [hStepF, ih]
        simp only [List.any_cons, hPredF, Bool.false_and, Bool.false_or, List.filter_cons, Bool.false_eq_true, ↓reduceIte]

theorem ps_relativeOf_eq_link_of_mem {hp : DataHeap} (hWf : PsHeapWellFormed hp)
    {f : HeapFileRec} (hf : f ∈ hp.files) :
    hp.relativeOf f.path psBasePath =
      match hp.pathLinks.find? (fun t => t.1 == f.path && t.2.1 == psBasePath) with
      | some (_, _, child) => child
      | none => if f.relPath == "" then f.path else f.relPath := by
  unfold DataHeap.relativeOf DataHeap.findFile?
  rw [ps_find?_of_mem_nodup hWf.filePathsUnique hf]
  rfl

theorem ps_pruneStepFiles_eq_shouldDelete {hp : DataHeap} (hWf : PsHeapWellFormed hp)
    (maxAge : UInt64) :
    let matching := hp.files.filter (fun f => f.dir == psAutosaveDir)
    let refPaths := psAutosavedRelPaths hp.dbCellStates
    psPruneStepFiles refPaths hp.clockNowMs maxAge hp.pathLinks matching hp.files hp.deletedPaths =
      (hp.files.filter (fun f => !psShouldDeleteFile hp maxAge f),
       ((hp.files.filter (psShouldDeleteFile hp maxAge)).map (·.path)).reverse ++ hp.deletedPaths) := by
  dsimp only
  rw [ps_pruneStepFiles_general]
  have hPredEq : ∀ f ∈ hp.files,
      ((f.dir == psAutosaveDir) &&
        psMatchDeletePred (psAutosavedRelPaths hp.dbCellStates) hp.clockNowMs maxAge hp.pathLinks f) =
      psShouldDeleteFile hp maxAge f := by
    intro f hf
    simp only [psShouldDeleteFile, psMatchDeletePred, ps_relativeOf_eq_link_of_mem hWf hf, Bool.and_assoc]
  refine Prod.ext ?_ ?_
  · apply List.filter_congr
    intro x hx
    congr 1
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hAny
      rcases List.any_eq_true.mp hAny with ⟨r, hrMem, hrCond⟩
      rcases List.mem_filter.mp hrMem with ⟨hrFiles, hrDir⟩
      rcases Bool.and_eq_true _ _ |>.mp hrCond with ⟨hrPred, hPathEq⟩
      have hEq : x = r := by
        have hxFind := ps_find?_of_mem_nodup hWf.filePathsUnique hx
        have hrFind := ps_find?_of_mem_nodup hWf.filePathsUnique hrFiles
        have hpeq : x.path = r.path := eq_of_beq hPathEq
        rw [hpeq] at hxFind
        exact Option.some.inj (hxFind.symm.trans hrFind)
      subst hEq
      rw [← hPredEq x hx]
      simp [hrDir, hrPred]
    · intro hDel
      rw [← hPredEq x hx] at hDel
      rcases Bool.and_eq_true _ _ |>.mp hDel with ⟨hxDir, hxPred⟩
      exact List.any_eq_true.mpr ⟨x, List.mem_filter.mpr ⟨hx, hxDir⟩, by simp [hxPred]⟩
  · dsimp only
    congr 1
    congr 1
    congr 1
    rw [List.filter_filter]
    apply List.filter_congr
    intro f hf
    rw [Bool.and_comm]
    exact hPredEq f hf

/-! #### Full Universal Execution of `CellStateRepositoryImpl.pruneUnusedAutosavedCellStates` -/

theorem ps_prune_outer_prog_def :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog =
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "dispatchers" "Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;" ::
    .invokeinterface "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" "getIO" "()Lkotlin/coroutines/CoroutineContext;" ::
    .newClass "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" ::
    .dup :: .aload 0 :: .lload 1 :: .aconstNull ::
    .invokespecial "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "<init>" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;JLkotlin/coroutines/Continuation;)V" ::
    .checkcast "kotlin/jvm/functions/Function2" ::
    .ldcStr "com.alexvanyo.composelife.data.CellStateRepositoryImpl" ::
    .ldcStr "pruneUnusedAutosavedCellStates-VtjQ1oo" ::
    .ldcStr "CellStateRepositoryImpl.kt" ::
    .iconst 164 :: .iconst 4 :: .anewarray "java/lang/Object" ::
    .dup :: .iconst 0 :: .ldcStr "this" :: .aastore ::
    .dup :: .iconst 1 :: .aload 0 :: .aastore ::
    .dup :: .iconst 2 :: .ldcStr "maxAge" :: .aastore ::
    .dup :: .iconst 3 :: .lload 1 ::
    .invokestatic "java/lang/Long" "valueOf" "(J)Ljava/lang/Long;" :: .aastore ::
    .aload 3 ::
    .invokestatic "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation" "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" ::
    .invokestatic "kotlinx/coroutines/BuildersKt" "withContext" "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .areturn :: [] := by
  jvm_rfl

private theorem ps_repoStepInvokeStatic_withContext_prune2 {wf rf af cf pf pc fnAddr : Nat}
    {ctx cont : DataVal} {rest : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} {fields : List (String × DataVal)}
    {rv : DataVal} {endSt : DataState}
    (hFn : jh.get? fnAddr = some (.instance clsPrune2 fields))
    (hRun : Jvm.runJvmResFast (psMidHooks wf rf) pf
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp
          (jh.writeField fnAddr "L$0" (.ext (.coroutineScope 0)))) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (psRepoHooks wf rf af cf pf)
      ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
      "kotlinx/coroutines/BuildersKt" "withContext"
      "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  rw [show Jvm.stepInvokeStaticGeneric (psRepoHooks wf rf af cf pf)
        ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
        "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      psRepoStepInvokeStatic wf rf af cf pf
        ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
        "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
      from rfl]
  unfold psRepoStepInvokeStatic
  simp only [hFn, clsPrune2, hRun]

/-- Universal symbolic execution of the real lifted JVM bytecode
`CellStateRepositoryImpl.pruneUnusedAutosavedCellStates` under `psRepoHooks`, for ANY
well-formed database+filesystem heap `hp`, ANY repository heap `jh`, and ANY `maxAge : UInt64`. -/
theorem ps_pruneUnusedAutosavedCellStates_exec
    {wf rf af cf pf outerFuel repoAddr : Nat}
    {maxAge : UInt64} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hWf : PsHeapWellFormed hp)
    (hLid : hp.nextListId + 1 < 2 ^ 32)
    (hInnerFuel : psPruneInnerFuel hp ≤ pf)
    (hOuterFuel : 38 ≤ outerFuel) :
    ∃ endSt lists' sets' iters' nextSid' nextIid',
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) outerFuel
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 maxAge), (3, .ext (.continuation 0))] hp jh) =
        some (.boxedBool true, endSt) ∧
      PsRepoOnJvmHeap endSt.jvmHeap repoAddr ∧
      endSt.heap = { hp with
        lists := lists', sets := sets', iters := iters'
        pathLinks := (psAutosaveDir, psBasePath, "AutosavedCellStates") :: hp.pathLinks
        nextListId := hp.nextListId + 3, nextSetId := nextSid', nextIterId := nextIid'
        files := hp.files.filter (fun f => !psShouldDeleteFile hp maxAge f)
        deletedPaths :=
          ((hp.files.filter (psShouldDeleteFile hp maxAge)).map (·.path)).reverse ++ hp.deletedPaths } := by
  have hBase : PsBaseHookCompat (psRepoHooks wf rf af cf pf) :=
    { isZero?_eq := rfl, checkCast_eq := rfl, isSubtypeOf_eq := rfl, checkInstanceOf_eq := rfl,
      beqRefExt_eq := rfl, extDisjoint_eq := rfl, resolveStatic_eq := rfl, stepNewClass_eq := rfl,
      stepInvokeInterface_eq := rfl, stepInvokeDynamic_eq := rfl, formatConcatArgExt_eq := rfl }
  -- Construct the concrete `jh7` that `ps_prune_outer_abstract` reaches at PC 35
  let fnAddr := jh.objects.size
  have hNeAddr : repoAddr ≠ fnAddr := by
    have hlt := Jvm.jvmHeap_get?_some_lt hRepo.1; omega
  let jh1 := (jh.allocFast (.instance clsPrune2 [])).2
  have hFn1 : jh1.get? fnAddr = some (.instance clsPrune2 []) := ps_allocFast_get?_self jh _
  have hRepo1 : PsRepoOnJvmHeap jh1 repoAddr := by
    rw [show jh1 = (jh.alloc (.instance clsPrune2 [])).2 from ps_allocFast_snd_eq_alloc _ _]
    exact ps_repoOnJvmHeap_alloc hRepo _
  let jh2 := jh1.setFast fnAddr (.instance clsPrune2
    [("this$0", .heapRef repoAddr), ("$maxAge", .i64 maxAge), ("label", .i32 0)])
  have hJh2Eq : jh2 = jh1.set fnAddr (.instance clsPrune2
      [("this$0", .heapRef repoAddr), ("$maxAge", .i64 maxAge), ("label", .i32 0)]) :=
    ps_setFast_eq_set _ _ _
  have hFn2 : jh2.get? fnAddr = some (.instance clsPrune2
      [("this$0", .heapRef repoAddr), ("$maxAge", .i64 maxAge), ("label", .i32 0)]) := by
    rw [hJh2Eq]; exact Jvm.jvmHeap_get?_set_self hFn1
  have hRepo2 : PsRepoOnJvmHeap jh2 repoAddr := by
    rw [hJh2Eq]; exact ps_repoOnJvmHeap_set_ne hRepo1 _ hNeAddr
  let arrAddr := jh2.objects.size
  let jh3 := (jh2.alloc (.objArray "java/lang/Object" (Array.replicate 4 (Jvm.JvmVal.null : DataVal)))).2
  have hFnNeArr : fnAddr ≠ arrAddr := by have hlt := Jvm.jvmHeap_get?_some_lt hFn2; omega
  have hRepoNeArr : repoAddr ≠ arrAddr := by have hlt := Jvm.jvmHeap_get?_some_lt hRepo2.1; omega
  let e1 : Array DataVal := (Array.replicate 4 (Jvm.JvmVal.null : DataVal)).set (UInt32.toNat 0) (.str "this") (by decide)
  let e2 : Array DataVal := e1.set (UInt32.toNat 1) (.heapRef repoAddr) (by simp [e1])
  let e3 : Array DataVal := e2.set (UInt32.toNat 2) (.str "maxAge") (by simp [e2, e1])
  let e4 : Array DataVal := e3.set (UInt32.toNat 3) (.boxedLong maxAge) (by simp [e3, e2, e1])
  let jh7 := (((jh3.set arrAddr (.objArray "java/lang/Object" e1)).set arrAddr
    (.objArray "java/lang/Object" e2)).set arrAddr (.objArray "java/lang/Object" e3)).set arrAddr
    (.objArray "java/lang/Object" e4)
  have hRepo7 : PsRepoOnJvmHeap jh7 repoAddr :=
    ps_repoOnJvmHeap_set_ne (ps_repoOnJvmHeap_set_ne (ps_repoOnJvmHeap_set_ne
      (ps_repoOnJvmHeap_set_ne (ps_repoOnJvmHeap_alloc hRepo2 _) _ hRepoNeArr) _ hRepoNeArr) _ hRepoNeArr) _ hRepoNeArr
  have hFn7 : jh7.get? fnAddr = some (.instance clsPrune2
      [("this$0", .heapRef repoAddr), ("$maxAge", .i64 maxAge), ("label", .i32 0)]) := by
    have hFn3 : jh3.get? fnAddr = some (.instance clsPrune2
        [("this$0", .heapRef repoAddr), ("$maxAge", .i64 maxAge), ("label", .i32 0)]) := by
      have hlt := Jvm.jvmHeap_get?_some_lt hFn2
      simpa [jh3, Jvm.jvmHeap_get?_alloc_old jh2 _ hlt] using hFn2
    rw [Jvm.jvmHeap_get?_set_ne _ _ hFnNeArr, Jvm.jvmHeap_get?_set_ne _ _ hFnNeArr,
      Jvm.jvmHeap_get?_set_ne _ _ hFnNeArr, Jvm.jvmHeap_get?_set_ne _ _ hFnNeArr]
    exact hFn3
  -- Notice `ps_prune_outer_abstract` calls `hWithCtx` on `jh7`!
  -- Actually `hWithCtx` is universally quantified over `jh7`, so we run `ps_prune2_exec` inside `ps_prune_outer_abstract` directly?
  -- Even simpler: let `jh7` be fixed in `ps_prune_outer_abstract`! Wait — `ps_prune_outer_abstract` only passes THIS exact `jh7`,
  -- so let's run `ps_prune2_exec` for ANY `jh7` matching `hFn7` and `hRepo7`? No, `innerEnd` depends on `jh7`, so let's pass `jh7` explicitly!
  let jh7' := jh7.writeField fnAddr "L$0" (.ext (.coroutineScope 0))
  have hJh7'Eq : jh7' = jh7.set fnAddr (.instance clsPrune2
      [("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr),
       ("$maxAge", .i64 maxAge), ("label", .i32 0)]) :=
    ps_writeField_eq_set hFn7 "L$0" (.ext (.coroutineScope 0))
  have hFn7' : jh7'.get? fnAddr = some (.instance clsPrune2
      [("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr),
       ("$maxAge", .i64 maxAge), ("label", .i32 0)]) := by
    rw [hJh7'Eq]; exact Jvm.jvmHeap_get?_set_self hFn7
  have hRepo7' : PsRepoOnJvmHeap jh7' repoAddr := by
    rw [hJh7'Eq]; exact ps_repoOnJvmHeap_set_ne hRepo7 _ hNeAddr
  have hInner := ps_prune2_exec (psMidHooks wf rf) (ps_prune2Compat_psMidHooks wf rf)
    hNeAddr hRepo7' hFn7' hWf hLid hInnerFuel
  rcases hInner with ⟨innerEnd, lists', sets', iters', nextSid', nextIid',
    hInnerRun, hInnerRepo, hInnerHp⟩
  -- Use a 1-arg wrapper so `jh7` matches identically without universal quantification
  have hRunOuter :
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) outerFuel
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 maxAge), (3, .ext (.continuation 0))] hp jh) =
      some (.boxedBool true,
        ⟨36, [.boxedBool true],
          (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 maxAge), (3, .ext (.continuation 0))] hp jh).locals,
          innerEnd.jvmHeap, innerEnd.heap⟩) := by
    -- We'll check `ps_prune_outer_abstract` directly below!
    have hAux : ∀ (h : Jvm.JvmHooks DataExt DataHeap),
        PsBaseHookCompat h →
        (∀ st, h.stepInvokeSpecial st
          "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "<init>"
          "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;JLkotlin/coroutines/Continuation;)V" =
        dataStepInvokeSpecial st
          "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "<init>"
          "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;JLkotlin/coroutines/Continuation;)V") →
        (∀ st, h.stepInvokeStatic st "java/lang/Long" "valueOf" "(J)Ljava/lang/Long;" =
          dataStepInvokeStatic st "java/lang/Long" "valueOf" "(J)Ljava/lang/Long;") →
        (Jvm.stepInvokeStaticGeneric h
          ⟨35, [.ext (.continuation 0), .heapRef fnAddr, .ext .coroutineContext],
            (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 maxAge), (3, .ext (.continuation 0))] hp jh).locals,
            jh7, hp⟩
          "kotlinx/coroutines/BuildersKt" "withContext"
          "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
          .inl (some ⟨36, [.boxedBool true],
            (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 maxAge), (3, .ext (.continuation 0))] hp jh).locals,
            innerEnd.jvmHeap, innerEnd.heap⟩)) →
        Jvm.runJvmResFast h outerFuel
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
          (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 maxAge), (3, .ext (.continuation 0))] hp jh) =
        some (.boxedBool true,
          ⟨36, [.boxedBool true],
            (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 maxAge), (3, .ext (.continuation 0))] hp jh).locals,
            innerEnd.jvmHeap, innerEnd.heap⟩) := by
      intro h hB hSp hLongS hWC
      obtain ⟨f0, rfl⟩ : ∃ f0, outerFuel = f0 + 38 := ⟨outerFuel - 38, by omega⟩
      let locs := (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 maxAge), (3, .ext (.continuation 0))] hp jh).locals
      have hL0 : locs 0 = .heapRef repoAddr := rfl
      have hL1 : locs 1 = .i64 maxAge := rfl
      have hL3 : locs 3 = .ext (.continuation 0) := rfl
      have hSubRepo : (clsCellStateRepositoryImpl == "com/alexvanyo/composelife/data/CellStateRepositoryImpl" ||
          h.isSubtypeOf clsCellStateRepositoryImpl "com/alexvanyo/composelife/data/CellStateRepositoryImpl") = true := by
        rw [hB.isSubtypeOf_eq]; rfl
      have hGetIO : Jvm.stepInvokeInterfaceGeneric h ⟨2, [.ext (.dispatchers 0)], locs, jh, hp⟩
          "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" "getIO"
          "()Lkotlin/coroutines/CoroutineContext;" =
          .inl (some ⟨3, [.ext .coroutineContext], locs, jh, hp⟩) := by
        change h.stepInvokeInterface _ _ _ _ = _
        rw [hB.stepInvokeInterface_eq]; rfl
      have hPruneInit : Jvm.stepInvokeSpecialGeneric h
          ⟨8, [.null, .i64 maxAge, .heapRef repoAddr, .heapRef fnAddr, .heapRef fnAddr, .ext .coroutineContext],
            locs, jh1, hp⟩
          "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "<init>"
          "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;JLkotlin/coroutines/Continuation;)V" =
          .inl (some ⟨9, [.heapRef fnAddr, .ext .coroutineContext], locs, jh2, hp⟩) := by
        change h.stepInvokeSpecial _ _ _ _ = _; rw [hSp]; rfl
      have hCastFn2 : Jvm.evalCheckCast h jh2 "kotlin/jvm/functions/Function2" (.heapRef fnAddr) =
          some (.heapRef fnAddr) := ps_evalCheckCast_heapRef hB hFn2
      have hArr3 : jh3.get? arrAddr = some (.objArray "java/lang/Object" (Array.replicate 4 (Jvm.JvmVal.null : DataVal))) :=
        Jvm.jvmHeap_get?_alloc_self jh2 _
      let jh4 := jh3.set arrAddr (.objArray "java/lang/Object" e1)
      have hArr4 : jh4.get? arrAddr = some (.objArray "java/lang/Object" e1) := Jvm.jvmHeap_get?_set_self hArr3
      have hRepo4 : PsRepoOnJvmHeap jh4 repoAddr :=
        ps_repoOnJvmHeap_set_ne (ps_repoOnJvmHeap_alloc hRepo2 _) _ hRepoNeArr
      let jh5 := jh4.set arrAddr (.objArray "java/lang/Object" e2)
      have hArr5 : jh5.get? arrAddr = some (.objArray "java/lang/Object" e2) := Jvm.jvmHeap_get?_set_self hArr4
      let jh6 := jh5.set arrAddr (.objArray "java/lang/Object" e3)
      have hArr6 : jh6.get? arrAddr = some (.objArray "java/lang/Object" e3) := Jvm.jvmHeap_get?_set_self hArr5
      have hLongVal : ∀ jhX, Jvm.stepInvokeStaticGeneric h
          ⟨31, [.i64 maxAge, .i32 3, .heapRef arrAddr, .heapRef arrAddr, .i32 164,
                .str "CellStateRepositoryImpl.kt", .str "pruneUnusedAutosavedCellStates-VtjQ1oo",
                .str "com.alexvanyo.composelife.data.CellStateRepositoryImpl",
                .heapRef fnAddr, .ext .coroutineContext], locs, jhX, hp⟩
          "java/lang/Long" "valueOf" "(J)Ljava/lang/Long;" =
          .inl (some ⟨32, [.boxedLong maxAge, .i32 3, .heapRef arrAddr, .heapRef arrAddr, .i32 164,
                .str "CellStateRepositoryImpl.kt", .str "pruneUnusedAutosavedCellStates-VtjQ1oo",
                .str "com.alexvanyo.composelife.data.CellStateRepositoryImpl",
                .heapRef fnAddr, .ext .coroutineContext], locs, jhX, hp⟩) := by
        intro jhX; change h.stepInvokeStatic _ _ _ _ = _; rw [hLongS]; rfl
      have hWrap : ∀ jhX, Jvm.stepInvokeStaticGeneric h
          ⟨34, [.ext (.continuation 0), .heapRef arrAddr, .i32 164,
                .str "CellStateRepositoryImpl.kt", .str "pruneUnusedAutosavedCellStates-VtjQ1oo",
                .str "com.alexvanyo.composelife.data.CellStateRepositoryImpl",
                .heapRef fnAddr, .ext .coroutineContext], locs, jhX, hp⟩
          "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation"
          "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" =
          .inl (some ⟨35, [.ext (.continuation 0), .heapRef fnAddr, .ext .coroutineContext], locs, jhX, hp⟩) :=
        fun _ => rfl
      have hCompatRepo : Jvm.isArrayElemCompat h jh4 "java/lang/Object" (.heapRef repoAddr) = true := by
        simp [Jvm.isArrayElemCompat, hRepo4.1]
      change Jvm.runJvmResFast h (f0 + 38)
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog ⟨0, [], locs, jh, hp⟩ = _
      conv => lhs; arg 5; rw [ps_prune_outer_prog_def]
      rw [ps_step_aload, hL0, ps_step_getfield hRepo.1 hSubRepo rfl,
        Jvm.runJvmResFast_invokeinterface_step h hGetIO,
        ps_step_newClass hB,
        show (jh.allocFast (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" [])).2 = jh1 from rfl,
        ps_step_dup, ps_step_aload, hL0, ps_step_lload, hL1,
        ps_step_aconstNull, Jvm.runJvmResFast_invokespecial_step h hPruneInit,
        ps_step_checkcast hCastFn2, ps_step_ldcStr, ps_step_ldcStr, ps_step_ldcStr,
        ps_step_iconst, ps_step_iconst, Jvm.runJvmResFast_anewarray h (by decide),
        show UInt32.toNat 4 = 4 from rfl,
        show (jh2.alloc (.objArray "java/lang/Object" (Array.replicate 4 (Jvm.JvmVal.null : DataVal)))).2 = jh3 from rfl,
        ps_step_dup, ps_step_iconst, ps_step_ldcStr,
        ps_step_aastore_obj (idx := 0) hArr3 (by decide) (by decide) rfl,
        ps_step_dup, ps_step_iconst, ps_step_aload, hL0,
        ps_step_aastore_obj (idx := 1) hArr4 (by decide) (by simp [e1]) hCompatRepo,
        ps_step_dup, ps_step_iconst, ps_step_ldcStr,
        ps_step_aastore_obj (idx := 2) hArr5 (by decide) (by simp [e2, e1]) rfl,
        ps_step_dup, ps_step_iconst, ps_step_lload, hL1,
        Jvm.runJvmResFast_invokestatic_step h (hLongVal jh6),
        ps_step_aastore_obj (idx := 3) hArr6 (by decide) (by simp [e3, e2, e1]) rfl,
        ps_step_aload, hL3, Jvm.runJvmResFast_invokestatic_step h (hWrap jh7),
        Jvm.runJvmResFast_invokestatic_step h hWC, ps_step_areturn]
    exact hAux (psRepoHooks wf rf af cf pf) hBase (fun _ => rfl) (fun _ => rfl)
      (ps_repoStepInvokeStatic_withContext_prune2 hFn7 hInnerRun)
  exact ⟨_, lists', sets', iters', nextSid', nextIid', hRunOuter, hInnerRepo,
    by rw [hInnerHp, ps_pruneStepFiles_eq_shouldDelete hWf maxAge]⟩

/-! ### Master Theorems 1, 2a, and 4 (Over Real Lifted Bytecode of `pruneUnusedAutosavedCellStates`) -/

theorem ps_not_shouldDelete_of_referenced_db_row {hp : DataHeap} (hWf : PsHeapWellFormed hp)
    (maxAge : UInt64) {entry : Nat × DbCellStateRec} {relPath : String} {f : HeapFileRec}
    (hRow : entry ∈ hp.dbCellStates)
    (hFileCol : entry.2.serializedCellStateFile = some relPath)
    (hfMem : f ∈ hp.files)
    (hfPath : f.path = resolvePathStr psBasePath relPath) :
    psShouldDeleteFile hp maxAge f = false := by
  unfold psShouldDeleteFile
  cases hAuto : entry.2.wasAutosaved with
  | false =>
    have hOut := (hWf.nonAutosavedOutsideAutosaveDir entry hRow hAuto relPath hFileCol).2 f hfMem hfPath
    have hDirFalse : (f.dir == psAutosaveDir) = false := beq_false_of_ne hOut
    simp [hDirFalse]
  | true =>
    have hRel : hp.relativeOf f.path psBasePath = relPath :=
      hWf.pathLinksConsistent f hfMem relPath hfPath
    have hInRef : relPath ∈ psAutosavedRelPaths hp.dbCellStates := by
      unfold psAutosavedRelPaths
      exact List.mem_filterMap.mpr ⟨entry, List.mem_filter.mpr ⟨hRow, hAuto⟩, hFileCol⟩
    have hContains : (psAutosavedRelPaths hp.dbCellStates).contains relPath = true :=
      List.contains_iff_mem.mpr hInRef
    simp only [hRel, hContains, Bool.not_true, Bool.and_false, Bool.false_and]

theorem ps_findFile?_filter_preserved {files : List HeapFileRec} {p : HeapFileRec → Bool}
    {path : String} {f : HeapFileRec}
    (hNodup : (files.map (·.path)).Nodup)
    (hFind : files.find? (fun x => x.path == path) = some f)
    (hKeep : p f = true) :
    (files.filter p).find? (fun x => x.path == path) = some f := by
  have hfMem : f ∈ files := List.mem_of_find?_eq_some hFind
  have hfPath : f.path = path := eq_of_beq (by simpa using List.find?_some hFind)
  have hfKeep : f ∈ files.filter p := List.mem_filter.mpr ⟨hfMem, hKeep⟩
  have hSubNodup : ((files.filter p).map (·.path)).Nodup :=
    hNodup.sublist (List.filter_sublist.map (fun (x : HeapFileRec) => x.path))
  simpa [hfPath] using ps_find?_of_mem_nodup hSubNodup hfKeep

theorem ps_findFile?_filter_of_not_deleted {hp : DataHeap} (hWf : PsHeapWellFormed hp)
    (maxAge : UInt64) {entry : Nat × DbCellStateRec} {relPath : String}
    (hRow : entry ∈ hp.dbCellStates)
    (hFileCol : entry.2.serializedCellStateFile = some relPath) :
    (hp.files.filter (fun f => !psShouldDeleteFile hp maxAge f)).find?
      (fun x => x.path == resolvePathStr psBasePath relPath) =
    hp.files.find? (fun x => x.path == resolvePathStr psBasePath relPath) := by
  cases hFind : hp.files.find? (fun x => x.path == resolvePathStr psBasePath relPath) with
  | none =>
    cases hFind' : (hp.files.filter (fun f => !psShouldDeleteFile hp maxAge f)).find?
        (fun x => x.path == resolvePathStr psBasePath relPath) with
    | none => rfl
    | some g =>
      have hgMem : g ∈ hp.files := (List.mem_filter.mp (List.mem_of_find?_eq_some hFind')).1
      have hgPath : g.path = resolvePathStr psBasePath relPath := eq_of_beq (by simpa using List.find?_some hFind')
      have hEx := ps_find?_of_mem_nodup hWf.filePathsUnique hgMem
      rw [hgPath, hFind] at hEx
      cases hEx
  | some f =>
    have hfMem : f ∈ hp.files := List.mem_of_find?_eq_some hFind
    have hfPath : f.path = resolvePathStr psBasePath relPath := eq_of_beq (by simpa using List.find?_some hFind)
    have hNotDel := ps_not_shouldDelete_of_referenced_db_row hWf maxAge hRow hFileCol hfMem hfPath
    exact ps_findFile?_filter_preserved hWf.filePathsUnique hFind (by simp [hNotDel])

theorem ps_heapWellFormed_after_prune {hp : DataHeap} (hWf : PsHeapWellFormed hp)
    (maxAge : UInt64) (lists' : List (Nat × List DataVal)) (sets' : List (Nat × List DataVal))
    (iters' : List (Nat × List DataVal)) (nextLid' nextSid' nextIid' : Nat) :
    PsHeapWellFormed { hp with
      lists := lists', sets := sets', iters := iters'
      pathLinks := (psAutosaveDir, psBasePath, "AutosavedCellStates") :: hp.pathLinks
      nextListId := nextLid', nextSetId := nextSid', nextIterId := nextIid'
      files := hp.files.filter (fun f => !psShouldDeleteFile hp maxAge f)
      deletedPaths :=
        ((hp.files.filter (psShouldDeleteFile hp maxAge)).map (·.path)).reverse ++ hp.deletedPaths } where
  persistedPath := hWf.persistedPath
  dbKeysUnique := hWf.dbKeysUnique
  dbKeysBound := hWf.dbKeysBound
  dbIdsUnique := hWf.dbIdsUnique
  dbIdsBound := hWf.dbIdsBound
  filePathsUnique := by
    dsimp only
    exact hWf.filePathsUnique.sublist (List.filter_sublist.map (fun (x : HeapFileRec) => x.path))
  autosaveDirNotFile := fun f hf => hWf.autosaveDirNotFile f (List.mem_filter.mp hf).1
  pathLinksConsistent := fun f hf relPath hfPath => by
    have hfOrig : f ∈ hp.files := (List.mem_filter.mp hf).1
    have hSubNodup : ((hp.files.filter (fun g => !psShouldDeleteFile hp maxAge g)).map (·.path)).Nodup :=
      hWf.filePathsUnique.sublist (List.filter_sublist.map (fun (x : HeapFileRec) => x.path))
    have hNeDir : (psAutosaveDir == f.path) = false :=
      beq_false_of_ne (Ne.symm (hWf.autosaveDirNotFile f hfOrig))
    have hRelEq :
        ({ hp with
          lists := lists', sets := sets', iters := iters'
          pathLinks := (psAutosaveDir, psBasePath, "AutosavedCellStates") :: hp.pathLinks
          nextListId := nextLid', nextSetId := nextSid', nextIterId := nextIid'
          files := hp.files.filter (fun g => !psShouldDeleteFile hp maxAge g)
          deletedPaths :=
            ((hp.files.filter (psShouldDeleteFile hp maxAge)).map (fun (x : HeapFileRec) => x.path)).reverse ++ hp.deletedPaths
        }).relativeOf f.path psBasePath = hp.relativeOf f.path psBasePath := by
      unfold DataHeap.relativeOf DataHeap.findFile?
      dsimp only
      rw [ps_find?_of_mem_nodup hSubNodup hf, ps_find?_of_mem_nodup hWf.filePathsUnique hfOrig]
      simp only [List.find?_cons, hNeDir, Bool.false_and]
    rw [hRelEq]
    exact hWf.pathLinksConsistent f hfOrig relPath hfPath
  nonAutosavedOutsideAutosaveDir := fun entry hRow hAuto relPath hCol =>
    ⟨(hWf.nonAutosavedOutsideAutosaveDir entry hRow hAuto relPath hCol).1,
     fun f hf hfPath =>
      (hWf.nonAutosavedOutsideAutosaveDir entry hRow hAuto relPath hCol).2 f (List.mem_filter.mp hf).1 hfPath⟩

/-- **Master Theorem 1 (No Accidental Data Loss)**:
Executing the real lifted JVM bytecode of `CellStateRepositoryImpl.pruneUnusedAutosavedCellStates`
on ANY well-formed database+filesystem state:
- NEVER deletes any database row (`dbCellStates` and `deletedCellStateIds` are untouched),
- ONLY deletes stale unreferenced autosave files (`psShouldDeleteFile hp maxAge f = true`),
- ALWAYS preserves `MostRecentAutosaveRetained` (both the DB row and its backing file), and
- ALWAYS preserves `PatternCollectionEntriesRetained` (every `patternCollectionId != none` row
  and its backing file). -/
theorem pruneUnusedAutosavedCellStates_preserves_mostRecent_and_patternCollections
    {wf rf af cf pf outerFuel repoAddr : Nat}
    {maxAge : UInt64} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hWf : PsHeapWellFormed hp)
    (hLid : hp.nextListId + 1 < 2 ^ 32)
    (hInnerFuel : psPruneInnerFuel hp ≤ pf)
    (hOuterFuel : 38 ≤ outerFuel) :
    ∃ endSt,
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) outerFuel
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 maxAge), (3, .ext (.continuation 0))] hp jh) =
        some (.boxedBool true, endSt) ∧
      endSt.heap.dbCellStates = hp.dbCellStates ∧
      endSt.heap.deletedCellStateIds = hp.deletedCellStateIds ∧
      (∀ f ∈ hp.files, f ∉ endSt.heap.files → psShouldDeleteFile hp maxAge f = true) ∧
      MostRecentAutosaveRetained hp endSt.heap ∧
      PatternCollectionEntriesRetained hp endSt.heap := by
  rcases ps_pruneUnusedAutosavedCellStates_exec (wf := wf) (rf := rf) (af := af) (cf := cf)
      (pf := pf) (outerFuel := outerFuel) hRepo hWf hLid hInnerFuel hOuterFuel with
    ⟨endSt, lists', sets', iters', nextSid', nextIid', hRun, _, hHp⟩
  refine ⟨endSt, hRun, by rw [hHp], by rw [hHp], ?_, ?_, ?_⟩
  · intro f hf hNotIn
    rw [hHp] at hNotIn
    cases hDel : psShouldDeleteFile hp maxAge f with
    | true => rfl
    | false => exact absurd (List.mem_filter.mpr ⟨hf, by simp [hDel]⟩) hNotIn
  · refine ⟨by simp [psMostRecentAutosaved, DataHeap.mostRecentAutosaved?, hHp], fun rid row relPath hRecent hCol => ?_⟩
    have hRowMem : (rid, row) ∈ hp.dbCellStates := by
      have hInAutos : (rid, row) ∈ hp.dbCellStates.filter (fun p => p.2.wasAutosaved) :=
        ps_mem_of_maxByCellStateId?_eq_some hRecent
      exact (List.mem_filter.mp hInAutos).1
    rw [hHp]
    exact ps_findFile?_filter_of_not_deleted hWf maxAge hRowMem hCol
  · refine ⟨by simp [psPatternCollectionRows, hHp], fun entry hRow _ => ⟨by rw [hHp]; exact hRow, fun relPath hCol => ?_⟩⟩
    rw [hHp]
    exact ps_findFile?_filter_of_not_deleted hWf maxAge hRow hCol

/-- **Master Theorem 2a (No Dangling File Paths & No Orphan Stale Autosave Files After Pruning)**:
Executing the real lifted JVM bytecode of `CellStateRepositoryImpl.pruneUnusedAutosavedCellStates`
on ANY well-formed database+filesystem state satisfying `NoDanglingFilePaths hp`:
1. Preserves `NoDanglingFilePaths endSt.heap` (every retained DB row with
   `serializedCellStateFile = some relPath` STILL has its resolved path in `psExistingFiles`),
2. Establishes `NoOrphanAutosaveFiles maxAge endSt.heap` (every file remaining in
   `AutosavedCellStates` older than `maxAge` is referenced by an autosaved DB row),
3. Removes EVERY stale unreferenced autosave file from disk (`f.path ∉ psExistingFiles endSt.heap`)
   and records it in `endSt.heap.deletedPaths` (zero leaked orphan files!), and
4. Preserves `PsHeapWellFormed endSt.heap` and `PsRepoOnJvmHeap endSt.jvmHeap repoAddr`. -/
theorem pruneUnusedAutosavedCellStates_preserves_noDanglingFilePaths
    {wf rf af cf pf outerFuel repoAddr : Nat}
    {maxAge : UInt64} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hWf : PsHeapWellFormed hp)
    (hNoDang : NoDanglingFilePaths hp)
    (hLid : hp.nextListId + 1 < 2 ^ 32)
    (hInnerFuel : psPruneInnerFuel hp ≤ pf)
    (hOuterFuel : 38 ≤ outerFuel) :
    ∃ endSt,
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) outerFuel
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 maxAge), (3, .ext (.continuation 0))] hp jh) =
        some (.boxedBool true, endSt) ∧
      PsRepoOnJvmHeap endSt.jvmHeap repoAddr ∧
      PsHeapWellFormed endSt.heap ∧
      NoDanglingFilePaths endSt.heap ∧
      NoOrphanAutosaveFiles maxAge endSt.heap ∧
      (∀ f ∈ hp.files, psShouldDeleteFile hp maxAge f = true →
        f.path ∉ psExistingFiles endSt.heap ∧ f.path ∈ endSt.heap.deletedPaths) := by
  rcases ps_pruneUnusedAutosavedCellStates_exec (wf := wf) (rf := rf) (af := af) (cf := cf)
      (pf := pf) (outerFuel := outerFuel) hRepo hWf hLid hInnerFuel hOuterFuel with
    ⟨endSt, lists', sets', iters', nextSid', nextIid', hRun, hRepo', hHp⟩
  have hWf' : PsHeapWellFormed endSt.heap := by
    rw [hHp]; exact ps_heapWellFormed_after_prune hWf maxAge lists' sets' iters' (hp.nextListId + 3) nextSid' nextIid'
  refine ⟨endSt, hRun, hRepo', hWf', ?_, ?_, ?_⟩
  · -- NoDanglingFilePaths endSt.heap
    intro entry hRow relPath hCol
    rw [hHp] at hRow
    have hEx : resolvePathStr psBasePath relPath ∈ psExistingFiles hp := hNoDang entry hRow relPath hCol
    rcases List.mem_map.mp hEx with ⟨f, hfMem, hfPath⟩
    have hNotDel := ps_not_shouldDelete_of_referenced_db_row hWf maxAge hRow hCol hfMem hfPath
    rw [hHp]
    exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hfMem, by simp [hNotDel]⟩, hfPath⟩
  · -- NoOrphanAutosaveFiles maxAge endSt.heap
    intro f hf hDir hOld
    rw [hHp] at hf
    rcases List.mem_filter.mp hf with ⟨hfOrig, hfNotDel⟩
    have hDelFalse : psShouldDeleteFile hp maxAge f = false := by simpa using hfNotDel
    unfold psShouldDeleteFile at hDelFalse
    have hNeDir : (psAutosaveDir == f.path) = false :=
      beq_false_of_ne (Ne.symm (hWf.autosaveDirNotFile f hfOrig))
    have hRelEq : endSt.heap.relativeOf f.path psBasePath = hp.relativeOf f.path psBasePath := by
      have hfEnd : f ∈ endSt.heap.files := by rw [hHp]; exact List.mem_filter.mpr ⟨hfOrig, hfNotDel⟩
      unfold DataHeap.relativeOf DataHeap.findFile?
      rw [ps_find?_of_mem_nodup hWf'.filePathsUnique hfEnd,
        ps_find?_of_mem_nodup hWf.filePathsUnique hfOrig, hHp]
      simp only [List.find?_cons, hNeDir, Bool.false_and]
    rw [hRelEq, hHp]
    dsimp only
    cases hCont : (psAutosavedRelPaths hp.dbCellStates).contains (hp.relativeOf f.path psBasePath) with
    | true => exact List.contains_iff_mem.mp hCont
    | false =>
      have hOld' : i64Slt maxAge (hp.clockNowMs - f.lastModMs?.getD hp.clockNowMs) = true := by
        simpa [hHp] using hOld
      simp only [hDir, beq_self_eq_true, hCont, Bool.not_false, Bool.true_and, hOld'] at hDelFalse
      cases hDelFalse
  · -- Every deleted stale autosave file is removed from disk and recorded in `deletedPaths`
    intro f hf hDel
    constructor
    · intro hStill
      rw [hHp] at hStill
      rcases List.mem_map.mp hStill with ⟨g, hgFilt, hgPath⟩
      rcases List.mem_filter.mp hgFilt with ⟨hgMem, hgNotDel⟩
      have hEq : g = f := by
        have hgFind := ps_find?_of_mem_nodup hWf.filePathsUnique hgMem
        have hfFind := ps_find?_of_mem_nodup hWf.filePathsUnique hf
        rw [hgPath] at hgFind
        exact Option.some.inj (hgFind.symm.trans hfFind)
      subst hEq
      simp [hDel] at hgNotDel
    · rw [hHp]
      apply List.mem_append_left
      exact List.mem_reverse.mpr (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, hDel⟩, rfl⟩)

/-- **Master Theorem 4 (Pruning Idempotence)**:
Running the real lifted JVM bytecode of `CellStateRepositoryImpl.pruneUnusedAutosavedCellStates`
a second time immediately after a first run deletes ZERO additional DB rows and ZERO additional
files, preserving the exact `files`, `deletedPaths`, `dbCellStates`, and `deletedCellStateIds`
state. -/
theorem pruneUnusedAutosavedCellStates_idempotent
    {wf rf af cf pf outerFuel repoAddr : Nat}
    {maxAge : UInt64} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hWf : PsHeapWellFormed hp)
    (hLid : hp.nextListId + 5 < 2 ^ 32)
    (hInnerFuel : psPruneInnerFuel hp ≤ pf)
    (hOuterFuel : 38 ≤ outerFuel) :
    ∃ st1 st2,
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) outerFuel
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 maxAge), (3, .ext (.continuation 0))] hp jh) =
        some (.boxedBool true, st1) ∧
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) outerFuel
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 maxAge), (3, .ext (.continuation 0))]
          st1.heap st1.jvmHeap) =
        some (.boxedBool true, st2) ∧
      st2.heap.files = st1.heap.files ∧
      st2.heap.deletedPaths = st1.heap.deletedPaths ∧
      st2.heap.dbCellStates = st1.heap.dbCellStates ∧
      st2.heap.deletedCellStateIds = st1.heap.deletedCellStateIds := by
  rcases ps_pruneUnusedAutosavedCellStates_exec (wf := wf) (rf := rf) (af := af) (cf := cf)
      (pf := pf) (outerFuel := outerFuel) hRepo hWf (by omega) hInnerFuel hOuterFuel with
    ⟨st1, lists1, sets1, iters1, nextSid1, nextIid1, hRun1, hRepo1, hHp1⟩
  have hWf1 : PsHeapWellFormed st1.heap := by
    rw [hHp1]; exact ps_heapWellFormed_after_prune hWf maxAge lists1 sets1 iters1 (hp.nextListId + 3) nextSid1 nextIid1
  have hLid1 : st1.heap.nextListId + 1 < 2 ^ 32 := by rw [hHp1]; dsimp only; omega
  have hFuel1 : psPruneInnerFuel st1.heap ≤ pf := by
    have hLen : st1.heap.files.length ≤ hp.files.length := by
      rw [hHp1]; exact List.length_filter_le _ _
    have hDbLen : st1.heap.dbCellStates.length = hp.dbCellStates.length := by rw [hHp1]
    unfold psPruneInnerFuel at hInnerFuel ⊢
    omega
  rcases ps_pruneUnusedAutosavedCellStates_exec (wf := wf) (rf := rf) (af := af) (cf := cf)
      (pf := pf) (outerFuel := outerFuel) hRepo1 hWf1 hLid1 hFuel1 hOuterFuel with
    ⟨st2, lists2, sets2, iters2, nextSid2, nextIid2, hRun2, _, hHp2⟩
  have hNoDelOnSt1 : ∀ f ∈ st1.heap.files, psShouldDeleteFile st1.heap maxAge f = false := by
    intro f hf1
    have hf1' : f ∈ hp.files.filter (fun g => !psShouldDeleteFile hp maxAge g) := by
      simpa [hHp1] using hf1
    rcases List.mem_filter.mp hf1' with ⟨hfOrig, hNotDel⟩
    have hNeDir : (psAutosaveDir == f.path) = false :=
      beq_false_of_ne (Ne.symm (hWf.autosaveDirNotFile f hfOrig))
    have hRelEq : st1.heap.relativeOf f.path psBasePath = hp.relativeOf f.path psBasePath := by
      unfold DataHeap.relativeOf DataHeap.findFile?
      rw [ps_find?_of_mem_nodup hWf1.filePathsUnique hf1,
        ps_find?_of_mem_nodup hWf.filePathsUnique hfOrig, hHp1]
      simp only [List.find?_cons, hNeDir, Bool.false_and]
    have hSame : psShouldDeleteFile st1.heap maxAge f = psShouldDeleteFile hp maxAge f := by
      unfold psShouldDeleteFile
      rw [hRelEq, hHp1]
    rw [hSame]
    simpa using hNotDel
  have hFiltKeep : st1.heap.files.filter (fun f => !psShouldDeleteFile st1.heap maxAge f) = st1.heap.files := by
    apply List.filter_eq_self.mpr
    intro f hf; simp [hNoDelOnSt1 f hf]
  have hFiltDel : st1.heap.files.filter (psShouldDeleteFile st1.heap maxAge) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro f hf; simp [hNoDelOnSt1 f hf]
  refine ⟨st1, st2, hRun1, hRun2, ?_, ?_, ?_, ?_⟩
  · rw [hHp2]; exact hFiltKeep
  · rw [hHp2]; simp [hFiltDel]
  · rw [hHp2]
  · rw [hHp2]

/-! ### Section B: Universal Execution of `autosaveCellState` & `autosaveCellState_preserves_noDanglingFilePaths` -/

private theorem ps_step_iinc {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 idx : Nat}
    {delta : Int32} {cur : UInt32} {prog rest : List JvmInstr} {stk : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hcur : locs idx = .i32 cur) :
    Jvm.runJvmResFast h (f + 1) prog pc (.iinc idx delta :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest
        ⟨pc + 1, stk, setLocal locs idx (.i32 (cur + delta.toUInt32)), jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) (by
    unfold Jvm.stepInstr; dsimp only; rw [hcur]; rfl) rfl

private theorem ps_step_ifge_branch {h : Jvm.JvmHooks DataExt DataHeap} {f1 pc target : Nat}
    {v : UInt32} {prog rest : List JvmInstr} {pc0 : Nat} {s : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hge : (0#32).sle v.toBitVec = true) :
    Jvm.runJvmResFast h (f1 + 1) prog pc (.ifge target :: rest) ⟨pc0, .i32 v :: s, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f1 prog target (prog.drop target) ⟨target, s, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons h f1 prog pc (.ifge target) rest _ rfl,
    Jvm.evalResBranchInstrCons_ifge]
  simp [hge]

private theorem ps_step_aastore_obj_set {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 addr : Nat}
    {idx : UInt32} {v : DataVal} {elems0 elems : Array DataVal} {prog rest : List JvmInstr}
    {stk : List DataVal} {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hget0 : jh.get? addr = some (.objArray "java/lang/Object" elems0))
    (hslt : idx.toBitVec.slt 0#32 = false) (hlt : idx.toNat < elems.size)
    (hcompat : Jvm.isArrayElemCompat h (jh.set addr (.objArray "java/lang/Object" elems)) "java/lang/Object" v = true) :
    Jvm.runJvmResFast h (f + 1) prog pc (.aastore :: rest)
        ⟨pc0, v :: .i32 idx :: .heapRef addr :: stk, locs,
          jh.set addr (.objArray "java/lang/Object" elems), hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh.set addr (.objArray "java/lang/Object" (elems.set idx.toNat v hlt)), hp⟩ := by
  have h1 := ps_step_aastore_obj (h := h) (f := f) (pc := pc) (pc0 := pc0) (addr := addr)
    (idx := idx) (v := v) (elems := elems) (prog := prog) (rest := rest)
    (stk := stk) (locs := locs) (jh := jh.set addr (.objArray "java/lang/Object" elems)) (hp := hp)
    (Jvm.jvmHeap_get?_set_self hget0) hslt hlt hcompat
  rwa [ps_jvmHeap_set_set] at h1

private theorem ps_step_aastore_exists {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 addr n : Nat}
    {idx : UInt32} {v : DataVal} {elems0 elems : Array DataVal} {prog rest : List JvmInstr}
    {stk : List DataVal} {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hget0 : jh.get? addr = some (.objArray "java/lang/Object" elems0))
    (hsz : elems.size = n)
    (hslt : idx.toBitVec.slt 0#32 = false) (hlt : idx.toNat < n)
    (hcompat : Jvm.isArrayElemCompat h (jh.set addr (.objArray "java/lang/Object" elems)) "java/lang/Object" v = true) :
    ∃ elems', elems'.size = n ∧
      Jvm.runJvmResFast h (f + 1) prog pc (.aastore :: rest)
          ⟨pc0, v :: .i32 idx :: .heapRef addr :: stk, locs,
            jh.set addr (.objArray "java/lang/Object" elems), hp⟩ =
        Jvm.runJvmResFast h f prog (pc + 1) rest
          ⟨pc + 1, stk, locs, jh.set addr (.objArray "java/lang/Object" elems'), hp⟩ :=
  ⟨elems.set idx.toNat v (hsz ▸ hlt), by simp [hsz],
    ps_step_aastore_obj_set hget0 hslt (hsz ▸ hlt) hcompat⟩

private theorem ps_step_trace_str {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 addr n : Nat}
    {idx : UInt32} {s : String} {elems0 elems : Array DataVal} {prog rest : List JvmInstr}
    {stk : List DataVal} {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hget0 : jh.get? addr = some (.objArray "java/lang/Object" elems0))
    (hsz : elems.size = n)
    (hslt : idx.toBitVec.slt 0#32 = false := by decide) (hlt : idx.toNat < n := by decide) :
    ∃ elems', elems'.size = n ∧
      Jvm.runJvmResFast h (f + 4) prog pc (.dup :: .iconst idx :: .ldcStr s :: .aastore :: rest)
          ⟨pc0, .heapRef addr :: stk, locs,
            jh.set addr (.objArray "java/lang/Object" elems), hp⟩ =
        Jvm.runJvmResFast h f prog (pc + 4) rest
          ⟨pc + 4, .heapRef addr :: stk, locs, jh.set addr (.objArray "java/lang/Object" elems'), hp⟩ := by
  obtain ⟨elems', hsz', hStore⟩ := ps_step_aastore_exists (h := h) (f := f) (pc := pc + 3) (pc0 := pc + 3)
    (addr := addr) (n := n) (idx := idx) (v := .str s) (elems0 := elems0) (elems := elems)
    (prog := prog) (rest := rest) (stk := .heapRef addr :: stk) (locs := locs) (jh := jh) (hp := hp)
    hget0 hsz hslt hlt rfl
  refine ⟨elems', hsz', ?_⟩
  rw [ps_step_dup, ps_step_iconst, ps_step_ldcStr, hStore]

private theorem ps_step_trace_local {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 addr n locIdx : Nat}
    {idx : UInt32} {v : DataVal} {elems0 elems : Array DataVal} {prog rest : List JvmInstr}
    {stk : List DataVal} {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hget0 : jh.get? addr = some (.objArray "java/lang/Object" elems0))
    (hsz : elems.size = n)
    (hLoc : locs locIdx = v)
    (hcompat : Jvm.isArrayElemCompat h (jh.set addr (.objArray "java/lang/Object" elems)) "java/lang/Object" v = true)
    (hslt : idx.toBitVec.slt 0#32 = false := by decide) (hlt : idx.toNat < n := by decide) :
    ∃ elems', elems'.size = n ∧
      Jvm.runJvmResFast h (f + 4) prog pc (.dup :: .iconst idx :: .aload locIdx :: .aastore :: rest)
          ⟨pc0, .heapRef addr :: stk, locs,
            jh.set addr (.objArray "java/lang/Object" elems), hp⟩ =
        Jvm.runJvmResFast h f prog (pc + 4) rest
          ⟨pc + 4, .heapRef addr :: stk, locs, jh.set addr (.objArray "java/lang/Object" elems'), hp⟩ := by
  obtain ⟨elems', hsz', hStore⟩ := ps_step_aastore_exists (h := h) (f := f) (pc := pc + 3) (pc0 := pc + 3)
    (addr := addr) (n := n) (idx := idx) (v := v) (elems0 := elems0) (elems := elems)
    (prog := prog) (rest := rest) (stk := .heapRef addr :: stk) (locs := locs) (jh := jh) (hp := hp)
    hget0 hsz hslt hlt hcompat
  refine ⟨elems', hsz', ?_⟩
  rw [ps_step_dup, ps_step_iconst, ps_step_aload, hLoc, hStore]

private theorem ps_sle_zero_of_lt {x : UInt32} (h : x.toNat < 2 ^ 31) :
    (0#32).sle x.toBitVec = true := by
  have h1 : x.toBitVec.toNat = x.toNat := rfl
  have h2 : (0#32 : BitVec 32).toInt = 0 := by decide
  have h3 : x.toBitVec.toInt = ↑x.toNat := by
    rw [BitVec.toInt]; simp only [h1]; split <;> omega
  simp only [BitVec.sle, h2, h3, decide_eq_true_eq]
  omega

private theorem ps_step_invokedynamic_uuid_rle {h : Jvm.JvmHooks DataExt DataHeap}
    (hBase : PsBaseHookCompat h) {f pc pc0 uid : Nat} {prog rest : List JvmInstr}
    {stk : List DataVal} {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f + 1) prog pc
        (.invokedynamic "makeConcatWithConstants" "\x01.rle" "(Lkotlin/uuid/Uuid;)Ljava/lang/String;" :: rest)
        ⟨pc0, .ext (.uuid uid) :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest
        ⟨pc + 1, .str s!"uuid-{uid}.rle" :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) (by
    unfold Jvm.stepInstr; dsimp only; rw [hBase.formatConcatArgExt_eq]
    have hTags : Jvm.parseMethodParamTags "(Lkotlin/uuid/Uuid;)Ljava/lang/String;" = ['L'] := by decide
    simp only [Jvm.evalMakeConcatWithConstants, hTags, List.length_cons, List.length_nil,
      Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le stk.length)), ↓reduceIte,
      List.take_succ_cons, List.take_zero, List.reverse_singleton,
      List.zip_cons_cons, List.zip_nil_right, List.drop_succ_cons, List.drop_zero]
    rfl) rfl

/-- Option-string encoding matching `getOptStr?` in `JvmSemantics.lean`. -/
def psOptStrVal : Option String → DataVal
  | some s => .str s
  | none => .null

/-- Predicate asserting that `jh` holds a valid `SaveableCellState` at `scsAddr` with cell state
handle `csId` and `CellStateMetadata` `(id?, name?, desc?, gen, wasAutosaved, pcIdVal)`. -/
def PsSaveableOnJvmHeap (jh : Jvm.JvmHeap DataExt) (scsAddr : Nat)
    (csId : Nat) (idVal : DataVal) (id? : Option UInt64)
    (name? desc? : Option String) (gen : UInt64) (wasAutosaved : Bool) (pcIdVal : DataVal) : Prop :=
  ∃ mdAddr,
    jh.get? scsAddr = some (.instance clsSaveableCellState
      [("cellState", .ext (.cellStateVal csId)), ("cellStateMetadata", .heapRef mdAddr)]) ∧
    jh.get? mdAddr = some (.instance clsCellStateMetadata
      [("id", idVal), ("name", psOptStrVal name?), ("description", psOptStrVal desc?),
       ("generation", .i64 gen), ("wasAutosaved", .i32 (if wasAutosaved then 1 else 0)),
       ("patternCollectionId", pcIdVal)]) ∧
    getOptBoxedId? jh idVal = some id? ∧
    (∀ idAddr, idVal = .heapRef idAddr → idAddr < jh.objects.size)

private theorem ps_getOptBoxedId?_alloc {jh : Jvm.JvmHeap DataExt} {idVal : DataVal}
    {id? : Option UInt64} (hId : getOptBoxedId? jh idVal = some id?)
    (hBound : ∀ idAddr, idVal = .heapRef idAddr → idAddr < jh.objects.size)
    (obj : Jvm.HeapObj DataExt) :
    getOptBoxedId? (jh.alloc obj).2 idVal = some id? := by
  cases idVal with
  | null => exact hId
  | heapRef a =>
    have hlt := hBound a rfl
    have hOld := Jvm.jvmHeap_get?_alloc_old jh obj hlt
    have hOld' : (jh.alloc obj).2.objects.toList[a]? = jh.objects.toList[a]? := by
      simpa [Jvm.JvmHeap.get?] using hOld
    simpa [getOptBoxedId?, Jvm.JvmHeap.readField?, hOld'] using hId
  | _ => simp [getOptBoxedId?] at hId

private theorem ps_getOptBoxedId?_set_ne {jh : Jvm.JvmHeap DataExt} {idVal : DataVal}
    {id? : Option UInt64} {k : Nat} (hId : getOptBoxedId? jh idVal = some id?)
    (hNe : ∀ idAddr, idVal = .heapRef idAddr → idAddr ≠ k)
    (obj : Jvm.HeapObj DataExt) :
    getOptBoxedId? (jh.set k obj) idVal = some id? := by
  cases idVal with
  | null => exact hId
  | heapRef a =>
    have hne := hNe a rfl
    have hOld := Jvm.jvmHeap_get?_set_ne jh obj hne
    have hOld' : (jh.set k obj).objects.toList[a]? = jh.objects.toList[a]? := by
      simpa [Jvm.JvmHeap.get?] using hOld
    simpa [getOptBoxedId?, Jvm.JvmHeap.readField?, hOld'] using hId
  | _ => simp [getOptBoxedId?] at hId

private theorem ps_saveableOnJvmHeap_alloc {jh : Jvm.JvmHeap DataExt} {scsAddr csId : Nat}
    {idVal : DataVal} {id? : Option UInt64} {name? desc? : Option String}
    {gen : UInt64} {wasAutosaved : Bool} {pcIdVal : DataVal}
    (hScs : PsSaveableOnJvmHeap jh scsAddr csId idVal id? name? desc? gen wasAutosaved pcIdVal)
    (obj : Jvm.HeapObj DataExt) :
    PsSaveableOnJvmHeap (jh.alloc obj).2 scsAddr csId idVal id? name? desc? gen wasAutosaved pcIdVal := by
  rcases hScs with ⟨mdAddr, hS, hM, hId, hBound⟩
  have hltS := Jvm.jvmHeap_get?_some_lt hS
  have hltM := Jvm.jvmHeap_get?_some_lt hM
  refine ⟨mdAddr,
    by rw [Jvm.jvmHeap_get?_alloc_old jh obj hltS]; exact hS,
    by rw [Jvm.jvmHeap_get?_alloc_old jh obj hltM]; exact hM,
    ps_getOptBoxedId?_alloc hId hBound obj,
    fun a ha => by
      have hlt := hBound a ha
      have hsz : (jh.alloc obj).2.objects.size = jh.objects.size + 1 := by
        rcases jh with ⟨objs, s⟩; simp [Jvm.JvmHeap.alloc]
      omega⟩

private theorem ps_saveableOnJvmHeap_set_ge {jh : Jvm.JvmHeap DataExt} {scsAddr csId k : Nat}
    {idVal : DataVal} {id? : Option UInt64} {name? desc? : Option String}
    {gen : UInt64} {wasAutosaved : Bool} {pcIdVal : DataVal}
    (hScs : PsSaveableOnJvmHeap jh scsAddr csId idVal id? name? desc? gen wasAutosaved pcIdVal)
    (hNeS : scsAddr ≠ k)
    (hNeM : ∀ mdAddr, jh.get? scsAddr = some (.instance clsSaveableCellState
      [("cellState", .ext (.cellStateVal csId)), ("cellStateMetadata", .heapRef mdAddr)]) → mdAddr ≠ k)
    (hNeId : ∀ idAddr, idVal = .heapRef idAddr → idAddr ≠ k)
    (obj : Jvm.HeapObj DataExt) :
    PsSaveableOnJvmHeap (jh.set k obj) scsAddr csId idVal id? name? desc? gen wasAutosaved pcIdVal := by
  rcases hScs with ⟨mdAddr, hS, hM, hId, hBound⟩
  refine ⟨mdAddr,
    by rw [Jvm.jvmHeap_get?_set_ne jh obj hNeS]; exact hS,
    by rw [Jvm.jvmHeap_get?_set_ne jh obj (hNeM mdAddr hS)]; exact hM,
    ps_getOptBoxedId?_set_ne hId hNeId obj,
    fun a ha => by
      have hlt := hBound a ha
      rcases jh with ⟨objs, s⟩
      simp only [Jvm.JvmHeap.set]
      split <;> simp [hlt]⟩

/-! #### `writeCellStateToFile$2.invokeSuspend` & `writeCellStateToFile` -/

private theorem ps_writeFile2_drop0 :
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog =
    .invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;" ::
    .astore 21 :: .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "label" "I" ::
    .tableswitch 0 [5, 39, 73, 118] 245 ::
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 5 := by
  jvm_rfl

private theorem ps_writeFile2_drop5 :
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 5 =
    .aload 1 :: .invokestatic "kotlin/ResultKt" "throwOnFailure" "(Ljava/lang/Object;)V" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "$file" "Lokio/Path;" ::
    .invokevirtual "okio/Path" "parent" "()Lokio/Path;" ::
    .dup :: .ifnull 50 :: .astore 3 :: .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "$fileSystem" "Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;" ::
    .astore 4 :: .aload 3 :: .astore 5 :: .iconst 0 :: .istore 6 ::
    .aload 4 :: .aload 5 :: .iconst 0 :: .aload 0 :: .iconst 2 :: .aconstNull ::
    .aload 0 :: .aload 5 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "L$0" "Ljava/lang/Object;" ::
    .aload 0 :: .iconst 1 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "label" "I" ::
    .invokestatic "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "createDirectories$default" "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;" ::
    .dup :: .aload 21 :: .if_acmpne 48 :: .aload 21 :: .areturn ::
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 39 := by
  jvm_rfl

private theorem ps_writeFile2_drop48 :
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 48 =
    .pop :: .goto 52 ::
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 50 := by
  jvm_rfl

private theorem ps_writeFile2_drop52 :
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 52 =
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "$fileSystem" "Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "$file" "Lokio/Path;" ::
    .iconst 0 :: .aload 0 :: .checkcast "kotlin/coroutines/Continuation" :: .iconst 2 :: .aconstNull ::
    .aload 0 :: .aconstNull ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "L$0" "Ljava/lang/Object;" ::
    .aload 0 :: .iconst 2 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "label" "I" ::
    .invokestatic "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "sink$default" "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;" ::
    .dup :: .aload 21 :: .if_acmpne 76 :: .aload 21 :: .areturn ::
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 73 := by
  jvm_rfl

private theorem ps_writeFile2_drop76 :
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 76 =
    .checkcast "okio/Sink" ::
    .invokestatic "okio/Okio" "buffer" "(Lokio/Sink;)Lokio/BufferedSink;" ::
    .checkcast "java/io/Closeable" :: .astore 2 :: .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "$serializer" "Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;" ::
    .astore 3 :: .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "$format" "Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;" ::
    .astore 4 :: .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "$cellState" "Lcom/alexvanyo/composelife/model/CellState;" ::
    .astore 5 :: .iconst 0 :: .istore 6 :: .aconstNull :: .astore 7 :: .nop ::
    .aload 2 :: .checkcast "okio/BufferedSink" :: .astore 8 :: .iconst 0 :: .istore 9 ::
    .aload 3 :: .aload 4 :: .aload 5 :: .aload 0 :: .aload 0 :: .aload 2 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "L$0" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 8 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "L$1" "Ljava/lang/Object;" ::
    .aload 0 :: .iconst 3 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "label" "I" ::
    .invokevirtual "com/alexvanyo/composelife/model/FlexibleCellStateSerializer" "serializeToString" "(Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lcom/alexvanyo/composelife/model/CellState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .dup :: .aload 21 :: .if_acmpne 136 :: .aload 21 :: .areturn ::
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 118 := by
  jvm_rfl

private theorem ps_writeFile2_drop136 :
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 136 =
    .checkcast "kotlin/sequences/Sequence" :: .astore 10 :: .nop ::
    .iconst 0 :: .istore 11 :: .iconst 0 :: .istore 12 ::
    .aload 10 :: .invokeinterface "kotlin/sequences/Sequence" "iterator" "()Ljava/util/Iterator;" ::
    .astore 13 ::
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 146 := by
  jvm_rfl

private theorem ps_writeFile2_drop146 :
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 146 =
    .aload 13 :: .invokeinterface "java/util/Iterator" "hasNext" "()Z" :: .ifeq 177 ::
    .aload 13 :: .invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;" ::
    .astore 14 :: .iload 12 :: .iinc 12 1 :: .istore 15 :: .iload 15 :: .ifge 158 ::
    .invokestatic "kotlin/collections/CollectionsKt" "throwIndexOverflow" "()V" ::
    .iload 15 :: .aload 14 :: .checkcast "java/lang/String" :: .astore 16 ::
    .istore 17 :: .iconst 0 :: .istore 18 :: .iload 17 :: .ifeq 171 ::
    .aload 8 :: .ldcStr "\n" ::
    .invokeinterface "okio/BufferedSink" "writeUtf8" "(Ljava/lang/String;)Lokio/BufferedSink;" ::
    .pop :: .aload 8 :: .aload 16 ::
    .invokeinterface "okio/BufferedSink" "writeUtf8" "(Ljava/lang/String;)Lokio/BufferedSink;" ::
    .pop :: .nop :: .goto 146 ::
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 177 := by
  jvm_rfl

private theorem ps_writeFile2_drop158 :
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 158 =
    .iload 15 :: .aload 14 :: .checkcast "java/lang/String" :: .astore 16 ::
    .istore 17 :: .iconst 0 :: .istore 18 :: .iload 17 :: .ifeq 171 ::
    .aload 8 :: .ldcStr "\n" ::
    .invokeinterface "okio/BufferedSink" "writeUtf8" "(Ljava/lang/String;)Lokio/BufferedSink;" ::
    .pop :: .aload 8 :: .aload 16 ::
    .invokeinterface "okio/BufferedSink" "writeUtf8" "(Ljava/lang/String;)Lokio/BufferedSink;" ::
    .pop :: .nop :: .goto 146 ::
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 177 := by
  jvm_rfl

private theorem ps_writeFile2_drop171 :
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 171 =
    .aload 8 :: .aload 16 ::
    .invokeinterface "okio/BufferedSink" "writeUtf8" "(Ljava/lang/String;)Lokio/BufferedSink;" ::
    .pop :: .nop :: .goto 146 ::
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 177 := by
  jvm_rfl

private theorem ps_writeFile2_drop177 :
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 177 =
    .nop :: .nop :: .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" :: .astore 19 :: .nop ::
    .aload 2 :: .dup :: .ifnull 187 :: .invokeinterface "java/io/Closeable" "close" "()V" :: .goto 192 ::
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 187 := by
  jvm_rfl

private theorem ps_writeFile2_drop192 :
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 192 =
    .goto 236 ::
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 193 := by
  jvm_rfl

private theorem ps_writeFile2_drop236 :
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 236 =
    .aload 19 :: .astore 20 :: .aload 7 :: .dup :: .ifnull 242 :: .athrow :: .pop ::
    .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" :: .areturn ::
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 245 := by
  jvm_rfl

private theorem ps_writeFile2_drop242 :
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 242 =
    .pop :: .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" :: .areturn ::
    CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 245 := by
  jvm_rfl

private theorem ps_writeFile2_loop (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h)
    (path : String) (iid : Nat) (rem acc : List String) (idx : UInt32) (fuel : Nat)
    (hNoNl : ∀ s ∈ rem, s ≠ "\n")
    (hIdxBound : idx.toNat + rem.length < 2 ^ 31)
    (hFuel : 32 * rem.length + 4 ≤ fuel)
    (locs : Nat → DataVal) (jh : Jvm.JvmHeap DataExt) (hp : DataHeap)
    (fileRec : HeapFileRec)
    (hLoc2 : locs 2 = .ext (.okioSink path))
    (hLoc7 : locs 7 = .null)
    (hLoc8 : locs 8 = .ext (.okioSink path))
    (hLoc12 : locs 12 = .i32 idx)
    (hLoc13 : locs 13 = .ext (.iterRef iid))
    (hIter : hp.getIter iid = rem.map Jvm.JvmVal.str)
    (hFileHead : hp.files = { fileRec with path := path, lines := acc } :: hp.files.tail)
    (hTailNe : ∀ x ∈ hp.files.tail, x.path ≠ path) :
    ∃ fuel' locs' iters',
      fuel - (32 * rem.length + 4) ≤ fuel' ∧
      locs' 2 = .ext (.okioSink path) ∧
      locs' 7 = .null ∧
      Jvm.runJvmResFast h fuel
        CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog 146
        (CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 146)
        ⟨146, [], locs, jh, hp⟩ =
      Jvm.runJvmResFast h fuel'
        CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog 177
        (CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 177)
        ⟨177, [], locs', jh,
          { hp with
            iters := iters'
            files := { fileRec with path := path, lines := acc ++ rem } :: hp.files.tail }⟩ := by
  haveI : Jvm.HasDefaultIsZero h := ⟨hh.isZero?_eq⟩
  induction rem generalizing acc idx fuel locs hp with
  | nil =>
    obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 3 := ⟨fuel - 3, by omega⟩
    simp only [List.map_nil] at hIter
    have hHasNext : Jvm.stepInvokeInterfaceGeneric h ⟨147, [.ext (.iterRef iid)], locs, jh, hp⟩
        "java/util/Iterator" "hasNext" "()Z" = .inl (some ⟨148, [.i32 0], locs, jh, hp⟩) :=
      ps_invokeInterface_hasNext_nil hh.toPsBaseHookCompat hIter
    have hHpEq : ({ hp with
        iters := hp.iters
        files := { fileRec with path := path, lines := acc ++ [] } :: hp.files.tail } : DataHeap) = hp := by
      have hF : ({ fileRec with path := path, lines := acc ++ [] } :: hp.files.tail) = hp.files := by
        simpa using hFileHead.symm
      cases hp; dsimp only at hF ⊢; rw [hF]
    refine ⟨f0, locs, hp.iters, by simp, hLoc2, hLoc7, ?_⟩
    rw [hHpEq]
    conv => lhs; rw [ps_writeFile2_drop146]
    rw [ps_step_aload, hLoc13, Jvm.runJvmResFast_invokeinterface_step h hHasNext,
      Jvm.runJvmResFast_ifeq_branch h (by rfl)]
  | cons line rest ih =>
    have hLineNeNl : line ≠ "\n" := hNoNl line (List.mem_cons_self ..)
    have hLineBeqNl : (line == "\n") = false := beq_false_of_ne hLineNeNl
    have hGe0 : (0#32).sle idx.toBitVec = true := ps_sle_zero_of_lt (by simp at hIdxBound; omega)
    have hIdxNext : (idx + 1).toNat = idx.toNat + 1 := by
      have hlt : idx.toNat + 1 < 2 ^ 32 := by simp at hIdxBound; omega
      rw [UInt32.toNat_add]; simp [Nat.mod_eq_of_lt hlt]
    let hp1 : DataHeap := hp.setIter iid (rest.map Jvm.JvmVal.str)
    have hFile1 : hp1.findFile? path = some { fileRec with path := path, lines := acc } := by
      unfold DataHeap.findFile?
      change hp.files.find? (fun x => x.path == path) = _
      rw [hFileHead, List.find?_cons]
      dsimp only
      rw [beq_self_eq_true]
    have hTailFilt : hp.files.tail.filter (fun x => x.path != path) = hp.files.tail := by
      apply List.filter_eq_self.mpr
      intro x hx; exact bne_iff_ne.mpr (hTailNe x hx)
    let hp2 : DataHeap :=
      { hp1 with files := { fileRec with path := path, lines := acc ++ [line] } :: hp.files.tail }
    have hAppendEq : hp1.appendFileLine path line = hp2 := by
      unfold DataHeap.appendFileLine
      rw [hFile1]
      dsimp only
      have hFilt : hp1.files.filter (fun x => x.path != path) = hp.files.tail := by
        change hp.files.filter (fun x => x.path != path) = hp.files.tail
        rw [hFileHead, List.filter_cons]
        dsimp only
        rw [bne_self_eq_false]
        exact hTailFilt
      rw [hFilt]
    have hHasNext : Jvm.stepInvokeInterfaceGeneric h ⟨147, [.ext (.iterRef iid)], locs, jh, hp⟩
        "java/util/Iterator" "hasNext" "()Z" = .inl (some ⟨148, [.i32 1], locs, jh, hp⟩) :=
      ps_invokeInterface_hasNext_cons hh.toPsBaseHookCompat hIter
    have hNext : Jvm.stepInvokeInterfaceGeneric h ⟨150, [.ext (.iterRef iid)], locs, jh, hp⟩
        "java/util/Iterator" "next" "()Ljava/lang/Object;" =
        .inl (some ⟨151, [.str line], locs, jh, hp1⟩) :=
      ps_invokeInterface_next_cons hh.toPsBaseHookCompat hIter
    have hCastStr : Jvm.evalCheckCast h jh "java/lang/String" (.str line) = some (.str line) := by
      unfold Jvm.evalCheckCast; rw [hh.checkCast_eq]; rfl
    let locs1 : Nat → DataVal :=
      setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs
        14 (.str line)) 12 (.i32 (idx + 1))) 15 (.i32 idx)) 16 (.str line)) 17 (.i32 idx)) 18 (.i32 0)
    have hWriteNl : Jvm.stepInvokeInterfaceGeneric h
        ⟨169, [.str "\n", .ext (.okioSink path)], locs1, jh, hp1⟩
        "okio/BufferedSink" "writeUtf8" "(Ljava/lang/String;)Lokio/BufferedSink;" =
        .inl (some ⟨170, [.ext (.okioSink path)], locs1, jh, hp1⟩) := by
      change h.stepInvokeInterface _ _ _ _ = _
      rw [hh.stepInvokeInterface_eq]; rfl
    have hWriteLine : Jvm.stepInvokeInterfaceGeneric h
        ⟨173, [.str line, .ext (.okioSink path)], locs1, jh, hp1⟩
        "okio/BufferedSink" "writeUtf8" "(Ljava/lang/String;)Lokio/BufferedSink;" =
        .inl (some ⟨174, [.ext (.okioSink path)], locs1, jh, hp2⟩) := by
      change h.stepInvokeInterface _ _ _ _ = _
      rw [hh.stepInvokeInterface_eq]
      change Sum.inl (some (Jvm.JvmState.mk 174 [.ext (.okioSink path)] locs1 jh
        (if line == "\n" then hp1 else hp1.appendFileLine path line))) = _
      rw [hLineBeqNl]; simp only [Bool.false_eq_true, ↓reduceIte, hAppendEq]
    have hL1_8 : locs1 8 = .ext (.okioSink path) := by simp [locs1, setLocal, hLoc8]
    have hL1_16 : locs1 16 = .str line := by simp [locs1, setLocal]
    have hL1_17 : locs1 17 = .i32 idx := by simp [locs1, setLocal]
    have hStepBody : ∃ f1, fuel - 32 ≤ f1 ∧
        Jvm.runJvmResFast h fuel
          CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog 146
          (CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 146)
          ⟨146, [], locs, jh, hp⟩ =
        Jvm.runJvmResFast h f1
          CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog 146
          (CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 146)
          ⟨146, [], locs1, jh, hp2⟩ := by
      by_cases hZero : idx == 0
      · obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 26 := ⟨fuel - 26, by simp at hFuel; omega⟩
        refine ⟨f1, by omega, ?_⟩
        conv => lhs; rw [ps_writeFile2_drop146]
        rw [ps_step_aload, hLoc13, Jvm.runJvmResFast_invokeinterface_step h hHasNext,
          Jvm.runJvmResFast_ifeq_fallthrough h (by rfl),
          ps_step_aload, hLoc13, Jvm.runJvmResFast_invokeinterface_step h hNext,
          ps_step_astore, ps_step_iload, ps_setLocal_ne _ _ _ _ (by decide), hLoc12,
          ps_step_iinc (cur := idx) (by simp [setLocal, hLoc12]),
          show (1 : Int32).toUInt32 = 1 from rfl,
          ps_step_istore, ps_step_iload, ps_setLocal_self,
          ps_step_ifge_branch hGe0, ps_writeFile2_drop158,
          ps_step_iload, ps_setLocal_self, ps_step_aload,
          ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
          ps_step_checkcast hCastStr, ps_step_astore, ps_step_istore,
          ps_step_iconst, ps_step_istore,
          show setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs
            14 (.str line)) 12 (.i32 (idx + 1))) 15 (.i32 idx)) 16 (.str line)) 17 (.i32 idx)) 18 (.i32 0) = locs1 from rfl,
          ps_step_iload, hL1_17, Jvm.runJvmResFast_ifeq_branch h (eq_of_beq hZero),
          ps_writeFile2_drop171, ps_step_aload, hL1_8, ps_step_aload, hL1_16,
          Jvm.runJvmResFast_invokeinterface_step h hWriteLine,
          ps_step_pop, ps_step_nop, Jvm.runJvmResFast_goto]
      · have hZeroFalse : (idx == 0) = false := Bool.eq_false_iff.mpr hZero
        obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 30 := ⟨fuel - 30, by simp at hFuel; omega⟩
        refine ⟨f1, by omega, ?_⟩
        conv => lhs; rw [ps_writeFile2_drop146]
        rw [ps_step_aload, hLoc13, Jvm.runJvmResFast_invokeinterface_step h hHasNext,
          Jvm.runJvmResFast_ifeq_fallthrough h (by rfl),
          ps_step_aload, hLoc13, Jvm.runJvmResFast_invokeinterface_step h hNext,
          ps_step_astore, ps_step_iload, ps_setLocal_ne _ _ _ _ (by decide), hLoc12,
          ps_step_iinc (cur := idx) (by simp [setLocal, hLoc12]),
          show (1 : Int32).toUInt32 = 1 from rfl,
          ps_step_istore, ps_step_iload, ps_setLocal_self,
          ps_step_ifge_branch hGe0, ps_writeFile2_drop158,
          ps_step_iload, ps_setLocal_self, ps_step_aload,
          ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
          ps_step_checkcast hCastStr, ps_step_astore, ps_step_istore,
          ps_step_iconst, ps_step_istore,
          show setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs
            14 (.str line)) 12 (.i32 (idx + 1))) 15 (.i32 idx)) 16 (.str line)) 17 (.i32 idx)) 18 (.i32 0) = locs1 from rfl,
          ps_step_iload, hL1_17, Jvm.runJvmResFast_ifeq_fallthrough h hZeroFalse,
          ps_step_aload, hL1_8, ps_step_ldcStr,
          Jvm.runJvmResFast_invokeinterface_step h hWriteNl, ps_step_pop,
          ps_step_aload, hL1_8, ps_step_aload, hL1_16,
          Jvm.runJvmResFast_invokeinterface_step h hWriteLine,
          ps_step_pop, ps_step_nop, Jvm.runJvmResFast_goto]
    rcases hStepBody with ⟨f1, hF1, hRun1⟩
    have hIH := ih (acc ++ [line]) (idx + 1) f1
      (fun s hs => hNoNl s (List.mem_cons_of_mem _ hs))
      (by simp at hIdxBound; omega)
      (by simp at hFuel; omega)
      locs1 hp2
      (by simp [locs1, setLocal, hLoc2])
      (by simp [locs1, setLocal, hLoc7])
      hL1_8
      (by simp [locs1, setLocal])
      (by simp [locs1, setLocal, hLoc13])
      (by simpa [hp2, DataHeap.getIter] using ps_getIter_setIter_self hp iid _)
      rfl hTailNe
    rcases hIH with ⟨fuel', locs', iters', hF', hL2', hL7', hRun'⟩
    have hHpEq : ({ hp2 with
        iters := iters'
        files := { fileRec with path := path, lines := (acc ++ [line]) ++ rest } :: hp2.files.tail } : DataHeap) =
      { hp with
        iters := iters'
        files := { fileRec with path := path, lines := acc ++ (line :: rest) } :: hp.files.tail } := by
      simp [hp2, hp1, DataHeap.setIter, List.append_assoc]
    refine ⟨fuel', locs', iters', by simp at hF' ⊢; omega, hL2', hL7', ?_⟩
    rw [hRun1, hRun', hHpEq]

private theorem ps_writeFile2_exec (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h)
    {fnAddr csId fuel : Nat} {path parentDir : String}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hSt : jh.statics = [])
    (hFn : jh.get? fnAddr = some (.instance clsWriteFile2
      [("$file", .ext (.okioPath path)), ("$fileSystem", .ext (.fileSystem 0)),
       ("$serializer", .ext (.flexibleSerializer 0)), ("$format", .ext (.cellStateFormat "rle")),
       ("$cellState", .ext (.cellStateVal csId)), ("label", .i32 0)]))
    (hParent : hp.parentOf path = some parentDir)
    (hNoNl : ∀ s ∈ hp.getCellStateLines csId, s ≠ "\n")
    (hLen : (hp.getCellStateLines csId).length < 2 ^ 31)
    (hFuel : psWriteInnerFuel (hp.getCellStateLines csId).length ≤ fuel) :
    ∃ endSt seqs' iters',
      Jvm.runJvmResFast h fuel
        CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog 0
        CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh) =
        some (.ext .unit, endSt) ∧
      endSt.jvmHeap.statics = [] ∧
      (∀ k, k ≠ fnAddr → endSt.jvmHeap.get? k = jh.get? k) ∧
      endSt.jvmHeap.objects.size = jh.objects.size ∧
      endSt.heap = { hp with
        createdDirs := parentDir :: hp.createdDirs
        files := { path := path, lines := hp.getCellStateLines csId,
                   dir := (parentPathStr path).getD "", relPath := fileNameStr path,
                   lastModMs? := some hp.clockNowMs } ::
          hp.files.filter (fun x => x.path != path)
        nextSeqId := hp.nextSeqId + 1, seqs := seqs'
        nextIterId := hp.nextIterId + 1, iters := iters' } := by
  haveI : Jvm.HasDefaultIsZero h := ⟨hh.isZero?_eq⟩
  let lines := hp.getCellStateLines csId
  have hFuelUnfold : 180 + 45 * lines.length ≤ fuel := hFuel
  obtain ⟨fPre, rfl⟩ : ∃ fPre, fuel = fPre + 108 := ⟨fuel - 108, by omega⟩
  let locs0 := (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh).locals
  have hL0_0 : locs0 0 = .heapRef fnAddr := rfl
  have hL0_1 : locs0 1 = .ext .unit := rfl
  have hSub : (clsWriteFile2 == "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" ||
      h.isSubtypeOf clsWriteFile2 "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2") = true := by
    simp [clsWriteFile2]
  have hParentCall : ∀ locsA,
      Jvm.stepInvokeVirtualGeneric h ⟨9, [.ext (.okioPath path)], locsA, jh, hp⟩
        "okio/Path" "parent" "()Lokio/Path;" =
        .inl (some ⟨10, [.ext (.okioPath parentDir)], locsA, jh, hp⟩) := by
    intro locsA
    have hVir := hh.stepInvokeVirtual_base ⟨9, [.ext (.okioPath path)], locsA, jh, hp⟩
      "okio/Path" "parent" "()Lokio/Path;"
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change h.stepInvokeVirtual _ _ _ _ = _; rw [hVir]
    change Sum.inl (some (Jvm.JvmState.mk 10
      [match hp.parentOf path with | some pp => .ext (.okioPath pp) | none => .null] locsA jh hp)) = _
    rw [hParent]
  let hp1 : DataHeap := { hp with createdDirs := parentDir :: hp.createdDirs }
  have hCreateDirs : ∀ locsA jhA,
      Jvm.stepInvokeStaticGeneric h
        ⟨33, [.null, .i32 2, .heapRef fnAddr, .i32 0, .ext (.okioPath parentDir), .ext (.fileSystem 0)],
          locsA, jhA, hp⟩
        "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "createDirectories$default"
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;" =
        .inl (some ⟨34, [.ext .unit], locsA, jhA, hp1⟩) := by
    intro locsA jhA
    have hS := hh.stepInvokeStatic_base
      ⟨33, [.null, .i32 2, .heapRef fnAddr, .i32 0, .ext (.okioPath parentDir), .ext (.fileSystem 0)],
        locsA, jhA, hp⟩
      "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "createDirectories$default"
      "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;"
      (by decide) (by decide) (by decide) (by decide)
    change h.stepInvokeStatic _ _ _ _ = _; rw [hS]; rfl
  let hp2 : DataHeap := hp1.writeFileLines path []
  have hSink : ∀ locsA jhA,
      Jvm.stepInvokeStaticGeneric h
        ⟨67, [.null, .i32 2, .heapRef fnAddr, .i32 0, .ext (.okioPath path), .ext (.fileSystem 0)],
          locsA, jhA, hp1⟩
        "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "sink$default"
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;" =
        .inl (some ⟨68, [.ext (.okioSink path)], locsA, jhA, hp2⟩) := by
    intro locsA jhA
    have hS := hh.stepInvokeStatic_base
      ⟨67, [.null, .i32 2, .heapRef fnAddr, .i32 0, .ext (.okioPath path), .ext (.fileSystem 0)],
        locsA, jhA, hp1⟩
      "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "sink$default"
      "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;"
      (by decide) (by decide) (by decide) (by decide)
    change h.stepInvokeStatic _ _ _ _ = _; rw [hS]; rfl
  have hBuffer : ∀ locsA jhA,
      Jvm.stepInvokeStaticGeneric h ⟨77, [.ext (.okioSink path)], locsA, jhA, hp2⟩
        "okio/Okio" "buffer" "(Lokio/Sink;)Lokio/BufferedSink;" =
        .inl (some ⟨78, [.ext (.okioSink path)], locsA, jhA, hp2⟩) := by
    intro locsA jhA
    have hS := hh.stepInvokeStatic_base ⟨77, [.ext (.okioSink path)], locsA, jhA, hp2⟩
      "okio/Okio" "buffer" "(Lokio/Sink;)Lokio/BufferedSink;"
      (by decide) (by decide) (by decide) (by decide)
    change h.stepInvokeStatic _ _ _ _ = _; rw [hS]; rfl
  let qid := hp.nextSeqId
  let hp3 : DataHeap := { hp2.setSeq qid (lines.map Jvm.JvmVal.str) with nextSeqId := qid + 1 }
  have hSerialize : ∀ locsA jhA,
      Jvm.stepInvokeVirtualGeneric h
        ⟨112, [.heapRef fnAddr, .ext (.cellStateVal csId), .ext (.cellStateFormat "rle"),
               .ext (.flexibleSerializer 0)], locsA, jhA, hp2⟩
        "com/alexvanyo/composelife/model/FlexibleCellStateSerializer" "serializeToString"
        "(Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lcom/alexvanyo/composelife/model/CellState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
        .inl (some ⟨113, [.ext (.seqRef qid)], locsA, jhA, hp3⟩) := by
    intro locsA jhA
    have hVir := hh.stepInvokeVirtual_base
      ⟨112, [.heapRef fnAddr, .ext (.cellStateVal csId), .ext (.cellStateFormat "rle"),
             .ext (.flexibleSerializer 0)], locsA, jhA, hp2⟩
      "com/alexvanyo/composelife/model/FlexibleCellStateSerializer" "serializeToString"
      "(Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lcom/alexvanyo/composelife/model/CellState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change h.stepInvokeVirtual _ _ _ _ = _; rw [hVir]; rfl
  let iid := hp.nextIterId
  let hp4 : DataHeap := { hp3.setIter iid (lines.map Jvm.JvmVal.str) with nextIterId := iid + 1 }
  have hSeqIter : ∀ locsA jhA,
      Jvm.stepInvokeInterfaceGeneric h ⟨144, [.ext (.seqRef qid)], locsA, jhA, hp3⟩
        "kotlin/sequences/Sequence" "iterator" "()Ljava/util/Iterator;" =
        .inl (some ⟨145, [.ext (.iterRef iid)], locsA, jhA, hp4⟩) := by
    intro locsA jhA
    have hGetSeq : hp3.getSeq qid = lines.map Jvm.JvmVal.str := by
      simp [hp3, DataHeap.getSeq, DataHeap.setSeq]
    change h.stepInvokeInterface _ _ _ _ = _
    rw [hh.stepInvokeInterface_eq]
    change (let iid0 := hp3.nextIterId
      let hp' := { hp3.setIter iid0 (hp3.getSeq qid) with nextIterId := iid0 + 1 }
      Sum.inl (some (Jvm.JvmState.mk 145 [.ext (.iterRef iid0)] locsA jhA hp'))) = _
    rw [hGetSeq]
    rfl
  have hNeSuspUnit : Jvm.JvmVal.refEq? h.beqRefExt (.ext .unit) (.ext .coroutineSuspended)
      h.extDisjointFromHeap = some false := by rw [hh.beqRefExt_eq]; rfl
  have hNeSuspSink : Jvm.JvmVal.refEq? h.beqRefExt (.ext (.okioSink path)) (.ext .coroutineSuspended)
      h.extDisjointFromHeap = some false := by rw [hh.beqRefExt_eq]; rfl
  have hNeSuspSeq : Jvm.JvmVal.refEq? h.beqRefExt (.ext (.seqRef qid)) (.ext .coroutineSuspended)
      h.extDisjointFromHeap = some false := by rw [hh.beqRefExt_eq]; rfl
  let fInit : List (String × DataVal) :=
    [("$file", .ext (.okioPath path)), ("$fileSystem", .ext (.fileSystem 0)),
     ("$serializer", .ext (.flexibleSerializer 0)), ("$format", .ext (.cellStateFormat "rle")),
     ("$cellState", .ext (.cellStateVal csId)), ("label", .i32 0)]
  let f1 : List (String × DataVal) :=
    ("label", .i32 1) :: (("L$0", .null) :: fInit.filter (fun p => p.1 != "L$0")).filter (fun p => p.1 != "label")
  let jh1 := jh.set fnAddr (.instance clsWriteFile2 f1)
  have hFn1 : jh1.get? fnAddr = some (.instance clsWriteFile2 f1) := Jvm.jvmHeap_get?_set_self hFn
  let f2 : List (String × DataVal) :=
    ("label", .i32 2) :: (("L$0", .null) :: f1.filter (fun p => p.1 != "L$0")).filter (fun p => p.1 != "label")
  let jh2 := jh.set fnAddr (.instance clsWriteFile2 f2)
  have hFn2 : jh2.get? fnAddr = some (.instance clsWriteFile2 f2) := Jvm.jvmHeap_get?_set_self hFn
  let f3 : List (String × DataVal) :=
    ("label", .i32 3) :: (("L$1", .ext (.okioSink path)) ::
      (("L$0", .ext (.okioSink path)) :: f2.filter (fun p => p.1 != "L$0")).filter (fun p => p.1 != "L$1")).filter
      (fun p => p.1 != "label")
  let jh3 := jh.set fnAddr (.instance clsWriteFile2 f3)
  have hSt3 : jh3.statics = [] := by
    rcases jh with ⟨objs, statics⟩; simp only [jh3, Jvm.JvmHeap.set]; split <;> exact hSt
  have hCastCont1 : Jvm.evalCheckCast h jh1 "kotlin/coroutines/Continuation" (.heapRef fnAddr) =
      some (.heapRef fnAddr) := ps_evalCheckCast_heapRef hh.toPsBaseHookCompat hFn1
  have hCastSink : Jvm.evalCheckCast h jh2 "okio/Sink" (.ext (.okioSink path)) =
      some (.ext (.okioSink path)) := ps_evalCheckCast_ext hh.toPsBaseHookCompat jh2 _ _ _ rfl
  have hCastClose : Jvm.evalCheckCast h jh2 "java/io/Closeable" (.ext (.okioSink path)) =
      some (.ext (.okioSink path)) := ps_evalCheckCast_ext hh.toPsBaseHookCompat jh2 _ _ _ rfl
  have hCastBufSink : Jvm.evalCheckCast h jh2 "okio/BufferedSink" (.ext (.okioSink path)) =
      some (.ext (.okioSink path)) := ps_evalCheckCast_ext hh.toPsBaseHookCompat jh2 _ _ _ rfl
  have hCastSeq : Jvm.evalCheckCast h jh3 "kotlin/sequences/Sequence" (.ext (.seqRef qid)) =
      some (.ext (.seqRef qid)) := ps_evalCheckCast_ext hh.toPsBaseHookCompat jh3 _ _ _ rfl
  let locsA : Nat → DataVal :=
    setLocal (setLocal (setLocal (setLocal (setLocal locs0 21 (.ext .coroutineSuspended))
      3 (.ext (.okioPath parentDir))) 4 (.ext (.fileSystem 0)))
      5 (.ext (.okioPath parentDir))) 6 (.i32 0)
  let locsB : Nat → DataVal :=
    setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locsA
      2 (.ext (.okioSink path))) 3 (.ext (.flexibleSerializer 0)))
      4 (.ext (.cellStateFormat "rle"))) 5 (.ext (.cellStateVal csId)))
      6 (.i32 0)) 7 .null) 8 (.ext (.okioSink path))) 9 (.i32 0)
  let locs146 : Nat → DataVal :=
    setLocal (setLocal (setLocal (setLocal locsB
      10 (.ext (.seqRef qid))) 11 (.i32 0)) 12 (.i32 0)) 13 (.ext (.iterRef iid))
  -- Step 1: PC 0 -> PC 146 (108 steps)
  have hPre146 :
      Jvm.runJvmResFast h (fPre + 108)
        CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog 0
        CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh) =
      Jvm.runJvmResFast h fPre
        CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog 146
        (CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 146)
        ⟨146, [], locs146, jh3, hp4⟩ := by
    change Jvm.runJvmResFast h (fPre + 108)
        CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog 0
        CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog
        ⟨0, [], locs0, jh, hp⟩ = _
    conv => lhs; arg 5; rw [ps_writeFile2_drop0]
    rw [Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_getSuspended hh),
      ps_step_astore, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL0_0,
      ps_step_getfield hFn hSub rfl, ps_step_tableswitch_0,
      ps_writeFile2_drop5, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL0_1,
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_throwOnFailure_unit hh),
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL0_0,
      ps_step_getfield hFn hSub rfl, Jvm.runJvmResFast_invokevirtual_step h (hParentCall _),
      ps_step_dup, ps_step_ifnull_fallthrough rfl,
      ps_step_astore, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), hL0_0,
      ps_step_getfield hFn hSub rfl, ps_step_astore, ps_step_aload,
      ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self, ps_step_astore,
      ps_step_iconst, ps_step_istore,
      show setLocal (setLocal (setLocal (setLocal (setLocal locs0 21 (.ext .coroutineSuspended))
        3 (.ext (.okioPath parentDir))) 4 (.ext (.fileSystem 0)))
        5 (.ext (.okioPath parentDir))) 6 (.i32 0) = locsA from rfl,
      ps_step_aload, show locsA 4 = .ext (.fileSystem 0) by simp [locsA, setLocal],
      ps_step_aload, show locsA 5 = .ext (.okioPath parentDir) by simp [locsA, setLocal],
      ps_step_iconst, ps_step_aload, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
      ps_step_iconst, ps_step_aconstNull,
      ps_step_aload, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
      ps_step_aload, show locsA 5 = .ext (.okioPath parentDir) by simp [locsA, setLocal],
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_spilling hh),
      ps_step_putfield hFn hSub,
      ps_step_aload, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
      ps_step_iconst, ps_step_putfield_set hFn hSub,
      show jh.set fnAddr (.instance clsWriteFile2
        (("label", .i32 1) ::
          (("L$0", .null) :: fInit.filter (fun p => p.1 != "L$0")).filter (fun p => p.1 != "label"))) = jh1 from rfl,
      Jvm.runJvmResFast_invokestatic_step h (hCreateDirs _ _),
      ps_step_dup, ps_step_aload, show locsA 21 = .ext .coroutineSuspended by simp [locsA, setLocal],
      ps_step_if_acmpne_branch hNeSuspUnit,
      ps_writeFile2_drop48, ps_step_pop, Jvm.runJvmResFast_goto,
      ps_writeFile2_drop52,
      ps_step_aload, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
      ps_step_getfield hFn1 hSub rfl,
      ps_step_aload, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
      ps_step_getfield hFn1 hSub rfl,
      ps_step_iconst, ps_step_aload, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
      ps_step_checkcast hCastCont1, ps_step_iconst, ps_step_aconstNull,
      ps_step_aload, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
      ps_step_aconstNull, ps_step_putfield_set hFn hSub,
      ps_step_aload, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
      ps_step_iconst, ps_step_putfield_set hFn hSub,
      show jh.set fnAddr (.instance clsWriteFile2
        (("label", .i32 2) ::
          (("L$0", .null) :: f1.filter (fun p => p.1 != "L$0")).filter (fun p => p.1 != "label"))) = jh2 from rfl,
      Jvm.runJvmResFast_invokestatic_step h (hSink _ _),
      ps_step_dup, ps_step_aload, show locsA 21 = .ext .coroutineSuspended by simp [locsA, setLocal],
      ps_step_if_acmpne_branch hNeSuspSink,
      ps_writeFile2_drop76, ps_step_checkcast hCastSink,
      Jvm.runJvmResFast_invokestatic_step h (hBuffer _ _),
      ps_step_checkcast hCastClose, ps_step_astore,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
      ps_step_getfield hFn2 hSub rfl, ps_step_astore,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide),
      show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
      ps_step_getfield hFn2 hSub rfl, ps_step_astore,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide),
      ps_setLocal_ne _ _ _ _ (by decide), show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
      ps_step_getfield hFn2 hSub rfl, ps_step_astore,
      ps_step_iconst, ps_step_istore, ps_step_aconstNull, ps_step_astore, ps_step_nop,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide),
      ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide),
      ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
      ps_step_checkcast hCastBufSink, ps_step_astore, ps_step_iconst, ps_step_istore,
      show setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locsA
        2 (.ext (.okioSink path))) 3 (.ext (.flexibleSerializer 0)))
        4 (.ext (.cellStateFormat "rle"))) 5 (.ext (.cellStateVal csId)))
        6 (.i32 0)) 7 .null) 8 (.ext (.okioSink path))) 9 (.i32 0) = locsB from rfl,
      ps_step_aload, show locsB 3 = .ext (.flexibleSerializer 0) by simp [locsB, setLocal],
      ps_step_aload, show locsB 4 = .ext (.cellStateFormat "rle") by simp [locsB, setLocal],
      ps_step_aload, show locsB 5 = .ext (.cellStateVal csId) by simp [locsB, setLocal],
      ps_step_aload, show locsB 0 = .heapRef fnAddr by simp [locsB, locsA, setLocal, hL0_0],
      ps_step_aload, show locsB 0 = .heapRef fnAddr by simp [locsB, locsA, setLocal, hL0_0],
      ps_step_aload, show locsB 2 = .ext (.okioSink path) by simp [locsB, setLocal],
      ps_step_putfield_set hFn hSub,
      ps_step_aload, show locsB 0 = .heapRef fnAddr by simp [locsB, locsA, setLocal, hL0_0],
      ps_step_aload, show locsB 8 = .ext (.okioSink path) by simp [locsB, setLocal],
      ps_step_putfield_set hFn hSub,
      ps_step_aload, show locsB 0 = .heapRef fnAddr by simp [locsB, locsA, setLocal, hL0_0],
      ps_step_iconst, ps_step_putfield_set hFn hSub,
      show jh.set fnAddr (.instance clsWriteFile2 f3) = jh3 from rfl,
      Jvm.runJvmResFast_invokevirtual_step h (hSerialize _ _),
      ps_step_dup, ps_step_aload, show locsB 21 = .ext .coroutineSuspended by simp [locsB, locsA, setLocal],
      ps_step_if_acmpne_branch hNeSuspSeq,
      ps_writeFile2_drop136, ps_step_checkcast hCastSeq, ps_step_astore, ps_step_nop,
      ps_step_iconst, ps_step_istore, ps_step_iconst, ps_step_istore,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
      Jvm.runJvmResFast_invokeinterface_step h (hSeqIter _ _),
      ps_step_astore]
  -- Step 2: Loop PC 146 -> PC 177
  have hLoop := ps_writeFile2_loop h hh path iid lines [] 0 fPre hNoNl
    (by simpa using hLen) (by omega) locs146 jh3 hp4
    { path := path, lines := [], dir := (parentPathStr path).getD "", relPath := fileNameStr path,
      lastModMs? := some hp.clockNowMs }
    (by simp [locs146, locsB, setLocal])
    (by simp [locs146, locsB, setLocal])
    (by simp [locs146, locsB, setLocal])
    (by simp [locs146, setLocal])
    (by simp [locs146, setLocal])
    (by simp [hp4, DataHeap.getIter, DataHeap.setIter])
    (by simp [hp4, hp3, hp2, hp1, DataHeap.setIter, DataHeap.setSeq, DataHeap.writeFileLines])
    (by
      intro x hx
      have hx' : x ∈ hp.files.filter (fun y => y.path != path) := by
        simpa [hp4, hp3, hp2, hp1, DataHeap.setIter, DataHeap.setSeq, DataHeap.writeFileLines] using hx
      exact bne_iff_ne.mp (List.mem_filter.mp hx').2)
  rcases hLoop with ⟨fPost, locs177, iters', hFPost, hL177_2, hL177_7, hRunLoop⟩
  -- Step 3: Post-loop PC 177 -> PC 244 (close sink + return Unit, 19 steps)
  obtain ⟨fEnd, rfl⟩ : ∃ fEnd, fPost = fEnd + 19 := ⟨fPost - 19, by omega⟩
  let hpFinal : DataHeap := { hp4 with
    iters := iters'
    files := { path := path, lines := lines, dir := (parentPathStr path).getD "",
               relPath := fileNameStr path, lastModMs? := some hp.clockNowMs } ::
      hp.files.filter (fun x => x.path != path) }
  have hHpFinalEq :
      ({ hp4 with
        iters := iters'
        files := { path := path, lines := [] ++ lines, dir := (parentPathStr path).getD "",
                   relPath := fileNameStr path, lastModMs? := some hp.clockNowMs } :: hp4.files.tail } : DataHeap) =
      hpFinal := by
    simp [hpFinal, hp4, hp3, hp2, hp1, DataHeap.setIter, DataHeap.setSeq, DataHeap.writeFileLines]
  have hResUnit : ∀ locsA, h.resolveStatic ⟨179, [], locsA, jh3, hpFinal⟩ "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" =
      some (.ext .unit) := fun _ => by rw [hh.resolveStatic_eq]; rfl
  have hResUnit2 : ∀ locsA, h.resolveStatic ⟨243, [], locsA, jh3, hpFinal⟩ "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" =
      some (.ext .unit) := fun _ => by rw [hh.resolveStatic_eq]; rfl
  have hClose : ∀ locsA, Jvm.stepInvokeInterfaceGeneric h ⟨185, [.ext (.okioSink path)], locsA, jh3, hpFinal⟩
      "java/io/Closeable" "close" "()V" = .inl (some ⟨186, [], locsA, jh3, hpFinal⟩) := by
    intro locsA; change h.stepInvokeInterface _ _ _ _ = _; rw [hh.stepInvokeInterface_eq]; rfl
  have hPost :
      Jvm.runJvmResFast h (fEnd + 19)
        CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog 177
        (CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog.drop 177)
        ⟨177, [], locs177, jh3, hpFinal⟩ =
      some (.ext .unit, ⟨244, [.ext .unit], setLocal (setLocal locs177 19 (.ext .unit)) 20 (.ext .unit), jh3, hpFinal⟩) := by
    conv => lhs; rw [ps_writeFile2_drop177]
    rw [ps_step_nop, ps_step_nop,
      ps_step_getstatic (ps_getStatic?_eq_none_of_statics_nil hSt3 _ _) (hResUnit _),
      ps_step_astore, ps_step_nop, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL177_2,
      ps_step_dup, ps_step_ifnull_fallthrough rfl,
      Jvm.runJvmResFast_invokeinterface_step h (hClose _),
      Jvm.runJvmResFast_goto, ps_writeFile2_drop192, Jvm.runJvmResFast_goto,
      ps_writeFile2_drop236, ps_step_aload, ps_setLocal_self, ps_step_astore,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), hL177_7,
      ps_step_dup, ps_step_ifnull_branch, ps_writeFile2_drop242, ps_step_pop,
      ps_step_getstatic (ps_getStatic?_eq_none_of_statics_nil hSt3 _ _) (hResUnit2 _),
      ps_step_areturn]
  refine ⟨⟨244, [.ext .unit], setLocal (setLocal locs177 19 (.ext .unit)) 20 (.ext .unit), jh3, hpFinal⟩,
    hp3.seqs, iters', ?_, hSt3,
    fun k hk => Jvm.jvmHeap_get?_set_ne jh _ hk,
    by rcases jh with ⟨objs, s⟩; simp only [jh3, Jvm.JvmHeap.set]; split <;> simp,
    by simp only [hpFinal, hp4, hp3, hp2, hp1, qid, iid, lines, DataHeap.setIter, DataHeap.setSeq, DataHeap.writeFileLines]⟩
  rw [hPre146, hRunLoop, hHpFinalEq, hPost]

private theorem ps_prune2Compat_dataBaseHooks : PsPrune2HookCompat dataBaseHooks where
  isZero?_eq := rfl
  checkCast_eq := rfl
  isSubtypeOf_eq := rfl
  checkInstanceOf_eq := rfl
  beqRefExt_eq := rfl
  extDisjoint_eq := rfl
  resolveStatic_eq := rfl
  stepNewClass_eq := rfl
  stepInvokeInterface_eq := rfl
  stepInvokeDynamic_eq := rfl
  formatConcatArgExt_eq := rfl
  stepInvokeSpecial_eq := rfl
  stepInvokeVirtual_base _ _ _ _ _ _ _ _ _ _ _ := rfl
  stepInvokeStatic_base _ _ _ _ _ _ _ _ := rfl

private theorem ps_writeFile_prog_def :
    CellStateRepositoryImplKt_writeCellStateToFile_prog =
    .aload 1 ::
    .invokeinterface "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" "getIO" "()Lkotlin/coroutines/CoroutineContext;" ::
    .newClass "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" ::
    .dup :: .aload 4 :: .aload 0 :: .aload 2 :: .aload 5 :: .aload 3 :: .aconstNull ::
    .invokespecial "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "<init>" "(Lokio/Path;Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lcom/alexvanyo/composelife/model/CellState;Lkotlin/coroutines/Continuation;)V" ::
    .checkcast "kotlin/jvm/functions/Function2" ::
    .ldcStr "com.alexvanyo.composelife.data.CellStateRepositoryImplKt" ::
    .ldcStr "writeCellStateToFile" :: .ldcStr "CellStateRepositoryImpl.kt" ::
    .iconst 203 :: .iconst 12 :: .anewarray "java/lang/Object" ::
    .dup :: .iconst 0 :: .ldcStr "fileSystem" :: .aastore ::
    .dup :: .iconst 1 :: .aload 0 :: .aastore ::
    .dup :: .iconst 2 :: .ldcStr "dispatchers" :: .aastore ::
    .dup :: .iconst 3 :: .aload 1 :: .aastore ::
    .dup :: .iconst 4 :: .ldcStr "serializer" :: .aastore ::
    .dup :: .iconst 5 :: .aload 2 :: .aastore ::
    .dup :: .iconst 6 :: .ldcStr "cellState" :: .aastore ::
    .dup :: .iconst 7 :: .aload 3 :: .aastore ::
    .dup :: .iconst 8 :: .ldcStr "file" :: .aastore ::
    .dup :: .iconst 9 :: .aload 4 :: .aastore ::
    .dup :: .iconst 10 :: .ldcStr "format" :: .aastore ::
    .dup :: .iconst 11 :: .aload 5 :: .aastore ::
    .aload 6 ::
    .invokestatic "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation" "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" ::
    .invokestatic "kotlinx/coroutines/BuildersKt" "withContext" "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .dup ::
    .invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;" ::
    .if_acmpne 73 :: .areturn ::
    CellStateRepositoryImplKt_writeCellStateToFile_prog.drop 73 := by
  jvm_rfl

private theorem ps_writeFile_drop73 :
    CellStateRepositoryImplKt_writeCellStateToFile_prog.drop 73 =
    .pop :: .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" :: .areturn :: [] := by
  jvm_rfl

private theorem ps_fileStepInvokeStatic_withContext_writeFile2 {wf rf pc fnAddr : Nat}
    {ctx cont : DataVal} {rest : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} {fields : List (String × DataVal)}
    {rv : DataVal} {endSt : DataState}
    (hFn : jh.get? fnAddr = some (.instance clsWriteFile2 fields))
    (hRun : Jvm.runJvmResFast dataBaseHooks wf
        CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog 0
        CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (psFileHooks wf rf)
      ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
      "kotlinx/coroutines/BuildersKt" "withContext"
      "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  rw [show Jvm.stepInvokeStaticGeneric (psFileHooks wf rf)
        ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
        "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      psFileStepInvokeStatic wf rf
        ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
        "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
      from rfl]
  unfold psFileStepInvokeStatic
  simp only [hFn, clsWriteFile2, hRun]

private theorem ps_writeFile_exec {wf rf csId contAddr : Nat} {path parentDir : String}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hSt : jh.statics = [])
    (hParent : hp.parentOf path = some parentDir)
    (hNoNl : ∀ s ∈ hp.getCellStateLines csId, s ≠ "\n")
    (hLen : (hp.getCellStateLines csId).length < 2 ^ 31)
    (hWfFuel : psWriteInnerFuel (hp.getCellStateLines csId).length ≤ wf) :
    ∃ endSt seqs' iters',
      Jvm.runJvmResFast (psFileHooks wf rf) 120
        CellStateRepositoryImplKt_writeCellStateToFile_prog 0
        CellStateRepositoryImplKt_writeCellStateToFile_prog
        (initDataJvmState
          [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
           (3, .ext (.cellStateVal csId)), (4, .ext (.okioPath path)),
           (5, .ext (.cellStateFormat "rle")), (6, .heapRef contAddr)] hp jh) =
        some (.ext .unit, endSt) ∧
      endSt.jvmHeap.statics = [] ∧
      (∀ k, k < jh.objects.size → endSt.jvmHeap.get? k = jh.get? k) ∧
      jh.objects.size ≤ endSt.jvmHeap.objects.size ∧
      endSt.heap = { hp with
        createdDirs := parentDir :: hp.createdDirs
        files := { path := path, lines := hp.getCellStateLines csId,
                   dir := (parentPathStr path).getD "", relPath := fileNameStr path,
                   lastModMs? := some hp.clockNowMs } ::
          hp.files.filter (fun x => x.path != path)
        nextSeqId := hp.nextSeqId + 1, seqs := seqs'
        nextIterId := hp.nextIterId + 1, iters := iters' } := by
  let fnAddr := jh.objects.size
  let jh1 := (jh.allocFast (.instance clsWriteFile2 [])).2
  have hFn1 : jh1.get? fnAddr = some (.instance clsWriteFile2 []) := ps_allocFast_get?_self jh _
  have hSt1 : jh1.statics = [] := by
    rw [show jh1 = (jh.alloc (.instance clsWriteFile2 [])).2 from ps_allocFast_snd_eq_alloc _ _]; exact hSt
  let wfFields : List (String × DataVal) :=
    [("$file", .ext (.okioPath path)), ("$fileSystem", .ext (.fileSystem 0)),
     ("$serializer", .ext (.flexibleSerializer 0)), ("$format", .ext (.cellStateFormat "rle")),
     ("$cellState", .ext (.cellStateVal csId)), ("label", .i32 0)]
  let jh2 := jh1.setFast fnAddr (.instance clsWriteFile2 wfFields)
  have hJh2Eq : jh2 = jh1.set fnAddr (.instance clsWriteFile2 wfFields) := ps_setFast_eq_set _ _ _
  have hFn2 : jh2.get? fnAddr = some (.instance clsWriteFile2 wfFields) := by
    rw [hJh2Eq]; exact Jvm.jvmHeap_get?_set_self hFn1
  have hSt2 : jh2.statics = [] := by
    rw [hJh2Eq]; rcases jh1 with ⟨o, s⟩; simp only [Jvm.JvmHeap.set]; split <;> exact hSt1
  let arrAddr := jh2.objects.size
  let jh3 := (jh2.alloc (.objArray "java/lang/Object" (Array.replicate 12 (Jvm.JvmVal.null : DataVal)))).2
  have hArr3 : jh3.get? arrAddr = some (.objArray "java/lang/Object" (Array.replicate 12 (Jvm.JvmVal.null : DataVal))) :=
    Jvm.jvmHeap_get?_alloc_self jh2 _
  have hFnLt2 : fnAddr < jh2.objects.size := Jvm.jvmHeap_get?_some_lt hFn2
  have hFnNeArr : fnAddr ≠ arrAddr := by omega
  have hFn3 : jh3.get? fnAddr = some (.instance clsWriteFile2 wfFields) := by
    rw [Jvm.jvmHeap_get?_alloc_old jh2 _ hFnLt2]; exact hFn2
  have hSt3 : jh3.statics = [] := hSt2
  -- Execute PC 0 -> PC 68 (populates 12-slot trace array into `jh3.set arrAddr ...`)
  have hPre68 : ∀ (h : Jvm.JvmHooks DataExt DataHeap) (hB : PsBaseHookCompat h),
      (∀ st, h.stepInvokeSpecial st
        "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "<init>"
        "(Lokio/Path;Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lcom/alexvanyo/composelife/model/CellState;Lkotlin/coroutines/Continuation;)V" =
      dataStepInvokeSpecial st
        "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "<init>"
        "(Lokio/Path;Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lcom/alexvanyo/composelife/model/CellState;Lkotlin/coroutines/Continuation;)V") →
      ∃ elemsFin,
        Jvm.runJvmResFast h 120
          CellStateRepositoryImplKt_writeCellStateToFile_prog 0
          CellStateRepositoryImplKt_writeCellStateToFile_prog
          (initDataJvmState
            [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
             (3, .ext (.cellStateVal csId)), (4, .ext (.okioPath path)),
             (5, .ext (.cellStateFormat "rle")), (6, .heapRef contAddr)] hp jh) =
        Jvm.runJvmResFast h 52
          CellStateRepositoryImplKt_writeCellStateToFile_prog 68
          (.invokestatic "kotlinx/coroutines/BuildersKt" "withContext" "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
           .dup ::
           .invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;" ::
           .if_acmpne 73 :: .areturn :: CellStateRepositoryImplKt_writeCellStateToFile_prog.drop 73)
          ⟨68, [.heapRef contAddr, .heapRef fnAddr, .ext .coroutineContext],
            (initDataJvmState
              [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
               (3, .ext (.cellStateVal csId)), (4, .ext (.okioPath path)),
               (5, .ext (.cellStateFormat "rle")), (6, .heapRef contAddr)] hp jh).locals,
            jh3.set arrAddr (.objArray "java/lang/Object" elemsFin), hp⟩ := by
    intro h hB hSp
    let locs := (initDataJvmState
      [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
       (3, .ext (.cellStateVal csId)), (4, .ext (.okioPath path)),
       (5, .ext (.cellStateFormat "rle")), (6, .heapRef contAddr)] hp jh).locals
    have hL0 : locs 0 = .ext (.fileSystem 0) := rfl
    have hL1 : locs 1 = .ext (.dispatchers 0) := rfl
    have hL2 : locs 2 = .ext (.flexibleSerializer 0) := rfl
    have hL3 : locs 3 = .ext (.cellStateVal csId) := rfl
    have hL4 : locs 4 = .ext (.okioPath path) := rfl
    have hL5 : locs 5 = .ext (.cellStateFormat "rle") := rfl
    have hL6 : locs 6 = .heapRef contAddr := rfl
    have hGetIO : Jvm.stepInvokeInterfaceGeneric h ⟨1, [.ext (.dispatchers 0)], locs, jh, hp⟩
        "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" "getIO"
        "()Lkotlin/coroutines/CoroutineContext;" = .inl (some ⟨2, [.ext .coroutineContext], locs, jh, hp⟩) := by
      change h.stepInvokeInterface _ _ _ _ = _; rw [hB.stepInvokeInterface_eq]; rfl
    have hWfInit : Jvm.stepInvokeSpecialGeneric h
        ⟨10, [.null, .ext (.cellStateVal csId), .ext (.cellStateFormat "rle"),
              .ext (.flexibleSerializer 0), .ext (.fileSystem 0), .ext (.okioPath path),
              .heapRef fnAddr, .heapRef fnAddr, .ext .coroutineContext], locs, jh1, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" "<init>"
        "(Lokio/Path;Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lcom/alexvanyo/composelife/model/CellState;Lkotlin/coroutines/Continuation;)V" =
        .inl (some ⟨11, [.heapRef fnAddr, .ext .coroutineContext], locs, jh2, hp⟩) := by
      change h.stepInvokeSpecial _ _ _ _ = _; rw [hSp]; rfl
    have hCastFn2 : Jvm.evalCheckCast h jh2 "kotlin/jvm/functions/Function2" (.heapRef fnAddr) =
        some (.heapRef fnAddr) := ps_evalCheckCast_heapRef hB hFn2
    have hWrap : ∀ jhX, Jvm.stepInvokeStaticGeneric h
        ⟨67, [.heapRef contAddr, .heapRef arrAddr, .i32 203, .str "CellStateRepositoryImpl.kt",
              .str "writeCellStateToFile", .str "com.alexvanyo.composelife.data.CellStateRepositoryImplKt",
              .heapRef fnAddr, .ext .coroutineContext], locs, jhX, hp⟩
        "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation"
        "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" =
        .inl (some ⟨68, [.heapRef contAddr, .heapRef fnAddr, .ext .coroutineContext], locs, jhX, hp⟩) :=
      fun _ => rfl
    let elems0 := (Array.replicate 12 (Jvm.JvmVal.null : DataVal)).set (UInt32.toNat 0) (.str "fileSystem") (by decide)
    have hSz0 : elems0.size = 12 := by simp [elems0]
    obtain ⟨e1, hS1, hT1⟩ := ps_step_trace_local (h := h) (f := 94) (pc := 22) (pc0 := 22) (n := 12) (idx := 1) hArr3 hSz0 hL0 rfl
    obtain ⟨e2, hS2, hT2⟩ := ps_step_trace_str (h := h) (f := 90) (pc := 26) (pc0 := 26) (n := 12) (idx := 2) (s := "dispatchers") hArr3 hS1
    obtain ⟨e3, hS3, hT3⟩ := ps_step_trace_local (h := h) (f := 86) (pc := 30) (pc0 := 30) (n := 12) (idx := 3) hArr3 hS2 hL1 rfl
    obtain ⟨e4, hS4, hT4⟩ := ps_step_trace_str (h := h) (f := 82) (pc := 34) (pc0 := 34) (n := 12) (idx := 4) (s := "serializer") hArr3 hS3
    obtain ⟨e5, hS5, hT5⟩ := ps_step_trace_local (h := h) (f := 78) (pc := 38) (pc0 := 38) (n := 12) (idx := 5) hArr3 hS4 hL2 rfl
    obtain ⟨e6, hS6, hT6⟩ := ps_step_trace_str (h := h) (f := 74) (pc := 42) (pc0 := 42) (n := 12) (idx := 6) (s := "cellState") hArr3 hS5
    obtain ⟨e7, hS7, hT7⟩ := ps_step_trace_local (h := h) (f := 70) (pc := 46) (pc0 := 46) (n := 12) (idx := 7) hArr3 hS6 hL3 rfl
    obtain ⟨e8, hS8, hT8⟩ := ps_step_trace_str (h := h) (f := 66) (pc := 50) (pc0 := 50) (n := 12) (idx := 8) (s := "file") hArr3 hS7
    obtain ⟨e9, hS9, hT9⟩ := ps_step_trace_local (h := h) (f := 62) (pc := 54) (pc0 := 54) (n := 12) (idx := 9) hArr3 hS8 hL4 rfl
    obtain ⟨e10, hS10, hT10⟩ := ps_step_trace_str (h := h) (f := 58) (pc := 58) (pc0 := 58) (n := 12) (idx := 10) (s := "format") hArr3 hS9
    obtain ⟨e11, _, hT11⟩ := ps_step_trace_local (h := h) (f := 54) (pc := 62) (pc0 := 62) (n := 12) (idx := 11) hArr3 hS10 hL5 rfl
    refine ⟨e11, ?_⟩
    change Jvm.runJvmResFast h 120
        CellStateRepositoryImplKt_writeCellStateToFile_prog 0
        CellStateRepositoryImplKt_writeCellStateToFile_prog ⟨0, [], locs, jh, hp⟩ = _
    conv => lhs; arg 5; rw [ps_writeFile_prog_def]
    rw [ps_step_aload, hL1, Jvm.runJvmResFast_invokeinterface_step h hGetIO,
      ps_step_newClass hB,
      show (jh.allocFast (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" [])).2 = jh1 from rfl,
      ps_step_dup, ps_step_aload, hL4, ps_step_aload, hL0, ps_step_aload, hL2,
      ps_step_aload, hL5, ps_step_aload, hL3, ps_step_aconstNull,
      Jvm.runJvmResFast_invokespecial_step h hWfInit, ps_step_checkcast hCastFn2,
      ps_step_ldcStr, ps_step_ldcStr, ps_step_ldcStr, ps_step_iconst, ps_step_iconst,
      Jvm.runJvmResFast_anewarray h (by decide),
      show UInt32.toNat 12 = 12 from rfl,
      show (jh2.alloc (.objArray "java/lang/Object" (Array.replicate 12 (Jvm.JvmVal.null : DataVal)))).2 = jh3 from rfl,
      ps_step_dup, ps_step_iconst, ps_step_ldcStr,
      ps_step_aastore_obj (idx := 0) hArr3 (by decide) (by decide) rfl,
      show (Array.replicate 12 (Jvm.JvmVal.null : DataVal)).set (UInt32.toNat 0) (.str "fileSystem") (by decide) = elems0 from rfl,
      hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9, hT10, hT11,
      ps_step_aload, hL6, Jvm.runJvmResFast_invokestatic_step h (hWrap _)]
  have hBaseFile : PsBaseHookCompat (psFileHooks wf rf) :=
    { isZero?_eq := rfl, checkCast_eq := rfl, isSubtypeOf_eq := rfl, checkInstanceOf_eq := rfl,
      beqRefExt_eq := rfl, extDisjoint_eq := rfl, resolveStatic_eq := rfl, stepNewClass_eq := rfl,
      stepInvokeInterface_eq := rfl, stepInvokeDynamic_eq := rfl, formatConcatArgExt_eq := rfl }
  rcases hPre68 (psFileHooks wf rf) hBaseFile (fun _ => rfl) with ⟨elemsFin, hRunPre⟩
  let jh4 := jh3.set arrAddr (.objArray "java/lang/Object" elemsFin)
  have hFn4 : jh4.get? fnAddr = some (.instance clsWriteFile2 wfFields) := by
    rw [Jvm.jvmHeap_get?_set_ne jh3 _ hFnNeArr]; exact hFn3
  have hSt4 : jh4.statics = [] := by
    rcases jh3 with ⟨o, s⟩; simp only [jh4, Jvm.JvmHeap.set]; split <;> exact hSt3
  have hInner := ps_writeFile2_exec dataBaseHooks ps_prune2Compat_dataBaseHooks
    hSt4 hFn4 hParent hNoNl hLen hWfFuel
  rcases hInner with ⟨innerEnd, seqs', iters', hInnerRun, hInnerSt, hInnerGet, hInnerSz, hInnerHp⟩
  -- Execute PC 68 -> PC 75 under abstract `h`
  have hPost68 : ∀ (h : Jvm.JvmHooks DataExt DataHeap) (hB : PsBaseHookCompat h),
      (Jvm.stepInvokeStaticGeneric h
        ⟨68, [.heapRef contAddr, .heapRef fnAddr, .ext .coroutineContext],
          (initDataJvmState
            [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
             (3, .ext (.cellStateVal csId)), (4, .ext (.okioPath path)),
             (5, .ext (.cellStateFormat "rle")), (6, .heapRef contAddr)] hp jh).locals,
          jh4, hp⟩
        "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
        .inl (some ⟨69, [.ext .unit],
          (initDataJvmState
            [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
             (3, .ext (.cellStateVal csId)), (4, .ext (.okioPath path)),
             (5, .ext (.cellStateFormat "rle")), (6, .heapRef contAddr)] hp jh).locals,
          innerEnd.jvmHeap, innerEnd.heap⟩)) →
      (∀ st, h.stepInvokeStatic st "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;" =
        dataStepInvokeStatic st "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;") →
      Jvm.runJvmResFast h 52
        CellStateRepositoryImplKt_writeCellStateToFile_prog 68
        (.invokestatic "kotlinx/coroutines/BuildersKt" "withContext" "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
         .dup ::
         .invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;" ::
         .if_acmpne 73 :: .areturn :: CellStateRepositoryImplKt_writeCellStateToFile_prog.drop 73)
        ⟨68, [.heapRef contAddr, .heapRef fnAddr, .ext .coroutineContext],
          (initDataJvmState
            [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
             (3, .ext (.cellStateVal csId)), (4, .ext (.okioPath path)),
             (5, .ext (.cellStateFormat "rle")), (6, .heapRef contAddr)] hp jh).locals,
          jh4, hp⟩ =
      some (.ext .unit,
        ⟨75, [.ext .unit],
          (initDataJvmState
            [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
             (3, .ext (.cellStateVal csId)), (4, .ext (.okioPath path)),
             (5, .ext (.cellStateFormat "rle")), (6, .heapRef contAddr)] hp jh).locals,
          innerEnd.jvmHeap, innerEnd.heap⟩) := by
    intro h hB hWC hSuspS
    have hSusp : ∀ locsA, Jvm.stepInvokeStaticGeneric h
        ⟨70, [.ext .unit, .ext .unit], locsA, innerEnd.jvmHeap, innerEnd.heap⟩
        "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;" =
        .inl (some ⟨71, [.ext .coroutineSuspended, .ext .unit, .ext .unit], locsA, innerEnd.jvmHeap, innerEnd.heap⟩) := by
      intro locsA; change h.stepInvokeStatic _ _ _ _ = _; rw [hSuspS]; rfl
    have hNeSusp : Jvm.JvmVal.refEq? h.beqRefExt (.ext .unit) (.ext .coroutineSuspended)
        h.extDisjointFromHeap = some false := by rw [hB.beqRefExt_eq]; rfl
    have hResUnit : ∀ locsA, h.resolveStatic ⟨74, [], locsA, innerEnd.jvmHeap, innerEnd.heap⟩
        "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" = some (.ext .unit) := by
      intro locsA; rw [hB.resolveStatic_eq]; rfl
    rw [Jvm.runJvmResFast_invokestatic_step h hWC, ps_step_dup,
      Jvm.runJvmResFast_invokestatic_step h (hSusp _),
      ps_step_if_acmpne_branch hNeSusp, ps_writeFile_drop73, ps_step_pop,
      ps_step_getstatic (ps_getStatic?_eq_none_of_statics_nil hInnerSt _ _) (hResUnit _),
      ps_step_areturn]
  have hRunPost := hPost68 (psFileHooks wf rf) hBaseFile
    (ps_fileStepInvokeStatic_withContext_writeFile2 hFn4 hInnerRun) (fun _ => rfl)
  have hSz1 : jh1.objects.size = jh.objects.size + 1 := by
    rw [show jh1 = (jh.alloc (.instance clsWriteFile2 [])).2 from ps_allocFast_snd_eq_alloc _ _]
    rcases jh with ⟨o, s⟩; simp [Jvm.JvmHeap.alloc]
  have hSz2 : jh2.objects.size = jh.objects.size + 1 := by
    rw [hJh2Eq]; generalize h1 : jh1 = j1 at hSz1 ⊢; rcases j1 with ⟨o, s⟩
    simp only [Jvm.JvmHeap.set]; split <;> simpa using hSz1
  have hSz3 : jh3.objects.size = jh2.objects.size + 1 := by
    change (jh2.alloc _).2.objects.size = jh2.objects.size + 1
    generalize jh2 = j2; rcases j2 with ⟨o, s⟩; simp [Jvm.JvmHeap.alloc]
  have hSz4 : jh4.objects.size = jh3.objects.size := by
    change (jh3.set arrAddr _).objects.size = jh3.objects.size
    generalize jh3 = j3; rcases j3 with ⟨o, s⟩; simp only [Jvm.JvmHeap.set]; split <;> simp
  refine ⟨⟨75, [.ext .unit],
      (initDataJvmState
        [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
         (3, .ext (.cellStateVal csId)), (4, .ext (.okioPath path)),
         (5, .ext (.cellStateFormat "rle")), (6, .heapRef contAddr)] hp jh).locals,
      innerEnd.jvmHeap, innerEnd.heap⟩,
    seqs', iters', by rw [hRunPre, hRunPost], hInnerSt, ?_, by dsimp only; omega, hInnerHp⟩
  intro k hk
  have hNeFn : k ≠ fnAddr := by omega
  have hNeArr : k ≠ arrAddr := by omega
  rw [hInnerGet k hNeFn, Jvm.jvmHeap_get?_set_ne jh3 _ hNeArr,
    Jvm.jvmHeap_get?_alloc_old jh2 _ (by omega), hJh2Eq,
    Jvm.jvmHeap_get?_set_ne jh1 _ hNeFn,
    show jh1 = (jh.alloc (.instance clsWriteFile2 [])).2 from ps_allocFast_snd_eq_alloc _ _,
    Jvm.jvmHeap_get?_alloc_old jh _ hk]

/-! #### `saveSaveableCellState`, `autosaveCellState$2`, and `autosaveCellState` -/

private theorem ps_saveSaveable_prog_def :
    CellStateRepositoryImpl_saveSaveableCellState_prog =
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "cellStateQueriesWrapper" "Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper;" ::
    .aload 1 ::
    .invokevirtual "com/alexvanyo/composelife/data/model/SaveableCellState" "getCellStateMetadata" "()Lcom/alexvanyo/composelife/data/model/CellStateMetadata;" ::
    .invokevirtual "com/alexvanyo/composelife/data/model/CellStateMetadata" "getId-XbW5rvU" "()Lcom/alexvanyo/composelife/database/CellStateId;" ::
    .aload 1 ::
    .invokevirtual "com/alexvanyo/composelife/data/model/SaveableCellState" "getCellStateMetadata" "()Lcom/alexvanyo/composelife/data/model/CellStateMetadata;" ::
    .invokevirtual "com/alexvanyo/composelife/data/model/CellStateMetadata" "getName" "()Ljava/lang/String;" ::
    .aload 1 ::
    .invokevirtual "com/alexvanyo/composelife/data/model/SaveableCellState" "getCellStateMetadata" "()Lcom/alexvanyo/composelife/data/model/CellStateMetadata;" ::
    .invokevirtual "com/alexvanyo/composelife/data/model/CellStateMetadata" "getDescription" "()Ljava/lang/String;" ::
    .aload 2 :: .aconstNull :: .aload 3 ::
    .invokevirtual "okio/Path" "toString" "()Ljava/lang/String;" ::
    .aload 1 ::
    .invokevirtual "com/alexvanyo/composelife/data/model/SaveableCellState" "getCellStateMetadata" "()Lcom/alexvanyo/composelife/data/model/CellStateMetadata;" ::
    .invokevirtual "com/alexvanyo/composelife/data/model/CellStateMetadata" "getGeneration" "()J" ::
    .iconst 1 :: .aconstNull ::
    .ldcStr "com.alexvanyo.composelife.data.CellStateRepositoryImpl" ::
    .ldcStr "saveSaveableCellState-Ut4daYg" :: .ldcStr "CellStateRepositoryImpl.kt" ::
    .iconst 150 :: .iconst 8 :: .anewarray "java/lang/Object" ::
    .dup :: .iconst 0 :: .ldcStr "this" :: .aastore ::
    .dup :: .iconst 1 :: .aload 0 :: .aastore ::
    .dup :: .iconst 2 :: .ldcStr "saveableCellState" :: .aastore ::
    .dup :: .iconst 3 :: .aload 1 :: .aastore ::
    .dup :: .iconst 4 :: .ldcStr "formatExtension" :: .aastore ::
    .dup :: .iconst 5 :: .aload 2 :: .aastore ::
    .dup :: .iconst 6 :: .ldcStr "serializedCellStateFile" :: .aastore ::
    .dup :: .iconst 7 :: .aload 3 :: .aastore ::
    .aload 4 ::
    .invokestatic "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation" "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" ::
    .invokevirtual "com/alexvanyo/composelife/database/CellStateQueriesWrapper" "upsertCellState-gIV4j7Q" "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .areturn :: [] := by
  jvm_rfl

private theorem ps_saveSaveableCellState_exec
    {repoAddr scsAddr csId contAddr : Nat} {idVal pcIdVal : DataVal} {id? : Option UInt64}
    {name? desc? : Option String} {gen : UInt64} {wasAutosaved : Bool} {relPath : String}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hScs : PsSaveableOnJvmHeap jh scsAddr csId idVal id? name? desc? gen wasAutosaved pcIdVal) :
    let res := hp.upsertDbCellState id? name? desc? (some "rle") none (some relPath) gen true none
    ∃ endSt boxAddr,
      Jvm.runJvmResFast dataBaseHooks 80
        CellStateRepositoryImpl_saveSaveableCellState_prog 0
        CellStateRepositoryImpl_saveSaveableCellState_prog
        (initDataJvmState
          [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .str "rle"),
           (3, .ext (.okioPath relPath)), (4, .heapRef contAddr)] hp jh) =
        some (.heapRef boxAddr, endSt) ∧
      endSt.jvmHeap.get? boxAddr = some (.instance clsCellStateId [("value", .i64 res.1)]) ∧
      endSt.jvmHeap.statics = [] ∧
      (∀ k, k < jh.objects.size → endSt.jvmHeap.get? k = jh.get? k) ∧
      jh.objects.size ≤ endSt.jvmHeap.objects.size ∧
      endSt.heap = res.2 := by
  dsimp only
  rcases hScs with ⟨mdAddr, hS, hM, hId, hIdBound⟩
  let arrAddr := jh.objects.size
  let jh1 := (jh.alloc (.objArray "java/lang/Object" (Array.replicate 8 (Jvm.JvmVal.null : DataVal)))).2
  have hArr1 : jh1.get? arrAddr = some (.objArray "java/lang/Object" (Array.replicate 8 (Jvm.JvmVal.null : DataVal))) :=
    Jvm.jvmHeap_get?_alloc_self jh _
  have hRepoLt : repoAddr < jh.objects.size := Jvm.jvmHeap_get?_some_lt hRepo.1
  have hScsLt : scsAddr < jh.objects.size := Jvm.jvmHeap_get?_some_lt hS
  have hRepoNeArr : repoAddr ≠ arrAddr := by omega
  have hScsNeArr : scsAddr ≠ arrAddr := by omega
  let res := hp.upsertDbCellState id? name? desc? (some "rle") none (some relPath) gen true none
  let savedId : UInt64 := res.1
  let hp' : DataHeap := res.2
  have hAux : ∀ (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h),
      ∃ elemsFin,
        Jvm.runJvmResFast h 80
          CellStateRepositoryImpl_saveSaveableCellState_prog 0
          CellStateRepositoryImpl_saveSaveableCellState_prog
          (initDataJvmState
            [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .str "rle"),
             (3, .ext (.okioPath relPath)), (4, .heapRef contAddr)] hp jh) =
        some (.heapRef (jh1.set arrAddr (.objArray "java/lang/Object" elemsFin)).objects.size,
          ⟨61, [.heapRef (jh1.set arrAddr (.objArray "java/lang/Object" elemsFin)).objects.size],
            (initDataJvmState
              [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .str "rle"),
               (3, .ext (.okioPath relPath)), (4, .heapRef contAddr)] hp jh).locals,
            ((jh1.set arrAddr (.objArray "java/lang/Object" elemsFin)).allocFast
              (.instance clsCellStateId [("value", .i64 savedId)])).2, hp'⟩) := by
    intro h hh
    let locs := (initDataJvmState
      [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .str "rle"),
       (3, .ext (.okioPath relPath)), (4, .heapRef contAddr)] hp jh).locals
    have hL0 : locs 0 = .heapRef repoAddr := rfl
    have hL1 : locs 1 = .heapRef scsAddr := rfl
    have hL2 : locs 2 = .str "rle" := rfl
    have hL3 : locs 3 = .ext (.okioPath relPath) := rfl
    have hL4 : locs 4 = .heapRef contAddr := rfl
    have hSubRepo : (clsCellStateRepositoryImpl == "com/alexvanyo/composelife/data/CellStateRepositoryImpl" ||
        h.isSubtypeOf clsCellStateRepositoryImpl "com/alexvanyo/composelife/data/CellStateRepositoryImpl") = true := by
      rw [hh.isSubtypeOf_eq]; rfl
    have hReadMd : jh.readField? (.heapRef scsAddr) "cellStateMetadata" = some (.heapRef mdAddr) := by
      rw [ps_readField?_of_get? hS]; rfl
    have hReadId : jh.readField? (.heapRef mdAddr) "id" = some idVal := by
      rw [ps_readField?_of_get? hM]; rfl
    have hReadName : jh.readField? (.heapRef mdAddr) "name" = some (psOptStrVal name?) := by
      rw [ps_readField?_of_get? hM]; rfl
    have hReadDesc : jh.readField? (.heapRef mdAddr) "description" = some (psOptStrVal desc?) := by
      rw [ps_readField?_of_get? hM]; rfl
    have hReadGen : jh.readField? (.heapRef mdAddr) "generation" = some (.i64 gen) := by
      rw [ps_readField?_of_get? hM]; rfl
    have hGetMd : ∀ pc stk, Jvm.stepInvokeVirtualGeneric h ⟨pc, .heapRef scsAddr :: stk, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/model/SaveableCellState" "getCellStateMetadata"
        "()Lcom/alexvanyo/composelife/data/model/CellStateMetadata;" =
        .inl (some ⟨pc + 1, .heapRef mdAddr :: stk, locs, jh, hp⟩) := by
      intro pc stk
      have hV := hh.stepInvokeVirtual_base ⟨pc, .heapRef scsAddr :: stk, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/model/SaveableCellState" "getCellStateMetadata"
        "()Lcom/alexvanyo/composelife/data/model/CellStateMetadata;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
      change (match jh.readField? (.heapRef scsAddr) "cellStateMetadata" with
        | some v => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (v :: stk) locs jh hp))
        | none => Sum.inr none) = _
      rw [hReadMd]
    have hGetId : ∀ pc stk, Jvm.stepInvokeVirtualGeneric h ⟨pc, .heapRef mdAddr :: stk, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/model/CellStateMetadata" "getId-XbW5rvU"
        "()Lcom/alexvanyo/composelife/database/CellStateId;" =
        .inl (some ⟨pc + 1, idVal :: stk, locs, jh, hp⟩) := by
      intro pc stk
      have hV := hh.stepInvokeVirtual_base ⟨pc, .heapRef mdAddr :: stk, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/model/CellStateMetadata" "getId-XbW5rvU"
        "()Lcom/alexvanyo/composelife/database/CellStateId;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
      change (match jh.readField? (.heapRef mdAddr) "id" with
        | some v => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (v :: stk) locs jh hp))
        | none => Sum.inr none) = _
      rw [hReadId]
    have hGetName : ∀ pc stk, Jvm.stepInvokeVirtualGeneric h ⟨pc, .heapRef mdAddr :: stk, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/model/CellStateMetadata" "getName" "()Ljava/lang/String;" =
        .inl (some ⟨pc + 1, psOptStrVal name? :: stk, locs, jh, hp⟩) := by
      intro pc stk
      have hV := hh.stepInvokeVirtual_base ⟨pc, .heapRef mdAddr :: stk, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/model/CellStateMetadata" "getName" "()Ljava/lang/String;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
      change (match jh.readField? (.heapRef mdAddr) "name" with
        | some v => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (v :: stk) locs jh hp))
        | none => Sum.inr none) = _
      rw [hReadName]
    have hGetDesc : ∀ pc stk, Jvm.stepInvokeVirtualGeneric h ⟨pc, .heapRef mdAddr :: stk, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/model/CellStateMetadata" "getDescription" "()Ljava/lang/String;" =
        .inl (some ⟨pc + 1, psOptStrVal desc? :: stk, locs, jh, hp⟩) := by
      intro pc stk
      have hV := hh.stepInvokeVirtual_base ⟨pc, .heapRef mdAddr :: stk, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/model/CellStateMetadata" "getDescription" "()Ljava/lang/String;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
      change (match jh.readField? (.heapRef mdAddr) "description" with
        | some v => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (v :: stk) locs jh hp))
        | none => Sum.inr none) = _
      rw [hReadDesc]
    have hToStr : ∀ pc stk, Jvm.stepInvokeVirtualGeneric h ⟨pc, .ext (.okioPath relPath) :: stk, locs, jh, hp⟩
        "okio/Path" "toString" "()Ljava/lang/String;" =
        .inl (some ⟨pc + 1, .str relPath :: stk, locs, jh, hp⟩) := by
      intro pc stk
      have hV := hh.stepInvokeVirtual_base ⟨pc, .ext (.okioPath relPath) :: stk, locs, jh, hp⟩
        "okio/Path" "toString" "()Ljava/lang/String;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]; rfl
    have hGetGen : ∀ pc stk, Jvm.stepInvokeVirtualGeneric h ⟨pc, .heapRef mdAddr :: stk, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/model/CellStateMetadata" "getGeneration" "()J" =
        .inl (some ⟨pc + 1, .i64 gen :: stk, locs, jh, hp⟩) := by
      intro pc stk
      have hV := hh.stepInvokeVirtual_base ⟨pc, .heapRef mdAddr :: stk, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/model/CellStateMetadata" "getGeneration" "()J"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
      change (match jh.readField? (.heapRef mdAddr) "generation" with
        | some v => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (v :: stk) locs jh hp))
        | none => Sum.inr none) = _
      rw [hReadGen]
    have hWrap : ∀ jhX stk, Jvm.stepInvokeStaticGeneric h
        ⟨59, .heapRef contAddr :: .heapRef arrAddr :: .i32 150 :: .str "CellStateRepositoryImpl.kt" ::
              .str "saveSaveableCellState-Ut4daYg" :: .str "com.alexvanyo.composelife.data.CellStateRepositoryImpl" :: stk,
          locs, jhX, hp⟩
        "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation"
        "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" =
        .inl (some ⟨60, .heapRef contAddr :: stk, locs, jhX, hp⟩) :=
      fun _ _ => rfl
    have hUpsert : ∀ elemsX,
        Jvm.stepInvokeVirtualGeneric h
          ⟨60, [.heapRef contAddr, .null, .i32 1, .i64 gen, .str relPath, .null, .str "rle",
                psOptStrVal desc?, psOptStrVal name?, idVal, .ext (.cellStateQueriesWrapper 0)],
            locs, jh1.set arrAddr (.objArray "java/lang/Object" elemsX), hp⟩
          "com/alexvanyo/composelife/database/CellStateQueriesWrapper" "upsertCellState-gIV4j7Q"
          "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
          .inl (some ⟨61, [.heapRef (jh1.set arrAddr (.objArray "java/lang/Object" elemsX)).objects.size],
            locs, ((jh1.set arrAddr (.objArray "java/lang/Object" elemsX)).allocFast
              (.instance clsCellStateId [("value", .i64 savedId)])).2, hp'⟩) := by
      intro elemsX
      let jhX := jh1.set arrAddr (.objArray "java/lang/Object" elemsX)
      have hIdX : getOptBoxedId? jhX idVal = some id? :=
        ps_getOptBoxedId?_set_ne (ps_getOptBoxedId?_alloc hId hIdBound _)
          (fun a ha => by have := hIdBound a ha; omega) _
      have hOptName : getOptStr? (psOptStrVal name?) = some name? := by cases name? <;> rfl
      have hOptDesc : getOptStr? (psOptStrVal desc?) = some desc? := by cases desc? <;> rfl
      have hV := hh.stepInvokeVirtual_base
        ⟨60, [.heapRef contAddr, .null, .i32 1, .i64 gen, .str relPath, .null, .str "rle",
              psOptStrVal desc?, psOptStrVal name?, idVal, .ext (.cellStateQueriesWrapper 0)],
          locs, jhX, hp⟩
        "com/alexvanyo/composelife/database/CellStateQueriesWrapper" "upsertCellState-gIV4j7Q"
        "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
      change (match getOptBoxedId? jhX idVal, getOptStr? (psOptStrVal name?), getOptStr? (psOptStrVal desc?),
          getOptStr? (.str "rle"), getOptStr? .null, getOptStr? (.str relPath),
          getOptBoxedId? jhX .null with
        | some id0?, some n0?, some d0?, some e0?, some s0?, some sf0?, some pc0? =>
          let (savedId0, hp0') := hp.upsertDbCellState id0? n0? d0? e0? s0? sf0? gen ((1 : UInt32) != 0) pc0?
          let (boxAddr0, jh0') := jhX.allocFast (.instance clsCellStateId [("value", .i64 savedId0)])
          Sum.inl (some (Jvm.JvmState.mk 61 [.heapRef boxAddr0] locs jh0' hp0'))
        | _, _, _, _, _, _, _ => Sum.inr none) = _
      rw [hIdX, hOptName, hOptDesc]
      rfl
    have hCompatRepo : ∀ elemsX, Jvm.isArrayElemCompat h (jh1.set arrAddr (.objArray "java/lang/Object" elemsX))
        "java/lang/Object" (.heapRef repoAddr) = true := by
      intro elemsX
      have hg : (jh1.set arrAddr (.objArray "java/lang/Object" elemsX)).get? repoAddr =
          some (.instance clsCellStateRepositoryImpl psRepoFields) := by
        rw [Jvm.jvmHeap_get?_set_ne jh1 _ hRepoNeArr, Jvm.jvmHeap_get?_alloc_old jh _ hRepoLt]; exact hRepo.1
      simp [Jvm.isArrayElemCompat, hg]
    have hCompatScs : ∀ elemsX, Jvm.isArrayElemCompat h (jh1.set arrAddr (.objArray "java/lang/Object" elemsX))
        "java/lang/Object" (.heapRef scsAddr) = true := by
      intro elemsX
      have hg : (jh1.set arrAddr (.objArray "java/lang/Object" elemsX)).get? scsAddr =
          some (.instance clsSaveableCellState
            [("cellState", .ext (.cellStateVal csId)), ("cellStateMetadata", .heapRef mdAddr)]) := by
        rw [Jvm.jvmHeap_get?_set_ne jh1 _ hScsNeArr, Jvm.jvmHeap_get?_alloc_old jh _ hScsLt]; exact hS
      simp [Jvm.isArrayElemCompat, hg]
    let elems0 := (Array.replicate 8 (Jvm.JvmVal.null : DataVal)).set (UInt32.toNat 0) (.str "this") (by decide)
    have hSz0 : elems0.size = 8 := by simp [elems0]
    obtain ⟨e1, hS1, hT1⟩ := ps_step_trace_local (h := h) (f := 46) (pc := 30) (pc0 := 30) (n := 8) (idx := 1) hArr1 hSz0 hL0 (hCompatRepo _)
    obtain ⟨e2, hS2, hT2⟩ := ps_step_trace_str (h := h) (f := 42) (pc := 34) (pc0 := 34) (n := 8) (idx := 2) (s := "saveableCellState") hArr1 hS1
    obtain ⟨e3, hS3, hT3⟩ := ps_step_trace_local (h := h) (f := 38) (pc := 38) (pc0 := 38) (n := 8) (idx := 3) hArr1 hS2 hL1 (hCompatScs _)
    obtain ⟨e4, hS4, hT4⟩ := ps_step_trace_str (h := h) (f := 34) (pc := 42) (pc0 := 42) (n := 8) (idx := 4) (s := "formatExtension") hArr1 hS3
    obtain ⟨e5, hS5, hT5⟩ := ps_step_trace_local (h := h) (f := 30) (pc := 46) (pc0 := 46) (n := 8) (idx := 5) hArr1 hS4 hL2 rfl
    obtain ⟨e6, hS6, hT6⟩ := ps_step_trace_str (h := h) (f := 26) (pc := 50) (pc0 := 50) (n := 8) (idx := 6) (s := "serializedCellStateFile") hArr1 hS5
    obtain ⟨e7, _, hT7⟩ := ps_step_trace_local (h := h) (f := 22) (pc := 54) (pc0 := 54) (n := 8) (idx := 7) hArr1 hS6 hL3 rfl
    refine ⟨e7, ?_⟩
    change Jvm.runJvmResFast h 80
        CellStateRepositoryImpl_saveSaveableCellState_prog 0
        CellStateRepositoryImpl_saveSaveableCellState_prog ⟨0, [], locs, jh, hp⟩ = _
    conv => lhs; arg 5; rw [ps_saveSaveable_prog_def]
    rw [ps_step_aload, hL0, ps_step_getfield hRepo.1 hSubRepo rfl,
      ps_step_aload, hL1, Jvm.runJvmResFast_invokevirtual_step h (hGetMd _ _),
      Jvm.runJvmResFast_invokevirtual_step h (hGetId _ _),
      ps_step_aload, hL1, Jvm.runJvmResFast_invokevirtual_step h (hGetMd _ _),
      Jvm.runJvmResFast_invokevirtual_step h (hGetName _ _),
      ps_step_aload, hL1, Jvm.runJvmResFast_invokevirtual_step h (hGetMd _ _),
      Jvm.runJvmResFast_invokevirtual_step h (hGetDesc _ _),
      ps_step_aload, hL2, ps_step_aconstNull, ps_step_aload, hL3,
      Jvm.runJvmResFast_invokevirtual_step h (hToStr _ _),
      ps_step_aload, hL1, Jvm.runJvmResFast_invokevirtual_step h (hGetMd _ _),
      Jvm.runJvmResFast_invokevirtual_step h (hGetGen _ _),
      ps_step_iconst, ps_step_aconstNull,
      ps_step_ldcStr, ps_step_ldcStr, ps_step_ldcStr, ps_step_iconst, ps_step_iconst,
      Jvm.runJvmResFast_anewarray h (by decide),
      show UInt32.toNat 8 = 8 from rfl,
      show (jh.alloc (.objArray "java/lang/Object" (Array.replicate 8 (Jvm.JvmVal.null : DataVal)))).2 = jh1 from rfl,
      ps_step_dup, ps_step_iconst, ps_step_ldcStr,
      ps_step_aastore_obj (idx := 0) hArr1 (by decide) (by decide) rfl,
      show (Array.replicate 8 (Jvm.JvmVal.null : DataVal)).set (UInt32.toNat 0) (.str "this") (by decide) = elems0 from rfl,
      hT1, hT2, hT3, hT4, hT5, hT6, hT7,
      ps_step_aload, hL4, Jvm.runJvmResFast_invokestatic_step h (hWrap _ _),
      Jvm.runJvmResFast_invokevirtual_step h (hUpsert _), ps_step_areturn]
  rcases hAux dataBaseHooks ps_prune2Compat_dataBaseHooks with ⟨elemsFin, hRun⟩
  let jhPre := jh1.set arrAddr (.objArray "java/lang/Object" elemsFin)
  let boxAddr := jhPre.objects.size
  let jhEnd := (jhPre.allocFast (.instance clsCellStateId [("value", .i64 savedId)])).2
  have hJhEndEq : jhEnd = (jhPre.alloc (.instance clsCellStateId [("value", .i64 savedId)])).2 :=
    ps_allocFast_snd_eq_alloc _ _
  have hSz1 : jh1.objects.size = jh.objects.size + 1 := by
    rcases jh with ⟨o, s⟩; simp [jh1, Jvm.JvmHeap.alloc]
  have hSzPre : jhPre.objects.size = jh.objects.size + 1 := by
    rcases jh1 with ⟨o, s⟩; simp only [jhPre, Jvm.JvmHeap.set]; split <;> simpa using hSz1
  refine ⟨⟨61, [.heapRef boxAddr],
      (initDataJvmState
        [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .str "rle"),
         (3, .ext (.okioPath relPath)), (4, .heapRef contAddr)] hp jh).locals,
      jhEnd, hp'⟩, boxAddr, hRun, ps_allocFast_get?_self jhPre _, ?_, ?_, ?_, rfl⟩
  · dsimp only; rw [hJhEndEq]
    have hSt1 : jh1.statics = [] := hRepo.2
    have hStPre : jhPre.statics = [] := by
      change (jh1.set arrAddr _).statics = []
      generalize h1 : jh1 = j1 at hSt1 ⊢; rcases j1 with ⟨o, s⟩
      simp only [Jvm.JvmHeap.set]; split <;> exact hSt1
    exact hStPre
  · intro k hk
    have hNeArr : k ≠ arrAddr := by omega
    dsimp only; rw [hJhEndEq, Jvm.jvmHeap_get?_alloc_old jhPre _ (by omega),
      Jvm.jvmHeap_get?_set_ne jh1 _ hNeArr, Jvm.jvmHeap_get?_alloc_old jh _ hk]
  · dsimp only; rw [hJhEndEq]
    have hSzEnd : (jhPre.alloc (.instance clsCellStateId [("value", .i64 savedId)])).2.objects.size =
        jhPre.objects.size + 1 := by rcases jhPre with ⟨o, s⟩; simp [Jvm.JvmHeap.alloc]
    omega

private theorem ps_autosave2_drop0 :
    CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog =
    .invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;" ::
    .astore 5 :: .aload 1 ::
    .invokestatic "kotlin/ResultKt" "throwOnFailure" "(Ljava/lang/Object;)V" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "label" "I" ::
    .tableswitch 0 [7, 63, 106] 120 ::
    CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog.drop 7 := by
  jvm_rfl

private theorem ps_autosave2_drop7 :
    CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog.drop 7 =
    .getstatic "kotlin/uuid/Uuid" "Companion" "Lkotlin/uuid/Uuid$Companion;" ::
    .invokevirtual "kotlin/uuid/Uuid$Companion" "random" "()Lkotlin/uuid/Uuid;" ::
    .astore 2 ::
    .getstatic "okio/Path" "Companion" "Lokio/Path$Companion;" ::
    .ldcStr "AutosavedCellStates" :: .iconst 0 :: .iconst 1 :: .aconstNull ::
    .invokestatic "okio/Path$Companion" "get$default" "(Lokio/Path$Companion;Ljava/lang/String;ZILjava/lang/Object;)Lokio/Path;" ::
    .aload 2 ::
    .invokedynamic "makeConcatWithConstants" "\x01.rle" "(Lkotlin/uuid/Uuid;)Ljava/lang/String;" ::
    .invokevirtual "okio/Path" "resolve" "(Ljava/lang/String;)Lokio/Path;" ::
    .astore 3 :: .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "this$0" "Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;" ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getPersistedDataPath" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lokio/Path;" ::
    .aload 3 :: .invokevirtual "okio/Path" "resolve" "(Lokio/Path;)Lokio/Path;" ::
    .astore 4 :: .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "this$0" "Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;" ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getFileSystem$p" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "this$0" "Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;" ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getDispatchers$p" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "this$0" "Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;" ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getFlexibleCellStateSerializer$p" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "$saveableCellState" "Lcom/alexvanyo/composelife/data/model/SaveableCellState;" ::
    .invokevirtual "com/alexvanyo/composelife/data/model/SaveableCellState" "getCellState" "()Lcom/alexvanyo/composelife/model/CellState;" ::
    .aload 4 ::
    .getstatic "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$RunLengthEncoding" "INSTANCE" "Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat$RunLengthEncoding;" ::
    .checkcast "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat" ::
    .aload 0 :: .checkcast "kotlin/coroutines/Continuation" ::
    .aload 0 :: .aload 2 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "L$0" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 3 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "L$1" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 4 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "L$2" "Ljava/lang/Object;" ::
    .aload 0 :: .iconst 1 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "label" "I" ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImplKt" "access$writeCellStateToFile" "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellState;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .dup :: .aload 5 :: .if_acmpne 76 :: .aload 5 :: .areturn ::
    CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog.drop 63 := by
  jvm_rfl

private theorem ps_autosave2_drop76 :
    CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog.drop 76 =
    .pop :: .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "this$0" "Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "$saveableCellState" "Lcom/alexvanyo/composelife/data/model/SaveableCellState;" ::
    .ldcStr "rle" :: .aload 3 :: .aload 0 :: .checkcast "kotlin/coroutines/Continuation" ::
    .aload 0 :: .aload 2 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "L$0" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 3 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "L$1" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 4 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "L$2" "Ljava/lang/Object;" ::
    .aload 0 :: .iconst 2 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "label" "I" ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$saveSaveableCellState-Ut4daYg" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lcom/alexvanyo/composelife/data/model/SaveableCellState;Ljava/lang/String;Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .dup :: .aload 5 :: .if_acmpne 119 :: .aload 5 :: .areturn ::
    CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog.drop 106 := by
  jvm_rfl

private theorem ps_autosave2_drop119 :
    CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog.drop 119 =
    .areturn ::
    CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog.drop 120 := by
  jvm_rfl

private theorem ps_midStepInvokeStatic_writeFile {wf rf pc : Nat}
    {fs disp ser cs file fmt cont : DataVal} {rest : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    {rv : DataVal} {endSt : DataState}
    (hRun : Jvm.runJvmResFast (psFileHooks wf rf) 120
        CellStateRepositoryImplKt_writeCellStateToFile_prog 0
        CellStateRepositoryImplKt_writeCellStateToFile_prog
        (initDataJvmState [(0, fs), (1, disp), (2, ser), (3, cs), (4, file), (5, fmt), (6, cont)] hp jh) =
        some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (psMidHooks wf rf)
      ⟨pc, cont :: fmt :: file :: cs :: ser :: disp :: fs :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/data/CellStateRepositoryImplKt" "access$writeCellStateToFile"
      "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellState;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  rw [show Jvm.stepInvokeStaticGeneric (psMidHooks wf rf)
        ⟨pc, cont :: fmt :: file :: cs :: ser :: disp :: fs :: rest, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImplKt" "access$writeCellStateToFile"
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellState;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      psMidStepInvokeStatic wf rf
        ⟨pc, cont :: fmt :: file :: cs :: ser :: disp :: fs :: rest, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImplKt" "access$writeCellStateToFile"
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellState;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
      from rfl]
  unfold psMidStepInvokeStatic
  simp only [hRun]

private theorem ps_midStepInvokeStatic_saveSaveable {wf rf pc : Nat}
    {self scs ext file cont : DataVal} {rest : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    {rv : DataVal} {endSt : DataState}
    (hRun : Jvm.runJvmResFast dataBaseHooks 80
        CellStateRepositoryImpl_saveSaveableCellState_prog 0
        CellStateRepositoryImpl_saveSaveableCellState_prog
        (initDataJvmState [(0, self), (1, scs), (2, ext), (3, file), (4, cont)] hp jh) =
        some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (psMidHooks wf rf)
      ⟨pc, cont :: file :: ext :: scs :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$saveSaveableCellState-Ut4daYg"
      "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lcom/alexvanyo/composelife/data/model/SaveableCellState;Ljava/lang/String;Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  rw [show Jvm.stepInvokeStaticGeneric (psMidHooks wf rf)
        ⟨pc, cont :: file :: ext :: scs :: self :: rest, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$saveSaveableCellState-Ut4daYg"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lcom/alexvanyo/composelife/data/model/SaveableCellState;Ljava/lang/String;Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      psMidStepInvokeStatic wf rf
        ⟨pc, cont :: file :: ext :: scs :: self :: rest, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$saveSaveableCellState-Ut4daYg"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lcom/alexvanyo/composelife/data/model/SaveableCellState;Ljava/lang/String;Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
      from rfl]
  unfold psMidStepInvokeStatic
  simp only [hRun]

private theorem ps_autosave2_exec {wf rf af repoAddr scsAddr fnAddr csId : Nat}
    {idVal pcIdVal : DataVal} {id? : Option UInt64}
    {name? desc? : Option String} {gen : UInt64} {wasAutosaved : Bool}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hNeRepoFn : repoAddr ≠ fnAddr)
    (hNeScsFn : scsAddr ≠ fnAddr)
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hScs : PsSaveableOnJvmHeap jh scsAddr csId idVal id? name? desc? gen wasAutosaved pcIdVal)
    (hNeMdFn : ∀ mdAddr, jh.get? scsAddr = some (.instance clsSaveableCellState
      [("cellState", .ext (.cellStateVal csId)), ("cellStateMetadata", .heapRef mdAddr)]) → mdAddr ≠ fnAddr)
    (hNeIdFn : ∀ idAddr, idVal = .heapRef idAddr → idAddr ≠ fnAddr)
    (hFn : jh.get? fnAddr = some (.instance clsAutosave2
      [("this$0", .heapRef repoAddr), ("$saveableCellState", .heapRef scsAddr), ("label", .i32 0)]))
    (hLazy : hp.lazyValues.find? (fun p => p.1 == 0) = some (0, .ext (.okioPath psBasePath)))
    (hNoNl : ∀ s ∈ hp.getCellStateLines csId, s ≠ "\n")
    (hLen : (hp.getCellStateLines csId).length < 2 ^ 31)
    (hWfFuel : psWriteInnerFuel (hp.getCellStateLines csId).length ≤ wf)
    (hAfFuel : 92 ≤ af) :
    let uid := hp.nextUuid
    let relPath := s!"AutosavedCellStates/uuid-{uid}.rle"
    let fullPath := s!"/data/AutosavedCellStates/uuid-{uid}.rle"
    let savedId : UInt64 := id?.getD hp.nextCellStateId
    let hpFile : DataHeap := { hp with
      nextUuid := uid + 1
      pathLinks := (fullPath, psBasePath, relPath) ::
        (relPath, "AutosavedCellStates", s!"uuid-{uid}.rle") :: hp.pathLinks
      createdDirs := psAutosaveDir :: hp.createdDirs
      files := { path := fullPath, lines := hp.getCellStateLines csId,
                 dir := psAutosaveDir, relPath := s!"uuid-{uid}.rle",
                 lastModMs? := some hp.clockNowMs } ::
        hp.files.filter (fun x => x.path != fullPath)
      nextSeqId := hp.nextSeqId + 1
      nextIterId := hp.nextIterId + 1 }
    let upserted := hpFile.upsertDbCellState id? name? desc? (some "rle") none (some relPath) gen true none
    ∃ endSt boxAddr seqs' iters',
      Jvm.runJvmResFast (psMidHooks wf rf) af
        CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog 0
        CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh) =
        some (.heapRef boxAddr, endSt) ∧
      endSt.jvmHeap.get? boxAddr = some (.instance clsCellStateId [("value", .i64 savedId)]) ∧
      PsRepoOnJvmHeap endSt.jvmHeap repoAddr ∧
      (∀ k, k < jh.objects.size → k ≠ fnAddr → endSt.jvmHeap.get? k = jh.get? k) ∧
      jh.objects.size ≤ endSt.jvmHeap.objects.size ∧
      endSt.heap = { upserted.2 with seqs := seqs', iters := iters' } := by
  dsimp only
  let uid := hp.nextUuid
  let fileName := s!"uuid-{uid}.rle"
  let relPath := s!"AutosavedCellStates/uuid-{uid}.rle"
  let fullPath := s!"/data/AutosavedCellStates/uuid-{uid}.rle"
  let savedId : UInt64 := id?.getD hp.nextCellStateId
  have hRelPathEq : resolvePathStr "AutosavedCellStates" fileName = relPath := by
    have hNe : (fileName == "") = false := by
      apply beq_false_of_ne; intro h0
      have hL := congrArg String.length h0
      have hGt : ("uuid-" ++ toString uid ++ ".rle").length ≥ 5 := by
        simp only [String.length_append]
        have hP : ("uuid-").length = 5 := by decide
        omega
      change ("uuid-" ++ toString uid ++ ".rle").length = 0 at hL; omega
    unfold resolvePathStr
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    change "AutosavedCellStates" ++ "/" ++ ("uuid-" ++ toString uid ++ ".rle") =
      "AutosavedCellStates/uuid-" ++ toString uid ++ ".rle"
    simp only [← String.append_assoc]; rfl
  have hFullPathEq : resolvePathStr psBasePath relPath = fullPath := by
    have hNe : (relPath == "") = false := by
      apply beq_false_of_ne; intro h0
      have hL := congrArg String.length h0
      have hGt : ("AutosavedCellStates/uuid-" ++ toString uid ++ ".rle").length ≥ 25 := by
        simp only [String.length_append]
        have hP : ("AutosavedCellStates/uuid-").length = 25 := by decide
        omega
      change ("AutosavedCellStates/uuid-" ++ toString uid ++ ".rle").length = 0 at hL; omega
    unfold resolvePathStr psBasePath
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    change "/data" ++ "/" ++ ("AutosavedCellStates/uuid-" ++ toString uid ++ ".rle") =
      "/data/AutosavedCellStates/uuid-" ++ toString uid ++ ".rle"
    simp only [← String.append_assoc]; rfl
  let hp1 : DataHeap := { hp with nextUuid := uid + 1 }
  let hp2 : DataHeap := hp1.recordPathLink relPath "AutosavedCellStates" fileName
  let hp3 : DataHeap := hp2.recordPathLink fullPath psBasePath relPath
  let fInit : List (String × DataVal) :=
    [("this$0", .heapRef repoAddr), ("$saveableCellState", .heapRef scsAddr), ("label", .i32 0)]
  let f1 : List (String × DataVal) :=
    ("label", .i32 1) :: (("L$2", .null) :: (("L$1", .ext (.okioPath relPath)) ::
      (("L$0", .null) :: fInit.filter (fun p => p.1 != "L$0")).filter (fun p => p.1 != "L$1")).filter
      (fun p => p.1 != "L$2")).filter (fun p => p.1 != "label")
  let jh1 := jh.set fnAddr (.instance clsAutosave2 f1)
  have hSt1 : jh1.statics = [] := by
    rcases jh with ⟨o, s⟩; simp only [jh1, Jvm.JvmHeap.set]; split <;> exact hRepo.2
  have hParent3 : hp3.parentOf fullPath = some psAutosaveDir := by
    unfold DataHeap.parentOf
    rw [ps_parentPathStr_autosave uid]
  have hWfRun := ps_writeFile_exec (wf := wf) (rf := rf) (csId := csId) (contAddr := fnAddr)
    (path := fullPath) (parentDir := psAutosaveDir) (jh := jh1) (hp := hp3)
    hSt1 hParent3 hNoNl hLen hWfFuel
  rcases hWfRun with ⟨wfEnd, seqs', iters', hWfExec, hWfSt, hWfGetOld, hWfSz, hWfHp⟩
  have hJh1Sz : jh1.objects.size = jh.objects.size := by
    rcases jh with ⟨o, s⟩; simp only [jh1, Jvm.JvmHeap.set]; split <;> simp
  have hFnLt : fnAddr < jh.objects.size := Jvm.jvmHeap_get?_some_lt hFn
  have hFnWf : wfEnd.jvmHeap.get? fnAddr = some (.instance clsAutosave2 f1) := by
    rw [hWfGetOld fnAddr (by omega)]; exact Jvm.jvmHeap_get?_set_self hFn
  let f2 : List (String × DataVal) :=
    ("label", .i32 2) :: (("L$2", .null) :: (("L$1", .null) ::
      (("L$0", .null) :: f1.filter (fun p => p.1 != "L$0")).filter (fun p => p.1 != "L$1")).filter
      (fun p => p.1 != "L$2")).filter (fun p => p.1 != "label")
  let jh2 := wfEnd.jvmHeap.set fnAddr (.instance clsAutosave2 f2)
  have hRepoWf : PsRepoOnJvmHeap wfEnd.jvmHeap repoAddr := by
    have hlt := Jvm.jvmHeap_get?_some_lt hRepo.1
    exact ⟨by rw [hWfGetOld repoAddr (by omega), Jvm.jvmHeap_get?_set_ne jh _ hNeRepoFn]; exact hRepo.1, hWfSt⟩
  have hRepo2 : PsRepoOnJvmHeap jh2 repoAddr := ps_repoOnJvmHeap_set_ne hRepoWf _ hNeRepoFn
  have hScsWf : PsSaveableOnJvmHeap wfEnd.jvmHeap scsAddr csId idVal id? name? desc? gen wasAutosaved pcIdVal := by
    rcases hScs with ⟨mdAddr, hS, hM, hId, hIdBound⟩
    have hltS := Jvm.jvmHeap_get?_some_lt hS
    have hltM := Jvm.jvmHeap_get?_some_lt hM
    refine ⟨mdAddr,
      by rw [hWfGetOld scsAddr (by omega), Jvm.jvmHeap_get?_set_ne jh _ hNeScsFn]; exact hS,
      by rw [hWfGetOld mdAddr (by omega), Jvm.jvmHeap_get?_set_ne jh _ (hNeMdFn mdAddr hS)]; exact hM,
      ?_, fun a ha => by have := hIdBound a ha; omega⟩
    cases idVal with
    | null => exact hId
    | heapRef a =>
      have hltA := hIdBound a rfl
      have hGetA : wfEnd.jvmHeap.get? a = jh.get? a := by
        rw [hWfGetOld a (by omega), Jvm.jvmHeap_get?_set_ne jh _ (hNeIdFn a rfl)]
      have hGetA' : wfEnd.jvmHeap.objects.toList[a]? = jh.objects.toList[a]? := by
        simpa [Jvm.JvmHeap.get?] using hGetA
      simpa [getOptBoxedId?, Jvm.JvmHeap.readField?, hGetA'] using hId
    | _ => simp [getOptBoxedId?] at hId
  have hScs2 : PsSaveableOnJvmHeap jh2 scsAddr csId idVal id? name? desc? gen wasAutosaved pcIdVal :=
    ps_saveableOnJvmHeap_set_ge hScsWf hNeScsFn
      (fun mdAddr hS' => by
        rcases hScs with ⟨md0, hS0, _, _, _⟩
        have hltS := Jvm.jvmHeap_get?_some_lt hS0
        have hEq : wfEnd.jvmHeap.get? scsAddr = jh.get? scsAddr := by
          rw [hWfGetOld scsAddr (by omega), Jvm.jvmHeap_get?_set_ne jh _ hNeScsFn]
        rw [hEq] at hS'
        exact hNeMdFn mdAddr hS')
      hNeIdFn _
  have hSaveRun := ps_saveSaveableCellState_exec (repoAddr := repoAddr) (scsAddr := scsAddr)
    (csId := csId) (contAddr := fnAddr) (idVal := idVal) (pcIdVal := pcIdVal)
    (relPath := relPath) (jh := jh2) (hp := wfEnd.heap) hRepo2 hScs2
  rcases hSaveRun with ⟨saveEnd, boxAddr, hSaveExec, hBox, hSaveSt, hSaveGetOld, hSaveSz, hSaveHp⟩
  -- Execute PC 0 -> PC 119 under abstract `h`
  have hAux : ∀ (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h),
      (∀ locsA, Jvm.stepInvokeStaticGeneric h
        ⟨57, [.heapRef fnAddr, .ext (.cellStateFormat "rle"), .ext (.okioPath fullPath),
              .ext (.cellStateVal csId), .ext (.flexibleSerializer 0), .ext (.dispatchers 0),
              .ext (.fileSystem 0)], locsA, jh1, hp3⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImplKt" "access$writeCellStateToFile"
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellState;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
        .inl (some ⟨58, [.ext .unit], locsA, wfEnd.jvmHeap, wfEnd.heap⟩)) →
      (∀ locsA, Jvm.stepInvokeStaticGeneric h
        ⟨100, [.heapRef fnAddr, .ext (.okioPath relPath), .str "rle", .heapRef scsAddr, .heapRef repoAddr],
          locsA, jh2, wfEnd.heap⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$saveSaveableCellState-Ut4daYg"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lcom/alexvanyo/composelife/data/model/SaveableCellState;Ljava/lang/String;Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
        .inl (some ⟨101, [.heapRef boxAddr], locsA, saveEnd.jvmHeap, saveEnd.heap⟩)) →
      ∃ locsFin,
        Jvm.runJvmResFast h af
          CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog 0
          CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog
          (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh) =
        some (.heapRef boxAddr, ⟨119, [.heapRef boxAddr], locsFin, saveEnd.jvmHeap, saveEnd.heap⟩) := by
    intro h hh hCallWf hCallSave
    obtain ⟨f0, rfl⟩ : ∃ f0, af = f0 + 91 := ⟨af - 91, by omega⟩
    let locs0 := (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh).locals
    have hL0_0 : locs0 0 = .heapRef fnAddr := rfl
    have hL0_1 : locs0 1 = .ext .unit := rfl
    have hSub : (clsAutosave2 == "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" ||
        h.isSubtypeOf clsAutosave2 "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2") = true := by
      simp [clsAutosave2]
    have hResUuid : ∀ locsA, h.resolveStatic ⟨7, [], locsA, jh, hp⟩
        "kotlin/uuid/Uuid" "Companion" "Lkotlin/uuid/Uuid$Companion;" = some (.ext .uuidCompanion) :=
      fun _ => by rw [hh.resolveStatic_eq]; rfl
    have hUuidRand : ∀ locsA, Jvm.stepInvokeVirtualGeneric h ⟨8, [.ext .uuidCompanion], locsA, jh, hp⟩
        "kotlin/uuid/Uuid$Companion" "random" "()Lkotlin/uuid/Uuid;" =
        .inl (some ⟨9, [.ext (.uuid uid)], locsA, jh, hp1⟩) := by
      intro locsA
      have hV := hh.stepInvokeVirtual_base ⟨8, [.ext .uuidCompanion], locsA, jh, hp⟩
        "kotlin/uuid/Uuid$Companion" "random" "()Lkotlin/uuid/Uuid;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]; rfl
    have hResPathComp : ∀ locsA, h.resolveStatic ⟨10, [], locsA, jh, hp1⟩
        "okio/Path" "Companion" "Lokio/Path$Companion;" = some (.ext .okioPathCompanion) :=
      fun _ => by rw [hh.resolveStatic_eq]; rfl
    have hPathGet : ∀ locsA, Jvm.stepInvokeStaticGeneric h
        ⟨15, [.null, .i32 1, .i32 0, .str "AutosavedCellStates", .ext .okioPathCompanion], locsA, jh, hp1⟩
        "okio/Path$Companion" "get$default" "(Lokio/Path$Companion;Ljava/lang/String;ZILjava/lang/Object;)Lokio/Path;" =
        .inl (some ⟨16, [.ext (.okioPath "AutosavedCellStates")], locsA, jh, hp1⟩) := by
      intro locsA
      have hS := hh.stepInvokeStatic_base
        ⟨15, [.null, .i32 1, .i32 0, .str "AutosavedCellStates", .ext .okioPathCompanion], locsA, jh, hp1⟩
        "okio/Path$Companion" "get$default" "(Lokio/Path$Companion;Ljava/lang/String;ZILjava/lang/Object;)Lokio/Path;"
        (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeStatic _ _ _ _ = _; rw [hS]; rfl
    have hResolve1 : ∀ locsA, Jvm.stepInvokeVirtualGeneric h
        ⟨18, [.str fileName, .ext (.okioPath "AutosavedCellStates")], locsA, jh, hp1⟩
        "okio/Path" "resolve" "(Ljava/lang/String;)Lokio/Path;" =
        .inl (some ⟨19, [.ext (.okioPath relPath)], locsA, jh, hp2⟩) := by
      intro locsA
      have hV := hh.stepInvokeVirtual_base
        ⟨18, [.str fileName, .ext (.okioPath "AutosavedCellStates")], locsA, jh, hp1⟩
        "okio/Path" "resolve" "(Ljava/lang/String;)Lokio/Path;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
      change Sum.inl (some (Jvm.JvmState.mk 19 [.ext (.okioPath (resolvePathStr "AutosavedCellStates" fileName))]
        locsA jh (hp1.recordPathLink (resolvePathStr "AutosavedCellStates" fileName) "AutosavedCellStates" fileName))) = _
      rw [hRelPathEq]
    have hResolve2 : ∀ locsA, Jvm.stepInvokeVirtualGeneric h
        ⟨24, [.ext (.okioPath relPath), .ext (.okioPath psBasePath)], locsA, jh, hp2⟩
        "okio/Path" "resolve" "(Lokio/Path;)Lokio/Path;" =
        .inl (some ⟨25, [.ext (.okioPath fullPath)], locsA, jh, hp3⟩) := by
      intro locsA
      have hV := hh.stepInvokeVirtual_base
        ⟨24, [.ext (.okioPath relPath), .ext (.okioPath psBasePath)], locsA, jh, hp2⟩
        "okio/Path" "resolve" "(Lokio/Path;)Lokio/Path;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
      change Sum.inl (some (Jvm.JvmState.mk 25 [.ext (.okioPath (resolvePathStr psBasePath relPath))]
        locsA jh (hp2.recordPathLink (resolvePathStr psBasePath relPath) psBasePath relPath))) = _
      rw [hFullPathEq]
    have hGetDisp : ∀ locsA stk, Jvm.stepInvokeStaticGeneric h
        ⟨31, .heapRef repoAddr :: stk, locsA, jh, hp3⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getDispatchers$p"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;" =
        .inl (some ⟨32, .ext (.dispatchers 0) :: stk, locsA, jh, hp3⟩) := by
      intro locsA stk
      have hS := hh.stepInvokeStatic_base ⟨31, .heapRef repoAddr :: stk, locsA, jh, hp3⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getDispatchers$p"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;"
        (by decide) (by decide) (by decide) (by decide)
      have hR : jh.readField? (.heapRef repoAddr) "dispatchers" = some (.ext (.dispatchers 0)) := by
        rw [ps_readField?_of_get? hRepo.1]; rfl
      change h.stepInvokeStatic _ _ _ _ = _; rw [hS]
      change (match jh.readField? (.heapRef repoAddr) "dispatchers" with
        | some v => Sum.inl (some (Jvm.JvmState.mk 32 (v :: stk) locsA jh hp3))
        | none => Sum.inr none) = _
      rw [hR]
    have hGetSer : ∀ locsA stk, Jvm.stepInvokeStaticGeneric h
        ⟨34, .heapRef repoAddr :: stk, locsA, jh, hp3⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getFlexibleCellStateSerializer$p"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;" =
        .inl (some ⟨35, .ext (.flexibleSerializer 0) :: stk, locsA, jh, hp3⟩) := by
      intro locsA stk
      have hS := hh.stepInvokeStatic_base ⟨34, .heapRef repoAddr :: stk, locsA, jh, hp3⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getFlexibleCellStateSerializer$p"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;"
        (by decide) (by decide) (by decide) (by decide)
      have hR : jh.readField? (.heapRef repoAddr) "flexibleCellStateSerializer" = some (.ext (.flexibleSerializer 0)) := by
        rw [ps_readField?_of_get? hRepo.1]; rfl
      change h.stepInvokeStatic _ _ _ _ = _; rw [hS]
      change (match jh.readField? (.heapRef repoAddr) "flexibleCellStateSerializer" with
        | some v => Sum.inl (some (Jvm.JvmState.mk 35 (v :: stk) locsA jh hp3))
        | none => Sum.inr none) = _
      rw [hR]
    have hGetCs : ∀ locsA stk, Jvm.stepInvokeVirtualGeneric h
        ⟨37, .heapRef scsAddr :: stk, locsA, jh, hp3⟩
        "com/alexvanyo/composelife/data/model/SaveableCellState" "getCellState"
        "()Lcom/alexvanyo/composelife/model/CellState;" =
        .inl (some ⟨38, .ext (.cellStateVal csId) :: stk, locsA, jh, hp3⟩) := by
      intro locsA stk
      rcases hScs with ⟨mdAddr, hS, _, _, _⟩
      have hR : jh.readField? (.heapRef scsAddr) "cellState" = some (.ext (.cellStateVal csId)) := by
        rw [ps_readField?_of_get? hS]; rfl
      have hV := hh.stepInvokeVirtual_base ⟨37, .heapRef scsAddr :: stk, locsA, jh, hp3⟩
        "com/alexvanyo/composelife/data/model/SaveableCellState" "getCellState"
        "()Lcom/alexvanyo/composelife/model/CellState;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
      change (match jh.readField? (.heapRef scsAddr) "cellState" with
        | some v => Sum.inl (some (Jvm.JvmState.mk 38 (v :: stk) locsA jh hp3))
        | none => Sum.inr none) = _
      rw [hR]
    have hResRle : ∀ locsA stk, h.resolveStatic ⟨39, stk, locsA, jh, hp3⟩
        "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$RunLengthEncoding" "INSTANCE"
        "Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat$RunLengthEncoding;" =
        some (.ext (.cellStateFormat "rle")) :=
      fun _ _ => by rw [hh.resolveStatic_eq]; rfl
    have hCastFmt : Jvm.evalCheckCast h jh "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat"
        (.ext (.cellStateFormat "rle")) = some (.ext (.cellStateFormat "rle")) :=
      ps_evalCheckCast_ext hh.toPsBaseHookCompat jh _ _ _ rfl
    have hCastCont0 : Jvm.evalCheckCast h jh "kotlin/coroutines/Continuation" (.heapRef fnAddr) =
        some (.heapRef fnAddr) := ps_evalCheckCast_heapRef hh.toPsBaseHookCompat hFn
    have hCastContWf : Jvm.evalCheckCast h wfEnd.jvmHeap "kotlin/coroutines/Continuation" (.heapRef fnAddr) =
        some (.heapRef fnAddr) := ps_evalCheckCast_heapRef hh.toPsBaseHookCompat hFnWf
    have hNeSuspUnit : Jvm.JvmVal.refEq? h.beqRefExt (.ext .unit) (.ext .coroutineSuspended)
        h.extDisjointFromHeap = some false := by rw [hh.beqRefExt_eq]; rfl
    have hNeSuspBox : Jvm.JvmVal.refEq? h.beqRefExt (.heapRef boxAddr) (.ext .coroutineSuspended)
        h.extDisjointFromHeap = some false := by rw [hh.extDisjoint_eq]; rfl
    let locs1 : Nat → DataVal :=
      setLocal (setLocal (setLocal (setLocal locs0 5 (.ext .coroutineSuspended))
        2 (.ext (.uuid uid))) 3 (.ext (.okioPath relPath))) 4 (.ext (.okioPath fullPath))
    refine ⟨locs1, ?_⟩
    change Jvm.runJvmResFast h (f0 + 91)
        CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog 0
        CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog ⟨0, [], locs0, jh, hp⟩ = _
    conv => lhs; arg 5; rw [ps_autosave2_drop0]
    rw [Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_getSuspended hh),
      ps_step_astore, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL0_1,
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_throwOnFailure_unit hh),
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL0_0,
      ps_step_getfield hFn hSub rfl, ps_step_tableswitch_0,
      ps_autosave2_drop7,
      ps_step_getstatic (ps_getStatic?_eq_none_of_statics_nil hRepo.2 _ _) (hResUuid _),
      Jvm.runJvmResFast_invokevirtual_step h (hUuidRand _), ps_step_astore,
      ps_step_getstatic (ps_getStatic?_eq_none_of_statics_nil hRepo.2 _ _) (hResPathComp _),
      ps_step_ldcStr, ps_step_iconst, ps_step_iconst, ps_step_aconstNull,
      Jvm.runJvmResFast_invokestatic_step h (hPathGet _),
      ps_step_aload, ps_setLocal_self, ps_step_invokedynamic_uuid_rle hh.toPsBaseHookCompat,
      Jvm.runJvmResFast_invokevirtual_step h (hResolve1 _), ps_step_astore,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide),
      ps_setLocal_ne _ _ _ _ (by decide), hL0_0,
      ps_step_getfield hFn hSub rfl,
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_accessGetPersistedDataPath hh hRepo
        (by simpa [hp2, hp1, DataHeap.recordPathLink] using hLazy)),
      ps_step_aload, ps_setLocal_self, Jvm.runJvmResFast_invokevirtual_step h (hResolve2 _),
      ps_step_astore,
      show setLocal (setLocal (setLocal (setLocal locs0 5 (.ext .coroutineSuspended))
        2 (.ext (.uuid uid))) 3 (.ext (.okioPath relPath))) 4 (.ext (.okioPath fullPath)) = locs1 from rfl,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_getfield hFn hSub rfl,
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_accessGetFileSystem hh hRepo),
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_getfield hFn hSub rfl,
      Jvm.runJvmResFast_invokestatic_step h (hGetDisp _ _),
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_getfield hFn hSub rfl,
      Jvm.runJvmResFast_invokestatic_step h (hGetSer _ _),
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_getfield hFn hSub rfl,
      Jvm.runJvmResFast_invokevirtual_step h (hGetCs _ _),
      ps_step_aload, show locs1 4 = .ext (.okioPath fullPath) by simp [locs1, setLocal],
      ps_step_getstatic (ps_getStatic?_eq_none_of_statics_nil hRepo.2 _ _) (hResRle _ _),
      ps_step_checkcast hCastFmt,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_checkcast hCastCont0,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_aload, show locs1 2 = .ext (.uuid uid) by simp [locs1, setLocal],
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_spilling hh),
      ps_step_putfield hFn hSub,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_aload, show locs1 3 = .ext (.okioPath relPath) by simp [locs1, setLocal],
      ps_step_putfield_set hFn hSub,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_aload, show locs1 4 = .ext (.okioPath fullPath) by simp [locs1, setLocal],
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_spilling hh),
      ps_step_putfield_set hFn hSub,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_iconst, ps_step_putfield_set hFn hSub,
      show jh.set fnAddr (.instance clsAutosave2 f1) = jh1 from rfl,
      Jvm.runJvmResFast_invokestatic_step h (hCallWf _),
      ps_step_dup, ps_step_aload, show locs1 5 = .ext .coroutineSuspended by simp [locs1, setLocal],
      ps_step_if_acmpne_branch hNeSuspUnit,
      ps_autosave2_drop76, ps_step_pop,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_getfield hFnWf hSub rfl,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_getfield hFnWf hSub rfl,
      ps_step_ldcStr, ps_step_aload, show locs1 3 = .ext (.okioPath relPath) by simp [locs1, setLocal],
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_checkcast hCastContWf,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_aload, show locs1 2 = .ext (.uuid uid) by simp [locs1, setLocal],
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_spilling hh),
      ps_step_putfield hFnWf hSub,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_aload, show locs1 3 = .ext (.okioPath relPath) by simp [locs1, setLocal],
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_spilling hh),
      ps_step_putfield_set hFnWf hSub,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_aload, show locs1 4 = .ext (.okioPath fullPath) by simp [locs1, setLocal],
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_spilling hh),
      ps_step_putfield_set hFnWf hSub,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_iconst, ps_step_putfield_set hFnWf hSub,
      show wfEnd.jvmHeap.set fnAddr (.instance clsAutosave2 f2) = jh2 from rfl,
      Jvm.runJvmResFast_invokestatic_step h (hCallSave _),
      ps_step_dup, ps_step_aload, show locs1 5 = .ext .coroutineSuspended by simp [locs1, setLocal],
      ps_step_if_acmpne_branch hNeSuspBox,
      ps_autosave2_drop119, ps_step_areturn]
  rcases hAux (psMidHooks wf rf) (ps_prune2Compat_psMidHooks wf rf)
    (fun _ => ps_midStepInvokeStatic_writeFile hWfExec)
    (fun _ => ps_midStepInvokeStatic_saveSaveable hSaveExec) with ⟨locsFin, hRun⟩
  have hJh2Sz : jh2.objects.size = wfEnd.jvmHeap.objects.size := by
    change (wfEnd.jvmHeap.set fnAddr _).objects.size = wfEnd.jvmHeap.objects.size
    generalize wfEnd.jvmHeap = jW; rcases jW with ⟨o, s⟩; simp only [Jvm.JvmHeap.set]; split <;> simp
  refine ⟨⟨119, [.heapRef boxAddr], locsFin, saveEnd.jvmHeap, saveEnd.heap⟩, boxAddr, seqs', iters',
    hRun, ?_, ?_, ?_, by dsimp only; omega, ?_⟩
  · have hIdEq : (wfEnd.heap.upsertDbCellState id? name? desc? (some "rle") none (some relPath) gen true none).1 =
        savedId := by
      cases id? <;> simp [DataHeap.upsertDbCellState, savedId, hWfHp, hp3, hp2, hp1, DataHeap.recordPathLink]
    simpa [hIdEq] using hBox
  · have hlt := Jvm.jvmHeap_get?_some_lt hRepo.1
    exact ⟨by
      rw [hSaveGetOld repoAddr (by omega), Jvm.jvmHeap_get?_set_ne wfEnd.jvmHeap _ hNeRepoFn,
        hWfGetOld repoAddr (by omega), Jvm.jvmHeap_get?_set_ne jh _ hNeRepoFn]
      exact hRepo.1, hSaveSt⟩
  · intro k hk hNe
    rw [hSaveGetOld k (by omega), Jvm.jvmHeap_get?_set_ne wfEnd.jvmHeap _ hNe,
      hWfGetOld k (by omega), Jvm.jvmHeap_get?_set_ne jh _ hNe]
  · rw [hSaveHp, hWfHp]
    have hPar : (parentPathStr fullPath).getD "" = psAutosaveDir := by
      rw [ps_parentPathStr_autosave uid]; rfl
    have hNam : fileNameStr fullPath = fileName := ps_fileNameStr_autosave uid
    rw [hPar, hNam]
    cases id? <;> rfl

private theorem ps_autosave_outer_prog_def :
    CellStateRepositoryImpl_autosaveCellState_prog =
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "dispatchers" "Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;" ::
    .invokeinterface "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" "getIO" "()Lkotlin/coroutines/CoroutineContext;" ::
    .newClass "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" ::
    .dup :: .aload 0 :: .aload 1 :: .aconstNull ::
    .invokespecial "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "<init>" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lcom/alexvanyo/composelife/data/model/SaveableCellState;Lkotlin/coroutines/Continuation;)V" ::
    .checkcast "kotlin/jvm/functions/Function2" ::
    .ldcStr "com.alexvanyo.composelife.data.CellStateRepositoryImpl" ::
    .ldcStr "autosaveCellState-kClZ_lk" :: .ldcStr "CellStateRepositoryImpl.kt" ::
    .iconst 126 :: .iconst 4 :: .anewarray "java/lang/Object" ::
    .dup :: .iconst 0 :: .ldcStr "this" :: .aastore ::
    .dup :: .iconst 1 :: .aload 0 :: .aastore ::
    .dup :: .iconst 2 :: .ldcStr "saveableCellState" :: .aastore ::
    .dup :: .iconst 3 :: .aload 1 :: .aastore ::
    .aload 2 ::
    .invokestatic "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation" "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" ::
    .invokestatic "kotlinx/coroutines/BuildersKt" "withContext" "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .areturn :: [] := by
  jvm_rfl

private theorem ps_repoStepInvokeStatic_withContext_autosave2 {wf rf af cf pf pc fnAddr : Nat}
    {ctx cont : DataVal} {rest : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} {fields : List (String × DataVal)}
    {rv : DataVal} {endSt : DataState}
    (hFn : jh.get? fnAddr = some (.instance clsAutosave2 fields))
    (hRun : Jvm.runJvmResFast (psMidHooks wf rf) af
        CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog 0
        CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (psRepoHooks wf rf af cf pf)
      ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
      "kotlinx/coroutines/BuildersKt" "withContext"
      "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  rw [show Jvm.stepInvokeStaticGeneric (psRepoHooks wf rf af cf pf)
        ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
        "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      psRepoStepInvokeStatic wf rf af cf pf
        ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
        "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
      from rfl]
  unfold psRepoStepInvokeStatic
  simp only [hFn, clsAutosave2, hRun]

/-- Universal symbolic execution of the real lifted JVM bytecode
`CellStateRepositoryImpl.autosaveCellState` under `psRepoHooks`, for ANY well-formed
database+filesystem heap `hp` and ANY `SaveableCellState` on `jh`. -/
theorem ps_autosaveCellState_exec
    {wf rf af cf pf outerFuel repoAddr scsAddr csId : Nat}
    {idVal pcIdVal : DataVal} {id? : Option UInt64}
    {name? desc? : Option String} {gen : UInt64} {wasAutosaved : Bool}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hScs : PsSaveableOnJvmHeap jh scsAddr csId idVal id? name? desc? gen wasAutosaved pcIdVal)
    (hWf : PsHeapWellFormed hp)
    (hNoNl : ∀ s ∈ hp.getCellStateLines csId, s ≠ "\n")
    (hLen : (hp.getCellStateLines csId).length < 2 ^ 31)
    (hWfFuel : psWriteInnerFuel (hp.getCellStateLines csId).length ≤ wf)
    (hAfFuel : 92 ≤ af)
    (hOuterFuel : 37 ≤ outerFuel) :
    let uid := hp.nextUuid
    let relPath := s!"AutosavedCellStates/uuid-{uid}.rle"
    let fullPath := s!"/data/AutosavedCellStates/uuid-{uid}.rle"
    let savedId : UInt64 := id?.getD hp.nextCellStateId
    let hpFile : DataHeap := { hp with
      nextUuid := uid + 1
      pathLinks := (fullPath, psBasePath, relPath) ::
        (relPath, "AutosavedCellStates", s!"uuid-{uid}.rle") :: hp.pathLinks
      createdDirs := psAutosaveDir :: hp.createdDirs
      files := { path := fullPath, lines := hp.getCellStateLines csId,
                 dir := psAutosaveDir, relPath := s!"uuid-{uid}.rle",
                 lastModMs? := some hp.clockNowMs } ::
        hp.files.filter (fun x => x.path != fullPath)
      nextSeqId := hp.nextSeqId + 1
      nextIterId := hp.nextIterId + 1 }
    let upserted := hpFile.upsertDbCellState id? name? desc? (some "rle") none (some relPath) gen true none
    ∃ endSt boxAddr seqs' iters',
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) outerFuel
        CellStateRepositoryImpl_autosaveCellState_prog 0
        CellStateRepositoryImpl_autosaveCellState_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .ext (.continuation 0))] hp jh) =
        some (.heapRef boxAddr, endSt) ∧
      endSt.jvmHeap.get? boxAddr = some (.instance clsCellStateId [("value", .i64 savedId)]) ∧
      PsRepoOnJvmHeap endSt.jvmHeap repoAddr ∧
      (∀ k, k < jh.objects.size → endSt.jvmHeap.get? k = jh.get? k) ∧
      jh.objects.size ≤ endSt.jvmHeap.objects.size ∧
      endSt.heap = { upserted.2 with seqs := seqs', iters := iters' } := by
  dsimp only
  let fnAddr := jh.objects.size
  have hRepoLt := Jvm.jvmHeap_get?_some_lt hRepo.1
  have hScsLt : scsAddr < jh.objects.size := by rcases hScs with ⟨_, hS, _, _, _⟩; exact Jvm.jvmHeap_get?_some_lt hS
  have hNeRepoFn : repoAddr ≠ fnAddr := by omega
  have hNeScsFn : scsAddr ≠ fnAddr := by omega
  let jh1 := (jh.allocFast (.instance clsAutosave2 [])).2
  have hJh1Eq : jh1 = (jh.alloc (.instance clsAutosave2 [])).2 := ps_allocFast_snd_eq_alloc _ _
  have hFn1 : jh1.get? fnAddr = some (.instance clsAutosave2 []) := ps_allocFast_get?_self jh _
  let jh2 := jh1.setFast fnAddr (.instance clsAutosave2
    [("this$0", .heapRef repoAddr), ("$saveableCellState", .heapRef scsAddr), ("label", .i32 0)])
  have hJh2Eq : jh2 = jh1.set fnAddr (.instance clsAutosave2
      [("this$0", .heapRef repoAddr), ("$saveableCellState", .heapRef scsAddr), ("label", .i32 0)]) :=
    ps_setFast_eq_set _ _ _
  have hFn2 : jh2.get? fnAddr = some (.instance clsAutosave2
      [("this$0", .heapRef repoAddr), ("$saveableCellState", .heapRef scsAddr), ("label", .i32 0)]) := by
    rw [hJh2Eq]; exact Jvm.jvmHeap_get?_set_self hFn1
  let arrAddr := jh2.objects.size
  let jh3 := (jh2.alloc (.objArray "java/lang/Object" (Array.replicate 4 (Jvm.JvmVal.null : DataVal)))).2
  have hArr3 : jh3.get? arrAddr = some (.objArray "java/lang/Object" (Array.replicate 4 (Jvm.JvmVal.null : DataVal))) :=
    Jvm.jvmHeap_get?_alloc_self jh2 _
  have hSz1 : jh1.objects.size = jh.objects.size + 1 := by
    rw [hJh1Eq]; rcases jh with ⟨o, s⟩; simp [Jvm.JvmHeap.alloc]
  have hSz2 : jh2.objects.size = jh.objects.size + 1 := by
    rw [hJh2Eq]; rcases jh1 with ⟨o, s⟩; simp only [Jvm.JvmHeap.set]; split <;> simpa using hSz1
  have hRepoNeArr : repoAddr ≠ arrAddr := by omega
  have hScsNeArr : scsAddr ≠ arrAddr := by omega
  have hFnNeArr : fnAddr ≠ arrAddr := by omega
  have hPre34 : ∀ (h : Jvm.JvmHooks DataExt DataHeap) (hB : PsBaseHookCompat h),
      (∀ st, h.stepInvokeSpecial st
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "<init>"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lcom/alexvanyo/composelife/data/model/SaveableCellState;Lkotlin/coroutines/Continuation;)V" =
      dataStepInvokeSpecial st
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "<init>"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lcom/alexvanyo/composelife/data/model/SaveableCellState;Lkotlin/coroutines/Continuation;)V") →
      ∃ elemsFin,
        Jvm.runJvmResFast h outerFuel
          CellStateRepositoryImpl_autosaveCellState_prog 0
          CellStateRepositoryImpl_autosaveCellState_prog
          (initDataJvmState [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .ext (.continuation 0))] hp jh) =
        Jvm.runJvmResFast h (outerFuel - 34)
          CellStateRepositoryImpl_autosaveCellState_prog 34
          [.invokestatic "kotlinx/coroutines/BuildersKt" "withContext" "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
           .areturn]
          ⟨34, [.ext (.continuation 0), .heapRef fnAddr, .ext .coroutineContext],
            (initDataJvmState [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .ext (.continuation 0))] hp jh).locals,
            jh3.set arrAddr (.objArray "java/lang/Object" elemsFin), hp⟩ := by
    intro h hB hSp
    obtain ⟨f0, rfl⟩ : ∃ f0, outerFuel = f0 + 34 := ⟨outerFuel - 34, by omega⟩
    have hSubF : f0 + 34 - 34 = f0 := by omega
    rw [hSubF]
    let locs := (initDataJvmState [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .ext (.continuation 0))] hp jh).locals
    have hL0 : locs 0 = .heapRef repoAddr := rfl
    have hL1 : locs 1 = .heapRef scsAddr := rfl
    have hL2 : locs 2 = .ext (.continuation 0) := rfl
    have hSubRepo : (clsCellStateRepositoryImpl == "com/alexvanyo/composelife/data/CellStateRepositoryImpl" ||
        h.isSubtypeOf clsCellStateRepositoryImpl "com/alexvanyo/composelife/data/CellStateRepositoryImpl") = true := by
      rw [hB.isSubtypeOf_eq]; rfl
    have hGetIO : Jvm.stepInvokeInterfaceGeneric h ⟨2, [.ext (.dispatchers 0)], locs, jh, hp⟩
        "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" "getIO"
        "()Lkotlin/coroutines/CoroutineContext;" = .inl (some ⟨3, [.ext .coroutineContext], locs, jh, hp⟩) := by
      change h.stepInvokeInterface _ _ _ _ = _; rw [hB.stepInvokeInterface_eq]; rfl
    have hAutoInit : Jvm.stepInvokeSpecialGeneric h
        ⟨8, [.null, .heapRef scsAddr, .heapRef repoAddr, .heapRef fnAddr, .heapRef fnAddr, .ext .coroutineContext],
          locs, jh1, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" "<init>"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lcom/alexvanyo/composelife/data/model/SaveableCellState;Lkotlin/coroutines/Continuation;)V" =
        .inl (some ⟨9, [.heapRef fnAddr, .ext .coroutineContext], locs, jh2, hp⟩) := by
      change h.stepInvokeSpecial _ _ _ _ = _; rw [hSp]; rfl
    have hCastFn2 : Jvm.evalCheckCast h jh2 "kotlin/jvm/functions/Function2" (.heapRef fnAddr) =
        some (.heapRef fnAddr) := ps_evalCheckCast_heapRef hB hFn2
    have hCompatRepo : ∀ elemsX, Jvm.isArrayElemCompat h (jh3.set arrAddr (.objArray "java/lang/Object" elemsX))
        "java/lang/Object" (.heapRef repoAddr) = true := by
      intro elemsX
      have hg : (jh3.set arrAddr (.objArray "java/lang/Object" elemsX)).get? repoAddr =
          some (.instance clsCellStateRepositoryImpl psRepoFields) := by
        rw [Jvm.jvmHeap_get?_set_ne jh3 _ hRepoNeArr, Jvm.jvmHeap_get?_alloc_old jh2 _ (by omega),
          hJh2Eq, Jvm.jvmHeap_get?_set_ne jh1 _ hNeRepoFn, hJh1Eq, Jvm.jvmHeap_get?_alloc_old jh _ hRepoLt]
        exact hRepo.1
      simp [Jvm.isArrayElemCompat, hg]
    have hCompatScs : ∀ elemsX, Jvm.isArrayElemCompat h (jh3.set arrAddr (.objArray "java/lang/Object" elemsX))
        "java/lang/Object" (.heapRef scsAddr) = true := by
      intro elemsX
      rcases hScs with ⟨mdAddr, hS, _, _, _⟩
      have hg : (jh3.set arrAddr (.objArray "java/lang/Object" elemsX)).get? scsAddr =
          some (.instance clsSaveableCellState
            [("cellState", .ext (.cellStateVal csId)), ("cellStateMetadata", .heapRef mdAddr)]) := by
        rw [Jvm.jvmHeap_get?_set_ne jh3 _ hScsNeArr, Jvm.jvmHeap_get?_alloc_old jh2 _ (by omega),
          hJh2Eq, Jvm.jvmHeap_get?_set_ne jh1 _ hNeScsFn, hJh1Eq, Jvm.jvmHeap_get?_alloc_old jh _ hScsLt]
        exact hS
      simp [Jvm.isArrayElemCompat, hg]
    have hWrap : ∀ jhX, Jvm.stepInvokeStaticGeneric h
        ⟨33, [.ext (.continuation 0), .heapRef arrAddr, .i32 126, .str "CellStateRepositoryImpl.kt",
              .str "autosaveCellState-kClZ_lk", .str "com.alexvanyo.composelife.data.CellStateRepositoryImpl",
              .heapRef fnAddr, .ext .coroutineContext], locs, jhX, hp⟩
        "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation"
        "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" =
        .inl (some ⟨34, [.ext (.continuation 0), .heapRef fnAddr, .ext .coroutineContext], locs, jhX, hp⟩) :=
      fun _ => rfl
    apply Exists.intro
    change Jvm.runJvmResFast h (f0 + 34)
        CellStateRepositoryImpl_autosaveCellState_prog 0
        CellStateRepositoryImpl_autosaveCellState_prog ⟨0, [], locs, jh, hp⟩ = _
    conv => lhs; arg 5; rw [ps_autosave_outer_prog_def]
    rw [ps_step_aload, hL0, ps_step_getfield hRepo.1 hSubRepo rfl,
      Jvm.runJvmResFast_invokeinterface_step h hGetIO,
      ps_step_newClass hB,
      show (jh.allocFast (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" [])).2 = jh1 from rfl,
      ps_step_dup, ps_step_aload, hL0, ps_step_aload, hL1, ps_step_aconstNull,
      Jvm.runJvmResFast_invokespecial_step h hAutoInit, ps_step_checkcast hCastFn2,
      ps_step_ldcStr, ps_step_ldcStr, ps_step_ldcStr, ps_step_iconst, ps_step_iconst,
      Jvm.runJvmResFast_anewarray h (by decide),
      show UInt32.toNat 4 = 4 from rfl,
      show (jh2.alloc (.objArray "java/lang/Object" (Array.replicate 4 (Jvm.JvmVal.null : DataVal)))).2 = jh3 from rfl,
      ps_step_dup, ps_step_iconst, ps_step_ldcStr,
      ps_step_aastore_obj (idx := 0) hArr3 (by decide) (by decide) rfl,
      ps_step_dup, ps_step_iconst, ps_step_aload, hL0,
      ps_step_aastore_obj_set (idx := 1) hArr3 (by decide) (by simp only [Array.size_set, Array.size_replicate]; decide) (hCompatRepo _),
      ps_step_dup, ps_step_iconst, ps_step_ldcStr,
      ps_step_aastore_obj_set (idx := 2) hArr3 (by decide) (by simp only [Array.size_set, Array.size_replicate]; decide) rfl,
      ps_step_dup, ps_step_iconst, ps_step_aload, hL1,
      ps_step_aastore_obj_set (idx := 3) hArr3 (by decide) (by simp only [Array.size_set, Array.size_replicate]; decide) (hCompatScs _),
      ps_step_aload, hL2, Jvm.runJvmResFast_invokestatic_step h (hWrap _)]
  have hBaseRepo : PsBaseHookCompat (psRepoHooks wf rf af cf pf) :=
    { isZero?_eq := rfl, checkCast_eq := rfl, isSubtypeOf_eq := rfl, checkInstanceOf_eq := rfl,
      beqRefExt_eq := rfl, extDisjoint_eq := rfl, resolveStatic_eq := rfl, stepNewClass_eq := rfl,
      stepInvokeInterface_eq := rfl, stepInvokeDynamic_eq := rfl, formatConcatArgExt_eq := rfl }
  rcases hPre34 (psRepoHooks wf rf af cf pf) hBaseRepo (fun _ => rfl) with ⟨elemsFin, hRunPre⟩
  let jh4 := jh3.set arrAddr (.objArray "java/lang/Object" elemsFin)
  have hGetOld4 : ∀ k, k < jh.objects.size → jh4.get? k = jh.get? k := by
    intro k hk
    have hNeFn : k ≠ fnAddr := by omega
    have hNeArr : k ≠ arrAddr := by omega
    rw [Jvm.jvmHeap_get?_set_ne jh3 _ hNeArr, Jvm.jvmHeap_get?_alloc_old jh2 _ (by omega),
      hJh2Eq, Jvm.jvmHeap_get?_set_ne jh1 _ hNeFn, hJh1Eq, Jvm.jvmHeap_get?_alloc_old jh _ hk]
  have hRepo4 : PsRepoOnJvmHeap jh4 repoAddr := by
    have hSt1 : jh1.statics = [] := by rw [hJh1Eq]; exact hRepo.2
    have hSt2 : jh2.statics = [] := by
      rw [hJh2Eq]; generalize h1 : jh1 = j1 at hSt1 ⊢; rcases j1 with ⟨o1, s1⟩
      simp only [Jvm.JvmHeap.set]; split <;> exact hSt1
    have hSt3 : jh3.statics = [] := hSt2
    refine ⟨by rw [hGetOld4 repoAddr hRepoLt]; exact hRepo.1, ?_⟩
    change (jh3.set arrAddr _).statics = []
    generalize h3 : jh3 = j3 at hSt3 ⊢; rcases j3 with ⟨o, s⟩; simp only [Jvm.JvmHeap.set]; split <;> exact hSt3
  have hFn4 : jh4.get? fnAddr = some (.instance clsAutosave2
      [("this$0", .heapRef repoAddr), ("$saveableCellState", .heapRef scsAddr), ("label", .i32 0)]) := by
    rw [Jvm.jvmHeap_get?_set_ne jh3 _ hFnNeArr, Jvm.jvmHeap_get?_alloc_old jh2 _ (by omega)]; exact hFn2
  have hSz4 : jh4.objects.size = jh.objects.size + 2 := by
    have hSz3 : jh3.objects.size = jh2.objects.size + 1 := by rcases jh2 with ⟨o, s⟩; simp [jh3, Jvm.JvmHeap.alloc]
    rcases jh3 with ⟨o, s⟩; simp only [jh4, Jvm.JvmHeap.set]; split <;> simpa [hSz2] using hSz3
  have hScs4 : PsSaveableOnJvmHeap jh4 scsAddr csId idVal id? name? desc? gen wasAutosaved pcIdVal := by
    rcases hScs with ⟨mdAddr, hS, hM, hId, hIdBound⟩
    have hltM := Jvm.jvmHeap_get?_some_lt hM
    refine ⟨mdAddr,
      by rw [hGetOld4 scsAddr hScsLt]; exact hS,
      by rw [hGetOld4 mdAddr hltM]; exact hM, ?_, fun a ha => by have := hIdBound a ha; omega⟩
    cases idVal with
    | null => exact hId
    | heapRef a =>
      have hGetA' : jh4.objects.toList[a]? = jh.objects.toList[a]? := by
        simpa [Jvm.JvmHeap.get?] using hGetOld4 a (hIdBound a rfl)
      simpa [getOptBoxedId?, Jvm.JvmHeap.readField?, hGetA'] using hId
    | _ => simp [getOptBoxedId?] at hId
  have hInner := ps_autosave2_exec (wf := wf) (rf := rf) (af := af)
    hNeRepoFn hNeScsFn hRepo4 hScs4
    (fun mdAddr hS' => by
      rcases hScs with ⟨md0, hS0, hM0, _, _⟩
      rw [hGetOld4 scsAddr hScsLt] at hS'
      have hEq : mdAddr = md0 := by
        have := Option.some.inj (hS'.symm.trans hS0)
        simp at this; exact this
      subst hEq; have := Jvm.jvmHeap_get?_some_lt hM0; omega)
    (fun a ha => by rcases hScs with ⟨_, _, _, _, hB⟩; have := hB a ha; omega)
    hFn4 hWf.persistedPath hNoNl hLen hWfFuel hAfFuel
  rcases hInner with ⟨innerEnd, boxAddr, seqs', iters', hInnerRun, hBox, hInnerRepo, hInnerGetOld, hInnerSz, hInnerHp⟩
  obtain ⟨fEnd, hFuelEq⟩ : ∃ fEnd, outerFuel - 34 = fEnd + 2 := ⟨outerFuel - 36, by omega⟩
  have hPost34 :
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) (outerFuel - 34)
        CellStateRepositoryImpl_autosaveCellState_prog 34
        [.invokestatic "kotlinx/coroutines/BuildersKt" "withContext" "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
         .areturn]
        ⟨34, [.ext (.continuation 0), .heapRef fnAddr, .ext .coroutineContext],
          (initDataJvmState [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .ext (.continuation 0))] hp jh).locals,
          jh4, hp⟩ =
      some (.heapRef boxAddr,
        ⟨35, [.heapRef boxAddr],
          (initDataJvmState [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .ext (.continuation 0))] hp jh).locals,
          innerEnd.jvmHeap, innerEnd.heap⟩) := by
    rw [hFuelEq,
      Jvm.runJvmResFast_invokestatic_step (psRepoHooks wf rf af cf pf)
        (ps_repoStepInvokeStatic_withContext_autosave2 hFn4 hInnerRun),
      ps_step_areturn]
  refine ⟨⟨35, [.heapRef boxAddr],
      (initDataJvmState [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .ext (.continuation 0))] hp jh).locals,
      innerEnd.jvmHeap, innerEnd.heap⟩,
    boxAddr, seqs', iters', by rw [hRunPre, hPost34], hBox, hInnerRepo, ?_, by dsimp only; omega, hInnerHp⟩
  intro k hk
  have hNeFn : k ≠ fnAddr := by omega
  dsimp only
  rw [hInnerGetOld k (by omega) hNeFn, hGetOld4 k hk]

/-! ### Master Theorem 2b (`autosaveCellState_preserves_noDanglingFilePaths`) -/

private theorem ps_resolve_autosave_path (uid : Nat) :
    resolvePathStr psBasePath s!"AutosavedCellStates/uuid-{uid}.rle" =
    s!"/data/AutosavedCellStates/uuid-{uid}.rle" := by
  have hNe : (s!"AutosavedCellStates/uuid-{uid}.rle" == "") = false := by
    apply beq_false_of_ne; intro h0
    have hL := congrArg String.length h0
    have hGt : ("AutosavedCellStates/uuid-" ++ toString uid ++ ".rle").length ≥ 25 := by
      simp only [String.length_append]
      have hP : ("AutosavedCellStates/uuid-").length = 25 := by decide
      omega
    change ("AutosavedCellStates/uuid-" ++ toString uid ++ ".rle").length = 0 at hL; omega
  unfold resolvePathStr psBasePath
  simp only [hNe, Bool.false_eq_true, ↓reduceIte]
  change "/data" ++ "/" ++ ("AutosavedCellStates/uuid-" ++ toString uid ++ ".rle") =
    "/data/AutosavedCellStates/uuid-" ++ toString uid ++ ".rle"
  simp only [← String.append_assoc]; rfl

private theorem ps_autosave_fullPath_ne_dir (uid : Nat) :
    s!"/data/AutosavedCellStates/uuid-{uid}.rle" ≠ psAutosaveDir := by
  intro h
  have hLen := congrArg String.length h
  have h1 : ("/data/AutosavedCellStates/uuid-" ++ toString uid ++ ".rle").length ≥ 31 := by
    simp only [String.length_append]
    have hPfx : ("/data/AutosavedCellStates/uuid-").length = 31 := by decide
    omega
  have h2 : psAutosaveDir.length = 25 := by decide
  change ("/data/AutosavedCellStates/uuid-" ++ toString uid ++ ".rle").length = psAutosaveDir.length at hLen
  omega

private theorem ps_heapWellFormed_after_autosave_insert {hp : DataHeap} (hWf : PsHeapWellFormed hp)
    (hCidNoOverflow : hp.nextCellStateId.toNat + 1 < 2 ^ 64)
    (csId : Nat) (name? desc? : Option String) (gen : UInt64)
    (seqs' : List (Nat × List DataVal)) (iters' : List (Nat × List DataVal)) :
    let uid := hp.nextUuid
    let relPath := s!"AutosavedCellStates/uuid-{uid}.rle"
    let fullPath := s!"/data/AutosavedCellStates/uuid-{uid}.rle"
    let hpFile : DataHeap := { hp with
      nextUuid := uid + 1
      pathLinks := (fullPath, psBasePath, relPath) ::
        (relPath, "AutosavedCellStates", s!"uuid-{uid}.rle") :: hp.pathLinks
      createdDirs := psAutosaveDir :: hp.createdDirs
      files := { path := fullPath, lines := hp.getCellStateLines csId,
                 dir := psAutosaveDir, relPath := s!"uuid-{uid}.rle",
                 lastModMs? := some hp.clockNowMs } ::
        hp.files.filter (fun x => x.path != fullPath)
      nextSeqId := hp.nextSeqId + 1
      nextIterId := hp.nextIterId + 1 }
    let upserted := hpFile.upsertDbCellState none name? desc? (some "rle") none (some relPath) gen true none
    PsHeapWellFormed { upserted.2 with seqs := seqs', iters := iters' } := by
  dsimp only [DataHeap.upsertDbCellState]
  let uid := hp.nextUuid
  let relPath := s!"AutosavedCellStates/uuid-{uid}.rle"
  let fullPath := s!"/data/AutosavedCellStates/uuid-{uid}.rle"
  let savedId : UInt64 := hp.nextCellStateId
  let rid : Nat := hp.nextDbCellStateRef
  let newRow : DbCellStateRec := {
    id := savedId, name := name?, description := desc?, formatExtension := some "rle",
    serializedCellState := none, serializedCellStateFile := some relPath,
    generation := gen, wasAutosaved := true, patternCollectionId := none
  }
  let newFile : HeapFileRec := {
    path := fullPath, lines := hp.getCellStateLines csId,
    dir := psAutosaveDir, relPath := s!"uuid-{uid}.rle",
    lastModMs? := some hp.clockNowMs
  }
  have hFullNeDir : fullPath ≠ psAutosaveDir := ps_autosave_fullPath_ne_dir uid
  have hBaseNeAuto : ("AutosavedCellStates" == psBasePath) = false := by decide
  have hSubNodup : ((hp.files.filter (fun x => x.path != fullPath)).map (fun (x : HeapFileRec) => x.path)).Nodup :=
    hWf.filePathsUnique.sublist (List.filter_sublist.map (fun (x : HeapFileRec) => x.path))
  have hNotMemFilt : fullPath ∉ (hp.files.filter (fun x => x.path != fullPath)).map (fun (x : HeapFileRec) => x.path) := by
    intro hm
    rcases List.mem_map.mp hm with ⟨x, hx, hxPath⟩
    have hne := bne_iff_ne.mp (List.mem_filter.mp hx).2
    exact hne hxPath
  have hSuccLt : hp.nextCellStateId < hp.nextCellStateId + 1 := by
    rw [UInt64.lt_iff_toNat_lt]
    change hp.nextCellStateId.toNat < (hp.nextCellStateId.toNat + 1) % 2 ^ 64
    rw [Nat.mod_eq_of_lt hCidNoOverflow]
    omega
  refine {
    persistedPath := hWf.persistedPath
    dbKeysUnique := by
      dsimp only
      rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hWf.dbKeysUnique, by simp, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      rcases List.mem_map.mp ha with ⟨entry, hEntry, rfl⟩
      have hlt := hWf.dbKeysBound entry hEntry
      omega
    dbKeysBound := fun entry hMem => by
      dsimp only at hMem ⊢
      rcases List.mem_append.mp hMem with hOld | hNew
      · have := hWf.dbKeysBound entry hOld; omega
      · simp only [List.mem_singleton] at hNew; subst hNew; omega
    dbIdsUnique := by
      dsimp only
      rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hWf.dbIdsUnique, by simp, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      rcases List.mem_map.mp ha with ⟨entry, hEntry, rfl⟩
      have hlt := hWf.dbIdsBound entry hEntry
      rw [UInt64.lt_iff_toNat_lt] at hlt
      intro hEq
      have := congrArg UInt64.toNat hEq
      omega
    dbIdsBound := fun entry hMem => by
      dsimp only at hMem ⊢
      rcases List.mem_append.mp hMem with hOld | hNew
      · have hlt := hWf.dbIdsBound entry hOld
        rw [UInt64.lt_iff_toNat_lt] at hlt hSuccLt ⊢
        omega
      · simp only [List.mem_singleton] at hNew; subst hNew
        exact hSuccLt
    filePathsUnique := by
      dsimp only
      exact List.nodup_cons.mpr ⟨hNotMemFilt, hSubNodup⟩
    autosaveDirNotFile := fun f hf => by
      dsimp only at hf
      rcases List.mem_cons.mp hf with rfl | hfOld
      · exact hFullNeDir
      · exact hWf.autosaveDirNotFile f (List.mem_filter.mp hfOld).1
    pathLinksConsistent := fun f hf rp hfPath => by
      dsimp only at hf
      rcases List.mem_cons.mp hf with rfl | hfOld
      · have hRpEq : rp = relPath := by
          have h1 : resolvePathStr psBasePath rp = resolvePathStr psBasePath relPath := by
            rw [ps_resolve_autosave_path uid]
            exact hfPath.symm
          have hrelNe : (relPath == "") = false := by
            apply beq_false_of_ne; intro h0
            have hL := congrArg String.length h0
            have hGt : ("AutosavedCellStates/uuid-" ++ toString uid ++ ".rle").length ≥ 25 := by
              simp only [String.length_append]
              have hP : ("AutosavedCellStates/uuid-").length = 25 := by decide
              omega
            change ("AutosavedCellStates/uuid-" ++ toString uid ++ ".rle").length = 0 at hL; omega
          unfold resolvePathStr psBasePath at h1
          have hBaseNe : (("/data" == "" || "/data" == "/") = false) := by decide
          by_cases hrp : rp = ""
          · subst hrp
            simp only [hBaseNe, beq_self_eq_true, ↓reduceIte, hrelNe, Bool.false_eq_true] at h1
            have hLen := congrArg String.length h1
            have hGt : ("/data" ++ "/" ++ ("AutosavedCellStates/uuid-" ++ toString uid ++ ".rle")).length ≥ 31 := by
              simp only [String.length_append]
              have hPfx : ("AutosavedCellStates/uuid-").length = 25 := by decide
              have hD : ("/data").length = 5 := by decide
              have hS : ("/").length = 1 := by decide
              omega
            have h5 : ("/data").length = 5 := by decide
            change ("/data").length = ("/data" ++ "/" ++ ("AutosavedCellStates/uuid-" ++ toString uid ++ ".rle")).length at hLen
            omega
          · have hrpFalse : (rp == "") = false := beq_false_of_ne hrp
            simp only [hBaseNe, hrpFalse, hrelNe, Bool.false_eq_true, ↓reduceIte] at h1
            have hList := congrArg String.toList h1
            simp only [String.toList_append] at hList
            have hTail := List.append_cancel_left hList
            exact String.ext hTail
        subst hRpEq
        unfold DataHeap.relativeOf
        change (match ((fullPath, psBasePath, relPath) :: _).find?
            (fun t => t.1 == fullPath && t.2.1 == psBasePath) with
          | some (_, _, child) => child | none => _) = relPath
        rw [List.find?_cons]
        simp only [beq_self_eq_true, Bool.and_self]
      · rcases List.mem_filter.mp hfOld with ⟨hfOrig, hfNeFull⟩
        have hNeFull : (fullPath == f.path) = false := beq_false_of_ne (Ne.symm (bne_iff_ne.mp hfNeFull))
        have hNewNodup : ((newFile :: hp.files.filter (fun x => x.path != fullPath)).map
            (fun (x : HeapFileRec) => x.path)).Nodup :=
          List.nodup_cons.mpr ⟨hNotMemFilt, hSubNodup⟩
        have hRelEq :
            ({ hp with
              nextUuid := uid + 1
              pathLinks := (fullPath, psBasePath, relPath) ::
                (relPath, "AutosavedCellStates", s!"uuid-{uid}.rle") :: hp.pathLinks
              createdDirs := psAutosaveDir :: hp.createdDirs
              files := newFile :: hp.files.filter (fun x => x.path != fullPath)
              nextSeqId := hp.nextSeqId + 1, seqs := seqs'
              nextIterId := hp.nextIterId + 1, iters := iters'
              nextCellStateId := savedId + 1
              nextDbCellStateRef := rid + 1
              dbCellStates := hp.dbCellStates ++ [(rid, newRow)]
            }).relativeOf f.path psBasePath = hp.relativeOf f.path psBasePath := by
          unfold DataHeap.relativeOf DataHeap.findFile?
          dsimp only
          rw [ps_find?_of_mem_nodup hNewNodup (List.mem_cons_of_mem _ hfOld),
            ps_find?_of_mem_nodup hWf.filePathsUnique hfOrig]
          simp only [List.find?_cons, hNeFull, hBaseNeAuto, Bool.false_and, Bool.and_false]
        rw [hRelEq]
        exact hWf.pathLinksConsistent f hfOrig rp hfPath
    nonAutosavedOutsideAutosaveDir := fun entry hRow hAuto rp hCol => by
      dsimp only at hRow
      rcases List.mem_append.mp hRow with hOldRow | hNewRow
      · have hOldOut := hWf.nonAutosavedOutsideAutosaveDir entry hOldRow hAuto rp hCol
        refine ⟨hOldOut.1, fun f hf hfPath => ?_⟩
        dsimp only at hf
        rcases List.mem_cons.mp hf with rfl | hfOld
        · -- Genuine contradiction: `fullPath` has parent `psAutosaveDir`, whereas non-autosaved rows never do
          exfalso
          have hPar : parentPathStr (resolvePathStr psBasePath rp) = some psAutosaveDir := by
            rw [← hfPath]; exact ps_parentPathStr_autosave uid
          exact hOldOut.1 hPar
        · exact hOldOut.2 f (List.mem_filter.mp hfOld).1 hfPath
      · simp only [List.mem_singleton] at hNewRow; subst hNewRow
        cases hAuto
  }

private theorem ps_heapWellFormed_after_autosave_update {hp : DataHeap} (hWf : PsHeapWellFormed hp)
    (targetId : UInt64) (csId : Nat) (name? desc? : Option String) (gen : UInt64)
    (seqs' : List (Nat × List DataVal)) (iters' : List (Nat × List DataVal)) :
    let uid := hp.nextUuid
    let relPath := s!"AutosavedCellStates/uuid-{uid}.rle"
    let fullPath := s!"/data/AutosavedCellStates/uuid-{uid}.rle"
    let hpFile : DataHeap := { hp with
      nextUuid := uid + 1
      pathLinks := (fullPath, psBasePath, relPath) ::
        (relPath, "AutosavedCellStates", s!"uuid-{uid}.rle") :: hp.pathLinks
      createdDirs := psAutosaveDir :: hp.createdDirs
      files := { path := fullPath, lines := hp.getCellStateLines csId,
                 dir := psAutosaveDir, relPath := s!"uuid-{uid}.rle",
                 lastModMs? := some hp.clockNowMs } ::
        hp.files.filter (fun x => x.path != fullPath)
      nextSeqId := hp.nextSeqId + 1
      nextIterId := hp.nextIterId + 1 }
    let upserted := hpFile.upsertDbCellState (some targetId) name? desc? (some "rle") none (some relPath) gen true none
    PsHeapWellFormed { upserted.2 with seqs := seqs', iters := iters' } := by
  dsimp only [DataHeap.upsertDbCellState]
  let uid := hp.nextUuid
  let relPath := s!"AutosavedCellStates/uuid-{uid}.rle"
  let fullPath := s!"/data/AutosavedCellStates/uuid-{uid}.rle"
  let newRow : DbCellStateRec := {
    id := targetId, name := name?, description := desc?, formatExtension := some "rle",
    serializedCellState := none, serializedCellStateFile := some relPath,
    generation := gen, wasAutosaved := true, patternCollectionId := none
  }
  let updFn : Nat × DbCellStateRec → Nat × DbCellStateRec :=
    fun (rid, r) => if r.id == targetId then (rid, newRow) else (rid, r)
  let newFile : HeapFileRec := {
    path := fullPath, lines := hp.getCellStateLines csId,
    dir := psAutosaveDir, relPath := s!"uuid-{uid}.rle",
    lastModMs? := some hp.clockNowMs
  }
  have hFstEq : ∀ x, (updFn x).1 = x.1 := fun (_, r) => by simp only [updFn]; split <;> rfl
  have hIdEq : ∀ x, (updFn x).2.id = x.2.id := fun (_, r) => by
    simp only [updFn]; split
    · rename_i hEq; exact (eq_of_beq hEq).symm
    · rfl
  have hFullNeDir : fullPath ≠ psAutosaveDir := ps_autosave_fullPath_ne_dir uid
  have hBaseNeAuto : ("AutosavedCellStates" == psBasePath) = false := by decide
  have hSubNodup : ((hp.files.filter (fun x => x.path != fullPath)).map (fun (x : HeapFileRec) => x.path)).Nodup :=
    hWf.filePathsUnique.sublist (List.filter_sublist.map (fun (x : HeapFileRec) => x.path))
  have hNotMemFilt : fullPath ∉ (hp.files.filter (fun x => x.path != fullPath)).map (fun (x : HeapFileRec) => x.path) := by
    intro hm
    rcases List.mem_map.mp hm with ⟨x, hx, hxPath⟩
    have hne := bne_iff_ne.mp (List.mem_filter.mp hx).2
    exact hne hxPath
  refine {
    persistedPath := hWf.persistedPath
    dbKeysUnique := by
      dsimp only
      have hMap : (hp.dbCellStates.map updFn).map Prod.fst = hp.dbCellStates.map Prod.fst := by
        rw [List.map_map]; apply List.map_congr_left; intro x _; exact hFstEq x
      change ((hp.dbCellStates.map updFn).map Prod.fst).Nodup
      rw [hMap]; exact hWf.dbKeysUnique
    dbKeysBound := fun entry hMem => by
      dsimp only at hMem ⊢
      rcases List.mem_map.mp hMem with ⟨orig, hOrig, rfl⟩
      have hF : (updFn orig).1 = orig.1 := hFstEq orig
      change (updFn orig).1 < hp.nextDbCellStateRef
      rw [hF]; exact hWf.dbKeysBound orig hOrig
    dbIdsUnique := by
      dsimp only
      have hMap : (hp.dbCellStates.map updFn).map (fun p => p.2.id) = hp.dbCellStates.map (fun p => p.2.id) := by
        rw [List.map_map]; apply List.map_congr_left; intro x _; exact hIdEq x
      change ((hp.dbCellStates.map updFn).map (fun p => p.2.id)).Nodup
      rw [hMap]; exact hWf.dbIdsUnique
    dbIdsBound := fun entry hMem => by
      dsimp only at hMem ⊢
      rcases List.mem_map.mp hMem with ⟨orig, hOrig, rfl⟩
      have hI : (updFn orig).2.id = orig.2.id := hIdEq orig
      change (updFn orig).2.id < hp.nextCellStateId
      rw [hI]; exact hWf.dbIdsBound orig hOrig
    filePathsUnique := by
      dsimp only
      exact List.nodup_cons.mpr ⟨hNotMemFilt, hSubNodup⟩
    autosaveDirNotFile := fun f hf => by
      dsimp only at hf
      rcases List.mem_cons.mp hf with rfl | hfOld
      · exact hFullNeDir
      · exact hWf.autosaveDirNotFile f (List.mem_filter.mp hfOld).1
    pathLinksConsistent := fun f hf rp hfPath => by
      dsimp only at hf
      rcases List.mem_cons.mp hf with rfl | hfOld
      · have hRpEq : rp = relPath := by
          have h1 : resolvePathStr psBasePath rp = resolvePathStr psBasePath relPath := by
            rw [ps_resolve_autosave_path uid]; exact hfPath.symm
          have hrelNe : (relPath == "") = false := by
            apply beq_false_of_ne; intro h0
            have hL := congrArg String.length h0
            have hGt : ("AutosavedCellStates/uuid-" ++ toString uid ++ ".rle").length ≥ 25 := by
              simp only [String.length_append]
              have hP : ("AutosavedCellStates/uuid-").length = 25 := by decide
              omega
            change ("AutosavedCellStates/uuid-" ++ toString uid ++ ".rle").length = 0 at hL; omega
          unfold resolvePathStr psBasePath at h1
          have hBaseNe : (("/data" == "" || "/data" == "/") = false) := by decide
          by_cases hrp : rp = ""
          · subst hrp
            simp only [hBaseNe, beq_self_eq_true, ↓reduceIte, hrelNe, Bool.false_eq_true] at h1
            have hLen := congrArg String.length h1
            have hGt : ("/data" ++ "/" ++ ("AutosavedCellStates/uuid-" ++ toString uid ++ ".rle")).length ≥ 31 := by
              simp only [String.length_append]
              have hPfx : ("AutosavedCellStates/uuid-").length = 25 := by decide
              have hD : ("/data").length = 5 := by decide
              have hS : ("/").length = 1 := by decide
              omega
            have h5 : ("/data").length = 5 := by decide
            change ("/data").length = ("/data" ++ "/" ++ ("AutosavedCellStates/uuid-" ++ toString uid ++ ".rle")).length at hLen
            omega
          · have hrpFalse : (rp == "") = false := beq_false_of_ne hrp
            simp only [hBaseNe, hrpFalse, hrelNe, Bool.false_eq_true, ↓reduceIte] at h1
            have hList := congrArg String.toList h1
            simp only [String.toList_append] at hList
            exact String.ext (List.append_cancel_left hList)
        subst hRpEq
        unfold DataHeap.relativeOf
        change (match ((fullPath, psBasePath, relPath) :: _).find?
            (fun t => t.1 == fullPath && t.2.1 == psBasePath) with
          | some (_, _, child) => child | none => _) = relPath
        rw [List.find?_cons]
        simp only [beq_self_eq_true, Bool.and_self]
      · rcases List.mem_filter.mp hfOld with ⟨hfOrig, hfNeFull⟩
        have hNeFull : (fullPath == f.path) = false := beq_false_of_ne (Ne.symm (bne_iff_ne.mp hfNeFull))
        have hNewNodup : ((newFile :: hp.files.filter (fun x => x.path != fullPath)).map
            (fun (x : HeapFileRec) => x.path)).Nodup :=
          List.nodup_cons.mpr ⟨hNotMemFilt, hSubNodup⟩
        have hRelEq :
            ({ hp with
              nextUuid := uid + 1
              pathLinks := (fullPath, psBasePath, relPath) ::
                (relPath, "AutosavedCellStates", s!"uuid-{uid}.rle") :: hp.pathLinks
              createdDirs := psAutosaveDir :: hp.createdDirs
              files := newFile :: hp.files.filter (fun x => x.path != fullPath)
              nextSeqId := hp.nextSeqId + 1, seqs := seqs'
              nextIterId := hp.nextIterId + 1, iters := iters'
              dbCellStates := hp.dbCellStates.map updFn
            }).relativeOf f.path psBasePath = hp.relativeOf f.path psBasePath := by
          unfold DataHeap.relativeOf DataHeap.findFile?
          dsimp only
          rw [ps_find?_of_mem_nodup hNewNodup (List.mem_cons_of_mem _ hfOld),
            ps_find?_of_mem_nodup hWf.filePathsUnique hfOrig]
          simp only [List.find?_cons, hNeFull, hBaseNeAuto, Bool.false_and, Bool.and_false]
        change ({ hp with
              nextUuid := uid + 1
              pathLinks := (fullPath, psBasePath, relPath) ::
                (relPath, "AutosavedCellStates", s!"uuid-{uid}.rle") :: hp.pathLinks
              createdDirs := psAutosaveDir :: hp.createdDirs
              files := newFile :: hp.files.filter (fun x => x.path != fullPath)
              nextSeqId := hp.nextSeqId + 1, seqs := seqs'
              nextIterId := hp.nextIterId + 1, iters := iters'
              dbCellStates := hp.dbCellStates.map updFn
            }).relativeOf f.path psBasePath = rp
        rw [hRelEq]
        exact hWf.pathLinksConsistent f hfOrig rp hfPath
    nonAutosavedOutsideAutosaveDir := fun entry hRow hAuto rp hCol => by
      dsimp only at hRow
      rcases List.mem_map.mp hRow with ⟨orig, hOrig, hEq⟩
      rcases orig with ⟨origRid, origRow⟩
      dsimp only at hEq
      by_cases hMatch : origRow.id == targetId
      · simp only [hMatch, ↓reduceIte] at hEq
        subst hEq
        cases hAuto
      · simp only [hMatch, Bool.false_eq_true, ↓reduceIte] at hEq
        subst hEq
        have hOldOut := hWf.nonAutosavedOutsideAutosaveDir (origRid, origRow) hOrig hAuto rp hCol
        refine ⟨hOldOut.1, fun f hf hfPath => ?_⟩
        dsimp only at hf
        rcases List.mem_cons.mp hf with rfl | hfOld
        · exfalso
          have hPar : parentPathStr (resolvePathStr psBasePath rp) = some psAutosaveDir := by
            rw [← hfPath]; exact ps_parentPathStr_autosave uid
          exact hOldOut.1 hPar
        · exact hOldOut.2 f (List.mem_filter.mp hfOld).1 hfPath
  }

/-- **Master Theorem 2b (No Dangling File Paths After `autosaveCellState` — New Autosave `INSERT`)**:
Executing the real lifted JVM bytecode of `CellStateRepositoryImpl.autosaveCellState` with
`id = null` (`id? = none`, performing SQLite `INSERT INTO cellState`) on ANY well-formed
database+filesystem state satisfying `NoDanglingFilePaths hp` (and 64-bit PK non-overflow):
1. Preserves `NoDanglingFilePaths endSt.heap` (every previously retained DB row AND the newly
   inserted autosave row have their backing files present in `psExistingFiles endSt.heap`),
2. Preserves `PsHeapWellFormed endSt.heap` (including primary-key uniqueness/bound and genuine
   `nonAutosavedOutsideAutosaveDir`) and `PsRepoOnJvmHeap endSt.jvmHeap repoAddr`,
3. Writes the exact serialized lines `hp.getCellStateLines csId` to disk inside
   `dir := "/data/AutosavedCellStates"` (`relPath := s!"uuid-{uid}.rle"`), so the file is genuinely
   visible to `AsyncFileSystem.listOrNull("/data/AutosavedCellStates")`,
4. Makes the newly inserted row (with strictly greatest `id = hp.nextCellStateId`) the SQLite
   `ORDER BY id DESC LIMIT 1` result `psMostRecentAutosaved endSt.heap`, and
5. Preserves all pattern-collection database rows (`psPatternCollectionRows endSt.heap = psPatternCollectionRows hp`). -/
theorem autosaveCellState_preserves_noDanglingFilePaths
    {wf rf af cf pf outerFuel repoAddr scsAddr csId : Nat}
    {pcIdVal : DataVal}
    {name? desc? : Option String} {gen : UInt64} {wasAutosaved : Bool}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hScs : PsSaveableOnJvmHeap jh scsAddr csId .null none name? desc? gen wasAutosaved pcIdVal)
    (hWf : PsHeapWellFormed hp)
    (hNoDang : NoDanglingFilePaths hp)
    (hCidNoOverflow : hp.nextCellStateId.toNat + 1 < 2 ^ 64)
    (hNoNl : ∀ s ∈ hp.getCellStateLines csId, s ≠ "\n")
    (hLen : (hp.getCellStateLines csId).length < 2 ^ 31)
    (hWfFuel : psWriteInnerFuel (hp.getCellStateLines csId).length ≤ wf)
    (hAfFuel : 92 ≤ af)
    (hOuterFuel : 37 ≤ outerFuel) :
    let uid := hp.nextUuid
    let relPath := s!"AutosavedCellStates/uuid-{uid}.rle"
    let fullPath := s!"/data/AutosavedCellStates/uuid-{uid}.rle"
    let savedId : UInt64 := hp.nextCellStateId
    ∃ endSt boxAddr,
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) outerFuel
        CellStateRepositoryImpl_autosaveCellState_prog 0
        CellStateRepositoryImpl_autosaveCellState_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .ext (.continuation 0))] hp jh) =
        some (.heapRef boxAddr, endSt) ∧
      endSt.jvmHeap.get? boxAddr = some (.instance clsCellStateId [("value", .i64 savedId)]) ∧
      PsRepoOnJvmHeap endSt.jvmHeap repoAddr ∧
      PsHeapWellFormed endSt.heap ∧
      NoDanglingFilePaths endSt.heap ∧
      psPatternCollectionRows endSt.heap = psPatternCollectionRows hp ∧
      endSt.heap.findFile? fullPath =
        some { path := fullPath, lines := hp.getCellStateLines csId,
               dir := psAutosaveDir, relPath := s!"uuid-{uid}.rle",
               lastModMs? := some hp.clockNowMs } ∧
      psMostRecentAutosaved endSt.heap = some (hp.nextDbCellStateRef, {
        id := savedId, name := name?, description := desc?, formatExtension := some "rle",
        serializedCellState := none, serializedCellStateFile := some relPath,
        generation := gen, wasAutosaved := true, patternCollectionId := none }) := by
  dsimp only
  rcases ps_autosaveCellState_exec (wf := wf) (rf := rf) (af := af) (cf := cf) (pf := pf)
      (outerFuel := outerFuel) hRepo hScs hWf hNoNl hLen hWfFuel hAfFuel hOuterFuel with
    ⟨endSt, boxAddr, seqs', iters', hRun, hBox, hRepo', _, _, hHp⟩
  let uid := hp.nextUuid
  let relPath := s!"AutosavedCellStates/uuid-{uid}.rle"
  let fullPath := s!"/data/AutosavedCellStates/uuid-{uid}.rle"
  have hWf' : PsHeapWellFormed endSt.heap := by
    rw [hHp]
    exact ps_heapWellFormed_after_autosave_insert hWf hCidNoOverflow csId name? desc? gen seqs' iters'
  refine ⟨endSt, boxAddr, hRun, hBox, hRepo', hWf', ?_, ?_, ?_, ?_⟩
  · -- NoDanglingFilePaths endSt.heap
    intro entry hRow rp hCol
    rw [hHp] at hRow ⊢
    dsimp only [DataHeap.upsertDbCellState] at hRow ⊢
    rcases List.mem_append.mp hRow with hOldRow | hNewRow
    · have hEx := hNoDang entry hOldRow rp hCol
      rcases List.mem_map.mp hEx with ⟨f, hfMem, hfPath⟩
      by_cases hEqFull : f.path = fullPath
      · rw [← hfPath, hEqFull]
        exact List.mem_map.mpr ⟨_, List.mem_cons_self .., rfl⟩
      · exact List.mem_map.mpr ⟨f, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hfMem, bne_iff_ne.mpr hEqFull⟩), hfPath⟩
    · simp only [List.mem_singleton] at hNewRow; subst hNewRow
      dsimp only at hCol
      have hRpEq : rp = relPath := Option.some.inj hCol.symm
      subst hRpEq
      have hRes : resolvePathStr psBasePath relPath = fullPath := ps_resolve_autosave_path uid
      rw [hRes]
      exact List.mem_map.mpr ⟨_, List.mem_cons_self .., rfl⟩
  · -- psPatternCollectionRows unchanged
    rw [hHp]; simp [psPatternCollectionRows, DataHeap.upsertDbCellState, List.filter_append]
  · -- New file on disk in `psAutosaveDir` with exact lines
    rw [hHp]; simp [DataHeap.findFile?, DataHeap.upsertDbCellState]
  · -- Newly inserted row has strictly greatest `id = hp.nextCellStateId` → `psMostRecentAutosaved`
    rw [hHp]
    unfold psMostRecentAutosaved DataHeap.mostRecentAutosaved?
    dsimp only [DataHeap.upsertDbCellState]
    rw [List.filter_append]
    simp only [List.filter_cons, ↓reduceIte, List.filter_nil]
    apply ps_maxByCellStateId?_append_gt
    intro z hz
    exact hWf.dbIdsBound z (List.mem_filter.mp hz).1

/-- **Master Theorem 2c (`autosaveCellState` — In-Place `UPDATE` of an Existing Autosave Row)**:
Executing the real lifted JVM bytecode of `CellStateRepositoryImpl.autosaveCellState` with
`id = some targetId` (SQLite `UPDATE cellState SET ... WHERE id = :id`) where `targetId` belongs
to an existing autosaved non-pattern-collection row:
1. Updates ONLY the row with `id = targetId` in-place (preserving `nextCellStateId` and
   `nextDbCellStateRef`),
2. Preserves `PsHeapWellFormed endSt.heap` and `NoDanglingFilePaths endSt.heap`,
3. Preserves ALL pattern-collection rows (`psPatternCollectionRows endSt.heap = psPatternCollectionRows hp`),
4. Writes the new RLE file into `dir := "/data/AutosavedCellStates"`, and
5. Accurately reflects SQLite `ORDER BY id DESC LIMIT 1`: `psMostRecentAutosaved endSt.heap` is
   the max-id autosaved row (updated in-place if `targetId` was the max-id autosaved row, or
   unchanged if a strictly higher-id autosaved row exists!). -/
theorem autosaveCellState_update_existing_preserves_invariants
    {wf rf af cf pf outerFuel repoAddr scsAddr csId targetRid : Nat}
    {idVal pcIdVal : DataVal} {targetId : UInt64} {oldRow : DbCellStateRec}
    {name? desc? : Option String} {gen : UInt64} {wasAutosaved : Bool}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hScs : PsSaveableOnJvmHeap jh scsAddr csId idVal (some targetId) name? desc? gen wasAutosaved pcIdVal)
    (hWf : PsHeapWellFormed hp)
    (hNoDang : NoDanglingFilePaths hp)
    (hTargetMem : (targetRid, oldRow) ∈ hp.dbCellStates)
    (hTargetId : oldRow.id = targetId)
    (hTargetAuto : oldRow.wasAutosaved = true)
    (hTargetNotPc : oldRow.patternCollectionId = none)
    (hNoNl : ∀ s ∈ hp.getCellStateLines csId, s ≠ "\n")
    (hLen : (hp.getCellStateLines csId).length < 2 ^ 31)
    (hWfFuel : psWriteInnerFuel (hp.getCellStateLines csId).length ≤ wf)
    (hAfFuel : 92 ≤ af)
    (hOuterFuel : 37 ≤ outerFuel) :
    let uid := hp.nextUuid
    let relPath := s!"AutosavedCellStates/uuid-{uid}.rle"
    let fullPath := s!"/data/AutosavedCellStates/uuid-{uid}.rle"
    let updatedRow : DbCellStateRec := {
      id := targetId, name := name?, description := desc?, formatExtension := some "rle",
      serializedCellState := none, serializedCellStateFile := some relPath,
      generation := gen, wasAutosaved := true, patternCollectionId := none
    }
    ∃ endSt boxAddr,
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) outerFuel
        CellStateRepositoryImpl_autosaveCellState_prog 0
        CellStateRepositoryImpl_autosaveCellState_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .ext (.continuation 0))] hp jh) =
        some (.heapRef boxAddr, endSt) ∧
      endSt.jvmHeap.get? boxAddr = some (.instance clsCellStateId [("value", .i64 targetId)]) ∧
      PsRepoOnJvmHeap endSt.jvmHeap repoAddr ∧
      PsHeapWellFormed endSt.heap ∧
      NoDanglingFilePaths endSt.heap ∧
      psPatternCollectionRows endSt.heap = psPatternCollectionRows hp ∧
      endSt.heap.findFile? fullPath =
        some { path := fullPath, lines := hp.getCellStateLines csId,
               dir := psAutosaveDir, relPath := s!"uuid-{uid}.rle",
               lastModMs? := some hp.clockNowMs } ∧
      (targetRid, updatedRow) ∈ endSt.heap.dbCellStates ∧
      psMostRecentAutosaved endSt.heap =
        (psMostRecentAutosaved hp).map (fun (r, row) => if row.id == targetId then (r, updatedRow) else (r, row)) := by
  dsimp only
  rcases ps_autosaveCellState_exec (wf := wf) (rf := rf) (af := af) (cf := cf) (pf := pf)
      (outerFuel := outerFuel) hRepo hScs hWf hNoNl hLen hWfFuel hAfFuel hOuterFuel with
    ⟨endSt, boxAddr, seqs', iters', hRun, hBox, hRepo', _, _, hHp⟩
  let uid := hp.nextUuid
  let relPath := s!"AutosavedCellStates/uuid-{uid}.rle"
  let fullPath := s!"/data/AutosavedCellStates/uuid-{uid}.rle"
  let updatedRow : DbCellStateRec := {
    id := targetId, name := name?, description := desc?, formatExtension := some "rle",
    serializedCellState := none, serializedCellStateFile := some relPath,
    generation := gen, wasAutosaved := true, patternCollectionId := none
  }
  let updFn : Nat × DbCellStateRec → Nat × DbCellStateRec :=
    fun (rid, r) => if r.id == targetId then (rid, updatedRow) else (rid, r)
  have hWf' : PsHeapWellFormed endSt.heap := by
    rw [hHp]
    exact ps_heapWellFormed_after_autosave_update hWf targetId csId name? desc? gen seqs' iters'
  -- Primary-key uniqueness implies ONLY `(targetRid, oldRow)` matches `r.id == targetId`
  have hUniqueTarget : ∀ entry ∈ hp.dbCellStates, entry.2.id = targetId → entry = (targetRid, oldRow) := by
    intro entry hEntry hIdEq
    have hNodup := hWf.dbIdsUnique
    have hTM := hTargetMem
    generalize hp.dbCellStates = db at hEntry hNodup hTM
    induction db with
    | nil => cases hEntry
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hNodup
      rcases List.mem_cons.mp hEntry with rfl | hETl
      · rcases List.mem_cons.mp hTM with hEq | hTTl
        · exact hEq.symm
        · exfalso; apply hNodup.1; rw [hIdEq, ← hTargetId]
          exact List.mem_map.mpr ⟨(targetRid, oldRow), hTTl, rfl⟩
      · rcases List.mem_cons.mp hTM with rfl | hTTl
        · exfalso; apply hNodup.1; rw [hTargetId, ← hIdEq]
          exact List.mem_map.mpr ⟨entry, hETl, rfl⟩
        · exact ih hETl hNodup.2 hTTl
  refine ⟨endSt, boxAddr, hRun, hBox, hRepo', hWf', ?_, ?_, ?_, ?_, ?_⟩
  · -- NoDanglingFilePaths endSt.heap
    intro entry hRow rp hCol
    rw [hHp] at hRow ⊢
    dsimp only [DataHeap.upsertDbCellState] at hRow ⊢
    rcases List.mem_map.mp hRow with ⟨⟨origRid, origRow⟩, hOrig, hEq⟩
    dsimp only at hEq
    by_cases hMatch : origRow.id == targetId
    · simp only [hMatch, ↓reduceIte] at hEq
      subst hEq
      dsimp only at hCol
      have hRpEq : rp = relPath := Option.some.inj hCol.symm
      subst hRpEq
      rw [ps_resolve_autosave_path uid]
      exact List.mem_map.mpr ⟨_, List.mem_cons_self .., rfl⟩
    · simp only [hMatch, Bool.false_eq_true, ↓reduceIte] at hEq
      subst hEq
      have hEx := hNoDang (origRid, origRow) hOrig rp hCol
      rcases List.mem_map.mp hEx with ⟨f, hfMem, hfPath⟩
      by_cases hEqFull : f.path = fullPath
      · rw [← hfPath, hEqFull]
        exact List.mem_map.mpr ⟨_, List.mem_cons_self .., rfl⟩
      · exact List.mem_map.mpr ⟨f, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hfMem, bne_iff_ne.mpr hEqFull⟩), hfPath⟩
  · -- psPatternCollectionRows unchanged (targetId is NOT a pattern-collection row)
    rw [hHp]
    unfold psPatternCollectionRows
    dsimp only [DataHeap.upsertDbCellState]
    have hAux : ∀ (db : List (Nat × DbCellStateRec)),
        (∀ e ∈ db, e.2.id = targetId → e.2.patternCollectionId = none) →
        (db.map updFn).filter (fun p => p.2.patternCollectionId.isSome) =
        db.filter (fun p => p.2.patternCollectionId.isSome) := by
      intro db hNone
      induction db with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨rid, r⟩
        rw [List.map_cons, List.filter_cons, List.filter_cons]
        have hTl := ih (fun e he => hNone e (List.mem_cons_of_mem _ he))
        by_cases hMatch : (r.id == targetId) = true
        · have hUpd : updFn (rid, r) = (rid, updatedRow) := by
            dsimp only [updFn]; rw [hMatch]; rfl
          have hPcNone := hNone (rid, r) (List.mem_cons_self ..) (eq_of_beq hMatch)
          rw [hUpd, hPcNone]
          simp only [updatedRow, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          exact hTl
        · have hMatchF : (r.id == targetId) = false := Bool.eq_false_iff.mpr hMatch
          have hUpd : updFn (rid, r) = (rid, r) := by
            dsimp only [updFn]; rw [hMatchF]; rfl
          rw [hUpd, hTl]
    exact hAux hp.dbCellStates (fun e he hId => by
      have hEq := hUniqueTarget e he hId
      rw [hEq]; exact hTargetNotPc)
  · -- New file on disk in `psAutosaveDir`
    rw [hHp]; simp [DataHeap.findFile?, DataHeap.upsertDbCellState]
  · -- `(targetRid, updatedRow) ∈ endSt.heap.dbCellStates`
    rw [hHp]; dsimp only [DataHeap.upsertDbCellState]
    exact List.mem_map.mpr ⟨(targetRid, oldRow), hTargetMem, by simp [hTargetId]⟩
  · -- Exact SQLite `ORDER BY id DESC LIMIT 1` postcondition
    rw [hHp]
    unfold psMostRecentAutosaved DataHeap.mostRecentAutosaved?
    dsimp only [DataHeap.upsertDbCellState]
    have hFilterMap :
        (hp.dbCellStates.map updFn).filter (fun p => p.2.wasAutosaved) =
        (hp.dbCellStates.filter (fun p => p.2.wasAutosaved)).map updFn := by
      have hAux : ∀ (db : List (Nat × DbCellStateRec)),
          (∀ e ∈ db, e.2.id = targetId → e.2.wasAutosaved = true) →
          (db.map updFn).filter (fun p => p.2.wasAutosaved) =
          (db.filter (fun p => p.2.wasAutosaved)).map updFn := by
        intro db hAuto
        induction db with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨rid, r⟩
          rw [List.map_cons, List.filter_cons, List.filter_cons]
          have hTl := ih (fun e he => hAuto e (List.mem_cons_of_mem _ he))
          by_cases hMatch : (r.id == targetId) = true
          · have hUpd : updFn (rid, r) = (rid, updatedRow) := by
              dsimp only [updFn]; rw [hMatch]; rfl
            have hA := hAuto (rid, r) (List.mem_cons_self ..) (eq_of_beq hMatch)
            rw [hUpd, hA]
            simp only [updatedRow, ↓reduceIte, List.map_cons, hUpd, hTl]
          · have hMatchF : (r.id == targetId) = false := Bool.eq_false_iff.mpr hMatch
            have hUpd : updFn (rid, r) = (rid, r) := by
              dsimp only [updFn]; rw [hMatchF]; rfl
            rw [hUpd]
            cases r.wasAutosaved with
            | true => simp only [↓reduceIte, List.map_cons, hUpd, hTl]
            | false => simp only [Bool.false_eq_true, ↓reduceIte, hTl]
      exact hAux hp.dbCellStates (fun e he hId => by
        have hEq := hUniqueTarget e he hId
        rw [hEq]; exact hTargetAuto)
    change maxByCellStateId? ((hp.dbCellStates.map updFn).filter (fun p => p.2.wasAutosaved)) = _
    rw [hFilterMap]
    exact ps_maxByCellStateId?_map_preserves_id updFn
      (fun (_, r) => by
        dsimp only [updFn]
        split
        · rename_i h; exact (eq_of_beq h).symm
        · rfl)
      (hp.dbCellStates.filter (fun p => p.2.wasAutosaved))

/-- **Boundary / Negative Theorem (Why `patternCollectionId = none` Is Required on `UPDATE`)**:
Because `CellStateRepositoryImpl.saveSaveableCellState` hardcodes `wasAutosaved = true` and
`patternCollectionId = null`, calling `autosaveCellState` with `id = some pcRowId` where
`(pcRid, pcRow)` is an existing pattern-collection row (`pcRow.patternCollectionId = some pcId`)
executes SQLite `UPDATE cellState SET ..., wasAutosaved = 1, patternCollectionId = NULL WHERE id = :id`,
overwriting that pattern-collection row and removing it from `psPatternCollectionRows`!
This formally proves why `autosaveCellState_update_existing_preserves_invariants` MUST rule out
pattern-collection IDs in its precondition. -/
theorem autosaveCellState_update_patternCollectionId_overwrites_row
    {wf rf af cf pf outerFuel repoAddr scsAddr csId pcRid : Nat}
    {idVal pcIdVal : DataVal} {pcRowId pcId : UInt64} {pcRow : DbCellStateRec}
    {name? desc? : Option String} {gen : UInt64} {wasAutosaved : Bool}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hScs : PsSaveableOnJvmHeap jh scsAddr csId idVal (some pcRowId) name? desc? gen wasAutosaved pcIdVal)
    (hWf : PsHeapWellFormed hp)
    (hPcMem : (pcRid, pcRow) ∈ hp.dbCellStates)
    (hPcRowId : pcRow.id = pcRowId)
    (hPcSome : pcRow.patternCollectionId = some pcId)
    (hNoNl : ∀ s ∈ hp.getCellStateLines csId, s ≠ "\n")
    (hLen : (hp.getCellStateLines csId).length < 2 ^ 31)
    (hWfFuel : psWriteInnerFuel (hp.getCellStateLines csId).length ≤ wf)
    (hAfFuel : 92 ≤ af)
    (hOuterFuel : 37 ≤ outerFuel) :
    ∃ endSt boxAddr,
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) outerFuel
        CellStateRepositoryImpl_autosaveCellState_prog 0
        CellStateRepositoryImpl_autosaveCellState_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .ext (.continuation 0))] hp jh) =
        some (.heapRef boxAddr, endSt) ∧
      (pcRid, pcRow) ∈ psPatternCollectionRows hp ∧
      (pcRid, pcRow) ∉ psPatternCollectionRows endSt.heap ∧
      psPatternCollectionRows endSt.heap ≠ psPatternCollectionRows hp := by
  rcases ps_autosaveCellState_exec (wf := wf) (rf := rf) (af := af) (cf := cf) (pf := pf)
      (outerFuel := outerFuel) hRepo hScs hWf hNoNl hLen hWfFuel hAfFuel hOuterFuel with
    ⟨endSt, boxAddr, _, _, hRun, _, _, _, _, hHp⟩
  have hInBefore : (pcRid, pcRow) ∈ psPatternCollectionRows hp :=
    List.mem_filter.mpr ⟨hPcMem, by simp [hPcSome]⟩
  have hNotInAfter : (pcRid, pcRow) ∉ psPatternCollectionRows endSt.heap := by
    intro hIn
    rw [hHp] at hIn
    have hInDb := (List.mem_filter.mp hIn).1
    dsimp only [DataHeap.upsertDbCellState] at hInDb
    rcases List.mem_map.mp hInDb with ⟨⟨origRid, origRow⟩, _, hEq⟩
    dsimp only at hEq
    by_cases hMatch : origRow.id == pcRowId
    · simp only [hMatch, ↓reduceIte] at hEq
      have hRowEq := (Prod.mk.inj hEq).2
      have hPcEq := congrArg DbCellStateRec.patternCollectionId hRowEq
      dsimp only at hPcEq
      rw [hPcSome] at hPcEq
      cases hPcEq
    · simp only [hMatch, Bool.false_eq_true, ↓reduceIte] at hEq
      have hRowEq := (Prod.mk.inj hEq).2
      subst hRowEq
      exact hMatch (beq_iff_eq.mpr hPcRowId)
  refine ⟨endSt, boxAddr, hRun, hInBefore, hNotInAfter, fun hEq => hNotInAfter (hEq ▸ hInBefore)⟩

/-- **Boundary Theorem (SQLite `UPDATE ... WHERE id = :id` on a Non-Existent ID Touches 0 Rows)**:
Executing the real lifted JVM bytecode of `CellStateRepositoryImpl.autosaveCellState` with
`id = some ghostId` absent from `hp.dbCellStates` touches **0 database rows**
(`endSt.heap.dbCellStates = hp.dbCellStates`), matching real SQLite `UPDATE` semantics rather than
silently appending a duplicate row. -/
theorem autosaveCellState_update_missing_id_touches_zero_rows
    {wf rf af cf pf outerFuel repoAddr scsAddr csId : Nat}
    {idVal pcIdVal : DataVal} {ghostId : UInt64}
    {name? desc? : Option String} {gen : UInt64} {wasAutosaved : Bool}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hScs : PsSaveableOnJvmHeap jh scsAddr csId idVal (some ghostId) name? desc? gen wasAutosaved pcIdVal)
    (hWf : PsHeapWellFormed hp)
    (hMissing : ∀ entry ∈ hp.dbCellStates, entry.2.id ≠ ghostId)
    (hNoNl : ∀ s ∈ hp.getCellStateLines csId, s ≠ "\n")
    (hLen : (hp.getCellStateLines csId).length < 2 ^ 31)
    (hWfFuel : psWriteInnerFuel (hp.getCellStateLines csId).length ≤ wf)
    (hAfFuel : 92 ≤ af)
    (hOuterFuel : 37 ≤ outerFuel) :
    ∃ endSt boxAddr,
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) outerFuel
        CellStateRepositoryImpl_autosaveCellState_prog 0
        CellStateRepositoryImpl_autosaveCellState_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .ext (.continuation 0))] hp jh) =
        some (.heapRef boxAddr, endSt) ∧
      endSt.jvmHeap.get? boxAddr = some (.instance clsCellStateId [("value", .i64 ghostId)]) ∧
      endSt.heap.dbCellStates = hp.dbCellStates ∧
      psMostRecentAutosaved endSt.heap = psMostRecentAutosaved hp := by
  rcases ps_autosaveCellState_exec (wf := wf) (rf := rf) (af := af) (cf := cf) (pf := pf)
      (outerFuel := outerFuel) hRepo hScs hWf hNoNl hLen hWfFuel hAfFuel hOuterFuel with
    ⟨endSt, boxAddr, _, _, hRun, hBox, _, _, _, hHp⟩
  have hDbEq : endSt.heap.dbCellStates = hp.dbCellStates := by
    rw [hHp]; dsimp only [DataHeap.upsertDbCellState]
    have hAux : ∀ (db : List (Nat × DbCellStateRec)),
        (∀ e ∈ db, e.2.id ≠ ghostId) →
        db.map (fun (rid, r) => if r.id == ghostId then (rid, {
          id := ghostId, name := name?, description := desc?, formatExtension := some "rle",
          serializedCellState := none, serializedCellStateFile := some s!"AutosavedCellStates/uuid-{hp.nextUuid}.rle",
          generation := gen, wasAutosaved := true, patternCollectionId := none
        }) else (rid, r)) = db := by
      intro db hMiss
      induction db with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨rid, r⟩
        have hNe : (r.id == ghostId) = false := beq_false_of_ne (hMiss (rid, r) (List.mem_cons_self ..))
        simp only [List.map_cons, hNe, Bool.false_eq_true, ↓reduceIte]
        congr 1
        exact ih (fun e he => hMiss e (List.mem_cons_of_mem _ he))
    exact hAux hp.dbCellStates hMissing
  exact ⟨endSt, boxAddr, hRun, hBox, hDbEq, by simp [psMostRecentAutosaved, DataHeap.mostRecentAutosaved?, hDbEq]⟩

/-! ### Section C: Universal `getAutosavedCellState` & End-to-End Multi-Autosave → Prune → Restore Safety -/

private theorem ps_readFile2_drop0 :
    CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog =
    .invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;" ::
    .astore 12 :: .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" "label" "I" ::
    .tableswitch 0 [5, 22, 70] 155 ::
    CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog.drop 5 := by
  jvm_rfl

private theorem ps_readFile2_drop5 :
    CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog.drop 5 =
    .aload 1 :: .invokestatic "kotlin/ResultKt" "throwOnFailure" "(Ljava/lang/Object;)V" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" "$fileSystem" "Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" "$file" "Lokio/Path;" ::
    .aload 0 :: .checkcast "kotlin/coroutines/Continuation" ::
    .aload 0 :: .iconst 1 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" "label" "I" ::
    .invokeinterface "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "source" "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .dup :: .aload 12 :: .if_acmpne 25 :: .aload 12 :: .areturn ::
    CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog.drop 22 := by
  jvm_rfl

private theorem ps_readFile2_drop25 :
    CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog.drop 25 =
    .checkcast "okio/Source" ::
    .invokestatic "okio/Okio" "buffer" "(Lokio/Source;)Lokio/BufferedSource;" ::
    .checkcast "java/io/Closeable" :: .astore 2 :: .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" "$serializer" "Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;" ::
    .astore 3 :: .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" "$format" "Lcom/alexvanyo/composelife/model/CellStateFormat;" ::
    .astore 4 :: .iconst 0 :: .istore 5 :: .aconstNull :: .astore 6 :: .nop ::
    .aload 2 :: .checkcast "okio/BufferedSource" :: .astore 7 :: .iconst 0 :: .istore 8 ::
    .aload 3 :: .aload 4 ::
    .newClass "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2$1$1" ::
    .dup :: .aload 7 ::
    .invokespecial "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2$1$1" "<init>" "(Ljava/lang/Object;)V" ::
    .checkcast "kotlin/jvm/functions/Function0" ::
    .invokestatic "kotlin/sequences/SequencesKt" "generateSequence" "(Lkotlin/jvm/functions/Function0;)Lkotlin/sequences/Sequence;" ::
    .aload 0 :: .aload 0 :: .aload 2 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" "L$0" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 7 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" "L$1" "Ljava/lang/Object;" ::
    .aload 0 :: .iconst 2 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" "label" "I" ::
    .invokevirtual "com/alexvanyo/composelife/model/FlexibleCellStateSerializer" "deserializeToCellState" "(Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/sequences/Sequence;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .dup :: .aload 12 :: .if_acmpne 88 :: .aload 12 :: .areturn ::
    CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog.drop 70 := by
  jvm_rfl

private theorem ps_readFile2_drop88 :
    CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog.drop 88 =
    .checkcast "com/alexvanyo/composelife/model/DeserializationResult" :: .nop ::
    .astore 7 :: .nop :: .aload 2 :: .dup :: .ifnull 97 ::
    .invokeinterface "java/io/Closeable" "close" "()V" :: .goto 102 ::
    CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog.drop 97 := by
  jvm_rfl

private theorem ps_readFile2_drop102 :
    CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog.drop 102 =
    .goto 146 ::
    CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog.drop 103 := by
  jvm_rfl

private theorem ps_readFile2_drop146 :
    CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog.drop 146 =
    .aload 7 :: .astore 11 :: .aload 6 :: .dup :: .ifnull 152 :: .athrow :: .pop ::
    .aload 11 :: .areturn ::
    CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog.drop 155 := by
  jvm_rfl

private theorem ps_readFile2_drop152 :
    CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog.drop 152 =
    .pop :: .aload 11 :: .areturn ::
    CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog.drop 155 := by
  jvm_rfl

private theorem ps_readFile2_exec (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h)
    {fnAddr fuel : Nat} {path fmtExt : String} {fileRec : HeapFileRec}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hSt : jh.statics = [])
    (hFn : jh.get? fnAddr = some (.instance clsReadFile2
      [("$fileSystem", .ext (.fileSystem 0)), ("$file", .ext (.okioPath path)),
       ("$serializer", .ext (.flexibleSerializer 0)), ("$format", .ext (.cellStateFormat fmtExt)),
       ("label", .i32 0)]))
    (hFile : hp.findFile? path = some fileRec)
    (hNoFail : hp.deserFails = false)
    (hFuel : 85 ≤ fuel) :
    let csId := hp.findCellStateByLines fileRec.lines
    ∃ endSt srcLines' seqs',
      Jvm.runJvmResFast h fuel
        CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog 0
        CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh) =
        some (.ext (.deserSuccess csId), endSt) ∧
      endSt.jvmHeap.statics = [] ∧
      (∀ k, k < jh.objects.size → k ≠ fnAddr → endSt.jvmHeap.get? k = jh.get? k) ∧
      jh.objects.size ≤ endSt.jvmHeap.objects.size ∧
      endSt.heap = { hp with
        nextSourceId := hp.nextSourceId + 1, sourceReadLines := srcLines'
        nextSeqId := hp.nextSeqId + 1, seqs := seqs' } := by
  dsimp only
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 81 := ⟨fuel - 81, by omega⟩
  let csId := hp.findCellStateByLines fileRec.lines
  let sid := hp.nextSourceId
  let hp1 : DataHeap := { hp.setSourceLines sid fileRec.lines with nextSourceId := sid + 1 }
  let qid := hp.nextSeqId
  let hp2 : DataHeap := { hp1.setSeq qid (fileRec.lines.map Jvm.JvmVal.str) with nextSeqId := qid + 1 }
  let locs0 := (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh).locals
  have hL0_0 : locs0 0 = .heapRef fnAddr := rfl
  have hL0_1 : locs0 1 = .ext .unit := rfl
  have hSub : (clsReadFile2 == "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" ||
      h.isSubtypeOf clsReadFile2 "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2") = true := by
    simp [clsReadFile2]
  let fInit : List (String × DataVal) :=
    [("$fileSystem", .ext (.fileSystem 0)), ("$file", .ext (.okioPath path)),
     ("$serializer", .ext (.flexibleSerializer 0)), ("$format", .ext (.cellStateFormat fmtExt)),
     ("label", .i32 0)]
  let f1 : List (String × DataVal) :=
    ("label", .i32 1) :: fInit.filter (fun p => p.1 != "label")
  let jh1 := jh.set fnAddr (.instance clsReadFile2 f1)
  have hFn1 : jh1.get? fnAddr = some (.instance clsReadFile2 f1) := Jvm.jvmHeap_get?_set_self hFn
  have hSz1 : jh1.objects.size = jh.objects.size := by
    rcases jh with ⟨o, s⟩; simp only [jh1, Jvm.JvmHeap.set]; split <;> simp
  have hSt1 : jh1.statics = [] := by
    rcases jh with ⟨o, s⟩; simp only [jh1, Jvm.JvmHeap.set]; split <;> exact hSt
  let fnRefAddr := jh.objects.size
  let jh2 := (jh1.allocFast (.instance clsReadFile211 [])).2
  have hJh2Eq : jh2 = (jh1.alloc (.instance clsReadFile211 [])).2 := ps_allocFast_snd_eq_alloc _ _
  have hFnRef2 : jh2.get? fnRefAddr = some (.instance clsReadFile211 []) := by
    simpa [jh2, fnRefAddr, hSz1] using ps_allocFast_get?_self jh1 (.instance clsReadFile211 [])
  let jh3 := jh2.setFast fnRefAddr (.instance clsReadFile211 [("receiver", .ext (.okioSource sid path))])
  have hJh3Eq : jh3 = jh2.set fnRefAddr (.instance clsReadFile211 [("receiver", .ext (.okioSource sid path))]) :=
    ps_setFast_eq_set _ _ _
  have hFnRef3 : jh3.get? fnRefAddr = some (.instance clsReadFile211 [("receiver", .ext (.okioSource sid path))]) := by
    rw [hJh3Eq]; exact Jvm.jvmHeap_get?_set_self hFnRef2
  have hFnLt : fnAddr < jh.objects.size := Jvm.jvmHeap_get?_some_lt hFn
  have hFnNeRef : fnAddr ≠ fnRefAddr := by omega
  have hFn3 : jh3.get? fnAddr = some (.instance clsReadFile2 f1) := by
    rw [hJh3Eq, Jvm.jvmHeap_get?_set_ne jh2 _ hFnNeRef, hJh2Eq, Jvm.jvmHeap_get?_alloc_old jh1 _ (by omega)]
    exact hFn1
  let f2 : List (String × DataVal) :=
    ("label", .i32 2) :: (("L$1", .null) :: (("L$0", .ext (.okioSource sid path)) ::
      f1.filter (fun p => p.1 != "L$0")).filter (fun p => p.1 != "L$1")).filter (fun p => p.1 != "label")
  let jh4 := jh3.set fnAddr (.instance clsReadFile2 f2)
  have hSt4 : jh4.statics = [] := by
    have hSt3 : jh3.statics = [] := by
      rw [hJh3Eq]; have hSt2 : jh2.statics = [] := by rw [hJh2Eq]; exact hSt1
      generalize h2 : jh2 = j2 at hSt2 ⊢; rcases j2 with ⟨o, s⟩; simp only [Jvm.JvmHeap.set]; split <;> exact hSt2
    change (jh3.set fnAddr _).statics = []
    generalize h3 : jh3 = j3 at hSt3 ⊢; rcases j3 with ⟨o, s⟩; simp only [Jvm.JvmHeap.set]; split <;> exact hSt3
  have hCastCont : Jvm.evalCheckCast h jh "kotlin/coroutines/Continuation" (.heapRef fnAddr) =
      some (.heapRef fnAddr) := ps_evalCheckCast_heapRef hh.toPsBaseHookCompat hFn
  have hCastSrc : Jvm.evalCheckCast h jh1 "okio/Source" (.ext (.okioSource sid path)) =
      some (.ext (.okioSource sid path)) := ps_evalCheckCast_ext hh.toPsBaseHookCompat jh1 _ _ _ rfl
  have hCastClose : Jvm.evalCheckCast h jh1 "java/io/Closeable" (.ext (.okioSource sid path)) =
      some (.ext (.okioSource sid path)) := ps_evalCheckCast_ext hh.toPsBaseHookCompat jh1 _ _ _ rfl
  have hCastBufSrc : Jvm.evalCheckCast h jh1 "okio/BufferedSource" (.ext (.okioSource sid path)) =
      some (.ext (.okioSource sid path)) := ps_evalCheckCast_ext hh.toPsBaseHookCompat jh1 _ _ _ rfl
  have hCastFn0 : Jvm.evalCheckCast h jh3 "kotlin/jvm/functions/Function0" (.heapRef fnRefAddr) =
      some (.heapRef fnRefAddr) := ps_evalCheckCast_heapRef hh.toPsBaseHookCompat hFnRef3
  have hCastDeser : Jvm.evalCheckCast h jh4 "com/alexvanyo/composelife/model/DeserializationResult"
      (.ext (.deserSuccess csId)) = some (.ext (.deserSuccess csId)) :=
    ps_evalCheckCast_ext hh.toPsBaseHookCompat jh4 _ _ _ rfl
  have hNeSuspSrc : Jvm.JvmVal.refEq? h.beqRefExt (.ext (.okioSource sid path)) (.ext .coroutineSuspended)
      h.extDisjointFromHeap = some false := by rw [hh.beqRefExt_eq]; rfl
  have hNeSuspDeser : Jvm.JvmVal.refEq? h.beqRefExt (.ext (.deserSuccess csId)) (.ext .coroutineSuspended)
      h.extDisjointFromHeap = some false := by rw [hh.beqRefExt_eq]; rfl
  have hSource : ∀ locsA, Jvm.stepInvokeInterfaceGeneric h
      ⟨16, [.heapRef fnAddr, .ext (.okioPath path), .ext (.fileSystem 0)], locsA, jh1, hp⟩
      "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "source"
      "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some ⟨17, [.ext (.okioSource sid path)], locsA, jh1, hp1⟩) := by
    intro locsA
    change h.stepInvokeInterface _ _ _ _ = _; rw [hh.stepInvokeInterface_eq]
    change (let lines := match hp.findFile? path with | some f => f.lines | none => []
      let sid0 := hp.nextSourceId
      let hp' := { hp.setSourceLines sid0 lines with nextSourceId := sid0 + 1 }
      Sum.inl (some (Jvm.JvmState.mk 17 [.ext (.okioSource sid0 path)] locsA jh1 hp'))) = _
    rw [hFile]
  have hBuffer : ∀ locsA, Jvm.stepInvokeStaticGeneric h ⟨26, [.ext (.okioSource sid path)], locsA, jh1, hp1⟩
      "okio/Okio" "buffer" "(Lokio/Source;)Lokio/BufferedSource;" =
      .inl (some ⟨27, [.ext (.okioSource sid path)], locsA, jh1, hp1⟩) := by
    intro locsA
    have hS := hh.stepInvokeStatic_base ⟨26, [.ext (.okioSource sid path)], locsA, jh1, hp1⟩
      "okio/Okio" "buffer" "(Lokio/Source;)Lokio/BufferedSource;"
      (by decide) (by decide) (by decide) (by decide)
    change h.stepInvokeStatic _ _ _ _ = _; rw [hS]; rfl
  have hInit211 : ∀ locsA stk, Jvm.stepInvokeSpecialGeneric h
      ⟨50, .ext (.okioSource sid path) :: .heapRef fnRefAddr :: stk, locsA, jh2, hp1⟩
      "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2$1$1" "<init>"
      "(Ljava/lang/Object;)V" = .inl (some ⟨51, stk, locsA, jh3, hp1⟩) := by
    intro locsA stk
    change h.stepInvokeSpecial _ _ _ _ = _; rw [hh.stepInvokeSpecial_eq]; rfl
  have hGenSeq : ∀ locsA stk, Jvm.stepInvokeStaticGeneric h
      ⟨52, .heapRef fnRefAddr :: stk, locsA, jh3, hp1⟩
      "kotlin/sequences/SequencesKt" "generateSequence" "(Lkotlin/jvm/functions/Function0;)Lkotlin/sequences/Sequence;" =
      .inl (some ⟨53, .ext (.seqRef qid) :: stk, locsA, jh3, hp2⟩) := by
    intro locsA stk
    have hRead : jh3.readField? (.heapRef fnRefAddr) "receiver" = some (.ext (.okioSource sid path)) := by
      rw [ps_readField?_of_get? hFnRef3]; rfl
    have hSrcLines : hp1.getSourceLines sid = fileRec.lines := by
      simp [hp1, DataHeap.getSourceLines, DataHeap.setSourceLines]
    have hS := hh.stepInvokeStatic_base ⟨52, .heapRef fnRefAddr :: stk, locsA, jh3, hp1⟩
      "kotlin/sequences/SequencesKt" "generateSequence" "(Lkotlin/jvm/functions/Function0;)Lkotlin/sequences/Sequence;"
      (by decide) (by decide) (by decide) (by decide)
    change h.stepInvokeStatic _ _ _ _ = _; rw [hS]
    change (let lines : List DataVal :=
        match jh3.readField? (.heapRef fnRefAddr) "receiver" with
        | some (.ext (.okioSource sid0 _)) => (hp1.getSourceLines sid0).map Jvm.JvmVal.str
        | _ => []
      let qid0 := hp1.nextSeqId
      let hp' := { hp1.setSeq qid0 lines with nextSeqId := qid0 + 1 }
      Sum.inl (some (Jvm.JvmState.mk 53 (.ext (.seqRef qid0) :: stk) locsA jh3 hp'))) = _
    rw [hRead]; dsimp only; rw [hSrcLines]; rfl
  have hDeser : ∀ locsA, Jvm.stepInvokeVirtualGeneric h
      ⟨64, [.heapRef fnAddr, .ext (.seqRef qid), .ext (.cellStateFormat fmtExt),
            .ext (.flexibleSerializer 0)], locsA, jh4, hp2⟩
      "com/alexvanyo/composelife/model/FlexibleCellStateSerializer" "deserializeToCellState"
      "(Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/sequences/Sequence;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some ⟨65, [.ext (.deserSuccess csId)], locsA, jh4, hp2⟩) := by
    intro locsA
    have hV := hh.stepInvokeVirtual_base
      ⟨64, [.heapRef fnAddr, .ext (.seqRef qid), .ext (.cellStateFormat fmtExt),
            .ext (.flexibleSerializer 0)], locsA, jh4, hp2⟩
      "com/alexvanyo/composelife/model/FlexibleCellStateSerializer" "deserializeToCellState"
      "(Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/sequences/Sequence;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hFails2 : hp2.deserFails = false := hNoFail
    have hSeq2 : hp2.getSeq qid = fileRec.lines.map Jvm.JvmVal.str := by
      simp [hp2, DataHeap.getSeq, DataHeap.setSeq]
    have hFiltMap : ∀ (xs : List String),
        (xs.map Jvm.JvmVal.str).filterMap (fun (v : DataVal) => match v with | .str s => some s | _ => none) = xs := by
      intro xs; induction xs with | nil => rfl | cons a tl ih => simp [ih]
    change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
    change (if hp2.deserFails then Sum.inl (some (Jvm.JvmState.mk 65 [.ext .deserUnsuccessful] locsA jh4 hp2))
      else let lines := (hp2.getSeq qid).filterMap (fun v => match v with | .str s => some s | _ => none)
        Sum.inl (some (Jvm.JvmState.mk 65 [.ext (.deserSuccess (hp2.findCellStateByLines lines))] locsA jh4 hp2))) = _
    rw [hFails2]; simp only [Bool.false_eq_true, ↓reduceIte, hSeq2, hFiltMap]; rfl
  have hClose : ∀ locsA, Jvm.stepInvokeInterfaceGeneric h ⟨95, [.ext (.okioSource sid path)], locsA, jh4, hp2⟩
      "java/io/Closeable" "close" "()V" = .inl (some ⟨96, [], locsA, jh4, hp2⟩) := by
    intro locsA; change h.stepInvokeInterface _ _ _ _ = _; rw [hh.stepInvokeInterface_eq]; rfl
  let locs1 : Nat → DataVal :=
    setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs0
      12 (.ext .coroutineSuspended)) 2 (.ext (.okioSource sid path)))
      3 (.ext (.flexibleSerializer 0))) 4 (.ext (.cellStateFormat fmtExt)))
      5 (.i32 0)) 6 .null) 7 (.ext (.okioSource sid path))) 8 (.i32 0)
  let locsFin := setLocal (setLocal locs1 7 (.ext (.deserSuccess csId))) 11 (.ext (.deserSuccess csId))
  refine ⟨⟨154, [.ext (.deserSuccess csId)], locsFin, jh4, hp2⟩, hp1.sourceReadLines, hp2.seqs,
    ?_, hSt4, ?_, ?_, by simp only [hp2, hp1, sid, qid, DataHeap.setSeq, DataHeap.setSourceLines]⟩
  · change Jvm.runJvmResFast h (f0 + 81)
        CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog 0
        CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog ⟨0, [], locs0, jh, hp⟩ = _
    conv => lhs; arg 5; rw [ps_readFile2_drop0]
    rw [Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_getSuspended hh),
      ps_step_astore, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL0_0,
      ps_step_getfield hFn hSub rfl, ps_step_tableswitch_0,
      ps_readFile2_drop5, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL0_1,
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_throwOnFailure_unit hh),
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL0_0, ps_step_getfield hFn hSub rfl,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL0_0, ps_step_getfield hFn hSub rfl,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL0_0, ps_step_checkcast hCastCont,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL0_0, ps_step_iconst, ps_step_putfield hFn hSub,
      show jh.set fnAddr (.instance clsReadFile2 f1) = jh1 from rfl,
      Jvm.runJvmResFast_invokeinterface_step h (hSource _),
      ps_step_dup, ps_step_aload, ps_setLocal_self, ps_step_if_acmpne_branch hNeSuspSrc,
      ps_readFile2_drop25, ps_step_checkcast hCastSrc,
      Jvm.runJvmResFast_invokestatic_step h (hBuffer _),
      ps_step_checkcast hCastClose, ps_step_astore,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), hL0_0,
      ps_step_getfield hFn1 hSub rfl, ps_step_astore,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide),
      ps_setLocal_ne _ _ _ _ (by decide), hL0_0, ps_step_getfield hFn1 hSub rfl, ps_step_astore,
      ps_step_iconst, ps_step_istore, ps_step_aconstNull, ps_step_astore, ps_step_nop,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide),
      ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
      ps_step_checkcast hCastBufSrc, ps_step_astore, ps_step_iconst, ps_step_istore,
      show setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs0
        12 (.ext .coroutineSuspended)) 2 (.ext (.okioSource sid path)))
        3 (.ext (.flexibleSerializer 0))) 4 (.ext (.cellStateFormat fmtExt)))
        5 (.i32 0)) 6 .null) 7 (.ext (.okioSource sid path))) 8 (.i32 0) = locs1 from rfl,
      ps_step_aload, show locs1 3 = .ext (.flexibleSerializer 0) by simp [locs1, setLocal],
      ps_step_aload, show locs1 4 = .ext (.cellStateFormat fmtExt) by simp [locs1, setLocal],
      ps_step_newClass hh.toPsBaseHookCompat,
      show jh1.objects.size = fnRefAddr from hSz1,
      show (jh1.allocFast (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2$1$1" [])).2 = jh2 from rfl,
      ps_step_dup, ps_step_aload, show locs1 7 = .ext (.okioSource sid path) by simp [locs1, setLocal],
      Jvm.runJvmResFast_invokespecial_step h (hInit211 _ _),
      ps_step_checkcast hCastFn0, Jvm.runJvmResFast_invokestatic_step h (hGenSeq _ _),
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_aload, show locs1 2 = .ext (.okioSource sid path) by simp [locs1, setLocal],
      ps_step_putfield hFn3 hSub,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_aload, show locs1 7 = .ext (.okioSource sid path) by simp [locs1, setLocal],
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_spilling hh),
      ps_step_putfield_set hFn3 hSub,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_iconst, ps_step_putfield_set hFn3 hSub,
      show jh3.set fnAddr (.instance clsReadFile2 f2) = jh4 from rfl,
      Jvm.runJvmResFast_invokevirtual_step h (hDeser _),
      ps_step_dup, ps_step_aload, show locs1 12 = .ext .coroutineSuspended by simp [locs1, setLocal],
      ps_step_if_acmpne_branch hNeSuspDeser,
      ps_readFile2_drop88, ps_step_checkcast hCastDeser, ps_step_nop, ps_step_astore, ps_step_nop,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), show locs1 2 = .ext (.okioSource sid path) by simp [locs1, setLocal],
      ps_step_dup, ps_step_ifnull_fallthrough rfl,
      Jvm.runJvmResFast_invokeinterface_step h (hClose _),
      Jvm.runJvmResFast_goto, ps_readFile2_drop102, Jvm.runJvmResFast_goto,
      ps_readFile2_drop146, ps_step_aload, ps_setLocal_self, ps_step_astore,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide),
      show locs1 6 = .null by simp [locs1, setLocal],
      ps_step_dup, ps_step_ifnull_branch, ps_readFile2_drop152, ps_step_pop,
      ps_step_aload, ps_setLocal_self, ps_step_areturn]
  · intro k hk hNe
    have hNeRef : k ≠ fnRefAddr := by omega
    dsimp only
    rw [Jvm.jvmHeap_get?_set_ne jh3 _ hNe, hJh3Eq, Jvm.jvmHeap_get?_set_ne jh2 _ hNeRef,
      hJh2Eq, Jvm.jvmHeap_get?_alloc_old jh1 _ (by omega), Jvm.jvmHeap_get?_set_ne jh _ hNe]
  · dsimp only
    have hSz2 : jh2.objects.size = jh1.objects.size + 1 := by
      rw [hJh2Eq]; generalize h1 : jh1 = j1; rcases j1 with ⟨o, s⟩; simp [Jvm.JvmHeap.alloc]
    have hSz3 : jh3.objects.size = jh2.objects.size := by
      rw [hJh3Eq]; generalize jh2 = j2; rcases j2 with ⟨o, s⟩; simp only [Jvm.JvmHeap.set]; split <;> simp
    have hSz4 : jh4.objects.size = jh3.objects.size := by
      change (jh3.set fnAddr _).objects.size = jh3.objects.size
      generalize jh3 = j3; rcases j3 with ⟨o, s⟩; simp only [Jvm.JvmHeap.set]; split <;> simp
    omega

private theorem ps_readFile_prog_def :
    CellStateRepositoryImplKt_readCellStateFromFile_prog =
    .aload 1 ::
    .invokeinterface "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" "getIO" "()Lkotlin/coroutines/CoroutineContext;" ::
    .newClass "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" ::
    .dup :: .aload 0 :: .aload 3 :: .aload 2 :: .aload 4 :: .aconstNull ::
    .invokespecial "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" "<init>" "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/coroutines/Continuation;)V" ::
    .checkcast "kotlin/jvm/functions/Function2" ::
    .ldcStr "com.alexvanyo.composelife.data.CellStateRepositoryImplKt" ::
    .ldcStr "readCellStateFromFile" :: .ldcStr "CellStateRepositoryImpl.kt" ::
    .iconst 226 :: .iconst 10 :: .anewarray "java/lang/Object" ::
    .dup :: .iconst 0 :: .ldcStr "fileSystem" :: .aastore ::
    .dup :: .iconst 1 :: .aload 0 :: .aastore ::
    .dup :: .iconst 2 :: .ldcStr "dispatchers" :: .aastore ::
    .dup :: .iconst 3 :: .aload 1 :: .aastore ::
    .dup :: .iconst 4 :: .ldcStr "serializer" :: .aastore ::
    .dup :: .iconst 5 :: .aload 2 :: .aastore ::
    .dup :: .iconst 6 :: .ldcStr "file" :: .aastore ::
    .dup :: .iconst 7 :: .aload 3 :: .aastore ::
    .dup :: .iconst 8 :: .ldcStr "format" :: .aastore ::
    .dup :: .iconst 9 :: .aload 4 :: .aastore ::
    .aload 5 ::
    .invokestatic "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation" "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" ::
    .invokestatic "kotlinx/coroutines/BuildersKt" "withContext" "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .areturn :: [] := by
  jvm_rfl

private theorem ps_fileStepInvokeStatic_withContext_readFile2 {wf rf pc fnAddr : Nat}
    {ctx cont : DataVal} {rest : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} {fields : List (String × DataVal)}
    {rv : DataVal} {endSt : DataState}
    (hFn : jh.get? fnAddr = some (.instance clsReadFile2 fields))
    (hRun : Jvm.runJvmResFast dataBaseHooks rf
        CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog 0
        CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (psFileHooks wf rf)
      ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
      "kotlinx/coroutines/BuildersKt" "withContext"
      "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  rw [show Jvm.stepInvokeStaticGeneric (psFileHooks wf rf)
        ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
        "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      psFileStepInvokeStatic wf rf
        ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
        "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
      from rfl]
  unfold psFileStepInvokeStatic
  simp only [hFn, clsReadFile2, hRun]

private theorem ps_readFile_exec {wf rf contAddr : Nat} {path fmtExt : String} {fileRec : HeapFileRec}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hSt : jh.statics = [])
    (hFile : hp.findFile? path = some fileRec)
    (hNoFail : hp.deserFails = false)
    (hRfFuel : 85 ≤ rf) :
    let csId := hp.findCellStateByLines fileRec.lines
    ∃ endSt srcLines' seqs',
      Jvm.runJvmResFast (psFileHooks wf rf) 100
        CellStateRepositoryImplKt_readCellStateFromFile_prog 0
        CellStateRepositoryImplKt_readCellStateFromFile_prog
        (initDataJvmState
          [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
           (3, .ext (.okioPath path)), (4, .ext (.cellStateFormat fmtExt)), (5, .heapRef contAddr)] hp jh) =
        some (.ext (.deserSuccess csId), endSt) ∧
      endSt.jvmHeap.statics = [] ∧
      (∀ k, k < jh.objects.size → endSt.jvmHeap.get? k = jh.get? k) ∧
      jh.objects.size ≤ endSt.jvmHeap.objects.size ∧
      endSt.heap = { hp with
        nextSourceId := hp.nextSourceId + 1, sourceReadLines := srcLines'
        nextSeqId := hp.nextSeqId + 1, seqs := seqs' } := by
  dsimp only
  let fnAddr := jh.objects.size
  let jh1 := (jh.allocFast (.instance clsReadFile2 [])).2
  have hJh1Eq : jh1 = (jh.alloc (.instance clsReadFile2 [])).2 := ps_allocFast_snd_eq_alloc _ _
  have hFn1 : jh1.get? fnAddr = some (.instance clsReadFile2 []) := ps_allocFast_get?_self jh _
  let rfFields : List (String × DataVal) :=
    [("$fileSystem", .ext (.fileSystem 0)), ("$file", .ext (.okioPath path)),
     ("$serializer", .ext (.flexibleSerializer 0)), ("$format", .ext (.cellStateFormat fmtExt)),
     ("label", .i32 0)]
  let jh2 := jh1.setFast fnAddr (.instance clsReadFile2 rfFields)
  have hJh2Eq : jh2 = jh1.set fnAddr (.instance clsReadFile2 rfFields) := ps_setFast_eq_set _ _ _
  have hFn2 : jh2.get? fnAddr = some (.instance clsReadFile2 rfFields) := by
    rw [hJh2Eq]; exact Jvm.jvmHeap_get?_set_self hFn1
  have hSz1 : jh1.objects.size = jh.objects.size + 1 := by
    rw [hJh1Eq]; rcases jh with ⟨o, s⟩; simp [Jvm.JvmHeap.alloc]
  have hSz2 : jh2.objects.size = jh.objects.size + 1 := by
    rw [hJh2Eq]; generalize h1 : jh1 = j1 at hSz1 ⊢; rcases j1 with ⟨o, s⟩
    simp only [Jvm.JvmHeap.set]; split <;> simpa using hSz1
  let arrAddr := jh2.objects.size
  let jh3 := (jh2.alloc (.objArray "java/lang/Object" (Array.replicate 10 (Jvm.JvmVal.null : DataVal)))).2
  have hArr3 : jh3.get? arrAddr = some (.objArray "java/lang/Object" (Array.replicate 10 (Jvm.JvmVal.null : DataVal))) :=
    Jvm.jvmHeap_get?_alloc_self jh2 _
  have hFnNeArr : fnAddr ≠ arrAddr := by omega
  have hFn3 : jh3.get? fnAddr = some (.instance clsReadFile2 rfFields) := by
    rw [Jvm.jvmHeap_get?_alloc_old jh2 _ (by omega)]; exact hFn2
  have hPre59 : ∀ (h : Jvm.JvmHooks DataExt DataHeap) (hB : PsBaseHookCompat h),
      (∀ st, h.stepInvokeSpecial st
        "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" "<init>"
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/coroutines/Continuation;)V" =
      dataStepInvokeSpecial st
        "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" "<init>"
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/coroutines/Continuation;)V") →
      ∃ elemsFin,
        Jvm.runJvmResFast h 100
          CellStateRepositoryImplKt_readCellStateFromFile_prog 0
          CellStateRepositoryImplKt_readCellStateFromFile_prog
          (initDataJvmState
            [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
             (3, .ext (.okioPath path)), (4, .ext (.cellStateFormat fmtExt)), (5, .heapRef contAddr)] hp jh) =
        Jvm.runJvmResFast h 41
          CellStateRepositoryImplKt_readCellStateFromFile_prog 59
          [.invokestatic "kotlinx/coroutines/BuildersKt" "withContext" "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
           .areturn]
          ⟨59, [.heapRef contAddr, .heapRef fnAddr, .ext .coroutineContext],
            (initDataJvmState
              [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
               (3, .ext (.okioPath path)), (4, .ext (.cellStateFormat fmtExt)), (5, .heapRef contAddr)] hp jh).locals,
            jh3.set arrAddr (.objArray "java/lang/Object" elemsFin), hp⟩ := by
    intro h hB hSp
    let locs := (initDataJvmState
      [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
       (3, .ext (.okioPath path)), (4, .ext (.cellStateFormat fmtExt)), (5, .heapRef contAddr)] hp jh).locals
    have hL0 : locs 0 = .ext (.fileSystem 0) := rfl
    have hL1 : locs 1 = .ext (.dispatchers 0) := rfl
    have hL2 : locs 2 = .ext (.flexibleSerializer 0) := rfl
    have hL3 : locs 3 = .ext (.okioPath path) := rfl
    have hL4 : locs 4 = .ext (.cellStateFormat fmtExt) := rfl
    have hL5 : locs 5 = .heapRef contAddr := rfl
    have hGetIO : Jvm.stepInvokeInterfaceGeneric h ⟨1, [.ext (.dispatchers 0)], locs, jh, hp⟩
        "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" "getIO"
        "()Lkotlin/coroutines/CoroutineContext;" = .inl (some ⟨2, [.ext .coroutineContext], locs, jh, hp⟩) := by
      change h.stepInvokeInterface _ _ _ _ = _; rw [hB.stepInvokeInterface_eq]; rfl
    have hRfInit : Jvm.stepInvokeSpecialGeneric h
        ⟨9, [.null, .ext (.cellStateFormat fmtExt), .ext (.flexibleSerializer 0), .ext (.okioPath path),
             .ext (.fileSystem 0), .heapRef fnAddr, .heapRef fnAddr, .ext .coroutineContext], locs, jh1, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" "<init>"
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/coroutines/Continuation;)V" =
        .inl (some ⟨10, [.heapRef fnAddr, .ext .coroutineContext], locs, jh2, hp⟩) := by
      change h.stepInvokeSpecial _ _ _ _ = _; rw [hSp]; rfl
    have hCastFn2 : Jvm.evalCheckCast h jh2 "kotlin/jvm/functions/Function2" (.heapRef fnAddr) =
        some (.heapRef fnAddr) := ps_evalCheckCast_heapRef hB hFn2
    have hWrap : ∀ jhX, Jvm.stepInvokeStaticGeneric h
        ⟨58, [.heapRef contAddr, .heapRef arrAddr, .i32 226, .str "CellStateRepositoryImpl.kt",
              .str "readCellStateFromFile", .str "com.alexvanyo.composelife.data.CellStateRepositoryImplKt",
              .heapRef fnAddr, .ext .coroutineContext], locs, jhX, hp⟩
        "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation"
        "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" =
        .inl (some ⟨59, [.heapRef contAddr, .heapRef fnAddr, .ext .coroutineContext], locs, jhX, hp⟩) :=
      fun _ => rfl
    let elems0 := (Array.replicate 10 (Jvm.JvmVal.null : DataVal)).set (UInt32.toNat 0) (.str "fileSystem") (by decide)
    have hSz0 : elems0.size = 10 := by simp [elems0]
    obtain ⟨e1, hS1, hT1⟩ := ps_step_trace_local (h := h) (f := 75) (pc := 21) (pc0 := 21) (n := 10) (idx := 1) hArr3 hSz0 hL0 rfl
    obtain ⟨e2, hS2, hT2⟩ := ps_step_trace_str (h := h) (f := 71) (pc := 25) (pc0 := 25) (n := 10) (idx := 2) (s := "dispatchers") hArr3 hS1
    obtain ⟨e3, hS3, hT3⟩ := ps_step_trace_local (h := h) (f := 67) (pc := 29) (pc0 := 29) (n := 10) (idx := 3) hArr3 hS2 hL1 rfl
    obtain ⟨e4, hS4, hT4⟩ := ps_step_trace_str (h := h) (f := 63) (pc := 33) (pc0 := 33) (n := 10) (idx := 4) (s := "serializer") hArr3 hS3
    obtain ⟨e5, hS5, hT5⟩ := ps_step_trace_local (h := h) (f := 59) (pc := 37) (pc0 := 37) (n := 10) (idx := 5) hArr3 hS4 hL2 rfl
    obtain ⟨e6, hS6, hT6⟩ := ps_step_trace_str (h := h) (f := 55) (pc := 41) (pc0 := 41) (n := 10) (idx := 6) (s := "file") hArr3 hS5
    obtain ⟨e7, hS7, hT7⟩ := ps_step_trace_local (h := h) (f := 51) (pc := 45) (pc0 := 45) (n := 10) (idx := 7) hArr3 hS6 hL3 rfl
    obtain ⟨e8, hS8, hT8⟩ := ps_step_trace_str (h := h) (f := 47) (pc := 49) (pc0 := 49) (n := 10) (idx := 8) (s := "format") hArr3 hS7
    obtain ⟨e9, _, hT9⟩ := ps_step_trace_local (h := h) (f := 43) (pc := 53) (pc0 := 53) (n := 10) (idx := 9) hArr3 hS8 hL4 rfl
    refine ⟨e9, ?_⟩
    change Jvm.runJvmResFast h 100
        CellStateRepositoryImplKt_readCellStateFromFile_prog 0
        CellStateRepositoryImplKt_readCellStateFromFile_prog ⟨0, [], locs, jh, hp⟩ = _
    conv => lhs; arg 5; rw [ps_readFile_prog_def]
    rw [ps_step_aload, hL1, Jvm.runJvmResFast_invokeinterface_step h hGetIO,
      ps_step_newClass hB,
      show (jh.allocFast (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" [])).2 = jh1 from rfl,
      ps_step_dup, ps_step_aload, hL0, ps_step_aload, hL3, ps_step_aload, hL2,
      ps_step_aload, hL4, ps_step_aconstNull,
      Jvm.runJvmResFast_invokespecial_step h hRfInit, ps_step_checkcast hCastFn2,
      ps_step_ldcStr, ps_step_ldcStr, ps_step_ldcStr, ps_step_iconst, ps_step_iconst,
      Jvm.runJvmResFast_anewarray h (by decide),
      show UInt32.toNat 10 = 10 from rfl,
      show (jh2.alloc (.objArray "java/lang/Object" (Array.replicate 10 (Jvm.JvmVal.null : DataVal)))).2 = jh3 from rfl,
      ps_step_dup, ps_step_iconst, ps_step_ldcStr,
      ps_step_aastore_obj (idx := 0) hArr3 (by decide) (by decide) rfl,
      show (Array.replicate 10 (Jvm.JvmVal.null : DataVal)).set (UInt32.toNat 0) (.str "fileSystem") (by decide) = elems0 from rfl,
      hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9,
      ps_step_aload, hL5, Jvm.runJvmResFast_invokestatic_step h (hWrap _)]
  have hBaseFile : PsBaseHookCompat (psFileHooks wf rf) :=
    { isZero?_eq := rfl, checkCast_eq := rfl, isSubtypeOf_eq := rfl, checkInstanceOf_eq := rfl,
      beqRefExt_eq := rfl, extDisjoint_eq := rfl, resolveStatic_eq := rfl, stepNewClass_eq := rfl,
      stepInvokeInterface_eq := rfl, stepInvokeDynamic_eq := rfl, formatConcatArgExt_eq := rfl }
  rcases hPre59 (psFileHooks wf rf) hBaseFile (fun _ => rfl) with ⟨elemsFin, hRunPre⟩
  let jh4 := jh3.set arrAddr (.objArray "java/lang/Object" elemsFin)
  have hFn4 : jh4.get? fnAddr = some (.instance clsReadFile2 rfFields) := by
    rw [Jvm.jvmHeap_get?_set_ne jh3 _ hFnNeArr]; exact hFn3
  have hSt4 : jh4.statics = [] := by
    have hSt1 : jh1.statics = [] := by rw [hJh1Eq]; exact hSt
    have hSt2 : jh2.statics = [] := by
      rw [hJh2Eq]; generalize h1 : jh1 = j1 at hSt1 ⊢; rcases j1 with ⟨o, s⟩
      simp only [Jvm.JvmHeap.set]; split <;> exact hSt1
    have hSt3 : jh3.statics = [] := hSt2
    change (jh3.set arrAddr _).statics = []
    generalize h3 : jh3 = j3 at hSt3 ⊢; rcases j3 with ⟨o, s⟩; simp only [Jvm.JvmHeap.set]; split <;> exact hSt3
  have hInner := ps_readFile2_exec dataBaseHooks ps_prune2Compat_dataBaseHooks
    hSt4 hFn4 hFile hNoFail hRfFuel
  rcases hInner with ⟨innerEnd, srcLines', seqs', hInnerRun, hInnerSt, hInnerGetOld, hInnerSz, hInnerHp⟩
  have hRunPost :
      Jvm.runJvmResFast (psFileHooks wf rf) 41
        CellStateRepositoryImplKt_readCellStateFromFile_prog 59
        [.invokestatic "kotlinx/coroutines/BuildersKt" "withContext" "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
         .areturn]
        ⟨59, [.heapRef contAddr, .heapRef fnAddr, .ext .coroutineContext],
          (initDataJvmState
            [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
             (3, .ext (.okioPath path)), (4, .ext (.cellStateFormat fmtExt)), (5, .heapRef contAddr)] hp jh).locals,
          jh4, hp⟩ =
      some (.ext (.deserSuccess (hp.findCellStateByLines fileRec.lines)),
        ⟨60, [.ext (.deserSuccess (hp.findCellStateByLines fileRec.lines))],
          (initDataJvmState
            [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
             (3, .ext (.okioPath path)), (4, .ext (.cellStateFormat fmtExt)), (5, .heapRef contAddr)] hp jh).locals,
          innerEnd.jvmHeap, innerEnd.heap⟩) := by
    rw [Jvm.runJvmResFast_invokestatic_step (psFileHooks wf rf)
        (ps_fileStepInvokeStatic_withContext_readFile2 hFn4 hInnerRun),
      ps_step_areturn]
  have hSz3 : jh3.objects.size = jh2.objects.size + 1 := by
    change (jh2.alloc _).2.objects.size = jh2.objects.size + 1
    generalize jh2 = j2; rcases j2 with ⟨o, s⟩; simp [Jvm.JvmHeap.alloc]
  have hSz4 : jh4.objects.size = jh3.objects.size := by
    change (jh3.set arrAddr _).objects.size = jh3.objects.size
    generalize jh3 = j3; rcases j3 with ⟨o, s⟩; simp only [Jvm.JvmHeap.set]; split <;> simp
  refine ⟨⟨60, [.ext (.deserSuccess (hp.findCellStateByLines fileRec.lines))],
      (initDataJvmState
        [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
         (3, .ext (.okioPath path)), (4, .ext (.cellStateFormat fmtExt)), (5, .heapRef contAddr)] hp jh).locals,
      innerEnd.jvmHeap, innerEnd.heap⟩,
    srcLines', seqs', by rw [hRunPre, hRunPost], hInnerSt, ?_, by dsimp only; omega, hInnerHp⟩
  intro k hk
  have hNeFn : k ≠ fnAddr := by omega
  have hNeArr : k ≠ arrAddr := by omega
  dsimp only
  rw [hInnerGetOld k (by omega) hNeFn, Jvm.jvmHeap_get?_set_ne jh3 _ hNeArr,
    Jvm.jvmHeap_get?_alloc_old jh2 _ (by omega), hJh2Eq, Jvm.jvmHeap_get?_set_ne jh1 _ hNeFn,
    hJh1Eq, Jvm.jvmHeap_get?_alloc_old jh _ hk]

/-! #### `convertCellStateToSaveableCellState` & `getAutosavedCellState` -/

private theorem ps_convert2_drop0 :
    CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog =
    .invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;" ::
    .astore 10 :: .aload 1 ::
    .invokestatic "kotlin/ResultKt" "throwOnFailure" "(Ljava/lang/Object;)V" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "label" "I" ::
    .tableswitch 0 [7, 66, 117] 182 ::
    CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog.drop 7 := by
  jvm_rfl

private theorem ps_convert2_drop7 :
    CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog.drop 7 =
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "$cellState" "Lcom/alexvanyo/composelife/database/CellState;" ::
    .invokevirtual "com/alexvanyo/composelife/database/CellState" "getSerializedCellStateFile" "()Ljava/lang/String;" ::
    .astore 2 ::
    .getstatic "com/alexvanyo/composelife/model/CellStateFormat" "Companion" "Lcom/alexvanyo/composelife/model/CellStateFormat$Companion;" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "$cellState" "Lcom/alexvanyo/composelife/database/CellState;" ::
    .invokevirtual "com/alexvanyo/composelife/database/CellState" "getFormatExtension" "()Ljava/lang/String;" ::
    .invokestatic "com/alexvanyo/composelife/model/CellStateFormatKt" "fromFileExtension" "(Lcom/alexvanyo/composelife/model/CellStateFormat$Companion;Ljava/lang/String;)Lcom/alexvanyo/composelife/model/CellStateFormat;" ::
    .astore 3 :: .aload 2 :: .ifnonnull 77 ::
    CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog.drop 19 := by
  jvm_rfl

private theorem ps_convert2_drop77 :
    CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog.drop 77 =
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "this$0" "Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;" ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getPersistedDataPath" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lokio/Path;" ::
    .aload 2 :: .invokevirtual "okio/Path" "resolve" "(Ljava/lang/String;)Lokio/Path;" :: .astore 5 ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "this$0" "Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;" ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getFileSystem$p" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "this$0" "Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;" ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getDispatchers$p" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "this$0" "Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;" ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getFlexibleCellStateSerializer$p" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;" ::
    .aload 5 :: .aload 3 :: .aload 0 :: .checkcast "kotlin/coroutines/Continuation" ::
    .aload 0 :: .aload 2 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "L$0" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 3 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "L$1" "Ljava/lang/Object;" ::
    .aload 0 :: .aload 5 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "L$2" "Ljava/lang/Object;" ::
    .aload 0 :: .iconst 2 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "label" "I" ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImplKt" "access$readCellStateFromFile" "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .dup :: .aload 10 :: .if_acmpne 130 :: .aload 10 :: .areturn ::
    CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog.drop 117 := by
  jvm_rfl

private theorem ps_convert2_drop130 :
    CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog.drop 130 =
    .checkcast "com/alexvanyo/composelife/model/DeserializationResult" :: .astore 4 ::
    .newClass "com/alexvanyo/composelife/data/model/CellStateMetadata" :: .dup ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "$cellState" "Lcom/alexvanyo/composelife/database/CellState;" ::
    .invokevirtual "com/alexvanyo/composelife/database/CellState" "getId-isG24Hs" "()J" ::
    .invokestatic "com/alexvanyo/composelife/database/CellStateId" "box-impl" "(J)Lcom/alexvanyo/composelife/database/CellStateId;" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "$cellState" "Lcom/alexvanyo/composelife/database/CellState;" ::
    .invokevirtual "com/alexvanyo/composelife/database/CellState" "getName" "()Ljava/lang/String;" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "$cellState" "Lcom/alexvanyo/composelife/database/CellState;" ::
    .invokevirtual "com/alexvanyo/composelife/database/CellState" "getDescription" "()Ljava/lang/String;" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "$cellState" "Lcom/alexvanyo/composelife/database/CellState;" ::
    .invokevirtual "com/alexvanyo/composelife/database/CellState" "getGeneration" "()J" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "$cellState" "Lcom/alexvanyo/composelife/database/CellState;" ::
    .invokevirtual "com/alexvanyo/composelife/database/CellState" "getWasAutosaved" "()Z" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "$cellState" "Lcom/alexvanyo/composelife/database/CellState;" ::
    .invokevirtual "com/alexvanyo/composelife/database/CellState" "getPatternCollectionId-jrR7N6I" "()Lcom/alexvanyo/composelife/database/PatternCollectionId;" ::
    .aconstNull ::
    .invokespecial "com/alexvanyo/composelife/data/model/CellStateMetadata" "<init>" "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
    .astore 5 :: .aload 4 :: .astore 6 :: .aload 6 ::
    .instanceof "com/alexvanyo/composelife/model/DeserializationResult$Successful" :: .ifeq 169 ::
    .newClass "com/alexvanyo/composelife/data/model/SaveableCellState" :: .dup ::
    .aload 4 :: .checkcast "com/alexvanyo/composelife/model/DeserializationResult$Successful" ::
    .invokevirtual "com/alexvanyo/composelife/model/DeserializationResult$Successful" "getCellState" "()Lcom/alexvanyo/composelife/model/CellState;" ::
    .aload 5 ::
    .invokespecial "com/alexvanyo/composelife/data/model/SaveableCellState" "<init>" "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/data/model/CellStateMetadata;)V" ::
    .goto 181 ::
    CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog.drop 169 := by
  jvm_rfl

private theorem ps_convert2_drop181 :
    CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog.drop 181 =
    .areturn ::
    CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog.drop 182 := by
  jvm_rfl

private theorem ps_midStepInvokeStatic_readFile {wf rf pc : Nat}
    {fs disp ser file fmt cont : DataVal} {rest : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    {rv : DataVal} {endSt : DataState}
    (hRun : Jvm.runJvmResFast (psFileHooks wf rf) 100
        CellStateRepositoryImplKt_readCellStateFromFile_prog 0
        CellStateRepositoryImplKt_readCellStateFromFile_prog
        (initDataJvmState [(0, fs), (1, disp), (2, ser), (3, file), (4, fmt), (5, cont)] hp jh) =
        some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (psMidHooks wf rf)
      ⟨pc, cont :: fmt :: file :: ser :: disp :: fs :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/data/CellStateRepositoryImplKt" "access$readCellStateFromFile"
      "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  rw [show Jvm.stepInvokeStaticGeneric (psMidHooks wf rf)
        ⟨pc, cont :: fmt :: file :: ser :: disp :: fs :: rest, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImplKt" "access$readCellStateFromFile"
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      psMidStepInvokeStatic wf rf
        ⟨pc, cont :: fmt :: file :: ser :: disp :: fs :: rest, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImplKt" "access$readCellStateFromFile"
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
      from rfl]
  unfold psMidStepInvokeStatic
  simp only [hRun]

private theorem ps_convert2_exec {wf rf cf repoAddr fnAddr rid : Nat}
    {row : DbCellStateRec} {relPath : String} {fileRec : HeapFileRec}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hNeRepoFn : repoAddr ≠ fnAddr)
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hFn : jh.get? fnAddr = some (.instance clsConvert2
      [("$cellState", .ext (.dbCellState rid)), ("this$0", .heapRef repoAddr), ("label", .i32 0)]))
    (hLazy : hp.lazyValues.find? (fun p => p.1 == 0) = some (0, .ext (.okioPath psBasePath)))
    (hDb : hp.getDbCellState? rid = some row)
    (hSerFile : row.serializedCellStateFile = some relPath)
    (hNoPc : row.patternCollectionId = none)
    (hFile : hp.findFile? (resolvePathStr psBasePath relPath) = some fileRec)
    (hNoFail : hp.deserFails = false)
    (hRfFuel : 85 ≤ rf)
    (hCfFuel : 105 ≤ cf) :
    let csId := hp.findCellStateByLines fileRec.lines
    let fullPath := resolvePathStr psBasePath relPath
    ∃ endSt scsAddr idBoxAddr srcLines' seqs',
      Jvm.runJvmResFast (psMidHooks wf rf) cf
        CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog 0
        CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh) =
        some (.heapRef scsAddr, endSt) ∧
      PsSaveableOnJvmHeap endSt.jvmHeap scsAddr csId (.heapRef idBoxAddr) (some row.id)
        row.name row.description row.generation row.wasAutosaved .null ∧
      PsRepoOnJvmHeap endSt.jvmHeap repoAddr ∧
      endSt.heap = { hp with
        pathLinks := (fullPath, psBasePath, relPath) :: hp.pathLinks
        nextSourceId := hp.nextSourceId + 1, sourceReadLines := srcLines'
        nextSeqId := hp.nextSeqId + 1, seqs := seqs' } := by
  dsimp only
  let csId := hp.findCellStateByLines fileRec.lines
  let fullPath := resolvePathStr psBasePath relPath
  let fmtExt := row.formatExtension.getD ""
  let hp1 : DataHeap := hp.recordPathLink fullPath psBasePath relPath
  let fInit : List (String × DataVal) :=
    [("$cellState", .ext (.dbCellState rid)), ("this$0", .heapRef repoAddr), ("label", .i32 0)]
  let f1 : List (String × DataVal) :=
    ("label", .i32 2) :: (("L$2", .null) :: (("L$1", .null) :: (("L$0", .null) ::
      fInit.filter (fun p => p.1 != "L$0")).filter (fun p => p.1 != "L$1")).filter
      (fun p => p.1 != "L$2")).filter (fun p => p.1 != "label")
  let jh1 := jh.set fnAddr (.instance clsConvert2 f1)
  have hSt1 : jh1.statics = [] := by
    rcases jh with ⟨o, s⟩; simp only [jh1, Jvm.JvmHeap.set]; split <;> exact hRepo.2
  have hJh1Sz : jh1.objects.size = jh.objects.size := by
    rcases jh with ⟨o, s⟩; simp only [jh1, Jvm.JvmHeap.set]; split <;> simp
  have hRfRun := ps_readFile_exec (wf := wf) (rf := rf) (contAddr := fnAddr)
    (path := fullPath) (fmtExt := fmtExt) (fileRec := fileRec) (jh := jh1) (hp := hp1)
    hSt1 (by simpa [hp1, DataHeap.findFile?, DataHeap.recordPathLink] using hFile) hNoFail hRfFuel
  rcases hRfRun with ⟨rfEnd, srcLines', seqs', hRfExec, hRfSt, hRfGetOld, hRfSz, hRfHp⟩
  have hFnLt : fnAddr < jh.objects.size := Jvm.jvmHeap_get?_some_lt hFn
  have hRepoLt : repoAddr < jh.objects.size := Jvm.jvmHeap_get?_some_lt hRepo.1
  have hFnRf : rfEnd.jvmHeap.get? fnAddr = some (.instance clsConvert2 f1) := by
    rw [hRfGetOld fnAddr (by omega)]; exact Jvm.jvmHeap_get?_set_self hFn
  let jhR := rfEnd.jvmHeap
  let mdAddr := jhR.objects.size
  have hMdGe : jh.objects.size ≤ mdAddr := by
    change jh.objects.size ≤ rfEnd.jvmHeap.objects.size; omega
  let jhM0 := (jhR.allocFast (.instance clsCellStateMetadata [])).2
  have hJhM0Eq : jhM0 = (jhR.alloc (.instance clsCellStateMetadata [])).2 := ps_allocFast_snd_eq_alloc _ _
  have hSzM0 : jhM0.objects.size = mdAddr + 1 := by
    rw [hJhM0Eq]; change ((jhR.alloc (.instance clsCellStateMetadata [])).2).objects.size = jhR.objects.size + 1
    generalize jhR = j; rcases j with ⟨o, s⟩; simp [Jvm.JvmHeap.alloc]
  let idBoxAddr := mdAddr + 1
  let jhB := (jhM0.allocFast (.instance clsCellStateId [("value", .i64 row.id)])).2
  have hJhBEq : jhB = (jhM0.alloc (.instance clsCellStateId [("value", .i64 row.id)])).2 :=
    ps_allocFast_snd_eq_alloc _ _
  have hBoxB : jhB.get? idBoxAddr = some (.instance clsCellStateId [("value", .i64 row.id)]) := by
    simpa [jhB, idBoxAddr, hSzM0] using ps_allocFast_get?_self jhM0 (.instance clsCellStateId [("value", .i64 row.id)])
  have hSzB : jhB.objects.size = mdAddr + 2 := by
    rw [hJhBEq]; generalize h0 : jhM0 = j0 at hSzM0 ⊢; rcases j0 with ⟨o, s⟩
    simp [Jvm.JvmHeap.alloc, hSzM0]
  let mdFields : List (String × DataVal) :=
    [("id", .heapRef idBoxAddr), ("name", psOptStrVal row.name), ("description", psOptStrVal row.description),
     ("generation", .i64 row.generation), ("wasAutosaved", .i32 (if row.wasAutosaved then 1 else 0)),
     ("patternCollectionId", .null)]
  let jhM1 := jhB.setFast mdAddr (.instance clsCellStateMetadata mdFields)
  have hJhM1Eq : jhM1 = jhB.set mdAddr (.instance clsCellStateMetadata mdFields) := ps_setFast_eq_set _ _ _
  have hMdB : jhB.get? mdAddr = some (.instance clsCellStateMetadata []) := by
    rw [hJhBEq, Jvm.jvmHeap_get?_alloc_old jhM0 _ (by omega)]
    exact ps_allocFast_get?_self jhR _
  have hMd1 : jhM1.get? mdAddr = some (.instance clsCellStateMetadata mdFields) := by
    rw [hJhM1Eq]; exact Jvm.jvmHeap_get?_set_self hMdB
  have hSzM1 : jhM1.objects.size = mdAddr + 2 := by
    rw [hJhM1Eq]; generalize h0 : jhB = j0 at hSzB ⊢; rcases j0 with ⟨o, s⟩
    simp only [Jvm.JvmHeap.set]; split <;> simpa using hSzB
  let scsAddr := mdAddr + 2
  let jhS0 := (jhM1.allocFast (.instance clsSaveableCellState [])).2
  have hJhS0Eq : jhS0 = (jhM1.alloc (.instance clsSaveableCellState [])).2 := ps_allocFast_snd_eq_alloc _ _
  have hScs0 : jhS0.get? scsAddr = some (.instance clsSaveableCellState []) := by
    simpa [jhS0, scsAddr, hSzM1] using ps_allocFast_get?_self jhM1 (.instance clsSaveableCellState [])
  let scsFields : List (String × DataVal) :=
    [("cellState", .ext (.cellStateVal csId)), ("cellStateMetadata", .heapRef mdAddr)]
  let jhS1 := jhS0.setFast scsAddr (.instance clsSaveableCellState scsFields)
  have hJhS1Eq : jhS1 = jhS0.set scsAddr (.instance clsSaveableCellState scsFields) := ps_setFast_eq_set _ _ _
  have hScs1 : jhS1.get? scsAddr = some (.instance clsSaveableCellState scsFields) := by
    rw [hJhS1Eq]; exact Jvm.jvmHeap_get?_set_self hScs0
  have hFnLtMd : fnAddr < jhR.objects.size := by change fnAddr < mdAddr; omega
  have hFnM0 : jhM0.get? fnAddr = some (.instance clsConvert2 f1) := by
    rw [hJhM0Eq, Jvm.jvmHeap_get?_alloc_old jhR _ hFnLtMd]; exact hFnRf
  have hFnB : jhB.get? fnAddr = some (.instance clsConvert2 f1) := by
    rw [hJhBEq, Jvm.jvmHeap_get?_alloc_old jhM0 _ (by omega)]; exact hFnM0
  -- Execute PC 0 -> PC 181 under abstract `h`
  have hAux : ∀ (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h),
      (∀ locsA, Jvm.stepInvokeStaticGeneric h
        ⟨111, [.heapRef fnAddr, .ext (.cellStateFormat fmtExt), .ext (.okioPath fullPath),
               .ext (.flexibleSerializer 0), .ext (.dispatchers 0), .ext (.fileSystem 0)],
          locsA, jh1, hp1⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImplKt" "access$readCellStateFromFile"
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
        .inl (some ⟨112, [.ext (.deserSuccess csId)], locsA, rfEnd.jvmHeap, rfEnd.heap⟩)) →
      ∃ locsFin,
        Jvm.runJvmResFast h cf
          CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog 0
          CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog
          (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh) =
        some (.heapRef scsAddr, ⟨181, [.heapRef scsAddr], locsFin, jhS1, rfEnd.heap⟩) := by
    intro h hh hCallRf
    haveI : Jvm.HasDefaultIsZero h := ⟨hh.isZero?_eq⟩
    obtain ⟨f0, rfl⟩ : ∃ f0, cf = f0 + 97 := ⟨cf - 97, by omega⟩
    let locs0 := (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh).locals
    have hL0_0 : locs0 0 = .heapRef fnAddr := rfl
    have hL0_1 : locs0 1 = .ext .unit := rfl
    have hSub : (clsConvert2 == "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" ||
        h.isSubtypeOf clsConvert2 "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2") = true := by
      simp [clsConvert2]
    have hDb1 : rfEnd.heap.getDbCellState? rid = some row := by
      simpa [hRfHp, hp1, DataHeap.getDbCellState?, DataHeap.recordPathLink] using hDb
    have hGetSerFile : ∀ locsA, Jvm.stepInvokeVirtualGeneric h ⟨9, [.ext (.dbCellState rid)], locsA, jh, hp⟩
        "com/alexvanyo/composelife/database/CellState" "getSerializedCellStateFile" "()Ljava/lang/String;" =
        .inl (some ⟨10, [.str relPath], locsA, jh, hp⟩) := by
      intro locsA
      simpa [hSerFile] using ps_invokeVirtual_getSerializedCellStateFile hh hDb
    have hResFmtComp : ∀ locsA, h.resolveStatic ⟨11, [], locsA, jh, hp⟩
        "com/alexvanyo/composelife/model/CellStateFormat" "Companion"
        "Lcom/alexvanyo/composelife/model/CellStateFormat$Companion;" =
        some (.ext DataExt.cellStateFormatCompanion) := fun _ => by rw [hh.resolveStatic_eq]; rfl
    have hGetExt : ∀ locsA, Jvm.stepInvokeVirtualGeneric h
        ⟨14, [.ext (.dbCellState rid), .ext DataExt.cellStateFormatCompanion], locsA, jh, hp⟩
        "com/alexvanyo/composelife/database/CellState" "getFormatExtension" "()Ljava/lang/String;" =
        .inl (some ⟨15, [psOptStrVal row.formatExtension, .ext DataExt.cellStateFormatCompanion], locsA, jh, hp⟩) := by
      intro locsA
      have hV := hh.stepInvokeVirtual_base
        ⟨14, [.ext (.dbCellState rid), .ext DataExt.cellStateFormatCompanion], locsA, jh, hp⟩
        "com/alexvanyo/composelife/database/CellState" "getFormatExtension" "()Ljava/lang/String;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
      change (match hp.getDbCellState? rid with
        | some r => Sum.inl (some (Jvm.JvmState.mk 15
            [(match r.formatExtension with | some s => .str s | none => .null), .ext DataExt.cellStateFormatCompanion]
            locsA jh hp))
        | none => Sum.inr none) = _
      rw [hDb]; rfl
    have hFromExt : ∀ locsA, Jvm.stepInvokeStaticGeneric h
        ⟨15, [psOptStrVal row.formatExtension, .ext DataExt.cellStateFormatCompanion], locsA, jh, hp⟩
        "com/alexvanyo/composelife/model/CellStateFormatKt" "fromFileExtension"
        "(Lcom/alexvanyo/composelife/model/CellStateFormat$Companion;Ljava/lang/String;)Lcom/alexvanyo/composelife/model/CellStateFormat;" =
        .inl (some ⟨16, [.ext (.cellStateFormat fmtExt)], locsA, jh, hp⟩) := by
      intro locsA
      have hS := hh.stepInvokeStatic_base
        ⟨15, [psOptStrVal row.formatExtension, .ext DataExt.cellStateFormatCompanion], locsA, jh, hp⟩
        "com/alexvanyo/composelife/model/CellStateFormatKt" "fromFileExtension"
        "(Lcom/alexvanyo/composelife/model/CellStateFormat$Companion;Ljava/lang/String;)Lcom/alexvanyo/composelife/model/CellStateFormat;"
        (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeStatic _ _ _ _ = _; rw [hS]
      dsimp only [fmtExt, psOptStrVal]
      cases row.formatExtension <;> rfl
    have hResolve : ∀ locsA, Jvm.stepInvokeVirtualGeneric h
        ⟨81, [.str relPath, .ext (.okioPath psBasePath)], locsA, jh, hp⟩
        "okio/Path" "resolve" "(Ljava/lang/String;)Lokio/Path;" =
        .inl (some ⟨82, [.ext (.okioPath fullPath)], locsA, jh, hp1⟩) := by
      intro locsA
      have hV := hh.stepInvokeVirtual_base
        ⟨81, [.str relPath, .ext (.okioPath psBasePath)], locsA, jh, hp⟩
        "okio/Path" "resolve" "(Ljava/lang/String;)Lokio/Path;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]; rfl
    have hGetDisp : ∀ locsA stk, Jvm.stepInvokeStaticGeneric h
        ⟨88, .heapRef repoAddr :: stk, locsA, jh, hp1⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getDispatchers$p"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;" =
        .inl (some ⟨89, .ext (.dispatchers 0) :: stk, locsA, jh, hp1⟩) := by
      intro locsA stk
      have hS := hh.stepInvokeStatic_base ⟨88, .heapRef repoAddr :: stk, locsA, jh, hp1⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getDispatchers$p"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;"
        (by decide) (by decide) (by decide) (by decide)
      have hR : jh.readField? (.heapRef repoAddr) "dispatchers" = some (.ext (.dispatchers 0)) := by
        rw [ps_readField?_of_get? hRepo.1]; rfl
      change h.stepInvokeStatic _ _ _ _ = _; rw [hS]
      change (match jh.readField? (.heapRef repoAddr) "dispatchers" with
        | some v => Sum.inl (some (Jvm.JvmState.mk 89 (v :: stk) locsA jh hp1)) | none => Sum.inr none) = _
      rw [hR]
    have hGetSer : ∀ locsA stk, Jvm.stepInvokeStaticGeneric h
        ⟨91, .heapRef repoAddr :: stk, locsA, jh, hp1⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getFlexibleCellStateSerializer$p"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;" =
        .inl (some ⟨92, .ext (.flexibleSerializer 0) :: stk, locsA, jh, hp1⟩) := by
      intro locsA stk
      have hS := hh.stepInvokeStatic_base ⟨91, .heapRef repoAddr :: stk, locsA, jh, hp1⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getFlexibleCellStateSerializer$p"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;"
        (by decide) (by decide) (by decide) (by decide)
      have hR : jh.readField? (.heapRef repoAddr) "flexibleCellStateSerializer" = some (.ext (.flexibleSerializer 0)) := by
        rw [ps_readField?_of_get? hRepo.1]; rfl
      change h.stepInvokeStatic _ _ _ _ = _; rw [hS]
      change (match jh.readField? (.heapRef repoAddr) "flexibleCellStateSerializer" with
        | some v => Sum.inl (some (Jvm.JvmState.mk 92 (v :: stk) locsA jh hp1)) | none => Sum.inr none) = _
      rw [hR]
    have hCastCont : Jvm.evalCheckCast h jh "kotlin/coroutines/Continuation" (.heapRef fnAddr) =
        some (.heapRef fnAddr) := ps_evalCheckCast_heapRef hh.toPsBaseHookCompat hFn
    have hNeSuspDeser : Jvm.JvmVal.refEq? h.beqRefExt (.ext (.deserSuccess csId)) (.ext .coroutineSuspended)
        h.extDisjointFromHeap = some false := by rw [hh.beqRefExt_eq]; rfl
    have hCastDeser : Jvm.evalCheckCast h jhR "com/alexvanyo/composelife/model/DeserializationResult"
        (.ext (.deserSuccess csId)) = some (.ext (.deserSuccess csId)) :=
      ps_evalCheckCast_ext hh.toPsBaseHookCompat jhR _ _ _ rfl
    have hCastSucc : Jvm.evalCheckCast h jhS0 "com/alexvanyo/composelife/model/DeserializationResult$Successful"
        (.ext (.deserSuccess csId)) = some (.ext (.deserSuccess csId)) :=
      ps_evalCheckCast_ext hh.toPsBaseHookCompat jhS0 _ _ _ rfl
    have hInstSucc : Jvm.evalInstanceOf? h jhM1 "com/alexvanyo/composelife/model/DeserializationResult$Successful"
        (.ext (.deserSuccess csId)) = some true := by
      unfold Jvm.evalInstanceOf? Jvm.evalInstanceOf; rw [hh.checkInstanceOf_eq]; rfl
    have hGetId : ∀ locsA stk, Jvm.stepInvokeVirtualGeneric h ⟨136, .ext (.dbCellState rid) :: stk, locsA, jhM0, rfEnd.heap⟩
        "com/alexvanyo/composelife/database/CellState" "getId-isG24Hs" "()J" =
        .inl (some ⟨137, .i64 row.id :: stk, locsA, jhM0, rfEnd.heap⟩) := by
      intro locsA stk
      have hV := hh.stepInvokeVirtual_base ⟨136, .ext (.dbCellState rid) :: stk, locsA, jhM0, rfEnd.heap⟩
        "com/alexvanyo/composelife/database/CellState" "getId-isG24Hs" "()J"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
      change (match rfEnd.heap.getDbCellState? rid with
        | some r => Sum.inl (some (Jvm.JvmState.mk 137 (.i64 r.id :: stk) locsA jhM0 rfEnd.heap))
        | none => Sum.inr none) = _
      rw [hDb1]
    have hBoxId : ∀ locsA stk, Jvm.stepInvokeStaticGeneric h ⟨137, .i64 row.id :: stk, locsA, jhM0, rfEnd.heap⟩
        "com/alexvanyo/composelife/database/CellStateId" "box-impl" "(J)Lcom/alexvanyo/composelife/database/CellStateId;" =
        .inl (some ⟨138, .heapRef idBoxAddr :: stk, locsA, jhB, rfEnd.heap⟩) := by
      intro locsA stk
      have hS := hh.stepInvokeStatic_base ⟨137, .i64 row.id :: stk, locsA, jhM0, rfEnd.heap⟩
        "com/alexvanyo/composelife/database/CellStateId" "box-impl" "(J)Lcom/alexvanyo/composelife/database/CellStateId;"
        (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeStatic _ _ _ _ = _; rw [hS]
      change Sum.inl (some (Jvm.JvmState.mk 138 (.heapRef jhM0.objects.toList.length :: stk) locsA jhB rfEnd.heap)) = _
      have hL : jhM0.objects.toList.length = idBoxAddr := hSzM0
      rw [hL]
    have hGetName : ∀ locsA stk, Jvm.stepInvokeVirtualGeneric h ⟨140, .ext (.dbCellState rid) :: stk, locsA, jhB, rfEnd.heap⟩
        "com/alexvanyo/composelife/database/CellState" "getName" "()Ljava/lang/String;" =
        .inl (some ⟨141, psOptStrVal row.name :: stk, locsA, jhB, rfEnd.heap⟩) := by
      intro locsA stk
      have hV := hh.stepInvokeVirtual_base ⟨140, .ext (.dbCellState rid) :: stk, locsA, jhB, rfEnd.heap⟩
        "com/alexvanyo/composelife/database/CellState" "getName" "()Ljava/lang/String;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
      change (match rfEnd.heap.getDbCellState? rid with
        | some r => Sum.inl (some (Jvm.JvmState.mk 141 ((match r.name with | some s => .str s | none => .null) :: stk) locsA jhB rfEnd.heap))
        | none => Sum.inr none) = _
      rw [hDb1]; rfl
    have hGetDesc : ∀ locsA stk, Jvm.stepInvokeVirtualGeneric h ⟨143, .ext (.dbCellState rid) :: stk, locsA, jhB, rfEnd.heap⟩
        "com/alexvanyo/composelife/database/CellState" "getDescription" "()Ljava/lang/String;" =
        .inl (some ⟨144, psOptStrVal row.description :: stk, locsA, jhB, rfEnd.heap⟩) := by
      intro locsA stk
      have hV := hh.stepInvokeVirtual_base ⟨143, .ext (.dbCellState rid) :: stk, locsA, jhB, rfEnd.heap⟩
        "com/alexvanyo/composelife/database/CellState" "getDescription" "()Ljava/lang/String;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
      change (match rfEnd.heap.getDbCellState? rid with
        | some r => Sum.inl (some (Jvm.JvmState.mk 144 ((match r.description with | some s => .str s | none => .null) :: stk) locsA jhB rfEnd.heap))
        | none => Sum.inr none) = _
      rw [hDb1]; rfl
    have hGetGen : ∀ locsA stk, Jvm.stepInvokeVirtualGeneric h ⟨146, .ext (.dbCellState rid) :: stk, locsA, jhB, rfEnd.heap⟩
        "com/alexvanyo/composelife/database/CellState" "getGeneration" "()J" =
        .inl (some ⟨147, .i64 row.generation :: stk, locsA, jhB, rfEnd.heap⟩) := by
      intro locsA stk
      have hV := hh.stepInvokeVirtual_base ⟨146, .ext (.dbCellState rid) :: stk, locsA, jhB, rfEnd.heap⟩
        "com/alexvanyo/composelife/database/CellState" "getGeneration" "()J"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
      change (match rfEnd.heap.getDbCellState? rid with
        | some r => Sum.inl (some (Jvm.JvmState.mk 147 (.i64 r.generation :: stk) locsA jhB rfEnd.heap))
        | none => Sum.inr none) = _
      rw [hDb1]
    have hGetAuto : ∀ locsA stk, Jvm.stepInvokeVirtualGeneric h ⟨149, .ext (.dbCellState rid) :: stk, locsA, jhB, rfEnd.heap⟩
        "com/alexvanyo/composelife/database/CellState" "getWasAutosaved" "()Z" =
        .inl (some ⟨150, .i32 (if row.wasAutosaved then 1 else 0) :: stk, locsA, jhB, rfEnd.heap⟩) := by
      intro locsA stk
      have hV := hh.stepInvokeVirtual_base ⟨149, .ext (.dbCellState rid) :: stk, locsA, jhB, rfEnd.heap⟩
        "com/alexvanyo/composelife/database/CellState" "getWasAutosaved" "()Z"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
      change (match rfEnd.heap.getDbCellState? rid with
        | some r => Sum.inl (some (Jvm.JvmState.mk 150 (.i32 (if r.wasAutosaved then 1 else 0) :: stk) locsA jhB rfEnd.heap))
        | none => Sum.inr none) = _
      rw [hDb1]
    have hGetPc : ∀ locsA stk, Jvm.stepInvokeVirtualGeneric h ⟨152, .ext (.dbCellState rid) :: stk, locsA, jhB, rfEnd.heap⟩
        "com/alexvanyo/composelife/database/CellState" "getPatternCollectionId-jrR7N6I"
        "()Lcom/alexvanyo/composelife/database/PatternCollectionId;" =
        .inl (some ⟨153, .null :: stk, locsA, jhB, rfEnd.heap⟩) := by
      intro locsA stk
      have hV := hh.stepInvokeVirtual_base ⟨152, .ext (.dbCellState rid) :: stk, locsA, jhB, rfEnd.heap⟩
        "com/alexvanyo/composelife/database/CellState" "getPatternCollectionId-jrR7N6I"
        "()Lcom/alexvanyo/composelife/database/PatternCollectionId;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]
      change (match rfEnd.heap.getDbCellState? rid with
        | some r => match r.patternCollectionId with
          | none => Sum.inl (some (Jvm.JvmState.mk 153 (.null :: stk) locsA jhB rfEnd.heap))
          | some pcId =>
            let (addr, jh') := jhB.allocFast (.instance clsPatternCollectionId [("value", .i64 pcId)])
            Sum.inl (some (Jvm.JvmState.mk 153 (.heapRef addr :: stk) locsA jh' rfEnd.heap))
        | none => Sum.inr none) = _
      rw [hDb1]; dsimp only; rw [hNoPc]
    have hMdInit : ∀ locsA, Jvm.stepInvokeSpecialGeneric h
        ⟨154, [.null, .null, .i32 (if row.wasAutosaved then 1 else 0), .i64 row.generation,
               psOptStrVal row.description, psOptStrVal row.name, .heapRef idBoxAddr,
               .heapRef mdAddr, .heapRef mdAddr], locsA, jhB, rfEnd.heap⟩
        "com/alexvanyo/composelife/data/model/CellStateMetadata" "<init>"
        "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =
        .inl (some ⟨155, [.heapRef mdAddr], locsA, jhM1, rfEnd.heap⟩) := by
      intro locsA; change h.stepInvokeSpecial _ _ _ _ = _; rw [hh.stepInvokeSpecial_eq]; rfl
    have hGetSuccCs : ∀ locsA stk, Jvm.stepInvokeVirtualGeneric h
        ⟨165, .ext (.deserSuccess csId) :: stk, locsA, jhS0, rfEnd.heap⟩
        "com/alexvanyo/composelife/model/DeserializationResult$Successful" "getCellState"
        "()Lcom/alexvanyo/composelife/model/CellState;" =
        .inl (some ⟨166, .ext (.cellStateVal csId) :: stk, locsA, jhS0, rfEnd.heap⟩) := by
      intro locsA stk
      have hV := hh.stepInvokeVirtual_base ⟨165, .ext (.deserSuccess csId) :: stk, locsA, jhS0, rfEnd.heap⟩
        "com/alexvanyo/composelife/model/DeserializationResult$Successful" "getCellState"
        "()Lcom/alexvanyo/composelife/model/CellState;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hV]; rfl
    have hScsInit : ∀ locsA, Jvm.stepInvokeSpecialGeneric h
        ⟨167, [.heapRef mdAddr, .ext (.cellStateVal csId), .heapRef scsAddr, .heapRef scsAddr], locsA, jhS0, rfEnd.heap⟩
        "com/alexvanyo/composelife/data/model/SaveableCellState" "<init>"
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/data/model/CellStateMetadata;)V" =
        .inl (some ⟨168, [.heapRef scsAddr], locsA, jhS1, rfEnd.heap⟩) := by
      intro locsA; change h.stepInvokeSpecial _ _ _ _ = _; rw [hh.stepInvokeSpecial_eq]; rfl
    let locs1 : Nat → DataVal :=
      setLocal (setLocal (setLocal (setLocal locs0 10 (.ext .coroutineSuspended))
        2 (.str relPath)) 3 (.ext (.cellStateFormat fmtExt))) 5 (.ext (.okioPath fullPath))
    let locs2 : Nat → DataVal :=
      setLocal (setLocal (setLocal locs1 4 (.ext (.deserSuccess csId)))
        5 (.heapRef mdAddr)) 6 (.ext (.deserSuccess csId))
    refine ⟨locs2, ?_⟩
    change Jvm.runJvmResFast h (f0 + 97)
        CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog 0
        CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog
        ⟨0, [], locs0, jh, hp⟩ = _
    conv => lhs; arg 5; rw [ps_convert2_drop0]
    rw [Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_getSuspended hh),
      ps_step_astore, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL0_1,
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_throwOnFailure_unit hh),
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL0_0,
      ps_step_getfield hFn hSub rfl, ps_step_tableswitch_0,
      ps_convert2_drop7, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hL0_0,
      ps_step_getfield hFn hSub rfl, Jvm.runJvmResFast_invokevirtual_step h (hGetSerFile _),
      ps_step_astore, ps_step_getstatic (ps_getStatic?_eq_none_of_statics_nil hRepo.2 _ _) (hResFmtComp _),
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), hL0_0,
      ps_step_getfield hFn hSub rfl, Jvm.runJvmResFast_invokevirtual_step h (hGetExt _),
      Jvm.runJvmResFast_invokestatic_step h (hFromExt _), ps_step_astore,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
      Jvm.runJvmResFast_ifnonnull_branch h rfl,
      ps_convert2_drop77,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide),
      ps_setLocal_ne _ _ _ _ (by decide), hL0_0, ps_step_getfield hFn hSub rfl,
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_accessGetPersistedDataPath hh hRepo hLazy),
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
      Jvm.runJvmResFast_invokevirtual_step h (hResolve _), ps_step_astore,
      show setLocal (setLocal (setLocal (setLocal locs0 10 (.ext .coroutineSuspended))
        2 (.str relPath)) 3 (.ext (.cellStateFormat fmtExt))) 5 (.ext (.okioPath fullPath)) = locs1 from rfl,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_getfield hFn hSub rfl,
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_accessGetFileSystem hh hRepo),
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_getfield hFn hSub rfl, Jvm.runJvmResFast_invokestatic_step h (hGetDisp _ _),
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_getfield hFn hSub rfl, Jvm.runJvmResFast_invokestatic_step h (hGetSer _ _),
      ps_step_aload, show locs1 5 = .ext (.okioPath fullPath) by simp [locs1, setLocal],
      ps_step_aload, show locs1 3 = .ext (.cellStateFormat fmtExt) by simp [locs1, setLocal],
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_checkcast hCastCont,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_aload, show locs1 2 = .str relPath by simp [locs1, setLocal],
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_spilling hh), ps_step_putfield hFn hSub,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_aload, show locs1 3 = .ext (.cellStateFormat fmtExt) by simp [locs1, setLocal],
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_spilling hh), ps_step_putfield_set hFn hSub,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_aload, show locs1 5 = .ext (.okioPath fullPath) by simp [locs1, setLocal],
      Jvm.runJvmResFast_invokestatic_step h (ps_invokeStatic_spilling hh), ps_step_putfield_set hFn hSub,
      ps_step_aload, show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_iconst, ps_step_putfield_set hFn hSub,
      show jh.set fnAddr (.instance clsConvert2 f1) = jh1 from rfl,
      Jvm.runJvmResFast_invokestatic_step h (hCallRf _),
      ps_step_dup, ps_step_aload, show locs1 10 = .ext .coroutineSuspended by simp [locs1, setLocal],
      ps_step_if_acmpne_branch hNeSuspDeser,
      ps_convert2_drop130, ps_step_checkcast hCastDeser, ps_step_astore,
      ps_step_newClass hh.toPsBaseHookCompat,
      show jhR.objects.size = mdAddr from rfl,
      show (jhR.allocFast (.instance "com/alexvanyo/composelife/data/model/CellStateMetadata" [])).2 = jhM0 from rfl,
      ps_step_dup, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide),
      show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_getfield hFnM0 hSub rfl, Jvm.runJvmResFast_invokevirtual_step h (hGetId _ _),
      Jvm.runJvmResFast_invokestatic_step h (hBoxId _ _),
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide),
      show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_getfield hFnB hSub rfl, Jvm.runJvmResFast_invokevirtual_step h (hGetName _ _),
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide),
      show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_getfield hFnB hSub rfl, Jvm.runJvmResFast_invokevirtual_step h (hGetDesc _ _),
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide),
      show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_getfield hFnB hSub rfl, Jvm.runJvmResFast_invokevirtual_step h (hGetGen _ _),
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide),
      show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_getfield hFnB hSub rfl, Jvm.runJvmResFast_invokevirtual_step h (hGetAuto _ _),
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide),
      show locs1 0 = .heapRef fnAddr by simp [locs1, setLocal, hL0_0],
      ps_step_getfield hFnB hSub rfl, Jvm.runJvmResFast_invokevirtual_step h (hGetPc _ _),
      ps_step_aconstNull, Jvm.runJvmResFast_invokespecial_step h (hMdInit _),
      ps_step_astore, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
      ps_step_astore,
      show setLocal (setLocal (setLocal locs1 4 (.ext (.deserSuccess csId)))
        5 (.heapRef mdAddr)) 6 (.ext (.deserSuccess csId)) = locs2 from rfl,
      ps_step_aload, show locs2 6 = .ext (.deserSuccess csId) by simp [locs2, setLocal],
      ps_step_instanceof hInstSucc, Jvm.runJvmResFast_ifeq_fallthrough h (by rfl),
      ps_step_newClass hh.toPsBaseHookCompat,
      show jhM1.objects.size = scsAddr from hSzM1,
      show (jhM1.allocFast (.instance "com/alexvanyo/composelife/data/model/SaveableCellState" [])).2 = jhS0 from rfl,
      ps_step_dup, ps_step_aload, show locs2 4 = .ext (.deserSuccess csId) by simp [locs2, setLocal],
      ps_step_checkcast hCastSucc, Jvm.runJvmResFast_invokevirtual_step h (hGetSuccCs _ _),
      ps_step_aload, show locs2 5 = .heapRef mdAddr by simp [locs2, setLocal],
      Jvm.runJvmResFast_invokespecial_step h (hScsInit _),
      Jvm.runJvmResFast_goto, ps_convert2_drop181, ps_step_areturn]
  rcases hAux (psMidHooks wf rf) (ps_prune2Compat_psMidHooks wf rf)
    (fun _ => ps_midStepInvokeStatic_readFile hRfExec) with ⟨locsFin, hRun⟩
  have hSzS0 : jhS0.objects.size = mdAddr + 3 := by
    rw [hJhS0Eq]; generalize h0 : jhM1 = j0 at hSzM1 ⊢; rcases j0 with ⟨o, s⟩
    simp [Jvm.JvmHeap.alloc, hSzM1]
  have hSzS1 : jhS1.objects.size = mdAddr + 3 := by
    rw [hJhS1Eq]; generalize h0 : jhS0 = j0 at hSzS0 ⊢; rcases j0 with ⟨o, s⟩
    simp only [Jvm.JvmHeap.set]; split <;> simpa using hSzS0
  have hMdS1 : jhS1.get? mdAddr = some (.instance clsCellStateMetadata mdFields) := by
    have hNe : mdAddr ≠ scsAddr := by dsimp only [scsAddr]; omega
    rw [hJhS1Eq, Jvm.jvmHeap_get?_set_ne jhS0 _ hNe, hJhS0Eq, Jvm.jvmHeap_get?_alloc_old jhM1 _ (by omega)]
    exact hMd1
  have hBoxS1 : jhS1.get? idBoxAddr = some (.instance clsCellStateId [("value", .i64 row.id)]) := by
    have hNe1 : idBoxAddr ≠ scsAddr := by dsimp only [idBoxAddr, scsAddr]; omega
    have hNe2 : idBoxAddr ≠ mdAddr := by dsimp only [idBoxAddr]; omega
    have hLt1 : idBoxAddr < jhM1.objects.size := by dsimp only [idBoxAddr]; omega
    rw [hJhS1Eq, Jvm.jvmHeap_get?_set_ne jhS0 _ hNe1, hJhS0Eq, Jvm.jvmHeap_get?_alloc_old jhM1 _ hLt1,
      hJhM1Eq, Jvm.jvmHeap_get?_set_ne jhB _ hNe2]
    exact hBoxB
  have hRepoS1 : PsRepoOnJvmHeap jhS1 repoAddr := by
    have hRepoLtMd : repoAddr < mdAddr := by omega
    have hRepoNeScs : repoAddr ≠ scsAddr := by dsimp only [scsAddr]; omega
    have hRepoNeMd : repoAddr ≠ mdAddr := by omega
    refine ⟨?_, ?_⟩
    · rw [hJhS1Eq, Jvm.jvmHeap_get?_set_ne jhS0 _ hRepoNeScs, hJhS0Eq,
        Jvm.jvmHeap_get?_alloc_old jhM1 _ (by omega),
        hJhM1Eq, Jvm.jvmHeap_get?_set_ne jhB _ hRepoNeMd, hJhBEq,
        Jvm.jvmHeap_get?_alloc_old jhM0 _ (by omega),
        hJhM0Eq, Jvm.jvmHeap_get?_alloc_old jhR _ (by change repoAddr < mdAddr; omega),
        hRfGetOld repoAddr (by omega), Jvm.jvmHeap_get?_set_ne jh _ hNeRepoFn]
      exact hRepo.1
    · have hStM0 : jhM0.statics = [] := by rw [hJhM0Eq]; exact hRfSt
      have hStB : jhB.statics = [] := by rw [hJhBEq]; exact hStM0
      have hStM1 : jhM1.statics = [] := by
        rw [hJhM1Eq]; generalize h0 : jhB = j0 at hStB ⊢; rcases j0 with ⟨o, s⟩
        simp only [Jvm.JvmHeap.set]; split <;> exact hStB
      have hStS0 : jhS0.statics = [] := by rw [hJhS0Eq]; exact hStM1
      rw [hJhS1Eq]; generalize h0 : jhS0 = j0 at hStS0 ⊢; rcases j0 with ⟨o, s⟩
      simp only [Jvm.JvmHeap.set]; split <;> exact hStS0
  refine ⟨⟨181, [.heapRef scsAddr], locsFin, jhS1, rfEnd.heap⟩, scsAddr, idBoxAddr, srcLines', seqs',
    hRun, ?_, hRepoS1, by rw [hRfHp]; rfl⟩
  refine ⟨mdAddr, hScs1, hMdS1, ?_, fun a ha => by
    injection ha with hEq; subst hEq; change idBoxAddr < jhS1.objects.size; dsimp only [idBoxAddr]; omega⟩
  have hReadBox : jhS1.readField? (.heapRef idBoxAddr) "value" = some (.i64 row.id) := by
    rw [ps_readField?_of_get? hBoxS1]; rfl
  simp [getOptBoxedId?, hReadBox]

private theorem ps_convert_prog_def :
    CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog =
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "dispatchers" "Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;" ::
    .invokeinterface "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" "getIO" "()Lkotlin/coroutines/CoroutineContext;" ::
    .newClass "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" ::
    .dup :: .aload 1 :: .aload 0 :: .aconstNull ::
    .invokespecial "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "<init>" "(Lcom/alexvanyo/composelife/database/CellState;Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lkotlin/coroutines/Continuation;)V" ::
    .checkcast "kotlin/jvm/functions/Function2" ::
    .ldcStr "com.alexvanyo.composelife.data.CellStateRepositoryImpl" ::
    .ldcStr "convertCellStateToSaveableCellState" :: .ldcStr "CellStateRepositoryImpl.kt" ::
    .iconst 85 :: .iconst 4 :: .anewarray "java/lang/Object" ::
    .dup :: .iconst 0 :: .ldcStr "this" :: .aastore ::
    .dup :: .iconst 1 :: .aload 0 :: .aastore ::
    .dup :: .iconst 2 :: .ldcStr "cellState" :: .aastore ::
    .dup :: .iconst 3 :: .aload 1 :: .aastore ::
    .aload 2 ::
    .invokestatic "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation" "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" ::
    .invokestatic "kotlinx/coroutines/BuildersKt" "withContext" "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .areturn :: [] := by
  jvm_rfl

private theorem ps_convHooks_withContext_convert2 {wf rf af cf pf pc fnAddr : Nat}
    {ctx cont : DataVal} {rest : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} {fields : List (String × DataVal)}
    {rv : DataVal} {endSt : DataState}
    (hFn : jh.get? fnAddr = some (.instance clsConvert2 fields))
    (hRun : Jvm.runJvmResFast (psMidHooks wf rf) cf
        CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog 0
        CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh) = some (rv, endSt)) :
    let hConv : Jvm.JvmHooks DataExt DataHeap :=
      { psMidHooks wf rf with stepInvokeStatic := psRepoStepInvokeStatic wf rf af cf pf }
    Jvm.stepInvokeStaticGeneric hConv
      ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
      "kotlinx/coroutines/BuildersKt" "withContext"
      "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  dsimp only
  rw [show Jvm.stepInvokeStaticGeneric
        { psMidHooks wf rf with stepInvokeStatic := psRepoStepInvokeStatic wf rf af cf pf }
        ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
        "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      psRepoStepInvokeStatic wf rf af cf pf
        ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
        "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
      from rfl]
  unfold psRepoStepInvokeStatic
  simp only [hFn, clsConvert2, hRun]

private theorem ps_convert_exec {wf rf af cf pf repoAddr rid contAddr : Nat}
    {row : DbCellStateRec} {relPath : String} {fileRec : HeapFileRec}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hLazy : hp.lazyValues.find? (fun p => p.1 == 0) = some (0, .ext (.okioPath psBasePath)))
    (hDb : hp.getDbCellState? rid = some row)
    (hSerFile : row.serializedCellStateFile = some relPath)
    (hNoPc : row.patternCollectionId = none)
    (hFile : hp.findFile? (resolvePathStr psBasePath relPath) = some fileRec)
    (hNoFail : hp.deserFails = false)
    (hRfFuel : 85 ≤ rf)
    (hCfFuel : 105 ≤ cf) :
    let hConv : Jvm.JvmHooks DataExt DataHeap :=
      { psMidHooks wf rf with stepInvokeStatic := psRepoStepInvokeStatic wf rf af cf pf }
    let csId := hp.findCellStateByLines fileRec.lines
    let fullPath := resolvePathStr psBasePath relPath
    ∃ endSt scsAddr idBoxAddr srcLines' seqs',
      Jvm.runJvmResFast hConv 80
        CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog 0
        CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .ext (.dbCellState rid)), (2, .heapRef contAddr)] hp jh) =
        some (.heapRef scsAddr, endSt) ∧
      PsSaveableOnJvmHeap endSt.jvmHeap scsAddr csId (.heapRef idBoxAddr) (some row.id)
        row.name row.description row.generation row.wasAutosaved .null ∧
      PsRepoOnJvmHeap endSt.jvmHeap repoAddr ∧
      endSt.heap = { hp with
        pathLinks := (fullPath, psBasePath, relPath) :: hp.pathLinks
        nextSourceId := hp.nextSourceId + 1, sourceReadLines := srcLines'
        nextSeqId := hp.nextSeqId + 1, seqs := seqs' } := by
  dsimp only
  let hConv : Jvm.JvmHooks DataExt DataHeap :=
    { psMidHooks wf rf with stepInvokeStatic := psRepoStepInvokeStatic wf rf af cf pf }
  let fnAddr := jh.objects.size
  have hRepoLt := Jvm.jvmHeap_get?_some_lt hRepo.1
  have hNeRepoFn : repoAddr ≠ fnAddr := by omega
  let jh1 := (jh.allocFast (.instance clsConvert2 [])).2
  have hJh1Eq : jh1 = (jh.alloc (.instance clsConvert2 [])).2 := ps_allocFast_snd_eq_alloc _ _
  have hFn1 : jh1.get? fnAddr = some (.instance clsConvert2 []) := ps_allocFast_get?_self jh _
  let jh2 := jh1.setFast fnAddr (.instance clsConvert2
    [("$cellState", .ext (.dbCellState rid)), ("this$0", .heapRef repoAddr), ("label", .i32 0)])
  have hJh2Eq : jh2 = jh1.set fnAddr (.instance clsConvert2
      [("$cellState", .ext (.dbCellState rid)), ("this$0", .heapRef repoAddr), ("label", .i32 0)]) :=
    ps_setFast_eq_set _ _ _
  have hFn2 : jh2.get? fnAddr = some (.instance clsConvert2
      [("$cellState", .ext (.dbCellState rid)), ("this$0", .heapRef repoAddr), ("label", .i32 0)]) := by
    rw [hJh2Eq]; exact Jvm.jvmHeap_get?_set_self hFn1
  have hSz1 : jh1.objects.size = jh.objects.size + 1 := by
    rw [hJh1Eq]; rcases jh with ⟨o, s⟩; simp [Jvm.JvmHeap.alloc]
  have hSz2 : jh2.objects.size = jh.objects.size + 1 := by
    rw [hJh2Eq]; generalize h1 : jh1 = j1 at hSz1 ⊢; rcases j1 with ⟨o, s⟩
    simp only [Jvm.JvmHeap.set]; split <;> simpa using hSz1
  let arrAddr := jh2.objects.size
  let jh3 := (jh2.alloc (.objArray "java/lang/Object" (Array.replicate 4 (Jvm.JvmVal.null : DataVal)))).2
  have hArr3 : jh3.get? arrAddr = some (.objArray "java/lang/Object" (Array.replicate 4 (Jvm.JvmVal.null : DataVal))) :=
    Jvm.jvmHeap_get?_alloc_self jh2 _
  have hRepoNeArr : repoAddr ≠ arrAddr := by omega
  have hFnNeArr : fnAddr ≠ arrAddr := by omega
  have hPre34 : ∀ (h : Jvm.JvmHooks DataExt DataHeap) (hB : PsBaseHookCompat h),
      (∀ st, h.stepInvokeSpecial st
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "<init>"
        "(Lcom/alexvanyo/composelife/database/CellState;Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lkotlin/coroutines/Continuation;)V" =
      dataStepInvokeSpecial st
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "<init>"
        "(Lcom/alexvanyo/composelife/database/CellState;Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lkotlin/coroutines/Continuation;)V") →
      ∃ elemsFin,
        Jvm.runJvmResFast h 80
          CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog 0
          CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog
          (initDataJvmState [(0, .heapRef repoAddr), (1, .ext (.dbCellState rid)), (2, .heapRef contAddr)] hp jh) =
        Jvm.runJvmResFast h 46
          CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog 34
          [.invokestatic "kotlinx/coroutines/BuildersKt" "withContext" "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
           .areturn]
          ⟨34, [.heapRef contAddr, .heapRef fnAddr, .ext .coroutineContext],
            (initDataJvmState [(0, .heapRef repoAddr), (1, .ext (.dbCellState rid)), (2, .heapRef contAddr)] hp jh).locals,
            jh3.set arrAddr (.objArray "java/lang/Object" elemsFin), hp⟩ := by
    intro h hB hSp
    let locs := (initDataJvmState [(0, .heapRef repoAddr), (1, .ext (.dbCellState rid)), (2, .heapRef contAddr)] hp jh).locals
    have hL0 : locs 0 = .heapRef repoAddr := rfl
    have hL1 : locs 1 = .ext (.dbCellState rid) := rfl
    have hL2 : locs 2 = .heapRef contAddr := rfl
    have hSubRepo : (clsCellStateRepositoryImpl == "com/alexvanyo/composelife/data/CellStateRepositoryImpl" ||
        h.isSubtypeOf clsCellStateRepositoryImpl "com/alexvanyo/composelife/data/CellStateRepositoryImpl") = true := by
      rw [hB.isSubtypeOf_eq]; rfl
    have hGetIO : Jvm.stepInvokeInterfaceGeneric h ⟨2, [.ext (.dispatchers 0)], locs, jh, hp⟩
        "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" "getIO"
        "()Lkotlin/coroutines/CoroutineContext;" = .inl (some ⟨3, [.ext .coroutineContext], locs, jh, hp⟩) := by
      change h.stepInvokeInterface _ _ _ _ = _; rw [hB.stepInvokeInterface_eq]; rfl
    have hConvInit : Jvm.stepInvokeSpecialGeneric h
        ⟨8, [.null, .heapRef repoAddr, .ext (.dbCellState rid), .heapRef fnAddr, .heapRef fnAddr, .ext .coroutineContext],
          locs, jh1, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" "<init>"
        "(Lcom/alexvanyo/composelife/database/CellState;Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lkotlin/coroutines/Continuation;)V" =
        .inl (some ⟨9, [.heapRef fnAddr, .ext .coroutineContext], locs, jh2, hp⟩) := by
      change h.stepInvokeSpecial _ _ _ _ = _; rw [hSp]; rfl
    have hCastFn2 : Jvm.evalCheckCast h jh2 "kotlin/jvm/functions/Function2" (.heapRef fnAddr) =
        some (.heapRef fnAddr) := ps_evalCheckCast_heapRef hB hFn2
    have hCompatRepo : ∀ elemsX, Jvm.isArrayElemCompat h (jh3.set arrAddr (.objArray "java/lang/Object" elemsX))
        "java/lang/Object" (.heapRef repoAddr) = true := by
      intro elemsX
      have hg : (jh3.set arrAddr (.objArray "java/lang/Object" elemsX)).get? repoAddr =
          some (.instance clsCellStateRepositoryImpl psRepoFields) := by
        rw [Jvm.jvmHeap_get?_set_ne jh3 _ hRepoNeArr, Jvm.jvmHeap_get?_alloc_old jh2 _ (by omega),
          hJh2Eq, Jvm.jvmHeap_get?_set_ne jh1 _ hNeRepoFn, hJh1Eq, Jvm.jvmHeap_get?_alloc_old jh _ hRepoLt]
        exact hRepo.1
      simp [Jvm.isArrayElemCompat, hg]
    have hWrap : ∀ jhX, Jvm.stepInvokeStaticGeneric h
        ⟨33, [.heapRef contAddr, .heapRef arrAddr, .i32 85, .str "CellStateRepositoryImpl.kt",
              .str "convertCellStateToSaveableCellState", .str "com.alexvanyo.composelife.data.CellStateRepositoryImpl",
              .heapRef fnAddr, .ext .coroutineContext], locs, jhX, hp⟩
        "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation"
        "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" =
        .inl (some ⟨34, [.heapRef contAddr, .heapRef fnAddr, .ext .coroutineContext], locs, jhX, hp⟩) :=
      fun _ => rfl
    let elems0 := (Array.replicate 4 (Jvm.JvmVal.null : DataVal)).set (UInt32.toNat 0) (.str "this") (by decide)
    have hSz0 : elems0.size = 4 := by simp [elems0]
    obtain ⟨e1, hS1, hT1⟩ := ps_step_trace_local (h := h) (f := 56) (pc := 20) (pc0 := 20) (n := 4) (idx := 1) hArr3 hSz0 hL0 (hCompatRepo _)
    obtain ⟨e2, hS2, hT2⟩ := ps_step_trace_str (h := h) (f := 52) (pc := 24) (pc0 := 24) (n := 4) (idx := 2) (s := "cellState") hArr3 hS1
    obtain ⟨e3, _, hT3⟩ := ps_step_trace_local (h := h) (f := 48) (pc := 28) (pc0 := 28) (n := 4) (idx := 3) hArr3 hS2 hL1 rfl
    refine ⟨e3, ?_⟩
    change Jvm.runJvmResFast h 80
        CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog 0
        CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog ⟨0, [], locs, jh, hp⟩ = _
    conv => lhs; arg 5; rw [ps_convert_prog_def]
    rw [ps_step_aload, hL0, ps_step_getfield hRepo.1 hSubRepo rfl,
      Jvm.runJvmResFast_invokeinterface_step h hGetIO,
      ps_step_newClass hB,
      show (jh.allocFast (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" [])).2 = jh1 from rfl,
      ps_step_dup, ps_step_aload, hL1, ps_step_aload, hL0, ps_step_aconstNull,
      Jvm.runJvmResFast_invokespecial_step h hConvInit, ps_step_checkcast hCastFn2,
      ps_step_ldcStr, ps_step_ldcStr, ps_step_ldcStr, ps_step_iconst, ps_step_iconst,
      Jvm.runJvmResFast_anewarray h (by decide),
      show UInt32.toNat 4 = 4 from rfl,
      show (jh2.alloc (.objArray "java/lang/Object" (Array.replicate 4 (Jvm.JvmVal.null : DataVal)))).2 = jh3 from rfl,
      ps_step_dup, ps_step_iconst, ps_step_ldcStr,
      ps_step_aastore_obj (idx := 0) hArr3 (by decide) (by decide) rfl,
      show (Array.replicate 4 (Jvm.JvmVal.null : DataVal)).set (UInt32.toNat 0) (.str "this") (by decide) = elems0 from rfl,
      hT1, hT2, hT3, ps_step_aload, hL2, Jvm.runJvmResFast_invokestatic_step h (hWrap _)]
  have hBaseConv : PsBaseHookCompat hConv :=
    { isZero?_eq := rfl, checkCast_eq := rfl, isSubtypeOf_eq := rfl, checkInstanceOf_eq := rfl,
      beqRefExt_eq := rfl, extDisjoint_eq := rfl, resolveStatic_eq := rfl, stepNewClass_eq := rfl,
      stepInvokeInterface_eq := rfl, stepInvokeDynamic_eq := rfl, formatConcatArgExt_eq := rfl }
  rcases hPre34 hConv hBaseConv (fun _ => rfl) with ⟨elemsFin, hRunPre⟩
  let jh4 := jh3.set arrAddr (.objArray "java/lang/Object" elemsFin)
  have hFn4 : jh4.get? fnAddr = some (.instance clsConvert2
      [("$cellState", .ext (.dbCellState rid)), ("this$0", .heapRef repoAddr), ("label", .i32 0)]) := by
    rw [Jvm.jvmHeap_get?_set_ne jh3 _ hFnNeArr, Jvm.jvmHeap_get?_alloc_old jh2 _ (by omega)]; exact hFn2
  have hRepo4 : PsRepoOnJvmHeap jh4 repoAddr := by
    have hSt1 : jh1.statics = [] := by rw [hJh1Eq]; exact hRepo.2
    have hSt2 : jh2.statics = [] := by
      rw [hJh2Eq]; generalize h1 : jh1 = j1 at hSt1 ⊢; rcases j1 with ⟨o, s⟩
      simp only [Jvm.JvmHeap.set]; split <;> exact hSt1
    have hSt3 : jh3.statics = [] := hSt2
    refine ⟨?_, ?_⟩
    · rw [Jvm.jvmHeap_get?_set_ne jh3 _ hRepoNeArr, Jvm.jvmHeap_get?_alloc_old jh2 _ (by omega),
        hJh2Eq, Jvm.jvmHeap_get?_set_ne jh1 _ hNeRepoFn, hJh1Eq, Jvm.jvmHeap_get?_alloc_old jh _ hRepoLt]
      exact hRepo.1
    · change (jh3.set arrAddr _).statics = []
      generalize h3 : jh3 = j3 at hSt3 ⊢; rcases j3 with ⟨o, s⟩; simp only [Jvm.JvmHeap.set]; split <;> exact hSt3
  have hInner := ps_convert2_exec (wf := wf) (rf := rf) (cf := cf) hNeRepoFn hRepo4 hFn4
    hLazy hDb hSerFile hNoPc hFile hNoFail hRfFuel hCfFuel
  rcases hInner with ⟨innerEnd, scsAddr, idBoxAddr, srcLines', seqs', hInnerRun, hScsEnd, hRepoEnd, hHpEnd⟩
  have hRunPost :
      Jvm.runJvmResFast hConv 46
        CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog 34
        [.invokestatic "kotlinx/coroutines/BuildersKt" "withContext" "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
         .areturn]
        ⟨34, [.heapRef contAddr, .heapRef fnAddr, .ext .coroutineContext],
          (initDataJvmState [(0, .heapRef repoAddr), (1, .ext (.dbCellState rid)), (2, .heapRef contAddr)] hp jh).locals,
          jh4, hp⟩ =
      some (.heapRef scsAddr,
        ⟨35, [.heapRef scsAddr],
          (initDataJvmState [(0, .heapRef repoAddr), (1, .ext (.dbCellState rid)), (2, .heapRef contAddr)] hp jh).locals,
          innerEnd.jvmHeap, innerEnd.heap⟩) := by
    rw [Jvm.runJvmResFast_invokestatic_step hConv
        (ps_convHooks_withContext_convert2 (wf := wf) (rf := rf) (af := af) (cf := cf) (pf := pf) hFn4 hInnerRun),
      ps_step_areturn]
  exact ⟨⟨35, [.heapRef scsAddr],
      (initDataJvmState [(0, .heapRef repoAddr), (1, .ext (.dbCellState rid)), (2, .heapRef contAddr)] hp jh).locals,
      innerEnd.jvmHeap, innerEnd.heap⟩,
    scsAddr, idBoxAddr, srcLines', seqs', by rw [hRunPre, hRunPost], hScsEnd, hRepoEnd, hHpEnd⟩

private theorem ps_getAutosaved_drop0 :
    CellStateRepositoryImpl_getAutosavedCellState_prog =
    .aload 1 ::
    .instanceof "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1" ::
    .ifeq 18 ::
    CellStateRepositoryImpl_getAutosavedCellState_prog.drop 3 := by
  jvm_rfl

private theorem ps_getAutosaved_drop18 :
    CellStateRepositoryImpl_getAutosavedCellState_prog.drop 18 =
    .newClass "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1" ::
    .dup :: .aload 0 :: .aload 1 ::
    .invokespecial "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1" "<init>" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lkotlin/coroutines/Continuation;)V" ::
    .astore 4 :: .aload 4 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1" "result" "Ljava/lang/Object;" ::
    .astore 3 ::
    .invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;" ::
    .astore 5 :: .aload 4 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1" "label" "I" ::
    .tableswitch 0 [32, 46, 80] 88 ::
    CellStateRepositoryImpl_getAutosavedCellState_prog.drop 32 := by
  jvm_rfl

private theorem ps_getAutosaved_drop32 :
    CellStateRepositoryImpl_getAutosavedCellState_prog.drop 32 =
    .aload 3 :: .invokestatic "kotlin/ResultKt" "throwOnFailure" "(Ljava/lang/Object;)V" ::
    .aload 0 ::
    .getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "cellStateQueriesWrapper" "Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper;" ::
    .aload 4 :: .aload 4 :: .iconst 1 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1" "label" "I" ::
    .invokevirtual "com/alexvanyo/composelife/database/CellStateQueriesWrapper" "getMostRecentAutosavedCellState" "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .dup :: .aload 5 :: .if_acmpne 49 :: .aload 5 :: .areturn ::
    CellStateRepositoryImpl_getAutosavedCellState_prog.drop 46 := by
  jvm_rfl

private theorem ps_getAutosaved_drop49 :
    CellStateRepositoryImpl_getAutosavedCellState_prog.drop 49 =
    .checkcast "com/alexvanyo/composelife/database/CellState" :: .dup :: .ifnonnull 55 ::
    .pop :: .aconstNull :: .areturn ::
    CellStateRepositoryImpl_getAutosavedCellState_prog.drop 55 := by
  jvm_rfl

private theorem ps_getAutosaved_drop55 :
    CellStateRepositoryImpl_getAutosavedCellState_prog.drop 55 =
    .astore 2 :: .aload 2 ::
    .invokevirtual "com/alexvanyo/composelife/database/CellState" "getWasAutosaved" "()Z" ::
    .ifne 64 ::
    CellStateRepositoryImpl_getAutosavedCellState_prog.drop 59 := by
  jvm_rfl

private theorem ps_getAutosaved_drop64 :
    CellStateRepositoryImpl_getAutosavedCellState_prog.drop 64 =
    .aload 0 :: .aload 2 :: .aload 4 :: .aload 4 :: .aload 2 ::
    .invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1" "L$0" "Ljava/lang/Object;" ::
    .aload 4 :: .iconst 2 ::
    .putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1" "label" "I" ::
    .invokespecial "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "convertCellStateToSaveableCellState" "(Lcom/alexvanyo/composelife/database/CellState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .dup :: .aload 5 :: .if_acmpne 87 :: .aload 5 :: .areturn ::
    CellStateRepositoryImpl_getAutosavedCellState_prog.drop 80 := by
  jvm_rfl

private theorem ps_getAutosaved_drop87 :
    CellStateRepositoryImpl_getAutosavedCellState_prog.drop 87 =
    .areturn ::
    CellStateRepositoryImpl_getAutosavedCellState_prog.drop 88 := by
  jvm_rfl

private theorem ps_repoStepInvokeSpecial_convert {wf rf af cf pf pc : Nat}
    {self dbCs cont : DataVal} {rest : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} {rv : DataVal} {endSt : DataState}
    (hRun : Jvm.runJvmResFast
        { psMidHooks wf rf with stepInvokeStatic := psRepoStepInvokeStatic wf rf af cf pf } 80
        CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog 0
        CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog
        (initDataJvmState [(0, self), (1, dbCs), (2, cont)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeSpecialGeneric (psRepoHooks wf rf af cf pf)
      ⟨pc, cont :: dbCs :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "convertCellStateToSaveableCellState"
      "(Lcom/alexvanyo/composelife/database/CellState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  rw [show Jvm.stepInvokeSpecialGeneric (psRepoHooks wf rf af cf pf)
        ⟨pc, cont :: dbCs :: self :: rest, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "convertCellStateToSaveableCellState"
        "(Lcom/alexvanyo/composelife/database/CellState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      psRepoStepInvokeSpecial wf rf af cf pf
        ⟨pc, cont :: dbCs :: self :: rest, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "convertCellStateToSaveableCellState"
        "(Lcom/alexvanyo/composelife/database/CellState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
      from rfl]
  unfold psRepoStepInvokeSpecial
  simp only [hRun]

/-- Universal symbolic execution of the real lifted JVM bytecode
`CellStateRepositoryImpl.getAutosavedCellState` under `psRepoHooks`, recovering the exact
`SaveableCellState` of `psMostRecentAutosaved hp` from disk. -/
theorem ps_getAutosavedCellState_exec
    {wf rf af cf pf outerFuel repoAddr rid : Nat}
    {row : DbCellStateRec} {relPath : String} {fileRec : HeapFileRec}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hWf : PsHeapWellFormed hp)
    (hRecent : psMostRecentAutosaved hp = some (rid, row))
    (hSerFile : row.serializedCellStateFile = some relPath)
    (hNoPc : row.patternCollectionId = none)
    (hFile : hp.findFile? (resolvePathStr psBasePath relPath) = some fileRec)
    (hNoFail : hp.deserFails = false)
    (hRfFuel : 85 ≤ rf)
    (hCfFuel : 105 ≤ cf)
    (hOuterFuel : 52 ≤ outerFuel) :
    let csId := hp.findCellStateByLines fileRec.lines
    let fullPath := resolvePathStr psBasePath relPath
    ∃ endSt scsAddr idBoxAddr srcLines' seqs',
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) outerFuel
        CellStateRepositoryImpl_getAutosavedCellState_prog 0
        CellStateRepositoryImpl_getAutosavedCellState_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .ext (.continuation 0))] hp jh) =
        some (.heapRef scsAddr, endSt) ∧
      PsSaveableOnJvmHeap endSt.jvmHeap scsAddr csId (.heapRef idBoxAddr) (some row.id)
        row.name row.description row.generation true .null ∧
      PsRepoOnJvmHeap endSt.jvmHeap repoAddr ∧
      endSt.heap = { hp with
        pathLinks := (fullPath, psBasePath, relPath) :: hp.pathLinks
        nextSourceId := hp.nextSourceId + 1, sourceReadLines := srcLines'
        nextSeqId := hp.nextSeqId + 1, seqs := seqs' } := by
  dsimp only
  have hRowInAutos : (rid, row) ∈ hp.dbCellStates.filter (fun p => p.2.wasAutosaved) :=
    ps_mem_of_maxByCellStateId?_eq_some hRecent
  have hRowMem : (rid, row) ∈ hp.dbCellStates := (List.mem_filter.mp hRowInAutos).1
  have hWasAuto : row.wasAutosaved = true := (List.mem_filter.mp hRowInAutos).2
  have hDb : hp.getDbCellState? rid = some row := by
    have hFind : ∀ (db : List (Nat × DbCellStateRec)), (db.map Prod.fst).Nodup → (rid, row) ∈ db →
        db.find? (fun q => q.1 == rid) = some (rid, row) := by
      intro db hNodup hm
      induction db with
      | nil => cases hm
      | cons hd tl ih =>
        simp only [List.map_cons, List.nodup_cons] at hNodup
        rcases List.mem_cons.mp hm with rfl | htl
        · simp
        · have hne : (hd.1 == rid) = false := by
            apply beq_false_of_ne; intro heq; apply hNodup.1; rw [heq]
            exact List.mem_map.mpr ⟨(rid, row), htl, rfl⟩
          simp [hne, ih hNodup.2 htl]
    simp [DataHeap.getDbCellState?, hFind hp.dbCellStates hWf.dbKeysUnique hRowMem]
  let contAddr := jh.objects.size
  have hRepoLt := Jvm.jvmHeap_get?_some_lt hRepo.1
  have hNeRepoCont : repoAddr ≠ contAddr := by omega
  let jh1 := (jh.allocFast (.instance clsGetAutosaved1 [])).2
  have hJh1Eq : jh1 = (jh.alloc (.instance clsGetAutosaved1 [])).2 := ps_allocFast_snd_eq_alloc _ _
  have hCont1 : jh1.get? contAddr = some (.instance clsGetAutosaved1 []) := ps_allocFast_get?_self jh _
  let cInit : List (String × DataVal) :=
    [("this$0", .heapRef repoAddr), ("label", .i32 0), ("result", .ext .unit)]
  let jh2 := jh1.setFast contAddr (.instance clsGetAutosaved1 cInit)
  have hJh2Eq : jh2 = jh1.set contAddr (.instance clsGetAutosaved1 cInit) := ps_setFast_eq_set _ _ _
  have hCont2 : jh2.get? contAddr = some (.instance clsGetAutosaved1 cInit) := by
    rw [hJh2Eq]; exact Jvm.jvmHeap_get?_set_self hCont1
  let c1 : List (String × DataVal) := ("label", .i32 1) :: cInit.filter (fun p => p.1 != "label")
  let jh3 := jh2.set contAddr (.instance clsGetAutosaved1 c1)
  let c2 : List (String × DataVal) :=
    ("label", .i32 2) :: (("L$0", .null) :: c1.filter (fun p => p.1 != "L$0")).filter (fun p => p.1 != "label")
  let jh4 := jh2.set contAddr (.instance clsGetAutosaved1 c2)
  have hRepo2 : PsRepoOnJvmHeap jh2 repoAddr := by
    rw [hJh2Eq]
    exact ps_repoOnJvmHeap_set_ne (by rw [hJh1Eq]; exact ps_repoOnJvmHeap_alloc hRepo _) _ hNeRepoCont
  have hRepo4 : PsRepoOnJvmHeap jh4 repoAddr := ps_repoOnJvmHeap_set_ne hRepo2 _ hNeRepoCont
  have hConvRun := ps_convert_exec (wf := wf) (rf := rf) (af := af) (cf := cf) (pf := pf)
    (repoAddr := repoAddr) (rid := rid) (contAddr := contAddr) hRepo4 hWf.persistedPath hDb
    hSerFile hNoPc hFile hNoFail hRfFuel hCfFuel
  rcases hConvRun with ⟨convEnd, scsAddr, idBoxAddr, srcLines', seqs', hConvExec, hScsEnd, hRepoEnd, hHpEnd⟩
  have hAux : ∀ (h : Jvm.JvmHooks DataExt DataHeap) (hB : PsBaseHookCompat h),
      (∀ st, h.stepInvokeSpecial st
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1" "<init>"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lkotlin/coroutines/Continuation;)V" =
      dataStepInvokeSpecial st
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1" "<init>"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lkotlin/coroutines/Continuation;)V") →
      (∀ st, h.stepInvokeStatic st "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;" =
        dataStepInvokeStatic st "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;") →
      (∀ st, h.stepInvokeStatic st "kotlin/ResultKt" "throwOnFailure" "(Ljava/lang/Object;)V" =
        dataStepInvokeStatic st "kotlin/ResultKt" "throwOnFailure" "(Ljava/lang/Object;)V") →
      (∀ st, h.stepInvokeStatic st "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" =
        dataStepInvokeStatic st "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;") →
      (∀ st, h.stepInvokeVirtual st "com/alexvanyo/composelife/database/CellStateQueriesWrapper"
        "getMostRecentAutosavedCellState" "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
        dataStepInvokeVirtual st "com/alexvanyo/composelife/database/CellStateQueriesWrapper"
        "getMostRecentAutosavedCellState" "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") →
      (∀ st, h.stepInvokeVirtual st "com/alexvanyo/composelife/database/CellState" "getWasAutosaved" "()Z" =
        dataStepInvokeVirtual st "com/alexvanyo/composelife/database/CellState" "getWasAutosaved" "()Z") →
      (∀ locsA, Jvm.stepInvokeSpecialGeneric h
        ⟨74, [.heapRef contAddr, .ext (.dbCellState rid), .heapRef repoAddr], locsA, jh4, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "convertCellStateToSaveableCellState"
        "(Lcom/alexvanyo/composelife/database/CellState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
        .inl (some ⟨75, [.heapRef scsAddr], locsA, convEnd.jvmHeap, convEnd.heap⟩)) →
      ∃ locsFin,
        Jvm.runJvmResFast h outerFuel
          CellStateRepositoryImpl_getAutosavedCellState_prog 0
          CellStateRepositoryImpl_getAutosavedCellState_prog
          (initDataJvmState [(0, .heapRef repoAddr), (1, .ext (.continuation 0))] hp jh) =
        some (.heapRef scsAddr, ⟨87, [.heapRef scsAddr], locsFin, convEnd.jvmHeap, convEnd.heap⟩) := by
    intro h hB hSpInit hSuspS hThrowS hSpillS hGetRecentV hGetAutoV hCallConv
    haveI : Jvm.HasDefaultIsZero h := ⟨hB.isZero?_eq⟩
    obtain ⟨f0, rfl⟩ : ∃ f0, outerFuel = f0 + 51 := ⟨outerFuel - 51, by omega⟩
    let locs0 := (initDataJvmState [(0, .heapRef repoAddr), (1, .ext (.continuation 0))] hp jh).locals
    have hL0_0 : locs0 0 = .heapRef repoAddr := rfl
    have hL0_1 : locs0 1 = .ext (.continuation 0) := rfl
    have hInstFalse : Jvm.evalInstanceOf? h jh
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1"
        (.ext (.continuation 0)) = some false := by
      unfold Jvm.evalInstanceOf? Jvm.evalInstanceOf; rw [hB.checkInstanceOf_eq]; rfl
    have hSubCont : (clsGetAutosaved1 == "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1" ||
        h.isSubtypeOf clsGetAutosaved1 "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1") = true := by
      simp [clsGetAutosaved1]
    have hSubRepo : (clsCellStateRepositoryImpl == "com/alexvanyo/composelife/data/CellStateRepositoryImpl" ||
        h.isSubtypeOf clsCellStateRepositoryImpl "com/alexvanyo/composelife/data/CellStateRepositoryImpl") = true := by
      rw [hB.isSubtypeOf_eq]; rfl
    have hContInit : Jvm.stepInvokeSpecialGeneric h
        ⟨22, [.ext (.continuation 0), .heapRef repoAddr, .heapRef contAddr, .heapRef contAddr], locs0, jh1, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1" "<init>"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lkotlin/coroutines/Continuation;)V" =
        .inl (some ⟨23, [.heapRef contAddr], locs0, jh2, hp⟩) := by
      change h.stepInvokeSpecial _ _ _ _ = _; rw [hSpInit]; rfl
    have hSusp : ∀ locsA, Jvm.stepInvokeStaticGeneric h ⟨27, [], locsA, jh2, hp⟩
        "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;" =
        .inl (some ⟨28, [.ext .coroutineSuspended], locsA, jh2, hp⟩) := by
      intro locsA; change h.stepInvokeStatic _ _ _ _ = _; rw [hSuspS]; rfl
    have hThrow : ∀ locsA, Jvm.stepInvokeStaticGeneric h ⟨33, [.ext .unit], locsA, jh2, hp⟩
        "kotlin/ResultKt" "throwOnFailure" "(Ljava/lang/Object;)V" =
        .inl (some ⟨34, [], locsA, jh2, hp⟩) := by
      intro locsA; change h.stepInvokeStatic _ _ _ _ = _; rw [hThrowS]; rfl
    have hSpill : ∀ locsA stk v, Jvm.stepInvokeStaticGeneric h ⟨69, v :: stk, locsA, jh3, hp⟩
        "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable" "(Ljava/lang/Object;)Ljava/lang/Object;" =
        .inl (some ⟨70, .null :: stk, locsA, jh3, hp⟩) := by
      intro locsA stk v; change h.stepInvokeStatic _ _ _ _ = _; rw [hSpillS]; rfl
    have hGetRecent : ∀ locsA, Jvm.stepInvokeVirtualGeneric h
        ⟨40, [.heapRef contAddr, .ext (.cellStateQueriesWrapper 0)], locsA, jh3, hp⟩
        "com/alexvanyo/composelife/database/CellStateQueriesWrapper" "getMostRecentAutosavedCellState"
        "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
        .inl (some ⟨41, [.ext (.dbCellState rid)], locsA, jh3, hp⟩) := by
      intro locsA
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hGetRecentV]
      change (let ret : DataVal := match hp.mostRecentAutosaved? with | some (rid0, _) => .ext (.dbCellState rid0) | none => .null
        Sum.inl (some (Jvm.JvmState.mk 41 [ret] locsA jh3 hp))) = _
      have hLast : hp.mostRecentAutosaved? = some (rid, row) := hRecent
      dsimp only; rw [hLast]
    have hNeSuspDb : Jvm.JvmVal.refEq? h.beqRefExt (.ext (.dbCellState rid)) (.ext .coroutineSuspended)
        h.extDisjointFromHeap = some false := by rw [hB.beqRefExt_eq]; rfl
    have hNeSuspScs : Jvm.JvmVal.refEq? h.beqRefExt (.heapRef scsAddr) (.ext .coroutineSuspended)
        h.extDisjointFromHeap = some false := by rw [hB.extDisjoint_eq]; rfl
    have hCastDb : Jvm.evalCheckCast h jh3 "com/alexvanyo/composelife/database/CellState"
        (.ext (.dbCellState rid)) = some (.ext (.dbCellState rid)) :=
      ps_evalCheckCast_ext hB jh3 _ _ _ rfl
    have hGetAuto : ∀ locsA, Jvm.stepInvokeVirtualGeneric h ⟨57, [.ext (.dbCellState rid)], locsA, jh3, hp⟩
        "com/alexvanyo/composelife/database/CellState" "getWasAutosaved" "()Z" =
        .inl (some ⟨58, [.i32 1], locsA, jh3, hp⟩) := by
      intro locsA
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hGetAutoV]
      change (match hp.getDbCellState? rid with
        | some r => Sum.inl (some (Jvm.JvmState.mk 58 [.i32 (if r.wasAutosaved then 1 else 0)] locsA jh3 hp))
        | none => Sum.inr none) = _
      rw [hDb]; dsimp only; rw [hWasAuto]; rfl
    let locs1 : Nat → DataVal :=
      setLocal (setLocal (setLocal locs0 4 (.heapRef contAddr)) 3 (.ext .unit)) 5 (.ext .coroutineSuspended)
    let locs2 := setLocal locs1 2 (.ext (.dbCellState rid))
    refine ⟨locs2, ?_⟩
    change Jvm.runJvmResFast h (f0 + 51)
        CellStateRepositoryImpl_getAutosavedCellState_prog 0
        CellStateRepositoryImpl_getAutosavedCellState_prog ⟨0, [], locs0, jh, hp⟩ = _
    conv => lhs; arg 5; rw [ps_getAutosaved_drop0]
    rw [ps_step_aload, hL0_1, ps_step_instanceof hInstFalse, Jvm.runJvmResFast_ifeq_branch h (by rfl),
      ps_getAutosaved_drop18, ps_step_newClass hB,
      show (jh.allocFast (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1" [])).2 = jh1 from rfl,
      ps_step_dup, ps_step_aload, hL0_0, ps_step_aload, hL0_1,
      Jvm.runJvmResFast_invokespecial_step h hContInit, ps_step_astore,
      ps_step_aload, ps_setLocal_self, ps_step_getfield hCont2 hSubCont rfl, ps_step_astore,
      Jvm.runJvmResFast_invokestatic_step h (hSusp _), ps_step_astore,
      show setLocal (setLocal (setLocal locs0 4 (.heapRef contAddr)) 3 (.ext .unit)) 5 (.ext .coroutineSuspended) = locs1 from rfl,
      ps_step_aload, show locs1 4 = .heapRef contAddr by simp [locs1, setLocal],
      ps_step_getfield hCont2 hSubCont rfl, ps_step_tableswitch_0,
      ps_getAutosaved_drop32,
      ps_step_aload, show locs1 3 = .ext .unit by simp [locs1, setLocal],
      Jvm.runJvmResFast_invokestatic_step h (hThrow _),
      ps_step_aload, show locs1 0 = .heapRef repoAddr by simp [locs1, setLocal, hL0_0],
      ps_step_getfield hRepo2.1 hSubRepo rfl,
      ps_step_aload, show locs1 4 = .heapRef contAddr by simp [locs1, setLocal],
      ps_step_aload, show locs1 4 = .heapRef contAddr by simp [locs1, setLocal],
      ps_step_iconst, ps_step_putfield hCont2 hSubCont,
      show jh2.set contAddr (.instance clsGetAutosaved1 c1) = jh3 from rfl,
      Jvm.runJvmResFast_invokevirtual_step h (hGetRecent _),
      ps_step_dup, ps_step_aload, show locs1 5 = .ext .coroutineSuspended by simp [locs1, setLocal],
      ps_step_if_acmpne_branch hNeSuspDb,
      ps_getAutosaved_drop49, ps_step_checkcast hCastDb, ps_step_dup,
      Jvm.runJvmResFast_ifnonnull_branch h rfl,
      ps_getAutosaved_drop55, ps_step_astore,
      show setLocal locs1 2 (.ext (.dbCellState rid)) = locs2 from rfl,
      ps_step_aload, show locs2 2 = .ext (.dbCellState rid) by simp [locs2, setLocal],
      Jvm.runJvmResFast_invokevirtual_step h (hGetAuto _),
      Jvm.runJvmResFast_ifne_branch h (by rfl),
      ps_getAutosaved_drop64,
      ps_step_aload, show locs2 0 = .heapRef repoAddr by simp [locs2, locs1, setLocal, hL0_0],
      ps_step_aload, show locs2 2 = .ext (.dbCellState rid) by simp [locs2, setLocal],
      ps_step_aload, show locs2 4 = .heapRef contAddr by simp [locs2, locs1, setLocal],
      ps_step_aload, show locs2 4 = .heapRef contAddr by simp [locs2, locs1, setLocal],
      ps_step_aload, show locs2 2 = .ext (.dbCellState rid) by simp [locs2, setLocal],
      Jvm.runJvmResFast_invokestatic_step h (hSpill _ _ _),
      ps_step_putfield_set hCont2 hSubCont,
      ps_step_aload, show locs2 4 = .heapRef contAddr by simp [locs2, locs1, setLocal],
      ps_step_iconst, ps_step_putfield_set hCont2 hSubCont,
      show jh2.set contAddr (.instance clsGetAutosaved1 c2) = jh4 from rfl,
      Jvm.runJvmResFast_invokespecial_step h (hCallConv _),
      ps_step_dup, ps_step_aload, show locs2 5 = .ext .coroutineSuspended by simp [locs2, locs1, setLocal],
      ps_step_if_acmpne_branch hNeSuspScs,
      ps_getAutosaved_drop87, ps_step_areturn]
  have hBaseRepo : PsBaseHookCompat (psRepoHooks wf rf af cf pf) :=
    { isZero?_eq := rfl, checkCast_eq := rfl, isSubtypeOf_eq := rfl, checkInstanceOf_eq := rfl,
      beqRefExt_eq := rfl, extDisjoint_eq := rfl, resolveStatic_eq := rfl, stepNewClass_eq := rfl,
      stepInvokeInterface_eq := rfl, stepInvokeDynamic_eq := rfl, formatConcatArgExt_eq := rfl }
  rcases hAux (psRepoHooks wf rf af cf pf) hBaseRepo
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => ps_repoStepInvokeSpecial_convert hConvExec) with ⟨locsFin, hRun⟩
  exact ⟨⟨87, [.heapRef scsAddr], locsFin, convEnd.jvmHeap, convEnd.heap⟩,
    scsAddr, idBoxAddr, srcLines', seqs', hRun, by simpa [hWasAuto] using hScsEnd, hRepoEnd, hHpEnd⟩

/-! ### Master Theorem 3 (End-to-End Multi-Autosave → Prune → Restore Safety) -/

/-- **Master Theorem 3 (End-to-End Multi-Autosave → Prune → Restore Safety — Fresh `INSERT`s)**:
Starting from ANY well-formed database+filesystem state `hp0` with `NoDanglingFilePaths hp0`,
`hp0.deserFails = false`, and `hp0.nextCellStateId.toNat + 2 < 2 ^ 64`, executing the real lifted
JVM bytecode sequence:
1. `CellStateRepositoryImpl.autosaveCellState` (1st fresh insert: `id = null`, `scsAddr1` / `csId1`) → `st1`,
2. `CellStateRepositoryImpl.autosaveCellState` (2nd fresh insert: `id = null`, `scsAddr2` / `csId2`) → `st2`,
3. `CellStateRepositoryImpl.pruneUnusedAutosavedCellStates(maxAge)` → `st3` (which genuinely lists
   BOTH newly autosaved files inside `dir = "/data/AutosavedCellStates"` via `listOrNull` and
   retains them because their relative paths are returned by `getAutosavedCellStates`!),
4. `CellStateRepositoryImpl.getAutosavedCellState()` → `st4` (returning `.heapRef restoredScsAddr`)

guarantees:
- `NoDanglingFilePaths` holds at EVERY stage (`st1`, `st2`, `st3`, `st4`),
- `NoOrphanAutosaveFiles maxAge st3.heap` holds after pruning (all stale orphan autosave files removed),
- `MostRecentAutosaveRetained st2.heap st3.heap` and `PatternCollectionEntriesRetained st2.heap st3.heap` hold,
- `psPatternCollectionRows` is identically preserved across all four operations, and
- `getAutosavedCellState` (SQLite `ORDER BY id DESC LIMIT 1`) recovers the **EXACT** latest
  `SaveableCellState` (`csId2`, `some (hp0.nextCellStateId + 1)`, `name2?`, `desc2?`, `gen2`,
  `wasAutosaved = true`, `patternCollectionId = none`) with zero missing-file failures. -/
theorem autosave_then_prune_then_getAutosaved_exact_roundtrip
    {wf rf af cf pf repoAddr scsAddr1 scsAddr2 csId1 csId2 : Nat}
    {pcIdVal1 pcIdVal2 : DataVal}
    {name1? desc1? name2? desc2? : Option String}
    {gen1 gen2 maxAge : UInt64} {wasAuto1 wasAuto2 : Bool}
    {jh0 : Jvm.JvmHeap DataExt} {hp0 : DataHeap}
    (hRepo0 : PsRepoOnJvmHeap jh0 repoAddr)
    (hScs1 : PsSaveableOnJvmHeap jh0 scsAddr1 csId1 .null none name1? desc1? gen1 wasAuto1 pcIdVal1)
    (hScs2 : PsSaveableOnJvmHeap jh0 scsAddr2 csId2 .null none name2? desc2? gen2 wasAuto2 pcIdVal2)
    (hWf0 : PsHeapWellFormed hp0)
    (hNoDang0 : NoDanglingFilePaths hp0)
    (hCidNoOverflow : hp0.nextCellStateId.toNat + 2 < 2 ^ 64)
    (hNoFail0 : hp0.deserFails = false)
    (hRoundtrip2 : hp0.findCellStateByLines (hp0.getCellStateLines csId2) = csId2)
    (hNoNl1 : ∀ s ∈ hp0.getCellStateLines csId1, s ≠ "\n")
    (hNoNl2 : ∀ s ∈ hp0.getCellStateLines csId2, s ≠ "\n")
    (hLen1 : (hp0.getCellStateLines csId1).length < 2 ^ 31)
    (hLen2 : (hp0.getCellStateLines csId2).length < 2 ^ 31)
    (hLid0 : hp0.nextListId + 1 < 2 ^ 32)
    (hWfFuel1 : psWriteInnerFuel (hp0.getCellStateLines csId1).length ≤ wf)
    (hWfFuel2 : psWriteInnerFuel (hp0.getCellStateLines csId2).length ≤ wf)
    (hRfFuel : 85 ≤ rf)
    (hAfFuel : 92 ≤ af)
    (hCfFuel : 105 ≤ cf)
    (hPfFuel : psPruneInnerFuel hp0 + 440 ≤ pf) :
    let savedId2 : UInt64 := hp0.nextCellStateId + 1
    ∃ st1 st2 st3 st4 boxAddr1 boxAddr2 restoredScsAddr restoredIdBoxAddr,
      -- Step 1: 1st real lifted `autosaveCellState` (fresh insert)
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) 40
        CellStateRepositoryImpl_autosaveCellState_prog 0
        CellStateRepositoryImpl_autosaveCellState_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .heapRef scsAddr1), (2, .ext (.continuation 0))] hp0 jh0) =
        some (.heapRef boxAddr1, st1) ∧
      -- Step 2: 2nd real lifted `autosaveCellState` (fresh insert)
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) 40
        CellStateRepositoryImpl_autosaveCellState_prog 0
        CellStateRepositoryImpl_autosaveCellState_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .heapRef scsAddr2), (2, .ext (.continuation 0))]
          st1.heap st1.jvmHeap) =
        some (.heapRef boxAddr2, st2) ∧
      -- Step 3: real lifted `pruneUnusedAutosavedCellStates(maxAge)`
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) 40
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 maxAge), (3, .ext (.continuation 0))]
          st2.heap st2.jvmHeap) =
        some (.boxedBool true, st3) ∧
      -- Step 4: real lifted `getAutosavedCellState()`
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) 60
        CellStateRepositoryImpl_getAutosavedCellState_prog 0
        CellStateRepositoryImpl_getAutosavedCellState_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .ext (.continuation 0))]
          st3.heap st3.jvmHeap) =
        some (.heapRef restoredScsAddr, st4) ∧
      -- All integrity invariants hold across the entire pipeline
      NoDanglingFilePaths st1.heap ∧
      NoDanglingFilePaths st2.heap ∧
      NoDanglingFilePaths st3.heap ∧
      NoDanglingFilePaths st4.heap ∧
      NoOrphanAutosaveFiles maxAge st3.heap ∧
      MostRecentAutosaveRetained st2.heap st3.heap ∧
      PatternCollectionEntriesRetained st2.heap st3.heap ∧
      psPatternCollectionRows st4.heap = psPatternCollectionRows hp0 ∧
      -- Exact latest `SaveableCellState` recovered with zero missing-file failures
      PsSaveableOnJvmHeap st4.jvmHeap restoredScsAddr csId2 (.heapRef restoredIdBoxAddr)
        (some savedId2) name2? desc2? gen2 true .null := by
  dsimp only
  -- Step 1: 1st `autosaveCellState` (`id = null`)
  rcases ps_autosaveCellState_exec (wf := wf) (rf := rf) (af := af) (cf := cf) (pf := pf)
      (outerFuel := 40) hRepo0 hScs1 hWf0 hNoNl1 hLen1 hWfFuel1 hAfFuel (by decide) with
    ⟨st1, boxAddr1, seqs1, iters1, hRun1, _, hRepo1, hGet1, hSz1, hHp1⟩
  have hWf1 : PsHeapWellFormed st1.heap := by
    rw [hHp1]; exact ps_heapWellFormed_after_autosave_insert hWf0 (by omega) csId1 name1? desc1? gen1 seqs1 iters1
  have hNoDang1 : NoDanglingFilePaths st1.heap := by
    rcases autosaveCellState_preserves_noDanglingFilePaths (wf := wf) (rf := rf) (af := af)
        (cf := cf) (pf := pf) (outerFuel := 40) hRepo0 hScs1 hWf0 hNoDang0 (by omega) hNoNl1 hLen1
        hWfFuel1 hAfFuel (by decide) with ⟨st1', _, hRun1', _, _, _, hND1', _, _, _⟩
    have hEq : st1' = st1 := by
      have := Option.some.inj (hRun1'.symm.trans hRun1); exact (Prod.mk.inj this).2
    rw [← hEq]; exact hND1'
  have hScs2_on_st1 : PsSaveableOnJvmHeap st1.jvmHeap scsAddr2 csId2 .null none name2? desc2? gen2 wasAuto2 pcIdVal2 := by
    rcases hScs2 with ⟨mdAddr2, hS2, hM2, _, _⟩
    have hltS2 := Jvm.jvmHeap_get?_some_lt hS2
    have hltM2 := Jvm.jvmHeap_get?_some_lt hM2
    refine ⟨mdAddr2,
      by rw [hGet1 scsAddr2 hltS2]; exact hS2,
      by rw [hGet1 mdAddr2 hltM2]; exact hM2, rfl, fun _ ha => by cases ha⟩
  have hLines2Eq : st1.heap.getCellStateLines csId2 = hp0.getCellStateLines csId2 := by
    rw [hHp1]; rfl
  have hCid1NoOv : st1.heap.nextCellStateId.toNat + 1 < 2 ^ 64 := by
    rw [hHp1]; dsimp only [DataHeap.upsertDbCellState]
    change (hp0.nextCellStateId.toNat + 1) % 2 ^ 64 + 1 < 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  -- Step 2: 2nd `autosaveCellState` (`id = null`)
  rcases autosaveCellState_preserves_noDanglingFilePaths (wf := wf) (rf := rf) (af := af)
      (cf := cf) (pf := pf) (outerFuel := 40) hRepo1 hScs2_on_st1 hWf1 hNoDang1 hCid1NoOv
      (by rw [hLines2Eq]; exact hNoNl2) (by rw [hLines2Eq]; exact hLen2)
      (by rw [hLines2Eq]; exact hWfFuel2) hAfFuel (by decide) with
    ⟨st2, boxAddr2, hRun2, _, hRepo2, hWf2, hNoDang2, hPc2, hFile2, hRecent2⟩
  rcases ps_autosaveCellState_exec (wf := wf) (rf := rf) (af := af) (cf := cf) (pf := pf)
      (outerFuel := 40) hRepo1 hScs2_on_st1 hWf1
      (by rw [hLines2Eq]; exact hNoNl2) (by rw [hLines2Eq]; exact hLen2)
      (by rw [hLines2Eq]; exact hWfFuel2) hAfFuel (by decide) with
    ⟨st2', _, seqs2, iters2, hRun2', _, _, _, _, hHp2'⟩
  have hSt2Eq : st2 = st2' := by
    have := Option.some.inj (hRun2.symm.trans hRun2'); exact (Prod.mk.inj this).2
  have hHp2 := hHp2'
  rw [← hSt2Eq] at hHp2
  have hLid2 : st2.heap.nextListId + 1 < 2 ^ 32 := by rw [hHp2, hHp1]; exact hLid0
  have hFuel2 : psPruneInnerFuel st2.heap ≤ pf := by
    have hDbLen : st2.heap.dbCellStates.length = hp0.dbCellStates.length + 2 := by
      rw [hHp2, hHp1]; simp [DataHeap.upsertDbCellState]
    have hFilesLen1 : st1.heap.files.length ≤ hp0.files.length + 1 := by
      rw [hHp1]; dsimp only [DataHeap.upsertDbCellState]; simp only [List.length_cons]
      have := List.length_filter_le (fun (x : HeapFileRec) => x.path != s!"/data/AutosavedCellStates/uuid-{hp0.nextUuid}.rle") hp0.files
      omega
    have hFilesLen2 : st2.heap.files.length ≤ hp0.files.length + 2 := by
      rw [hHp2]; dsimp only [DataHeap.upsertDbCellState]; simp only [List.length_cons]
      have := List.length_filter_le (fun (x : HeapFileRec) => x.path != s!"/data/AutosavedCellStates/uuid-{st1.heap.nextUuid}.rle") st1.heap.files
      omega
    unfold psPruneInnerFuel at hPfFuel ⊢
    omega
  -- Step 3: `pruneUnusedAutosavedCellStates(maxAge)`
  rcases pruneUnusedAutosavedCellStates_preserves_noDanglingFilePaths (wf := wf) (rf := rf)
      (af := af) (cf := cf) (pf := pf) (outerFuel := 40) (maxAge := maxAge)
      hRepo2 hWf2 hNoDang2 hLid2 hFuel2 (by decide) with
    ⟨st3, hRun3, hRepo3, hWf3, hNoDang3, hNoOrph3, _⟩
  rcases pruneUnusedAutosavedCellStates_preserves_mostRecent_and_patternCollections (wf := wf) (rf := rf)
      (af := af) (cf := cf) (pf := pf) (outerFuel := 40) (maxAge := maxAge)
      hRepo2 hWf2 hLid2 hFuel2 (by decide) with
    ⟨st3', hRun3', _, _, _, hRecentRet3', hPcRet3'⟩
  have hSt3Eq : st3' = st3 := by
    have := Option.some.inj (hRun3'.symm.trans hRun3); exact (Prod.mk.inj this).2
  subst st3'
  -- Step 4: `getAutosavedCellState()` on `st3`
  let rel2 := s!"AutosavedCellStates/uuid-{st1.heap.nextUuid}.rle"
  let full2 := s!"/data/AutosavedCellStates/uuid-{st1.heap.nextUuid}.rle"
  have hCid1Eq : st1.heap.nextCellStateId = hp0.nextCellStateId + 1 := by rw [hHp1]; rfl
  let savedId2 : UInt64 := hp0.nextCellStateId + 1
  let row2 : DbCellStateRec := {
    id := savedId2, name := name2?, description := desc2?, formatExtension := some "rle",
    serializedCellState := none, serializedCellStateFile := some rel2,
    generation := gen2, wasAutosaved := true, patternCollectionId := none }
  have hRecent2' : psMostRecentAutosaved st2.heap = some (st1.heap.nextDbCellStateRef, row2) := by
    simpa [hCid1Eq, row2, savedId2, rel2] using hRecent2
  have hRecent3 : psMostRecentAutosaved st3.heap = some (st1.heap.nextDbCellStateRef, row2) := by
    rw [hRecentRet3'.1]; exact hRecent2'
  have hFile3 : st3.heap.findFile? (resolvePathStr psBasePath rel2) =
      some { path := full2, lines := hp0.getCellStateLines csId2,
             dir := psAutosaveDir, relPath := s!"uuid-{st1.heap.nextUuid}.rle",
             lastModMs? := some st1.heap.clockNowMs } := by
    rw [hRecentRet3'.2 st1.heap.nextDbCellStateRef row2 rel2 hRecent2' rfl]
    rw [ps_resolve_autosave_path st1.heap.nextUuid]
    simpa [hLines2Eq, full2] using hFile2
  have hNoFail3 : st3.heap.deserFails = false := by
    rcases ps_pruneUnusedAutosavedCellStates_exec (wf := wf) (rf := rf) (af := af) (cf := cf)
        (pf := pf) (outerFuel := 40) (maxAge := maxAge) hRepo2 hWf2 hLid2 hFuel2 (by decide) with
      ⟨st3'', _, _, _, _, _, hRun3'', _, hHp3''⟩
    have hEq : st3 = st3'' := by
      have := Option.some.inj (hRun3.symm.trans hRun3''); exact (Prod.mk.inj this).2
    rw [hEq, hHp3'', hHp2, hHp1]; exact hNoFail0
  have hRoundtrip3 : st3.heap.findCellStateByLines (hp0.getCellStateLines csId2) = csId2 := by
    rcases ps_pruneUnusedAutosavedCellStates_exec (wf := wf) (rf := rf) (af := af) (cf := cf)
        (pf := pf) (outerFuel := 40) (maxAge := maxAge) hRepo2 hWf2 hLid2 hFuel2 (by decide) with
      ⟨st3'', _, _, _, _, _, hRun3'', _, hHp3''⟩
    have hEq : st3 = st3'' := by
      have := Option.some.inj (hRun3.symm.trans hRun3''); exact (Prod.mk.inj this).2
    rw [hEq, hHp3'', hHp2, hHp1]; exact hRoundtrip2
  rcases ps_getAutosavedCellState_exec (wf := wf) (rf := rf) (af := af) (cf := cf) (pf := pf)
      (outerFuel := 60) hRepo3 hWf3 hRecent3 rfl rfl hFile3 hNoFail3 hRfFuel hCfFuel (by decide) with
    ⟨st4, restoredScsAddr, restoredIdBoxAddr, srcLines4, seqs4, hRun4, hScs4, _, hHp4⟩
  refine ⟨st1, st2, st3, st4, boxAddr1, boxAddr2, restoredScsAddr, restoredIdBoxAddr,
    hRun1, hRun2, hRun3, hRun4, hNoDang1, hNoDang2, hNoDang3, ?_, hNoOrph3, hRecentRet3', hPcRet3', ?_, ?_⟩
  · -- NoDanglingFilePaths st4.heap (`getAutosavedCellState` never touches `dbCellStates` or `files`)
    intro entry hRow rp hCol
    rw [hHp4] at hRow ⊢
    exact hNoDang3 entry hRow rp hCol
  · -- `psPatternCollectionRows` preserved across all 4 steps
    have hPc1 : psPatternCollectionRows st1.heap = psPatternCollectionRows hp0 := by
      rw [hHp1]; simp [psPatternCollectionRows, DataHeap.upsertDbCellState, List.filter_append]
    rw [show psPatternCollectionRows st4.heap = psPatternCollectionRows st3.heap by rw [hHp4]; rfl,
      hPcRet3'.1, hPc2, hPc1]
  · -- Exact latest `SaveableCellState` recovered
    simpa [hRoundtrip3, row2, savedId2] using hScs4

/-- **Master Theorem 3b (End-to-End `UPDATE` Existing Max-ID Autosave → Prune → Restore Safety)**:
Starting from ANY well-formed database+filesystem state `hp0` where `(targetRid, oldRow)` is the
current max-id autosaved non-pattern-collection row (`psMostRecentAutosaved hp0 = some (targetRid, oldRow)`
and `oldRow.patternCollectionId = none`), executing:
1. `CellStateRepositoryImpl.autosaveCellState` with `id = some oldRow.id` (SQLite `UPDATE` in-place),
2. `CellStateRepositoryImpl.pruneUnusedAutosavedCellStates(maxAge)` (which genuinely inspects the
   newly written file in `dir = "/data/AutosavedCellStates"` and retains it while cleaning any
   stale superseded/orphan autosave files),
3. `CellStateRepositoryImpl.getAutosavedCellState()`
preserves `NoDanglingFilePaths`, `NoOrphanAutosaveFiles maxAge`, `MostRecentAutosaveRetained`,
`PatternCollectionEntriesRetained`, and recovers the **EXACT** updated `SaveableCellState`! -/
theorem autosave_update_then_prune_then_getAutosaved_roundtrip
    {wf rf af cf pf repoAddr scsAddr csId targetRid : Nat}
    {idVal pcIdVal : DataVal} {oldRow : DbCellStateRec}
    {name? desc? : Option String} {gen maxAge : UInt64} {wasAuto : Bool}
    {jh0 : Jvm.JvmHeap DataExt} {hp0 : DataHeap}
    (hRepo0 : PsRepoOnJvmHeap jh0 repoAddr)
    (hScs : PsSaveableOnJvmHeap jh0 scsAddr csId idVal (some oldRow.id) name? desc? gen wasAuto pcIdVal)
    (hWf0 : PsHeapWellFormed hp0)
    (hNoDang0 : NoDanglingFilePaths hp0)
    (hRecent0 : psMostRecentAutosaved hp0 = some (targetRid, oldRow))
    (hNotPc0 : oldRow.patternCollectionId = none)
    (hNoFail0 : hp0.deserFails = false)
    (hRoundtrip : hp0.findCellStateByLines (hp0.getCellStateLines csId) = csId)
    (hNoNl : ∀ s ∈ hp0.getCellStateLines csId, s ≠ "\n")
    (hLen : (hp0.getCellStateLines csId).length < 2 ^ 31)
    (hLid0 : hp0.nextListId + 1 < 2 ^ 32)
    (hWfFuel : psWriteInnerFuel (hp0.getCellStateLines csId).length ≤ wf)
    (hRfFuel : 85 ≤ rf)
    (hAfFuel : 92 ≤ af)
    (hCfFuel : 105 ≤ cf)
    (hPfFuel : psPruneInnerFuel hp0 + 180 ≤ pf) :
    ∃ st1 st2 st3 boxAddr restoredScsAddr restoredIdBoxAddr,
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) 40
        CellStateRepositoryImpl_autosaveCellState_prog 0
        CellStateRepositoryImpl_autosaveCellState_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .heapRef scsAddr), (2, .ext (.continuation 0))] hp0 jh0) =
        some (.heapRef boxAddr, st1) ∧
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) 40
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 maxAge), (3, .ext (.continuation 0))]
          st1.heap st1.jvmHeap) =
        some (.boxedBool true, st2) ∧
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) 60
        CellStateRepositoryImpl_getAutosavedCellState_prog 0
        CellStateRepositoryImpl_getAutosavedCellState_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .ext (.continuation 0))]
          st2.heap st2.jvmHeap) =
        some (.heapRef restoredScsAddr, st3) ∧
      NoDanglingFilePaths st1.heap ∧
      NoDanglingFilePaths st2.heap ∧
      NoDanglingFilePaths st3.heap ∧
      NoOrphanAutosaveFiles maxAge st2.heap ∧
      MostRecentAutosaveRetained st1.heap st2.heap ∧
      PatternCollectionEntriesRetained st1.heap st2.heap ∧
      psPatternCollectionRows st3.heap = psPatternCollectionRows hp0 ∧
      PsSaveableOnJvmHeap st3.jvmHeap restoredScsAddr csId (.heapRef restoredIdBoxAddr)
        (some oldRow.id) name? desc? gen true .null := by
  have hInAutos : (targetRid, oldRow) ∈ hp0.dbCellStates.filter (fun p => p.2.wasAutosaved) :=
    ps_mem_of_maxByCellStateId?_eq_some hRecent0
  have hTargetMem : (targetRid, oldRow) ∈ hp0.dbCellStates := (List.mem_filter.mp hInAutos).1
  have hTargetAuto : oldRow.wasAutosaved = true := (List.mem_filter.mp hInAutos).2
  rcases autosaveCellState_update_existing_preserves_invariants (wf := wf) (rf := rf) (af := af)
      (cf := cf) (pf := pf) (outerFuel := 40) hRepo0 hScs hWf0 hNoDang0 hTargetMem rfl hTargetAuto
      hNotPc0 hNoNl hLen hWfFuel hAfFuel (by decide) with
    ⟨st1, boxAddr, hRun1, _, hRepo1, hWf1, hNoDang1, hPc1, hFile1, _, hRecent1⟩
  rcases ps_autosaveCellState_exec (wf := wf) (rf := rf) (af := af) (cf := cf) (pf := pf)
      (outerFuel := 40) hRepo0 hScs hWf0 hNoNl hLen hWfFuel hAfFuel (by decide) with
    ⟨st1', _, _, _, hRun1', _, _, _, _, hHp1'⟩
  have hSt1Eq : st1 = st1' := by
    have := Option.some.inj (hRun1.symm.trans hRun1'); exact (Prod.mk.inj this).2
  have hHp1 := hHp1'
  rw [← hSt1Eq] at hHp1
  have hLid1 : st1.heap.nextListId + 1 < 2 ^ 32 := by rw [hHp1]; exact hLid0
  have hFuel1 : psPruneInnerFuel st1.heap ≤ pf := by
    have hDbLen : st1.heap.dbCellStates.length = hp0.dbCellStates.length := by
      rw [hHp1]; simp [DataHeap.upsertDbCellState]
    have hFilesLen : st1.heap.files.length ≤ hp0.files.length + 1 := by
      rw [hHp1]; dsimp only [DataHeap.upsertDbCellState]; simp only [List.length_cons]
      have := List.length_filter_le (fun (x : HeapFileRec) => x.path != s!"/data/AutosavedCellStates/uuid-{hp0.nextUuid}.rle") hp0.files
      omega
    unfold psPruneInnerFuel at hPfFuel ⊢
    omega
  rcases pruneUnusedAutosavedCellStates_preserves_noDanglingFilePaths (wf := wf) (rf := rf)
      (af := af) (cf := cf) (pf := pf) (outerFuel := 40) (maxAge := maxAge)
      hRepo1 hWf1 hNoDang1 hLid1 hFuel1 (by decide) with
    ⟨st2, hRun2, hRepo2, hWf2, hNoDang2, hNoOrph2, _⟩
  rcases pruneUnusedAutosavedCellStates_preserves_mostRecent_and_patternCollections (wf := wf) (rf := rf)
      (af := af) (cf := cf) (pf := pf) (outerFuel := 40) (maxAge := maxAge)
      hRepo1 hWf1 hLid1 hFuel1 (by decide) with
    ⟨st2', hRun2', _, _, _, hRecentRet2', hPcRet2'⟩
  have hSt2Eq : st2' = st2 := by
    have := Option.some.inj (hRun2'.symm.trans hRun2); exact (Prod.mk.inj this).2
  subst st2'
  let rel1 := s!"AutosavedCellStates/uuid-{hp0.nextUuid}.rle"
  let full1 := s!"/data/AutosavedCellStates/uuid-{hp0.nextUuid}.rle"
  let updatedRow : DbCellStateRec := {
    id := oldRow.id, name := name?, description := desc?, formatExtension := some "rle",
    serializedCellState := none, serializedCellStateFile := some rel1,
    generation := gen, wasAutosaved := true, patternCollectionId := none }
  have hRecent1' : psMostRecentAutosaved st1.heap = some (targetRid, updatedRow) := by
    rw [hRecent1, hRecent0]
    dsimp only [Option.map]
    rw [beq_self_eq_true]
    rfl
  have hRecent2 : psMostRecentAutosaved st2.heap = some (targetRid, updatedRow) := by
    rw [hRecentRet2'.1]; exact hRecent1'
  have hFile2 : st2.heap.findFile? (resolvePathStr psBasePath rel1) =
      some { path := full1, lines := hp0.getCellStateLines csId,
             dir := psAutosaveDir, relPath := s!"uuid-{hp0.nextUuid}.rle",
             lastModMs? := some hp0.clockNowMs } := by
    rw [hRecentRet2'.2 targetRid updatedRow rel1 hRecent1' rfl]
    rw [ps_resolve_autosave_path hp0.nextUuid]
    exact hFile1
  have hNoFail2 : st2.heap.deserFails = false := by
    rcases ps_pruneUnusedAutosavedCellStates_exec (wf := wf) (rf := rf) (af := af) (cf := cf)
        (pf := pf) (outerFuel := 40) (maxAge := maxAge) hRepo1 hWf1 hLid1 hFuel1 (by decide) with
      ⟨st2'', _, _, _, _, _, hRun2'', _, hHp2''⟩
    have hEq : st2 = st2'' := by
      have := Option.some.inj (hRun2.symm.trans hRun2''); exact (Prod.mk.inj this).2
    rw [hEq, hHp2'', hHp1]; exact hNoFail0
  have hRoundtrip2 : st2.heap.findCellStateByLines (hp0.getCellStateLines csId) = csId := by
    rcases ps_pruneUnusedAutosavedCellStates_exec (wf := wf) (rf := rf) (af := af) (cf := cf)
        (pf := pf) (outerFuel := 40) (maxAge := maxAge) hRepo1 hWf1 hLid1 hFuel1 (by decide) with
      ⟨st2'', _, _, _, _, _, hRun2'', _, hHp2''⟩
    have hEq : st2 = st2'' := by
      have := Option.some.inj (hRun2.symm.trans hRun2''); exact (Prod.mk.inj this).2
    rw [hEq, hHp2'', hHp1]; exact hRoundtrip
  rcases ps_getAutosavedCellState_exec (wf := wf) (rf := rf) (af := af) (cf := cf) (pf := pf)
      (outerFuel := 60) hRepo2 hWf2 hRecent2 rfl rfl hFile2 hNoFail2 hRfFuel hCfFuel (by decide) with
    ⟨st3, restoredScsAddr, restoredIdBoxAddr, _, _, hRun3, hScs3, _, hHp3⟩
  refine ⟨st1, st2, st3, boxAddr, restoredScsAddr, restoredIdBoxAddr,
    hRun1, hRun2, hRun3, hNoDang1, hNoDang2, ?_, hNoOrph2, hRecentRet2', hPcRet2', ?_, ?_⟩
  · intro entry hRow rp hCol; rw [hHp3] at hRow ⊢; exact hNoDang2 entry hRow rp hCol
  · rw [show psPatternCollectionRows st3.heap = psPatternCollectionRows st2.heap by rw [hHp3]; rfl,
      hPcRet2'.1, hPc1]
  · simpa [hRoundtrip2, updatedRow] using hScs3

/-! ### Concrete Non-Vacuity Witness (Instantiating Master Theorem 3) -/

/-- Concrete end-to-end non-vacuity witness instantiating
`autosave_then_prune_then_getAutosaved_exact_roundtrip` at fuels
(`wf = 350`, `rf = 260`, `af = 200`, `cf = 260`, `pf = 1500`):
Starting with an existing pattern-collection entry (`patternCollectionId = some 7`, file at
`/data/PatternCollections/glider.rle`) PLUS an unreferenced stale orphan autosave file
(`/data/AutosavedCellStates/stale.rle`, older than `maxAge = 1000`), executing:
1. real lifted `autosaveCellState` (1st save: `csId = 1`, gen `10`),
2. real lifted `autosaveCellState` (2nd save: `csId = 2`, gen `20`),
3. real lifted `pruneUnusedAutosavedCellStates(1000)` (which genuinely iterates over BOTH newly
   autosaved files in `dir = "/data/AutosavedCellStates"` AND `stale.rle`, deleting ONLY `stale.rle`!),
4. real lifted `getAutosavedCellState()`
succeeds with zero dangling file paths, zero orphan stale autosave files, preserved pattern
collection entry, and exact `SaveableCellState` recovery (`csId = 2`, `id = some 101`, `gen = 20`,
`wasAutosaved = true`)! -/
theorem concrete_autosave_prune_restore_witness :
    let hp0 : DataHeap := {
      nextCellStateId := 100
      nextDbCellStateRef := 1
      dbCellStates := [(0, {
        id := 10, name := some "Glider", description := some "Classic",
        formatExtension := some "rle", serializedCellState := none,
        serializedCellStateFile := some "PatternCollections/glider.rle",
        generation := 0, wasAutosaved := false, patternCollectionId := some 7 })]
      files := [
        { path := "/data/PatternCollections/glider.rle", lines := ["bo$2bo$3o!"],
          dir := "/data/PatternCollections", relPath := "PatternCollections/glider.rle",
          lastModMs? := some 100 },
        { path := "/data/AutosavedCellStates/stale.rle", lines := ["old"],
          dir := "/data/AutosavedCellStates", relPath := "AutosavedCellStates/stale.rle",
          lastModMs? := some 500 }]
      cellStateLines := [(1, ["o!"]), (2, ["3o!"])]
      lazyValues := [(0, .ext (.okioPath "/data"))]
      clockNowMs := 5000
      nextUuid := 1
    }
    let jh0 : Jvm.JvmHeap DataExt :=
      let (md1, j1) := mkCellStateRepoJvmHeap.alloc (.instance clsCellStateMetadata
        [("id", .null), ("name", .str "First"), ("description", .null),
         ("generation", .i64 10), ("wasAutosaved", .i32 0), ("patternCollectionId", .null)])
      let (_, j2) := j1.alloc (.instance clsSaveableCellState
        [("cellState", .ext (.cellStateVal 1)), ("cellStateMetadata", .heapRef md1)])
      let (md2, j3) := j2.alloc (.instance clsCellStateMetadata
        [("id", .null), ("name", .str "Latest"), ("description", .str "Gen20"),
         ("generation", .i64 20), ("wasAutosaved", .i32 0), ("patternCollectionId", .null)])
      (j3.alloc (.instance clsSaveableCellState
        [("cellState", .ext (.cellStateVal 2)), ("cellStateMetadata", .heapRef md2)])).2
    ∃ st1 st2 st3 st4 b1 b2 scsOut idBoxOut,
      Jvm.runJvmResFast (psRepoHooks 350 260 200 260 1500) 40
        CellStateRepositoryImpl_autosaveCellState_prog 0
        CellStateRepositoryImpl_autosaveCellState_prog
        (initDataJvmState [(0, .heapRef 0), (1, .heapRef 2), (2, .ext (.continuation 0))] hp0 jh0) =
        some (.heapRef b1, st1) ∧
      Jvm.runJvmResFast (psRepoHooks 350 260 200 260 1500) 40
        CellStateRepositoryImpl_autosaveCellState_prog 0
        CellStateRepositoryImpl_autosaveCellState_prog
        (initDataJvmState [(0, .heapRef 0), (1, .heapRef 4), (2, .ext (.continuation 0))]
          st1.heap st1.jvmHeap) =
        some (.heapRef b2, st2) ∧
      Jvm.runJvmResFast (psRepoHooks 350 260 200 260 1500) 40
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
        (initDataJvmState [(0, .heapRef 0), (1, .i64 1000), (3, .ext (.continuation 0))]
          st2.heap st2.jvmHeap) =
        some (.boxedBool true, st3) ∧
      Jvm.runJvmResFast (psRepoHooks 350 260 200 260 1500) 60
        CellStateRepositoryImpl_getAutosavedCellState_prog 0
        CellStateRepositoryImpl_getAutosavedCellState_prog
        (initDataJvmState [(0, .heapRef 0), (1, .ext (.continuation 0))]
          st3.heap st3.jvmHeap) =
        some (.heapRef scsOut, st4) ∧
      NoDanglingFilePaths st1.heap ∧
      NoDanglingFilePaths st2.heap ∧
      NoDanglingFilePaths st3.heap ∧
      NoDanglingFilePaths st4.heap ∧
      NoOrphanAutosaveFiles 1000 st3.heap ∧
      MostRecentAutosaveRetained st2.heap st3.heap ∧
      PatternCollectionEntriesRetained st2.heap st3.heap ∧
      psPatternCollectionRows st4.heap = psPatternCollectionRows hp0 ∧
      PsSaveableOnJvmHeap st4.jvmHeap scsOut 2 (.heapRef idBoxOut) (some 101)
        (some "Latest") (some "Gen20") 20 true .null := by
  intro hp0 jh0
  have hRepo : PsRepoOnJvmHeap jh0 0 := ⟨rfl, rfl⟩
  have hScs1 : PsSaveableOnJvmHeap jh0 2 1 .null none (some "First") none 10 false .null :=
    ⟨1, rfl, rfl, rfl, fun _ h => by cases h⟩
  have hScs2 : PsSaveableOnJvmHeap jh0 4 2 .null none (some "Latest") (some "Gen20") 20 false .null :=
    ⟨3, rfl, rfl, rfl, fun _ h => by cases h⟩
  have hWf : PsHeapWellFormed hp0 := {
    persistedPath := rfl
    dbKeysUnique := by decide
    dbKeysBound := fun e he => by simp [hp0] at he; rcases he with ⟨rfl, rfl⟩; decide
    dbIdsUnique := by decide
    dbIdsBound := fun e he => by simp [hp0] at he; rcases he with ⟨rfl, rfl⟩; decide
    filePathsUnique := by decide
    autosaveDirNotFile := fun f hf => by
      simp [hp0] at hf; rcases hf with rfl | rfl <;> decide
    pathLinksConsistent := fun f hf rp hPath => by
      simp [hp0] at hf
      rcases hf with rfl | rfl
      · have hRp : rp = "PatternCollections/glider.rle" := by
          unfold resolvePathStr psBasePath at hPath
          by_cases h0 : rp = ""
          · subst h0; simp at hPath
          · have h0' : (rp == "") = false := beq_false_of_ne h0
            have hB : ("/data" == "" || "/data" == "/") = false := by decide
            simp only [hB, h0', Bool.false_eq_true, ↓reduceIte] at hPath
            have hL := congrArg String.toList hPath
            have hPfx : ("/data" ++ "/" ++ rp).toList = "/data/".toList ++ rp.toList := by simp
            have hRhs : "/data/PatternCollections/glider.rle".toList =
                "/data/".toList ++ "PatternCollections/glider.rle".toList := by decide
            rw [hPfx, hRhs] at hL
            exact String.ext (List.append_cancel_left hL.symm)
        subst hRp; rfl
      · have hRp : rp = "AutosavedCellStates/stale.rle" := by
          unfold resolvePathStr psBasePath at hPath
          by_cases h0 : rp = ""
          · subst h0; simp at hPath
          · have h0' : (rp == "") = false := beq_false_of_ne h0
            have hB : ("/data" == "" || "/data" == "/") = false := by decide
            simp only [hB, h0', Bool.false_eq_true, ↓reduceIte] at hPath
            have hL := congrArg String.toList hPath
            have hPfx : ("/data" ++ "/" ++ rp).toList = "/data/".toList ++ rp.toList := by simp
            have hRhs : "/data/AutosavedCellStates/stale.rle".toList =
                "/data/".toList ++ "AutosavedCellStates/stale.rle".toList := by decide
            rw [hPfx, hRhs] at hL
            exact String.ext (List.append_cancel_left hL.symm)
        subst hRp; rfl
    nonAutosavedOutsideAutosaveDir := fun e he _ rp hCol => by
      simp [hp0] at he; rcases he with ⟨rfl, rfl⟩
      simp only [Option.some.injEq] at hCol; subst hCol
      refine ⟨by decide, fun f hf hPath => ?_⟩
      simp [hp0] at hf
      rcases hf with rfl | rfl
      · decide
      · exfalso; revert hPath; decide
  }
  have hNoDang : NoDanglingFilePaths hp0 := fun e he rp hCol => by
    simp [hp0] at he; rcases he with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at hCol; subst hCol; decide
  exact autosave_then_prune_then_getAutosaved_exact_roundtrip
    (wf := 350) (rf := 260) (af := 200) (cf := 260) (pf := 1500) (maxAge := 1000)
    hRepo hScs1 hScs2 hWf hNoDang (by decide) rfl rfl
    (fun s hs => by simp [hp0, DataHeap.getCellStateLines] at hs; subst hs; decide)
    (fun s hs => by simp [hp0, DataHeap.getCellStateLines] at hs; subst hs; decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Section D: Clock Skew / Future-Dated File Retention (Signed 64-Bit `Instant`/`Duration`) -/

/-- **Future-Dated File Retention Theorem (Clock Skew Safety)**:
Executing the real lifted JVM bytecode of `CellStateRepositoryImpl.pruneUnusedAutosavedCellStates(maxAge)`
on ANY well-formed database+filesystem state `hp` with non-negative 64-bit timestamps
(`hp.clockNowMs.toNat < 2 ^ 63`, `maxAge.toNat < 2 ^ 63`):
For ANY file `f ∈ hp.files` whose modification timestamp is in the future (`f.lastModMs? = some m`,
`m.toNat < 2 ^ 63`, `hp.clockNowMs < m`), even if `f` is unreferenced inside `AutosavedCellStates`,
signed 64-bit `Instant.minus` yields a negative duration (`pruningTimestamp - lastModifiedTime < 0 ≤ maxAge`),
so `Duration.compareTo` returns `-1` and `pruneUnusedAutosavedCellStates` **RETAINS** `f` intact! -/
theorem pruneUnusedAutosavedCellStates_retains_future_dated_files
    {wf rf af cf pf outerFuel repoAddr : Nat}
    {maxAge : UInt64} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hWf : PsHeapWellFormed hp)
    (hNowSigned : hp.clockNowMs.toNat < 2 ^ 63)
    (hMaxSigned : maxAge.toNat < 2 ^ 63)
    (hLid : hp.nextListId + 1 < 2 ^ 32)
    (hInnerFuel : psPruneInnerFuel hp ≤ pf)
    (hOuterFuel : 38 ≤ outerFuel) :
    ∃ endSt,
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) outerFuel
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 maxAge), (3, .ext (.continuation 0))] hp jh) =
        some (.boxedBool true, endSt) ∧
      ∀ f ∈ hp.files, ∀ m : UInt64,
        f.lastModMs? = some m →
        m.toNat < 2 ^ 63 →
        hp.clockNowMs < m →
        f ∈ endSt.heap.files ∧
        endSt.heap.findFile? f.path = some f ∧
        (f.path ∉ hp.deletedPaths → f.path ∉ endSt.heap.deletedPaths) := by
  rcases ps_pruneUnusedAutosavedCellStates_exec (wf := wf) (rf := rf) (af := af) (cf := cf)
      (pf := pf) (outerFuel := outerFuel) hRepo hWf hLid hInnerFuel hOuterFuel with
    ⟨endSt, _, _, _, _, _, hRun, _, hHp⟩
  refine ⟨endSt, hRun, fun f hf m hMod hmSigned hFuture => ?_⟩
  have hNotDel : psShouldDeleteFile hp maxAge f = false := by
    unfold psShouldDeleteFile
    have hSlt : i64Slt maxAge (hp.clockNowMs - f.lastModMs?.getD hp.clockNowMs) = false := by
      rw [hMod]; exact ps_i64Slt_future_false hNowSigned hmSigned hMaxSigned hFuture
    simp [hSlt]
  have hInEnd : f ∈ endSt.heap.files := by
    rw [hHp]; exact List.mem_filter.mpr ⟨hf, by simp [hNotDel]⟩
  have hFindEnd : endSt.heap.findFile? f.path = some f := by
    rw [hHp]
    exact ps_findFile?_filter_preserved hWf.filePathsUnique (ps_find?_of_mem_nodup hWf.filePathsUnique hf)
      (by simp [hNotDel])
  refine ⟨hInEnd, hFindEnd, fun hNotOld hInDel => ?_⟩
  rw [hHp] at hInDel
  rcases List.mem_append.mp hInDel with hNewDel | hOldDel
  · rcases List.mem_map.mp (List.mem_reverse.mp hNewDel) with ⟨g, hgFilt, hgPath⟩
    rcases List.mem_filter.mp hgFilt with ⟨hgMem, hgDel⟩
    have hEq : g = f := by
      have hgF := ps_find?_of_mem_nodup hWf.filePathsUnique hgMem
      have hfF := ps_find?_of_mem_nodup hWf.filePathsUnique hf
      rw [hgPath] at hgF
      exact Option.some.inj (hgF.symm.trans hfF)
    subst hEq
    rw [hNotDel] at hgDel
    cases hgDel
  · exact hNotOld hOldDel

end Data.KotlinJvmVerification

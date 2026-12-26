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
import Jvm.Coroutines
import JvmSemantics
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.ModelsAndBindings
import proofs.KotlinJvmEquiv.CellStateRepositoryEquiv
import proofs.KotlinJvmEquiv.PatternCollectionRepositoryEquiv
import proofs.KotlinJvmEquiv.PatternCollectionSyncEquiv

namespace Data.KotlinJvmVerification
open Data.JvmVerification
open Data.KotlinJvmBytecode

set_option maxRecDepth 20000

local instance : Jvm.HasDefaultIsZero dataBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero csMidHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero pcCoreHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero pcSyncHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero pcHttpSuspHooks := ⟨rfl⟩

/-! ### Exception-Table (`*_handlers`) Normal-Return Proofs for All 8 Handler-Bearing Methods -/

/-- `CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2.invokeSuspend` verified under its
lifted exception table (`CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_handlers`). -/
theorem cellStateRepositoryImpl_prune2_withHandlers_equiv :
    let jhPrune2 := (mkCellStateRepoJvmHeap.allocFast (.instance clsPrune2
      [("this$0", .heapRef 0), ("$maxAge", .i64 0), ("L$0", .ext (.coroutineScope 0)),
       ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers csMidHooks
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_handlers
        dataThrowHook 520
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef 1), (1, .ext .unit)]
          (mkCellStateRepoDataHeap 1 ["o!"]) jhPrune2) =
        some (.returned (.boxedBool true), endSt) := by
  dsimp only [mkCellStateRepoJvmHeap, mkCellStateRepoDataHeap]
  jvm_prove

/-- `CellStateRepositoryImplKt$readCellStateFromFile$2.invokeSuspend` verified under its lifted
exception table (`CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_handlers`). -/
theorem cellStateRepositoryImplKt_readFile2_withHandlers_equiv :
    let hpRead : DataHeap := {
      cellStateLines := [(1, ["o!"])]
      files := [{ path := "/data/a.rle", lines := ["o!"] }]
      nextSourceId := 1
      sourceReadLines := [(0, ["o!"])]
    }
    let jhRead2 := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsReadFile2
      [("$fileSystem", .ext (.fileSystem 0)), ("$file", .ext (.okioPath "/data/a.rle")),
       ("$serializer", .ext (.flexibleSerializer 0)), ("$format", .ext (.cellStateFormat "rle")),
       ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers dataBaseHooks
        CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_handlers
        dataThrowHook 260
        CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef 0), (1, .ext .unit)] hpRead jhRead2) =
        some (.returned (.ext (.deserSuccess 1)), endSt) := by
  dsimp only
  jvm_prove

/-- `CellStateRepositoryImplKt$writeCellStateToFile$2.invokeSuspend` verified under its lifted
exception table (`CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_handlers`). -/
theorem cellStateRepositoryImplKt_writeFile2_withHandlers_equiv :
    let jhWrite2 := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsWriteFile2
      [("$file", .ext (.okioPath "/data/a.rle")), ("$fileSystem", .ext (.fileSystem 0)),
       ("$serializer", .ext (.flexibleSerializer 0)), ("$format", .ext (.cellStateFormat "rle")),
       ("$cellState", .ext (.cellStateVal 1)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers dataBaseHooks
        CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_handlers
        dataThrowHook 350
        CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef 0), (1, .ext .unit)]
          (mkCellStateRepoDataHeap 1 ["o!"]) jhWrite2) =
        some (.returned (.ext .unit), endSt) := by
  dsimp only [mkCellStateRepoDataHeap]
  jvm_prove

/-- `PatternCollectionRepositoryImpl$powerableUpdatable$1$1.invokeSuspend` and `$1$2.invokeSuspend`
verified under their lifted Compose snapshot exception tables. -/
theorem patternCollectionRepositoryImpl_powerable11_12_withHandlers_equiv :
    let jhPow11 := (mkPcRepoJvmHeap.allocFast (.instance clsPowerable11
      [("this$0", .heapRef 1), ("L$0", .ext (.listRef 0)), ("label", .i32 0)])).2
    let jhPow12 := (mkPcRepoJvmHeap.allocFast (.instance clsPowerable12
      [("this$0", .heapRef 1), ("L$0", .ext (.exception "db error")), ("label", .i32 0)])).2
    (∃ endSt,
      Jvm.runJvmResWithHandlers pcCoreHooks
        PatternCollectionRepositoryImpl_powerableUpdatable_1_1_invokeSuspend_handlers
        dataThrowHook 120
        PatternCollectionRepositoryImpl_powerableUpdatable_1_1_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] mkPcRepoDataHeap jhPow11) =
        some (.returned (.ext .unit), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers pcCoreHooks
        PatternCollectionRepositoryImpl_powerableUpdatable_1_2_invokeSuspend_handlers
        dataThrowHook 120
        PatternCollectionRepositoryImpl_powerableUpdatable_1_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] mkPcRepoDataHeap jhPow12) =
        some (.returned (.ext .unit), endSt)) := by
  dsimp only [mkPcRepoJvmHeap, mkPcRepoDataHeap]
  refine ⟨?_, ?_⟩ <;> jvm_prove

/-- `PatternCollectionRepositoryImpl.synchronizePatternCollections` verified on normal completion
under its lifted `finally`/mutex-unlock exception table
(`PatternCollectionRepositoryImpl_synchronizePatternCollections_handlers`). -/
theorem patternCollectionRepositoryImpl_syncAll_withHandlers_equiv :
    ∃ endSt,
      Jvm.runJvmResWithHandlers pcSyncHooks
        PatternCollectionRepositoryImpl_synchronizePatternCollections_handlers
        dataThrowHook 260
        PatternCollectionRepositoryImpl_synchronizePatternCollections_prog
        (initDataJvmState [(0, .heapRef 1), (1, .ext (.continuation 0))]
          mkPcRepoDataHeap mkPcRepoJvmHeap) =
        some (.returned (.heapRef 5), endSt) ∧
      endSt.heap.getMap 0 = [] ∧
      endSt.heap.isMutexLocked 0 = false ∧
      endSt.heap.mutexUnlockCount = 1 := by
  dsimp only [mkPcRepoJvmHeap, mkPcRepoDataHeap]
  jvm_prove

/-- `PatternCollectionRepositoryImpl$synchronizePatternCollection$2$2.invokeSuspend` verified under
its lifted `Closeable.use` exception table
(`PatternCollectionRepositoryImpl_synchronizePatternCollection_2_2_invokeSuspend_handlers`). -/
theorem patternCollectionRepositoryImpl_syncPc22_withHandlers_equiv :
    let hp : DataHeap := {
      mkPcRepoDataHeap with
      files := [{ path := "/data/PatternCollections/1/archive.zip", lines := ["zip-bytes"],
                  dir := "/data/PatternCollections/1", relPath := "PatternCollections/1/archive.zip",
                  ext := "zip" }]
    }
    let jhPc22 := (mkPcRepoJvmHeap.allocFast (.instance clsSyncPc22
      [("this$0", .heapRef 1), ("$archivePath", .ext (.okioPath "/data/PatternCollections/1/archive.zip")),
       ("L$0", .ext (.httpResponse 0)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers pcCoreHooks
        PatternCollectionRepositoryImpl_synchronizePatternCollection_2_2_invokeSuspend_handlers
        dataThrowHook 350
        PatternCollectionRepositoryImpl_synchronizePatternCollection_2_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] hp jhPc22) =
        some (.returned (.boxedLong 1), endSt) := by
  dsimp only [mkPcRepoJvmHeap, mkPcRepoDataHeap]
  jvm_prove

/-- `PatternCollectionRepositoryImpl$synchronizePatternCollection$2.invokeSuspend` verified under
its lifted exception table
(`PatternCollectionRepositoryImpl_synchronizePatternCollection_2_invokeSuspend_handlers`). -/
theorem patternCollectionRepositoryImpl_syncPc2_withHandlers_equiv :
    let hp : DataHeap := {
      mkPcRepoDataHeap with
      nextDbPcRef := 1
      dbPatternCollections := [(0, {
        id := 1, sourceUrl := "https://example.org/p.zip",
        lastSuccessfulSync := none, lastUnsuccessfulSync := none, syncFailureMessage := none
      })]
    }
    let jhPc2_0 := (mkPcRepoJvmHeap.allocFast (.instance clsSyncPc2
      [("$databasePatternCollection", .ext (.dbPatternCollection 0)),
       ("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope 0)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers pcHttpSuspHooks
        PatternCollectionRepositoryImpl_synchronizePatternCollection_2_invokeSuspend_handlers
        dataThrowHook 220
        PatternCollectionRepositoryImpl_synchronizePatternCollection_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] hp jhPc2_0) =
        some (.returned (.ext .coroutineSuspended), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "label" = some (.i32 2) := by
  dsimp only [mkPcRepoJvmHeap, mkPcRepoDataHeap]
  jvm_prove

end Data.KotlinJvmVerification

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

import models.DataModel
import proofs.DataModelProofs

namespace Data
open Data.Model
open ComposeLife.Algorithm.Model
open Database.Model
open Updatable.Model

theorem autosave_then_getAutosaved_roundtrip
    (serialize : CellGrid → String) (deserialize : String → Option CellGrid)
    (hRt : ∀ cells, deserialize (serialize cells) = some cells)
    (nowMs : Nat) (s : DataStoreState) (scs : SaveableCellStateModel)
    (hNew : scs.cellStateMetadata.id = none) :
    let (savedId, s1) := autosaveCellState serialize nowMs s scs
    getAutosavedCellState deserialize s1 = some {
      cellState := scs.cellState
      cellStateMetadata := {
        id := some savedId
        name := scs.cellStateMetadata.name
        description := scs.cellStateMetadata.description
        generation := scs.cellStateMetadata.generation
        wasAutosaved := true
        patternCollectionId := none
      }
    } :=
  autosave_then_getAutosaved_roundtrip_Impl serialize deserialize hRt nowMs s scs hNew

theorem prune_preserves_referenced_autosaved_files
    (nowMs maxAgeMs : Nat) (s : DataStoreState)
    (row : CellStateRow) (relPath : String)
    (hRow : row ∈ Database.Model.getAutosavedCellStates s.db)
    (hFile : row.serializedCellStateFile = some relPath)
    (hExists : (lookupFileContent s.files relPath).isSome = true) :
    (lookupFileContent (pruneUnusedAutosavedCellStates nowMs maxAgeMs s).files relPath).isSome = true :=
  prune_preserves_referenced_autosaved_files_Impl nowMs maxAgeMs s row relPath hRow hFile hExists

theorem observe_increments_powerable_pushes (s : DataStoreState) :
    let (_, s') := observePatternCollections s
    activePushCount s'.powerable = activePushCount s.powerable + 1 ∧
    s'.powerable.tickPending = true :=
  observe_increments_powerable_pushes_Impl s

theorem syncBegin_then_syncFinish_clears_synchronizing (s : DataStoreState) :
    let s1 := syncBegin s
    let s2 := syncFinish s1
    s2.synchronizingIds = [] ∧
    ∀ rows, s.collectionsState = .success rows →
      collections s2 = .success (rows.map fun r => {
        id := r.id
        sourceUrl := r.sourceUrl
        lastSuccessfulSync := r.lastSuccessfulSync
        lastUnsuccessfulSync := r.lastUnsuccessfulSync
        syncFailureMessage := r.syncFailureMessage
        isSynchronizing := false
      }) :=
  syncBegin_then_syncFinish_clears_synchronizing_Impl s

theorem dataStoreInvariant_init :
    DataStoreInvariant {} :=
  dataStoreInvariant_init_Impl

theorem dataStoreInvariant_autosave
    (serialize : CellGrid → String) (nowMs : Nat) (s : DataStoreState)
    (scs : SaveableCellStateModel) (hNew : scs.cellStateMetadata.id = none)
    (hInv : DataStoreInvariant s) :
    DataStoreInvariant (autosaveCellState serialize nowMs s scs).2 :=
  dataStoreInvariant_autosave_Impl serialize nowMs s scs hNew hInv

theorem dataStoreInvariant_prune (nowMs maxAgeMs : Nat) (s : DataStoreState)
    (hInv : DataStoreInvariant s) :
    DataStoreInvariant (pruneUnusedAutosavedCellStates nowMs maxAgeMs s) :=
  dataStoreInvariant_prune_Impl nowMs maxAgeMs s hInv

end Data

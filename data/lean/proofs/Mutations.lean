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

namespace Data.Mutations
open Data.Model
open ComposeLife.Algorithm.Model
open Database.Model

private def toySerialize (cells : CellGrid) : String :=
  if cells.isEmpty then "empty" else "glider"

private def toyDeserialize (s : String) : Option CellGrid :=
  if s == "empty" then some []
  else if s == "glider" then some [(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)]
  else none

/-- Non-vacuity witness: autosaving a glider pattern, pruning stale files, and reading back
the most recent autosaved cell state recovers the exact live cells and metadata. -/
theorem data_autosave_prune_restore_nonvacuous :
    let glider : CellGrid := [(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)]
    let scs : SaveableCellStateModel := {
      cellState := glider
      cellStateMetadata := {
        id := none
        name := some "Glider"
        description := some "Spaceship"
        generation := 42
        wasAutosaved := true
        patternCollectionId := none
      }
    }
    let (savedId, s1) := autosaveCellState toySerialize 100 {} scs
    let s2 := pruneUnusedAutosavedCellStates 500 10 s1
    savedId = ⟨1⟩ ∧
    getAutosavedCellState toyDeserialize s2 = some {
      cellState := glider
      cellStateMetadata := {
        id := some ⟨1⟩
        name := some "Glider"
        description := some "Spaceship"
        generation := 42
        wasAutosaved := true
        patternCollectionId := none
      }
    } := by
  decide +kernel

/-- Mutant 1: `autosaveCellState` forgetting to write the serialized file breaks
`autosave_then_getAutosaved_roundtrip`. -/
def mutantAutosaveDropsFile (s : DataStoreState) (scs : SaveableCellStateModel) :
    CellStateIdModel × DataStoreState :=
  let relPath := autosavedFileRelPath s.nextUuid
  let (savedId, db') := Database.Model.upsertCellState
    s.db scs.cellStateMetadata.id scs.cellStateMetadata.name scs.cellStateMetadata.description
    (some "rle") none (some relPath) scs.cellStateMetadata.generation true none
  (savedId, { s with db := db', nextUuid := s.nextUuid + 1 })

theorem mutantAutosaveDropsFile_breaks_roundtrip :
    let scs : SaveableCellStateModel := {
      cellState := [(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)]
      cellStateMetadata := {
        id := none, name := none, description := none,
        generation := 0, wasAutosaved := true, patternCollectionId := none
      }
    }
    let (_, s1) := mutantAutosaveDropsFile {} scs
    getAutosavedCellState toyDeserialize s1 = none := by
  decide +kernel

/-- Mutant 2: `pruneUnusedAutosavedCellStates` deleting files regardless of DB references
violates `prune_preserves_referenced_autosaved_files`. -/
def mutantPruneDeletesReferenced (nowMs maxAgeMs : Nat) (s : DataStoreState) : DataStoreState :=
  { s with files := s.files.filter (fun f => !(nowMs - f.lastModifiedMs > maxAgeMs)) }

theorem mutantPruneDeletesReferenced_loses_autosaved_file :
    let scs : SaveableCellStateModel := {
      cellState := [(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)]
      cellStateMetadata := {
        id := none, name := none, description := none,
        generation := 0, wasAutosaved := true, patternCollectionId := none
      }
    }
    let (_, s1) := autosaveCellState toySerialize 100 {} scs
    let s2 := mutantPruneDeletesReferenced 500 10 s1
    getAutosavedCellState toyDeserialize s2 = none := by
  decide +kernel

/-- Mutant 3: `syncFinish` omitting `synchronizationInformation.clear()` leaves stale
`isSynchronizing = true` entries. -/
def mutantSyncFinishNoOp (s : DataStoreState) : DataStoreState := s

theorem mutantSyncFinishNoOp_leaves_stale_sync :
    let (_, s0) := addPatternCollection {} "https://example.com/patterns.zip"
    let s1 := syncBegin s0
    let s2 := mutantSyncFinishNoOp s1
    s2.synchronizingIds ≠ [] := by
  decide +kernel

end Data.Mutations

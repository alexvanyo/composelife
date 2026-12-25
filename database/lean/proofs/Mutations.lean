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

import models.DatabaseModel

namespace Database.Mutations
open Database.Model

/-- Non-vacuity witness: inserting then updating a cell state via `upsertCellState`. -/
theorem upsertCellState_insert_then_update_nonvacuous :
    let db0 : DatabaseState := {}
    let (id1, db1) := upsertCellState db0 none (some "Glider") none (some "rle") (some "bo$2bo$3o!") none 0 true none
    let (id2, db2) := upsertCellState db1 (some id1) (some "Glider v2") none (some "rle") (some "bo$2bo$3o!") none 4 true none
    id1 = ⟨1⟩ ∧ id2 = ⟨1⟩ ∧ db2.cellStates.length = 1 ∧
    (db2.cellStates.head?.map (fun r => r.name)) = some (some "Glider v2") := by
  decide +kernel

/-- Mutant 1: `encodeCellStateId` adding 1 violates `cellStateIdAdapter_roundTrip`. -/
def mutantEncodeCellStateId (id : CellStateIdModel) : UInt64 := id.value + 1

theorem mutantEncodeCellStateId_violates_roundTrip :
    decodeCellStateId (mutantEncodeCellStateId ⟨7⟩) ≠ ⟨7⟩ := by
  decide +kernel

/-- Mutant 2: `upsertCellState` always inserting even when `id = some _` violates length preservation. -/
def mutantUpsertAlwaysInsert (db : DatabaseState) (id : Option CellStateIdModel)
    (name desc ext ser serFile : Option String) (gen : UInt64) (auto : Bool)
    (pcId : Option PatternCollectionIdModel) : CellStateIdModel × DatabaseState :=
  let newId := id.getD ⟨db.nextCellStateId⟩
  (newId, { db with cellStates := db.cellStates ++ [{
    id := newId, name := name, description := desc, formatExtension := ext,
    serializedCellState := ser, serializedCellStateFile := serFile,
    generation := gen, wasAutosaved := auto, patternCollectionId := pcId
  }] })

theorem mutantUpsertAlwaysInsert_violates_update_length :
    let db0 : DatabaseState := {}
    let (id1, db1) := upsertCellState db0 none (some "A") none none none none 0 false none
    let (_, db2) := mutantUpsertAlwaysInsert db1 (some id1) (some "B") none none none none 1 false none
    db2.cellStates.length ≠ db1.cellStates.length := by
  decide +kernel

/-- Mutant 3: `deleteCellState` keeping all rows violates `deleteCellState_removes_id`. -/
def mutantDeleteNoOp (db : DatabaseState) (_id : CellStateIdModel) : DatabaseState := db

theorem mutantDeleteNoOp_violates_removes_id :
    let (_, db1) := upsertCellState {} none (some "A") none none none none 0 false none
    (mutantDeleteNoOp db1 ⟨1⟩).cellStates.any (fun r => r.id == ⟨1⟩) = true := by
  decide +kernel

end Database.Mutations

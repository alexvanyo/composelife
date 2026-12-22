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

namespace Database.Model

/-- Specification model of `@JvmInline value class CellStateId(val value: Long)`. -/
structure CellStateIdModel where
  value : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Specification model of `@JvmInline value class PatternCollectionId(val value: Long)`. -/
structure PatternCollectionIdModel where
  value : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Specification model of `CellStateIdAdapter`. -/
def decodeCellStateId (raw : UInt64) : CellStateIdModel := ⟨raw⟩
def encodeCellStateId (id : CellStateIdModel) : UInt64 := id.value

/-- Specification model of `PatternCollectionIdAdapter`. -/
def decodePatternCollectionId (raw : UInt64) : PatternCollectionIdModel := ⟨raw⟩
def encodePatternCollectionId (id : PatternCollectionIdModel) : UInt64 := id.value

/-- Specification model of `InstantAdapter` parameterized by ISO-8601 parse/format functions. -/
def decodeInstant {Inst : Type} (parse : String → Inst) (s : String) : Inst := parse s
def encodeInstant {Inst : Type} (format : Inst → String) (t : Inst) : String := format t

/-- In-memory relational row model for a persisted `CellState`. -/
structure CellStateRow where
  id : CellStateIdModel
  name : Option String
  description : Option String
  formatExtension : Option String
  serializedCellState : Option String
  serializedCellStateFile : Option String
  generation : UInt64
  wasAutosaved : Bool
  patternCollectionId : Option PatternCollectionIdModel
  deriving DecidableEq, Repr, Inhabited

/-- In-memory relational row model for a persisted `PatternCollection`. -/
structure PatternCollectionRow where
  id : PatternCollectionIdModel
  sourceUrl : String
  lastSuccessfulSync : Option String
  lastUnsuccessfulSync : Option String
  syncFailureMessage : Option String
  deriving DecidableEq, Repr, Inhabited

/-- Relational state of `ComposeLifeDatabase` tables and autoincrement row-id counters. -/
structure DatabaseState where
  nextCellStateId : UInt64 := 1
  cellStates : List CellStateRow := []
  nextPatternCollectionId : UInt64 := 1
  patternCollections : List PatternCollectionRow := []
  deriving DecidableEq, Repr, Inhabited

/-- Specification model of `CellStateQueriesWrapper.upsertCellState`:
inserts a new row with a fresh `CellStateId` when `id = none`, or updates the matching row
in place and returns `id` when `id = some existingId`. -/
def upsertCellState (db : DatabaseState)
    (id : Option CellStateIdModel)
    (name description formatExtension serializedCellState serializedCellStateFile : Option String)
    (generation : UInt64) (wasAutosaved : Bool)
    (patternCollectionId : Option PatternCollectionIdModel) :
    CellStateIdModel × DatabaseState :=
  match id with
  | none =>
    let newId : CellStateIdModel := ⟨db.nextCellStateId⟩
    let row : CellStateRow := {
      id := newId
      name := name
      description := description
      formatExtension := formatExtension
      serializedCellState := serializedCellState
      serializedCellStateFile := serializedCellStateFile
      generation := generation
      wasAutosaved := wasAutosaved
      patternCollectionId := patternCollectionId
    }
    (newId, { db with nextCellStateId := db.nextCellStateId + 1, cellStates := db.cellStates ++ [row] })
  | some existingId =>
    let updated := db.cellStates.map fun r =>
      if r.id == existingId then
        { r with
          name := name
          description := description
          formatExtension := formatExtension
          serializedCellState := serializedCellState
          serializedCellStateFile := serializedCellStateFile
          generation := generation
          wasAutosaved := wasAutosaved
          patternCollectionId := patternCollectionId }
      else r
    (existingId, { db with cellStates := updated })

/-- Specification model of `CellStateQueriesWrapper.deleteCellState`. -/
def deleteCellState (db : DatabaseState) (id : CellStateIdModel) : DatabaseState :=
  { db with cellStates := db.cellStates.filter (fun r => r.id != id) }

/-- Specification model of `CellStateQueriesWrapper.getAutosavedCellStates`. -/
def getAutosavedCellStates (db : DatabaseState) : List CellStateRow :=
  db.cellStates.filter (fun r => r.wasAutosaved)

/-- Specification model of `CellStateQueriesWrapper.getCellStatesByPatternCollectionId`. -/
def getCellStatesByPatternCollectionId (db : DatabaseState)
    (pcId : PatternCollectionIdModel) : List CellStateRow :=
  db.cellStates.filter (fun r => r.patternCollectionId == some pcId)

/-- Specification model of `PatternCollectionQueriesWrapper.insertPatternCollection`. -/
def insertPatternCollection (db : DatabaseState)
    (sourceUrl : String)
    (lastSuccessfulSync lastUnsuccessfulSync syncFailureMessage : Option String) :
    PatternCollectionIdModel × DatabaseState :=
  let newId : PatternCollectionIdModel := ⟨db.nextPatternCollectionId⟩
  let row : PatternCollectionRow := {
    id := newId
    sourceUrl := sourceUrl
    lastSuccessfulSync := lastSuccessfulSync
    lastUnsuccessfulSync := lastUnsuccessfulSync
    syncFailureMessage := syncFailureMessage
  }
  (newId, {
    db with
    nextPatternCollectionId := db.nextPatternCollectionId + 1
    patternCollections := db.patternCollections ++ [row]
  })

/-- Specification model of `PatternCollectionQueriesWrapper.updatePatternCollection`. -/
def updatePatternCollection (db : DatabaseState)
    (id : PatternCollectionIdModel) (sourceUrl : String)
    (lastSuccessfulSync lastUnsuccessfulSync syncFailureMessage : Option String) : DatabaseState :=
  { db with
    patternCollections := db.patternCollections.map fun r =>
      if r.id == id then
        { r with
          sourceUrl := sourceUrl
          lastSuccessfulSync := lastSuccessfulSync
          lastUnsuccessfulSync := lastUnsuccessfulSync
          syncFailureMessage := syncFailureMessage }
      else r }

/-- Specification model of `PatternCollectionQueriesWrapper.deletePatternCollection`. -/
def deletePatternCollection (db : DatabaseState) (id : PatternCollectionIdModel) : DatabaseState :=
  { db with patternCollections := db.patternCollections.filter (fun r => r.id != id) }

/-- Round-trip lemma: inserting a new autosaved cell state (`id = none`, `wasAutosaved = true`)
    appends the inserted row (bearing the returned `CellStateIdModel`) to `getAutosavedCellStates`. -/
theorem upsert_then_getAutosaved (db : DatabaseState)
    (name description formatExtension serializedCellState serializedCellStateFile : Option String)
    (generation : UInt64) (patternCollectionId : Option PatternCollectionIdModel) :
    let res := upsertCellState db none name description formatExtension
      serializedCellState serializedCellStateFile generation true patternCollectionId
    getAutosavedCellStates res.2 =
      getAutosavedCellStates db ++
        [{ id := res.1
         , name := name
         , description := description
         , formatExtension := formatExtension
         , serializedCellState := serializedCellState
         , serializedCellStateFile := serializedCellStateFile
         , generation := generation
         , wasAutosaved := true
         , patternCollectionId := patternCollectionId }] := by
  simp [upsertCellState, getAutosavedCellStates, List.filter_append]

end Database.Model

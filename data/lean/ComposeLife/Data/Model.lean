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

import ComposeLife.Algorithm.Model
import ComposeLife.Database.Model
import ComposeLife.Updatable.Model

namespace Data.Model

open ComposeLife.Algorithm.Model
open Database.Model
open Updatable.Model

/-- Specification model of `com.alexvanyo.composelife.data.model.CellStateMetadata`. -/
structure CellStateMetadataModel where
  id : Option CellStateIdModel
  name : Option String
  description : Option String
  generation : UInt64
  wasAutosaved : Bool
  patternCollectionId : Option PatternCollectionIdModel
  deriving DecidableEq, Repr, Inhabited

/-- Specification model of `com.alexvanyo.composelife.data.model.SaveableCellState`. -/
structure SaveableCellStateModel where
  cellState : CellGrid
  cellStateMetadata : CellStateMetadataModel
  deriving DecidableEq, Repr, Inhabited

/-- Specification model of `com.alexvanyo.composelife.data.model.PatternCollection`. -/
structure PatternCollectionModel where
  id : PatternCollectionIdModel
  sourceUrl : String
  lastSuccessfulSync : Option String
  lastUnsuccessfulSync : Option String
  syncFailureMessage : Option String
  isSynchronizing : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Lightweight resource-state wrapper modeling `ResourceState<T>` inside `:data`. -/
inductive ResourceStateModel (α : Type) where
  | loading
  | success (value : α)
  | failure (message : String)
  deriving DecidableEq, Repr, Inhabited

/-- Persisted file entry inside `persistedDataPath`. -/
structure FileEntry where
  relPath : String
  content : String
  lastModifiedMs : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Combined state of `:data` repositories (`CellStateRepositoryImpl` and
`PatternCollectionRepositoryImpl`): SQLDelight database state, persisted file store,
UUID sequence counter, `PowerableUpdatable` state, and synchronization status map. -/
structure DataStoreState where
  db : DatabaseState := {}
  files : List FileEntry := []
  nextUuid : Nat := 0
  powerable : PowerableState := {}
  synchronizingIds : List PatternCollectionIdModel := []
  collectionsState : ResourceStateModel (List PatternCollectionRow) := .loading
  deriving DecidableEq, Repr, Inhabited

/-- Canonical relative path for an autosaved cell state file. -/
def autosavedFileRelPath (uuid : Nat) : String :=
  s!"AutosavedCellStates/uuid-{uuid}.rle"

/-- Look up the most recently written content for `relPath`. -/
def lookupFileContent (files : List FileEntry) (relPath : String) : Option String :=
  (files.find? (fun f => f.relPath == relPath)).map (·.content)

/-- Write or overwrite `relPath` with `content` and timestamp `nowMs`. -/
def writeFile (files : List FileEntry) (relPath content : String) (nowMs : Nat) : List FileEntry :=
  { relPath, content, lastModifiedMs := nowMs } :: files.filter (fun f => f.relPath != relPath)

/-- Convert a persisted `CellStateRow` back into `SaveableCellStateModel` using either inline
`serializedCellState` or file-backed `serializedCellStateFile`. -/
def convertRowToSaveable (deserialize : String → Option CellGrid) (files : List FileEntry)
    (row : CellStateRow) : Option SaveableCellStateModel :=
  let raw? :=
    match row.serializedCellStateFile with
    | none => row.serializedCellState
    | some relPath => lookupFileContent files relPath
  match raw?.bind deserialize with
  | none => none
  | some cells =>
    some {
      cellState := cells
      cellStateMetadata := {
        id := some row.id
        name := row.name
        description := row.description
        generation := row.generation
        wasAutosaved := row.wasAutosaved
        patternCollectionId := row.patternCollectionId
      }
    }

/-- Model of `CellStateRepositoryImpl.autosaveCellState`:
writes the serialized RLE cell state to `AutosavedCellStates/<uuid>.rle` and upserts the
database row with `wasAutosaved = true`, `formatExtension = "rle"`, `serializedCellState = null`,
and `patternCollectionId = null`. -/
def autosaveCellState (serialize : CellGrid → String) (nowMs : Nat) (s : DataStoreState)
    (scs : SaveableCellStateModel) : CellStateIdModel × DataStoreState :=
  let relPath := autosavedFileRelPath s.nextUuid
  let files' := writeFile s.files relPath (serialize scs.cellState) nowMs
  let (savedId, db') := Database.Model.upsertCellState
    s.db
    scs.cellStateMetadata.id
    scs.cellStateMetadata.name
    scs.cellStateMetadata.description
    (some "rle")
    none
    (some relPath)
    scs.cellStateMetadata.generation
    true
    none
  (savedId, { s with db := db', files := files', nextUuid := s.nextUuid + 1 })

/-- Model of `CellStateRepositoryImpl.getAutosavedCellState`:
queries the most recent autosaved row (last entry of `getAutosavedCellStates`) and converts it
into `SaveableCellStateModel`. -/
def getAutosavedCellState (deserialize : String → Option CellGrid) (s : DataStoreState) :
    Option SaveableCellStateModel :=
  match (Database.Model.getAutosavedCellStates s.db).getLast? with
  | none => none
  | some row => convertRowToSaveable deserialize s.files row

/-- Model of `CellStateRepositoryImpl.pruneUnusedAutosavedCellStates`:
deletes only unreferenced files strictly older than `maxAgeMs`, preserving every file referenced
by any autosaved database row. -/
def pruneUnusedAutosavedCellStates (nowMs maxAgeMs : Nat) (s : DataStoreState) : DataStoreState :=
  let referenced : List String :=
    (Database.Model.getAutosavedCellStates s.db).filterMap (·.serializedCellStateFile)
  let files' := s.files.filter fun f =>
    referenced.contains f.relPath || !(nowMs - f.lastModifiedMs > maxAgeMs)
  { s with files := files' }

/-- Model of `PatternCollectionRepositoryImpl.update`: delegates to `powerableUpdatable.update()`. -/
def updatePatternCollections (s : DataStoreState) : DataStoreState :=
  { s with powerable := Updatable.Model.powerOn s.powerable }

/-- Model of `PatternCollectionRepositoryImpl.observePatternCollections`:
delegates to `powerableUpdatable.press()`. -/
def observePatternCollections (s : DataStoreState) : Nat × DataStoreState :=
  let (pid, p') := Updatable.Model.pressBegin s.powerable
  (pid, { s with powerable := p' })

/-- Model of `PatternCollectionRepositoryImpl.addPatternCollection`. -/
def addPatternCollection (s : DataStoreState) (sourceUrl : String) :
    PatternCollectionIdModel × DataStoreState :=
  let (pcId, db') := Database.Model.insertPatternCollection s.db sourceUrl none none none
  (pcId, { s with db := db' })

/-- Model of `PatternCollectionRepositoryImpl.deletePatternCollection`. -/
def deletePatternCollection (s : DataStoreState) (pcId : PatternCollectionIdModel) :
    DataStoreState :=
  let prefixPath := s!"PatternCollections/{pcId.value}/"
  { s with
    db := Database.Model.deletePatternCollection s.db pcId
    files := s.files.filter (fun f => !f.relPath.startsWith prefixPath) }

/-- Model of `PatternCollectionRepositoryImpl.collections` combining database rows with the
live `synchronizationInformation` snapshot state map. -/
def collections (s : DataStoreState) : ResourceStateModel (List PatternCollectionModel) :=
  match s.collectionsState with
  | .loading => .loading
  | .failure msg => .failure msg
  | .success rows =>
    .success (rows.map fun r => {
      id := r.id
      sourceUrl := r.sourceUrl
      lastSuccessfulSync := r.lastSuccessfulSync
      lastUnsuccessfulSync := r.lastUnsuccessfulSync
      syncFailureMessage := r.syncFailureMessage
      isSynchronizing := s.synchronizingIds.contains r.id
    })

/-- Begin synchronizing all database pattern collections (marking all IDs in `synchronizingIds`). -/
def syncBegin (s : DataStoreState) : DataStoreState :=
  { s with synchronizingIds := s.db.patternCollections.map (·.id) }

/-- Finish synchronizing (the `finally { synchronizationInformation.clear() }` block). -/
def syncFinish (s : DataStoreState) : DataStoreState :=
  { s with synchronizingIds := [] }

/-- Core data-layer invariant:
1. `PowerableUpdatable` invariant holds on `s.powerable`.
2. Every file-backed autosaved database row points to an existing file in `s.files`. -/
def DataStoreInvariant (s : DataStoreState) : Prop :=
  PowerableInvariant s.powerable ∧
  ∀ row ∈ Database.Model.getAutosavedCellStates s.db,
    ∀ relPath, row.serializedCellStateFile = some relPath →
      (lookupFileContent s.files relPath).isSome = true

end Data.Model

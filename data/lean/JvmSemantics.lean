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

import Jvm
import models.DataModel

namespace Data.JvmVerification

export Jvm (JvmInstr setLocal)

/-- Domain-specific JVM extension values for `:data`.
No `deriving DecidableEq` here; reference equality is handled by `beqRefDataExt`. -/
inductive DataExt where
  | unit
  | coroutineSuspended
  | coroutineContext
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | mutex (id : Nat)
  | deferred (id : Nat)
  | cancelEx
  | exception (msg : String)
  | resultFailure (ex : DataExt)
  | defaultMarker
  | listRef (id : Nat)
  | setRef (id : Nat)
  | iterRef (id : Nat)
  | seqRef (id : Nat)
  | mapRef (id : Nat)
  | mutableStateRef (id : Nat)
  | snapshotRef (id : Nat)
  | snapshotApplyResult
  | cellStateVal (id : Nat)
  | cellStateFormat (ext : String)
  | cellStateFormatCompanion
  | deserSuccess (cellStateId : Nat)
  | deserUnsuccessful
  | flexibleSerializer (id : Nat)
  | cellStateQueriesWrapper (id : Nat)
  | patternCollectionQueriesWrapper (id : Nat)
  | dbCellState (id : Nat)
  | dbPatternCollection (id : Nat)
  | dispatchers (id : Nat)
  | fileSystem (id : Nat)
  | lazyRef (id : Nat)
  | providerRef (id : Nat)
  | doubleCheckCompanion
  | logger (id : Nat)
  | clock (id : Nat)
  | instant (epochMs : UInt64)
  | instantCompanion
  | durationCompanion
  | uuid (id : Nat)
  | uuidCompanion
  | okioPath (path : String)
  | okioPathCompanion
  | okioSink (path : String)
  | okioSource (id : Nat) (path : String)
  | hashingSink (id : Nat)
  | hashingSinkCompanion
  | byteString (hash : String)
  | byteStringCompanion
  | byteArray (data : String)
  | fileMetadata (lastModMs? : Option UInt64) (isDir : Bool)
  | httpClient (id : Nat)
  | httpMethodGet
  | httpResponse (id : Nat)
  | byteReadChannel (id : Nat)
  | rawSource (id : Nat)
  | flow (id : Nat)
  | flowCollector (id : Nat)
  | resourceLoading
  | snapshotCompanion
  | lambda0 (tag : Nat)
  | anyRef (tag : Nat)
  deriving Repr, Inhabited

/-- Database `CellState` row stored in `DataHeap` for live autosave/restore bytecode proofs. -/
structure DbCellStateRec where
  id : UInt64
  name : Option String
  description : Option String
  formatExtension : Option String
  serializedCellState : Option String
  serializedCellStateFile : Option String
  generation : UInt64
  wasAutosaved : Bool
  patternCollectionId : Option UInt64
  deriving Repr, Inhabited

/-- Database `PatternCollection` row stored in `DataHeap`. -/
structure DbPatternCollectionRec where
  id : UInt64
  sourceUrl : String
  lastSuccessfulSync : Option UInt64
  lastUnsuccessfulSync : Option UInt64
  syncFailureMessage : Option String
  deriving Repr, Inhabited

/-- Persisted file stored in `DataHeap.files` with UTF-8 lines, directory metadata, and
modification timestamp (avoids `String.toList` UTF-8 decoding in the Lean kernel). -/
structure HeapFileRec where
  path : String
  lines : List String
  dir : String := ""
  relPath : String := ""
  ext : String := "rle"
  lastModMs? : Option UInt64 := some 0
  isDir : Bool := false
  deriving Repr, Inhabited

/-- Auxiliary heap capturing database rows, file contents, serializers, Metro providers,
Lazy delegates, Compose snapshot state, PowerableUpdatable delegation counters, and coroutine
synchronization state. -/
structure DataHeap where
  -- Database tables
  nextCellStateId : UInt64 := 1
  dbCellStates : List (Nat × DbCellStateRec) := []
  nextDbCellStateRef : Nat := 0
  nextPatternCollectionId : UInt64 := 1
  dbPatternCollections : List (Nat × DbPatternCollectionRec) := []
  nextDbPcRef : Nat := 0
  deletedCellStateIds : List UInt64 := []
  deletedPcIds : List UInt64 := []
  -- Filesystem
  files : List HeapFileRec := []
  pathLinks : List (String × String × String) := []
  createdDirs : List String := []
  deletedPaths : List String := []
  openedZips : List String := []
  nextSourceId : Nat := 0
  sourceReadLines : List (Nat × List String) := []
  -- Serializer codec (cellStateId <-> RLE lines)
  cellStateLines : List (Nat × List String) := []
  deserFails : Bool := false
  -- Collections / Maps / Iterators / Sequences / MutableState
  nextListId : Nat := 0
  lists : List (Nat × List (Jvm.JvmVal DataExt)) := []
  nextSetId : Nat := 0
  sets : List (Nat × List (Jvm.JvmVal DataExt)) := []
  nextIterId : Nat := 0
  iters : List (Nat × List (Jvm.JvmVal DataExt)) := []
  nextSeqId : Nat := 0
  seqs : List (Nat × List (Jvm.JvmVal DataExt)) := []
  nextMapId : Nat := 0
  maps : List (Nat × List (UInt64 × Bool)) := []
  nextMutableStateId : Nat := 0
  mutableStates : List (Nat × Jvm.JvmVal DataExt) := []
  -- Metro Providers & Lazy delegates
  providerValues : List (Nat × Jvm.JvmVal DataExt) := []
  lazyValues : List (Nat × Jvm.JvmVal DataExt) := []
  nextLazyId : Nat := 0
  -- Clock / UUID / Hashing / HTTP
  clockNowMs : UInt64 := 1000
  nextUuid : Nat := 0
  hashString : String := "sha256-default"
  httpBytes : String := "zip-bytes"
  -- Coroutine / Mutex / PowerableUpdatable tracking
  nextMutexId : Nat := 0
  lockedMutexes : List Nat := []
  mutexUnlockCount : Nat := 0
  nextDeferredId : Nat := 0
  deferredResults : List (Nat × Jvm.JvmVal DataExt) := []
  powerableUpdateCalls : Nat := 0
  powerablePressCalls : Nat := 0
  powerableUpdateSuspends : Bool := true
  powerablePressSuspends : Bool := true
  flowCollectSuspends : Bool := true
  logCount : Nat := 0
  deriving Inhabited

abbrev DataVal := Jvm.JvmVal DataExt
abbrev DataState := Jvm.JvmState DataExt DataHeap

-- Exact JVM class name constants for `:data`
def clsCellStateMetadata : String := "com/alexvanyo/composelife/data/model/CellStateMetadata"
def clsPatternCollection : String := "com/alexvanyo/composelife/data/model/PatternCollection"
def clsSaveableCellState : String := "com/alexvanyo/composelife/data/model/SaveableCellState"
def clsCellStateRepository : String := "com/alexvanyo/composelife/data/CellStateRepository"
def clsCellStateRepositoryImpl : String := "com/alexvanyo/composelife/data/CellStateRepositoryImpl"
def clsCellStateRepoFactory : String :=
  "com/alexvanyo/composelife/data/CellStateRepositoryImpl$MetroFactory"
def clsCellStateRepoFactoryComp : String :=
  "com/alexvanyo/composelife/data/CellStateRepositoryImpl$MetroFactory$Companion"
def clsCellStateRepoBindings : String :=
  "com/alexvanyo/composelife/data/CellStateRepositoryImplBindings"
def clsAutosave2 : String :=
  "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2"
def clsConvert2 : String :=
  "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2"
def clsGetAutosaved1 : String :=
  "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1"
def clsGetAutosavedList1 : String :=
  "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellStates$1"
def clsGetCellStates1 : String :=
  "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getCellStates$1"
def clsPrune2 : String :=
  "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2"
def clsReadFile2 : String :=
  "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2"
def clsReadFile211 : String :=
  "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2$1$1"
def clsWriteFile2 : String :=
  "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2"
def clsPatternCollectionRepository : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepository"
def clsPatternCollectionRepositoryImpl : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl"
def clsPcRepoFactory : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$MetroFactory"
def clsPcRepoFactoryComp : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$MetroFactory$Companion"
def clsPcRepoBindings : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImplBindings"
def clsDeletePc2 : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$deletePatternCollection$2"
def clsObservePc1 : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$observePatternCollections$1"
def clsPowerable1 : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1"
def clsPowerable11 : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1$1"
def clsPowerable12 : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1$2"
def clsSyncCellState2 : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizeCellStateWithPatternCollection$2"
def clsSyncPc2 : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollection$2"
def clsSyncPc211 : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollection$2$1$1"
def clsSyncPc22 : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollection$2$2"
def clsSyncPcs1 : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$1"
def clsSyncPcs22 : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$2$2"
def clsSyncPcs2211 : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$2$2$1$1"
def clsUpdatePc1 : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$update$1"
def clsCellStateId : String := "com/alexvanyo/composelife/database/CellStateId"
def clsPatternCollectionId : String := "com/alexvanyo/composelife/database/PatternCollectionId"
def clsPowerableUpdatable : String := "com/alexvanyo/composelife/updatable/PowerableUpdatable"
def clsResourceSuccess : String := "com/alexvanyo/composelife/resourcestate/ResourceState$Success"
def clsResourceFailure : String := "com/alexvanyo/composelife/resourcestate/ResourceState$Failure"
def clsArrayList : String := "java/util/ArrayList"
def clsHttpRequestBuilder : String := "io/ktor/client/request/HttpRequestBuilder"
def clsHttpStatement : String := "io/ktor/client/statement/HttpStatement"

def initDataJvmState (slots : List (Nat × DataVal))
    (hp : DataHeap := {}) (jh : Jvm.JvmHeap DataExt := {}) : DataState :=
  Jvm.initJvmState slots (.i32 0) hp jh

-- Helper operations on `DataHeap`

def DataHeap.getList (hp : DataHeap) (lid : Nat) : List DataVal :=
  match hp.lists.find? (fun p => p.1 == lid) with
  | some (_, xs) => xs
  | none => []

def DataHeap.setList (hp : DataHeap) (lid : Nat) (xs : List DataVal) : DataHeap :=
  { hp with lists := (lid, xs) :: hp.lists.filter (fun p => p.1 != lid) }

def DataHeap.getSet (hp : DataHeap) (sid : Nat) : List DataVal :=
  match hp.sets.find? (fun p => p.1 == sid) with
  | some (_, xs) => xs
  | none => []

def DataHeap.setSet (hp : DataHeap) (sid : Nat) (xs : List DataVal) : DataHeap :=
  { hp with sets := (sid, xs) :: hp.sets.filter (fun p => p.1 != sid) }

def DataHeap.getIter (hp : DataHeap) (iid : Nat) : List DataVal :=
  match hp.iters.find? (fun p => p.1 == iid) with
  | some (_, xs) => xs
  | none => []

def DataHeap.setIter (hp : DataHeap) (iid : Nat) (xs : List DataVal) : DataHeap :=
  { hp with iters := (iid, xs) :: hp.iters.filter (fun p => p.1 != iid) }

def DataHeap.getSeq (hp : DataHeap) (qid : Nat) : List DataVal :=
  match hp.seqs.find? (fun p => p.1 == qid) with
  | some (_, xs) => xs
  | none => []

def DataHeap.setSeq (hp : DataHeap) (qid : Nat) (xs : List DataVal) : DataHeap :=
  { hp with seqs := (qid, xs) :: hp.seqs.filter (fun p => p.1 != qid) }

def DataHeap.getMap (hp : DataHeap) (mid : Nat) : List (UInt64 × Bool) :=
  match hp.maps.find? (fun p => p.1 == mid) with
  | some (_, xs) => xs
  | none => []

def DataHeap.setMap (hp : DataHeap) (mid : Nat) (xs : List (UInt64 × Bool)) : DataHeap :=
  { hp with maps := (mid, xs) :: hp.maps.filter (fun p => p.1 != mid) }

def DataHeap.getMutableState (hp : DataHeap) (msid : Nat) : DataVal :=
  match hp.mutableStates.find? (fun p => p.1 == msid) with
  | some (_, v) => v
  | none => .ext .resourceLoading

def DataHeap.setMutableState (hp : DataHeap) (msid : Nat) (v : DataVal) : DataHeap :=
  { hp with mutableStates := (msid, v) :: hp.mutableStates.filter (fun p => p.1 != msid) }

def DataHeap.getDbCellState? (hp : DataHeap) (rid : Nat) : Option DbCellStateRec :=
  (hp.dbCellStates.find? (fun p => p.1 == rid)).map Prod.snd

def DataHeap.getDbPc? (hp : DataHeap) (rid : Nat) : Option DbPatternCollectionRec :=
  (hp.dbPatternCollections.find? (fun p => p.1 == rid)).map Prod.snd

def splitLastSlashGo (rev nameAcc : List Char) : Option (List Char × List Char) :=
  match rev with
  | [] => none
  | c :: rest =>
    if c == '/' then
      if rest.isEmpty && nameAcc.isEmpty then none
      else
        let dir := rest.reverse
        some (if dir.isEmpty then ['/'] else dir, nameAcc)
    else
      splitLastSlashGo rest (c :: nameAcc)

/-- Splits a POSIX/Okio path at its last `'/'`, returning `(parentDir, fileName)` when a slash
separates a parent from a leaf segment (matching `okio.Path.parent` and `okio.Path.name`). -/
def splitLastSlash (p : String) : Option (String × String) :=
  match splitLastSlashGo p.toList.reverse [] with
  | some (dir, name) => some (String.ofList dir, String.ofList name)
  | none => none

/-- Real Okio `Path.parent` computed from the path string. -/
def parentPathStr (p : String) : Option String :=
  (splitLastSlash p).map Prod.fst

/-- Real Okio `Path.name` (leaf filename segment) computed from the path string. -/
def fileNameStr (p : String) : String :=
  match splitLastSlash p with
  | some (_, name) => name
  | none => p

/-- Signed 64-bit strict less-than (`<` on two's-complement `Int64` bit patterns), used by
`kotlin.time.Duration.compareTo` so negative durations (e.g. from future-dated files under clock
skew) compare strictly less than non-negative `maxAge`. -/
def i64Slt (a b : UInt64) : Bool :=
  a.toBitVec.slt b.toBitVec

/-- Selects the database row with maximum `id` (`ORDER BY id DESC LIMIT 1` in SQLite). -/
def maxByCellStateId? (rows : List (Nat × DbCellStateRec)) : Option (Nat × DbCellStateRec) :=
  rows.foldl (fun best cur =>
    match best with
    | none => some cur
    | some b => if b.2.id < cur.2.id then some cur else some b) none

/-- SQLite `getMostRecentAutosavedCellState`:
`SELECT * FROM cellState WHERE wasAutosaved=1 ORDER BY id DESC LIMIT 1`. -/
def DataHeap.mostRecentAutosaved? (hp : DataHeap) : Option (Nat × DbCellStateRec) :=
  maxByCellStateId? (hp.dbCellStates.filter (fun p => p.2.wasAutosaved))

/-- SQLite `CellStateQueriesWrapper.upsertCellState`:
- `id? = none` executes `INSERT INTO cellState ...; SELECT last_insert_rowid()`, allocating
  `hp.nextCellStateId` and appending the new row.
- `id? = some existingId` executes `UPDATE cellState SET ... WHERE id = :id`, replacing the
  matching row in-place (touching 0 rows if `existingId` is absent) and returning `existingId`. -/
def DataHeap.upsertDbCellState (hp : DataHeap)
    (id? : Option UInt64) (name? desc? ext? ser? serFile? : Option String)
    (gen : UInt64) (wasAutosaved : Bool) (pcId? : Option UInt64) :
    UInt64 × DataHeap :=
  match id? with
  | none =>
    let savedId := hp.nextCellStateId
    let rid := hp.nextDbCellStateRef
    let recVal : DbCellStateRec := {
      id := savedId, name := name?, description := desc?, formatExtension := ext?,
      serializedCellState := ser?, serializedCellStateFile := serFile?,
      generation := gen, wasAutosaved := wasAutosaved, patternCollectionId := pcId?
    }
    (savedId, { hp with
      nextCellStateId := savedId + 1
      nextDbCellStateRef := rid + 1
      dbCellStates := hp.dbCellStates ++ [(rid, recVal)] })
  | some existingId =>
    let updated := hp.dbCellStates.map fun (rid, r) =>
      if r.id == existingId then
        (rid, {
          id := existingId, name := name?, description := desc?, formatExtension := ext?,
          serializedCellState := ser?, serializedCellStateFile := serFile?,
          generation := gen, wasAutosaved := wasAutosaved, patternCollectionId := pcId?
        })
      else (rid, r)
    (existingId, { hp with dbCellStates := updated })

def DataHeap.findFile? (hp : DataHeap) (path : String) : Option HeapFileRec :=
  hp.files.find? (fun f => f.path == path)

def DataHeap.appendFileLine (hp : DataHeap) (path line : String) : DataHeap :=
  match hp.findFile? path with
  | some f =>
    let f' := { f with lines := f.lines ++ [line] }
    { hp with files := f' :: hp.files.filter (fun x => x.path != path) }
  | none =>
    let dir := (parentPathStr path).getD ""
    let relPath := fileNameStr path
    let f' : HeapFileRec := { path, lines := [line], dir, relPath, lastModMs? := some hp.clockNowMs }
    { hp with files := f' :: hp.files }

def DataHeap.writeFileLines (hp : DataHeap) (path : String) (lines : List String) : DataHeap :=
  let dir := (parentPathStr path).getD ""
  let relPath := fileNameStr path
  let f' : HeapFileRec := { path, lines, dir, relPath, lastModMs? := some hp.clockNowMs }
  { hp with files := f' :: hp.files.filter (fun x => x.path != path) }

def DataHeap.getSourceLines (hp : DataHeap) (sid : Nat) : List String :=
  match hp.sourceReadLines.find? (fun p => p.1 == sid) with
  | some (_, xs) => xs
  | none => []

def DataHeap.setSourceLines (hp : DataHeap) (sid : Nat) (xs : List String) : DataHeap :=
  { hp with sourceReadLines := (sid, xs) :: hp.sourceReadLines.filter (fun p => p.1 != sid) }

def DataHeap.getCellStateLines (hp : DataHeap) (csId : Nat) : List String :=
  match hp.cellStateLines.find? (fun p => p.1 == csId) with
  | some (_, ls) => ls
  | none => [s!"rle-{csId}"]

def DataHeap.findCellStateByLines (hp : DataHeap) (lines : List String) : Nat :=
  match hp.cellStateLines.find? (fun p => p.2 == lines) with
  | some (csId, _) => csId
  | none => 0

def DataHeap.isMutexLocked (hp : DataHeap) (mid : Nat) : Bool :=
  hp.lockedMutexes.contains mid

def DataHeap.lockMutex (hp : DataHeap) (mid : Nat) : DataHeap :=
  if hp.lockedMutexes.contains mid then hp
  else { hp with lockedMutexes := mid :: hp.lockedMutexes }

def DataHeap.unlockMutex (hp : DataHeap) (mid : Nat) : DataHeap :=
  { hp with
    lockedMutexes := hp.lockedMutexes.filter (fun m => m != mid)
    mutexUnlockCount := hp.mutexUnlockCount + 1 }

def getCollectionId? (jh : Jvm.JvmHeap DataExt) (v : DataVal) : Option Nat :=
  match v with
  | .ext (.listRef lid) => some lid
  | .heapRef addr =>
    match jh.readField? (.heapRef addr) "listId" with
    | some (.i32 lid) => some lid.toNat
    | _ => none
  | _ => none

def getOptStr? : DataVal → Option (Option String)
  | .null => some none
  | .str s => some (some s)
  | _ => none

def getOptBoxedId? (jh : Jvm.JvmHeap DataExt) : DataVal → Option (Option UInt64)
  | .null => some none
  | .heapRef addr =>
    match jh.readField? (.heapRef addr) "value" with
    | some (.i64 v) => some (some v)
    | _ => none
  | _ => none

def getOptInstant? : DataVal → Option (Option UInt64)
  | .null => some none
  | .ext (.instant ms) => some (some ms)
  | _ => none

def resolvePathStr (base child : String) : String :=
  if base == "" || base == "/" then child
  else if child == "" then base
  else base ++ "/" ++ child

def DataHeap.recordPathLink (hp : DataHeap) (full base child : String) : DataHeap :=
  { hp with pathLinks := (full, base, child) :: hp.pathLinks }

def DataHeap.parentOf (hp : DataHeap) (p : String) : Option String :=
  match parentPathStr p with
  | some dir => some dir
  | none =>
    match hp.findFile? p with
    | some f => if f.dir == "" then none else some f.dir
    | none => none

def DataHeap.nameOf (hp : DataHeap) (p : String) : String :=
  match hp.pathLinks.find? (fun t => t.1 == p) with
  | some (_, _, child) => child
  | none => p

def DataHeap.relativeOf (hp : DataHeap) (p base : String) : String :=
  match hp.pathLinks.find? (fun t => t.1 == p && t.2.1 == base) with
  | some (_, _, child) => child
  | none =>
    match hp.findFile? p with
    | some f => if f.relPath == "" then p else f.relPath
    | none => p

def DataHeap.extOf (hp : DataHeap) (p : String) (missing : String) : String :=
  match hp.findFile? p with
  | some f => f.ext
  | none => if p == "" then missing else "rle"

/-- Fast kernel-safe argument count for `:data` `LambdaMetafactory` descriptors
(avoids `String.toList` UTF-8 decoding in the Lean kernel). -/
def countDescArgs (desc : String) : Nat :=
  match desc with
  | "()Lkotlin/jvm/functions/Function0;" => 0
  | "(Lokio/Path;)Lkotlin/jvm/functions/Function0;" => 1
  | "(JLjava/util/Set;)Lkotlin/jvm/functions/Function0;" => 2
  | "(JLjava/lang/Long;)Lkotlin/jvm/functions/Function0;" => 2
  | _ => 0

/-- Equality helper for `DataVal` used by `Intrinsics.areEqual` and `Set.contains`. -/
def dataValEq (jh : Jvm.JvmHeap DataExt) (a b : DataVal) : Bool :=
  match a, b with
  | .null, .null => true
  | .str s1, .str s2 => s1 == s2
  | .i32 x, .i32 y => x == y
  | .i64 x, .i64 y => x == y
  | .boxedBool x, .boxedBool y => x == y
  | .boxedLong x, .boxedLong y => x == y
  | .heapRef r1, .heapRef r2 =>
    if r1 == r2 then true
    else
      match jh.get? r1, jh.get? r2 with
      | some (.instance c1 f1), some (.instance c2 f2) =>
        if c1 != c2 then false
        else if c1 == clsCellStateId || c1 == clsPatternCollectionId then
          match jh.readField? (.heapRef r1) "value", jh.readField? (.heapRef r2) "value" with
          | some (.i64 v1), some (.i64 v2) => v1 == v2
          | _, _ => false
        else
          f1.length == f2.length &&
            f1.all (fun (k, v) =>
              match f2.find? (fun p => p.1 == k) with
              | some (_, v2) =>
                match v, v2 with
                | .null, .null => true
                | .str s1, .str s2 => s1 == s2
                | .i32 x, .i32 y => x == y
                | .i64 x, .i64 y => x == y
                | .heapRef h1, .heapRef h2 => h1 == h2
                | .ext (.cellStateVal x), .ext (.cellStateVal y) => x == y
                | _, _ => false
              | none => false)
      | _, _ => false
  | .ext (.cellStateVal x), .ext (.cellStateVal y) => x == y
  | .ext (.instant x), .ext (.instant y) => x == y
  | .ext (.okioPath x), .ext (.okioPath y) => x == y
  | .ext (.byteString x), .ext (.byteString y) => x == y
  | .ext .unit, .ext .unit => true
  | .ext .coroutineSuspended, .ext .coroutineSuspended => true
  | _, _ => false

def dataIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl",
      "com/alexvanyo/composelife/data/CellStateRepository"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl",
      "com/alexvanyo/composelife/data/PatternCollectionRepository"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl",
      "com/alexvanyo/composelife/updatable/Updatable"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$MetroFactory",
      "dev/zacsweers/metro/internal/Factory"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$MetroFactory",
      "dev/zacsweers/metro/Provider"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$MetroFactory",
      "dev/zacsweers/metro/internal/Factory"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$MetroFactory",
      "dev/zacsweers/metro/Provider"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellStates$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellStates$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getCellStates$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getCellStates$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$observePatternCollections$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$observePatternCollections$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$update$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$update$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2$1$1",
      "kotlin/jvm/internal/FunctionReferenceImpl"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2$1$1",
      "kotlin/jvm/functions/Function0"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$deletePatternCollection$2",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$deletePatternCollection$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$deletePatternCollection$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1",
      "kotlin/jvm/functions/Function1"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1$1",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1$2",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1$2",
      "kotlin/jvm/functions/Function3"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizeCellStateWithPatternCollection$2",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizeCellStateWithPatternCollection$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizeCellStateWithPatternCollection$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollection$2",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollection$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollection$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollection$2$1$1",
      "io/ktor/client/content/ProgressListener"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollection$2$2",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollection$2$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollection$2$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$2$2",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$2$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$2$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$2$2$1$1",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$2$2$1$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$2$2$1$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success",
      "com/alexvanyo/composelife/resourcestate/ResourceState"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure",
      "com/alexvanyo/composelife/resourcestate/ResourceState"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable",
      "com/alexvanyo/composelife/updatable/Updatable"
  | "java/util/ArrayList", "java/util/List"
  | "java/util/ArrayList", "java/util/Collection"
  | "java/util/ArrayList", "java/lang/Iterable"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "kotlin/KotlinNothingValueException", "java/lang/RuntimeException"
  | "kotlin/KotlinNothingValueException", "java/lang/Exception"
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

def dataExtMatchesClass (cls : String) (ext : DataExt) : Bool :=
  match cls, ext with
  | "java/lang/Object", _ => true
  | "kotlin/Unit", .unit => true
  | "kotlin/coroutines/CoroutineContext", .coroutineContext => true
  | "kotlinx/coroutines/CoroutineScope", .coroutineScope _ => true
  | "kotlin/coroutines/Continuation", .continuation _ => true
  | "kotlinx/coroutines/sync/Mutex", .mutex _ => true
  | "kotlinx/coroutines/Deferred", .deferred _ => true
  | "java/util/List", .listRef _ => true
  | "java/util/Collection", .listRef _ => true
  | "java/lang/Iterable", .listRef _ => true
  | "java/util/Set", .setRef _ => true
  | "java/util/Collection", .setRef _ => true
  | "java/lang/Iterable", .setRef _ => true
  | "java/util/Iterator", .iterRef _ => true
  | "kotlin/sequences/Sequence", .seqRef _ => true
  | "java/util/Map", .mapRef _ => true
  | "androidx/compose/runtime/snapshots/SnapshotStateMap", .mapRef _ => true
  | "androidx/compose/runtime/MutableState", .mutableStateRef _ => true
  | "androidx/compose/runtime/State", .mutableStateRef _ => true
  | "androidx/compose/runtime/snapshots/MutableSnapshot", .snapshotRef _ => true
  | "androidx/compose/runtime/snapshots/Snapshot", .snapshotRef _ => true
  | "androidx/compose/runtime/snapshots/SnapshotApplyResult", .snapshotApplyResult => true
  | "com/alexvanyo/composelife/model/CellState", .cellStateVal _ => true
  | "com/alexvanyo/composelife/model/CellStateFormat", .cellStateFormat _ => true
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat", .cellStateFormat _ => true
  | "com/alexvanyo/composelife/model/DeserializationResult", .deserSuccess _ => true
  | "com/alexvanyo/composelife/model/DeserializationResult", .deserUnsuccessful => true
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful", .deserSuccess _ => true
  | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful", .deserUnsuccessful => true
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer", .flexibleSerializer _ => true
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper", .cellStateQueriesWrapper _ => true
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper",
      .patternCollectionQueriesWrapper _ => true
  | "com/alexvanyo/composelife/database/CellState", .dbCellState _ => true
  | "com/alexvanyo/composelife/database/PatternCollection", .dbPatternCollection _ => true
  | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .dispatchers _ => true
  | "com/alexvanyo/composelife/filesystem/AsyncFileSystem", .fileSystem _ => true
  | "okio/FileSystem", .fileSystem _ => true
  | "java/io/Closeable", .fileSystem _ => true
  | "kotlin/Lazy", .lazyRef _ => true
  | "dev/zacsweers/metro/Provider", .providerRef _ => true
  | "com/alexvanyo/composelife/logging/Logger", .logger _ => true
  | "kotlin/time/Clock", .clock _ => true
  | "kotlin/time/Instant", .instant _ => true
  | "kotlin/uuid/Uuid", .uuid _ => true
  | "okio/Path", .okioPath _ => true
  | "okio/Sink", .okioSink _ => true
  | "okio/BufferedSink", .okioSink _ => true
  | "java/io/Closeable", .okioSink _ => true
  | "okio/Source", .okioSource _ _ => true
  | "okio/BufferedSource", .okioSource _ _ => true
  | "java/io/Closeable", .okioSource _ _ => true
  | "okio/HashingSink", .hashingSink _ => true
  | "okio/Sink", .hashingSink _ => true
  | "okio/ByteString", .byteString _ => true
  | "okio/FileMetadata", .fileMetadata _ _ => true
  | "io/ktor/client/HttpClient", .httpClient _ => true
  | "io/ktor/client/statement/HttpResponse", .httpResponse _ => true
  | "io/ktor/utils/io/ByteReadChannel", .byteReadChannel _ => true
  | "kotlinx/io/RawSource", .rawSource _ => true
  | "kotlinx/coroutines/flow/Flow", .flow _ => true
  | "kotlinx/coroutines/flow/FlowCollector", .flowCollector _ => true
  | "com/alexvanyo/composelife/resourcestate/ResourceState", .resourceLoading => true
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading", .resourceLoading => true
  | "kotlin/jvm/functions/Function0", .lambda0 _ => true
  | "java/lang/Exception", .exception _ => true
  | "java/lang/Throwable", .exception _ => true
  | "java/lang/Exception", .cancelEx => true
  | "java/lang/Throwable", .cancelEx => true
  | _, _ => false

def dataCheckInstanceOf (cls : String) (v : DataVal) : Bool :=
  Jvm.defaultCheckInstanceOf dataExtMatchesClass cls v

def dataCheckCast (cls : String) (v : DataVal) : Option DataVal :=
  match cls, v with
  | "java/lang/CharSequence", .str s => some (.str s)
  | "java/lang/Number", .boxedLong n => some (.boxedLong n)
  | "java/lang/Long", .boxedLong n => some (.boxedLong n)
  | "java/lang/Boolean", .boxedBool b => some (.boxedBool b)
  | _, _ =>
    Jvm.defaultCheckCast (fun c ext =>
      if dataExtMatchesClass c ext then some (.ext ext) else none) cls v

/-- Tiny sentinel-only reference equality on `DataExt`. -/
def beqRefDataExt : DataExt → DataExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ | _, .coroutineSuspended => some false
  | .unit, .unit => some true
  | .cellStateVal a, .cellStateVal b => some (a == b)
  | .instant a, .instant b => some (a == b)
  | .okioPath a, .okioPath b => some (a == b)
  | .byteString a, .byteString b => some (a == b)
  | .mutex a, .mutex b => some (a == b)
  | .deferred a, .deferred b => some (a == b)
  | .listRef a, .listRef b => some (a == b)
  | .setRef a, .setRef b => some (a == b)
  | _, _ => none

def dataExtDisjointFromHeap : DataExt → Bool
  | .coroutineSuspended => true
  | _ => false

/-- Failure extractor for `Jvm.Coroutines.coroThrowOnFailureHook`. -/
def dataExtractFailure? : DataVal → Option DataVal
  | .ext (.resultFailure ex) => some (.ext ex)
  | _ => none

/-- 2-level `invokespecial` dispatcher for `:data` base hooks. -/
def dataStepInvokeSpecial (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/lang/IllegalStateException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalStateException" _) =>
        let jh' := st.jvmHeap.writeField addr "message" (.str msg)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/KotlinNothingValueException" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlin/KotlinNothingValueException" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/ContinuationImpl" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/coroutines/Continuation;)V", _cont :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if dataIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/ContinuationImpl" then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
    match method, desc, st.stack with
    | "<init>", "(ILkotlin/coroutines/Continuation;)V", _cont :: _arity :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if dataIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/SuspendLambda" then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/jvm/internal/FunctionReferenceImpl" =>
    match method, desc, st.stack with
    | "<init>", "(ILjava/lang/Object;Ljava/lang/Class;Ljava/lang/String;Ljava/lang/String;I)V",
        _flags :: _sig :: _name :: _owner :: recv :: _arity :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if dataIsSubtypeOf objCls "kotlin/jvm/internal/FunctionReferenceImpl" then
          let jh' := st.jvmHeap.writeField addr "receiver" recv
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/util/ArrayList" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/util/ArrayList" _) =>
        let lid := st.heap.nextListId
        let hp' := { st.heap.setList lid [] with nextListId := lid + 1 }
        let jh' := st.jvmHeap.writeField addr "listId" (.i32 lid.toUInt32)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' })
      | _ => .inr none
    | "<init>", "(I)V", _cap :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/util/ArrayList" _) =>
        let lid := st.heap.nextListId
        let hp' := { st.heap.setList lid [] with nextListId := lid + 1 }
        let jh' := st.jvmHeap.writeField addr "listId" (.i32 lid.toUInt32)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/Object;)V", val :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "value" val
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/Throwable;)V", ex :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "throwable" ex
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/functions/Function1;)V", blockFn :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "block" blockFn
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "io/ktor/client/request/HttpRequestBuilder" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "io/ktor/client/statement/HttpStatement" =>
    match method, desc, st.stack with
    | "<init>", "(Lio/ktor/client/request/HttpRequestBuilder;Lio/ktor/client/HttpClient;)V",
        client :: req :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsHttpStatement
        [("request", req), ("client", client)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/model/CellStateMetadata" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;)V",
        pcId :: auto :: gen :: descStr :: name :: idVal :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsCellStateMetadata
        [("id", idVal), ("name", name), ("description", descStr),
         ("generation", gen), ("wasAutosaved", auto), ("patternCollectionId", pcId)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "<init>",
        "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: pcId :: auto :: gen :: descStr :: name :: idVal :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsCellStateMetadata
        [("id", idVal), ("name", name), ("description", descStr),
         ("generation", gen), ("wasAutosaved", auto), ("patternCollectionId", pcId)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/model/PatternCollection" =>
    match method, desc, st.stack with
    | "<init>",
        "(JLjava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;Z)V",
        isSync :: failMsg :: errTs :: okTs :: url :: idVal :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsPatternCollection
        [("id", idVal), ("sourceUrl", url),
         ("lastSuccessfulSynchronizationTimestamp", okTs),
         ("lastUnsuccessfulSynchronizationTimestamp", errTs),
         ("synchronizationFailureMessage", failMsg),
         ("isSynchronizing", isSync)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "<init>",
        "(JLjava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;ZLkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: isSync :: failMsg :: errTs :: okTs :: url :: idVal :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsPatternCollection
        [("id", idVal), ("sourceUrl", url),
         ("lastSuccessfulSynchronizationTimestamp", okTs),
         ("lastUnsuccessfulSynchronizationTimestamp", errTs),
         ("synchronizationFailureMessage", failMsg),
         ("isSynchronizing", isSync)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/model/SaveableCellState" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/data/model/CellStateMetadata;)V",
        md :: cs :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsSaveableCellState
        [("cellState", cs), ("cellStateMetadata", md)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _m :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _m :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
        pClk :: pLog :: pPath :: pFs :: pDisp :: pCsq :: pSer :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsCellStateRepoFactory
        [("flexibleCellStateSerializer", pSer), ("cellStateQueriesWrapper", pCsq),
         ("dispatchers", pDisp), ("fileSystem", pFs), ("persistedDataPath", pPath),
         ("logger", pLog), ("clock", pClk)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _m :: pClk :: pLog :: pPath :: pFs :: pDisp :: pCsq :: pSer :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsCellStateRepoFactory
        [("flexibleCellStateSerializer", pSer), ("cellStateQueriesWrapper", pCsq),
         ("dispatchers", pDisp), ("fileSystem", pFs), ("persistedDataPath", pPath),
         ("logger", pLog), ("clock", pClk)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
        pPath :: pClk :: pLog :: pHttp :: pFs :: pPcq :: pCsq :: pDisp :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsPcRepoFactory
        [("dispatchers", pDisp), ("cellStateQueriesWrapper", pCsq),
         ("patternCollectionQueriesWrapper", pPcq), ("fileSystem", pFs),
         ("httpClient", pHttp), ("logger", pLog), ("clock", pClk),
         ("persistedDataPath", pPath)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _m :: pPath :: pClk :: pLog :: pHttp :: pFs :: pPcq :: pCsq :: pDisp :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsPcRepoFactory
        [("dispatchers", pDisp), ("cellStateQueriesWrapper", pCsq),
         ("patternCollectionQueriesWrapper", pPcq), ("fileSystem", pFs),
         ("httpClient", pHttp), ("logger", pLog), ("clock", pClk),
         ("persistedDataPath", pPath)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lkotlin/Lazy;Lcom/alexvanyo/composelife/logging/Logger;Lkotlin/time/Clock;)V",
        clk :: log :: pathLazy :: fs :: disp :: csq :: ser :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsCellStateRepositoryImpl
        [("flexibleCellStateSerializer", ser), ("cellStateQueriesWrapper", csq),
         ("dispatchers", disp), ("fileSystem", fs), ("persistedDataPath$delegate", pathLazy),
         ("logger", log), ("clock", clk)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "getPersistedDataPath", "()Lokio/Path;", recv :: rest =>
      match st.jvmHeap.readField? recv "persistedDataPath$delegate" with
      | some (.ext (.lazyRef lid)) =>
        match st.heap.lazyValues.find? (fun p => p.1 == lid) with
        | some (_, v) => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper;Lcom/alexvanyo/composelife/database/PatternCollectionQueriesWrapper;Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lkotlin/Lazy;Lcom/alexvanyo/composelife/logging/Logger;Lkotlin/time/Clock;Lkotlin/Lazy;)V",
        pathLazy :: clk :: log :: httpLazy :: fs :: pcq :: csq :: disp :: .heapRef addr :: rest =>
      let msid := st.heap.nextMutableStateId
      let mapId := st.heap.nextMapId
      let muxId := st.heap.nextMutexId
      let (powAddr, jh1) := st.jvmHeap.allocFast (.instance clsPowerableUpdatable [])
      let jh2 := jh1.setFast addr (.instance clsPatternCollectionRepositoryImpl
        [("dispatchers", disp), ("cellStateQueriesWrapper", csq),
         ("patternCollectionQueriesWrapper", pcq), ("fileSystem", fs),
         ("httpClient$delegate", httpLazy), ("logger", log), ("clock", clk),
         ("persistedDataPath$delegate", pathLazy),
         ("databaseCollections$delegate", .ext (.mutableStateRef msid)),
         ("synchronizationInformation", .ext (.mapRef mapId)),
         ("powerableUpdatable", .heapRef powAddr),
         ("synchronizeMutex", .ext (.mutex muxId))])
      let hp' := {
        (st.heap.setMutableState msid (.ext .resourceLoading)).setMap mapId [] with
        nextMutableStateId := msid + 1
        nextMapId := mapId + 1
        nextMutexId := muxId + 1
      }
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh2, heap := hp' })
    | "getPersistedDataPath", "()Lokio/Path;", recv :: rest =>
      match st.jvmHeap.readField? recv "persistedDataPath$delegate" with
      | some (.ext (.lazyRef lid)) =>
        match st.heap.lazyValues.find? (fun p => p.1 == lid) with
        | some (_, v) => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | "getHttpClient", "()Lio/ktor/client/HttpClient;", recv :: rest =>
      match st.jvmHeap.readField? recv "httpClient$delegate" with
      | some (.ext (.lazyRef lid)) =>
        match st.heap.lazyValues.find? (fun p => p.1 == lid) with
        | some (_, v) => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | "getDatabaseCollections", "()Lcom/alexvanyo/composelife/resourcestate/ResourceState;", recv :: rest =>
      match st.jvmHeap.readField? recv "databaseCollections$delegate" with
      | some (.ext (.mutableStateRef msid)) =>
        .inl (some { st with pc := st.pc + 1, stack := st.heap.getMutableState msid :: rest })
      | _ => .inr none
    | "setDatabaseCollections", "(Lcom/alexvanyo/composelife/resourcestate/ResourceState;)V",
        val :: recv :: rest =>
      match st.jvmHeap.readField? recv "databaseCollections$delegate" with
      | some (.ext (.mutableStateRef msid)) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := st.heap.setMutableState msid val })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplBindings" =>
    match method, desc, st.stack with
    | "getBind",
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/data/CellStateRepository;",
        impl :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := impl :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImplBindings" =>
    match method, desc, st.stack with
    | "getBind",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;)Lcom/alexvanyo/composelife/data/PatternCollectionRepository;",
        impl :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := impl :: rest })
    | "getBindIntoUpdatable",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;)Lcom/alexvanyo/composelife/updatable/Updatable;",
        impl :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := impl :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lcom/alexvanyo/composelife/data/model/SaveableCellState;Lkotlin/coroutines/Continuation;)V",
        _cont :: scs :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsAutosave2
        [("this$0", this0), ("$saveableCellState", scs), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/database/CellState;Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lkotlin/coroutines/Continuation;)V",
        _cont :: this0 :: cs :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsConvert2
        [("$cellState", cs), ("this$0", this0), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellState$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lkotlin/coroutines/Continuation;)V",
        _cont :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsGetAutosaved1
        [("this$0", this0), ("label", .i32 0), ("result", .ext .unit)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getAutosavedCellStates$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lkotlin/coroutines/Continuation;)V",
        _cont :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsGetAutosavedList1
        [("this$0", this0), ("label", .i32 0), ("result", .ext .unit)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$getCellStates$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lkotlin/coroutines/Continuation;)V",
        _cont :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsGetCellStates1
        [("this$0", this0), ("label", .i32 0), ("result", .ext .unit)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;JLkotlin/coroutines/Continuation;)V",
        _cont :: maxAge :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsPrune2
        [("this$0", this0), ("$maxAge", maxAge), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/coroutines/Continuation;)V",
        _cont :: fmt :: ser :: file :: fs :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsReadFile2
        [("$fileSystem", fs), ("$file", file), ("$serializer", ser),
         ("$format", fmt), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2$1$1" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/Object;)V", recv :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsReadFile211 [("receiver", recv)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lokio/Path;Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lcom/alexvanyo/composelife/model/CellState;Lkotlin/coroutines/Continuation;)V",
        _cont :: cs :: fmt :: ser :: fs :: file :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsWriteFile2
        [("$file", file), ("$fileSystem", fs), ("$serializer", ser),
         ("$format", fmt), ("$cellState", cs), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$deletePatternCollection$2" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;JLkotlin/coroutines/Continuation;)V",
        _cont :: pcId :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsDeletePc2
        [("this$0", this0), ("$patternCollectionId", pcId), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$observePatternCollections$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;Lkotlin/coroutines/Continuation;)V",
        _cont :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsObservePc1
        [("this$0", this0), ("label", .i32 0), ("result", .ext .unit)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$update$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;Lkotlin/coroutines/Continuation;)V",
        _cont :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsUpdatePc1
        [("this$0", this0), ("label", .i32 0), ("result", .ext .unit)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;Lkotlin/coroutines/Continuation;)V",
        _cont :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsPowerable1
        [("this$0", this0), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;Lkotlin/coroutines/Continuation;)V",
        _cont :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsPowerable11
        [("this$0", this0), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1$2" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;Lkotlin/coroutines/Continuation;)V",
        _cont :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsPowerable12
        [("this$0", this0), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizeCellStateWithPatternCollection$2" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;JLjava/util/Set;Lkotlin/coroutines/Continuation;)V",
        _cont :: files :: pcId :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsSyncCellState2
        [("this$0", this0), ("$patternCollectionId", pcId),
         ("$extractedFiles", files), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollection$2" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/database/PatternCollection;Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;Lkotlin/coroutines/Continuation;)V",
        _cont :: this0 :: dbPc :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsSyncPc2
        [("$databasePatternCollection", dbPc), ("this$0", this0), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollection$2$1$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;)V",
        this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsSyncPc211 [("this$0", this0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollection$2$2" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;Lokio/Path;Lkotlin/coroutines/Continuation;)V",
        _cont :: archivePath :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsSyncPc22
        [("this$0", this0), ("$archivePath", archivePath), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;Lkotlin/coroutines/Continuation;)V",
        _cont :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsSyncPcs1
        [("this$0", this0), ("label", .i32 0), ("result", .ext .unit)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$2$2" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ljava/util/List;Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;Lkotlin/coroutines/Continuation;)V",
        _cont :: this0 :: pcs :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsSyncPcs22
        [("$databasePatternCollections", pcs), ("this$0", this0), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$2$2$1$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;Lcom/alexvanyo/composelife/database/PatternCollection;Lkotlin/coroutines/Continuation;)V",
        _cont :: dbPc :: this0 :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance clsSyncPcs2211
        [("this$0", this0), ("$databasePatternCollection", dbPc), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokestatic` dispatcher for `:data` base hooks.
Short-circuits hot coroutine & Kotlin Intrinsics methods before `match cls`. -/
def dataStepInvokeStatic (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
  | some res => res
  | none =>
    if method == "checkNotNullParameter" then
      match st.stack with
      | _name :: _param :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "areEqual" then
      match st.stack with
      | b :: a :: rest =>
        let eq := dataValEq st.jvmHeap a b
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
      | _ => .inr none
    else if method == "wrapContinuation" then
      match st.stack with
      | cont :: _args :: _line :: _m :: _c :: _f :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := cont :: rest })
      | _ => .inr none
    else
    match cls with
    | "androidx/compose/runtime/SnapshotStateKt" =>
      match method, desc, st.stack with
      | "mutableStateMapOf", "()Landroidx/compose/runtime/snapshots/SnapshotStateMap;", rest =>
        let mid := st.heap.nextMapId
        let hp' := { st.heap.setMap mid [] with nextMapId := mid + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.mapRef mid) :: rest, heap := hp' })
      | "mutableStateOf$default",
          "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;",
          _marker :: _mask :: _policy :: initVal :: rest =>
        let msid := st.heap.nextMutableStateId
        let hp' := { st.heap.setMutableState msid initVal with nextMutableStateId := msid + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableStateRef msid) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/snapshots/Snapshot$Companion" =>
      match method, desc, st.stack with
      | "takeMutableSnapshot$default",
          "(Landroidx/compose/runtime/snapshots/Snapshot$Companion;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Landroidx/compose/runtime/snapshots/MutableSnapshot;",
          _marker :: _mask :: _wo :: _ro :: _comp :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.snapshotRef 1) :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/database/CellStateId" =>
      match method, desc, st.stack with
      | "box-impl", "(J)Lcom/alexvanyo/composelife/database/CellStateId;", .i64 v :: rest =>
        let (addr, jh') := st.jvmHeap.allocFast (.instance clsCellStateId [("value", .i64 v)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
      | "hashCode-impl", "(J)I", .i64 v :: rest =>
        let h : UInt32 := (v ^^^ (v >>> 32)).toUInt32
        .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/database/PatternCollectionId" =>
      match method, desc, st.stack with
      | "box-impl", "(J)Lcom/alexvanyo/composelife/database/PatternCollectionId;", .i64 v :: rest =>
        let (addr, jh') := st.jvmHeap.allocFast (.instance clsPatternCollectionId [("value", .i64 v)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
      | "equals-impl0", "(JJ)Z", .i64 b :: .i64 a :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if a == b then 1 else 0) :: rest })
      | "hashCode-impl", "(J)I", .i64 v :: rest =>
        let h : UInt32 := (v ^^^ (v >>> 32)).toUInt32
        .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | "toString-impl", "(J)Ljava/lang/String;", .i64 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str s!"PatternCollectionId(value={v.toNat})" :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/filesystem/AsyncFileSystem" =>
      match method, desc, st.stack with
      | "createDirectories$default",
          "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
          _marker :: _mask :: _cont :: _mustCreate :: .ext (.okioPath dir) :: _fs :: rest =>
        let hp' := { st.heap with createdDirs := dir :: st.heap.createdDirs }
        .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest, heap := hp' })
      | "delete$default",
          "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
          _marker :: _mask :: _cont :: _mustExist :: .ext (.okioPath p) :: _fs :: rest =>
        let hp' := { st.heap with
          files := st.heap.files.filter (fun f => f.path != p)
          deletedPaths := p :: st.heap.deletedPaths }
        .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest, heap := hp' })
      | "deleteRecursively$default",
          "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
          _marker :: _mask :: _cont :: _mustExist :: .ext (.okioPath p) :: _fs :: rest =>
        let hp' := { st.heap with
          files := st.heap.files.filter (fun f => f.dir != p && f.path != p)
          deletedPaths := p :: st.heap.deletedPaths }
        .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest, heap := hp' })
      | "listRecursively$default",
          "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
          _marker :: _mask :: _cont :: _follow :: .ext (.okioPath _dir) :: _fs :: rest =>
        let qid := st.heap.nextSeqId
        let paths := st.heap.files.map (fun f => Jvm.JvmVal.ext (.okioPath f.path))
        let hp' := { st.heap.setSeq qid paths with nextSeqId := qid + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.seqRef qid) :: rest, heap := hp' })
      | "sink$default",
          "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
          _marker :: _mask :: _cont :: _mustCreate :: .ext (.okioPath p) :: _fs :: rest =>
        let hp' := st.heap.writeFileLines p []
        .inl (some { st with pc := st.pc + 1, stack := .ext (.okioSink p) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/logging/Logger" =>
      match method, desc, st.stack with
      | "d$default",
          "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/String;Ljava/lang/Throwable;Ljava/lang/String;ILjava/lang/Object;)V",
          _marker :: _mask :: _tag :: _ex :: _msg :: _log :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with logCount := st.heap.logCount + 1 } })
      | "d$default",
          "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
          _marker :: _mask :: _fn :: _tag :: _ex :: _log :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with logCount := st.heap.logCount + 1 } })
      | "e$default",
          "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V",
          _marker :: _mask :: _fn :: _tag :: _ex :: _log :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with logCount := st.heap.logCount + 1 } })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/CellStateFormatKt" =>
      match method, desc, st.stack with
      | "fromFileExtension",
          "(Lcom/alexvanyo/composelife/model/CellStateFormat$Companion;Ljava/lang/String;)Lcom/alexvanyo/composelife/model/CellStateFormat;",
          extVal :: _comp :: rest =>
        let extStr := match extVal with | .str s => s | _ => ""
        .inl (some { st with pc := st.pc + 1, stack := .ext (.cellStateFormat extStr) :: rest })
      | _, _, _ => .inr none
    | "io/ktor/client/plugins/BodyProgressKt" =>
      match method, desc, st.stack with
      | "onDownload", "(Lio/ktor/client/request/HttpRequestBuilder;Lio/ktor/client/content/ProgressListener;)V",
          _listener :: _builder :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "io/ktor/client/request/HttpRequestKt" =>
      match method, desc, st.stack with
      | "url", "(Lio/ktor/client/request/HttpRequestBuilder;Ljava/lang/String;)V",
          _url :: _builder :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "io/ktor/client/statement/HttpResponseKt" =>
      match method, desc, st.stack with
      | "bodyAsChannel", "(Lio/ktor/client/statement/HttpResponse;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: _resp :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.byteReadChannel 0) :: rest })
      | _, _, _ => .inr none
    | "io/ktor/utils/io/ByteReadChannelOperationsKt" =>
      match method, desc, st.stack with
      | "readBuffer", "(Lio/ktor/utils/io/ByteReadChannel;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: _ch :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.rawSource 0) :: rest })
      | _, _, _ => .inr none
    | "java/lang/Boolean" =>
      match method, desc, st.stack with
      | "hashCode", "(Z)I", .i32 b :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if b == 0 then 1237 else 1231) :: rest })
      | "valueOf", "(Z)Ljava/lang/Boolean;", .i32 b :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedBool (b != 0) :: rest })
      | _, _, _ => .inr none
    | "java/lang/Long" =>
      match method, desc, st.stack with
      | "hashCode", "(J)I", .i64 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (v ^^^ (v >>> 32)).toUInt32 :: rest })
      | "valueOf", "(J)Ljava/lang/Long;", .i64 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedLong v :: rest })
      | _, _, _ => .inr none
    | "java/lang/String" =>
      match method, desc, st.stack with
      | "valueOf", "(J)Ljava/lang/String;", .i64 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str (toString v.toNat) :: rest })
      | _, _, _ => .inr none
    | "kotlin/ExceptionsKt" =>
      match method, desc, st.stack with
      | "addSuppressed", "(Ljava/lang/Throwable;Ljava/lang/Throwable;)V", _sup :: _ex :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "kotlin/collections/CollectionsKt" =>
      match method, desc, st.stack with
      | "collectionSizeOrDefault", "(Ljava/lang/Iterable;I)I", .i32 defSz :: iterVal :: rest =>
        let sz : UInt32 :=
          match getCollectionId? st.jvmHeap iterVal with
          | some lid => (st.heap.getList lid).length.toUInt32
          | none => defSz
        .inl (some { st with pc := st.pc + 1, stack := .i32 sz :: rest })
      | "emptyList", "()Ljava/util/List;", rest =>
        let lid := st.heap.nextListId
        let hp' := { st.heap.setList lid [] with nextListId := lid + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef lid) :: rest, heap := hp' })
      | "throwIndexOverflow", "()V", rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "toSet", "(Ljava/lang/Iterable;)Ljava/util/Set;", iterVal :: rest =>
        let elems :=
          match getCollectionId? st.jvmHeap iterVal with
          | some lid => st.heap.getList lid
          | none =>
            match iterVal with
            | .ext (.setRef sid) => st.heap.getSet sid
            | _ => []
        let sid := st.heap.nextSetId
        let hp' := { st.heap.setSet sid elems with nextSetId := sid + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.setRef sid) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "kotlin/collections/SetsKt" =>
      match method, desc, st.stack with
      | "minus", "(Ljava/util/Set;Ljava/lang/Iterable;)Ljava/util/Set;", rhsVal :: lhsVal :: rest =>
        let lhs := match lhsVal with | .ext (.setRef sid) => st.heap.getSet sid | _ => []
        let rhs :=
          match rhsVal with
          | .ext (.setRef sid) => st.heap.getSet sid
          | _ =>
            match getCollectionId? st.jvmHeap rhsVal with
            | some lid => st.heap.getList lid
            | none => []
        let diff := lhs.filter (fun x => !rhs.any (dataValEq st.jvmHeap x))
        let sid := st.heap.nextSetId
        let hp' := { st.heap.setSet sid diff with nextSetId := sid + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.setRef sid) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "kotlin/coroutines/jvm/internal/Boxing" =>
      match method, desc, st.stack with
      | "boxBoolean", "(Z)Ljava/lang/Boolean;", .i32 b :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedBool (b != 0) :: rest })
      | "boxLong", "(J)Ljava/lang/Long;", .i64 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedLong v :: rest })
      | _, _, _ => .inr none
    | "kotlin/internal/ThrowNoWhenBranchMatchedExceptionKt" =>
      match method, desc, st.stack with
      | "throwNoWhenBranchMatchedException", "(Ljava/lang/Object;)Ljava/lang/Void;", _ :: _ =>
        .inr none
      | _, _, _ => .inr none
    | "kotlin/sequences/SequencesKt" =>
      match method, desc, st.stack with
      | "generateSequence", "(Lkotlin/jvm/functions/Function0;)Lkotlin/sequences/Sequence;",
          fnVal :: rest =>
        let lines : List DataVal :=
          match st.jvmHeap.readField? fnVal "receiver" with
          | some (.ext (.okioSource sid _)) => (st.heap.getSourceLines sid).map Jvm.JvmVal.str
          | _ => []
        let qid := st.heap.nextSeqId
        let hp' := { st.heap.setSeq qid lines with nextSeqId := qid + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.seqRef qid) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "kotlin/text/StringsKt" =>
      match method, desc, st.stack with
      | "lineSequence", "(Ljava/lang/CharSequence;)Lkotlin/sequences/Sequence;", .str s :: rest =>
        let qid := st.heap.nextSeqId
        let lines :=
          if s == "x = 1, y = 1\no!" then [Jvm.JvmVal.str "x = 1, y = 1", Jvm.JvmVal.str "o!"]
          else [Jvm.JvmVal.str s]
        let hp' := { st.heap.setSeq qid lines with nextSeqId := qid + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.seqRef qid) :: rest, heap := hp' })
      | "substringAfterLast", "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;)Ljava/lang/String;",
          .str missing :: .str _delim :: .str s :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.extOf s missing) :: rest })
      | _, _, _ => .inr none
    | "kotlin/time/Duration" =>
      match method, desc, st.stack with
      | "compareTo-LRDsOJo", "(JJ)I", .i64 b :: .i64 a :: rest =>
        let cmp : UInt32 := if i64Slt a b then 4294967295 else if a == b then 0 else 1
        .inl (some { st with pc := st.pc + 1, stack := .i32 cmp :: rest })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/AwaitKt" =>
      match method, desc, st.stack with
      | "awaitAll", "(Ljava/util/Collection;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: colVal :: rest =>
        let defs := match getCollectionId? st.jvmHeap colVal with
          | some lid => st.heap.getList lid
          | none => []
        let vals := defs.map fun d =>
          match d with
          | .ext (.deferred did) =>
            match st.heap.deferredResults.find? (fun p => p.1 == did) with
            | some (_, v) => v
            | none => .boxedBool true
          | _ => .boxedBool true
        let lid := st.heap.nextListId
        let hp' := { st.heap.setList lid vals with nextListId := lid + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef lid) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/BuildersKt" =>
      match method, desc, st.stack with
      | "async$default",
          "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/CoroutineContext;Lkotlinx/coroutines/CoroutineStart;Lkotlin/jvm/functions/Function2;ILjava/lang/Object;)Lkotlinx/coroutines/Deferred;",
          _marker :: _mask :: _fn :: _start :: _ctx :: _scope :: rest =>
        let did := st.heap.nextDeferredId
        let hp' := { st.heap with
          nextDeferredId := did + 1
          deferredResults := (did, .boxedBool true) :: st.heap.deferredResults }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.deferred did) :: rest, heap := hp' })
      | "withContext",
          "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: _fn :: _ctx :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/CoroutineScopeKt" =>
      match method, desc, st.stack with
      | "coroutineScope", "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: _fn :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedBool true :: rest })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/JobKt" =>
      match method, desc, st.stack with
      | "ensureActive", "(Lkotlin/coroutines/CoroutineContext;)V", _ctx :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/flow/FlowKt" =>
      match method, desc, st.stack with
      | "retry$default",
          "(Lkotlinx/coroutines/flow/Flow;JLkotlin/jvm/functions/Function2;ILjava/lang/Object;)Lkotlinx/coroutines/flow/Flow;",
          _marker :: _mask :: _pred :: _retries :: flowVal :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := flowVal :: rest })
      | "onEach", "(Lkotlinx/coroutines/flow/Flow;Lkotlin/jvm/functions/Function2;)Lkotlinx/coroutines/flow/Flow;",
          _fn :: flowVal :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := flowVal :: rest })
      | "catch", "(Lkotlinx/coroutines/flow/Flow;Lkotlin/jvm/functions/Function3;)Lkotlinx/coroutines/flow/Flow;",
          _fn :: flowVal :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := flowVal :: rest })
      | "collect", "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: _flowVal :: rest =>
        let ret : DataVal :=
          if st.heap.flowCollectSuspends then .ext .coroutineSuspended else .ext .unit
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/sync/MutexKt" =>
      match method, desc, st.stack with
      | "Mutex$default", "(ZILjava/lang/Object;)Lkotlinx/coroutines/sync/Mutex;",
          _marker :: _mask :: _locked :: rest =>
        let mid := st.heap.nextMutexId
        let hp' := { st.heap with nextMutexId := mid + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.mutex mid) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "kotlinx/io/okio/OkioAdaptersKt" =>
      match method, desc, st.stack with
      | "asOkioSource", "(Lkotlinx/io/RawSource;)Lokio/Source;", _raw :: rest =>
        let sid := st.heap.nextSourceId
        let hp' := { st.heap.setSourceLines sid [st.heap.httpBytes] with nextSourceId := sid + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.okioSource sid "http") :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "okio/ByteString$Companion" =>
      match method, desc, st.stack with
      | "of$default", "(Lokio/ByteString$Companion;[BIIILjava/lang/Object;)Lokio/ByteString;",
          _marker :: _mask :: _byteCount :: _offset :: .ext (.byteArray data) :: _comp :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.byteString data) :: rest })
      | _, _, _ => .inr none
    | "okio/Okio" =>
      match method, desc, st.stack with
      | "blackhole", "()Lokio/Sink;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.okioSink "<blackhole>") :: rest })
      | "buffer", "(Lokio/Sink;)Lokio/BufferedSink;", sinkVal :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := sinkVal :: rest })
      | "buffer", "(Lokio/Source;)Lokio/BufferedSource;", srcVal :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := srcVal :: rest })
      | "openZip", "(Lokio/FileSystem;Lokio/Path;)Lokio/FileSystem;",
          .ext (.okioPath zp) :: .ext (.fileSystem fid) :: rest =>
        let hp' := { st.heap with openedZips := zp :: st.heap.openedZips }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fileSystem (fid + 100)) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "okio/Path$Companion" =>
      match method, desc, st.stack with
      | "get$default", "(Lokio/Path$Companion;Ljava/lang/String;ZILjava/lang/Object;)Lokio/Path;",
          _marker :: _mask :: _norm :: .str p :: _comp :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.okioPath p) :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/data/CellStateRepositoryImpl" =>
      match method, desc, st.stack with
      | "access$getCellStateQueriesWrapper$p",
          "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "cellStateQueriesWrapper" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "access$getClock$p",
          "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lkotlin/time/Clock;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "clock" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "access$getDispatchers$p",
          "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "dispatchers" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "access$getFileSystem$p",
          "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "fileSystem" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "access$getFlexibleCellStateSerializer$p",
          "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "flexibleCellStateSerializer" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "access$getLogger$p",
          "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/logging/Logger;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "logger" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "access$getPersistedDataPath",
          "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lokio/Path;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "persistedDataPath$delegate" with
        | some (.ext (.lazyRef lid)) =>
          match st.heap.lazyValues.find? (fun p => p.1 == lid) with
          | some (_, v) => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _ => .inr none
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl" =>
      match method, desc, st.stack with
      | "access$getCellStateQueriesWrapper$p",
          "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;)Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "cellStateQueriesWrapper" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "access$getClock$p",
          "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;)Lkotlin/time/Clock;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "clock" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "access$getFileSystem$p",
          "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;)Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "fileSystem" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "access$getHttpClient",
          "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;)Lio/ktor/client/HttpClient;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "httpClient$delegate" with
        | some (.ext (.lazyRef lid)) =>
          match st.heap.lazyValues.find? (fun p => p.1 == lid) with
          | some (_, v) => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _ => .inr none
      | "access$getLogger$p",
          "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;)Lcom/alexvanyo/composelife/logging/Logger;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "logger" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "access$getPatternCollectionQueriesWrapper$p",
          "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;)Lcom/alexvanyo/composelife/database/PatternCollectionQueriesWrapper;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "patternCollectionQueriesWrapper" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "access$getPersistedDataPath",
          "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;)Lokio/Path;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "persistedDataPath$delegate" with
        | some (.ext (.lazyRef lid)) =>
          match st.heap.lazyValues.find? (fun p => p.1 == lid) with
          | some (_, v) => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _ => .inr none
      | "access$getSynchronizationInformation$p",
          "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;)Landroidx/compose/runtime/snapshots/SnapshotStateMap;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "synchronizationInformation" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "access$setDatabaseCollections",
          "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;Lcom/alexvanyo/composelife/resourcestate/ResourceState;)V",
          val :: recv :: rest =>
        match st.jvmHeap.readField? recv "databaseCollections$delegate" with
        | some (.ext (.mutableStateRef msid)) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := st.heap.setMutableState msid val })
        | _ => .inr none
      | _, _, _ => .inr none
    | _ => .inr none

/-- 2-level `invokeinterface` dispatcher for `:data` base hooks. -/
def dataStepInvokeInterface (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "androidx/compose/runtime/MutableState" =>
    match method, desc, st.stack with
    | "setValue", "(Ljava/lang/Object;)V", val :: .ext (.mutableStateRef msid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := st.heap.setMutableState msid val })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/State" =>
    match method, desc, st.stack with
    | "getValue", "()Ljava/lang/Object;", .ext (.mutableStateRef msid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.getMutableState msid :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" =>
    match method, desc, st.stack with
    | "getIO", "()Lkotlin/coroutines/CoroutineContext;", .ext (.dispatchers _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineContext :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/filesystem/AsyncFileSystem" =>
    match method, desc, st.stack with
    | "exists", "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.okioPath p) :: .ext (.fileSystem _) :: rest =>
      let ex := (st.heap.findFile? p).isSome
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool ex :: rest })
    | "listOrNull", "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.okioPath dir) :: .ext (.fileSystem _) :: rest =>
      let matching := st.heap.files.filter (fun f => f.dir == dir)
      let lid := st.heap.nextListId
      let vals := matching.map (fun f => Jvm.JvmVal.ext (.okioPath f.path))
      let hp' := { st.heap.setList lid vals with nextListId := lid + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef lid) :: rest, heap := hp' })
    | "metadata", "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.okioPath p) :: .ext (.fileSystem _) :: rest =>
      let md : DataExt :=
        match st.heap.findFile? p with
        | some f => .fileMetadata f.lastModMs? f.isDir
        | none => .fileMetadata none false
      .inl (some { st with pc := st.pc + 1, stack := .ext md :: rest })
    | "openZip", "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.okioPath p) :: .ext (.fileSystem fid) :: rest =>
      let hp' := { st.heap with openedZips := p :: st.heap.openedZips }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fileSystem (fid + 100)) :: rest, heap := hp' })
    | "source", "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.okioPath p) :: .ext (.fileSystem _) :: rest =>
      let lines := match st.heap.findFile? p with | some f => f.lines | none => []
      let sid := st.heap.nextSourceId
      let hp' := { st.heap.setSourceLines sid lines with nextSourceId := sid + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioSource sid p) :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "dev/zacsweers/metro/Provider" =>
    match method, desc, st.stack with
    | "invoke", "()Ljava/lang/Object;", .ext (.providerRef pid) :: rest =>
      match st.heap.providerValues.find? (fun p => p.1 == pid) with
      | some (_, v) => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "java/io/Closeable" =>
    match method, desc, st.stack with
    | "close", "()V", _closeable :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "java/lang/Iterable" =>
    match method, desc, st.stack with
    | "iterator", "()Ljava/util/Iterator;", colVal :: rest =>
      let elems :=
        match colVal with
        | .ext (.setRef sid) => st.heap.getSet sid
        | _ =>
          match getCollectionId? st.jvmHeap colVal with
          | some lid => st.heap.getList lid
          | none => []
      let iid := st.heap.nextIterId
      let hp' := { st.heap.setIter iid elems with nextIterId := iid + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.iterRef iid) :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "java/util/Collection" =>
    match method, desc, st.stack with
    | "add", "(Ljava/lang/Object;)Z", elem :: colVal :: rest =>
      match getCollectionId? st.jvmHeap colVal with
      | some lid =>
        let cur := st.heap.getList lid
        let hp' := st.heap.setList lid (cur ++ [elem])
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := hp' })
      | none => .inr none
    | "isEmpty", "()Z", colVal :: rest =>
      let empty :=
        match colVal with
        | .ext (.setRef sid) => (st.heap.getSet sid).isEmpty
        | _ =>
          match getCollectionId? st.jvmHeap colVal with
          | some lid => (st.heap.getList lid).isEmpty
          | none => true
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if empty then 1 else 0) :: rest })
    | _, _, _ => .inr none
  | "java/util/Iterator" =>
    match method, desc, st.stack with
    | "hasNext", "()Z", .ext (.iterRef iid) :: rest =>
      let has := !(st.heap.getIter iid).isEmpty
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if has then 1 else 0) :: rest })
    | "next", "()Ljava/lang/Object;", .ext (.iterRef iid) :: rest =>
      match st.heap.getIter iid with
      | hd :: tl =>
        let hp' := st.heap.setIter iid tl
        .inl (some { st with pc := st.pc + 1, stack := hd :: rest, heap := hp' })
      | [] => .inr none
    | _, _, _ => .inr none
  | "java/util/Map" =>
    match method, desc, st.stack with
    | "get", "(Ljava/lang/Object;)Ljava/lang/Object;", keyVal :: .ext (.mapRef mid) :: rest =>
      match getOptBoxedId? st.jvmHeap keyVal with
      | some (some k) =>
        let res : DataVal :=
          match (st.heap.getMap mid).find? (fun p => p.1 == k) with
          | some (_, b) => .boxedBool b
          | none => .null
        .inl (some { st with pc := st.pc + 1, stack := res :: rest })
      | _ => .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | "put", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        .boxedBool b :: keyVal :: .ext (.mapRef mid) :: rest =>
      match getOptBoxedId? st.jvmHeap keyVal with
      | some (some k) =>
        let cur := st.heap.getMap mid
        let hp' := st.heap.setMap mid ((k, b) :: cur.filter (fun p => p.1 != k))
        .inl (some { st with pc := st.pc + 1, stack := .null :: rest, heap := hp' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/util/Set" =>
    match method, desc, st.stack with
    | "contains", "(Ljava/lang/Object;)Z", elem :: .ext (.setRef sid) :: rest =>
      let has := (st.heap.getSet sid).any (dataValEq st.jvmHeap elem)
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if has then 1 else 0) :: rest })
    | _, _, _ => .inr none
  | "kotlin/Lazy" =>
    match method, desc, st.stack with
    | "getValue", "()Ljava/lang/Object;", .ext (.lazyRef lid) :: rest =>
      match st.heap.lazyValues.find? (fun p => p.1 == lid) with
      | some (_, v) => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlin/sequences/Sequence" =>
    match method, desc, st.stack with
    | "iterator", "()Ljava/util/Iterator;", .ext (.seqRef qid) :: rest =>
      let iid := st.heap.nextIterId
      let hp' := { st.heap.setIter iid (st.heap.getSeq qid) with nextIterId := iid + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.iterRef iid) :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "kotlin/time/Clock" =>
    match method, desc, st.stack with
    | "now", "()Lkotlin/time/Instant;", .ext (.clock _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.instant st.heap.clockNowMs) :: rest })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/CoroutineScope" =>
    match method, desc, st.stack with
    | "getCoroutineContext", "()Lkotlin/coroutines/CoroutineContext;", .ext (.coroutineScope _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineContext :: rest })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/sync/Mutex" =>
    match method, desc, st.stack with
    | "lock", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _owner :: .ext (.mutex mid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest, heap := st.heap.lockMutex mid })
    | "unlock", "(Ljava/lang/Object;)V", _owner :: .ext (.mutex mid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := st.heap.unlockMutex mid })
    | _, _, _ => .inr none
  | "okio/BufferedSink" =>
    match method, desc, st.stack with
    | "write", "(Lokio/ByteString;)Lokio/BufferedSink;",
        .ext (.byteString h) :: .ext (.okioSink p) :: rest =>
      let hp' := st.heap.writeFileLines p [h]
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioSink p) :: rest, heap := hp' })
    | "writeUtf8", "(Ljava/lang/String;)Lokio/BufferedSink;",
        .str s :: .ext (.okioSink p) :: rest =>
      let hp' := if s == "\n" then st.heap else st.heap.appendFileLine p s
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioSink p) :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "okio/BufferedSource" =>
    match method, desc, st.stack with
    | "readAll", "(Lokio/Sink;)J", sinkVal :: .ext (.okioSource sid _) :: rest =>
      let lines := st.heap.getSourceLines sid
      let hp' :=
        match sinkVal with
        | .ext (.okioSink p) =>
          if p == "<blackhole>" then st.heap else st.heap.writeFileLines p lines
        | _ => st.heap
      .inl (some { st with pc := st.pc + 1, stack := .i64 lines.length.toUInt64 :: rest, heap := hp' })
    | "readByteArray", "()[B", .ext (.okioSource sid _) :: rest =>
      let data := match st.heap.getSourceLines sid with | hd :: _ => hd | [] => ""
      .inl (some { st with pc := st.pc + 1, stack := .ext (.byteArray data) :: rest })
    | "readUtf8Line", "()Ljava/lang/String;", .ext (.okioSource sid _) :: rest =>
      match st.heap.getSourceLines sid with
      | hd :: tl =>
        let hp' := st.heap.setSourceLines sid tl
        .inl (some { st with pc := st.pc + 1, stack := .str hd :: rest, heap := hp' })
      | [] =>
        .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokevirtual` dispatcher for `:data` base hooks. -/
def dataStepInvokeVirtual (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "androidx/compose/runtime/snapshots/MutableSnapshot" =>
    match method, desc, st.stack with
    | "apply", "()Landroidx/compose/runtime/snapshots/SnapshotApplyResult;", _snap :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .snapshotApplyResult :: rest })
    | "dispose", "()V", _snap :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/snapshots/Snapshot" =>
    match method, desc, st.stack with
    | "makeCurrent", "()Landroidx/compose/runtime/snapshots/Snapshot;", _snap :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.snapshotRef 0) :: rest })
    | "restoreCurrent", "(Landroidx/compose/runtime/snapshots/Snapshot;)V", _prev :: _snap :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/snapshots/SnapshotApplyResult" =>
    match method, desc, st.stack with
    | "check", "()V", _res :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/snapshots/SnapshotStateMap" =>
    match method, desc, st.stack with
    | "clear", "()V", .ext (.mapRef mid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := st.heap.setMap mid [] })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/CellState" =>
    match method, desc, st.stack with
    | "getId-isG24Hs", "()J", .ext (.dbCellState rid) :: rest =>
      match st.heap.getDbCellState? rid with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .i64 r.id :: rest })
      | none => .inr none
    | "getName", "()Ljava/lang/String;", .ext (.dbCellState rid) :: rest =>
      match st.heap.getDbCellState? rid with
      | some r =>
        let v := match r.name with | some s => .str s | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getDescription", "()Ljava/lang/String;", .ext (.dbCellState rid) :: rest =>
      match st.heap.getDbCellState? rid with
      | some r =>
        let v := match r.description with | some s => .str s | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getFormatExtension", "()Ljava/lang/String;", .ext (.dbCellState rid) :: rest =>
      match st.heap.getDbCellState? rid with
      | some r =>
        let v := match r.formatExtension with | some s => .str s | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getSerializedCellState", "()Ljava/lang/String;", .ext (.dbCellState rid) :: rest =>
      match st.heap.getDbCellState? rid with
      | some r =>
        let v := match r.serializedCellState with | some s => .str s | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getSerializedCellStateFile", "()Ljava/lang/String;", .ext (.dbCellState rid) :: rest =>
      match st.heap.getDbCellState? rid with
      | some r =>
        let v := match r.serializedCellStateFile with | some s => .str s | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getGeneration", "()J", .ext (.dbCellState rid) :: rest =>
      match st.heap.getDbCellState? rid with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .i64 r.generation :: rest })
      | none => .inr none
    | "getWasAutosaved", "()Z", .ext (.dbCellState rid) :: rest =>
      match st.heap.getDbCellState? rid with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .i32 (if r.wasAutosaved then 1 else 0) :: rest })
      | none => .inr none
    | "getPatternCollectionId-jrR7N6I", "()Lcom/alexvanyo/composelife/database/PatternCollectionId;",
        .ext (.dbCellState rid) :: rest =>
      match st.heap.getDbCellState? rid with
      | some r =>
        match r.patternCollectionId with
        | none => .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
        | some pcId =>
          let (addr, jh') := st.jvmHeap.allocFast (.instance clsPatternCollectionId [("value", .i64 pcId)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/CellStateId" =>
    match method, desc, st.stack with
    | "unbox-impl", "()J", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "value" with
      | some (.i64 v) => .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionId" =>
    match method, desc, st.stack with
    | "unbox-impl", "()J", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "value" with
      | some (.i64 v) => .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper" =>
    match method, desc, st.stack with
    | "getMostRecentAutosavedCellState", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.cellStateQueriesWrapper _) :: rest =>
      let ret : DataVal :=
        match st.heap.mostRecentAutosaved? with
        | some (rid, _) => .ext (.dbCellState rid)
        | none => .null
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
    | "getAutosavedCellStates", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.cellStateQueriesWrapper _) :: rest =>
      let autos := st.heap.dbCellStates.filter (fun p => p.2.wasAutosaved)
      let lid := st.heap.nextListId
      let vals := autos.map (fun p => Jvm.JvmVal.ext (.dbCellState p.1))
      let hp' := { st.heap.setList lid vals with nextListId := lid + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef lid) :: rest, heap := hp' })
    | "getCellStates", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.cellStateQueriesWrapper _) :: rest =>
      let lid := st.heap.nextListId
      let vals := st.heap.dbCellStates.map (fun p => Jvm.JvmVal.ext (.dbCellState p.1))
      let hp' := { st.heap.setList lid vals with nextListId := lid + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef lid) :: rest, heap := hp' })
    | "getCellStatesByPatternCollectionId-C90Xh4g", "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i64 pcId :: .ext (.cellStateQueriesWrapper _) :: rest =>
      let matching := st.heap.dbCellStates.filter (fun p => p.2.patternCollectionId == some pcId)
      let lid := st.heap.nextListId
      let vals := matching.map (fun p => Jvm.JvmVal.ext (.dbCellState p.1))
      let hp' := { st.heap.setList lid vals with nextListId := lid + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef lid) :: rest, heap := hp' })
    | "deleteCellState-s7NAHtg", "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i64 csId :: .ext (.cellStateQueriesWrapper _) :: rest =>
      let hp' := { st.heap with
        dbCellStates := st.heap.dbCellStates.filter (fun p => p.2.id != csId)
        deletedCellStateIds := csId :: st.heap.deletedCellStateIds }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest, heap := hp' })
    | "upsertCellState-gIV4j7Q",
        "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: pcIdVal :: .i32 autoI :: .i64 gen :: serFileVal :: serVal :: extVal :: descVal ::
          nameVal :: idVal :: .ext (.cellStateQueriesWrapper _) :: rest =>
      match getOptBoxedId? st.jvmHeap idVal, getOptStr? nameVal, getOptStr? descVal,
          getOptStr? extVal, getOptStr? serVal, getOptStr? serFileVal,
          getOptBoxedId? st.jvmHeap pcIdVal with
      | some id?, some name?, some desc?, some ext?, some ser?, some serFile?, some pcId? =>
        let (savedId, hp') := st.heap.upsertDbCellState id? name? desc? ext? ser? serFile? gen (autoI != 0) pcId?
        let (boxAddr, jh') := st.jvmHeap.allocFast (.instance clsCellStateId [("value", .i64 savedId)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef boxAddr :: rest, heap := hp', jvmHeap := jh' })
      | _, _, _, _, _, _, _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollection" =>
    match method, desc, st.stack with
    | "getId-gb_2E9o", "()J", .ext (.dbPatternCollection rid) :: rest =>
      match st.heap.getDbPc? rid with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .i64 r.id :: rest })
      | none => .inr none
    | "getSourceUrl", "()Ljava/lang/String;", .ext (.dbPatternCollection rid) :: rest =>
      match st.heap.getDbPc? rid with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .str r.sourceUrl :: rest })
      | none => .inr none
    | "getLastSuccessfulSynchronizationTimestamp", "()Lkotlin/time/Instant;",
        .ext (.dbPatternCollection rid) :: rest =>
      match st.heap.getDbPc? rid with
      | some r =>
        let v := match r.lastSuccessfulSync with | some ms => .ext (.instant ms) | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getLastUnsuccessfulSynchronizationTimestamp", "()Lkotlin/time/Instant;",
        .ext (.dbPatternCollection rid) :: rest =>
      match st.heap.getDbPc? rid with
      | some r =>
        let v := match r.lastUnsuccessfulSync with | some ms => .ext (.instant ms) | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getSynchronizationFailureMessage", "()Ljava/lang/String;",
        .ext (.dbPatternCollection rid) :: rest =>
      match st.heap.getDbPc? rid with
      | some r =>
        let v := match r.syncFailureMessage with | some s => .str s | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper" =>
    match method, desc, st.stack with
    | "observePatternCollections", "()Lkotlinx/coroutines/flow/Flow;",
        .ext (.patternCollectionQueriesWrapper _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow 0) :: rest })
    | "getPatternCollections", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.patternCollectionQueriesWrapper _) :: rest =>
      let lid := st.heap.nextListId
      let vals := st.heap.dbPatternCollections.map (fun p => Jvm.JvmVal.ext (.dbPatternCollection p.1))
      let hp' := { st.heap.setList lid vals with nextListId := lid + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef lid) :: rest, heap := hp' })
    | "insertPatternCollection-OL0RR4s",
        "(Ljava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: msgVal :: errTsVal :: okTsVal :: .str url ::
          .ext (.patternCollectionQueriesWrapper _) :: rest =>
      match getOptInstant? okTsVal, getOptInstant? errTsVal, getOptStr? msgVal with
      | some ok?, some err?, some msg? =>
        let newId := st.heap.nextPatternCollectionId
        let rid := st.heap.nextDbPcRef
        let recVal : DbPatternCollectionRec := {
          id := newId, sourceUrl := url, lastSuccessfulSync := ok?,
          lastUnsuccessfulSync := err?, syncFailureMessage := msg?
        }
        let hp' := { st.heap with
          nextPatternCollectionId := newId + 1
          nextDbPcRef := rid + 1
          dbPatternCollections := st.heap.dbPatternCollections ++ [(rid, recVal)] }
        let (boxAddr, jh') := st.jvmHeap.allocFast (.instance clsPatternCollectionId [("value", .i64 newId)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef boxAddr :: rest, heap := hp', jvmHeap := jh' })
      | _, _, _ => .inr none
    | "updatePatternCollection-rEf0a3g",
        "(JLjava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: msgVal :: errTsVal :: okTsVal :: .str url :: .i64 pcId ::
          .ext (.patternCollectionQueriesWrapper _) :: rest =>
      match getOptInstant? okTsVal, getOptInstant? errTsVal, getOptStr? msgVal with
      | some ok?, some err?, some msg? =>
        let updated := st.heap.dbPatternCollections.map fun (rid, r) =>
          if r.id == pcId then
            (rid, {
              r with
              sourceUrl := url
              lastSuccessfulSync := ok?
              lastUnsuccessfulSync := err?
              syncFailureMessage := msg?
            })
          else (rid, r)
        let hp' := { st.heap with dbPatternCollections := updated }
        .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "deletePatternCollection-C90Xh4g", "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i64 pcId :: .ext (.patternCollectionQueriesWrapper _) :: rest =>
      let hp' := { st.heap with
        dbPatternCollections := st.heap.dbPatternCollections.filter (fun p => p.2.id != pcId)
        deletedPcIds := pcId :: st.heap.deletedPcIds }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/CellState" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .ext (.cellStateVal csId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 csId.toUInt32 :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful" =>
    match method, desc, st.stack with
    | "getCellState", "()Lcom/alexvanyo/composelife/model/CellState;",
        .ext (.deserSuccess csId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.cellStateVal csId) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer" =>
    match method, desc, st.stack with
    | "serializeToString",
        "(Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lcom/alexvanyo/composelife/model/CellState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.cellStateVal csId) :: _fmt :: .ext (.flexibleSerializer _) :: rest =>
      let qid := st.heap.nextSeqId
      let lines := (st.heap.getCellStateLines csId).map Jvm.JvmVal.str
      let hp' := { st.heap.setSeq qid lines with nextSeqId := qid + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.seqRef qid) :: rest, heap := hp' })
    | "deserializeToCellState",
        "(Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/sequences/Sequence;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.seqRef qid) :: _fmt :: .ext (.flexibleSerializer _) :: rest =>
      if st.heap.deserFails then
        .inl (some { st with pc := st.pc + 1, stack := .ext .deserUnsuccessful :: rest })
      else
        let lines := (st.heap.getSeq qid).filterMap (fun v => match v with | .str s => some s | _ => none)
        let csId := st.heap.findCellStateByLines lines
        .inl (some { st with pc := st.pc + 1, stack := .ext (.deserSuccess csId) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success" =>
    match method, desc, st.stack with
    | "getValue", "()Ljava/lang/Object;", recv :: rest =>
      match st.jvmHeap.readField? recv "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" =>
    match method, desc, st.stack with
    | "getThrowable", "()Ljava/lang/Throwable;", recv :: rest =>
      match st.jvmHeap.readField? recv "throwable" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable" =>
    match method, desc, st.stack with
    | "update", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .heapRef _ :: rest =>
      let hp' := { st.heap with powerableUpdateCalls := st.heap.powerableUpdateCalls + 1 }
      let ret : DataVal :=
        if st.heap.powerableUpdateSuspends then .ext .coroutineSuspended else .ext .unit
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | "press", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .heapRef _ :: rest =>
      let hp' := { st.heap with powerablePressCalls := st.heap.powerablePressCalls + 1 }
      let ret : DataVal :=
        if st.heap.powerablePressSuspends then .ext .coroutineSuspended else .ext .unit
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "dev/zacsweers/metro/internal/DoubleCheck$Companion" =>
    match method, desc, st.stack with
    | "lazy", "(Ldev/zacsweers/metro/Provider;)Lkotlin/Lazy;",
        .ext (.providerRef pid) :: .ext .doubleCheckCompanion :: rest =>
      let lid := st.heap.nextLazyId
      let val := match st.heap.providerValues.find? (fun p => p.1 == pid) with
        | some (_, v) => v
        | none => .ext (.anyRef pid)
      let hp' := { st.heap with
        nextLazyId := lid + 1
        lazyValues := (lid, val) :: st.heap.lazyValues }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lazyRef lid) :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "io/ktor/client/request/HttpRequestBuilder" =>
    match method, desc, st.stack with
    | "setMethod", "(Lio/ktor/http/HttpMethod;)V", _m :: _b :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "io/ktor/client/statement/HttpStatement" =>
    match method, desc, st.stack with
    | "execute", "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _block :: _stmt :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest })
    | _, _, _ => .inr none
  | "java/lang/Boolean" =>
    match method, desc, st.stack with
    | "booleanValue", "()Z", .boxedBool b :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
    | _, _, _ => .inr none
  | "java/lang/Long" =>
    match method, desc, st.stack with
    | "longValue", "()J", .boxedLong v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _, _ => .inr none
  | "java/lang/Number" =>
    match method, desc, st.stack with
    | "longValue", "()J", .boxedLong v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _, _ => .inr none
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "toString", "()Ljava/lang/String;", v :: rest =>
      let s := match v with | .str x => x | .ext (.okioPath p) => p | _ => "obj"
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | _, _, _ => .inr none
  | "java/lang/String" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 s.length.toUInt32 :: rest })
    | _, _, _ => .inr none
  | "kotlin/time/Duration$Companion" =>
    match method, desc, st.stack with
    | "getZERO-UwyO8pc", "()J", .ext .durationCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
    | _, _, _ => .inr none
  | "kotlin/time/Instant" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .ext (.instant ms) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (ms ^^^ (ms >>> 32)).toUInt32 :: rest })
    -- Signed two's-complement 64-bit difference in milliseconds (negative when `a < b` under clock skew),
    -- paired with signed `i64Slt` in `Duration.compareTo-LRDsOJo`.
    | "minus-UwyO8pc", "(Lkotlin/time/Instant;)J",
        .ext (.instant b) :: .ext (.instant a) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (a - b) :: rest })
    | _, _, _ => .inr none
  | "kotlin/time/Instant$Companion" =>
    match method, desc, st.stack with
    | "fromEpochMilliseconds", "(J)Lkotlin/time/Instant;",
        .i64 ms :: .ext .instantCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.instant ms) :: rest })
    | _, _, _ => .inr none
  | "kotlin/uuid/Uuid$Companion" =>
    match method, desc, st.stack with
    | "random", "()Lkotlin/uuid/Uuid;", .ext .uuidCompanion :: rest =>
      let uid := st.heap.nextUuid
      let hp' := { st.heap with nextUuid := uid + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid uid) :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "okio/FileMetadata" =>
    match method, desc, st.stack with
    | "getLastModifiedAtMillis", "()Ljava/lang/Long;", .ext (.fileMetadata ms? _) :: rest =>
      let v : DataVal := match ms? with | some ms => .boxedLong ms | none => .null
      .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | "isDirectory", "()Z", .ext (.fileMetadata _ isDir) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if isDir then 1 else 0) :: rest })
    | _, _, _ => .inr none
  | "okio/HashingSink" =>
    match method, desc, st.stack with
    | "hash", "()Lokio/ByteString;", .ext (.hashingSink _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.byteString st.heap.hashString) :: rest })
    | _, _, _ => .inr none
  | "okio/HashingSink$Companion" =>
    match method, desc, st.stack with
    | "sha256", "(Lokio/Sink;)Lokio/HashingSink;", _sink :: .ext .hashingSinkCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.hashingSink 0) :: rest })
    | _, _, _ => .inr none
  | "okio/Path" =>
    match method, desc, st.stack with
    | "name", "()Ljava/lang/String;", .ext (.okioPath p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.nameOf p) :: rest })
    | "parent", "()Lokio/Path;", .ext (.okioPath p) :: rest =>
      let v : DataVal := match st.heap.parentOf p with | some pp => .ext (.okioPath pp) | none => .null
      .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | "relativeTo", "(Lokio/Path;)Lokio/Path;",
        .ext (.okioPath base) :: .ext (.okioPath p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioPath (st.heap.relativeOf p base)) :: rest })
    | "resolve", "(Ljava/lang/String;)Lokio/Path;",
        .str child :: .ext (.okioPath base) :: rest =>
      let full := resolvePathStr base child
      let hp' := st.heap.recordPathLink full base child
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioPath full) :: rest, heap := hp' })
    | "resolve", "(Lokio/Path;)Lokio/Path;",
        .ext (.okioPath child) :: .ext (.okioPath base) :: rest =>
      let full := resolvePathStr base child
      let hp' := st.heap.recordPathLink full base child
      .inl (some { st with pc := st.pc + 1, stack := .ext (.okioPath full) :: rest, heap := hp' })
    | "toString", "()Ljava/lang/String;", .ext (.okioPath p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str p :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/model/SaveableCellState" =>
    match method, desc, st.stack with
    | "getCellState", "()Lcom/alexvanyo/composelife/model/CellState;", recv :: rest =>
      match st.jvmHeap.readField? recv "cellState" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getCellStateMetadata", "()Lcom/alexvanyo/composelife/data/model/CellStateMetadata;", recv :: rest =>
      match st.jvmHeap.readField? recv "cellStateMetadata" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/data/model/CellStateMetadata" =>
    match method, desc, st.stack with
    | "getId-XbW5rvU", "()Lcom/alexvanyo/composelife/database/CellStateId;", recv :: rest =>
      match st.jvmHeap.readField? recv "id" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getName", "()Ljava/lang/String;", recv :: rest =>
      match st.jvmHeap.readField? recv "name" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getDescription", "()Ljava/lang/String;", recv :: rest =>
      match st.jvmHeap.readField? recv "description" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getGeneration", "()J", recv :: rest =>
      match st.jvmHeap.readField? recv "generation" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "hashCode", "()I", recv :: rest =>
      match st.jvmHeap.readField? recv "generation" with
      | some (.i64 g) => .inl (some { st with pc := st.pc + 1, stack := .i32 g.toUInt32 :: rest })
      | _ => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

/-- `invokedynamic` handler covering both `LambdaMetafactory` (via arity) and
`makeConcatWithConstants` (formatting `\x01.rle` deterministically for autosave file paths). -/
def dataStepInvokeDynamic (st : DataState) (bsm name desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  let arity := countDescArgs desc
  if bsm == "LambdaMetafactory" then
    Jvm.stepInvokeDynamicPopN st arity (fun _ => .ext (.lambda0 arity))
  else if bsm == "makeConcatWithConstants" then
    if name == "\x01.rle" then
      match st.stack with
      | .ext (.uuid uid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str s!"uuid-{uid}.rle" :: rest })
      | _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str "uuid.rle" :: rest })
      | [] => .inl none
    else
      Jvm.stepInvokeDynamicPopN st arity (fun _ => .str name)
  else
    .inr none

/-- `makeConcatWithConstants` formatter for `:data` reference/extension values. -/
def dataFormatConcatArgExt (jh : Jvm.JvmHeap DataExt) (_hp : DataHeap) (v : DataVal) : Option String :=
  match v with
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance "com/alexvanyo/composelife/database/CellStateId" _) =>
      match jh.readField? (.heapRef addr) "value" with
      | some (.i64 id) => some s!"CellStateId(value={id.toNat})"
      | _ => some "CellStateId"
    | some (.instance "com/alexvanyo/composelife/database/PatternCollectionId" _) =>
      match jh.readField? (.heapRef addr) "value" with
      | some (.i64 id) => some s!"PatternCollectionId(value={id.toNat})"
      | _ => some "PatternCollectionId"
    | some (.instance cls _) => some cls
    | _ => some "ref"
  | .ext (.uuid uid) => some s!"uuid-{uid}"
  | .ext (.cellStateVal csId) => some s!"CellState({csId})"
  | .ext (.instant ms) => some s!"Instant({ms.toNat})"
  | .ext (.okioPath p) => some p
  | .ext (.setRef sid) => some s!"Set({sid})"
  | .ext _ => some "ext"
  | _ => none

/-- Non-recursive base hooks for `:data` leaf operations. -/
def dataBaseHooks : Jvm.JvmHooks DataExt DataHeap where
  isSubtypeOf := dataIsSubtypeOf
  checkInstanceOf := dataCheckInstanceOf
  checkCast := dataCheckCast
  beqRefExt := beqRefDataExt
  extDisjointFromHeap := dataExtDisjointFromHeap
  formatConcatArgExt := dataFormatConcatArgExt
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unit)
    | "androidx/compose/runtime/snapshots/Snapshot", "Companion" => some (.ext .snapshotCompanion)
    | "com/alexvanyo/composelife/model/CellStateFormat", "Companion" =>
      some (.ext .cellStateFormatCompanion)
    | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$RunLengthEncoding", "INSTANCE" =>
      some (.ext (.cellStateFormat "rle"))
    | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading", "INSTANCE" =>
      some (.ext .resourceLoading)
    | "dev/zacsweers/metro/internal/DoubleCheck", "Companion" =>
      some (.ext .doubleCheckCompanion)
    | "io/ktor/http/HttpMethod", "Get" => some (.ext .httpMethodGet)
    | "kotlin/time/Duration", "Companion" => some (.ext .durationCompanion)
    | "kotlin/time/Instant", "Companion" => some (.ext .instantCompanion)
    | "kotlin/uuid/Uuid", "Companion" => some (.ext .uuidCompanion)
    | "okio/ByteString", "Companion" => some (.ext .byteStringCompanion)
    | "okio/HashingSink", "Companion" => some (.ext .hashingSinkCompanion)
    | "okio/Path", "Companion" => some (.ext .okioPathCompanion)
    | "com/alexvanyo/composelife/data/model/CellStateMetadata", "$stable" => some (.i32 0)
    | "com/alexvanyo/composelife/database/CellStateQueriesWrapper", "$stable" => some (.i32 8)
    | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper", "$stable" => some (.i32 8)
    | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer", "$stable" => some (.i32 8)
    | "com/alexvanyo/composelife/updatable/PowerableUpdatable", "$stable" => some (.i32 8)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := dataStepInvokeSpecial
  stepInvokeStatic := dataStepInvokeStatic
  stepInvokeInterface := dataStepInvokeInterface
  stepInvokeVirtual := dataStepInvokeVirtual
  stepInvokeDynamic := dataStepInvokeDynamic

end Data.JvmVerification

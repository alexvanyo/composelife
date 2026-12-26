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

import Jvm.Semantics
import ComposeLife.Data.Model
import ComposeLife.Database.Contract
import ComposeLife.Updatable.Contract

namespace ComposeLife.Data.Contract

open Data.Model

/-- Exact JVM class, method, and descriptor strings for `:data` repository entrypoints. -/
def cellStateRepositoryClass : String :=
  "com/alexvanyo/composelife/data/CellStateRepository"
def cellStateRepositoryImplClass : String :=
  "com/alexvanyo/composelife/data/CellStateRepositoryImpl"
def patternCollectionRepositoryClass : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepository"
def patternCollectionRepositoryImplClass : String :=
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl"
def cellStateMetadataClass : String :=
  "com/alexvanyo/composelife/data/model/CellStateMetadata"
def saveableCellStateClass : String :=
  "com/alexvanyo/composelife/data/model/SaveableCellState"
def patternCollectionClass : String :=
  "com/alexvanyo/composelife/data/model/PatternCollection"

def autosaveCellStateMethod : String := "autosaveCellState"
def autosaveCellStateDesc : String :=
  "(Lcom/alexvanyo/composelife/data/model/SaveableCellState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
def getAutosavedCellStateMethod : String := "getAutosavedCellState"
def getAutosavedCellStateDesc : String :=
  "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
def updateMethod : String := "update"
def updateDesc : String := "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
def observePatternCollectionsMethod : String := "observePatternCollections"
def observePatternCollectionsDesc : String := "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
def synchronizePatternCollectionsMethod : String := "synchronizePatternCollections"
def synchronizePatternCollectionsDesc : String := "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"

/-- Cross-module assume-guarantee contract for `CellStateRepositoryImpl` exported to downstream
modules (`:ui-app`, `:desktop-app`):
- `autosaveThenGetAutosaved`: calling `autosaveCellState` followed by `getAutosavedCellState`
  reconstructs the exact `SaveableCellState` (live cell state, name, description, generation,
  `wasAutosaved = true`, and assigned `CellStateId`).

Discharged against compiled `:data` JVM bytecode in
`data/lean/proofs/KotlinJvmEquiv/CellStateRepositoryEquiv.lean`. -/
structure CellStateRepositoryContract {Ext Heap : Type}
    (invokeAutosave : SaveableCellStateModel → Heap → Option (UInt64 × Heap))
    (invokeGetAutosaved : Heap → Option (Option SaveableCellStateModel × Heap)) : Prop where
  autosaveThenGetAutosaved :
    ∀ (scs : SaveableCellStateModel) (hp : Heap),
      scs.cellStateMetadata.id = none →
      ∃ savedId hp1 hp2 restored,
        invokeAutosave scs hp = some (savedId, hp1) ∧
        invokeGetAutosaved hp1 = some (some restored, hp2) ∧
        restored.cellState = scs.cellState ∧
        restored.cellStateMetadata.id = some ⟨savedId⟩ ∧
        restored.cellStateMetadata.name = scs.cellStateMetadata.name ∧
        restored.cellStateMetadata.description = scs.cellStateMetadata.description ∧
        restored.cellStateMetadata.generation = scs.cellStateMetadata.generation ∧
        restored.cellStateMetadata.wasAutosaved = true

/-- Cross-module assume-guarantee contract for `PatternCollectionRepositoryImpl` exported to
downstream modules (`:ui-app`, `:desktop-app`):
- `updateDelegatesToPowerable`: calling `update()` delegates directly to `powerableUpdatable.update()`
  and suspends with `COROUTINE_SUSPENDED` (matching `ComposeLife.Updatable.Contract`).
- `observeDelegatesToPowerablePress`: calling `observePatternCollections()` delegates directly to
  `powerableUpdatable.press()` and suspends with `COROUTINE_SUSPENDED`.
- `synchronizeClearsMapAndUnlocks`: calling `synchronizePatternCollections()` executes under
  `synchronizeMutex`, synchronizes collections, and leaves `synchronizationInformation` empty and
  `synchronizeMutex` unlocked upon return.

Discharged against compiled `:data` JVM bytecode in
`data/lean/proofs/KotlinJvmEquiv/PatternCollectionSyncEquiv.lean`. -/
structure PatternCollectionRepositoryContract {Ext Heap : Type}
    (powerableUpdateCallsOf : Heap → Nat)
    (powerablePressCallsOf : Heap → Nat)
    (syncMapSizeOf : Heap → Nat)
    (syncMutexLockedOf : Heap → Bool)
    (invokeUpdate : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeObserve : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokeSync : Heap → Option (Bool × Heap))
    (suspendedVal : Jvm.JvmVal Ext) : Prop where
  updateDelegatesToPowerable :
    ∀ hp,
      ∃ hp',
        invokeUpdate hp = some (suspendedVal, hp') ∧
        powerableUpdateCallsOf hp' = powerableUpdateCallsOf hp + 1
  observeDelegatesToPowerablePress :
    ∀ hp,
      ∃ hp',
        invokeObserve hp = some (suspendedVal, hp') ∧
        powerablePressCallsOf hp' = powerablePressCallsOf hp + 1
  synchronizeClearsMapAndUnlocks :
    ∀ hp,
      syncMutexLockedOf hp = false →
      ∃ ok hp',
        invokeSync hp = some (ok, hp') ∧
        syncMapSizeOf hp' = 0 ∧
        syncMutexLockedOf hp' = false

end ComposeLife.Data.Contract

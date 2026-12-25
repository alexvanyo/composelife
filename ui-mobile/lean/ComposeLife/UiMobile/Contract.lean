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
import ComposeLife.UiMobile.Model

namespace ComposeLife.UiMobile.Contract

open UiMobile.SceneStrategiesModel

/-- Exact JVM class, method, and descriptor strings for `DialogSceneStrategy` and
    `ListDetailSceneStrategy`. -/
def dialogSceneStrategyClass : String :=
  "com/alexvanyo/composelife/ui/mobile/component/DialogSceneStrategy"
def dialogSceneClass : String :=
  "com/alexvanyo/composelife/ui/mobile/component/DialogScene"
def listDetailSceneStrategyClass : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ListDetailSceneStrategy"
def listDetailPaneSceneClass : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScene"
def calculateSceneMethod : String := "calculateScene"
def calculateSceneDesc : String :=
  "(Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategyScope;Ljava/util/List;)Landroidx/navigation3/scene/Scene;"

/-- Cross-module assume-guarantee contract for `DialogSceneStrategy.calculateScene`:
    returns `null` when the wrapped strategy returns `null`, returns the wrapped scene unchanged when
    any entry is not dialogable, and allocates a `DialogScene` matching `dialogSceneStrategyCalculate`
    when every entry in the wrapped scene is dialogable. -/
def DialogSceneStrategyCalleeContract {Ext : Type}
    (extractWrappedScene : Jvm.JvmVal Ext → Option SceneModel)
    (readDialogScene : Jvm.JvmHeap Ext → Nat →
      Option (DialogSceneModel × List NavEntryModel × List NavEntryModel × List NavEntryModel))
    (invokeCalculateScene : Option SceneModel → List NavEntryModel → String →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext)) : Prop :=
  ∀ (wrappedResult : Option SceneModel) (entries : List NavEntryModel) (onBack : String),
    match dialogSceneStrategyCalculate wrappedResult onBack with
    | .none =>
      ∃ jh', invokeCalculateScene wrappedResult entries onBack = some (.null, jh')
    | .wrapped ws =>
      ∃ ret jh',
        invokeCalculateScene wrappedResult entries onBack = some (ret, jh') ∧
        extractWrappedScene ret = some ws
    | .dialog ds =>
      ∃ addr jh',
        invokeCalculateScene wrappedResult entries onBack = some (.heapRef addr, jh') ∧
        readDialogScene jh' addr =
          some (ds, ds.entries, ds.previousEntries, ds.overlaidEntries)

/-- Cross-module assume-guarantee contract for `ListDetailSceneStrategy.calculateScene`:
    returns `null` when the last two entries are not a visible `(ListEntry, DetailEntry)` pair, and
    allocates a `ListDetailPaneScene` matching `listDetailSceneStrategyCalculate` (dropping the last
    two entries from `previousEntries`) otherwise. -/
def ListDetailSceneStrategyCalleeContract {Ext : Type}
    (readListDetailScene : Jvm.JvmHeap Ext → Nat →
      Option (ListDetailPaneSceneModel × List NavEntryModel))
    (invokeCalculateScene : List NavEntryModel → String →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext)) : Prop :=
  ∀ (entries : List NavEntryModel) (onBack : String),
    entries.length < 2 ^ 31 →
    match listDetailSceneStrategyCalculate entries onBack with
    | none =>
      ∃ jh', invokeCalculateScene entries onBack = some (.null, jh')
    | some expected =>
      ∃ addr jh',
        invokeCalculateScene entries onBack = some (.heapRef addr, jh') ∧
        readListDetailScene jh' addr = some (expected, expected.entries)

/-- Bundled cross-module assume-guarantee contract for `:ui-mobile` scene strategies covering
    `DialogSceneStrategy.calculateScene` and `ListDetailSceneStrategy.calculateScene`.
    Discharged against compiled `:ui-mobile` JVM bytecode in `ui-mobile/lean/proofs/KotlinJvmEquiv/`
    and consumed by dependent UI modules such as `:ui-settings` and `:ui-app`. -/
structure SceneStrategiesCalleeContract {Ext : Type}
    (extractWrappedScene : Jvm.JvmVal Ext → Option SceneModel)
    (readDialogScene : Jvm.JvmHeap Ext → Nat →
      Option (DialogSceneModel × List NavEntryModel × List NavEntryModel × List NavEntryModel))
    (readListDetailScene : Jvm.JvmHeap Ext → Nat →
      Option (ListDetailPaneSceneModel × List NavEntryModel))
    (invokeDialogCalculateScene : Option SceneModel → List NavEntryModel → String →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext))
    (invokeListDetailCalculateScene : List NavEntryModel → String →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext)) : Prop where
  dialog :
    DialogSceneStrategyCalleeContract
      extractWrappedScene readDialogScene invokeDialogCalculateScene
  listDetail :
    ListDetailSceneStrategyCalleeContract
      readListDetailScene invokeListDetailCalculateScene

end ComposeLife.UiMobile.Contract

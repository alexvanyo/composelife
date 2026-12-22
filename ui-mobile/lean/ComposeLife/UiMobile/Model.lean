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

import ComposeJvmSemantics
import ComposeLife.Navigation.Model
import ComposeLife.UiCommon.Model

namespace UiMobile.SceneStrategiesModel
open ComposeJvm

/-! ### Navigation Entry & Scene Domain Models -/

/-- Pure specification of a `NavEntry<BackstackEntry<T>>` with optional `DialogableEntry`,
    `ListEntry`, and `DetailEntry` interface implementations on its `BackstackEntry.value`. -/
structure NavEntryModel where
  contentKey : String
  dialogable : Option Bool := none
  listVisible : Option Bool := none
  detailVisible : Option Bool := none
  contentTag : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- Whether `(entry.navigationEntry.value as? DialogableEntry)?.isDialog == true`. -/
def NavEntryModel.isDialogableTrue (e : NavEntryModel) : Bool :=
  e.dialogable == some true

/-- Whether `entry.navigationEntry.value` implements `ListEntry` with `isListVisible == true`. -/
def NavEntryModel.isVisibleList (e : NavEntryModel) : Bool :=
  e.listVisible == some true

/-- Whether `entry.navigationEntry.value` implements `DetailEntry` with `isDetailVisible == true`. -/
def NavEntryModel.isVisibleDetail (e : NavEntryModel) : Bool :=
  e.detailVisible == some true

/-- Pure UI emission of `NavEntry.Content()`. -/
def NavEntryModel.contentUi (e : NavEntryModel) : List UiNode :=
  [ .custom "NavEntry.Content"
      [("contentKey", e.contentKey), ("tag", e.contentTag)]
      [] [] ]

/-- Pure specification of a Navigation3 `Scene<BackstackEntry<T>>`. -/
structure SceneModel where
  key : String
  entries : List NavEntryModel
  previousEntries : List NavEntryModel
  contentTag : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- Pure UI emission of `Scene.content()`. -/
def SceneModel.contentUi (s : SceneModel) : List UiNode :=
  [ .custom "Scene.content" [("key", s.key), ("tag", s.contentTag)] [] [] ]

/-! ### `DialogScene` & `DialogSceneStrategy` Pure Models -/

/-- Pure specification of `com.alexvanyo.composelife.ui.mobile.component.DialogScene`. -/
structure DialogSceneModel where
  key : String
  wrappedScene : SceneModel
  onBackButtonPressed : String
  deriving DecidableEq, Repr, Inhabited

def DialogSceneModel.entries (s : DialogSceneModel) : List NavEntryModel :=
  s.wrappedScene.entries

def DialogSceneModel.previousEntries (s : DialogSceneModel) : List NavEntryModel :=
  s.wrappedScene.previousEntries

def DialogSceneModel.overlaidEntries (s : DialogSceneModel) : List NavEntryModel :=
  s.previousEntries

def DialogSceneModel.component1 (s : DialogSceneModel) : String :=
  s.key

def DialogSceneModel.component2 (s : DialogSceneModel) : SceneModel :=
  s.wrappedScene

def DialogSceneModel.component3 (s : DialogSceneModel) : String :=
  s.onBackButtonPressed

def DialogSceneModel.copy
    (_ : DialogSceneModel) (key : String) (wrappedScene : SceneModel) (onBackButtonPressed : String) :
    DialogSceneModel :=
  { key := key, wrappedScene := wrappedScene, onBackButtonPressed := onBackButtonPressed }

def DialogSceneModel.copyDefault
    (s : DialogSceneModel) (key : String) (wrappedScene : SceneModel)
    (onBackButtonPressed : String) (mask : UInt32) : DialogSceneModel :=
  { key := if (mask &&& 1) != 0 then s.key else key
    wrappedScene := if (mask &&& 2) != 0 then s.wrappedScene else wrappedScene
    onBackButtonPressed := if (mask &&& 4) != 0 then s.onBackButtonPressed else onBackButtonPressed }

def DialogSceneModel.toStringWith
    (s : DialogSceneModel) (fmtKey : String → String)
    (fmtScene : SceneModel → String) (fmtOnBack : String → String) : String :=
  s!"DialogScene(key={fmtKey s.key}, wrappedScene={fmtScene s.wrappedScene}, " ++
    s!"onBackButtonPressed={fmtOnBack s.onBackButtonPressed})"

def DialogSceneModel.hashCodeWith
    (s : DialogSceneModel) (hashKey : String → UInt32)
    (hashScene : SceneModel → UInt32) (hashOnBack : String → UInt32) : UInt32 :=
  (hashKey s.key * 31 + hashScene s.wrappedScene) * 31 + hashOnBack s.onBackButtonPressed

def DialogSceneModel.equals (a b : DialogSceneModel) : Bool :=
  a.key == b.key && a.wrappedScene == b.wrappedScene && a.onBackButtonPressed == b.onBackButtonPressed

/-- Pure UI-tree specification of `DialogScene.content`:
    `PlatformEdgeToEdgeDialog(onDismissRequest = onBackButtonPressed)` wrapping
    `SharedTransitionLayout` wrapping
    `CompositionLocalProvider(LocalSharedTransitionScope provides null)` wrapping
    `wrappedScene.content()`. -/
def dialogSceneContentUi (onBackButtonPressed : String) (wrappedContentNodes : List UiNode) : List UiNode :=
  [ .custom "PlatformEdgeToEdgeDialog" [("onDismissRequest", onBackButtonPressed)] []
      [ .custom "SharedTransitionLayout" [] []
          [ .custom "CompositionLocalProvider" [("LocalSharedTransitionScope", "null")] []
              wrappedContentNodes ] ] ]

/-- Outcome of `DialogSceneStrategy.calculateScene`. -/
inductive DialogSceneResult where
  | none
  | wrapped (scene : SceneModel)
  | dialog (scene : DialogSceneModel)
  deriving DecidableEq, Repr, Inhabited

/-- Pure specification of `DialogSceneStrategy.calculateScene`:
    returns `.none` if the wrapped strategy returns `none`; wraps in `DialogScene` iff every entry in
    `wrapped.entries` is a `DialogableEntry` with `isDialog == true`; otherwise returns `wrapped` unchanged. -/
def calculateDialogScene (wrappedResult : Option SceneModel) (onBack : String) : DialogSceneResult :=
  match wrappedResult with
  | Option.none => .none
  | some wrappedScene =>
    if wrappedScene.entries.all NavEntryModel.isDialogableTrue then
      .dialog
        { key := wrappedScene.key
          wrappedScene := wrappedScene
          onBackButtonPressed := onBack }
    else
      .wrapped wrappedScene

/-! ### `ListDetailPaneScene` & `ListDetailSceneStrategy` Pure Models -/

/-- Pure specification of `com.alexvanyo.composelife.ui.mobile.component.ListDetailPaneScene`. -/
structure ListDetailPaneSceneModel where
  key : String
  listEntry : NavEntryModel
  detailEntry : NavEntryModel
  previousEntries : List NavEntryModel
  onBackButtonPressed : String
  deriving DecidableEq, Repr, Inhabited

def ListDetailPaneSceneModel.entries (s : ListDetailPaneSceneModel) : List NavEntryModel :=
  [s.listEntry, s.detailEntry]

def ListDetailPaneSceneModel.component1 (s : ListDetailPaneSceneModel) : String :=
  s.key

def ListDetailPaneSceneModel.component2 (s : ListDetailPaneSceneModel) : NavEntryModel :=
  s.listEntry

def ListDetailPaneSceneModel.component3 (s : ListDetailPaneSceneModel) : NavEntryModel :=
  s.detailEntry

def ListDetailPaneSceneModel.component4 (s : ListDetailPaneSceneModel) : List NavEntryModel :=
  s.previousEntries

def ListDetailPaneSceneModel.component5 (s : ListDetailPaneSceneModel) : String :=
  s.onBackButtonPressed

def ListDetailPaneSceneModel.copy
    (_ : ListDetailPaneSceneModel) (key : String) (listEntry detailEntry : NavEntryModel)
    (previousEntries : List NavEntryModel) (onBackButtonPressed : String) :
    ListDetailPaneSceneModel :=
  { key := key
    listEntry := listEntry
    detailEntry := detailEntry
    previousEntries := previousEntries
    onBackButtonPressed := onBackButtonPressed }

def ListDetailPaneSceneModel.copyDefault
    (s : ListDetailPaneSceneModel) (key : String) (listEntry detailEntry : NavEntryModel)
    (previousEntries : List NavEntryModel) (onBackButtonPressed : String) (mask : UInt32) :
    ListDetailPaneSceneModel :=
  { key := if (mask &&& 1) != 0 then s.key else key
    listEntry := if (mask &&& 2) != 0 then s.listEntry else listEntry
    detailEntry := if (mask &&& 4) != 0 then s.detailEntry else detailEntry
    previousEntries := if (mask &&& 8) != 0 then s.previousEntries else previousEntries
    onBackButtonPressed := if (mask &&& 16) != 0 then s.onBackButtonPressed else onBackButtonPressed }

def ListDetailPaneSceneModel.toStringWith
    (s : ListDetailPaneSceneModel) (fmtKey : String → String)
    (fmtEntry : NavEntryModel → String) (fmtEntries : List NavEntryModel → String)
    (fmtOnBack : String → String) : String :=
  s!"ListDetailPaneScene(key={fmtKey s.key}, listEntry={fmtEntry s.listEntry}, " ++
    s!"detailEntry={fmtEntry s.detailEntry}, previousEntries={fmtEntries s.previousEntries}, " ++
    s!"onBackButtonPressed={fmtOnBack s.onBackButtonPressed})"

def ListDetailPaneSceneModel.hashCodeWith
    (s : ListDetailPaneSceneModel) (hashKey : String → UInt32)
    (hashEntry : NavEntryModel → UInt32) (hashEntries : List NavEntryModel → UInt32)
    (hashOnBack : String → UInt32) : UInt32 :=
  (((hashKey s.key * 31 + hashEntry s.listEntry) * 31 + hashEntry s.detailEntry) * 31 +
    hashEntries s.previousEntries) * 31 + hashOnBack s.onBackButtonPressed

def ListDetailPaneSceneModel.equals (a b : ListDetailPaneSceneModel) : Bool :=
  a.key == b.key &&
  a.listEntry == b.listEntry &&
  a.detailEntry == b.detailEntry &&
  a.previousEntries == b.previousEntries &&
  a.onBackButtonPressed == b.onBackButtonPressed

/-- Pure UI-tree specification of `ListDetailPaneScene.content`:
    `ListDetailPaneScaffold` with `showList`, `showDetail`, `listContent`,
    `detailContent` via `AnimatedContent(TargetState.Single(detailEntry), contentKey = { it.contentKey },
    animateInternalContentSizeChanges = false, label = "ListDetailPaneScene AnimatedContent")`,
    and `onBackButtonPressed`. -/
def listDetailPaneSceneContentUi
    (showList showDetail : Bool) (onBackButtonPressed : String)
    (detailTargetKey : String)
    (listNodes detailNodes : List UiNode) : List UiNode :=
  [ .custom "ListDetailPaneScaffold"
      [ ("showList", if showList then "true" else "false"),
        ("showDetail", if showDetail then "true" else "false"),
        ("onBackButtonPressed", onBackButtonPressed) ]
      []
      [ .custom "ListPane" [] [] listNodes,
        .custom "DetailPane" [] []
          [ .custom "AnimatedContent"
              [ ("targetState", s!"Single({detailTargetKey})"),
                ("contentKey", detailTargetKey),
                ("animateInternalContentSizeChanges", "false"),
                ("label", "ListDetailPaneScene AnimatedContent") ]
              [] detailNodes ] ] ]

/-- Kotlin `List.dropLast(n)`: keeps the prefix of length `entries.length - n`. -/
def dropLastEntries (entries : List NavEntryModel) (n : Nat) : List NavEntryModel :=
  entries.take (entries.length - n)

/-- Pure specification of `ListDetailSceneStrategy.calculateScene`:
    returns `some (ListDetailPaneScene ...)` iff `entries` has at least 2 entries where the last is a
    visible `DetailEntry` and `entries[size - 2]` is a visible `ListEntry`, with `key = listEntry.contentKey`,
    `entries = [listEntry, detailEntry]`, and `previousEntries = entries.dropLast(2)`. -/
def calculateListDetailScene (entries : List NavEntryModel) (onBack : String) :
    Option ListDetailPaneSceneModel :=
  match entries.getLast? with
  | none => none
  | some detailEntry =>
    if !detailEntry.isVisibleDetail then none
    else if entries.length < 2 then none
    else match entries[entries.length - 2]? with
    | none => none
    | some listEntry =>
      if !listEntry.isVisibleList then none
      else some
        { key := listEntry.contentKey
          listEntry := listEntry
          detailEntry := detailEntry
          previousEntries := dropLastEntries entries 2
          onBackButtonPressed := onBack }

/-- Reusable specification alias for `DialogSceneStrategy.calculateScene`. -/
abbrev dialogSceneStrategyCalculate (wrappedResult : Option SceneModel) (onBack : String) :
    DialogSceneResult :=
  calculateDialogScene wrappedResult onBack

/-- Reusable specification alias for `ListDetailSceneStrategy.calculateScene`. -/
abbrev listDetailSceneStrategyCalculate (entries : List NavEntryModel) (onBack : String) :
    Option ListDetailPaneSceneModel :=
  calculateListDetailScene entries onBack

end UiMobile.SceneStrategiesModel

namespace ComposeLife.UiMobile.Model

export UiMobile.SceneStrategiesModel
  (NavEntryModel SceneModel DialogSceneModel DialogSceneResult ListDetailPaneSceneModel
   calculateDialogScene calculateListDetailScene
   dialogSceneStrategyCalculate listDetailSceneStrategyCalculate
   dialogSceneContentUi listDetailPaneSceneContentUi dropLastEntries)

end ComposeLife.UiMobile.Model

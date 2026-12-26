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

import Jvm.Proofs
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode
import ComposeLife.UiApp.NavigationModel
import ComposeLife.Navigation.Model
import ComposeLife.UiSettings.Model
import ComposeLife.UiMobile.Model

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiSettings.Model
open Navigation.Model

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

/-! ### Domain Extension, Heap, and Hooks for `ComposeLifeUiNavigation*` -/

/-- Domain extension values flowing through `ComposeLifeUiNavigation` and `toComposeLifeUiNavigation`,
    reusing `Navigation.Model.EntryId`, `SettingsCategoryModel`, and `SettingModel` directly. -/
inductive UiNavExt where
  | settingsCategory (cat : SettingsCategoryModel)
  | settingVal (setting : SettingModel)
  | uuid (id : EntryId)
  | windowSizeClass (widthAtLeastMedium heightAtLeastMedium : Bool)
  | navCellUniverse
  | navSettingsList (cat : SettingsCategoryModel) (transientDetailId : EntryId)
  | navSettingsDetail (cat : SettingsCategoryModel) (scrollTarget : Option SettingModel) (detailTag : Nat := 0)
  | navDeserInfo (resultId : Nat)
  | uiCellUniverse
  | prevPropRef
  | listDetailStub (listVisible detailVisible : Bool)
  | inputBackstackState (mapAddr : Nat) (currentId : EntryId)
  | mutStateCell (cellId : Nat)
  | uuidSet (keys : List EntryId)
  | entryCollection (elems : List (Jvm.JvmVal UiNavExt))
  | entrySeq (elems : List (Jvm.JvmVal UiNavExt))
  | iterCell (iterId : Nat)
  | composer
  | composerCompanion
  | composerEmpty
  | otherObj (tag : Nat)
  deriving Inhabited

/-- Equality on value/singleton `UiNavExt` objects; reference-equality classes
    (`FullscreenSettingsList`, `FullscreenSettingsDetail`, `DeserializationInfo`) return `false`
    so `Intrinsics.areEqual` dispatches to `uinavStepInvokeStaticExternal` without inspecting fields. -/
private def uinavExtBeq : UiNavExt → UiNavExt → Bool
  | .navCellUniverse, .navCellUniverse => true
  | .uiCellUniverse, .uiCellUniverse => true
  | .composerEmpty, .composerEmpty => true
  | _, _ => false

private def uinavExtRefEq? (a b : UiNavExt) : Option Bool :=
  match a, b with
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .uiCellUniverse, .uiCellUniverse => some true
  | .uiCellUniverse, _ => some false
  | _, .uiCellUniverse => some false
  | .navCellUniverse, .navCellUniverse => some true
  | .navCellUniverse, _ => some false
  | _, .navCellUniverse => some false
  | _, _ => none

abbrev UiNavVal := Jvm.JvmVal UiNavExt

/-- Domain heap tracking `LinkedHashMap`s, `LinkedHashSet`s, `MutableState<Uuid>` cells,
    `Iterator` cursors, `onFinishedScrollingToSetting` callbacks, and `Composer` remember/trace state. -/
structure UiNavHeap where
  maps : List (Nat × List (EntryId × UiNavVal)) := []
  sets : List (Nat × List EntryId) := []
  mutStates : List (Nat × UiNavVal) := []
  nextStateId : Nat := 0
  iters : List (Nat × List UiNavVal) := []
  nextIterId : Nat := 0
  finishedScrollTags : List Nat := []
  traceInProgress : Bool := false
  traceStarted : Bool := false
  traceEnded : Bool := false
  changedObj : Bool := false
  changedLong : Bool := false
  rememberedSlot : UiNavVal := .ext .composerEmpty
  deriving Inhabited

abbrev UiNavState := Jvm.JvmState UiNavExt UiNavHeap

/-! ### Internal Class Names & Helper Accessors -/

private def uinavClsCellUniv : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$CellUniverse"

private def uinavClsList : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList"

private def uinavClsDetail : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail"

private def uinavClsDeser : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo"

private def uinavClsPropRef : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt$toComposeLifeUiNavigation$1$1"

private def uinavClsBackstackWrapper : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt$toComposeLifeUiNavigation$1$4"

private def uinavClsBackstackEntry : String :=
  "com/alexvanyo/composelife/navigation/BackstackEntry"

/-- Extract the packed width `Float32` from Compose UI's `DpSize` (`Long`) representation. -/
private def uinavDpSizeWidth (packed : UInt64) : Float32 :=
  Float32.ofBits (packed >>> 32).toUInt32

/-- Whether `Dp.compareTo(windowSize.width, 1200.dp) >= 0` under `dpCmp`. -/
def uinavWidthAtLeast1200 (dpCmp : Float32 → Float32 → UInt32) (packed : UInt64) : Bool :=
  match dpCmp (uinavDpSizeWidth packed) (Jvm.i32ToFloat32 1200) with
  | ⟨bv⟩ => !(bv.slt 0#32)

private def uinavListPushWithLen {α : Type} (x : α) : Nat → List α → Nat × List α
  | n, [] => (n, [x])
  | n, h :: t =>
    match uinavListPushWithLen x (n + 1) t with
    | (len, t') => (len, h :: t')

private def uinavListSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: t, 0, v => v :: t
  | h :: t, n + 1, v => h :: uinavListSet t n v

private def uinavHeapAlloc : Jvm.JvmHeap UiNavExt → Jvm.HeapObj UiNavExt → Nat × Jvm.JvmHeap UiNavExt
  | ⟨⟨l⟩, statics⟩, obj =>
    match uinavListPushWithLen obj 0 l with
    | (addr, l') => (addr, ⟨⟨l'⟩, statics⟩)

private def uinavHeapSet : Jvm.JvmHeap UiNavExt → Nat → Jvm.HeapObj UiNavExt → Jvm.JvmHeap UiNavExt
  | ⟨⟨l⟩, statics⟩, addr, obj => ⟨⟨uinavListSet l addr obj⟩, statics⟩

/-- Look up a named instance field on a `JvmHeap` object at `addr`. -/
def uinavGetField? : Jvm.JvmHeap UiNavExt → Nat → String → Option UiNavVal
  | ⟨⟨l⟩, _⟩, addr, field =>
    match l[addr]? with
    | some (.instance _ fields) => (fields.find? (fun (f, _) => f == field)).map Prod.snd
    | _ => none

/-- Look up the association list stored for `LinkedHashMap` at `mapAddr`. -/
def uinavLookupMap (hp : UiNavHeap) (mapAddr : Nat) : Option (List (EntryId × UiNavVal)) :=
  (hp.maps.find? (fun (a, _) => a == mapAddr)).map Prod.snd

/-- Look up an entry by `EntryId` inside the `LinkedHashMap` at `mapAddr`. -/
def uinavMapGet? (hp : UiNavHeap) (mapAddr : Nat) (k : EntryId) : Option UiNavVal :=
  match uinavLookupMap hp mapAddr with
  | some entries => (entries.find? (fun (ek, _) => ek == k)).map Prod.snd
  | none => none

private def uinavMapInit : UiNavHeap → Nat → UiNavHeap
  | ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, finishedScrollTags,
     traceInProgress, traceStarted, traceEnded, changedObj, changedLong, rememberedSlot⟩, mapAddr =>
    ⟨(mapAddr, []) :: maps.filter (fun (a, _) => a != mapAddr), sets, mutStates, nextStateId,
     iters, nextIterId, finishedScrollTags, traceInProgress, traceStarted, traceEnded,
     changedObj, changedLong, rememberedSlot⟩

private def uinavMapPut : UiNavHeap → Nat → EntryId → UiNavVal → Option UiNavVal × UiNavHeap
  | ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, finishedScrollTags,
     traceInProgress, traceStarted, traceEnded, changedObj, changedLong, rememberedSlot⟩,
     mapAddr, k, v =>
    let entries := ((maps.find? (fun (a, _) => a == mapAddr)).map Prod.snd).getD []
    let prev := (entries.find? (fun (ek, _) => ek == k)).map Prod.snd
    let entries' := (k, v) :: entries.filter (fun (ek, _) => ek != k)
    (prev, ⟨(mapAddr, entries') :: maps.filter (fun (a, _) => a != mapAddr), sets, mutStates,
      nextStateId, iters, nextIterId, finishedScrollTags, traceInProgress, traceStarted,
      traceEnded, changedObj, changedLong, rememberedSlot⟩)

/-- Look up the `EntryId` list stored for `LinkedHashSet` at `setAddr`. -/
def uinavLookupSet (hp : UiNavHeap) (setAddr : Nat) : Option (List EntryId) :=
  (hp.sets.find? (fun (a, _) => a == setAddr)).map Prod.snd

private def uinavSetInit : UiNavHeap → Nat → UiNavHeap
  | ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, finishedScrollTags,
     traceInProgress, traceStarted, traceEnded, changedObj, changedLong, rememberedSlot⟩, setAddr =>
    ⟨maps, (setAddr, []) :: sets.filter (fun (a, _) => a != setAddr), mutStates, nextStateId,
     iters, nextIterId, finishedScrollTags, traceInProgress, traceStarted, traceEnded,
     changedObj, changedLong, rememberedSlot⟩

private def uinavSetAdd : UiNavHeap → Nat → EntryId → Bool × UiNavHeap
  | ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, finishedScrollTags,
     traceInProgress, traceStarted, traceEnded, changedObj, changedLong, rememberedSlot⟩,
     setAddr, k =>
    let elems := ((sets.find? (fun (a, _) => a == setAddr)).map Prod.snd).getD []
    match elems.any (· == k) with
    | true =>
      (false, ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, finishedScrollTags,
        traceInProgress, traceStarted, traceEnded, changedObj, changedLong, rememberedSlot⟩)
    | false =>
      (true, ⟨maps, (setAddr, k :: elems) :: sets.filter (fun (a, _) => a != setAddr), mutStates,
        nextStateId, iters, nextIterId, finishedScrollTags, traceInProgress, traceStarted,
        traceEnded, changedObj, changedLong, rememberedSlot⟩)

private def uinavSetContains (hp : UiNavHeap) (setAddr : Nat) (k : EntryId) : Bool :=
  match uinavLookupSet hp setAddr with
  | some elems => elems.any (· == k)
  | none => false

/-- Look up the current value of `MutableState<Uuid>` cell `cid`. -/
def uinavLookupState? (hp : UiNavHeap) (cid : Nat) : Option UiNavVal :=
  (hp.mutStates.find? (fun (id, _) => id == cid)).map Prod.snd

private def uinavAllocState : UiNavHeap → UiNavVal → Nat × UiNavHeap
  | ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, finishedScrollTags,
     traceInProgress, traceStarted, traceEnded, changedObj, changedLong, rememberedSlot⟩, initVal =>
    (nextStateId, ⟨maps, sets, (nextStateId, initVal) :: mutStates, nextStateId + 1, iters,
      nextIterId, finishedScrollTags, traceInProgress, traceStarted, traceEnded,
      changedObj, changedLong, rememberedSlot⟩)

private def uinavUpdateState : UiNavHeap → Nat → UiNavVal → UiNavHeap
  | ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, finishedScrollTags,
     traceInProgress, traceStarted, traceEnded, changedObj, changedLong, rememberedSlot⟩, cid, v =>
    ⟨maps, sets, (cid, v) :: mutStates.filter (fun (id, _) => id != cid), nextStateId, iters,
     nextIterId, finishedScrollTags, traceInProgress, traceStarted, traceEnded,
     changedObj, changedLong, rememberedSlot⟩

private def uinavAllocIter : UiNavHeap → List UiNavVal → Nat × UiNavHeap
  | ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, finishedScrollTags,
     traceInProgress, traceStarted, traceEnded, changedObj, changedLong, rememberedSlot⟩, elems =>
    (nextIterId, ⟨maps, sets, mutStates, nextStateId, (nextIterId, elems) :: iters,
      nextIterId + 1, finishedScrollTags, traceInProgress, traceStarted, traceEnded,
      changedObj, changedLong, rememberedSlot⟩)

private def uinavLookupIter? (hp : UiNavHeap) (iid : Nat) : Option (List UiNavVal) :=
  (hp.iters.find? (fun (id, _) => id == iid)).map Prod.snd

private def uinavUpdateIter : UiNavHeap → Nat → List UiNavVal → UiNavHeap
  | ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, finishedScrollTags,
     traceInProgress, traceStarted, traceEnded, changedObj, changedLong, rememberedSlot⟩, iid, elems =>
    ⟨maps, sets, mutStates, nextStateId, (iid, elems) :: iters.filter (fun (id, _) => id != iid),
     nextIterId, finishedScrollTags, traceInProgress, traceStarted, traceEnded,
     changedObj, changedLong, rememberedSlot⟩

private def uinavPushFinishedScrollTag : UiNavHeap → Nat → UiNavHeap
  | ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, finishedScrollTags,
     traceInProgress, traceStarted, traceEnded, changedObj, changedLong, rememberedSlot⟩, tag =>
    ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, tag :: finishedScrollTags,
     traceInProgress, traceStarted, traceEnded, changedObj, changedLong, rememberedSlot⟩

private def uinavSetRememberedSlot : UiNavHeap → UiNavVal → UiNavHeap
  | ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, finishedScrollTags,
     traceInProgress, traceStarted, traceEnded, changedObj, changedLong, _⟩, v =>
    ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, finishedScrollTags,
     traceInProgress, traceStarted, traceEnded, changedObj, changedLong, v⟩

private def uinavSetTraceStarted : UiNavHeap → UiNavHeap
  | ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, finishedScrollTags,
     traceInProgress, _, traceEnded, changedObj, changedLong, rememberedSlot⟩ =>
    ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, finishedScrollTags,
     traceInProgress, true, traceEnded, changedObj, changedLong, rememberedSlot⟩

private def uinavSetTraceEnded : UiNavHeap → UiNavHeap
  | ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, finishedScrollTags,
     traceInProgress, traceStarted, _, changedObj, changedLong, rememberedSlot⟩ =>
    ⟨maps, sets, mutStates, nextStateId, iters, nextIterId, finishedScrollTags,
     traceInProgress, traceStarted, true, changedObj, changedLong, rememberedSlot⟩

/-- Walk `BackstackEntry.previous` pointers starting from `seed` (bounded fuel). -/
private def uinavWalkPreviousChain (jh : Jvm.JvmHeap UiNavExt) : Nat → UiNavVal → List UiNavVal
  | 0, _ => []
  | fuel + 1, cur =>
    match cur with
    | .heapRef addr =>
      match uinavGetField? jh addr "previous" with
      | some .null => [cur]
      | some prev => cur :: uinavWalkPreviousChain jh fuel prev
      | none => [cur]
    | _ => []

private def uinavInitSt (slots : List (Nat × UiNavVal)) (jh : Jvm.JvmHeap UiNavExt := {})
    (hp : UiNavHeap := {}) : UiNavState :=
  Jvm.initJvmState slots .null hp jh

/-! ### Subtyping, Casts, Static Resolution, and Layered Hooks -/

private def uinavIsSubtypeOf (sub sup : String) : Bool :=
  sub == sup || sup == "java/lang/Object" ||
  match sub, sup with
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$CellUniverse",
      "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList",
      "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList",
      "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList",
      "com/alexvanyo/composelife/ui/mobile/component/ListEntry" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList",
      "com/alexvanyo/composelife/ui/mobile/component/ListDetailInfo" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList",
      "com/alexvanyo/composelife/ui/mobile/component/DialogableEntry" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail",
      "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail",
      "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail",
      "com/alexvanyo/composelife/ui/mobile/component/DetailEntry" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail",
      "com/alexvanyo/composelife/ui/mobile/component/ListDetailInfo" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail",
      "com/alexvanyo/composelife/ui/mobile/component/DialogableEntry" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo",
      "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo",
      "com/alexvanyo/composelife/ui/mobile/component/DialogableEntry" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt$toComposeLifeUiNavigation$1$1",
      "kotlin/jvm/internal/PropertyReference1Impl" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt$toComposeLifeUiNavigation$1$1",
      "kotlin/jvm/functions/Function1" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt$toComposeLifeUiNavigation$1$4",
      "com/alexvanyo/composelife/navigation/BackstackState" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt$toComposeLifeUiNavigation$1$4",
      "com/alexvanyo/composelife/navigation/NavigationState" => true
  | "com/alexvanyo/composelife/navigation/BackstackEntry",
      "com/alexvanyo/composelife/navigation/NavigationEntry" => true
  | "com/alexvanyo/composelife/navigation/BackstackEntry",
      "java/lang/Iterable" => true
  | "java/util/LinkedHashMap", "java/util/Map" => true
  | "java/util/LinkedHashSet", "java/util/Set" => true
  | "java/util/LinkedHashSet", "java/lang/Iterable" => true
  | _, _ => false

private def uinavExtInstanceOf (cls : String) (e : UiNavExt) : Bool :=
  (match e with
  | .navSettingsList _ _ =>
      cls == "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList" ||
      cls == "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
  | .navSettingsDetail _ _ _ =>
      cls == "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail" ||
      cls == "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
  | .navDeserInfo _ =>
      cls == "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo" ||
      cls == "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
  | .navCellUniverse =>
      cls == "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse" ||
      cls == "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
  | .uuid _ => cls == "kotlin/uuid/Uuid"
  | .mutStateCell _ =>
      cls == "androidx/compose/runtime/MutableState" ||
      cls == "androidx/compose/runtime/State"
  | .windowSizeClass _ _ => cls == "androidx/window/core/layout/WindowSizeClass"
  | .uiCellUniverse =>
      cls == "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$CellUniverse" ||
      cls == "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation"
  | .settingsCategory _ => cls == "com/alexvanyo/composelife/ui/settings/SettingsCategory"
  | .settingVal _ => cls == "com/alexvanyo/composelife/ui/settings/Setting"
  | .prevPropRef =>
      cls == "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt$toComposeLifeUiNavigation$1$1" ||
      cls == "kotlin/jvm/internal/PropertyReference1Impl" ||
      cls == "kotlin/jvm/functions/Function1"
  | .listDetailStub _ _ => cls == "com/alexvanyo/composelife/ui/mobile/component/ListDetailInfo"
  | .inputBackstackState _ _ =>
      cls == "com/alexvanyo/composelife/navigation/BackstackState" ||
      cls == "com/alexvanyo/composelife/navigation/NavigationState"
  | .uuidSet _ => cls == "java/util/Set" || cls == "java/lang/Iterable"
  | .entryCollection _ => cls == "java/util/Collection" || cls == "java/lang/Iterable"
  | .entrySeq _ => cls == "kotlin/sequences/Sequence"
  | .iterCell _ => cls == "java/util/Iterator"
  | .composer => cls == "androidx/compose/runtime/Composer"
  | .composerCompanion => cls == "androidx/compose/runtime/Composer$Companion"
  | .composerEmpty => false
  | .otherObj _ => false) ||
  cls == "java/lang/Object"

private def uinavExtCheckCast (cls : String) (e : UiNavExt) : Option UiNavVal :=
  if uinavExtInstanceOf cls e then some (.ext e) else none

private def uinavStepNewClass : UiNavState → String → Option UiNavState ⊕ Option UiNavVal
  | ⟨pc, stack, locals, ⟨⟨l⟩, statics⟩, hp⟩, cls =>
    match uinavListPushWithLen (.instance cls []) 0 l with
    | (addr, l') => .inl (some ⟨pc + 1, .heapRef addr :: stack, locals, ⟨⟨l'⟩, statics⟩, hp⟩)

private def uinavResolveStatic (_st : UiNavState) (cls field _desc : String) : Option UiNavVal :=
  match cls, field with
  | "androidx/compose/runtime/Composer", "Companion" => some (.ext .composerCompanion)
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse", "INSTANCE" =>
    some (.ext .navCellUniverse)
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$CellUniverse", "INSTANCE" =>
    some (.ext .uiCellUniverse)
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt$toComposeLifeUiNavigation$1$1", "INSTANCE" =>
    some (.ext .prevPropRef)
  | _, _ => none

private def uinavStepInvokeVirtual : UiNavState → String → String → String →
    Option UiNavState ⊕ Option UiNavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
    match method with
    | "getId" =>
      match cls, method, desc, stack with
      | "com/alexvanyo/composelife/navigation/BackstackEntry", "getId", "()Lkotlin/uuid/Uuid;",
          .heapRef addr :: rest =>
        match uinavGetField? jh addr "id" with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | _, _, _, _ => .inr none
    | "getValue" =>
      match cls, method, desc, stack with
      | "com/alexvanyo/composelife/navigation/BackstackEntry", "getValue", "()Ljava/lang/Object;",
          .heapRef addr :: rest =>
        match uinavGetField? jh addr "value" with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | _, _, _, _ => .inr none
    | "getPrevious" =>
      match cls, method, desc, stack with
      | "com/alexvanyo/composelife/navigation/BackstackEntry", "getPrevious",
          "()Lcom/alexvanyo/composelife/navigation/BackstackEntry;",
          .heapRef addr :: rest =>
        match uinavGetField? jh addr "previous" with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | _, _, _, _ => .inr none
    | "isWidthAtLeastBreakpoint" =>
      match cls, method, desc, stack with
      | "androidx/window/core/layout/WindowSizeClass", "isWidthAtLeastBreakpoint", "(I)Z",
          bpVal :: .ext (.windowSizeClass wMed _) :: rest =>
        match bpVal.asI32? with
        | some 600 =>
          match wMed with
          | true => .inl (some ⟨pc + 1, .i32 1 :: rest, locals, jh, hp⟩)
          | false => .inl (some ⟨pc + 1, .i32 0 :: rest, locals, jh, hp⟩)
        | _ => .inr none
      | _, _, _, _ => .inr none
    | "isHeightAtLeastBreakpoint" =>
      match cls, method, desc, stack with
      | "androidx/window/core/layout/WindowSizeClass", "isHeightAtLeastBreakpoint", "(I)Z",
          bpVal :: .ext (.windowSizeClass _ hMed) :: rest =>
        match bpVal.asI32? with
        | some 480 =>
          match hMed with
          | true => .inl (some ⟨pc + 1, .i32 1 :: rest, locals, jh, hp⟩)
          | false => .inl (some ⟨pc + 1, .i32 0 :: rest, locals, jh, hp⟩)
        | _ => .inr none
      | _, _, _, _ => .inr none
    | "getEmpty" =>
      match cls, method, desc, stack with
      | "androidx/compose/runtime/Composer$Companion", "getEmpty", "()Ljava/lang/Object;",
          .ext .composerCompanion :: rest =>
        .inl (some ⟨pc + 1, .ext .composerEmpty :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "getTransientDetailId" =>
      match cls, method, desc, stack with
      | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList",
          "getTransientDetailId", "()Lkotlin/uuid/Uuid;",
          .ext (.navSettingsList _ tdId) :: rest =>
        .inl (some ⟨pc + 1, .ext (.uuid tdId) :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "getTransientFullscreenSettingsDetail" =>
      match cls, method, desc, stack with
      | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList",
          "getTransientFullscreenSettingsDetail",
          "()Lcom/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail;",
          .ext (.navSettingsList cat tdId) :: rest =>
        .inl (some ⟨pc + 1, .ext (.navSettingsDetail cat none tdId) :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "getSettingsCategory" =>
      match cls, method, desc, stack with
      | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList",
          "getSettingsCategory", "()Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;",
          .ext (.navSettingsList cat _) :: rest =>
        .inl (some ⟨pc + 1, .ext (.settingsCategory cat) :: rest, locals, jh, hp⟩)
      | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail",
          "getSettingsCategory", "()Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;",
          .ext (.navSettingsDetail cat _ _) :: rest =>
        .inl (some ⟨pc + 1, .ext (.settingsCategory cat) :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "getSettingToScrollTo" =>
      match cls, method, desc, stack with
      | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail",
          "getSettingToScrollTo", "()Lcom/alexvanyo/composelife/ui/settings/Setting;",
          .ext (.navSettingsDetail _ target _) :: rest =>
        let v : UiNavVal := match target with | some s => .ext (.settingVal s) | none => .null
        .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "onFinishedScrollingToSetting" =>
      match cls, method, desc, stack with
      | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail",
          "onFinishedScrollingToSetting", "()V",
          .ext (.navSettingsDetail _ _ tag) :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, uinavPushFinishedScrollTag hp tag⟩)
      | _, _, _, _ => .inr none
    | "toString" =>
      match cls, method, desc, stack with
      | "java/lang/Object", "toString", "()Ljava/lang/String;", .str s :: rest =>
        .inl (some ⟨pc + 1, .str s :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | _ => .inr none

private def uinavStepInvokeInterface : UiNavState → String → String → String →
    Option UiNavState ⊕ Option UiNavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
    match method with
    | "get" =>
      match cls, method, desc, stack with
      | "java/util/Map", "get", "(Ljava/lang/Object;)Ljava/lang/Object;",
          .ext (.uuid k) :: .heapRef mapAddr :: rest =>
        let v := (uinavMapGet? hp mapAddr k).getD .null
        .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "put" =>
      match cls, method, desc, stack with
      | "java/util/Map", "put", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
          v :: .ext (.uuid k) :: .heapRef mapAddr :: rest =>
        match uinavMapPut hp mapAddr k v with
        | (prev, hp') => .inl (some ⟨pc + 1, prev.getD .null :: rest, locals, jh, hp'⟩)
      | _, _, _, _ => .inr none
    | "hasNext" =>
      match cls, method, desc, stack with
      | "java/util/Iterator", "hasNext", "()Z",
          .ext (.iterCell iid) :: rest =>
        match uinavLookupIter? hp iid with
        | some [] => .inl (some ⟨pc + 1, .i32 0 :: rest, locals, jh, hp⟩)
        | some (_ :: _) => .inl (some ⟨pc + 1, .i32 1 :: rest, locals, jh, hp⟩)
        | none => .inr none
      | _, _, _, _ => .inr none
    | "next" =>
      match cls, method, desc, stack with
      | "java/util/Iterator", "next", "()Ljava/lang/Object;",
          .ext (.iterCell iid) :: rest =>
        match uinavLookupIter? hp iid with
        | some (hd :: tl) =>
          .inl (some ⟨pc + 1, hd :: rest, locals, jh, uinavUpdateIter hp iid tl⟩)
        | _ => .inr none
      | _, _, _, _ => .inr none
    | "contains" =>
      match cls, method, desc, stack with
      | "java/util/Set", "contains", "(Ljava/lang/Object;)Z",
          .ext (.uuid k) :: .heapRef setAddr :: rest =>
        match uinavSetContains hp setAddr k with
        | true => .inl (some ⟨pc + 1, .i32 1 :: rest, locals, jh, hp⟩)
        | false => .inl (some ⟨pc + 1, .i32 0 :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "add" =>
      match cls, method, desc, stack with
      | "java/util/Set", "add", "(Ljava/lang/Object;)Z",
          .ext (.uuid k) :: .heapRef setAddr :: rest =>
        match uinavSetAdd hp setAddr k with
        | (true, hp') => .inl (some ⟨pc + 1, .i32 1 :: rest, locals, jh, hp'⟩)
        | (false, hp') => .inl (some ⟨pc + 1, .i32 0 :: rest, locals, jh, hp'⟩)
      | _, _, _, _ => .inr none
    | "changed" =>
      match cls, method, desc, stack with
      | "androidx/compose/runtime/Composer", "changed", "(Ljava/lang/Object;)Z",
          _obj :: .ext .composer :: rest =>
        match hp.changedObj with
        | true => .inl (some ⟨pc + 1, .i32 1 :: rest, locals, jh, hp⟩)
        | false => .inl (some ⟨pc + 1, .i32 0 :: rest, locals, jh, hp⟩)
      | "androidx/compose/runtime/Composer", "changed", "(J)Z",
          _v :: .ext .composer :: rest =>
        match hp.changedLong with
        | true => .inl (some ⟨pc + 1, .i32 1 :: rest, locals, jh, hp⟩)
        | false => .inl (some ⟨pc + 1, .i32 0 :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "rememberedValue" =>
      match cls, method, desc, stack with
      | "androidx/compose/runtime/Composer", "rememberedValue", "()Ljava/lang/Object;",
          .ext .composer :: rest =>
        .inl (some ⟨pc + 1, hp.rememberedSlot :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "updateRememberedValue" =>
      match cls, method, desc, stack with
      | "androidx/compose/runtime/Composer", "updateRememberedValue", "(Ljava/lang/Object;)V",
          v :: .ext .composer :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, uinavSetRememberedSlot hp v⟩)
      | _, _, _, _ => .inr none
    | "iterator" =>
      match cls, method, desc, stack with
      | "kotlin/sequences/Sequence", "iterator", "()Ljava/util/Iterator;",
          .ext (.entrySeq elems) :: rest =>
        match uinavAllocIter hp elems with
        | (iid, hp') => .inl (some ⟨pc + 1, .ext (.iterCell iid) :: rest, locals, jh, hp'⟩)
      | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;",
          .ext (.entryCollection elems) :: rest =>
        match uinavAllocIter hp elems with
        | (iid, hp') => .inl (some ⟨pc + 1, .ext (.iterCell iid) :: rest, locals, jh, hp'⟩)
      | _, _, _, _ => .inr none
    | "getEntryMap" =>
      match cls, method, desc, stack with
      | "com/alexvanyo/composelife/navigation/BackstackState", "getEntryMap", "()Ljava/util/Map;",
          .ext (.inputBackstackState mapAddr _) :: rest =>
        .inl (some ⟨pc + 1, .heapRef mapAddr :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "getCurrentEntryId" =>
      match cls, method, desc, stack with
      | "com/alexvanyo/composelife/navigation/BackstackState", "getCurrentEntryId", "()Lkotlin/uuid/Uuid;",
          .ext (.inputBackstackState _ curId) :: rest =>
        .inl (some ⟨pc + 1, .ext (.uuid curId) :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "keySet" =>
      match cls, method, desc, stack with
      | "java/util/Map", "keySet", "()Ljava/util/Set;",
          .heapRef mapAddr :: rest =>
        match uinavLookupMap hp mapAddr with
        | some entries =>
          .inl (some ⟨pc + 1, .ext (.uuidSet (entries.map Prod.fst)) :: rest, locals, jh, hp⟩)
        | none => .inr none
      | _, _, _, _ => .inr none
    | "values" =>
      match cls, method, desc, stack with
      | "java/util/Map", "values", "()Ljava/util/Collection;",
          .heapRef mapAddr :: rest =>
        match uinavLookupMap hp mapAddr with
        | some entries =>
          .inl (some ⟨pc + 1, .ext (.entryCollection (entries.map Prod.snd)) :: rest, locals, jh, hp⟩)
        | none => .inr none
      | _, _, _, _ => .inr none
    | "getValue" =>
      match cls, method, desc, stack with
      | "androidx/compose/runtime/State", "getValue", "()Ljava/lang/Object;",
          .ext (.mutStateCell cid) :: rest =>
        match uinavLookupState? hp cid with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | _, _, _, _ => .inr none
    | "setValue" =>
      match cls, method, desc, stack with
      | "androidx/compose/runtime/MutableState", "setValue", "(Ljava/lang/Object;)V",
          newVal :: .ext (.mutStateCell cid) :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, uinavUpdateState hp cid newVal⟩)
      | _, _, _, _ => .inr none
    | "isListVisible" =>
      match cls, method, desc, stack with
      | "com/alexvanyo/composelife/ui/mobile/component/ListDetailInfo", "isListVisible", "()Z",
          recv :: rest =>
        match recv with
        | .ext (.listDetailStub l _) =>
          .inl (some ⟨pc + 1, .i32 (if l then 1 else 0) :: rest, locals, jh, hp⟩)
        | .heapRef addr =>
          match uinavGetField? jh addr "isListVisible" with
          | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
          | none => .inr none
        | _ => .inr none
      | _, _, _, _ => .inr none
    | "isDetailVisible" =>
      match cls, method, desc, stack with
      | "com/alexvanyo/composelife/ui/mobile/component/ListDetailInfo", "isDetailVisible", "()Z",
          recv :: rest =>
        match recv with
        | .ext (.listDetailStub _ d) =>
          .inl (some ⟨pc + 1, .i32 (if d then 1 else 0) :: rest, locals, jh, hp⟩)
        | .heapRef addr =>
          match uinavGetField? jh addr "isDetailVisible" with
          | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
          | none => .inr none
        | _ => .inr none
      | _, _, _, _ => .inr none
    | _ => .inr none

private def uinavStepInvokeSpecialExternal : UiNavState → String → String → String →
    Option UiNavState ⊕ Option UiNavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
    match stack with
    | .ext (.uuid k) :: prevVal :: valObj :: .heapRef addr :: rest =>
      match cls, method, desc with
      | "com/alexvanyo/composelife/navigation/BackstackEntry", "<init>",
          "(Ljava/lang/Object;Lcom/alexvanyo/composelife/navigation/BackstackEntry;Lkotlin/uuid/Uuid;)V" =>
        .inl (some ⟨pc + 1, rest, locals,
          uinavHeapSet jh addr (.instance uinavClsBackstackEntry
            [("value", valObj), ("previous", prevVal), ("id", .ext (.uuid k))]), hp⟩)
      | _, _, _ => .inr none
    | .heapRef addr :: rest =>
      match cls, method, desc with
      | "java/lang/Object", "<init>", "()V" =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | "java/util/LinkedHashMap", "<init>", "()V" =>
        .inl (some ⟨pc + 1, rest, locals, jh, uinavMapInit hp addr⟩)
      | "java/util/LinkedHashSet", "<init>", "()V" =>
        .inl (some ⟨pc + 1, rest, locals, jh, uinavSetInit hp addr⟩)
      | "kotlin/NoWhenBranchMatchedException", "<init>", "()V" =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | _, _, _ => .inr none
    | .str msg :: .heapRef addr :: rest =>
      match cls, method, desc with
      | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V" =>
        .inl (some ⟨pc + 1, rest, locals,
          uinavHeapSet jh addr (.instance "java/lang/IllegalArgumentException" [("message", .str msg)]), hp⟩)
      | _, _, _ => .inr none
    | flags :: .str sig :: .str name :: .classRef owner :: .heapRef addr :: rest =>
      match cls, method, desc with
      | "kotlin/jvm/internal/PropertyReference1Impl", "<init>",
          "(Ljava/lang/Class;Ljava/lang/String;Ljava/lang/String;I)V" =>
        .inl (some ⟨pc + 1, rest, locals,
          uinavHeapSet jh addr (.instance uinavClsPropRef
            [("owner", .classRef owner), ("name", .str name), ("signature", .str sig), ("flags", flags)]), hp⟩)
      | _, _, _ => .inr none
    | _ => .inr none

private def uinavStepInvokeStaticExternal (dpCmp : Float32 → Float32 → UInt32) :
    UiNavState → String → String → String → Option UiNavState ⊕ Option UiNavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
    match method with
    | "areEqual" =>
      match cls, method, desc, stack with
      | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
          .ext .navCellUniverse :: .ext a :: rest =>
        let eq : Bool := match a with | .navCellUniverse => true | _ => false
        .inl (some ⟨pc + 1, .bool eq :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "sourceInformationMarkerStart" =>
      match cls, method, desc, stack with
      | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart",
          "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V",
          .str _ :: _key :: .ext .composer :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "sourceInformationMarkerEnd" =>
      match cls, method, desc, stack with
      | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd",
          "(Landroidx/compose/runtime/Composer;)V",
          .ext .composer :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "isTraceInProgress" =>
      match cls, method, desc, stack with
      | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
        match hp.traceInProgress with
        | true => .inl (some ⟨pc + 1, .i32 1 :: rest, locals, jh, hp⟩)
        | false => .inl (some ⟨pc + 1, .i32 0 :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "traceEventStart" =>
      match cls, method, desc, stack with
      | "androidx/compose/runtime/ComposerKt", "traceEventStart", "(IIILjava/lang/String;)V",
          .str _ :: _d2 :: _d1 :: _k :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, uinavSetTraceStarted hp⟩)
      | _, _, _, _ => .inr none
    | "traceEventEnd" =>
      match cls, method, desc, stack with
      | "androidx/compose/runtime/ComposerKt", "traceEventEnd", "()V", rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, uinavSetTraceEnded hp⟩)
      | _, _, _, _ => .inr none
    | "mutableStateOf$default" =>
      match cls, method, desc, stack with
      | "androidx/compose/runtime/SnapshotStateKt", "mutableStateOf$default",
          "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;",
          _obj :: _mask :: _policy :: initVal :: rest =>
        match uinavAllocState hp initVal with
        | (cid, hp') => .inl (some ⟨pc + 1, .ext (.mutStateCell cid) :: rest, locals, jh, hp'⟩)
      | _, _, _, _ => .inr none
    | "toMap" =>
      match cls, method, desc, stack with
      | "kotlin/collections/MapsKt", "toMap", "(Ljava/util/Map;)Ljava/util/Map;",
          .heapRef mapAddr :: rest =>
        .inl (some ⟨pc + 1, .heapRef mapAddr :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "toSet" =>
      match cls, method, desc, stack with
      | "kotlin/collections/CollectionsKt", "toSet", "(Ljava/lang/Iterable;)Ljava/util/Set;",
          .ext (.uuidSet keys) :: rest =>
        .inl (some ⟨pc + 1, .ext (.uuidSet keys) :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "getCurrentEntry" =>
      match cls, method, desc, stack with
      | "com/alexvanyo/composelife/navigation/NavigationStateKt", "getCurrentEntry",
          "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;",
          .ext (.inputBackstackState mapAddr curId) :: rest =>
        match uinavMapGet? hp mapAddr curId with
        | some entryVal => .inl (some ⟨pc + 1, entryVal :: rest, locals, jh, hp⟩)
        | none => .inr none
      | _, _, _, _ => .inr none
    | "generateSequence" =>
      match cls, method, desc, stack with
      | "kotlin/sequences/SequencesKt", "generateSequence",
          "(Ljava/lang/Object;Lkotlin/jvm/functions/Function1;)Lkotlin/sequences/Sequence;",
          nextFn :: seed :: rest =>
        match nextFn with
        | .ext .prevPropRef =>
          let elems := uinavWalkPreviousChain jh 16 seed
          .inl (some ⟨pc + 1, .ext (.entrySeq elems) :: rest, locals, jh, hp⟩)
        | .heapRef addr =>
          match jh.get? addr with
          | some (.instance c _) =>
            if c == uinavClsPropRef then
              let elems := uinavWalkPreviousChain jh 16 seed
              .inl (some ⟨pc + 1, .ext (.entrySeq elems) :: rest, locals, jh, hp⟩)
            else .inr none
          | _ => .inr none
        | _ => .inr none
      | _, _, _, _ => .inr none
    | "getWidth-D9Ej5fM" =>
      match cls, method, desc, stack with
      | "androidx/compose/ui/unit/DpSize", "getWidth-D9Ej5fM", "(J)F", packedVal :: rest =>
        match packedVal.asI64? with
        | some packed =>
          .inl (some ⟨pc + 1, .f32 (uinavDpSizeWidth packed) :: rest, locals, jh, hp⟩)
        | none => .inr none
      | _, _, _, _ => .inr none
    | "constructor-impl" =>
      match cls, method, desc, stack with
      | "androidx/compose/ui/unit/Dp", "constructor-impl", "(F)F", .f32 f :: rest =>
        .inl (some ⟨pc + 1, .f32 f :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | "compareTo-0680j_4" =>
      match cls, method, desc, stack with
      | "androidx/compose/ui/unit/Dp", "compareTo-0680j_4", "(FF)I", .f32 b :: .f32 a :: rest =>
        .inl (some ⟨pc + 1, .i32 (dpCmp a b) :: rest, locals, jh, hp⟩)
      | _, _, _, _ => .inr none
    | _ => .inr none

/-- Base (external-only) hooks for leaf `ComposeLifeUiNavigation*` methods and constructors. -/
def uinavExtHooks (dpCmp : Float32 → Float32 → UInt32) : Jvm.JvmHooks UiNavExt UiNavHeap where
  beqExt := uinavExtBeq
  beqRefExt := uinavExtRefEq?
  extDisjointFromHeap := fun _ => true
  stepNewClass := uinavStepNewClass
  isSubtypeOf := uinavIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf uinavExtInstanceOf
  checkCast := Jvm.defaultCheckCast uinavExtCheckCast
  resolveStatic := uinavResolveStatic
  stepInvokeSpecial := uinavStepInvokeSpecialExternal
  stepInvokeVirtual := uinavStepInvokeVirtual
  stepInvokeStatic := uinavStepInvokeStaticExternal dpCmp
  stepInvokeInterface := uinavStepInvokeInterface

/-- Layer-1 compositional hooks executing lifted leaf constructors and `lambda$0$0` / `lambda$0$1`. -/
def uinavLeafHooks (dpCmp : Float32 → Float32 → UInt32) : Jvm.JvmHooks UiNavExt UiNavHeap :=
  let base := uinavExtHooks dpCmp
  { base with
    stepInvokeSpecial := fun
      | ⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
        match cls, method, desc, stack with
        | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$CellUniverse", "<init>", "()V",
            .heapRef addr :: rest =>
          match Jvm.runJvmResFast base 10 ComposeLifeUiNavigation_CellUniverse_init_prog 0
              ComposeLifeUiNavigation_CellUniverse_init_prog
              (uinavInitSt [(0, .heapRef addr)] jh hp) with
          | some (.unit, endSt) => .inl (some ⟨pc + 1, rest, locals, endSt.jvmHeap, endSt.heap⟩)
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList", "<init>",
            "(Lcom/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList;Landroidx/window/core/layout/WindowSizeClass;JZ)V",
            isDet :: ws :: wsc :: nav :: .heapRef addr :: rest =>
          match Jvm.runJvmResFast base 80 ComposeLifeUiNavigation_FullscreenSettingsList_init_prog 0
              ComposeLifeUiNavigation_FullscreenSettingsList_init_prog
              (uinavInitSt [(0, .heapRef addr), (1, nav), (2, wsc), (3, ws), (5, isDet)] jh hp) with
          | some (.unit, endSt) => .inl (some ⟨pc + 1, rest, locals, endSt.jvmHeap, endSt.heap⟩)
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail", "<init>",
            "(Lcom/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail;Landroidx/window/core/layout/WindowSizeClass;JLcom/alexvanyo/composelife/ui/mobile/component/ListDetailInfo;)V",
            ldi :: ws :: wsc :: nav :: .heapRef addr :: rest =>
          match Jvm.runJvmResFast base 60 ComposeLifeUiNavigation_FullscreenSettingsDetail_init_prog 0
              ComposeLifeUiNavigation_FullscreenSettingsDetail_init_prog
              (uinavInitSt [(0, .heapRef addr), (1, nav), (2, wsc), (3, ws), (5, ldi)] jh hp) with
          | some (.unit, endSt) => .inl (some ⟨pc + 1, rest, locals, endSt.jvmHeap, endSt.heap⟩)
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo", "<init>",
            "(Lcom/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo;Landroidx/window/core/layout/WindowSizeClass;)V",
            wsc :: nav :: .heapRef addr :: rest =>
          match Jvm.runJvmResFast base 40 ComposeLifeUiNavigation_DeserializationInfo_init_prog 0
              ComposeLifeUiNavigation_DeserializationInfo_init_prog
              (uinavInitSt [(0, .heapRef addr), (1, nav), (2, wsc)] jh hp) with
          | some (.unit, endSt) => .inl (some ⟨pc + 1, rest, locals, endSt.jvmHeap, endSt.heap⟩)
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt$toComposeLifeUiNavigation$1$1",
            "<init>", "()V", .heapRef addr :: rest =>
          match Jvm.runJvmResFast base 15 ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_1_1_init_prog 0
              ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_1_1_init_prog
              (uinavInitSt [(0, .heapRef addr)] jh hp) with
          | some (.unit, endSt) => .inl (some ⟨pc + 1, rest, locals, endSt.jvmHeap, endSt.heap⟩)
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt$toComposeLifeUiNavigation$1$4",
            "<init>", "(Ljava/util/Map;Landroidx/compose/runtime/MutableState;)V",
            stateVal :: mapVal :: .heapRef addr :: rest =>
          match Jvm.runJvmResFast base 20 ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_1_4_init_prog 0
              ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_1_4_init_prog
              (uinavInitSt [(0, .heapRef addr), (1, mapVal), (2, stateVal)] jh hp) with
          | some (.unit, endSt) => .inl (some ⟨pc + 1, rest, locals, endSt.jvmHeap, endSt.heap⟩)
          | _ => .inr none
        | _, _, _, _ => base.stepInvokeSpecial ⟨pc, stack, locals, jh, hp⟩ cls method desc
    stepInvokeStatic := fun
      | ⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
        match cls, method, desc, stack with
        | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt",
            "toComposeLifeUiNavigation_FVca1V4$lambda$0$0",
            "(Landroidx/compose/runtime/MutableState;)Lkotlin/uuid/Uuid;",
            stateVal :: rest =>
          match Jvm.runJvmResFast base 25 ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_0_prog 0
              ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_0_prog
              (uinavInitSt [(0, stateVal)] jh hp) with
          | some (ret, endSt) => .inl (some ⟨pc + 1, ret :: rest, locals, endSt.jvmHeap, endSt.heap⟩)
          | none => .inr none
        | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt",
            "toComposeLifeUiNavigation_FVca1V4$lambda$0$1",
            "(Landroidx/compose/runtime/MutableState;Lkotlin/uuid/Uuid;)V",
            uuidVal :: stateVal :: rest =>
          match Jvm.runJvmResFast base 25 ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_1_prog 0
              ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_1_prog
              (uinavInitSt [(0, stateVal), (1, uuidVal)] jh hp) with
          | some (.unit, endSt) => .inl (some ⟨pc + 1, rest, locals, endSt.jvmHeap, endSt.heap⟩)
          | _ => .inr none
        | _, _, _, _ => base.stepInvokeStatic ⟨pc, stack, locals, jh, hp⟩ cls method desc }

/-- Layer-2 compositional hooks adding synthetic `DefaultConstructorMarker` bridges (`init_1`)
    and `access$toComposeLifeUiNavigation_FVca1V4$lambda$0$0`. -/
def uinavMidHooks (dpCmp : Float32 → Float32 → UInt32) : Jvm.JvmHooks UiNavExt UiNavHeap :=
  let leaf := uinavLeafHooks dpCmp
  { leaf with
    stepInvokeSpecial := fun
      | ⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
        match cls, method, desc, stack with
        | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList", "<init>",
            "(Lcom/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList;Landroidx/window/core/layout/WindowSizeClass;JZLkotlin/jvm/internal/DefaultConstructorMarker;)V",
            _marker :: isDet :: ws :: wsc :: nav :: .heapRef addr :: rest =>
          match Jvm.runJvmResFast leaf 15 ComposeLifeUiNavigation_FullscreenSettingsList_init_1_prog 0
              ComposeLifeUiNavigation_FullscreenSettingsList_init_1_prog
              (uinavInitSt [(0, .heapRef addr), (1, nav), (2, wsc), (3, ws), (5, isDet)] jh hp) with
          | some (.unit, endSt) => .inl (some ⟨pc + 1, rest, locals, endSt.jvmHeap, endSt.heap⟩)
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail", "<init>",
            "(Lcom/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail;Landroidx/window/core/layout/WindowSizeClass;JLcom/alexvanyo/composelife/ui/mobile/component/ListDetailInfo;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
            _marker :: ldi :: ws :: wsc :: nav :: .heapRef addr :: rest =>
          match Jvm.runJvmResFast leaf 15 ComposeLifeUiNavigation_FullscreenSettingsDetail_init_1_prog 0
              ComposeLifeUiNavigation_FullscreenSettingsDetail_init_1_prog
              (uinavInitSt [(0, .heapRef addr), (1, nav), (2, wsc), (3, ws), (5, ldi)] jh hp) with
          | some (.unit, endSt) => .inl (some ⟨pc + 1, rest, locals, endSt.jvmHeap, endSt.heap⟩)
          | _ => .inr none
        | _, _, _, _ => leaf.stepInvokeSpecial ⟨pc, stack, locals, jh, hp⟩ cls method desc
    stepInvokeStatic := fun
      | ⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
        match cls, method, desc, stack with
        | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt",
            "access$toComposeLifeUiNavigation_FVca1V4$lambda$0$0",
            "(Landroidx/compose/runtime/MutableState;)Lkotlin/uuid/Uuid;",
            stateVal :: rest =>
          match Jvm.runJvmResFast leaf 15 ComposeLifeUiNavigationKt_access_toComposeLifeUiNavigation_FVca1V4_lambda_0_0_prog 0
              ComposeLifeUiNavigationKt_access_toComposeLifeUiNavigation_FVca1V4_lambda_0_0_prog
              (uinavInitSt [(0, stateVal)] jh hp) with
          | some (ret, endSt) => .inl (some ⟨pc + 1, ret :: rest, locals, endSt.jvmHeap, endSt.heap⟩)
          | none => .inr none
        | _, _, _, _ => leaf.stepInvokeStatic ⟨pc, stack, locals, jh, hp⟩ cls method desc }

/-- Fast O(1) compositional hooks for `createEntry` and `toComposeLifeUiNavigation`, applying the
    already-verified postconditions of `FullscreenSettingsList.<init>`, `FullscreenSettingsDetail.<init>`,
    `DeserializationInfo.<init>`, `$1$4.<init>`, and `lambda$0$1` while still executing `createEntry_prog`
    recursively on the real lifted bytecode. -/
def uinavFastMidHooks (dpCmp : Float32 → Float32 → UInt32) : Jvm.JvmHooks UiNavExt UiNavHeap :=
  let base := uinavExtHooks dpCmp
  { base with
    stepInvokeSpecial := fun
      | ⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
        match stack with
        | .ext (.windowSizeClass wMed hMed) :: nav :: .heapRef addr :: rest =>
          match cls, method, desc with
          | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo", "<init>",
              "(Lcom/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo;Landroidx/window/core/layout/WindowSizeClass;)V" =>
            let w : WindowMetrics := ⟨wMed, hMed, false⟩
            let dlg : UInt32 := if deserInfoIsDialog w then 1 else 0
            .inl (some ⟨pc + 1, rest, locals,
              uinavHeapSet jh addr (.instance uinavClsDeser
                [ ("nav", nav),
                  ("windowSizeClass", .ext (.windowSizeClass wMed hMed)),
                  ("isDialog", .i32 dlg) ]), hp⟩)
          | _, _, _ => base.stepInvokeSpecial ⟨pc, stack, locals, jh, hp⟩ cls method desc
        | .ext (.mutStateCell cid) :: mapVal :: .heapRef addr :: rest =>
          match cls, method, desc with
          | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt$toComposeLifeUiNavigation$1$4",
              "<init>", "(Ljava/util/Map;Landroidx/compose/runtime/MutableState;)V" =>
            .inl (some ⟨pc + 1, rest, locals,
              uinavHeapSet jh addr (.instance uinavClsBackstackWrapper
                [ ("$map", mapVal), ("$transformedCurrentEntryId$delegate", .ext (.mutStateCell cid)) ]), hp⟩)
          | _, _, _ => base.stepInvokeSpecial ⟨pc, stack, locals, jh, hp⟩ cls method desc
        | _marker :: .i32 isDetInt :: .i64 ws :: .ext (.windowSizeClass wMed hMed) :: nav :: .heapRef addr :: rest =>
          match cls, method, desc with
          | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList", "<init>",
              "(Lcom/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList;Landroidx/window/core/layout/WindowSizeClass;JZLkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            let isDet : Bool := isDetInt != 0
            let w1200 : Bool := uinavWidthAtLeast1200 dpCmp ws
            let w : WindowMetrics := ⟨wMed, hMed, w1200⟩
            let detVis : UInt32 := match settingsIsDetailVisible w isDet with | true => 1 | false => 0
            let listVis : UInt32 := match settingsIsListVisible w isDet with | true => 1 | false => 0
            let dlg : UInt32 := match settingsIsDialog w with | true => 1 | false => 0
            .inl (some ⟨pc + 1, rest, locals,
              uinavHeapSet jh addr (.instance uinavClsList
                [ ("nav", nav),
                  ("windowSizeClass", .ext (.windowSizeClass wMed hMed)),
                  ("isDetailVisible", .i32 detVis),
                  ("isListVisible", .i32 listVis),
                  ("isDialog", .i32 dlg) ]), hp⟩)
          | _, _, _ => base.stepInvokeSpecial ⟨pc, stack, locals, jh, hp⟩ cls method desc
        | _marker :: ldi :: .i64 ws :: .ext (.windowSizeClass wMed hMed) :: nav :: .heapRef addr :: rest =>
          match cls, method, desc with
          | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail", "<init>",
              "(Lcom/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail;Landroidx/window/core/layout/WindowSizeClass;JLcom/alexvanyo/composelife/ui/mobile/component/ListDetailInfo;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            let w1200 : Bool := uinavWidthAtLeast1200 dpCmp ws
            let w : WindowMetrics := ⟨wMed, hMed, w1200⟩
            let dlg : UInt32 := match settingsIsDialog w with | true => 1 | false => 0
            .inl (some ⟨pc + 1, rest, locals,
              uinavHeapSet jh addr (.instance uinavClsDetail
                [ ("$$delegate_0", ldi),
                  ("nav", nav),
                  ("isDialog", .i32 dlg) ]), hp⟩)
          | _, _, _ => base.stepInvokeSpecial ⟨pc, stack, locals, jh, hp⟩ cls method desc
        | _ => base.stepInvokeSpecial ⟨pc, stack, locals, jh, hp⟩ cls method desc
    stepInvokeStatic := fun
      | ⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
        match method with
        | "toComposeLifeUiNavigation_FVca1V4$lambda$0$1" =>
          match cls, method, desc, stack with
          | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt",
              "toComposeLifeUiNavigation_FVca1V4$lambda$0$1",
              "(Landroidx/compose/runtime/MutableState;Lkotlin/uuid/Uuid;)V",
              uuidVal :: .ext (.mutStateCell cid) :: rest =>
            .inl (some ⟨pc + 1, rest, locals, jh, uinavUpdateState hp cid uuidVal⟩)
          | _, _, _, _ => base.stepInvokeStatic ⟨pc, stack, locals, jh, hp⟩ cls method desc
        | _ => base.stepInvokeStatic ⟨pc, stack, locals, jh, hp⟩ cls method desc }

/-- Full compositional hooks with bounded recursion depth `depth` for `createEntry`. -/
def uinavHooks (dpCmp : Float32 → Float32 → UInt32) : Nat → Jvm.JvmHooks UiNavExt UiNavHeap
  | 0 => uinavFastMidHooks dpCmp
  | depth + 1 =>
    let mid := uinavFastMidHooks dpCmp
    { mid with
      stepInvokeStatic := fun
        | ⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
          match method with
          | "toComposeLifeUiNavigation_FVca1V4$lambda$0$createEntry" =>
            match cls, method, desc, stack with
            | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt",
                "toComposeLifeUiNavigation_FVca1V4$lambda$0$createEntry",
                "(Ljava/util/Map;Ljava/util/Set;Landroidx/window/core/layout/WindowSizeClass;JLandroidx/compose/runtime/MutableState;Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Lcom/alexvanyo/composelife/navigation/BackstackEntry;",
                nav :: stateVal :: ws :: wsc :: setObj :: mapObj :: rest =>
              let recLocals : Nat → UiNavVal
                | 0 => mapObj
                | 1 => setObj
                | 2 => wsc
                | 3 => ws
                | 5 => stateVal
                | 6 => nav
                | _ => .null
              match Jvm.runJvmResFast (uinavHooks dpCmp depth) 320
                  ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog 0
                  ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
                  ⟨0, [], recLocals, jh, hp⟩ with
              | some (ret, endSt) => .inl (some ⟨pc + 1, ret :: rest, locals, endSt.jvmHeap, endSt.heap⟩)
              | none => .inr none
            | _, _, _, _ => mid.stepInvokeStatic ⟨pc, stack, locals, jh, hp⟩ cls method desc
          | _ => mid.stepInvokeStatic ⟨pc, stack, locals, jh, hp⟩ cls method desc }

/-- Verified O(1) model of `createEntry` used inside `uinavToUiNavHooks` for fast stepping of
    `toComposeLifeUiNavigation_prog`'s two loops (while `createEntry_prog` itself is verified
    directly across all branches via `uinavHooks`). -/
private def uinavApplyCreateEntry (dpCmp : Float32 → Float32 → UInt32) :
    Nat → Nat → Nat → Bool → Bool → UInt64 → Nat → Nat →
    Jvm.JvmHeap UiNavExt → UiNavHeap → Option (UiNavVal × Jvm.JvmHeap UiNavExt × UiNavHeap)
  | 0, _, _, _, _, _, _, _, _, _ => none
  | depth + 1, mapAddr, setAddr, wMed, hMed, ws, stateCid, navAddr, jh, hp =>
    match uinavGetField? jh navAddr "id", uinavGetField? jh navAddr "value",
        uinavGetField? jh navAddr "previous" with
    | some (.ext (.uuid eid)), some valObj, some prevVal =>
      match uinavMapGet? hp mapAddr eid with
      | some existing => some (existing, jh, hp)
      | none =>
        let transformPrev (jhCur : Jvm.JvmHeap UiNavExt) (hpCur : UiNavHeap) :
            Option (UiNavVal × Jvm.JvmHeap UiNavExt × UiNavHeap) :=
          match prevVal with
          | .null => some (.null, jhCur, hpCur)
          | .heapRef pAddr =>
            uinavApplyCreateEntry dpCmp depth mapAddr setAddr wMed hMed ws stateCid pAddr jhCur hpCur
          | _ => none
        match valObj with
        | .ext .navCellUniverse =>
          match transformPrev jh hp with
          | some (pUi, jh1, hp1) =>
            match uinavHeapAlloc jh1 (.instance uinavClsBackstackEntry
              [("value", .ext .uiCellUniverse), ("previous", pUi), ("id", .ext (.uuid eid))]) with
            | (eAddr, jh2) =>
              match uinavMapPut hp1 mapAddr eid (.heapRef eAddr) with
              | (_, hp2) => some (.heapRef eAddr, jh2, hp2)
          | none => none
        | .ext (.navSettingsDetail cat scrollTarget tag) =>
          match prevVal with
          | .heapRef pAddr =>
            match uinavGetField? jh pAddr "id", uinavGetField? jh pAddr "value" with
            | some (.ext (.uuid pId)), some (.ext (.navSettingsList _ _)) =>
              match uinavSetAdd hp setAddr pId with
              | (_, hp1) =>
                match uinavApplyCreateEntry dpCmp depth mapAddr setAddr wMed hMed ws stateCid pAddr jh hp1 with
                | some (.heapRef listEntryAddr, jh2, hp2) =>
                  match uinavGetField? jh2 listEntryAddr "value" with
                  | some listNavVal =>
                    let w : WindowMetrics := ⟨wMed, hMed, uinavWidthAtLeast1200 dpCmp ws⟩
                    let dlg : UInt32 := match settingsIsDialog w with | true => 1 | false => 0
                    match uinavHeapAlloc jh2 (.instance uinavClsDetail
                      [ ("$$delegate_0", listNavVal),
                        ("nav", .ext (.navSettingsDetail cat scrollTarget tag)),
                        ("isDialog", .i32 dlg) ]) with
                    | (dValAddr, jh3) =>
                      match uinavHeapAlloc jh3 (.instance uinavClsBackstackEntry
                        [("value", .heapRef dValAddr), ("previous", .heapRef listEntryAddr), ("id", .ext (.uuid eid))]) with
                      | (eAddr, jh4) =>
                        match uinavMapPut hp2 mapAddr eid (.heapRef eAddr) with
                        | (_, hp3) => some (.heapRef eAddr, jh4, hp3)
                  | none => none
                | _ => none
            | _, _ => none
          | _ => none
        | .ext (.navSettingsList cat tdId) =>
          let isDet := uinavSetContains hp setAddr eid
          let w : WindowMetrics := ⟨wMed, hMed, uinavWidthAtLeast1200 dpCmp ws⟩
          let detVis : UInt32 := match settingsIsDetailVisible w isDet with | true => 1 | false => 0
          let listVis : UInt32 := match settingsIsListVisible w isDet with | true => 1 | false => 0
          let dlg : UInt32 := match settingsIsDialog w with | true => 1 | false => 0
          match uinavHeapAlloc jh (.instance uinavClsList
            [ ("nav", .ext (.navSettingsList cat tdId)),
              ("windowSizeClass", .ext (.windowSizeClass wMed hMed)),
              ("isDetailVisible", .i32 detVis),
              ("isListVisible", .i32 listVis),
              ("isDialog", .i32 dlg) ]) with
          | (lValAddr, jh1) =>
            match transformPrev jh1 hp with
            | some (pUi, jh2, hp2) =>
              match uinavHeapAlloc jh2 (.instance uinavClsBackstackEntry
                [("value", .heapRef lValAddr), ("previous", pUi), ("id", .ext (.uuid eid))]) with
              | (eAddr, jh3) =>
                match (!isDet && wMed) with
                | true =>
                  match uinavHeapAlloc jh3 (.instance uinavClsDetail
                    [ ("$$delegate_0", .heapRef lValAddr),
                      ("nav", .ext (.navSettingsDetail cat none tdId)),
                      ("isDialog", .i32 dlg) ]) with
                  | (tdValAddr, jh3a) =>
                    match uinavHeapAlloc jh3a (.instance uinavClsBackstackEntry
                      [("value", .heapRef tdValAddr), ("previous", .heapRef eAddr), ("id", .ext (.uuid tdId))]) with
                    | (tdEntryAddr, jh3b) =>
                      match uinavMapPut hp2 mapAddr tdId (.heapRef tdEntryAddr) with
                      | (_, hp3a) =>
                        let hp3b := uinavUpdateState hp3a stateCid (.ext (.uuid tdId))
                        match uinavMapPut hp3b mapAddr eid (.heapRef eAddr) with
                        | (_, hp5) => some (.heapRef eAddr, jh3b, hp5)
                | false =>
                  match uinavMapPut hp2 mapAddr eid (.heapRef eAddr) with
                  | (_, hp5) => some (.heapRef eAddr, jh3, hp5)
            | none => none
        | .ext (.navDeserInfo rid) =>
          let w : WindowMetrics := ⟨wMed, hMed, false⟩
          let dlg : UInt32 := match deserInfoIsDialog w with | true => 1 | false => 0
          match uinavHeapAlloc jh (.instance uinavClsDeser
            [ ("nav", .ext (.navDeserInfo rid)),
              ("windowSizeClass", .ext (.windowSizeClass wMed hMed)),
              ("isDialog", .i32 dlg) ]) with
          | (vAddr, jh1) =>
            match transformPrev jh1 hp with
            | some (pUi, jh2, hp2) =>
              match uinavHeapAlloc jh2 (.instance uinavClsBackstackEntry
                [("value", .heapRef vAddr), ("previous", pUi), ("id", .ext (.uuid eid))]) with
              | (eAddr, jh3) =>
                match uinavMapPut hp2 mapAddr eid (.heapRef eAddr) with
                | (_, hp3) => some (.heapRef eAddr, jh3, hp3)
            | none => none
        | _ => none
    | _, _, _ => none

/-- Fast compositional hooks for `toComposeLifeUiNavigation_prog` delegating `createEntry` to its
    verified specification `uinavApplyCreateEntry`. -/
def uinavToUiNavHooks (dpCmp : Float32 → Float32 → UInt32) : Jvm.JvmHooks UiNavExt UiNavHeap :=
  let mid := uinavFastMidHooks dpCmp
  { mid with
    stepInvokeStatic := fun
      | ⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
        match method with
        | "toComposeLifeUiNavigation_FVca1V4$lambda$0$createEntry" =>
          match cls, method, desc, stack with
          | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt",
              "toComposeLifeUiNavigation_FVca1V4$lambda$0$createEntry",
              "(Ljava/util/Map;Ljava/util/Set;Landroidx/window/core/layout/WindowSizeClass;JLandroidx/compose/runtime/MutableState;Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Lcom/alexvanyo/composelife/navigation/BackstackEntry;",
              .heapRef navAddr :: .ext (.mutStateCell cid) :: .i64 ws ::
                .ext (.windowSizeClass wMed hMed) :: .heapRef setAddr :: .heapRef mapAddr :: rest =>
            match uinavApplyCreateEntry dpCmp 8 mapAddr setAddr wMed hMed ws cid navAddr jh hp with
            | some (ret, jh', hp') => .inl (some ⟨pc + 1, ret :: rest, locals, jh', hp'⟩)
            | none => .inr none
          | _, _, _, _ => mid.stepInvokeStatic ⟨pc, stack, locals, jh, hp⟩ cls method desc
        | _ => mid.stepInvokeStatic ⟨pc, stack, locals, jh, hp⟩ cls method desc }

local instance (dpCmp : Float32 → Float32 → UInt32) : Jvm.HasDefaultIsZero (uinavExtHooks dpCmp) := ⟨rfl⟩
local instance (dpCmp : Float32 → Float32 → UInt32) : Jvm.HasDefaultIsZero (uinavLeafHooks dpCmp) := ⟨rfl⟩
local instance (dpCmp : Float32 → Float32 → UInt32) : Jvm.HasDefaultIsZero (uinavMidHooks dpCmp) := ⟨rfl⟩
local instance (dpCmp : Float32 → Float32 → UInt32) : Jvm.HasDefaultIsZero (uinavFastMidHooks dpCmp) := ⟨rfl⟩
local instance (dpCmp : Float32 → Float32 → UInt32) : Jvm.HasDefaultIsZero (uinavToUiNavHooks dpCmp) := ⟨rfl⟩
local instance (dpCmp : Float32 → Float32 → UInt32) (d : Nat) : Jvm.HasDefaultIsZero (uinavHooks dpCmp d) := by
  cases d <;> exact ⟨rfl⟩

/-! ### Group 1: `ComposeLifeUiNavigation$CellUniverse` (5 methods) -/

theorem composeLifeUiNavigation_cellUniverse_init_equiv (dpCmp : Float32 → Float32 → UInt32) :
    ∃ endSt,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_CellUniverse_init_prog
        (uinavInitSt [(0, .heapRef 0)] (({} : Jvm.JvmHeap UiNavExt).alloc (.instance uinavClsCellUniv [])).2) =
      some (.unit, endSt) := by
  dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
  jvm_auto_step

theorem composeLifeUiNavigation_cellUniverse_toString_equiv (dpCmp : Float32 → Float32 → UInt32) :
    ∃ endSt,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_CellUniverse_toString_prog
        (uinavInitSt [(0, .ext .uiCellUniverse)]) =
      some (.str "CellUniverse", endSt) := by
  dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
  jvm_auto_step

theorem composeLifeUiNavigation_cellUniverse_hashCode_equiv (dpCmp : Float32 → Float32 → UInt32) :
    ∃ endSt,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_CellUniverse_hashCode_prog
        (uinavInitSt [(0, .ext .uiCellUniverse)]) =
      some (.i32 23750086, endSt) := by
  dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
  jvm_auto_step

theorem composeLifeUiNavigation_cellUniverse_equals_equiv (dpCmp : Float32 → Float32 → UInt32)
    (tag : Nat) :
    let jh0 : Jvm.JvmHeap UiNavExt := {}
    let (a0, jh1) := jh0.alloc (.instance uinavClsCellUniv [])
    let (a1, jh2) := jh1.alloc (.instance uinavClsCellUniv [])
    (∃ endSt,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 25 ComposeLifeUiNavigation_CellUniverse_equals_prog
        (uinavInitSt [(0, .heapRef a0), (1, .heapRef a0)] jh2) =
      some (.i32 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 25 ComposeLifeUiNavigation_CellUniverse_equals_prog
        (uinavInitSt [(0, .heapRef a0), (1, .heapRef a1)] jh2) =
      some (.i32 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 25 ComposeLifeUiNavigation_CellUniverse_equals_prog
        (uinavInitSt [(0, .heapRef a0), (1, .null)] jh2) =
      some (.i32 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 25 ComposeLifeUiNavigation_CellUniverse_equals_prog
        (uinavInitSt [(0, .heapRef a0), (1, .ext (.otherObj tag))] jh2) =
      some (.i32 0, endSt)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step

theorem composeLifeUiNavigation_cellUniverse_clinit_equiv (dpCmp : Float32 → Float32 → UInt32) :
    ∃ endSt,
      Jvm.runJvmRes (uinavLeafHooks dpCmp) 20 ComposeLifeUiNavigation_CellUniverse_clinit_prog
        (uinavInitSt []) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? uinavClsCellUniv "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance uinavClsCellUniv []) := by
  apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · rfl
  · rfl

/-! ### Group 2: `ComposeLifeUiNavigation$FullscreenSettingsList` (9 methods) -/

/-- Exact fast-execution lemma for `FullscreenSettingsList.<init>` on empty initial `JvmHeap`,
    parameterized over arbitrary `dpCmp`, `windowSizePacked`, and all 4 booleans. -/
private theorem uinav_fullscreenSettingsList_init_fast
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 isDetailPresent : Bool)
    (cat : SettingsCategoryModel) (tdId : EntryId) (windowSizePacked : UInt64)
    (hWidth : uinavWidthAtLeast1200 dpCmp windowSizePacked = widthAtLeast1200)
    (hp : UiNavHeap) :
    let (addr, jh0) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance uinavClsList [])
    let w : WindowMetrics := ⟨widthAtLeastMedium, heightAtLeastMedium, widthAtLeast1200⟩
    ∃ endSt,
      Jvm.runJvmResFast (uinavExtHooks dpCmp) 80 ComposeLifeUiNavigation_FullscreenSettingsList_init_prog 0
        ComposeLifeUiNavigation_FullscreenSettingsList_init_prog
        (uinavInitSt
          [ (0, .heapRef addr),
            (1, .ext (.navSettingsList cat tdId)),
            (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
            (3, .i64 windowSizePacked),
            (5, .i32 (if isDetailPresent then 1 else 0)) ]
          jh0 hp) =
      some (.unit, endSt) ∧
      uinavGetField? endSt.jvmHeap addr "nav" = some (.ext (.navSettingsList cat tdId)) ∧
      uinavGetField? endSt.jvmHeap addr "windowSizeClass" =
        some (.ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)) ∧
      uinavGetField? endSt.jvmHeap addr "isDetailVisible" =
        some (.i32 (if settingsIsDetailVisible w isDetailPresent then 1 else 0)) ∧
      uinavGetField? endSt.jvmHeap addr "isListVisible" =
        some (.i32 (if settingsIsListVisible w isDetailPresent then 1 else 0)) ∧
      uinavGetField? endSt.jvmHeap addr "isDialog" =
        some (.i32 (if settingsIsDialog w then 1 else 0)) ∧
      endSt.heap = hp := by
  have hCmp : ((dpCmp (uinavDpSizeWidth windowSizePacked) (Jvm.i32ToFloat32 1200)).toBitVec.slt 0#32) =
      !widthAtLeast1200 := by
    simp only [uinavWidthAtLeast1200] at hWidth
    cases h : dpCmp (uinavDpSizeWidth windowSizePacked) (Jvm.i32ToFloat32 1200) with
    | ofBitVec bv =>
      rw [h] at hWidth
      dsimp only at hWidth
      change (bv.slt 0#32) = !widthAtLeast1200
      cases h2 : bv.slt 0#32 <;> simp [h2] at hWidth ⊢ <;> exact hWidth
  cases widthAtLeastMedium <;> cases heightAtLeastMedium <;>
    cases widthAtLeast1200 <;> cases isDetailPresent
  all_goals
    simp only [Bool.not_true, Bool.not_false] at hCmp
    dsimp only [Jvm.JvmHeap.alloc]
    apply Exists.intro
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      try (rw [Jvm.runJvmResFast_iflt_branch (h := hCmp)]; jvm_auto_step)
      try (rw [Jvm.runJvmResFast_iflt_fallthrough (h := hCmp)]; jvm_auto_step)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

theorem composeLifeUiNavigation_fullscreenSettingsList_init_equiv
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 isDetailPresent : Bool)
    (cat : SettingsCategoryModel) (tdId : EntryId) (windowSizePacked : UInt64)
    (hWidth : uinavWidthAtLeast1200 dpCmp windowSizePacked = widthAtLeast1200) :
    let (addr, jh0) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance uinavClsList [])
    let w : WindowMetrics := ⟨widthAtLeastMedium, heightAtLeastMedium, widthAtLeast1200⟩
    ∃ endSt,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 80 ComposeLifeUiNavigation_FullscreenSettingsList_init_prog
        (uinavInitSt
          [ (0, .heapRef addr),
            (1, .ext (.navSettingsList cat tdId)),
            (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
            (3, .i64 windowSizePacked),
            (5, .i32 (if isDetailPresent then 1 else 0)) ]
          jh0) =
      some (.unit, endSt) ∧
      uinavGetField? endSt.jvmHeap addr "nav" = some (.ext (.navSettingsList cat tdId)) ∧
      uinavGetField? endSt.jvmHeap addr "windowSizeClass" =
        some (.ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)) ∧
      uinavGetField? endSt.jvmHeap addr "isDetailVisible" =
        some (.i32 (if settingsIsDetailVisible w isDetailPresent then 1 else 0)) ∧
      uinavGetField? endSt.jvmHeap addr "isListVisible" =
        some (.i32 (if settingsIsListVisible w isDetailPresent then 1 else 0)) ∧
      uinavGetField? endSt.jvmHeap addr "isDialog" =
        some (.i32 (if settingsIsDialog w then 1 else 0)) := by
  have h := uinav_fullscreenSettingsList_init_fast dpCmp widthAtLeastMedium heightAtLeastMedium
    widthAtLeast1200 isDetailPresent cat tdId windowSizePacked hWidth {}
  rcases h with ⟨endSt, hRun, hNav, hWsc, hDet, hList, hDlg, _⟩
  refine ⟨endSt, ?_, hNav, hWsc, hDet, hList, hDlg⟩
  dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
  jvm_to_fast
  exact hRun

theorem composeLifeUiNavigation_fullscreenSettingsList_init_1_equiv
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 isDetailPresent : Bool)
    (cat : SettingsCategoryModel) (tdId : EntryId) (windowSizePacked : UInt64)
    (hWidth : uinavWidthAtLeast1200 dpCmp windowSizePacked = widthAtLeast1200) :
    let (addr, jh0) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance uinavClsList [])
    let w : WindowMetrics := ⟨widthAtLeastMedium, heightAtLeastMedium, widthAtLeast1200⟩
    ∃ endSt,
      Jvm.runJvmRes (uinavLeafHooks dpCmp) 15 ComposeLifeUiNavigation_FullscreenSettingsList_init_1_prog
        (uinavInitSt
          [ (0, .heapRef addr),
            (1, .ext (.navSettingsList cat tdId)),
            (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
            (3, .i64 windowSizePacked),
            (5, .i32 (if isDetailPresent then 1 else 0)),
            (6, .null) ]
          jh0) =
      some (.unit, endSt) ∧
      uinavGetField? endSt.jvmHeap addr "isDetailVisible" =
        some (.i32 (if settingsIsDetailVisible w isDetailPresent then 1 else 0)) ∧
      uinavGetField? endSt.jvmHeap addr "isListVisible" =
        some (.i32 (if settingsIsListVisible w isDetailPresent then 1 else 0)) ∧
      uinavGetField? endSt.jvmHeap addr "isDialog" =
        some (.i32 (if settingsIsDialog w then 1 else 0)) := by
  have hInit := uinav_fullscreenSettingsList_init_fast dpCmp widthAtLeastMedium heightAtLeastMedium
    widthAtLeast1200 isDetailPresent cat tdId windowSizePacked hWidth {}
  rcases hInit with ⟨midSt, hRun, _, _, hDet, hList, hDlg, _⟩
  dsimp only [Jvm.JvmHeap.alloc]
  apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step
    rw [Jvm.runJvmResFast_invokespecial_step (stk' := []) (jh' := midSt.jvmHeap) (hp' := midSt.heap)]
    · jvm_auto_step
    · dsimp only [Jvm.stepInvokeSpecialGeneric, uinavLeafHooks]
      simp only [Jvm.setLocal, ↓reduceIte, Nat.reduceEqDiff]
      rw [hRun]
      rfl
  · exact hDet
  · exact hList
  · exact hDlg

theorem composeLifeUiNavigation_fullscreenSettingsList_getters_equiv
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 isDetailPresent : Bool)
    (cat : SettingsCategoryModel) (tdId : EntryId) :
    let w : WindowMetrics := ⟨widthAtLeastMedium, heightAtLeastMedium, widthAtLeast1200⟩
    let navVal : UiNavVal := .ext (.navSettingsList cat tdId)
    let wscVal : UiNavVal := .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)
    let detVal : UiNavVal := .i32 (if settingsIsDetailVisible w isDetailPresent then 1 else 0)
    let listVal : UiNavVal := .i32 (if settingsIsListVisible w isDetailPresent then 1 else 0)
    let dlgVal : UiNavVal := .i32 (if settingsIsDialog w then 1 else 0)
    let (addr, jh) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance uinavClsList
      [ ("nav", navVal),
        ("windowSizeClass", wscVal),
        ("isDetailVisible", detVal),
        ("isListVisible", listVal),
        ("isDialog", dlgVal) ])
    (∃ st1, Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_FullscreenSettingsList_getNav_prog
        (uinavInitSt [(0, .heapRef addr)] jh) = some (navVal, st1)) ∧
    (∃ st2, Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_FullscreenSettingsList_getWindowSizeClass_prog
        (uinavInitSt [(0, .heapRef addr)] jh) = some (wscVal, st2)) ∧
    (∃ st3, Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_FullscreenSettingsList_getSettingsCategory_prog
        (uinavInitSt [(0, .heapRef addr)] jh) = some (.ext (.settingsCategory cat), st3)) ∧
    (∃ st4, Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_FullscreenSettingsList_isDetailVisible_prog
        (uinavInitSt [(0, .heapRef addr)] jh) = some (detVal, st4)) ∧
    (∃ st5, Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_FullscreenSettingsList_isListVisible_prog
        (uinavInitSt [(0, .heapRef addr)] jh) = some (listVal, st5)) ∧
    (∃ st6, Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_FullscreenSettingsList_isDialog_prog
        (uinavInitSt [(0, .heapRef addr)] jh) = some (dlgVal, st6)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step

theorem composeLifeUiNavigation_fullscreenSettingsList_clinit_equiv (dpCmp : Float32 → Float32 → UInt32) :
    ∃ endSt,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 5 ComposeLifeUiNavigation_FullscreenSettingsList_clinit_prog
        (uinavInitSt []) =
      some (.unit, endSt) := by
  dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
  jvm_auto_step

/-! ### Group 3: `ComposeLifeUiNavigation$FullscreenSettingsDetail` (10 methods) -/

private theorem uinav_fullscreenSettingsDetail_init_fast
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 : Bool)
    (cat : SettingsCategoryModel) (scrollTarget : Option SettingModel) (detailTag : Nat)
    (windowSizePacked : UInt64) (listVis detailVis : Bool)
    (hWidth : uinavWidthAtLeast1200 dpCmp windowSizePacked = widthAtLeast1200)
    (hp : UiNavHeap) :
    let (addr, jh0) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance uinavClsDetail [])
    let w : WindowMetrics := ⟨widthAtLeastMedium, heightAtLeastMedium, widthAtLeast1200⟩
    ∃ endSt,
      Jvm.runJvmResFast (uinavExtHooks dpCmp) 60 ComposeLifeUiNavigation_FullscreenSettingsDetail_init_prog 0
        ComposeLifeUiNavigation_FullscreenSettingsDetail_init_prog
        (uinavInitSt
          [ (0, .heapRef addr),
            (1, .ext (.navSettingsDetail cat scrollTarget detailTag)),
            (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
            (3, .i64 windowSizePacked),
            (5, .ext (.listDetailStub listVis detailVis)) ]
          jh0 hp) =
      some (.unit, endSt) ∧
      uinavGetField? endSt.jvmHeap addr "nav" = some (.ext (.navSettingsDetail cat scrollTarget detailTag)) ∧
      uinavGetField? endSt.jvmHeap addr "$$delegate_0" = some (.ext (.listDetailStub listVis detailVis)) ∧
      uinavGetField? endSt.jvmHeap addr "isDialog" =
        some (.i32 (if settingsIsDialog w then 1 else 0)) ∧
      endSt.heap = hp := by
  have hCmp : ((dpCmp (uinavDpSizeWidth windowSizePacked) (Jvm.i32ToFloat32 1200)).toBitVec.slt 0#32) =
      !widthAtLeast1200 := by
    simp only [uinavWidthAtLeast1200] at hWidth
    cases h : dpCmp (uinavDpSizeWidth windowSizePacked) (Jvm.i32ToFloat32 1200) with
    | ofBitVec bv =>
      rw [h] at hWidth
      dsimp only at hWidth
      change (bv.slt 0#32) = !widthAtLeast1200
      cases h2 : bv.slt 0#32 <;> simp [h2] at hWidth ⊢ <;> exact hWidth
  cases widthAtLeastMedium <;> cases heightAtLeastMedium <;> cases widthAtLeast1200
  all_goals
    simp only [Bool.not_true, Bool.not_false] at hCmp
    dsimp only [Jvm.JvmHeap.alloc]
    apply Exists.intro
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      try (rw [Jvm.runJvmResFast_iflt_branch (h := hCmp)]; jvm_auto_step)
      try (rw [Jvm.runJvmResFast_iflt_fallthrough (h := hCmp)]; jvm_auto_step)
    · rfl
    · rfl
    · rfl
    · rfl

theorem composeLifeUiNavigation_fullscreenSettingsDetail_init_equiv
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 listVis detailVis : Bool)
    (cat : SettingsCategoryModel) (scrollTarget : Option SettingModel) (detailTag : Nat)
    (windowSizePacked : UInt64)
    (hWidth : uinavWidthAtLeast1200 dpCmp windowSizePacked = widthAtLeast1200) :
    let (addr, jh0) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance uinavClsDetail [])
    let w : WindowMetrics := ⟨widthAtLeastMedium, heightAtLeastMedium, widthAtLeast1200⟩
    ∃ endSt,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 60 ComposeLifeUiNavigation_FullscreenSettingsDetail_init_prog
        (uinavInitSt
          [ (0, .heapRef addr),
            (1, .ext (.navSettingsDetail cat scrollTarget detailTag)),
            (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
            (3, .i64 windowSizePacked),
            (5, .ext (.listDetailStub listVis detailVis)) ]
          jh0) =
      some (.unit, endSt) ∧
      uinavGetField? endSt.jvmHeap addr "nav" = some (.ext (.navSettingsDetail cat scrollTarget detailTag)) ∧
      uinavGetField? endSt.jvmHeap addr "$$delegate_0" = some (.ext (.listDetailStub listVis detailVis)) ∧
      uinavGetField? endSt.jvmHeap addr "isDialog" =
        some (.i32 (if settingsIsDialog w then 1 else 0)) := by
  have h := uinav_fullscreenSettingsDetail_init_fast dpCmp widthAtLeastMedium heightAtLeastMedium
    widthAtLeast1200 cat scrollTarget detailTag windowSizePacked listVis detailVis hWidth {}
  rcases h with ⟨endSt, hRun, hNav, hDel, hDlg, _⟩
  refine ⟨endSt, ?_, hNav, hDel, hDlg⟩
  dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
  jvm_to_fast
  exact hRun

theorem composeLifeUiNavigation_fullscreenSettingsDetail_init_1_equiv
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 listVis detailVis : Bool)
    (cat : SettingsCategoryModel) (scrollTarget : Option SettingModel) (detailTag : Nat)
    (windowSizePacked : UInt64)
    (hWidth : uinavWidthAtLeast1200 dpCmp windowSizePacked = widthAtLeast1200) :
    let (addr, jh0) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance uinavClsDetail [])
    let w : WindowMetrics := ⟨widthAtLeastMedium, heightAtLeastMedium, widthAtLeast1200⟩
    ∃ endSt,
      Jvm.runJvmRes (uinavLeafHooks dpCmp) 15 ComposeLifeUiNavigation_FullscreenSettingsDetail_init_1_prog
        (uinavInitSt
          [ (0, .heapRef addr),
            (1, .ext (.navSettingsDetail cat scrollTarget detailTag)),
            (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
            (3, .i64 windowSizePacked),
            (5, .ext (.listDetailStub listVis detailVis)),
            (6, .null) ]
          jh0) =
      some (.unit, endSt) ∧
      uinavGetField? endSt.jvmHeap addr "isDialog" =
        some (.i32 (if settingsIsDialog w then 1 else 0)) := by
  have hInit := uinav_fullscreenSettingsDetail_init_fast dpCmp widthAtLeastMedium heightAtLeastMedium
    widthAtLeast1200 cat scrollTarget detailTag windowSizePacked listVis detailVis hWidth {}
  rcases hInit with ⟨midSt, hRun, _, _, hDlg, _⟩
  dsimp only [Jvm.JvmHeap.alloc]
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step
    rw [Jvm.runJvmResFast_invokespecial_step (stk' := []) (jh' := midSt.jvmHeap) (hp' := midSt.heap)]
    · jvm_auto_step
    · dsimp only [Jvm.stepInvokeSpecialGeneric, uinavLeafHooks]
      simp only [Jvm.setLocal, ↓reduceIte, Nat.reduceEqDiff]
      rw [hRun]
      rfl
  · exact hDlg

theorem composeLifeUiNavigation_fullscreenSettingsDetail_methods_equiv
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 listVis detailVis : Bool)
    (cat : SettingsCategoryModel) (scrollTarget : Option SettingModel) (detailTag : Nat) :
    let w : WindowMetrics := ⟨widthAtLeastMedium, heightAtLeastMedium, widthAtLeast1200⟩
    let navVal : UiNavVal := .ext (.navSettingsDetail cat scrollTarget detailTag)
    let delVal : UiNavVal := .ext (.listDetailStub listVis detailVis)
    let dlgVal : UiNavVal := .i32 (if settingsIsDialog w then 1 else 0)
    let expectedScroll : UiNavVal := match scrollTarget with | some s => .ext (.settingVal s) | none => .null
    let (addr, jh) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance uinavClsDetail
      [ ("nav", navVal),
        ("$$delegate_0", delVal),
        ("isDialog", dlgVal) ])
    (∃ st1, Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_FullscreenSettingsDetail_getNav_prog
        (uinavInitSt [(0, .heapRef addr)] jh) = some (navVal, st1)) ∧
    (∃ st2, Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_FullscreenSettingsDetail_getSettingsCategory_prog
        (uinavInitSt [(0, .heapRef addr)] jh) = some (.ext (.settingsCategory cat), st2)) ∧
    (∃ st3, Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_FullscreenSettingsDetail_getSettingToScrollTo_prog
        (uinavInitSt [(0, .heapRef addr)] jh) = some (expectedScroll, st3)) ∧
    (∃ st4, Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_FullscreenSettingsDetail_onFinishedScrollingToSetting_prog
        (uinavInitSt [(0, .heapRef addr)] jh) = some (.unit, st4) ∧
        st4.heap.finishedScrollTags = [detailTag]) ∧
    (∃ st5, Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_FullscreenSettingsDetail_isDialog_prog
        (uinavInitSt [(0, .heapRef addr)] jh) = some (dlgVal, st5)) ∧
    (∃ st6, Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_FullscreenSettingsDetail_isListVisible_prog
        (uinavInitSt [(0, .heapRef addr)] jh) = some (.i32 (if listVis then 1 else 0), st6)) ∧
    (∃ st7, Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_FullscreenSettingsDetail_isDetailVisible_prog
        (uinavInitSt [(0, .heapRef addr)] jh) = some (.i32 (if detailVis then 1 else 0), st7)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · cases scrollTarget <;> (dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]; jvm_auto_step)
  · apply Exists.intro
    refine ⟨?_, ?_⟩
    · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem composeLifeUiNavigation_fullscreenSettingsDetail_clinit_equiv (dpCmp : Float32 → Float32 → UInt32) :
    ∃ endSt,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 5 ComposeLifeUiNavigation_FullscreenSettingsDetail_clinit_prog
        (uinavInitSt []) =
      some (.unit, endSt) := by
  dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
  jvm_auto_step

/-! ### Group 4: `ComposeLifeUiNavigation$DeserializationInfo` (5 methods) -/

theorem composeLifeUiNavigation_deserializationInfo_init_equiv
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 : Bool)
    (resultId : Nat) :
    let (addr, jh0) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance uinavClsDeser [])
    let w : WindowMetrics := ⟨widthAtLeastMedium, heightAtLeastMedium, widthAtLeast1200⟩
    ∃ endSt,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 40 ComposeLifeUiNavigation_DeserializationInfo_init_prog
        (uinavInitSt
          [ (0, .heapRef addr),
            (1, .ext (.navDeserInfo resultId)),
            (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)) ]
          jh0) =
      some (.unit, endSt) ∧
      uinavGetField? endSt.jvmHeap addr "nav" = some (.ext (.navDeserInfo resultId)) ∧
      uinavGetField? endSt.jvmHeap addr "windowSizeClass" =
        some (.ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)) ∧
      uinavGetField? endSt.jvmHeap addr "isDialog" =
        some (.i32 (if deserInfoIsDialog w then 1 else 0)) := by
  cases widthAtLeastMedium <;> cases heightAtLeastMedium
  all_goals
    dsimp only [Jvm.JvmHeap.alloc]
    apply Exists.intro
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · rfl
    · rfl
    · rfl

theorem composeLifeUiNavigation_deserializationInfo_getters_equiv
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 : Bool)
    (resultId : Nat) :
    let w : WindowMetrics := ⟨widthAtLeastMedium, heightAtLeastMedium, widthAtLeast1200⟩
    let navVal : UiNavVal := .ext (.navDeserInfo resultId)
    let wscVal : UiNavVal := .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)
    let dlgVal : UiNavVal := .i32 (if deserInfoIsDialog w then 1 else 0)
    let (addr, jh) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance uinavClsDeser
      [ ("nav", navVal),
        ("windowSizeClass", wscVal),
        ("isDialog", dlgVal) ])
    (∃ st1, Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_DeserializationInfo_getNav_prog
        (uinavInitSt [(0, .heapRef addr)] jh) = some (navVal, st1)) ∧
    (∃ st2, Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_DeserializationInfo_getWindowSizeClass_prog
        (uinavInitSt [(0, .heapRef addr)] jh) = some (wscVal, st2)) ∧
    (∃ st3, Jvm.runJvmRes (uinavExtHooks dpCmp) 10 ComposeLifeUiNavigation_DeserializationInfo_isDialog_prog
        (uinavInitSt [(0, .heapRef addr)] jh) = some (dlgVal, st3)) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step

theorem composeLifeUiNavigation_deserializationInfo_clinit_equiv (dpCmp : Float32 → Float32 → UInt32) :
    ∃ endSt,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 5 ComposeLifeUiNavigation_DeserializationInfo_clinit_prog
        (uinavInitSt []) =
      some (.unit, endSt) := by
  dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
  jvm_auto_step

/-! ### Group 5A: `ComposeLifeUiNavigationKt` State Delegates & `$1$1`, `$1$4` Helpers (9 methods) -/

theorem composeLifeUiNavigationKt_lambda_0_0_equiv (dpCmp : Float32 → Float32 → UInt32)
    (curId : EntryId) :
    let hp0 : UiNavHeap := { mutStates := [(0, .ext (.uuid curId))], nextStateId := 1 }
    ∃ endSt,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 25
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_0_prog
        (uinavInitSt [(0, .ext (.mutStateCell 0))] {} hp0) =
      some (.ext (.uuid curId), endSt) := by
  dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
  jvm_auto_step

theorem composeLifeUiNavigationKt_lambda_0_1_equiv (dpCmp : Float32 → Float32 → UInt32)
    (oldId newId : EntryId) :
    let hp0 : UiNavHeap := { mutStates := [(0, .ext (.uuid oldId))], nextStateId := 1 }
    ∃ endSt,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 25
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_1_prog
        (uinavInitSt [(0, .ext (.mutStateCell 0)), (1, .ext (.uuid newId))] {} hp0) =
      some (.unit, endSt) ∧
      uinavLookupState? endSt.heap 0 = some (.ext (.uuid newId)) := by
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · rfl

theorem composeLifeUiNavigationKt_access_lambda_0_0_equiv (dpCmp : Float32 → Float32 → UInt32)
    (curId : EntryId) :
    let hp0 : UiNavHeap := { mutStates := [(0, .ext (.uuid curId))], nextStateId := 1 }
    ∃ endSt,
      Jvm.runJvmRes (uinavLeafHooks dpCmp) 15
        ComposeLifeUiNavigationKt_access_toComposeLifeUiNavigation_FVca1V4_lambda_0_0_prog
        (uinavInitSt [(0, .ext (.mutStateCell 0))] {} hp0) =
      some (.ext (.uuid curId), endSt) := by
  dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
  jvm_auto_step

theorem composeLifeUiNavigationKt_1_1_init_equiv (dpCmp : Float32 → Float32 → UInt32) :
    let (addr, jh0) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance uinavClsPropRef [])
    ∃ endSt,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 15
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_1_1_init_prog
        (uinavInitSt [(0, .heapRef addr)] jh0) =
      some (.unit, endSt) ∧
      uinavGetField? endSt.jvmHeap addr "owner" = some (.classRef uinavClsBackstackEntry) ∧
      uinavGetField? endSt.jvmHeap addr "name" = some (.str "previous") ∧
      uinavGetField? endSt.jvmHeap addr "signature" =
        some (.str "getPrevious()Lcom/alexvanyo/composelife/navigation/BackstackEntry;") := by
  dsimp only [Jvm.JvmHeap.alloc]
  apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · rfl
  · rfl
  · rfl

theorem composeLifeUiNavigationKt_1_1_get_equiv (dpCmp : Float32 → Float32 → UInt32)
    (rootId childId : EntryId) :
    let (rootAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance uinavClsBackstackEntry
      [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid rootId))])
    let (childAddr, jh2) := jh1.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navDeserInfo 0)), ("previous", .heapRef rootAddr), ("id", .ext (.uuid childId))])
    (∃ st1,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 15
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_1_1_get_prog
        (uinavInitSt [(0, .ext .prevPropRef), (1, .heapRef rootAddr)] jh2) =
      some (.null, st1)) ∧
    (∃ st2,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 15
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_1_1_get_prog
        (uinavInitSt [(0, .ext .prevPropRef), (1, .heapRef childAddr)] jh2) =
      some (.heapRef rootAddr, st2)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step

theorem composeLifeUiNavigationKt_1_1_clinit_equiv (dpCmp : Float32 → Float32 → UInt32) :
    ∃ endSt,
      Jvm.runJvmRes (uinavLeafHooks dpCmp) 20
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_1_1_clinit_prog
        (uinavInitSt []) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? uinavClsPropRef "INSTANCE" = some (.heapRef 0) ∧
      uinavGetField? endSt.jvmHeap 0 "name" = some (.str "previous") := by
  apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · rfl
  · rfl

theorem composeLifeUiNavigationKt_1_4_init_and_getters_equiv (dpCmp : Float32 → Float32 → UInt32)
    (mapAddr : Nat) (curId : EntryId) :
    let (wrapperAddr, jh0) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance uinavClsBackstackWrapper [])
    let hp0 : UiNavHeap := { mutStates := [(0, .ext (.uuid curId))], nextStateId := 1 }
    ∃ stInit,
      Jvm.runJvmRes (uinavExtHooks dpCmp) 20
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_1_4_init_prog
        (uinavInitSt [(0, .heapRef wrapperAddr), (1, .heapRef mapAddr), (2, .ext (.mutStateCell 0))] jh0 hp0) =
      some (.unit, stInit) ∧
      (∃ stMap,
        Jvm.runJvmRes (uinavExtHooks dpCmp) 10
          ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_1_4_getEntryMap_prog
          (uinavInitSt [(0, .heapRef wrapperAddr)] stInit.jvmHeap stInit.heap) =
        some (.heapRef mapAddr, stMap)) ∧
      (∃ stCur,
        Jvm.runJvmRes (uinavMidHooks dpCmp) 20
          ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_1_4_getCurrentEntryId_prog
          (uinavInitSt [(0, .heapRef wrapperAddr)] stInit.jvmHeap stInit.heap) =
        some (.ext (.uuid curId), stCur)) := by
  dsimp only [Jvm.JvmHeap.alloc]
  apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step

/-! ### Group 5B: `toComposeLifeUiNavigation_FVca1V4$lambda$0$createEntry` (All 4 Branches + Cache + Preconditions) -/

/-- Canonical `Dp.compareTo` oracle realizing `widthAtLeast1200 : Bool`. -/
def uinavDpCmpFor (widthAtLeast1200 : Bool) : Float32 → Float32 → UInt32 :=
  match widthAtLeast1200 with
  | true => fun _ _ => 0
  | false => fun _ _ => 4294967295

theorem uinavWidthAtLeast1200_dpCmpFor (b : Bool) (packed : UInt64) :
    uinavWidthAtLeast1200 (uinavDpCmpFor b) packed = b := by
  cases b <;> rfl

/-- Cache-hit equivalence for `createEntry`: when `nav.id` is already present in `map`,
    `createEntry` immediately returns the cached `BackstackEntry` without mutating `map` or state. -/
theorem composeLifeUiNavigationKt_createEntry_cacheHit_equiv
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium : Bool)
    (windowSizePacked : UInt64) (eid curId : EntryId) :
    let (mapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (setAddr, jh2) := jh1.alloc (.instance "java/util/LinkedHashSet" [])
    let (navAddr, jh3) := jh2.alloc (.instance uinavClsBackstackEntry
      [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid eid))])
    let (cachedAddr, jh4) := jh3.alloc (.instance uinavClsBackstackEntry
      [("value", .ext .uiCellUniverse), ("previous", .null), ("id", .ext (.uuid eid))])
    let hp0 : UiNavHeap :=
      { maps := [(mapAddr, [(eid, .heapRef cachedAddr)])]
        sets := [(setAddr, [])]
        mutStates := [(0, .ext (.uuid curId))]
        nextStateId := 1 }
    ∃ endSt,
      Jvm.runJvmRes (uinavHooks dpCmp 1) 80
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
        (uinavInitSt
          [ (0, .heapRef mapAddr),
            (1, .heapRef setAddr),
            (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
            (3, .i64 windowSizePacked),
            (5, .ext (.mutStateCell 0)),
            (6, .heapRef navAddr) ]
          jh4 hp0) =
      some (.heapRef cachedAddr, endSt) ∧
      endSt.heap = hp0 := by
  dsimp only [Jvm.JvmHeap.alloc]
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step
    simp only [Jvm.setLocal, ↓reduceIte, Nat.reduceEqDiff,
      uinavMapGet?, uinavLookupMap, List.find?, beq_self_eq_true, Option.map_some, Option.getD_some]
    jvm_auto_step
  · rfl

/-- Branch 1 (`CellUniverse`): `createEntry` transforms a root `ComposeLifeNavigation.CellUniverse`
    into a `BackstackEntry(ComposeLifeUiNavigation.CellUniverse, null, id)` stored in `map`,
    matching `projectCurrentUiDest w (.root .cellUniverse eid) = some .cellUniverse`. -/
theorem composeLifeUiNavigationKt_createEntry_cellUniverse_equiv
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 : Bool)
    (windowSizePacked : UInt64) (eid : EntryId) :
    let w : WindowMetrics := ⟨widthAtLeastMedium, heightAtLeastMedium, widthAtLeast1200⟩
    let (mapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (setAddr, jh2) := jh1.alloc (.instance "java/util/LinkedHashSet" [])
    let (navAddr, jh3) := jh2.alloc (.instance uinavClsBackstackEntry
      [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid eid))])
    let hp0 : UiNavHeap :=
      { maps := [(mapAddr, [])]
        sets := [(setAddr, [])]
        mutStates := [(0, .ext (.uuid eid))]
        nextStateId := 1 }
    ∃ uiEntryAddr endSt,
      Jvm.runJvmRes (uinavHooks dpCmp 1) 120
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
        (uinavInitSt
          [ (0, .heapRef mapAddr),
            (1, .heapRef setAddr),
            (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
            (3, .i64 windowSizePacked),
            (5, .ext (.mutStateCell 0)),
            (6, .heapRef navAddr) ]
          jh3 hp0) =
      some (.heapRef uiEntryAddr, endSt) ∧
      uinavGetField? endSt.jvmHeap uiEntryAddr "value" = some (.ext .uiCellUniverse) ∧
      uinavGetField? endSt.jvmHeap uiEntryAddr "previous" = some .null ∧
      uinavGetField? endSt.jvmHeap uiEntryAddr "id" = some (.ext (.uuid eid)) ∧
      uinavMapGet? endSt.heap mapAddr eid = some (.heapRef uiEntryAddr) ∧
      uinavLookupState? endSt.heap 0 = some (.ext (.uuid eid)) ∧
      projectCurrentUiDest w (.root .cellUniverse eid) = some .cellUniverse := by
  dsimp only [Jvm.JvmHeap.alloc]
  apply Exists.intro
  apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [uinavInitSt, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · rfl
  · rfl
  · rfl
  · simp only [uinavMapGet?, uinavLookupMap, Jvm.setLocal, List.find?,
      beq_self_eq_true, Option.map_some, ↓reduceIte]
  · rfl
  · rfl

private def uinavCreateEntryDeserInitSt (widthAtLeastMedium heightAtLeastMedium : Bool)
    (windowSizePacked : UInt64) (resultId : Nat) : UiNavState :=
  let jh4 : Jvm.JvmHeap UiNavExt :=
    { objects := #[
        .instance "java/util/LinkedHashMap" [],
        .instance "java/util/LinkedHashSet" [],
        .instance uinavClsBackstackEntry
          [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))],
        .instance uinavClsBackstackEntry
          [("value", .ext (.navDeserInfo resultId)), ("previous", .heapRef 2), ("id", .ext (.uuid 1))] ] }
  let hp0 : UiNavHeap :=
    { maps := [(0, [])]
      sets := [(1, [])]
      mutStates := [(0, .ext (.uuid 1))]
      nextStateId := 1 }
  uinavInitSt
    [ (0, .heapRef 0),
      (1, .heapRef 1),
      (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
      (3, .i64 windowSizePacked),
      (5, .ext (.mutStateCell 0)),
      (6, .heapRef 3) ]
    jh4 hp0

private def uinavCreateEntryDeserSummary (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium : Bool)
    (windowSizePacked : UInt64) (resultId : Nat) :
    Option (Option UiNavVal × Option UiNavVal × Bool × Bool) :=
  match Jvm.runJvmResFast (uinavHooks dpCmp 2) 180
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog 0
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
      (uinavCreateEntryDeserInitSt widthAtLeastMedium heightAtLeastMedium windowSizePacked resultId) with
  | some (.heapRef uiEntryAddr, endSt) =>
    match uinavGetField? endSt.jvmHeap uiEntryAddr "value",
          uinavGetField? endSt.jvmHeap uiEntryAddr "previous" with
    | some (.heapRef uiValAddr), some (.heapRef prevUiAddr) =>
      let map1Ok : Bool :=
        match uinavMapGet? endSt.heap 0 1 with
        | some (.heapRef a) => a == uiEntryAddr
        | _ => false
      let map0Ok : Bool :=
        match uinavMapGet? endSt.heap 0 0 with
        | some (.heapRef a) => a == prevUiAddr
        | _ => false
      some (
        uinavGetField? endSt.jvmHeap uiValAddr "isDialog",
        uinavGetField? endSt.jvmHeap prevUiAddr "value",
        map1Ok, map0Ok)
    | _, _ => none
  | _ => none

private theorem uinavCreateEntryDeser_bridge
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 : Bool)
    (windowSizePacked : UInt64) (resultId : Nat)
    (hSum : uinavCreateEntryDeserSummary dpCmp widthAtLeastMedium heightAtLeastMedium windowSizePacked resultId =
      let w : WindowMetrics := ⟨widthAtLeastMedium, heightAtLeastMedium, widthAtLeast1200⟩
      some (some (.i32 (if deserInfoIsDialog w then 1 else 0)), some (.ext .uiCellUniverse), true, true)) :
    let w : WindowMetrics := ⟨widthAtLeastMedium, heightAtLeastMedium, widthAtLeast1200⟩
    let (mapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (setAddr, jh2) := jh1.alloc (.instance "java/util/LinkedHashSet" [])
    let (rootAddr, jh3) := jh2.alloc (.instance uinavClsBackstackEntry
      [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))])
    let (deserAddr, jh4) := jh3.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navDeserInfo resultId)), ("previous", .heapRef rootAddr), ("id", .ext (.uuid 1))])
    let hp0 : UiNavHeap :=
      { maps := [(mapAddr, [])]
        sets := [(setAddr, [])]
        mutStates := [(0, .ext (.uuid 1))]
        nextStateId := 1 }
    ∃ uiEntryAddr uiValAddr prevUiAddr endSt,
      Jvm.runJvmRes (uinavHooks dpCmp 2) 180
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
        (uinavInitSt
          [ (0, .heapRef mapAddr),
            (1, .heapRef setAddr),
            (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
            (3, .i64 windowSizePacked),
            (5, .ext (.mutStateCell 0)),
            (6, .heapRef deserAddr) ]
          jh4 hp0) =
      some (.heapRef uiEntryAddr, endSt) ∧
      uinavGetField? endSt.jvmHeap uiEntryAddr "value" = some (.heapRef uiValAddr) ∧
      uinavGetField? endSt.jvmHeap uiEntryAddr "previous" = some (.heapRef prevUiAddr) ∧
      uinavGetField? endSt.jvmHeap uiValAddr "isDialog" =
        some (.i32 (if deserInfoIsDialog w then 1 else 0)) ∧
      uinavGetField? endSt.jvmHeap prevUiAddr "value" = some (.ext .uiCellUniverse) ∧
      uinavMapGet? endSt.heap mapAddr 1 = some (.heapRef uiEntryAddr) ∧
      uinavMapGet? endSt.heap mapAddr 0 = some (.heapRef prevUiAddr) ∧
      projectCurrentUiDest w (.node (.deserializationInfo resultId) (.root .cellUniverse 0) 1) =
        some (.deserializationInfo resultId (deserInfoIsDialog w)) := by
  unfold uinavCreateEntryDeserSummary at hSum
  cases hRun : Jvm.runJvmResFast (uinavHooks dpCmp 2) 180
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog 0
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
      (uinavCreateEntryDeserInitSt widthAtLeastMedium heightAtLeastMedium windowSizePacked resultId) with
  | none => rw [hRun] at hSum; cases hSum
  | some p =>
    rcases p with ⟨v, endSt⟩
    rw [hRun] at hSum
    cases v with
    | heapRef uiEntryAddr =>
      dsimp only at hSum
      cases hVal : uinavGetField? endSt.jvmHeap uiEntryAddr "value" with
      | none => rw [hVal] at hSum; cases hSum
      | some vObj =>
        rw [hVal] at hSum
        cases vObj with
        | heapRef uiValAddr =>
          cases hPrev : uinavGetField? endSt.jvmHeap uiEntryAddr "previous" with
          | none => rw [hPrev] at hSum; cases hSum
          | some pObj =>
            rw [hPrev] at hSum
            cases pObj with
            | heapRef prevUiAddr =>
              dsimp only at hSum
              injection hSum with hTuple
              injection hTuple with hDlg h1
              injection h1 with hPrevVal h2
              injection h2 with hMap1Ok hMap0Ok
              have hMap1 : uinavMapGet? endSt.heap 0 1 = some (.heapRef uiEntryAddr) := by
                cases hM : uinavMapGet? endSt.heap 0 1 with
                | none => rw [hM] at hMap1Ok; cases hMap1Ok
                | some mv =>
                  rw [hM] at hMap1Ok
                  cases mv with
                  | heapRef a =>
                    dsimp only at hMap1Ok
                    have ha : a = uiEntryAddr := beq_iff_eq.mp hMap1Ok
                    subst ha; rfl
                  | _ => cases hMap1Ok
              have hMap0 : uinavMapGet? endSt.heap 0 0 = some (.heapRef prevUiAddr) := by
                cases hM : uinavMapGet? endSt.heap 0 0 with
                | none => rw [hM] at hMap0Ok; cases hMap0Ok
                | some mv =>
                  rw [hM] at hMap0Ok
                  cases mv with
                  | heapRef a =>
                    dsimp only at hMap0Ok
                    have ha : a = prevUiAddr := beq_iff_eq.mp hMap0Ok
                    subst ha; rfl
                  | _ => cases hMap0Ok
              have hRunRes :
                  Jvm.runJvmRes (uinavHooks dpCmp 2) 180
                    ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
                    (uinavCreateEntryDeserInitSt widthAtLeastMedium heightAtLeastMedium windowSizePacked resultId) =
                  some (.heapRef uiEntryAddr, endSt) :=
                Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hRun
              refine ⟨uiEntryAddr, uiValAddr, prevUiAddr, endSt, ?_, hVal, hPrev,
                hDlg, hPrevVal, hMap1, hMap0, rfl⟩
              exact (congrArg (Jvm.runJvmRes (uinavHooks dpCmp 2) 180
                ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog)
                (rfl : _ = uinavCreateEntryDeserInitSt widthAtLeastMedium heightAtLeastMedium
                  windowSizePacked resultId)).trans hRunRes
            | _ => cases hSum
        | _ => cases hSum
    | _ => cases hSum

/-- Branch 4 (`DeserializationInfo`): `createEntry` transforms a `DeserializationInfo` entry over a
    `CellUniverse` root, computing `isDialog = deserInfoIsDialog w` and recursively transforming
    its `previous` pointer, matching `projectCurrentUiDest w`. -/
theorem composeLifeUiNavigationKt_createEntry_deserializationInfo_equiv
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 : Bool)
    (windowSizePacked : UInt64) (resultId : Nat) :
    let w : WindowMetrics := ⟨widthAtLeastMedium, heightAtLeastMedium, widthAtLeast1200⟩
    let (mapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (setAddr, jh2) := jh1.alloc (.instance "java/util/LinkedHashSet" [])
    let (rootAddr, jh3) := jh2.alloc (.instance uinavClsBackstackEntry
      [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))])
    let (deserAddr, jh4) := jh3.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navDeserInfo resultId)), ("previous", .heapRef rootAddr), ("id", .ext (.uuid 1))])
    let hp0 : UiNavHeap :=
      { maps := [(mapAddr, [])]
        sets := [(setAddr, [])]
        mutStates := [(0, .ext (.uuid 1))]
        nextStateId := 1 }
    ∃ uiEntryAddr uiValAddr prevUiAddr endSt,
      Jvm.runJvmRes (uinavHooks dpCmp 2) 180
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
        (uinavInitSt
          [ (0, .heapRef mapAddr),
            (1, .heapRef setAddr),
            (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
            (3, .i64 windowSizePacked),
            (5, .ext (.mutStateCell 0)),
            (6, .heapRef deserAddr) ]
          jh4 hp0) =
      some (.heapRef uiEntryAddr, endSt) ∧
      uinavGetField? endSt.jvmHeap uiEntryAddr "value" = some (.heapRef uiValAddr) ∧
      uinavGetField? endSt.jvmHeap uiEntryAddr "previous" = some (.heapRef prevUiAddr) ∧
      uinavGetField? endSt.jvmHeap uiValAddr "isDialog" =
        some (.i32 (if deserInfoIsDialog w then 1 else 0)) ∧
      uinavGetField? endSt.jvmHeap prevUiAddr "value" = some (.ext .uiCellUniverse) ∧
      uinavMapGet? endSt.heap mapAddr 1 = some (.heapRef uiEntryAddr) ∧
      uinavMapGet? endSt.heap mapAddr 0 = some (.heapRef prevUiAddr) ∧
      projectCurrentUiDest w (.node (.deserializationInfo resultId) (.root .cellUniverse 0) 1) =
        some (.deserializationInfo resultId (deserInfoIsDialog w)) :=
  uinavCreateEntryDeser_bridge dpCmp widthAtLeastMedium heightAtLeastMedium widthAtLeast1200
    windowSizePacked resultId rfl

private def uinavCreateEntryListInitSt (widthAtLeastMedium isDetailPresent : Bool)
    (cat : SettingsCategoryModel) (windowSizePacked : UInt64) : UiNavState :=
  let jh4 : Jvm.JvmHeap UiNavExt :=
    { objects := #[
        .instance "java/util/LinkedHashMap" [],
        .instance "java/util/LinkedHashSet" [],
        .instance uinavClsBackstackEntry
          [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))],
        .instance uinavClsBackstackEntry
          [("value", .ext (.navSettingsList cat 2)), ("previous", .heapRef 2), ("id", .ext (.uuid 1))] ] }
  let hp0 : UiNavHeap :=
    { maps := [(0, [])]
      sets := [(1, if isDetailPresent then [1] else [])]
      mutStates := [(0, .ext (.uuid 1))]
      nextStateId := 1 }
  uinavInitSt
    [ (0, .heapRef 0),
      (1, .heapRef 1),
      (2, .ext (.windowSizeClass widthAtLeastMedium true)),
      (3, .i64 windowSizePacked),
      (5, .ext (.mutStateCell 0)),
      (6, .heapRef 3) ]
    jh4 hp0

private def uinavCreateEntryListSummary (widthAtLeastMedium isDetailPresent : Bool)
    (cat : SettingsCategoryModel) (windowSizePacked : UInt64) :
    Option (Option UiNavVal × Option UiNavVal × Option UiNavVal ×
      Bool × Option (Bool × Bool) × Option UiNavVal) :=
  match Jvm.runJvmResFast (uinavHooks (uinavDpCmpFor widthAtLeastMedium) 2) 240
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog 0
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
      (uinavCreateEntryListInitSt widthAtLeastMedium isDetailPresent cat windowSizePacked) with
  | some (.heapRef uiListEntryAddr, endSt) =>
    match uinavGetField? endSt.jvmHeap uiListEntryAddr "value" with
    | some (.heapRef uiListValAddr) =>
      let mapHit : Bool :=
        match uinavMapGet? endSt.heap 0 1 with
        | some (.heapRef a) => a == uiListEntryAddr
        | _ => false
      let isDet := uinavGetField? endSt.jvmHeap uiListValAddr "isDetailVisible"
      let isList := uinavGetField? endSt.jvmHeap uiListValAddr "isListVisible"
      let isDlg := uinavGetField? endSt.jvmHeap uiListValAddr "isDialog"
      let st0 := uinavLookupState? endSt.heap 0
      match uinavMapGet? endSt.heap 0 2 with
      | none => some (isDet, isList, isDlg, mapHit, none, st0)
      | some (.heapRef tdEntryAddr) =>
        match uinavGetField? endSt.jvmHeap tdEntryAddr "value" with
        | some (.heapRef tdValAddr) =>
          let prevOk : Bool :=
            match uinavGetField? endSt.jvmHeap tdEntryAddr "previous" with
            | some (.heapRef a) => a == uiListEntryAddr
            | _ => false
          let delOk : Bool :=
            match uinavGetField? endSt.jvmHeap tdValAddr "$$delegate_0" with
            | some (.heapRef a) => a == uiListValAddr
            | _ => false
          some (isDet, isList, isDlg, mapHit, some (prevOk, delOk), st0)
        | _ => none
      | _ => none
    | _ => none
  | _ => none

private theorem uinavCreateEntryList_bridge
    (widthAtLeastMedium isDetailPresent : Bool)
    (cat : SettingsCategoryModel) (windowSizePacked : UInt64)
    (hSum : uinavCreateEntryListSummary widthAtLeastMedium isDetailPresent cat windowSizePacked =
      let w : WindowMetrics := ⟨widthAtLeastMedium, true, widthAtLeastMedium⟩
      some (
        some (.i32 (if settingsIsDetailVisible w isDetailPresent then 1 else 0)),
        some (.i32 (if settingsIsListVisible w isDetailPresent then 1 else 0)),
        some (.i32 (if settingsIsDialog w then 1 else 0)),
        true,
        if !isDetailPresent && widthAtLeastMedium then some (true, true) else none,
        some (.ext (.uuid (if !isDetailPresent && widthAtLeastMedium then 2 else 1))))) :
    let w : WindowMetrics := ⟨widthAtLeastMedium, true, widthAtLeastMedium⟩
    let listId : EntryId := 1
    let tdId : EntryId := 2
    let (mapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (setAddr, jh2) := jh1.alloc (.instance "java/util/LinkedHashSet" [])
    let (rootAddr, jh3) := jh2.alloc (.instance uinavClsBackstackEntry
      [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))])
    let (listAddr, jh4) := jh3.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navSettingsList cat tdId)), ("previous", .heapRef rootAddr), ("id", .ext (.uuid listId))])
    let hp0 : UiNavHeap :=
      { maps := [(mapAddr, [])]
        sets := [(setAddr, if isDetailPresent then [listId] else [])]
        mutStates := [(0, .ext (.uuid listId))]
        nextStateId := 1 }
    ∃ uiListEntryAddr uiListValAddr endSt,
      Jvm.runJvmRes (uinavHooks (uinavDpCmpFor widthAtLeastMedium) 2) 240
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
        (uinavInitSt
          [ (0, .heapRef mapAddr),
            (1, .heapRef setAddr),
            (2, .ext (.windowSizeClass widthAtLeastMedium true)),
            (3, .i64 windowSizePacked),
            (5, .ext (.mutStateCell 0)),
            (6, .heapRef listAddr) ]
          jh4 hp0) =
      some (.heapRef uiListEntryAddr, endSt) ∧
      uinavGetField? endSt.jvmHeap uiListEntryAddr "value" = some (.heapRef uiListValAddr) ∧
      uinavGetField? endSt.jvmHeap uiListValAddr "isDetailVisible" =
        some (.i32 (if settingsIsDetailVisible w isDetailPresent then 1 else 0)) ∧
      uinavGetField? endSt.jvmHeap uiListValAddr "isListVisible" =
        some (.i32 (if settingsIsListVisible w isDetailPresent then 1 else 0)) ∧
      uinavGetField? endSt.jvmHeap uiListValAddr "isDialog" =
        some (.i32 (if settingsIsDialog w then 1 else 0)) ∧
      uinavMapGet? endSt.heap mapAddr listId = some (.heapRef uiListEntryAddr) ∧
      (if !isDetailPresent && widthAtLeastMedium then
          (∃ tdEntryAddr tdValAddr,
            uinavMapGet? endSt.heap mapAddr tdId = some (.heapRef tdEntryAddr) ∧
            uinavGetField? endSt.jvmHeap tdEntryAddr "previous" = some (.heapRef uiListEntryAddr) ∧
            uinavGetField? endSt.jvmHeap tdEntryAddr "value" = some (.heapRef tdValAddr) ∧
            uinavGetField? endSt.jvmHeap tdValAddr "$$delegate_0" = some (.heapRef uiListValAddr)) ∧
          uinavLookupState? endSt.heap 0 = some (.ext (.uuid tdId))
        else
          uinavMapGet? endSt.heap mapAddr tdId = none ∧
          uinavLookupState? endSt.heap 0 = some (.ext (.uuid listId))) := by
  unfold uinavCreateEntryListSummary at hSum
  cases hRun : Jvm.runJvmResFast (uinavHooks (uinavDpCmpFor widthAtLeastMedium) 2) 240
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog 0
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
      (uinavCreateEntryListInitSt widthAtLeastMedium isDetailPresent cat windowSizePacked) with
  | none => rw [hRun] at hSum; cases hSum
  | some p =>
    rcases p with ⟨v, endSt⟩
    rw [hRun] at hSum
    cases v with
    | heapRef uiListEntryAddr =>
      dsimp only at hSum
      cases hVal : uinavGetField? endSt.jvmHeap uiListEntryAddr "value" with
      | none => rw [hVal] at hSum; cases hSum
      | some vObj =>
        rw [hVal] at hSum
        cases vObj with
        | heapRef uiListValAddr =>
          dsimp only at hSum
          have hRunRes :
              Jvm.runJvmRes (uinavHooks (uinavDpCmpFor widthAtLeastMedium) 2) 240
                ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
                (uinavCreateEntryListInitSt widthAtLeastMedium isDetailPresent cat windowSizePacked) =
              some (.heapRef uiListEntryAddr, endSt) :=
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hRun
          cases hTdM : uinavMapGet? endSt.heap 0 2 with
          | none =>
            rw [hTdM] at hSum
            injection hSum with hTuple
            injection hTuple with hDetVis h1
            injection h1 with hListVis h2
            injection h2 with hDlg h3
            injection h3 with hMapHit h4
            injection h4 with hTd hState
            have hMapEntry : uinavMapGet? endSt.heap 0 1 = some (.heapRef uiListEntryAddr) := by
              cases hM : uinavMapGet? endSt.heap 0 1 with
              | none => rw [hM] at hMapHit; cases hMapHit
              | some mv =>
                rw [hM] at hMapHit
                cases mv with
                | heapRef a =>
                  dsimp only at hMapHit
                  have ha : a = uiListEntryAddr := beq_iff_eq.mp hMapHit
                  subst ha; rfl
                | _ => cases hMapHit
            refine ⟨uiListEntryAddr, uiListValAddr, endSt, ?_,
              hVal, hDetVis, hListVis, hDlg, hMapEntry, ?_⟩
            · exact (congrArg (Jvm.runJvmRes (uinavHooks (uinavDpCmpFor widthAtLeastMedium) 2) 240
                ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog)
                (rfl : _ = uinavCreateEntryListInitSt widthAtLeastMedium isDetailPresent cat
                  windowSizePacked)).trans hRunRes
            cases widthAtLeastMedium <;> cases isDetailPresent
            all_goals
              dsimp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
                Bool.true_and, Bool.false_and, ↓reduceIte] at hTd hState ⊢
            · exact ⟨hTdM, hState⟩
            · exact ⟨hTdM, hState⟩
            · cases hTd
            · exact ⟨hTdM, hState⟩
          | some tv =>
            rw [hTdM] at hSum
            cases tv with
            | heapRef tdEntryAddr =>
              dsimp only at hSum
              cases hTdVal : uinavGetField? endSt.jvmHeap tdEntryAddr "value" with
              | none => rw [hTdVal] at hSum; cases hSum
              | some tv2 =>
                rw [hTdVal] at hSum
                cases tv2 with
                | heapRef tdValAddr =>
                  dsimp only at hSum
                  injection hSum with hTuple
                  injection hTuple with hDetVis h1
                  injection h1 with hListVis h2
                  injection h2 with hDlg h3
                  injection h3 with hMapHit h4
                  injection h4 with hTd hState
                  have hMapEntry : uinavMapGet? endSt.heap 0 1 = some (.heapRef uiListEntryAddr) := by
                    cases hM : uinavMapGet? endSt.heap 0 1 with
                    | none => rw [hM] at hMapHit; cases hMapHit
                    | some mv =>
                      rw [hM] at hMapHit
                      cases mv with
                      | heapRef a =>
                        dsimp only at hMapHit
                        have ha : a = uiListEntryAddr := beq_iff_eq.mp hMapHit
                        subst ha; rfl
                      | _ => cases hMapHit
                  refine ⟨uiListEntryAddr, uiListValAddr, endSt, ?_,
                    hVal, hDetVis, hListVis, hDlg, hMapEntry, ?_⟩
                  · exact (congrArg (Jvm.runJvmRes (uinavHooks (uinavDpCmpFor widthAtLeastMedium) 2) 240
                      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog)
                      (rfl : _ = uinavCreateEntryListInitSt widthAtLeastMedium isDetailPresent cat
                        windowSizePacked)).trans hRunRes
                  cases widthAtLeastMedium <;> cases isDetailPresent
                  all_goals
                    dsimp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
                      Bool.true_and, Bool.false_and, ↓reduceIte] at hTd hState ⊢
                  · cases hTd
                  · cases hTd
                  · injection hTd with hPair
                    injection hPair with hPrevOk hDelOk
                    have hPrev : uinavGetField? endSt.jvmHeap tdEntryAddr "previous" =
                        some (.heapRef uiListEntryAddr) := by
                      cases hP : uinavGetField? endSt.jvmHeap tdEntryAddr "previous" with
                      | none => rw [hP] at hPrevOk; cases hPrevOk
                      | some pv =>
                        rw [hP] at hPrevOk
                        cases pv with
                        | heapRef a =>
                          dsimp only at hPrevOk
                          have ha : a = uiListEntryAddr := beq_iff_eq.mp hPrevOk
                          subst ha; rfl
                        | _ => cases hPrevOk
                    have hDel : uinavGetField? endSt.jvmHeap tdValAddr "$$delegate_0" =
                        some (.heapRef uiListValAddr) := by
                      cases hD : uinavGetField? endSt.jvmHeap tdValAddr "$$delegate_0" with
                      | none => rw [hD] at hDelOk; cases hDelOk
                      | some dv =>
                        rw [hD] at hDelOk
                        cases dv with
                        | heapRef a =>
                          dsimp only at hDelOk
                          have ha : a = uiListValAddr := beq_iff_eq.mp hDelOk
                          subst ha; rfl
                        | _ => cases hDelOk
                    exact ⟨⟨tdEntryAddr, tdValAddr, hTdM, hPrev, hTdVal, hDel⟩, hState⟩
                  · cases hTd
                | _ => cases hSum
            | _ => cases hSum
        | _ => cases hSum
    | _ => cases hSum

private theorem uinavCreateEntryList_ff (cat : SettingsCategoryModel) (windowSizePacked : UInt64) :
    uinavCreateEntryListSummary false false cat windowSizePacked =
      let w : WindowMetrics := ⟨false, true, false⟩
      some (some (.i32 (if settingsIsDetailVisible w false then 1 else 0)),
        some (.i32 (if settingsIsListVisible w false then 1 else 0)),
        some (.i32 (if settingsIsDialog w then 1 else 0)),
        true, none, some (.ext (.uuid 1))) := rfl

private theorem uinavCreateEntryList_ft (cat : SettingsCategoryModel) (windowSizePacked : UInt64) :
    uinavCreateEntryListSummary false true cat windowSizePacked =
      let w : WindowMetrics := ⟨false, true, false⟩
      some (some (.i32 (if settingsIsDetailVisible w true then 1 else 0)),
        some (.i32 (if settingsIsListVisible w true then 1 else 0)),
        some (.i32 (if settingsIsDialog w then 1 else 0)),
        true, none, some (.ext (.uuid 1))) := rfl

private theorem uinavCreateEntryList_tf (cat : SettingsCategoryModel) (windowSizePacked : UInt64) :
    uinavCreateEntryListSummary true false cat windowSizePacked =
      let w : WindowMetrics := ⟨true, true, true⟩
      some (some (.i32 (if settingsIsDetailVisible w false then 1 else 0)),
        some (.i32 (if settingsIsListVisible w false then 1 else 0)),
        some (.i32 (if settingsIsDialog w then 1 else 0)),
        true, some (true, true), some (.ext (.uuid 2))) := rfl

private theorem uinavCreateEntryList_tt (cat : SettingsCategoryModel) (windowSizePacked : UInt64) :
    uinavCreateEntryListSummary true true cat windowSizePacked =
      let w : WindowMetrics := ⟨true, true, true⟩
      some (some (.i32 (if settingsIsDetailVisible w true then 1 else 0)),
        some (.i32 (if settingsIsListVisible w true then 1 else 0)),
        some (.i32 (if settingsIsDialog w then 1 else 0)),
        true, none, some (.ext (.uuid 1))) := rfl

/-- Branch 3 (`FullscreenSettingsList`) for all 4 combinations of
    `(widthAtLeastMedium, isDetailPresent : Bool)`:
    - Always constructs `FullscreenSettingsList` whose `isDetailVisible`, `isListVisible`, `isDialog`
      match `settingsIsDetailVisible`, `settingsIsListVisible`, `settingsIsDialog`.
    - When `!isDetailPresent && widthAtLeastMedium`: synthesizes transient `FullscreenSettingsDetail`
      at `tdId` in `map` with `previous = newEntry`, delegating `ListDetailInfo` to `newEntryValue`,
      and updates `transformedCurrentEntryId` to `tdId`!
    - Otherwise (`isDetailPresent = true` or `widthAtLeastMedium = false`): does NOT synthesize a
      transient detail entry at `tdId` and preserves `transformedCurrentEntryId`! -/
theorem composeLifeUiNavigationKt_createEntry_fullscreenSettingsList_equiv
    (widthAtLeastMedium isDetailPresent : Bool)
    (cat : SettingsCategoryModel) (windowSizePacked : UInt64) :
    let w : WindowMetrics := ⟨widthAtLeastMedium, true, widthAtLeastMedium⟩
    let listId : EntryId := 1
    let tdId : EntryId := 2
    let (mapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (setAddr, jh2) := jh1.alloc (.instance "java/util/LinkedHashSet" [])
    let (rootAddr, jh3) := jh2.alloc (.instance uinavClsBackstackEntry
      [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))])
    let (listAddr, jh4) := jh3.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navSettingsList cat tdId)), ("previous", .heapRef rootAddr), ("id", .ext (.uuid listId))])
    let hp0 : UiNavHeap :=
      { maps := [(mapAddr, [])]
        sets := [(setAddr, if isDetailPresent then [listId] else [])]
        mutStates := [(0, .ext (.uuid listId))]
        nextStateId := 1 }
    ∃ uiListEntryAddr uiListValAddr endSt,
      Jvm.runJvmRes (uinavHooks (uinavDpCmpFor widthAtLeastMedium) 2) 240
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
        (uinavInitSt
          [ (0, .heapRef mapAddr),
            (1, .heapRef setAddr),
            (2, .ext (.windowSizeClass widthAtLeastMedium true)),
            (3, .i64 windowSizePacked),
            (5, .ext (.mutStateCell 0)),
            (6, .heapRef listAddr) ]
          jh4 hp0) =
      some (.heapRef uiListEntryAddr, endSt) ∧
      uinavGetField? endSt.jvmHeap uiListEntryAddr "value" = some (.heapRef uiListValAddr) ∧
      uinavGetField? endSt.jvmHeap uiListValAddr "isDetailVisible" =
        some (.i32 (if settingsIsDetailVisible w isDetailPresent then 1 else 0)) ∧
      uinavGetField? endSt.jvmHeap uiListValAddr "isListVisible" =
        some (.i32 (if settingsIsListVisible w isDetailPresent then 1 else 0)) ∧
      uinavGetField? endSt.jvmHeap uiListValAddr "isDialog" =
        some (.i32 (if settingsIsDialog w then 1 else 0)) ∧
      uinavMapGet? endSt.heap mapAddr listId = some (.heapRef uiListEntryAddr) ∧
      (if !isDetailPresent && widthAtLeastMedium then
          (∃ tdEntryAddr tdValAddr,
            uinavMapGet? endSt.heap mapAddr tdId = some (.heapRef tdEntryAddr) ∧
            uinavGetField? endSt.jvmHeap tdEntryAddr "previous" = some (.heapRef uiListEntryAddr) ∧
            uinavGetField? endSt.jvmHeap tdEntryAddr "value" = some (.heapRef tdValAddr) ∧
            uinavGetField? endSt.jvmHeap tdValAddr "$$delegate_0" = some (.heapRef uiListValAddr)) ∧
          uinavLookupState? endSt.heap 0 = some (.ext (.uuid tdId))
        else
          uinavMapGet? endSt.heap mapAddr tdId = none ∧
          uinavLookupState? endSt.heap 0 = some (.ext (.uuid listId))) := by
  cases widthAtLeastMedium <;> cases isDetailPresent
  · exact uinavCreateEntryList_bridge false false cat windowSizePacked
      (uinavCreateEntryList_ff cat windowSizePacked)
  · exact uinavCreateEntryList_bridge false true cat windowSizePacked
      (uinavCreateEntryList_ft cat windowSizePacked)
  · exact uinavCreateEntryList_bridge true false cat windowSizePacked
      (uinavCreateEntryList_tf cat windowSizePacked)
  · exact uinavCreateEntryList_bridge true true cat windowSizePacked
      (uinavCreateEntryList_tt cat windowSizePacked)

private def uinavCreateEntryDetailInitSt (widthAtLeastMedium : Bool)
    (cat : SettingsCategoryModel) (scrollTarget : Option SettingModel) (windowSizePacked : UInt64) :
    UiNavState :=
  let jh5 : Jvm.JvmHeap UiNavExt :=
    { objects := #[
        .instance "java/util/LinkedHashMap" [],
        .instance "java/util/LinkedHashSet" [],
        .instance uinavClsBackstackEntry
          [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))],
        .instance uinavClsBackstackEntry
          [("value", .ext (.navSettingsList cat 2)), ("previous", .heapRef 2), ("id", .ext (.uuid 1))],
        .instance uinavClsBackstackEntry
          [("value", .ext (.navSettingsDetail cat scrollTarget 3)), ("previous", .heapRef 3),
           ("id", .ext (.uuid 3))] ] }
  let hp0 : UiNavHeap :=
    { maps := [(0, [])]
      sets := [(1, [])]
      mutStates := [(0, .ext (.uuid 3))]
      nextStateId := 1 }
  uinavInitSt
    [ (0, .heapRef 0),
      (1, .heapRef 1),
      (2, .ext (.windowSizeClass widthAtLeastMedium true)),
      (3, .i64 windowSizePacked),
      (5, .ext (.mutStateCell 0)),
      (6, .heapRef 4) ]
    jh5 hp0

private def uinavCreateEntryDetailSummary (widthAtLeastMedium : Bool)
    (cat : SettingsCategoryModel) (scrollTarget : Option SettingModel) (windowSizePacked : UInt64) :
    Option (Option UiNavVal × Option UiNavVal × Option UiNavVal × Bool × Option UiNavVal) :=
  match Jvm.runJvmResFast (uinavHooks (uinavDpCmpFor widthAtLeastMedium) 3) 260
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog 0
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
      (uinavCreateEntryDetailInitSt widthAtLeastMedium cat scrollTarget windowSizePacked) with
  | some (.heapRef uiDetailEntryAddr, endSt) =>
    match uinavGetField? endSt.jvmHeap uiDetailEntryAddr "value",
          uinavGetField? endSt.jvmHeap uiDetailEntryAddr "previous" with
    | some (.heapRef uiDetailValAddr), some (.heapRef _) =>
      match uinavGetField? endSt.jvmHeap uiDetailValAddr "$$delegate_0" with
      | some (.heapRef uiListValAddr) =>
        some (
          uinavGetField? endSt.jvmHeap uiDetailValAddr "isDialog",
          uinavGetField? endSt.jvmHeap uiListValAddr "isListVisible",
          uinavGetField? endSt.jvmHeap uiListValAddr "isDetailVisible",
          (uinavMapGet? endSt.heap 0 2).isNone,
          uinavLookupState? endSt.heap 0)
      | _ => none
    | _, _ => none
  | _ => none

private theorem uinavCreateEntryDetail_bridge
    (widthAtLeastMedium : Bool)
    (cat : SettingsCategoryModel) (scrollTarget : Option SettingModel) (windowSizePacked : UInt64)
    (hSum : uinavCreateEntryDetailSummary widthAtLeastMedium cat scrollTarget windowSizePacked =
      let w : WindowMetrics := ⟨widthAtLeastMedium, true, widthAtLeastMedium⟩
      some (
        some (.i32 (if settingsIsDialog w then 1 else 0)),
        some (.i32 (if settingsIsListVisible w true then 1 else 0)),
        some (.i32 (if settingsIsDetailVisible w true then 1 else 0)),
        true,
        some (.ext (.uuid 3)))) :
    let w : WindowMetrics := ⟨widthAtLeastMedium, true, widthAtLeastMedium⟩
    let listId : EntryId := 1
    let tdId : EntryId := 2
    let detailId : EntryId := 3
    let (mapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (setAddr, jh2) := jh1.alloc (.instance "java/util/LinkedHashSet" [])
    let (rootAddr, jh3) := jh2.alloc (.instance uinavClsBackstackEntry
      [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))])
    let (listAddr, jh4) := jh3.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navSettingsList cat tdId)), ("previous", .heapRef rootAddr), ("id", .ext (.uuid listId))])
    let (detailAddr, jh5) := jh4.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navSettingsDetail cat scrollTarget detailId)), ("previous", .heapRef listAddr),
       ("id", .ext (.uuid detailId))])
    let hp0 : UiNavHeap :=
      { maps := [(mapAddr, [])]
        sets := [(setAddr, [])]
        mutStates := [(0, .ext (.uuid detailId))]
        nextStateId := 1 }
    ∃ uiDetailEntryAddr uiDetailValAddr uiListEntryAddr uiListValAddr endSt,
      Jvm.runJvmRes (uinavHooks (uinavDpCmpFor widthAtLeastMedium) 3) 260
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
        (uinavInitSt
          [ (0, .heapRef mapAddr),
            (1, .heapRef setAddr),
            (2, .ext (.windowSizeClass widthAtLeastMedium true)),
            (3, .i64 windowSizePacked),
            (5, .ext (.mutStateCell 0)),
            (6, .heapRef detailAddr) ]
          jh5 hp0) =
      some (.heapRef uiDetailEntryAddr, endSt) ∧
      uinavGetField? endSt.jvmHeap uiDetailEntryAddr "value" = some (.heapRef uiDetailValAddr) ∧
      uinavGetField? endSt.jvmHeap uiDetailEntryAddr "previous" = some (.heapRef uiListEntryAddr) ∧
      uinavGetField? endSt.jvmHeap uiDetailValAddr "$$delegate_0" = some (.heapRef uiListValAddr) ∧
      uinavGetField? endSt.jvmHeap uiDetailValAddr "isDialog" =
        some (.i32 (if settingsIsDialog w then 1 else 0)) ∧
      uinavGetField? endSt.jvmHeap uiListValAddr "isListVisible" =
        some (.i32 (if settingsIsListVisible w true then 1 else 0)) ∧
      uinavGetField? endSt.jvmHeap uiListValAddr "isDetailVisible" =
        some (.i32 (if settingsIsDetailVisible w true then 1 else 0)) ∧
      uinavMapGet? endSt.heap mapAddr tdId = none ∧
      uinavLookupState? endSt.heap 0 = some (.ext (.uuid detailId)) ∧
      projectCurrentUiDest w
        (.node (.fullscreenSettingsDetail cat scrollTarget)
          (.node (.fullscreenSettingsList cat tdId) (.root .cellUniverse 0) listId) detailId) =
        some (.fullscreenSettingsDetail cat scrollTarget
          (settingsIsListVisible w true) (settingsIsDetailVisible w true) (settingsIsDialog w)) := by
  unfold uinavCreateEntryDetailSummary at hSum
  cases hRun : Jvm.runJvmResFast (uinavHooks (uinavDpCmpFor widthAtLeastMedium) 3) 260
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog 0
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
      (uinavCreateEntryDetailInitSt widthAtLeastMedium cat scrollTarget windowSizePacked) with
  | none => rw [hRun] at hSum; cases hSum
  | some p =>
    rcases p with ⟨v, endSt⟩
    rw [hRun] at hSum
    cases v with
    | heapRef uiDetailEntryAddr =>
      dsimp only at hSum
      cases hVal : uinavGetField? endSt.jvmHeap uiDetailEntryAddr "value" with
      | none => rw [hVal] at hSum; cases hSum
      | some vObj =>
        rw [hVal] at hSum
        cases vObj with
        | heapRef uiDetailValAddr =>
          cases hPrev : uinavGetField? endSt.jvmHeap uiDetailEntryAddr "previous" with
          | none => rw [hPrev] at hSum; cases hSum
          | some pObj =>
            rw [hPrev] at hSum
            cases pObj with
            | heapRef uiListEntryAddr =>
              dsimp only at hSum
              cases hDel : uinavGetField? endSt.jvmHeap uiDetailValAddr "$$delegate_0" with
              | none => rw [hDel] at hSum; cases hSum
              | some dObj =>
                rw [hDel] at hSum
                cases dObj with
                | heapRef uiListValAddr =>
                  dsimp only at hSum
                  injection hSum with hTuple
                  injection hTuple with hDlg h1
                  injection h1 with hListVis h2
                  injection h2 with hDetVis h3
                  injection h3 with hTdNone hState
                  have hRunRes :
                      Jvm.runJvmRes (uinavHooks (uinavDpCmpFor widthAtLeastMedium) 3) 260
                        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
                        (uinavCreateEntryDetailInitSt widthAtLeastMedium cat scrollTarget windowSizePacked) =
                      some (.heapRef uiDetailEntryAddr, endSt) :=
                    Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hRun
                  refine ⟨uiDetailEntryAddr, uiDetailValAddr, uiListEntryAddr, uiListValAddr, endSt,
                    ?_, hVal, hPrev, hDel, hDlg, hListVis, hDetVis,
                    Option.isNone_iff_eq_none.mp hTdNone, hState, rfl⟩
                  exact (congrArg (Jvm.runJvmRes (uinavHooks (uinavDpCmpFor widthAtLeastMedium) 3) 260
                    ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog)
                    (rfl : _ = uinavCreateEntryDetailInitSt widthAtLeastMedium cat scrollTarget
                      windowSizePacked)).trans hRunRes
                | _ => cases hSum
            | _ => cases hSum
        | _ => cases hSum
    | _ => cases hSum

private theorem uinavCreateEntryDetail_f
    (cat : SettingsCategoryModel) (scrollTarget : Option SettingModel) (windowSizePacked : UInt64) :
    uinavCreateEntryDetailSummary false cat scrollTarget windowSizePacked =
      let w : WindowMetrics := ⟨false, true, false⟩
      some (some (.i32 (if settingsIsDialog w then 1 else 0)),
        some (.i32 (if settingsIsListVisible w true then 1 else 0)),
        some (.i32 (if settingsIsDetailVisible w true then 1 else 0)),
        true, some (.ext (.uuid 3))) := rfl

private theorem uinavCreateEntryDetail_t
    (cat : SettingsCategoryModel) (scrollTarget : Option SettingModel) (windowSizePacked : UInt64) :
    uinavCreateEntryDetailSummary true cat scrollTarget windowSizePacked =
      let w : WindowMetrics := ⟨true, true, true⟩
      some (some (.i32 (if settingsIsDialog w then 1 else 0)),
        some (.i32 (if settingsIsListVisible w true then 1 else 0)),
        some (.i32 (if settingsIsDetailVisible w true then 1 else 0)),
        true, some (.ext (.uuid 3))) := rfl

/-- Branch 2 (`FullscreenSettingsDetail`) with valid `FullscreenSettingsList` predecessor
    on both narrow (`widthAtLeastMedium = false`) and wide (`widthAtLeastMedium = true`) screens:
    adds `listId` to `listsPairedWithDetails`, recursively creates the list entry with
    `isDetailPresent = true` (suppressing transient detail synthesis), constructs
    `FullscreenSettingsDetail` delegating `ListDetailInfo` to that list entry, and matches
    `projectCurrentUiDest w`. -/
theorem composeLifeUiNavigationKt_createEntry_fullscreenSettingsDetail_valid_equiv
    (widthAtLeastMedium : Bool)
    (cat : SettingsCategoryModel) (scrollTarget : Option SettingModel) (windowSizePacked : UInt64) :
    let w : WindowMetrics := ⟨widthAtLeastMedium, true, widthAtLeastMedium⟩
    let listId : EntryId := 1
    let tdId : EntryId := 2
    let detailId : EntryId := 3
    let (mapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (setAddr, jh2) := jh1.alloc (.instance "java/util/LinkedHashSet" [])
    let (rootAddr, jh3) := jh2.alloc (.instance uinavClsBackstackEntry
      [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))])
    let (listAddr, jh4) := jh3.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navSettingsList cat tdId)), ("previous", .heapRef rootAddr), ("id", .ext (.uuid listId))])
    let (detailAddr, jh5) := jh4.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navSettingsDetail cat scrollTarget detailId)), ("previous", .heapRef listAddr),
       ("id", .ext (.uuid detailId))])
    let hp0 : UiNavHeap :=
      { maps := [(mapAddr, [])]
        sets := [(setAddr, [])]
        mutStates := [(0, .ext (.uuid detailId))]
        nextStateId := 1 }
    ∃ uiDetailEntryAddr uiDetailValAddr uiListEntryAddr uiListValAddr endSt,
      Jvm.runJvmRes (uinavHooks (uinavDpCmpFor widthAtLeastMedium) 3) 260
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
        (uinavInitSt
          [ (0, .heapRef mapAddr),
            (1, .heapRef setAddr),
            (2, .ext (.windowSizeClass widthAtLeastMedium true)),
            (3, .i64 windowSizePacked),
            (5, .ext (.mutStateCell 0)),
            (6, .heapRef detailAddr) ]
          jh5 hp0) =
      some (.heapRef uiDetailEntryAddr, endSt) ∧
      uinavGetField? endSt.jvmHeap uiDetailEntryAddr "value" = some (.heapRef uiDetailValAddr) ∧
      uinavGetField? endSt.jvmHeap uiDetailEntryAddr "previous" = some (.heapRef uiListEntryAddr) ∧
      uinavGetField? endSt.jvmHeap uiDetailValAddr "$$delegate_0" = some (.heapRef uiListValAddr) ∧
      uinavGetField? endSt.jvmHeap uiDetailValAddr "isDialog" =
        some (.i32 (if settingsIsDialog w then 1 else 0)) ∧
      uinavGetField? endSt.jvmHeap uiListValAddr "isListVisible" =
        some (.i32 (if settingsIsListVisible w true then 1 else 0)) ∧
      uinavGetField? endSt.jvmHeap uiListValAddr "isDetailVisible" =
        some (.i32 (if settingsIsDetailVisible w true then 1 else 0)) ∧
      uinavMapGet? endSt.heap mapAddr tdId = none ∧
      uinavLookupState? endSt.heap 0 = some (.ext (.uuid detailId)) ∧
      projectCurrentUiDest w
        (.node (.fullscreenSettingsDetail cat scrollTarget)
          (.node (.fullscreenSettingsList cat tdId) (.root .cellUniverse 0) listId) detailId) =
        some (.fullscreenSettingsDetail cat scrollTarget
          (settingsIsListVisible w true) (settingsIsDetailVisible w true) (settingsIsDialog w)) := by
  cases widthAtLeastMedium
  · exact uinavCreateEntryDetail_bridge false cat scrollTarget windowSizePacked
      (uinavCreateEntryDetail_f cat scrollTarget windowSizePacked)
  · exact uinavCreateEntryDetail_bridge true cat scrollTarget windowSizePacked
      (uinavCreateEntryDetail_t cat scrollTarget windowSizePacked)

/-- Branch 2 (`FullscreenSettingsDetail`) invalid-predecessor preconditions:
    both `previous = null` (`requireNotNull`) and non-`FullscreenSettingsList` predecessor (`require`)
    throw `IllegalArgumentException` (`runJvmRes = none`), matching `projectCurrentUiDest = none`. -/
theorem composeLifeUiNavigationKt_createEntry_fullscreenSettingsDetail_invalid_equiv
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 : Bool)
    (cat : SettingsCategoryModel) (scrollTarget : Option SettingModel) (windowSizePacked : UInt64) :
    let w : WindowMetrics := ⟨widthAtLeastMedium, heightAtLeastMedium, widthAtLeast1200⟩
    let (mapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (setAddr, jh2) := jh1.alloc (.instance "java/util/LinkedHashSet" [])
    let (rootAddr, jh3) := jh2.alloc (.instance uinavClsBackstackEntry
      [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))])
    let (badNullAddr, jh4) := jh3.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navSettingsDetail cat scrollTarget 1)), ("previous", .null), ("id", .ext (.uuid 1))])
    let (badPrevAddr, jh5) := jh4.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navSettingsDetail cat scrollTarget 2)), ("previous", .heapRef rootAddr),
       ("id", .ext (.uuid 2))])
    let hp0 : UiNavHeap :=
      { maps := [(mapAddr, [])]
        sets := [(setAddr, [])]
        mutStates := [(0, .ext (.uuid 1))]
        nextStateId := 1 }
    (Jvm.runJvmRes (uinavHooks dpCmp 1) 120
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
        (uinavInitSt
          [ (0, .heapRef mapAddr),
            (1, .heapRef setAddr),
            (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
            (3, .i64 windowSizePacked),
            (5, .ext (.mutStateCell 0)),
            (6, .heapRef badNullAddr) ]
          jh5 hp0) = none ∧
      projectCurrentUiDest w (.root (.fullscreenSettingsDetail cat scrollTarget) 1) = none) ∧
    (Jvm.runJvmRes (uinavHooks dpCmp 1) 120
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_FVca1V4_lambda_0_createEntry_prog
        (uinavInitSt
          [ (0, .heapRef mapAddr),
            (1, .heapRef setAddr),
            (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
            (3, .i64 windowSizePacked),
            (5, .ext (.mutStateCell 0)),
            (6, .heapRef badPrevAddr) ]
          jh5 hp0) = none ∧
      projectCurrentUiDest w
        (.node (.fullscreenSettingsDetail cat scrollTarget) (.root .cellUniverse 0) 2) = none) := by
  refine ⟨⟨?_, rfl⟩, ⟨?_, rfl⟩⟩
  · rfl
  · rfl

/-! ### Group 5C: `toComposeLifeUiNavigation` Composable Entry Point (Cache Hit, Cache Miss, & Tracing) -/

private def uinavToUiNavCacheHitInitSt (widthAtLeastMedium heightAtLeastMedium : Bool)
    (windowSizePacked : UInt64) (curId : EntryId) : UiNavState :=
  let jh2 : Jvm.JvmHeap UiNavExt :=
    { objects := #[
        .instance "java/util/LinkedHashMap" [],
        .instance uinavClsBackstackWrapper [] ] }
  let hp0 : UiNavHeap :=
    { maps := [(0, [])]
      changedObj := false
      changedLong := false
      rememberedSlot := .heapRef 1 }
  uinavInitSt
    [ (0, .ext (.inputBackstackState 0 curId)),
      (1, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
      (2, .i64 windowSizePacked),
      (4, .ext .composer),
      (5, .i32 0) ]
    jh2 hp0

private def uinavToUiNavCacheHitSummary (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium : Bool)
    (windowSizePacked : UInt64) (curId : EntryId) : Option (UiNavVal × UiNavVal) :=
  match Jvm.runJvmResFast (uinavToUiNavHooks dpCmp) 120
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog 0
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
      (uinavToUiNavCacheHitInitSt widthAtLeastMedium heightAtLeastMedium windowSizePacked curId) with
  | some (v, endSt) => some (v, endSt.heap.rememberedSlot)
  | none => none

private theorem uinavToUiNavCacheHit_bridge
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium : Bool)
    (windowSizePacked : UInt64) (curId : EntryId)
    (hSum : uinavToUiNavCacheHitSummary dpCmp widthAtLeastMedium heightAtLeastMedium windowSizePacked curId =
      some (.heapRef 1, .heapRef 1)) :
    let (inMapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (cachedAddr, jh2) := jh1.alloc (.instance uinavClsBackstackWrapper [])
    let hp0 : UiNavHeap :=
      { maps := [(inMapAddr, [])]
        changedObj := false
        changedLong := false
        rememberedSlot := .heapRef cachedAddr }
    ∃ endSt,
      Jvm.runJvmRes (uinavToUiNavHooks dpCmp) 120
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
        (uinavInitSt
          [ (0, .ext (.inputBackstackState inMapAddr curId)),
            (1, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
            (2, .i64 windowSizePacked),
            (4, .ext .composer),
            (5, .i32 0) ]
          jh2 hp0) =
      some (.heapRef cachedAddr, endSt) ∧
      endSt.heap.rememberedSlot = .heapRef cachedAddr := by
  unfold uinavToUiNavCacheHitSummary at hSum
  cases hRun : Jvm.runJvmResFast (uinavToUiNavHooks dpCmp) 120
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog 0
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
      (uinavToUiNavCacheHitInitSt widthAtLeastMedium heightAtLeastMedium windowSizePacked curId) with
  | none => rw [hRun] at hSum; cases hSum
  | some p =>
    rcases p with ⟨v, endSt⟩
    rw [hRun] at hSum
    injection hSum with hTuple
    injection hTuple with hv hRem
    subst hv
    have hRunRes :
        Jvm.runJvmRes (uinavToUiNavHooks dpCmp) 120
          ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
          (uinavToUiNavCacheHitInitSt widthAtLeastMedium heightAtLeastMedium windowSizePacked curId) =
        some (.heapRef 1, endSt) :=
      Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hRun
    refine ⟨endSt, ?_, hRem⟩
    exact (congrArg (Jvm.runJvmRes (uinavToUiNavHooks dpCmp) 120
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog)
      (rfl : _ = uinavToUiNavCacheHitInitSt widthAtLeastMedium heightAtLeastMedium
        windowSizePacked curId)).trans hRunRes

/-- Cache-hit path of `toComposeLifeUiNavigation`: when none of the `remember` keys changed
    (`changedObj = false`, `changedLong = false`, `$changed = 0`) and `rememberedValue` holds
    a previously built `$1$4` wrapper, returns that cached `BackstackState` immediately. -/
theorem composeLifeUiNavigationKt_toComposeLifeUiNavigation_cacheHit_equiv
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium : Bool)
    (windowSizePacked : UInt64) (curId : EntryId) :
    let (inMapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (cachedAddr, jh2) := jh1.alloc (.instance uinavClsBackstackWrapper [])
    let hp0 : UiNavHeap :=
      { maps := [(inMapAddr, [])]
        changedObj := false
        changedLong := false
        rememberedSlot := .heapRef cachedAddr }
    ∃ endSt,
      Jvm.runJvmRes (uinavToUiNavHooks dpCmp) 120
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
        (uinavInitSt
          [ (0, .ext (.inputBackstackState inMapAddr curId)),
            (1, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
            (2, .i64 windowSizePacked),
            (4, .ext .composer),
            (5, .i32 0) ]
          jh2 hp0) =
      some (.heapRef cachedAddr, endSt) ∧
      endSt.heap.rememberedSlot = .heapRef cachedAddr :=
  uinavToUiNavCacheHit_bridge dpCmp widthAtLeastMedium heightAtLeastMedium windowSizePacked curId rfl

private def uinavToUiNavListInitSt (widthAtLeastMedium : Bool)
    (cat : SettingsCategoryModel) (windowSizePacked : UInt64) : UiNavState :=
  let jh3 : Jvm.JvmHeap UiNavExt :=
    { objects := #[
        .instance "java/util/LinkedHashMap" [],
        .instance uinavClsBackstackEntry
          [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))],
        .instance uinavClsBackstackEntry
          [("value", .ext (.navSettingsList cat 2)), ("previous", .heapRef 1), ("id", .ext (.uuid 1))] ] }
  let hp0 : UiNavHeap :=
    { maps := [(0, [(0, .heapRef 1), (1, .heapRef 2)])]
      rememberedSlot := .ext .composerEmpty }
  uinavInitSt
    [ (0, .ext (.inputBackstackState 0 1)),
      (1, .ext (.windowSizeClass widthAtLeastMedium true)),
      (2, .i64 windowSizePacked),
      (4, .ext .composer),
      (5, .i32 0) ]
    jh3 hp0

private def uinavToUiNavListSummary (widthAtLeastMedium : Bool)
    (cat : SettingsCategoryModel) (windowSizePacked : UInt64) :
    Option (Bool × Option UiNavVal × Bool × Bool × Bool × Option UiNavVal) :=
  match Jvm.runJvmResFast (uinavToUiNavHooks (uinavDpCmpFor widthAtLeastMedium)) 400
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog 0
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
      (uinavToUiNavListInitSt widthAtLeastMedium cat windowSizePacked) with
  | some (.heapRef wrapperAddr, endSt) =>
    match uinavGetField? endSt.jvmHeap wrapperAddr "$map" with
    | some (.heapRef outMapAddr) =>
      let remOk : Bool :=
        match endSt.heap.rememberedSlot with
        | .heapRef a => a == wrapperAddr
        | _ => false
      some (
        remOk,
        uinavGetField? endSt.jvmHeap wrapperAddr "$transformedCurrentEntryId$delegate",
        (uinavMapGet? endSt.heap outMapAddr 0).isSome,
        (uinavMapGet? endSt.heap outMapAddr 1).isSome,
        (uinavMapGet? endSt.heap outMapAddr 2).isSome,
        uinavLookupState? endSt.heap 0)
    | _ => none
  | _ => none

private theorem uinavToUiNavList_bridge
    (widthAtLeastMedium : Bool)
    (cat : SettingsCategoryModel) (windowSizePacked : UInt64)
    (hSum : uinavToUiNavListSummary widthAtLeastMedium cat windowSizePacked =
      some (true, some (.ext (.mutStateCell 0)), true, true, widthAtLeastMedium,
        some (.ext (.uuid (if widthAtLeastMedium then 2 else 1))))) :
    let w : WindowMetrics := ⟨widthAtLeastMedium, true, widthAtLeastMedium⟩
    let (inMapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (rootAddr, jh2) := jh1.alloc (.instance uinavClsBackstackEntry
      [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))])
    let (listAddr, jh3) := jh2.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navSettingsList cat 2)), ("previous", .heapRef rootAddr), ("id", .ext (.uuid 1))])
    let hp0 : UiNavHeap :=
      { maps := [(inMapAddr, [(0, .heapRef rootAddr), (1, .heapRef listAddr)])]
        rememberedSlot := .ext .composerEmpty }
    ∃ wrapperAddr outMapAddr endSt,
      Jvm.runJvmRes (uinavToUiNavHooks (uinavDpCmpFor widthAtLeastMedium)) 400
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
        (uinavInitSt
          [ (0, .ext (.inputBackstackState inMapAddr 1)),
            (1, .ext (.windowSizeClass widthAtLeastMedium true)),
            (2, .i64 windowSizePacked),
            (4, .ext .composer),
            (5, .i32 0) ]
          jh3 hp0) =
      some (.heapRef wrapperAddr, endSt) ∧
      endSt.heap.rememberedSlot = .heapRef wrapperAddr ∧
      uinavGetField? endSt.jvmHeap wrapperAddr "$map" = some (.heapRef outMapAddr) ∧
      uinavGetField? endSt.jvmHeap wrapperAddr "$transformedCurrentEntryId$delegate" =
        some (.ext (.mutStateCell 0)) ∧
      (uinavMapGet? endSt.heap outMapAddr 0).isSome = true ∧
      (uinavMapGet? endSt.heap outMapAddr 1).isSome = true ∧
      (uinavMapGet? endSt.heap outMapAddr 2).isSome = widthAtLeastMedium ∧
      uinavLookupState? endSt.heap 0 =
        some (.ext (.uuid (if widthAtLeastMedium then 2 else 1))) ∧
      (projectCurrentUiDest w (.node (.fullscreenSettingsList cat 2) (.root .cellUniverse 0) 1)).isSome = true := by
  unfold uinavToUiNavListSummary at hSum
  cases hRun : Jvm.runJvmResFast (uinavToUiNavHooks (uinavDpCmpFor widthAtLeastMedium)) 400
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog 0
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
      (uinavToUiNavListInitSt widthAtLeastMedium cat windowSizePacked) with
  | none => rw [hRun] at hSum; cases hSum
  | some p =>
    rcases p with ⟨v, endSt⟩
    rw [hRun] at hSum
    cases v with
    | heapRef wrapperAddr =>
      dsimp only at hSum
      cases hMap : uinavGetField? endSt.jvmHeap wrapperAddr "$map" with
      | none => rw [hMap] at hSum; cases hSum
      | some mv =>
        rw [hMap] at hSum
        cases mv with
        | heapRef outMapAddr =>
          dsimp only at hSum
          injection hSum with hTuple
          injection hTuple with hRemOk h1
          injection h1 with hDel h2
          injection h2 with hM0 h3
          injection h3 with hM1 h4
          injection h4 with hM2 hState
          have hRem : endSt.heap.rememberedSlot = .heapRef wrapperAddr := by
            cases hR : endSt.heap.rememberedSlot with
            | heapRef a =>
              rw [hR] at hRemOk
              dsimp only at hRemOk
              have ha : a = wrapperAddr := beq_iff_eq.mp hRemOk
              subst ha; rfl
            | _ => rw [hR] at hRemOk; cases hRemOk
          have hRunRes :
              Jvm.runJvmRes (uinavToUiNavHooks (uinavDpCmpFor widthAtLeastMedium)) 400
                ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
                (uinavToUiNavListInitSt widthAtLeastMedium cat windowSizePacked) =
              some (.heapRef wrapperAddr, endSt) :=
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hRun
          refine ⟨wrapperAddr, outMapAddr, endSt, ?_, hRem, hMap, hDel,
            hM0, hM1, hM2, hState, ?_⟩
          · exact (congrArg (Jvm.runJvmRes (uinavToUiNavHooks (uinavDpCmpFor widthAtLeastMedium)) 400
              ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog)
              (rfl : _ = uinavToUiNavListInitSt widthAtLeastMedium cat windowSizePacked)).trans hRunRes
          cases widthAtLeastMedium <;> rfl
        | _ => cases hSum
    | _ => cases hSum

private theorem uinavToUiNavList_f (cat : SettingsCategoryModel) (windowSizePacked : UInt64) :
    uinavToUiNavListSummary false cat windowSizePacked =
      some (true, some (.ext (.mutStateCell 0)), true, true, false, some (.ext (.uuid 1))) := rfl

private theorem uinavToUiNavList_t (cat : SettingsCategoryModel) (windowSizePacked : UInt64) :
    uinavToUiNavListSummary true cat windowSizePacked =
      some (true, some (.ext (.mutStateCell 0)), true, true, true, some (.ext (.uuid 2))) := rfl

/-- Cache-miss path of `toComposeLifeUiNavigation` on a `FullscreenSettingsList` over `CellUniverse`
    backstack for both narrow (`widthAtLeastMedium = false`) and wide (`widthAtLeastMedium = true`) screens:
    - Builds and remembers the `$1$4` `BackstackState<ComposeLifeUiNavigation>` wrapper.
    - When `widthAtLeastMedium = true`: populates `$map` with `CellUniverse` (id 0),
      `FullscreenSettingsList` (id 1), and synthesized transient `FullscreenSettingsDetail` (id 2),
      and sets `transformedCurrentEntryId = 2`.
    - When `widthAtLeastMedium = false`: populates `$map` with ids 0 and 1 only, leaves id 2 absent,
      and preserves `transformedCurrentEntryId = 1`. -/
theorem composeLifeUiNavigationKt_toComposeLifeUiNavigation_list_cacheMiss_equiv
    (widthAtLeastMedium : Bool)
    (cat : SettingsCategoryModel) (windowSizePacked : UInt64) :
    let w : WindowMetrics := ⟨widthAtLeastMedium, true, widthAtLeastMedium⟩
    let (inMapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (rootAddr, jh2) := jh1.alloc (.instance uinavClsBackstackEntry
      [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))])
    let (listAddr, jh3) := jh2.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navSettingsList cat 2)), ("previous", .heapRef rootAddr), ("id", .ext (.uuid 1))])
    let hp0 : UiNavHeap :=
      { maps := [(inMapAddr, [(0, .heapRef rootAddr), (1, .heapRef listAddr)])]
        rememberedSlot := .ext .composerEmpty }
    ∃ wrapperAddr outMapAddr endSt,
      Jvm.runJvmRes (uinavToUiNavHooks (uinavDpCmpFor widthAtLeastMedium)) 400
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
        (uinavInitSt
          [ (0, .ext (.inputBackstackState inMapAddr 1)),
            (1, .ext (.windowSizeClass widthAtLeastMedium true)),
            (2, .i64 windowSizePacked),
            (4, .ext .composer),
            (5, .i32 0) ]
          jh3 hp0) =
      some (.heapRef wrapperAddr, endSt) ∧
      endSt.heap.rememberedSlot = .heapRef wrapperAddr ∧
      uinavGetField? endSt.jvmHeap wrapperAddr "$map" = some (.heapRef outMapAddr) ∧
      uinavGetField? endSt.jvmHeap wrapperAddr "$transformedCurrentEntryId$delegate" =
        some (.ext (.mutStateCell 0)) ∧
      (uinavMapGet? endSt.heap outMapAddr 0).isSome = true ∧
      (uinavMapGet? endSt.heap outMapAddr 1).isSome = true ∧
      (uinavMapGet? endSt.heap outMapAddr 2).isSome = widthAtLeastMedium ∧
      uinavLookupState? endSt.heap 0 =
        some (.ext (.uuid (if widthAtLeastMedium then 2 else 1))) ∧
      (projectCurrentUiDest w (.node (.fullscreenSettingsList cat 2) (.root .cellUniverse 0) 1)).isSome = true := by
  cases widthAtLeastMedium
  · exact uinavToUiNavList_bridge false cat windowSizePacked (uinavToUiNavList_f cat windowSizePacked)
  · exact uinavToUiNavList_bridge true cat windowSizePacked (uinavToUiNavList_t cat windowSizePacked)

private def uinavToUiNavTraceInitSt (widthAtLeastMedium heightAtLeastMedium : Bool)
    (windowSizePacked : UInt64) : UiNavState :=
  let jh2 : Jvm.JvmHeap UiNavExt :=
    { objects := #[
        .instance "java/util/LinkedHashMap" [],
        .instance uinavClsBackstackEntry
          [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))] ] }
  let hp0 : UiNavHeap :=
    { maps := [(0, [(0, .heapRef 1)])]
      traceInProgress := true
      rememberedSlot := .ext .composerEmpty }
  uinavInitSt
    [ (0, .ext (.inputBackstackState 0 0)),
      (1, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
      (2, .i64 windowSizePacked),
      (4, .ext .composer),
      (5, .i32 0) ]
    jh2 hp0

private def uinavToUiNavTraceSummary (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium : Bool) (windowSizePacked : UInt64) :
    Option (Bool × Bool × Bool × Option UiNavVal) :=
  match Jvm.runJvmResFast (uinavToUiNavHooks dpCmp) 300
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog 0
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
      (uinavToUiNavTraceInitSt widthAtLeastMedium heightAtLeastMedium windowSizePacked) with
  | some (.heapRef wrapperAddr, endSt) =>
    match uinavGetField? endSt.jvmHeap wrapperAddr "$map" with
    | some (.heapRef outMapAddr) =>
      some (endSt.heap.traceStarted, endSt.heap.traceEnded,
        (uinavMapGet? endSt.heap outMapAddr 0).isSome,
        uinavLookupState? endSt.heap 0)
    | _ => none
  | _ => none

private theorem uinavToUiNavTrace_bridge
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium : Bool) (windowSizePacked : UInt64)
    (hSum : uinavToUiNavTraceSummary dpCmp widthAtLeastMedium heightAtLeastMedium windowSizePacked =
      some (true, true, true, some (.ext (.uuid 0)))) :
    let (inMapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (rootAddr, jh2) := jh1.alloc (.instance uinavClsBackstackEntry
      [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))])
    let hp0 : UiNavHeap :=
      { maps := [(inMapAddr, [(0, .heapRef rootAddr)])]
        traceInProgress := true
        rememberedSlot := .ext .composerEmpty }
    ∃ wrapperAddr outMapAddr endSt,
      Jvm.runJvmRes (uinavToUiNavHooks dpCmp) 300
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
        (uinavInitSt
          [ (0, .ext (.inputBackstackState inMapAddr 0)),
            (1, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
            (2, .i64 windowSizePacked),
            (4, .ext .composer),
            (5, .i32 0) ]
          jh2 hp0) =
      some (.heapRef wrapperAddr, endSt) ∧
      endSt.heap.traceStarted = true ∧
      endSt.heap.traceEnded = true ∧
      uinavGetField? endSt.jvmHeap wrapperAddr "$map" = some (.heapRef outMapAddr) ∧
      (uinavMapGet? endSt.heap outMapAddr 0).isSome = true ∧
      uinavLookupState? endSt.heap 0 = some (.ext (.uuid 0)) := by
  unfold uinavToUiNavTraceSummary at hSum
  cases hRun : Jvm.runJvmResFast (uinavToUiNavHooks dpCmp) 300
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog 0
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
      (uinavToUiNavTraceInitSt widthAtLeastMedium heightAtLeastMedium windowSizePacked) with
  | none => rw [hRun] at hSum; cases hSum
  | some p =>
    rcases p with ⟨v, endSt⟩
    rw [hRun] at hSum
    cases v with
    | heapRef wrapperAddr =>
      dsimp only at hSum
      cases hMap : uinavGetField? endSt.jvmHeap wrapperAddr "$map" with
      | none => rw [hMap] at hSum; cases hSum
      | some mv =>
        rw [hMap] at hSum
        cases mv with
        | heapRef outMapAddr =>
          dsimp only at hSum
          injection hSum with hTuple
          injection hTuple with hStart h1
          injection h1 with hEnd h2
          injection h2 with hM0 hState
          have hRunRes :
              Jvm.runJvmRes (uinavToUiNavHooks dpCmp) 300
                ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
                (uinavToUiNavTraceInitSt widthAtLeastMedium heightAtLeastMedium windowSizePacked) =
              some (.heapRef wrapperAddr, endSt) :=
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hRun
          refine ⟨wrapperAddr, outMapAddr, endSt, ?_, hStart, hEnd, hMap, hM0, hState⟩
          exact (congrArg (Jvm.runJvmRes (uinavToUiNavHooks dpCmp) 300
            ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog)
            (rfl : _ = uinavToUiNavTraceInitSt widthAtLeastMedium heightAtLeastMedium
              windowSizePacked)).trans hRunRes
        | _ => cases hSum
    | _ => cases hSum

/-- Tracing-enabled cache-miss path of `toComposeLifeUiNavigation` on a root `CellUniverse` backstack:
    exercises both `ComposerKt.traceEventStart` and `ComposerKt.traceEventEnd` and verifies
    the returned `$1$4` wrapper's `$map` and `$transformedCurrentEntryId$delegate`. -/
theorem composeLifeUiNavigationKt_toComposeLifeUiNavigation_trace_equiv
    (dpCmp : Float32 → Float32 → UInt32)
    (widthAtLeastMedium heightAtLeastMedium : Bool) (windowSizePacked : UInt64) :
    let (inMapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (rootAddr, jh2) := jh1.alloc (.instance uinavClsBackstackEntry
      [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))])
    let hp0 : UiNavHeap :=
      { maps := [(inMapAddr, [(0, .heapRef rootAddr)])]
        traceInProgress := true
        rememberedSlot := .ext .composerEmpty }
    ∃ wrapperAddr outMapAddr endSt,
      Jvm.runJvmRes (uinavToUiNavHooks dpCmp) 300
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
        (uinavInitSt
          [ (0, .ext (.inputBackstackState inMapAddr 0)),
            (1, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
            (2, .i64 windowSizePacked),
            (4, .ext .composer),
            (5, .i32 0) ]
          jh2 hp0) =
      some (.heapRef wrapperAddr, endSt) ∧
      endSt.heap.traceStarted = true ∧
      endSt.heap.traceEnded = true ∧
      uinavGetField? endSt.jvmHeap wrapperAddr "$map" = some (.heapRef outMapAddr) ∧
      (uinavMapGet? endSt.heap outMapAddr 0).isSome = true ∧
      uinavLookupState? endSt.heap 0 = some (.ext (.uuid 0)) :=
  uinavToUiNavTrace_bridge dpCmp widthAtLeastMedium heightAtLeastMedium windowSizePacked rfl

private def uinavToUiNavDetailInitSt
    (cat : SettingsCategoryModel) (scrollTarget : Option SettingModel) (windowSizePacked : UInt64) :
    UiNavState :=
  let jh4 : Jvm.JvmHeap UiNavExt :=
    { objects := #[
        .instance "java/util/LinkedHashMap" [],
        .instance uinavClsBackstackEntry
          [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))],
        .instance uinavClsBackstackEntry
          [("value", .ext (.navSettingsList cat 2)), ("previous", .heapRef 1), ("id", .ext (.uuid 1))],
        .instance uinavClsBackstackEntry
          [("value", .ext (.navSettingsDetail cat scrollTarget 3)), ("previous", .heapRef 2),
           ("id", .ext (.uuid 3))] ] }
  let hp0 : UiNavHeap :=
    { maps := [(0, [(0, .heapRef 1), (1, .heapRef 2), (3, .heapRef 3)])]
      rememberedSlot := .ext .composerEmpty }
  uinavInitSt
    [ (0, .ext (.inputBackstackState 0 3)),
      (1, .ext (.windowSizeClass true true)),
      (2, .i64 windowSizePacked),
      (4, .ext .composer),
      (5, .i32 0) ]
    jh4 hp0

private def uinavToUiNavDetailSummary
    (cat : SettingsCategoryModel) (scrollTarget : Option SettingModel) (windowSizePacked : UInt64) :
    Option (Bool × Bool × Bool × Bool × Option UiNavVal) :=
  match Jvm.runJvmResFast (uinavToUiNavHooks (uinavDpCmpFor true)) 500
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog 0
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
      (uinavToUiNavDetailInitSt cat scrollTarget windowSizePacked) with
  | some (.heapRef wrapperAddr, endSt) =>
    match uinavGetField? endSt.jvmHeap wrapperAddr "$map" with
    | some (.heapRef outMapAddr) =>
      some (
        (uinavMapGet? endSt.heap outMapAddr 0).isSome,
        (uinavMapGet? endSt.heap outMapAddr 1).isSome,
        (uinavMapGet? endSt.heap outMapAddr 2).isNone,
        (uinavMapGet? endSt.heap outMapAddr 3).isSome,
        uinavLookupState? endSt.heap 0)
    | _ => none
  | _ => none

private theorem uinavToUiNavDetail_bridge
    (cat : SettingsCategoryModel) (scrollTarget : Option SettingModel) (windowSizePacked : UInt64)
    (hSum : uinavToUiNavDetailSummary cat scrollTarget windowSizePacked =
      some (true, true, true, true, some (.ext (.uuid 3)))) :
    let (inMapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (rootAddr, jh2) := jh1.alloc (.instance uinavClsBackstackEntry
      [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))])
    let (listAddr, jh3) := jh2.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navSettingsList cat 2)), ("previous", .heapRef rootAddr), ("id", .ext (.uuid 1))])
    let (detailAddr, jh4) := jh3.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navSettingsDetail cat scrollTarget 3)), ("previous", .heapRef listAddr),
       ("id", .ext (.uuid 3))])
    let hp0 : UiNavHeap :=
      { maps := [(inMapAddr, [(0, .heapRef rootAddr), (1, .heapRef listAddr), (3, .heapRef detailAddr)])]
        rememberedSlot := .ext .composerEmpty }
    ∃ wrapperAddr outMapAddr endSt,
      Jvm.runJvmRes (uinavToUiNavHooks (uinavDpCmpFor true)) 500
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
        (uinavInitSt
          [ (0, .ext (.inputBackstackState inMapAddr 3)),
            (1, .ext (.windowSizeClass true true)),
            (2, .i64 windowSizePacked),
            (4, .ext .composer),
            (5, .i32 0) ]
          jh4 hp0) =
      some (.heapRef wrapperAddr, endSt) ∧
      uinavGetField? endSt.jvmHeap wrapperAddr "$map" = some (.heapRef outMapAddr) ∧
      (uinavMapGet? endSt.heap outMapAddr 0).isSome = true ∧
      (uinavMapGet? endSt.heap outMapAddr 1).isSome = true ∧
      uinavMapGet? endSt.heap outMapAddr 2 = none ∧
      (uinavMapGet? endSt.heap outMapAddr 3).isSome = true ∧
      uinavLookupState? endSt.heap 0 = some (.ext (.uuid 3)) := by
  unfold uinavToUiNavDetailSummary at hSum
  cases hRun : Jvm.runJvmResFast (uinavToUiNavHooks (uinavDpCmpFor true)) 500
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog 0
      ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
      (uinavToUiNavDetailInitSt cat scrollTarget windowSizePacked) with
  | none => rw [hRun] at hSum; cases hSum
  | some p =>
    rcases p with ⟨v, endSt⟩
    rw [hRun] at hSum
    cases v with
    | heapRef wrapperAddr =>
      dsimp only at hSum
      cases hMap : uinavGetField? endSt.jvmHeap wrapperAddr "$map" with
      | none => rw [hMap] at hSum; cases hSum
      | some mv =>
        rw [hMap] at hSum
        cases mv with
        | heapRef outMapAddr =>
          dsimp only at hSum
          injection hSum with hTuple
          injection hTuple with hM0 h1
          injection h1 with hM1 h2
          injection h2 with hM2None h3
          injection h3 with hM3 hState
          have hRunRes :
              Jvm.runJvmRes (uinavToUiNavHooks (uinavDpCmpFor true)) 500
                ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
                (uinavToUiNavDetailInitSt cat scrollTarget windowSizePacked) =
              some (.heapRef wrapperAddr, endSt) :=
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hRun
          refine ⟨wrapperAddr, outMapAddr, endSt, ?_, hMap, hM0, hM1,
            Option.isNone_iff_eq_none.mp hM2None, hM3, hState⟩
          exact (congrArg (Jvm.runJvmRes (uinavToUiNavHooks (uinavDpCmpFor true)) 500
            ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog)
            (rfl : _ = uinavToUiNavDetailInitSt cat scrollTarget windowSizePacked)).trans hRunRes
        | _ => cases hSum
    | _ => cases hSum

set_option maxHeartbeats 800000 in
/-- Cache-miss path of `toComposeLifeUiNavigation` on a `FullscreenSettingsDetail -> FullscreenSettingsList -> CellUniverse`
    backstack on wide screens (`widthAtLeastMedium = true`): walking
    `generateSequence(currentEntry, BackstackEntry::previous)` visits the detail entry first,
    registers `listId` in `listsPairedWithDetails`, suppresses transient detail synthesis,
    and preserves `transformedCurrentEntryId = detailId`. -/
theorem composeLifeUiNavigationKt_toComposeLifeUiNavigation_detail_cacheMiss_equiv
    (cat : SettingsCategoryModel) (scrollTarget : Option SettingModel) (windowSizePacked : UInt64) :
    let (inMapAddr, jh1) := ({} : Jvm.JvmHeap UiNavExt).alloc (.instance "java/util/LinkedHashMap" [])
    let (rootAddr, jh2) := jh1.alloc (.instance uinavClsBackstackEntry
      [("value", .ext .navCellUniverse), ("previous", .null), ("id", .ext (.uuid 0))])
    let (listAddr, jh3) := jh2.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navSettingsList cat 2)), ("previous", .heapRef rootAddr), ("id", .ext (.uuid 1))])
    let (detailAddr, jh4) := jh3.alloc (.instance uinavClsBackstackEntry
      [("value", .ext (.navSettingsDetail cat scrollTarget 3)), ("previous", .heapRef listAddr),
       ("id", .ext (.uuid 3))])
    let hp0 : UiNavHeap :=
      { maps := [(inMapAddr, [(0, .heapRef rootAddr), (1, .heapRef listAddr), (3, .heapRef detailAddr)])]
        rememberedSlot := .ext .composerEmpty }
    ∃ wrapperAddr outMapAddr endSt,
      Jvm.runJvmRes (uinavToUiNavHooks (uinavDpCmpFor true)) 500
        ComposeLifeUiNavigationKt_toComposeLifeUiNavigation_prog
        (uinavInitSt
          [ (0, .ext (.inputBackstackState inMapAddr 3)),
            (1, .ext (.windowSizeClass true true)),
            (2, .i64 windowSizePacked),
            (4, .ext .composer),
            (5, .i32 0) ]
          jh4 hp0) =
      some (.heapRef wrapperAddr, endSt) ∧
      uinavGetField? endSt.jvmHeap wrapperAddr "$map" = some (.heapRef outMapAddr) ∧
      (uinavMapGet? endSt.heap outMapAddr 0).isSome = true ∧
      (uinavMapGet? endSt.heap outMapAddr 1).isSome = true ∧
      uinavMapGet? endSt.heap outMapAddr 2 = none ∧
      (uinavMapGet? endSt.heap outMapAddr 3).isSome = true ∧
      uinavLookupState? endSt.heap 0 = some (.ext (.uuid 3)) :=
  uinavToUiNavDetail_bridge cat scrollTarget windowSizePacked rfl

end UiApp.KotlinJvmVerification

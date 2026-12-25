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
import ComposeLife.Navigation.Model

namespace ComposeLife.Navigation.Contract

open Navigation.Model

/-- Exact JVM class, method, and descriptor strings for `BackstackNavigationKt`. -/
def backstackNavigationClass : String := "com/alexvanyo/composelife/navigation/BackstackNavigationKt"
def navigateMethod : String := "navigate"
def navigateFactoryDesc : String :=
  "(Ljava/util/Map;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function1;Lkotlin/uuid/Uuid;)Lkotlin/uuid/Uuid;"
def navigateValueDesc : String :=
  "(Ljava/util/Map;Lkotlin/uuid/Uuid;Ljava/lang/Object;Lkotlin/uuid/Uuid;)Lkotlin/uuid/Uuid;"
def popBackstackMethod : String := "popBackstack"
def popBackstackDesc : String :=
  "(Ljava/util/Map;Lkotlin/uuid/Uuid;)Lkotlin/uuid/Uuid;"
def popUpToMethod : String := "popUpTo"
def popUpToPredicateDesc : String :=
  "(Ljava/util/Map;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function1;Z)Lkotlin/uuid/Uuid;"
def popUpToIdDesc : String :=
  "(Ljava/util/Map;Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Z)Lkotlin/uuid/Uuid;"

/-- Exact JVM class, method, and descriptor strings for `BackstackStateKt`, `NavigationStateKt`,
    and `MutableBackstackNavigationControllerKt`. -/
def backstackStateClass : String := "com/alexvanyo/composelife/navigation/BackstackStateKt"
def navigationStateClass : String := "com/alexvanyo/composelife/navigation/NavigationStateKt"
def controllerClass : String :=
  "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt"
def canNavigateBackMethod : String := "getCanNavigateBack"
def canNavigateBackDesc : String :=
  "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;)Z"
def currentEntryMethod : String := "getCurrentEntry"
def currentEntryDesc : String :=
  "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;"
def previousEntryIdMethod : String := "getPreviousEntryId"
def previousEntryIdDesc : String :=
  "(Lcom/alexvanyo/composelife/navigation/BackstackState;)Lkotlin/uuid/Uuid;"
def previousEntryMethod : String := "getPreviousEntry"
def previousEntryDesc : String :=
  "(Lcom/alexvanyo/composelife/navigation/BackstackState;)Lcom/alexvanyo/composelife/navigation/BackstackEntry;"

/-- Cross-module assume-guarantee contract for `BackstackNavigationKt.navigate`. -/
def NavigateCalleeContract {Val Ext Heap : Type}
    (extractMap : Heap → Nat → Option (BackstackMap Val))
    (extractUuid : Jvm.JvmVal Ext → Option EntryId)
    (hasFactory : Heap → Nat → (BackstackEntry Val → Val) → Prop)
    (invoke : Nat → EntryId → Nat → EntryId → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap)) : Prop :=
  ∀ (mid : Nat) (m m' : BackstackMap Val) (curId freshId newId : EntryId)
    (vfCid : Nat) (vf : BackstackEntry Val → Val) (jh : Jvm.JvmHeap Ext) (hp : Heap),
    extractMap hp mid = some m →
    hasFactory hp vfCid vf →
    navigateModel m curId vf freshId = .ok m' newId →
    ∃ ret jh' hp',
      invoke mid curId vfCid freshId jh hp = some (ret, jh', hp') ∧
      extractUuid ret = some newId ∧
      extractMap hp' mid = some m'

/-- Cross-module assume-guarantee contract for `BackstackNavigationKt.popBackstack`. -/
def PopBackstackCalleeContract {Val Ext Heap : Type}
    (extractMap : Heap → Nat → Option (BackstackMap Val))
    (extractUuid : Jvm.JvmVal Ext → Option EntryId)
    (invoke : Nat → EntryId → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap)) : Prop :=
  ∀ (mid : Nat) (m m' : BackstackMap Val) (curId nextId : EntryId)
    (jh : Jvm.JvmHeap Ext) (hp : Heap),
    extractMap hp mid = some m →
    popBackstackModel m curId = .ok m' nextId →
    ∃ ret jh' hp',
      invoke mid curId jh hp = some (ret, jh', hp') ∧
      extractUuid ret = some nextId ∧
      extractMap hp' mid = some m'

/-- Cross-module assume-guarantee contract for `BackstackNavigationKt.popUpTo`. -/
def PopUpToCalleeContract {Val Ext Heap : Type}
    (extractMap : Heap → Nat → Option (BackstackMap Val))
    (extractUuid : Jvm.JvmVal Ext → Option EntryId)
    (hasPred : Heap → Nat → (BackstackEntry Val → Bool) → Prop)
    (invoke : Nat → EntryId → Nat → Bool → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap)) : Prop :=
  ∀ (mid : Nat) (m m' : BackstackMap Val) (curId resId : EntryId)
    (predCid : Nat) (pred : BackstackEntry Val → Bool) (inclusive : Bool)
    (jh : Jvm.JvmHeap Ext) (hp : Heap),
    extractMap hp mid = some m →
    hasPred hp predCid pred →
    popUpToModel m curId pred inclusive = .ok m' resId →
    ∃ ret jh' hp',
      invoke mid curId predCid inclusive jh hp = some (ret, jh', hp') ∧
      extractUuid ret = some resId ∧
      extractMap hp' mid = some m'

/-- Cross-module assume-guarantee contract for `MutableBackstackNavigationControllerKt.getCanNavigateBack`
    and `BackstackStateKt.getPreviousEntryId` / `NavigationStateKt.getCurrentEntry`:
    returns `0` (`false`) on a root entry and `1` (`true`) on a child entry, and resolves the
    current/previous entries consistently with the backstack state. -/
def BackstackStateQueriesContract {StateExt : Type}
    (invokeCanNavigateBackRoot : String → Option (Jvm.JvmVal StateExt))
    (invokeCanNavigateBackChild : String → String → Option (Jvm.JvmVal StateExt))
    (invokePreviousEntryIdRoot : String → Option (Jvm.JvmVal StateExt))
    (invokePreviousEntryIdChild : String → String → Option (Jvm.JvmVal StateExt))
    (extractUuidStr : Jvm.JvmVal StateExt → Option String) : Prop :=
  (∀ idA idB : String, (idA == idB) = false →
    invokeCanNavigateBackRoot idA = some (.i32 0) ∧
    invokeCanNavigateBackChild idA idB = some (.i32 1) ∧
    invokePreviousEntryIdRoot idA = some .null ∧
    ∃ ret, invokePreviousEntryIdChild idA idB = some ret ∧ extractUuidStr ret = some idA)

/-- Bundled cross-module assume-guarantee contract for `:navigation` covering
    `BackstackNavigationKt.{navigate, popBackstack, popUpTo}` and
    `BackstackStateKt` / `MutableBackstackNavigationControllerKt.{canNavigateBack, currentEntry}`.
    Discharged against compiled `:navigation` JVM bytecode in `navigation/lean/proofs/KotlinJvmEquiv/`
    and consumed by dependent UI modules such as `:ui-app` and `:ui-mobile`. -/
structure NavigationCalleeContract {Val NavExt NavHeap StateExt : Type}
    (extractMap : NavHeap → Nat → Option (BackstackMap Val))
    (extractUuid : Jvm.JvmVal NavExt → Option EntryId)
    (hasFactory : NavHeap → Nat → (BackstackEntry Val → Val) → Prop)
    (hasPred : NavHeap → Nat → (BackstackEntry Val → Bool) → Prop)
    (invokeNavigate : Nat → EntryId → Nat → EntryId → Jvm.JvmHeap NavExt → NavHeap →
      Option (Jvm.JvmVal NavExt × Jvm.JvmHeap NavExt × NavHeap))
    (invokePopBackstack : Nat → EntryId → Jvm.JvmHeap NavExt → NavHeap →
      Option (Jvm.JvmVal NavExt × Jvm.JvmHeap NavExt × NavHeap))
    (invokePopUpTo : Nat → EntryId → Nat → Bool → Jvm.JvmHeap NavExt → NavHeap →
      Option (Jvm.JvmVal NavExt × Jvm.JvmHeap NavExt × NavHeap))
    (invokeCanNavigateBackRoot : String → Option (Jvm.JvmVal StateExt))
    (invokeCanNavigateBackChild : String → String → Option (Jvm.JvmVal StateExt))
    (invokePreviousEntryIdRoot : String → Option (Jvm.JvmVal StateExt))
    (invokePreviousEntryIdChild : String → String → Option (Jvm.JvmVal StateExt))
    (extractUuidStr : Jvm.JvmVal StateExt → Option String) : Prop where
  navigate : NavigateCalleeContract extractMap extractUuid hasFactory invokeNavigate
  popBackstack : PopBackstackCalleeContract extractMap extractUuid invokePopBackstack
  popUpTo : PopUpToCalleeContract extractMap extractUuid hasPred invokePopUpTo
  stateQueries :
    BackstackStateQueriesContract
      invokeCanNavigateBackRoot
      invokeCanNavigateBackChild
      invokePreviousEntryIdRoot
      invokePreviousEntryIdChild
      extractUuidStr

end ComposeLife.Navigation.Contract

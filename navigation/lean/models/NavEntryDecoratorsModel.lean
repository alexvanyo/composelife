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

namespace Navigation.DecoratorsModel

/-- Key-value lookup in an association list modeling a mutable map (`first match wins`). -/
def assocLookup {K V : Type} [DecidableEq K] (m : List (K × V)) (k : K) : Option V :=
  (m.find? (fun p => decide (p.1 = k))).map Prod.snd

/-- Remove all bindings for `k` from an association list. -/
def assocRemove {K V : Type} [DecidableEq K] (m : List (K × V)) (k : K) : List (K × V) :=
  m.filter (fun p => !decide (p.1 = k))

/-- Insert or overwrite a binding `(k, v)` at the head of an association list. -/
def assocPut {K V : Type} [DecidableEq K] (m : List (K × V)) (k : K) (v : V) : List (K × V) :=
  (k, v) :: assocRemove m k

/-! ### `SceneSetupNavEntryDecorator` -/

/-- Outcome of `SceneSetupNavEntryDecorator.decorate` for a single entry. -/
structure SceneSetupResult (K S : Type) where
  rendered : Bool
  slots : List (K × S)
  usedSlot : Option S
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `SceneSetupNavEntryDecorator.onPop`: removes `contentKey` from `movableContentMap`. -/
def sceneSetupOnPop {K S : Type} [DecidableEq K] (slots : List (K × S)) (contentKey : K) : List (K × S) :=
  assocRemove slots contentKey

/-- Pure model of `SceneSetupNavEntryDecorator.decorate`:
- If `contentKey ∈ entriesToExclude`, skip rendering and leave `movableContentMap` untouched.
- Otherwise, reuse `rememberedSlot?` if already remembered; else perform `movableContentMap.getOrPut(contentKey)`
  using `mkSlot contentKey` and render the entry through that movable slot. -/
def sceneSetupDecorate {K S : Type} [DecidableEq K]
    (slots : List (K × S)) (entriesToExclude : List K) (contentKey : K)
    (rememberedSlot? : Option S) (mkSlot : K → S) : SceneSetupResult K S :=
  if contentKey ∈ entriesToExclude then
    { rendered := false, slots := slots, usedSlot := none }
  else
    match rememberedSlot? with
    | some s =>
      { rendered := true, slots := slots, usedSlot := some s }
    | none =>
      match assocLookup slots contentKey with
      | some s =>
        { rendered := true, slots := slots, usedSlot := some s }
      | none =>
        let s := mkSlot contentKey
        { rendered := true, slots := assocPut slots contentKey s, usedSlot := some s }

/-! ### `BackStackAwareLifecycleNavEntryDecorator` -/

/-- Relevant `Lifecycle.State` subset assigned by `BackStackAwareLifecycleNavEntryDecorator`. -/
inductive LifecycleState where
  | created
  | resumed
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `rememberBackStackAwareLifecycleNavEntryDecorator`'s `maxLifecycle` computation:
entries whose `contentKey` is present in `backStackKeys` are capped at `RESUMED`; otherwise `CREATED`. -/
def backStackMaxLifecycle {K : Type} [DecidableEq K] (backStackKeys : List K) (entryKey : K) : LifecycleState :=
  if backStackKeys.any (fun k => decide (k = entryKey)) then .resumed else .created

/-! ### `SharedEntryInSceneNavEntryDecorator` -/

/-- Outcome of `SharedEntryInSceneNavEntryDecorator.decorate`: wraps `entry.Content()` in a
`Box(Modifier.trySharedElement(key = entry.contentKey))`. -/
structure SharedEntryDecoration (K E : Type) where
  sharedElementKey : K
  renderedEntry : E
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `SharedEntryInSceneNavEntryDecorator.decorate`. -/
def sharedEntryDecorate {K E : Type} (contentKey : E → K) (entry : E) : SharedEntryDecoration K E :=
  { sharedElementKey := contentKey entry, renderedEntry := entry }

/-! ### `RetainedValuesStoreNavEntryDecorator` -/

/-- Pure model of `RetainedValuesStoreNavEntryDecorator.onPop`: clears `contentKey` from the registry. -/
def retainedValuesOnPop {K V : Type} [DecidableEq K] (registry : List (K × V)) (contentKey : K) : List (K × V) :=
  assocRemove registry contentKey

/-- Outcome of `RetainedValuesStoreNavEntryDecorator.decorate`: provides the child store for
`entry.contentKey` while rendering `entry.Content()`. -/
structure RetainedDecorateAction (K E : Type) where
  providedKey : K
  renderedEntry : E
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `RetainedValuesStoreNavEntryDecorator.decorate`. -/
def retainedValuesDecorate {K E : Type} (contentKey : E → K) (entry : E) : RetainedDecorateAction K E :=
  { providedKey := contentKey entry, renderedEntry := entry }

/-! ### `DecoratedNavEntries` -/

/-- Exact metadata key string constant from `DecoratedNavEntries.kt`. -/
def navKeyMetadataKey : String :=
  "com.alexvanyo.composelife.navigation.NavKeyMetadataKey"

/-- Pure model of a `NavEntry<BackstackEntry<T>>` constructed by `rememberDecoratedNavEntries`. -/
structure DecoratedNavEntryModel (K E : Type) where
  key : E
  contentKey : K
  metadata : List (String × E)
  deriving DecidableEq, Repr, Inhabited

/-- Wrap a `BackstackEntry<T>` into a `NavEntry` with `contentKey = idOf entry` and
`metadata = mapOf(NavKeyMetadataKey to entry)`. -/
def wrapBackstackEntry {K E : Type} (idOf : E → K) (entry : E) : DecoratedNavEntryModel K E :=
  { key := entry, contentKey := idOf entry, metadata := [(navKeyMetadataKey, entry)] }

/-- Pure model of `NavEntry<BackstackEntry<T>>.navigationEntry`. -/
def navigationEntryOf {K E : Type} (navEntry : DecoratedNavEntryModel K E) : Option E :=
  assocLookup navEntry.metadata navKeyMetadataKey

/-- Build the `contentKey ↦ NavEntry` map matching `entryList.associateBy { it.contentKey as Uuid }`
(later entries overwrite earlier entries with the same `contentKey`, matching `LinkedHashMap.put`). -/
def associateByContentKey {K E : Type} [DecidableEq K]
    (entries : List (DecoratedNavEntryModel K E)) : List (K × DecoratedNavEntryModel K E) :=
  entries.foldl (fun acc e => assocPut acc e.contentKey e) []

/-- Pure model of `history.map { entryMap.getValue(it.id) }` in `rememberDecoratedNavEntries`. -/
def projectDecoratedHistory {K E : Type} [DecidableEq K] (idOf : E → K)
    (decoratedEntries : List (DecoratedNavEntryModel K E)) (history : List E) :
    Option (List (DecoratedNavEntryModel K E)) :=
  let entryMap := associateByContentKey decoratedEntries
  history.mapM (fun e => assocLookup entryMap (idOf e))

end Navigation.DecoratorsModel

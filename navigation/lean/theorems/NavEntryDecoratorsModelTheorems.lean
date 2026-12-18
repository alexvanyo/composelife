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

import models.NavEntryDecoratorsModel
import proofs.NavEntryDecoratorsModelProofs

namespace Navigation.DecoratorsTheorems

open Navigation.DecoratorsModel

theorem sceneSetupDecorator_skips_when_excluded {K S : Type} [DecidableEq K]
    (slots : List (K × S)) (entriesToExclude : List K) (contentKey : K)
    (rememberedSlot? : Option S) (mkSlot : K → S)
    (hexcl : contentKey ∈ entriesToExclude) :
    sceneSetupDecorate slots entriesToExclude contentKey rememberedSlot? mkSlot =
      { rendered := false, slots := slots, usedSlot := none } :=
  sceneSetupDecorator_skips_when_excluded_Impl slots entriesToExclude contentKey rememberedSlot? mkSlot hexcl

theorem sceneSetupDecorator_caches_movable_slot_and_renders_when_included {K S : Type} [DecidableEq K]
    (slots : List (K × S)) (entriesToExclude : List K) (contentKey : K) (mkSlot : K → S)
    (hnotExcl : contentKey ∉ entriesToExclude) :
    let res := sceneSetupDecorate slots entriesToExclude contentKey none mkSlot
    res.rendered = true ∧
    ∃ s, res.usedSlot = some s ∧
      assocLookup res.slots contentKey = some s ∧
      (∀ s0, assocLookup slots contentKey = some s0 → s = s0 ∧ res.slots = slots) ∧
      (assocLookup slots contentKey = none → s = mkSlot contentKey) :=
  sceneSetupDecorator_caches_movable_slot_and_renders_when_included_Impl slots entriesToExclude contentKey mkSlot hnotExcl

theorem sceneSetupDecorator_onPop_removes_entry {K S : Type} [DecidableEq K]
    (slots : List (K × S)) (contentKey : K) :
    assocLookup (sceneSetupOnPop slots contentKey) contentKey = none ∧
    ∀ k', k' ≠ contentKey →
      assocLookup (sceneSetupOnPop slots contentKey) k' = assocLookup slots k' :=
  sceneSetupDecorator_onPop_removes_entry_Impl slots contentKey

theorem backStackLifecycle_resumed_iff_in_backstack {K : Type} [DecidableEq K]
    (backStackKeys : List K) (entryKey : K) :
    (backStackMaxLifecycle backStackKeys entryKey = .resumed ↔ entryKey ∈ backStackKeys) ∧
    (backStackMaxLifecycle backStackKeys entryKey = .created ↔ entryKey ∉ backStackKeys) :=
  backStackLifecycle_resumed_iff_in_backstack_Impl backStackKeys entryKey

theorem sharedEntryDecorator_uses_entry_contentKey {K E : Type} (contentKey : E → K) (entry : E) :
    (sharedEntryDecorate contentKey entry).sharedElementKey = contentKey entry ∧
    (sharedEntryDecorate contentKey entry).renderedEntry = entry :=
  sharedEntryDecorator_uses_entry_contentKey_Impl contentKey entry

theorem retainedValuesDecorator_onPop_clears_key {K V : Type} [DecidableEq K]
    (registry : List (K × V)) (contentKey : K) :
    assocLookup (retainedValuesOnPop registry contentKey) contentKey = none ∧
    ∀ k', k' ≠ contentKey →
      assocLookup (retainedValuesOnPop registry contentKey) k' = assocLookup registry k' :=
  retainedValuesDecorator_onPop_clears_key_Impl registry contentKey

theorem decoratedNavEntry_roundtrips_metadata {K E : Type} (idOf : E → K) (entry : E) :
    navigationEntryOf (wrapBackstackEntry idOf entry) = some entry :=
  decoratedNavEntry_roundtrips_metadata_Impl idOf entry

theorem projectDecoratedHistory_preserves_history_order {K E : Type} [DecidableEq K]
    (idOf : E → K) (allEntries history : List E)
    (hsub : ∀ e ∈ history, e ∈ allEntries)
    (hnodup : (allEntries.map idOf).Nodup) :
    projectDecoratedHistory idOf (allEntries.map (wrapBackstackEntry idOf)) history =
      some (history.map (wrapBackstackEntry idOf)) ∧
    (history.map (wrapBackstackEntry idOf)).map navigationEntryOf = history.map some :=
  projectDecoratedHistory_preserves_history_order_Impl idOf allEntries history hsub hnodup

end Navigation.DecoratorsTheorems

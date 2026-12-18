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

namespace Navigation.DecoratorsTheorems

open Navigation.DecoratorsModel

private theorem assocLookup_assocRemove_self {K V : Type} [DecidableEq K] (m : List (K × V)) (k : K) :
    assocLookup (assocRemove m k) k = none := by
  unfold assocLookup assocRemove
  induction m with
  | nil => rfl
  | cons hd tl _ =>
    by_cases h : hd.1 = k
    · simp [h]
    · simp [h]

private theorem assocLookup_assocRemove_ne {K V : Type} [DecidableEq K] (m : List (K × V))
    (k k' : K) (hne : k' ≠ k) :
    assocLookup (assocRemove m k) k' = assocLookup m k' := by
  unfold assocLookup assocRemove
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    by_cases h1 : hd.1 = k
    · have h2 : hd.1 ≠ k' := fun heq => hne (heq ▸ h1)
      have hb1 : decide (hd.1 = k) = true := decide_eq_true h1
      have hb2 : decide (hd.1 = k') = false := decide_eq_false h2
      simpa only [List.filter_cons, hb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.find?_cons, hb2] using ih
    · have hb1 : decide (hd.1 = k) = false := decide_eq_false h1
      by_cases h2 : hd.1 = k'
      · have hb2 : decide (hd.1 = k') = true := decide_eq_true h2
        simp only [List.filter_cons, hb1, Bool.not_false, ↓reduceIte, List.find?_cons, hb2]
      · have hb2 : decide (hd.1 = k') = false := decide_eq_false h2
        simpa only [List.filter_cons, hb1, Bool.not_false, ↓reduceIte, List.find?_cons, hb2] using ih

private theorem assocLookup_assocPut_self {K V : Type} [DecidableEq K] (m : List (K × V)) (k : K) (v : V) :
    assocLookup (assocPut m k v) k = some v := by
  simp [assocLookup, assocPut]

private theorem assocLookup_assocPut_ne {K V : Type} [DecidableEq K] (m : List (K × V))
    (k k' : K) (v : V) (hne : k' ≠ k) :
    assocLookup (assocPut m k v) k' = assocLookup m k' := by
  have h1 : (decide (k = k')) = false := decide_eq_false (Ne.symm hne)
  unfold assocLookup assocPut
  simp only [List.find?_cons, h1]
  exact assocLookup_assocRemove_ne m k k' hne

theorem sceneSetupDecorator_skips_when_excluded_Impl {K S : Type} [DecidableEq K]
    (slots : List (K × S)) (entriesToExclude : List K) (contentKey : K)
    (rememberedSlot? : Option S) (mkSlot : K → S)
    (hexcl : contentKey ∈ entriesToExclude) :
    sceneSetupDecorate slots entriesToExclude contentKey rememberedSlot? mkSlot =
      { rendered := false, slots := slots, usedSlot := none } := by
  simp [sceneSetupDecorate, hexcl]

theorem sceneSetupDecorator_caches_movable_slot_and_renders_when_included_Impl {K S : Type} [DecidableEq K]
    (slots : List (K × S)) (entriesToExclude : List K) (contentKey : K) (mkSlot : K → S)
    (hnotExcl : contentKey ∉ entriesToExclude) :
    let res := sceneSetupDecorate slots entriesToExclude contentKey none mkSlot
    res.rendered = true ∧
    ∃ s, res.usedSlot = some s ∧
      assocLookup res.slots contentKey = some s ∧
      (∀ s0, assocLookup slots contentKey = some s0 → s = s0 ∧ res.slots = slots) ∧
      (assocLookup slots contentKey = none → s = mkSlot contentKey) := by
  dsimp only
  unfold sceneSetupDecorate
  simp only [hnotExcl, ↓reduceIte]
  cases hlu : assocLookup slots contentKey with
  | some s0 =>
    refine ⟨rfl, s0, rfl, hlu, ?_, ?_⟩
    · intro s1 hs1
      exact ⟨Option.some.inj hs1, rfl⟩
    · intro hnone
      cases hnone
  | none =>
    refine ⟨rfl, mkSlot contentKey, rfl, assocLookup_assocPut_self slots contentKey (mkSlot contentKey), ?_, ?_⟩
    · intro s1 hs1
      cases hs1
    · intro _
      rfl

theorem sceneSetupDecorator_onPop_removes_entry_Impl {K S : Type} [DecidableEq K]
    (slots : List (K × S)) (contentKey : K) :
    assocLookup (sceneSetupOnPop slots contentKey) contentKey = none ∧
    ∀ k', k' ≠ contentKey →
      assocLookup (sceneSetupOnPop slots contentKey) k' = assocLookup slots k' :=
  ⟨assocLookup_assocRemove_self slots contentKey,
    fun k' hne => assocLookup_assocRemove_ne slots contentKey k' hne⟩

theorem backStackLifecycle_resumed_iff_in_backstack_Impl {K : Type} [DecidableEq K]
    (backStackKeys : List K) (entryKey : K) :
    (backStackMaxLifecycle backStackKeys entryKey = .resumed ↔ entryKey ∈ backStackKeys) ∧
    (backStackMaxLifecycle backStackKeys entryKey = .created ↔ entryKey ∉ backStackKeys) := by
  unfold backStackMaxLifecycle
  have hany : backStackKeys.any (fun k => decide (k = entryKey)) = true ↔ entryKey ∈ backStackKeys := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨k, hk, heq⟩
      rw [decide_eq_true_iff] at heq
      exact heq ▸ hk
    · intro hmem
      exact ⟨entryKey, hmem, decide_eq_true rfl⟩
  by_cases hmem : entryKey ∈ backStackKeys
  · have ht : backStackKeys.any (fun k => decide (k = entryKey)) = true := hany.mpr hmem
    simp [ht, hmem]
  · have hf : backStackKeys.any (fun k => decide (k = entryKey)) = false := by
      cases h : backStackKeys.any (fun k => decide (k = entryKey))
      · rfl
      · exact absurd (hany.mp h) hmem
    simp [hf, hmem]

theorem sharedEntryDecorator_uses_entry_contentKey_Impl {K E : Type} (contentKey : E → K) (entry : E) :
    (sharedEntryDecorate contentKey entry).sharedElementKey = contentKey entry ∧
    (sharedEntryDecorate contentKey entry).renderedEntry = entry :=
  ⟨rfl, rfl⟩

theorem retainedValuesDecorator_onPop_clears_key_Impl {K V : Type} [DecidableEq K]
    (registry : List (K × V)) (contentKey : K) :
    assocLookup (retainedValuesOnPop registry contentKey) contentKey = none ∧
    ∀ k', k' ≠ contentKey →
      assocLookup (retainedValuesOnPop registry contentKey) k' = assocLookup registry k' :=
  ⟨assocLookup_assocRemove_self registry contentKey,
    fun k' hne => assocLookup_assocRemove_ne registry contentKey k' hne⟩

theorem decoratedNavEntry_roundtrips_metadata_Impl {K E : Type} (idOf : E → K) (entry : E) :
    navigationEntryOf (wrapBackstackEntry idOf entry) = some entry := by
  simp [navigationEntryOf, wrapBackstackEntry, assocLookup]

private theorem foldl_assocPut_lookup_of_mem {K E : Type} [DecidableEq K]
    (xs : List (DecoratedNavEntryModel K E)) (init : List (K × DecoratedNavEntryModel K E))
    (e : DecoratedNavEntryModel K E)
    (hmem : e ∈ xs) (hnodup : (xs.map (·.contentKey)).Nodup) :
    assocLookup (xs.foldl (fun acc x => assocPut acc x.contentKey x) init) e.contentKey = some e := by
  induction xs generalizing init with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hNotInTl, hTlNodup⟩ := hnodup
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hInTl
    · clear ih
      have hNotMem : ∀ (ys : List (DecoratedNavEntryModel K E)) (acc : List (K × DecoratedNavEntryModel K E)),
          (∀ y ∈ ys, y.contentKey ≠ e.contentKey) →
          assocLookup acc e.contentKey = some e →
          assocLookup (ys.foldl (fun a y => assocPut a y.contentKey y) acc) e.contentKey = some e := by
        intro ys
        induction ys with
        | nil => intro acc _ hacc; exact hacc
        | cons y ys' ihy =>
          intro acc hall hacc
          simp only [List.foldl_cons]
          apply ihy
          · intro z hz; exact hall z (List.mem_cons_of_mem y hz)
          · have hne : e.contentKey ≠ y.contentKey := Ne.symm (hall y (List.mem_cons_self ..))
            rw [assocLookup_assocPut_ne acc y.contentKey e.contentKey y hne]
            exact hacc
      apply hNotMem tl (assocPut init e.contentKey e)
      · intro y hy heq
        exact hNotInTl (heq ▸ List.mem_map_of_mem hy)
      · exact assocLookup_assocPut_self init e.contentKey e
    · exact ih (assocPut init hd.contentKey hd) hInTl hTlNodup

theorem projectDecoratedHistory_preserves_history_order_Impl {K E : Type} [DecidableEq K]
    (idOf : E → K) (allEntries history : List E)
    (hsub : ∀ e ∈ history, e ∈ allEntries)
    (hnodup : (allEntries.map idOf).Nodup) :
    projectDecoratedHistory idOf (allEntries.map (wrapBackstackEntry idOf)) history =
      some (history.map (wrapBackstackEntry idOf)) ∧
    (history.map (wrapBackstackEntry idOf)).map navigationEntryOf = history.map some := by
  have hWrappedNodup : ((allEntries.map (wrapBackstackEntry idOf)).map (·.contentKey)).Nodup := by
    rw [List.map_map]
    exact hnodup
  have hlookup : ∀ e ∈ history,
      assocLookup (associateByContentKey (allEntries.map (wrapBackstackEntry idOf))) (idOf e) =
        some (wrapBackstackEntry idOf e) := by
    intro e he
    have hmem : wrapBackstackEntry idOf e ∈ allEntries.map (wrapBackstackEntry idOf) :=
      List.mem_map_of_mem (hsub e he)
    exact foldl_assocPut_lookup_of_mem (allEntries.map (wrapBackstackEntry idOf)) []
      (wrapBackstackEntry idOf e) hmem hWrappedNodup
  constructor
  · unfold projectDecoratedHistory
    dsimp only
    induction history with
    | nil => rfl
    | cons hd tl ih =>
      have hhd : assocLookup (associateByContentKey (allEntries.map (wrapBackstackEntry idOf))) (idOf hd) =
          some (wrapBackstackEntry idOf hd) := hlookup hd (List.mem_cons_self ..)
      have htl := ih (fun e he => hsub e (List.mem_cons_of_mem hd he))
        (fun e he => hlookup e (List.mem_cons_of_mem hd he))
      simp only [List.mapM_cons, hhd, bind, Option.bind, htl, pure, List.map_cons]
  · simp [List.map_map, Function.comp, navigationEntryOf, wrapBackstackEntry, assocLookup]

end Navigation.DecoratorsTheorems

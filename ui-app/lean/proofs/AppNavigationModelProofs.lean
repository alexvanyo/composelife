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

import models.AppNavigationModel

namespace ComposeLife.UiApp.NavigationModel

open Navigation.Model
open ComposeLife.UiSettings.Model

/-! ### Auxiliary Structural & Arithmetic Lemmas -/

private theorem backstackEntry_depth_pos {α : Type} (e : BackstackEntry α) : 1 ≤ e.depth := by
  cases e <;> simp [BackstackEntry.depth]

private theorem allIdsBelow_mono {b1 b2 : EntryId} {head : BackstackEntry AppNavDest}
    (h : AllIdsBelow b1 head) (hle : b1 ≤ b2) : AllIdsBelow b2 head := by
  intro e he
  obtain ⟨hid, htd⟩ := h e he
  exact ⟨Nat.lt_of_lt_of_le hid hle, fun cat tdId hv => Nat.lt_of_lt_of_le (htd cat tdId hv) hle⟩

private theorem allIdsBelow_of_mem {bound : EntryId} {head e : BackstackEntry AppNavDest}
    (h : AllIdsBelow bound head) (hm : e ∈ head.toChain) : AllIdsBelow bound e := by
  intro z hz
  exact h z (toChain_sub_of_mem hm z hz)

private theorem allIdsBelow_lookup_none {m : BackstackMap AppNavDest} {curId bound freshId : EntryId}
    {head : BackstackEntry AppNavDest}
    (hwf : WellFormedBackstack m curId)
    (hhead : mapLookup m curId = some head)
    (hb : AllIdsBelow bound head) (hle : bound ≤ freshId) :
    mapLookup m freshId = none := by
  cases hlk : mapLookup m freshId with
  | none => rfl
  | some e =>
    have ⟨hmem, hid⟩ := (hwf.chainMatchesMap head hhead freshId e).mp hlk
    have hlt : e.id < bound := (hb e hmem).1
    have hlt' : e.id < freshId := Nat.lt_of_lt_of_le hlt hle
    rw [hid] at hlt'
    exact absurd hlt' (Nat.lt_irrefl _)

private theorem appBackstackGrammar_of_mem {head e : BackstackEntry AppNavDest}
    (hg : AppBackstackGrammar head) (hm : e ∈ head.toChain) : AppBackstackGrammar e := by
  induction head with
  | root v eid =>
    simp only [BackstackEntry.toChain, List.mem_singleton] at hm
    subst hm
    exact hg
  | node v prev eid ih =>
    simp only [BackstackEntry.toChain, List.mem_cons] at hm
    rcases hm with rfl | hp
    · exact hg
    · exact ih hg.1 hp

private theorem navigateValueModel_ok_spec
    (m : BackstackMap AppNavDest) (curId : EntryId) (val : AppNavDest) (freshId : EntryId)
    (head : BackstackEntry AppNavDest)
    (hwf : WellFormedBackstack m curId)
    (hhead : mapLookup m curId = some head)
    (hfresh : mapLookup m freshId = none) :
    let head' : BackstackEntry AppNavDest := .node val head freshId
    let m' : BackstackMap AppNavDest := mapPut m freshId head'
    navigateValueModel m curId val freshId = .ok m' freshId ∧
    WellFormedBackstack m' freshId ∧
    mapLookup m' freshId = some head' := by
  have ⟨head0, m0, hnav, hwf0, _, _, _⟩ :=
    navigate_preserves_wellFormed m curId (fun _ => val) freshId hwf hfresh
  have hnav_def : navigateModel m curId (fun _ => val) freshId =
      .ok (mapPut m freshId (.node val head freshId)) freshId := by
    simp [navigateModel, hhead]
  rw [hnav_def] at hnav
  injection hnav with hm_eq _
  subst hm_eq
  have hlk_self : mapLookup (mapPut m freshId (.node val head freshId)) freshId =
      some (.node val head freshId) := mapLookup_mapPut_self m freshId (.node val head freshId)
  exact ⟨by simpa [navigateValueModel] using hnav_def, hwf0, hlk_self⟩

private theorem exists_matchDistance_of_mem_toChain {α : Type} (pred : BackstackEntry α → Bool)
    (head : BackstackEntry α) (h : ∃ e ∈ head.toChain, pred e = true) :
    ∃ k, matchDistance? pred head = some k := by
  induction head with
  | root v eid =>
    obtain ⟨e, he, hp⟩ := h
    simp only [BackstackEntry.toChain, List.mem_singleton] at he
    subst he
    exact ⟨0, by simp [matchDistance?, hp]⟩
  | node v prev eid ih =>
    cases hcur : pred (.node v prev eid) with
    | true => exact ⟨0, by simp [matchDistance?, hcur]⟩
    | false =>
      obtain ⟨e, he, hp⟩ := h
      simp only [BackstackEntry.toChain, List.mem_cons] at he
      rcases he with rfl | hprev
      · rw [hcur] at hp; cases hp
      · obtain ⟨d, hd⟩ := ih ⟨e, hprev, hp⟩
        exact ⟨d + 1, by simp [matchDistance?, hcur, hd]⟩

private theorem matchDistance_target_pred {α : Type} (pred : BackstackEntry α → Bool)
    (head : BackstackEntry α) (k : Nat) (target : BackstackEntry α)
    (hk : matchDistance? pred head = some k) (hget : head.toChain[k]? = some target) :
    pred target = true := by
  induction head generalizing k with
  | root v eid =>
    cases hp : pred (.root v eid) with
    | false => simp [matchDistance?, hp] at hk
    | true =>
      simp only [matchDistance?, hp, ↓reduceIte, Option.some.injEq] at hk
      subst hk
      simp only [BackstackEntry.toChain, List.getElem?_cons_zero, Option.some.injEq] at hget
      rw [← hget]
      exact hp
  | node v prev eid ih =>
    cases hp : pred (.node v prev eid) with
    | true =>
      simp only [matchDistance?, hp, ↓reduceIte, Option.some.injEq] at hk
      subst hk
      simp only [BackstackEntry.toChain, List.getElem?_cons_zero, Option.some.injEq] at hget
      rw [← hget]
      exact hp
    | false =>
      simp only [matchDistance?, hp, Bool.false_eq_true, ↓reduceIte] at hk
      cases hd : matchDistance? pred prev with
      | none => simp [hd] at hk
      | some d =>
        simp only [hd, Option.map_some, Option.some.injEq] at hk
        subst hk
        simp only [BackstackEntry.toChain, List.getElem?_cons_succ] at hget
        exact ih d hd hget

private theorem mem_drop_of_getElem? {α : Type} {l : List α} {k : Nat} {x : α}
    (h : l[k]? = some x) : x ∈ l.drop k := by
  induction l generalizing k with
  | nil => simp at h
  | cons a tl ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp
    | succ k' =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.drop_succ_cons]
      exact ih h

private theorem settings_visibility_or_true (w : WindowMetrics) (isDetailPresent : Bool) :
    (settingsIsListVisible w isDetailPresent || settingsIsDetailVisible w isDetailPresent) = true := by
  cases w with
  | mk wm hm w12 =>
    cases wm <;> cases isDetailPresent <;> rfl

private theorem projectCurrentUiDest_of_grammar (w : WindowMetrics) (head : BackstackEntry AppNavDest)
    (hg : AppBackstackGrammar head) :
    ∃ ui, projectCurrentUiDest w head = some ui ∧ ui.hasVisiblePane = true := by
  cases head with
  | root v eid =>
    dsimp only [AppBackstackGrammar] at hg
    subst hg
    exact ⟨.cellUniverse, rfl, rfl⟩
  | node v prev eid =>
    cases v with
    | cellUniverse =>
      exact ⟨.cellUniverse, rfl, rfl⟩
    | deserializationInfo rid =>
      exact ⟨.deserializationInfo rid (deserInfoIsDialog w), rfl, rfl⟩
    | fullscreenSettingsList cat tdId =>
      cases hw : w.widthAtLeastMedium with
      | true =>
        refine ⟨.fullscreenSettingsDetail cat none
            (settingsIsListVisible w false) (settingsIsDetailVisible w false) (settingsIsDialog w),
          by simp [projectCurrentUiDest, hw], ?_⟩
        exact settings_visibility_or_true w false
      | false =>
        refine ⟨.fullscreenSettingsList cat
            (settingsIsListVisible w false) (settingsIsDetailVisible w false) (settingsIsDialog w),
          by simp [projectCurrentUiDest, hw], ?_⟩
        exact settings_visibility_or_true w false
    | fullscreenSettingsDetail cat target =>
      obtain ⟨lcat, tdId, hprev⟩ := hg.2.1 cat target rfl
      refine ⟨.fullscreenSettingsDetail cat target
          (settingsIsListVisible w true) (settingsIsDetailVisible w true) (settingsIsDialog w),
        by simp [projectCurrentUiDest, hprev], ?_⟩
      exact settings_visibility_or_true w true

private theorem projectCurrentUiDest_activeSettingsCategory (w : WindowMetrics)
    (head : BackstackEntry AppNavDest) (ui : AppUiNavDest)
    (hp : projectCurrentUiDest w head = some ui) :
    ui.activeSettingsCategory? = head.value.activeSettingsCategory? := by
  cases head with
  | root v eid =>
    cases v with
    | cellUniverse =>
      simp only [projectCurrentUiDest, Option.some.injEq] at hp
      subst hp; rfl
    | deserializationInfo rid =>
      simp only [projectCurrentUiDest, Option.some.injEq] at hp
      subst hp; rfl
    | fullscreenSettingsDetail _ _ =>
      simp [projectCurrentUiDest] at hp
    | fullscreenSettingsList cat tdId =>
      cases hw : w.widthAtLeastMedium <;>
        (simp only [projectCurrentUiDest, hw, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp;
         subst hp; rfl)
  | node v prev eid =>
    cases v with
    | cellUniverse =>
      simp only [projectCurrentUiDest, Option.some.injEq] at hp
      subst hp; rfl
    | deserializationInfo rid =>
      simp only [projectCurrentUiDest, Option.some.injEq] at hp
      subst hp; rfl
    | fullscreenSettingsList cat tdId =>
      cases hw : w.widthAtLeastMedium <;>
        (simp only [projectCurrentUiDest, hw, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp;
         subst hp; rfl)
    | fullscreenSettingsDetail cat target =>
      simp only [projectCurrentUiDest] at hp
      cases hpv : prev.value <;> simp [hpv] at hp
      subst hp
      rfl

/-- Replacing the top `FullscreenSettingsList` node's category in place preserves `WellFormedBackstack`. -/
private theorem wellFormed_updateListCategory
    {m1 : BackstackMap AppNavDest} {oldCat cat : SettingsCategoryModel} {tdId targetId : EntryId}
    {prev : BackstackEntry AppNavDest}
    (hwf1 : WellFormedBackstack m1 targetId)
    (hlk1 : mapLookup m1 targetId = some (.node (.fullscreenSettingsList oldCat tdId) prev targetId)) :
    let updatedList : BackstackEntry AppNavDest := .node (.fullscreenSettingsList cat tdId) prev targetId
    let m2 : BackstackMap AppNavDest := mapPut m1 targetId updatedList
    WellFormedBackstack m2 targetId ∧ mapLookup m2 targetId = some updatedList := by
  let target : BackstackEntry AppNavDest := .node (.fullscreenSettingsList oldCat tdId) prev targetId
  let updatedList : BackstackEntry AppNavDest := .node (.fullscreenSettingsList cat tdId) prev targetId
  let m2 : BackstackMap AppNavDest := mapPut m1 targetId updatedList
  have hlk2 : mapLookup m2 targetId = some updatedList := mapLookup_mapPut_self m1 targetId updatedList
  have hwf2 : WellFormedBackstack m2 targetId := {
    noDupKeys := mapKeys_mapPut_nodup targetId updatedList hwf1.noDupKeys
    headSome := ⟨updatedList, hlk2⟩
    chainMatchesMap := by
      intro h0 hh0 k e
      rw [hlk2] at hh0
      have h0eq : updatedList = h0 := Option.some.inj hh0
      subst h0eq
      by_cases hkt : k = targetId
      · rcases hkt with rfl
        rw [hlk2]
        constructor
        · intro heq
          have he : updatedList = e := Option.some.inj heq
          subst he
          exact ⟨mem_toChain_self updatedList, rfl⟩
        · rintro ⟨hmem, heid⟩
          simp only [updatedList, BackstackEntry.toChain, List.mem_cons] at hmem
          rcases hmem with rfl | hprev
          · rfl
          · have hmem_t : e ∈ target.toChain := by
              simp only [target, BackstackEntry.toChain, List.mem_cons]
              exact Or.inr hprev
            have heq_t : e = target :=
              wellFormed_chain_ids_distinct hwf1 hlk1 hmem_t (mem_toChain_self target) heid
            subst heq_t
            exact absurd hprev (not_mem_prev_toChain (.fullscreenSettingsList oldCat tdId) prev k)
      · rw [mapLookup_mapPut_ne m1 updatedList hkt]
        rw [hwf1.chainMatchesMap target hlk1 k e]
        constructor
        · rintro ⟨hmem, heid⟩
          simp only [target, BackstackEntry.toChain, List.mem_cons] at hmem
          rcases hmem with rfl | hprev
          · exact absurd heid (Ne.symm hkt)
          · exact ⟨by simp only [updatedList, BackstackEntry.toChain, List.mem_cons]; exact Or.inr hprev, heid⟩
        · rintro ⟨hmem, heid⟩
          simp only [updatedList, BackstackEntry.toChain, List.mem_cons] at hmem
          rcases hmem with rfl | hprev
          · exact absurd heid (Ne.symm hkt)
          · exact ⟨by simp only [target, BackstackEntry.toChain, List.mem_cons]; exact Or.inr hprev, heid⟩
  }
  exact ⟨hwf2, hlk2⟩

/-- Core single-step back-press theorem when `s.canNavigateBack = true`:
    always succeeds, preserves `AppBackstackValid`, and strictly decreases `depth`. -/
private theorem step_onBackPressed_of_canNavigateBack
    (s : AppBackstackState) (w : WindowMetrics)
    (hvalid : AppBackstackValid s) (hcan : s.canNavigateBack = true) :
    ∃ s', stepAppNav s (.onBackPressed w) = some s' ∧ AppBackstackValid s' ∧ s'.depth < s.depth := by
  obtain ⟨head, hhead⟩ := hvalid.wf.headSome
  have hgram := hvalid.grammar head hhead
  have hbound := hvalid.freshBound head hhead
  have hprev_some : head.previous.isSome = true := by
    simpa [AppBackstackState.canNavigateBack, canNavigateBackModel, hhead] using hcan
  cases head with
  | root v eid =>
    simp [BackstackEntry.previous] at hprev_some
  | node v prev eid =>
    obtain ⟨uiDest, hproj, _⟩ := projectCurrentUiDest_of_grammar w (.node v prev eid) hgram
    have hpop1 := popBackstack_preserves_wellFormed s.entryMap s.currentEntryId (.node v prev eid) prev
      hvalid.wf hhead rfl
    have hpop1_ok : popBackstackModel s.entryMap s.currentEntryId = .ok (mapRemove s.entryMap eid) prev.id :=
      hpop1.1
    have hwf1 : WellFormedBackstack (mapRemove s.entryMap eid) prev.id := hpop1.2.1
    have hprev_mem : prev ∈ (BackstackEntry.node v prev eid).toChain := by
      simp only [BackstackEntry.toChain, List.mem_cons]
      exact Or.inr (mem_toChain_self prev)
    have hprev_ne : prev.id ≠ eid := by
      intro heq
      have hpeq := wellFormed_chain_ids_distinct hvalid.wf hhead hprev_mem (mem_toChain_self _) heq
      have hdep := congrArg BackstackEntry.depth hpeq
      simp only [BackstackEntry.depth] at hdep
      omega
    have hlk_prev : mapLookup (mapRemove s.entryMap eid) prev.id = some prev := by
      have h2 := hpop1.2.2.2 prev.id hprev_ne
      change mapLookup (mapRemove s.entryMap eid) prev.id = mapLookup s.entryMap prev.id at h2
      rw [h2]
      exact (hvalid.wf.chainMatchesMap (.node v prev eid) hhead prev.id prev).mpr ⟨hprev_mem, rfl⟩
    have hgram_prev : AppBackstackGrammar prev := hgram.1
    have hbound_prev : AllIdsBelow s.nextFreshId prev := allIdsBelow_of_mem hbound hprev_mem
    let s1 : AppBackstackState := {
      entryMap := mapRemove s.entryMap eid
      currentEntryId := prev.id
      nextFreshId := s.nextFreshId
    }
    have hvalid1 : AppBackstackValid s1 := {
      wf := hwf1
      grammar := by
        intro h0 hh0
        change mapLookup (mapRemove s.entryMap eid) prev.id = some h0 at hh0
        rw [hlk_prev] at hh0
        have heq := Option.some.inj hh0
        subst heq
        exact hgram_prev
      freshBound := by
        intro h0 hh0
        change mapLookup (mapRemove s.entryMap eid) prev.id = some h0 at hh0
        rw [hlk_prev] at hh0
        have heq := Option.some.inj hh0
        subst heq
        exact hbound_prev
    }
    let isDetail : Bool := match (BackstackEntry.node v prev eid).value with
      | .fullscreenSettingsDetail _ _ => true
      | _ => false
    cases hdouble : (uiDest.bothListAndDetailVisible && isDetail) with
    | false =>
      refine ⟨s1, ?_, hvalid1, ?_⟩
      · dsimp only [stepAppNav]
        rw [hcan]
        simp only [↓reduceIte, hhead, hproj, hpop1_ok]
        have hfalse : (uiDest.bothListAndDetailVisible && isDetail) = false := hdouble
        change (if (uiDest.bothListAndDetailVisible && isDetail) = true then _ else _) = some s1
        rw [hfalse]
        rfl
      · simp only [AppBackstackState.depth, s1, hlk_prev, hhead, BackstackEntry.depth]
        omega
    | true =>
      have hboth : uiDest.bothListAndDetailVisible = true := by
        cases h1 : uiDest.bothListAndDetailVisible <;> cases h2 : isDetail <;>
          simp [h1, h2] at hdouble ⊢
      have hisDetail : isDetail = true := by
        cases h1 : uiDest.bothListAndDetailVisible <;> cases h2 : isDetail <;>
          simp [h1, h2] at hdouble ⊢
      cases v with
      | cellUniverse => simp [isDetail, BackstackEntry.value] at hisDetail
      | fullscreenSettingsList _ _ => simp [isDetail, BackstackEntry.value] at hisDetail
      | deserializationInfo _ => simp [isDetail, BackstackEntry.value] at hisDetail
      | fullscreenSettingsDetail cat target =>
        obtain ⟨lcat, tdId, hprev_val⟩ := hgram.2.1 cat target rfl
        cases prev with
        | root pv peid =>
          dsimp only [AppBackstackGrammar] at hgram_prev
          dsimp only [BackstackEntry.value] at hprev_val
          rw [hgram_prev] at hprev_val
          cases hprev_val
        | node pv prev2 peid =>
          have hpop2 := popBackstack_preserves_wellFormed (mapRemove s.entryMap eid) peid
            (.node pv prev2 peid) prev2 hwf1 hlk_prev rfl
          have hpop2_ok : popBackstackModel (mapRemove s.entryMap eid) peid =
              .ok (mapRemove (mapRemove s.entryMap eid) peid) prev2.id := hpop2.1
          have hwf2 : WellFormedBackstack (mapRemove (mapRemove s.entryMap eid) peid) prev2.id := hpop2.2.1
          have hprev2_mem : prev2 ∈ (BackstackEntry.node pv prev2 peid).toChain := by
            simp only [BackstackEntry.toChain, List.mem_cons]
            exact Or.inr (mem_toChain_self prev2)
          have hprev2_ne : prev2.id ≠ peid := by
            intro heq
            have hpeq := wellFormed_chain_ids_distinct hwf1 hlk_prev hprev2_mem (mem_toChain_self _) heq
            have hdep := congrArg BackstackEntry.depth hpeq
            simp only [BackstackEntry.depth] at hdep
            omega
          have hlk_prev2 : mapLookup (mapRemove (mapRemove s.entryMap eid) peid) prev2.id = some prev2 := by
            have h2 := hpop2.2.2.2 prev2.id hprev2_ne
            change mapLookup (mapRemove (mapRemove s.entryMap eid) peid) prev2.id =
              mapLookup (mapRemove s.entryMap eid) prev2.id at h2
            rw [h2]
            exact (hwf1.chainMatchesMap (.node pv prev2 peid) hlk_prev prev2.id prev2).mpr ⟨hprev2_mem, rfl⟩
          have hgram_prev2 : AppBackstackGrammar prev2 := hgram_prev.1
          have hbound_prev2 : AllIdsBelow s.nextFreshId prev2 := allIdsBelow_of_mem hbound_prev hprev2_mem
          let s2 : AppBackstackState := {
            entryMap := mapRemove (mapRemove s.entryMap eid) peid
            currentEntryId := prev2.id
            nextFreshId := s.nextFreshId
          }
          have hvalid2 : AppBackstackValid s2 := {
            wf := hwf2
            grammar := by
              intro h0 hh0
              change mapLookup (mapRemove (mapRemove s.entryMap eid) peid) prev2.id = some h0 at hh0
              rw [hlk_prev2] at hh0
              have heq := Option.some.inj hh0
              subst heq
              exact hgram_prev2
            freshBound := by
              intro h0 hh0
              change mapLookup (mapRemove (mapRemove s.entryMap eid) peid) prev2.id = some h0 at hh0
              rw [hlk_prev2] at hh0
              have heq := Option.some.inj hh0
              subst heq
              exact hbound_prev2
          }
          refine ⟨s2, ?_, hvalid2, ?_⟩
          · dsimp only [stepAppNav]
            rw [hcan]
            simp only [↓reduceIte, hhead, hproj, hpop1_ok, BackstackEntry.value, BackstackEntry.id,
              hboth, Bool.and_self, hpop2_ok]
            rfl
          · simp only [AppBackstackState.depth, s2, hlk_prev2, hhead, BackstackEntry.depth]
            omega

private theorem repeated_back_aux (w : WindowMetrics) :
    ∀ n s, AppBackstackValid s → s.depth ≤ n →
      ∃ k ≤ s.depth - 1, ∃ sEnd,
        pressBackN w k s = some sEnd ∧
        AppBackstackValid sEnd ∧
        sEnd.depth = 1 ∧
        sEnd.canNavigateBack = false := by
  intro n
  induction n with
  | zero =>
    intro s hvalid hle
    obtain ⟨head, hhead⟩ := hvalid.wf.headSome
    have hpos := backstackEntry_depth_pos head
    simp only [AppBackstackState.depth, hhead] at hle
    omega
  | succ n' ih =>
    intro s hvalid hle
    cases hcan : s.canNavigateBack with
    | false =>
      obtain ⟨head, hhead⟩ := hvalid.wf.headSome
      have hprev_none : head.previous.isSome = false := by
        simpa [AppBackstackState.canNavigateBack, canNavigateBackModel, hhead] using hcan
      have hdepth1 : s.depth = 1 := by
        cases head with
        | root v eid => simp [AppBackstackState.depth, hhead, BackstackEntry.depth]
        | node v prev eid => simp [BackstackEntry.previous] at hprev_none
      exact ⟨0, Nat.zero_le _, s, rfl, hvalid, hdepth1, hcan⟩
    | true =>
      obtain ⟨s', hstep, hvalid', hlt⟩ := step_onBackPressed_of_canNavigateBack s w hvalid hcan
      obtain ⟨head', hhead'⟩ := hvalid'.wf.headSome
      have hpos' : 1 ≤ s'.depth := by
        simpa [AppBackstackState.depth, hhead'] using backstackEntry_depth_pos head'
      have hle' : s'.depth ≤ n' := by omega
      obtain ⟨k', hk', sEnd, hpress, hvalidEnd, hdepEnd, hcanEnd⟩ := ih s' hvalid' hle'
      refine ⟨k' + 1, by omega, sEnd, ?_, hvalidEnd, hdepEnd, hcanEnd⟩
      simp [pressBackN, hstep, hpress]

/-! ### Master Theorem Implementations -/

theorem initialAppBackstack_valid_Impl :
    AppBackstackValid initialAppBackstack ∧
    initialAppBackstack.depth = 1 ∧
    initialAppBackstack.canNavigateBack = false := by
  have hwf : WellFormedBackstack initialAppBackstack.entryMap initialAppBackstack.currentEntryId := {
    noDupKeys := by simp [initialAppBackstack, mapKeys]
    headSome := ⟨.root .cellUniverse 0, rfl⟩
    chainMatchesMap := by
      intro head hhead k e
      simp only [initialAppBackstack, mapLookup, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq] at hhead
      subst hhead
      by_cases hk : k = 0
      · subst hk
        simp [initialAppBackstack, mapLookup, BackstackEntry.toChain, BackstackEntry.id]
        constructor
        · intro he; subst he; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, _⟩; rfl
      · have hne : (0 == k) = false := beq_false_of_ne (Ne.symm hk)
        simp only [initialAppBackstack, mapLookup, List.find?_cons, hne, List.find?_nil, Option.map_none,
          BackstackEntry.toChain, List.mem_singleton]
        constructor
        · intro h; cases h
        · rintro ⟨rfl, hid⟩
          exact absurd hid (Ne.symm hk)
  }
  have hvalid : AppBackstackValid initialAppBackstack := {
    wf := hwf
    grammar := by
      intro head hhead
      simp only [initialAppBackstack, mapLookup, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq] at hhead
      subst hhead
      rfl
    freshBound := by
      intro head hhead
      simp only [initialAppBackstack, mapLookup, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq] at hhead
      subst hhead
      intro e he
      simp only [BackstackEntry.toChain, List.mem_singleton] at he
      subst he
      refine ⟨by simp [initialAppBackstack, BackstackEntry.id], ?_⟩
      intro cat tdId hv
      cases hv
  }
  exact ⟨hvalid, rfl, rfl⟩

theorem stepAppNav_preserves_valid_Impl (s : AppBackstackState) (act : AppNavAction)
    (hvalid : AppBackstackValid s) (hen : actionEnabled s act) :
    ∃ s', stepAppNav s act = some s' ∧ AppBackstackValid s' := by
  obtain ⟨head, hhead⟩ := hvalid.wf.headSome
  have hgram := hvalid.grammar head hhead
  have hbound := hvalid.freshBound head hhead
  cases act with
  | onSeeMoreSettings =>
    let listId : Nat := s.nextFreshId
    let tdId : Nat := s.nextFreshId + 1
    have hfresh : mapLookup s.entryMap listId = none :=
      allIdsBelow_lookup_none hvalid.wf hhead hbound (Nat.le_refl _)
    have ⟨hnav, hwf', hlk'⟩ := navigateValueModel_ok_spec s.entryMap s.currentEntryId
      (.fullscreenSettingsList .algorithm tdId) listId head hvalid.wf hhead hfresh
    let head' : BackstackEntry AppNavDest := .node (.fullscreenSettingsList .algorithm tdId) head listId
    let m' : BackstackMap AppNavDest := mapPut s.entryMap listId head'
    have hgram' : AppBackstackGrammar head' := by
      refine ⟨hgram, ?_, ?_⟩
      · intro cat target hv; cases hv
      · intro cat tdId' hv
        injection hv with _ htd
        subst htd
        refine ⟨Nat.ne_of_gt (Nat.lt_succ_self s.nextFreshId), ?_⟩
        intro e he heq
        have hlt : e.id < s.nextFreshId := (hbound e he).1
        have hlt2 : tdId < s.nextFreshId := by
          rw [← heq]; exact hlt
        exact absurd hlt2 (Nat.not_lt.mpr (Nat.le_succ s.nextFreshId))
    have hbound' : AllIdsBelow (s.nextFreshId + 2) head' := by
      intro e he
      simp only [head', BackstackEntry.toChain, List.mem_cons] at he
      rcases he with rfl | hprev
      · refine ⟨Nat.lt_add_of_pos_right (by decide : 0 < 2), ?_⟩
        intro cat tdId' hv
        injection hv with _ htd
        subst htd
        exact Nat.lt_succ_self (s.nextFreshId + 1)
      · exact allIdsBelow_mono hbound (Nat.le_add_right s.nextFreshId 2) e hprev
    let s' : AppBackstackState := {
      entryMap := m'
      currentEntryId := listId
      nextFreshId := s.nextFreshId + 2
    }
    have hvalid' : AppBackstackValid s' := {
      wf := hwf'
      grammar := by
        intro h0 hh0
        change mapLookup m' listId = some h0 at hh0
        rw [hlk'] at hh0
        have heq := Option.some.inj hh0
        subst heq
        exact hgram'
      freshBound := by
        intro h0 hh0
        change mapLookup m' listId = some h0 at hh0
        rw [hlk'] at hh0
        have heq := Option.some.inj hh0
        subst heq
        exact hbound'
    }
    exact ⟨s', by simp [stepAppNav, listId, tdId, hnav, s', m', head'], hvalid'⟩
  | onOpenInSettings setting =>
    let listId : Nat := s.nextFreshId
    let tdId : Nat := s.nextFreshId + 1
    let detailId : Nat := s.nextFreshId + 2
    have hfresh1 : mapLookup s.entryMap listId = none :=
      allIdsBelow_lookup_none hvalid.wf hhead hbound (Nat.le_refl _)
    have ⟨hnav1, hwf1, hlk1⟩ := navigateValueModel_ok_spec s.entryMap s.currentEntryId
      (.fullscreenSettingsList setting.category tdId) listId head hvalid.wf hhead hfresh1
    let listHead : BackstackEntry AppNavDest :=
      .node (.fullscreenSettingsList setting.category tdId) head listId
    let m1 : BackstackMap AppNavDest := mapPut s.entryMap listId listHead
    have hgram1 : AppBackstackGrammar listHead := by
      refine ⟨hgram, ?_, ?_⟩
      · intro cat target hv; cases hv
      · intro cat tdId' hv
        injection hv with _ htd
        subst htd
        refine ⟨Nat.ne_of_gt (Nat.lt_succ_self s.nextFreshId), ?_⟩
        intro e he heq
        have hlt : e.id < s.nextFreshId := (hbound e he).1
        have hlt2 : tdId < s.nextFreshId := by
          rw [← heq]; exact hlt
        exact absurd hlt2 (Nat.not_lt.mpr (Nat.le_succ s.nextFreshId))
    have hbound1 : AllIdsBelow (s.nextFreshId + 2) listHead := by
      intro e he
      simp only [listHead, BackstackEntry.toChain, List.mem_cons] at he
      rcases he with rfl | hprev
      · refine ⟨Nat.lt_add_of_pos_right (by decide : 0 < 2), ?_⟩
        intro cat tdId' hv
        injection hv with _ htd
        subst htd
        exact Nat.lt_succ_self (s.nextFreshId + 1)
      · exact allIdsBelow_mono hbound (Nat.le_add_right s.nextFreshId 2) e hprev
    have hfresh2 : mapLookup m1 detailId = none :=
      allIdsBelow_lookup_none hwf1 hlk1 hbound1 (Nat.le_refl _)
    have ⟨hnav2, hwf2, hlk2⟩ := navigateValueModel_ok_spec m1 listId
      (.fullscreenSettingsDetail setting.category (some setting)) detailId listHead hwf1 hlk1 hfresh2
    let detailHead : BackstackEntry AppNavDest :=
      .node (.fullscreenSettingsDetail setting.category (some setting)) listHead detailId
    let m2 : BackstackMap AppNavDest := mapPut m1 detailId detailHead
    have hgram2 : AppBackstackGrammar detailHead := by
      refine ⟨hgram1, ?_, ?_⟩
      · intro cat target _
        exact ⟨setting.category, tdId, rfl⟩
      · intro cat tdId' hv; cases hv
    have hbound2 : AllIdsBelow (s.nextFreshId + 3) detailHead := by
      intro e he
      simp only [detailHead, BackstackEntry.toChain, List.mem_cons] at he
      rcases he with rfl | hprev
      · refine ⟨Nat.lt_succ_self (s.nextFreshId + 2), ?_⟩
        intro cat tdId' hv; cases hv
      · exact allIdsBelow_mono hbound1 (Nat.le_succ (s.nextFreshId + 2)) e hprev
    let s2 : AppBackstackState := {
      entryMap := m2
      currentEntryId := detailId
      nextFreshId := s.nextFreshId + 3
    }
    have hvalid2 : AppBackstackValid s2 := {
      wf := hwf2
      grammar := by
        intro h0 hh0
        change mapLookup m2 detailId = some h0 at hh0
        rw [hlk2] at hh0
        have heq := Option.some.inj hh0
        subst heq
        exact hgram2
      freshBound := by
        intro h0 hh0
        change mapLookup m2 detailId = some h0 at hh0
        rw [hlk2] at hh0
        have heq := Option.some.inj hh0
        subst heq
        exact hbound2
    }
    exact ⟨s2, by simp [stepAppNav, listId, tdId, detailId, hnav1, hnav2, s2, m1, m2, listHead, detailHead],
      hvalid2⟩
  | onSettingsCategoryClicked cat =>
    obtain ⟨head0, hhead0, e0, he0, lcat0, tdId0, hv0⟩ := hen
    rw [hhead] at hhead0
    have hhead_eq : head = head0 := Option.some.inj hhead0
    subst hhead_eq
    let isList : BackstackEntry AppNavDest → Bool := fun e =>
      match e.value with
      | .fullscreenSettingsList _ _ => true
      | _ => false
    have hpred_e0 : isList e0 = true := by simp [isList, hv0]
    obtain ⟨k, hk⟩ := exists_matchDistance_of_mem_toChain isList head ⟨e0, he0, hpred_e0⟩
    have hslice := popUpTo_terminates_and_slices s.entryMap s.currentEntryId isList false head k
      hvalid.wf hhead hk
    obtain ⟨_, target, hget, hbody⟩ := hslice
    simp only [Bool.false_eq_true, ↓reduceIte] at hbody
    obtain ⟨m1, hpop_ok, hwf1, _, hdrop⟩ := hbody
    have htar_pred : isList target = true := matchDistance_target_pred isList head k target hk hget
    have htar_mem : target ∈ head.toChain := List.mem_of_getElem? hget
    have htar_drop : target ∈ head.toChain.drop k := mem_drop_of_getElem? hget
    have hlk1 : mapLookup m1 target.id = some target := hdrop target htar_drop
    have hgram_tar : AppBackstackGrammar target := appBackstackGrammar_of_mem hgram htar_mem
    have hbound_tar : AllIdsBelow s.nextFreshId target := allIdsBelow_of_mem hbound htar_mem
    cases target with
    | root tv teid =>
      dsimp only [AppBackstackGrammar] at hgram_tar
      subst hgram_tar
      simp [isList, BackstackEntry.value] at htar_pred
    | node tv prev targetId =>
      cases tv with
      | cellUniverse => simp [isList, BackstackEntry.value] at htar_pred
      | fullscreenSettingsDetail _ _ => simp [isList, BackstackEntry.value] at htar_pred
      | deserializationInfo _ => simp [isList, BackstackEntry.value] at htar_pred
      | fullscreenSettingsList oldCat tdId =>
        have ⟨htd_ne_self, htd_ne_prev⟩ := hgram_tar.2.2 oldCat tdId rfl
        have htd_lt : tdId < s.nextFreshId := (hbound_tar _ (mem_toChain_self _)).2 oldCat tdId rfl
        have htarId_lt : targetId < s.nextFreshId := (hbound_tar _ (mem_toChain_self _)).1
        let updatedList : BackstackEntry AppNavDest := .node (.fullscreenSettingsList cat tdId) prev targetId
        have hupd_eq : updateListCategoryInEntry cat (.node (.fullscreenSettingsList oldCat tdId) prev targetId) =
            updatedList := rfl
        let m2 : BackstackMap AppNavDest := mapPut m1 targetId updatedList
        have ⟨hwf2, hlk2⟩ := wellFormed_updateListCategory (cat := cat) hwf1 hlk1
        have hfresh_td : mapLookup m2 tdId = none := by
          cases hlk_td : mapLookup m2 tdId with
          | none => rfl
          | some e =>
            have ⟨hmem, hid⟩ := (hwf2.chainMatchesMap updatedList hlk2 tdId e).mp hlk_td
            simp only [updatedList, BackstackEntry.toChain, List.mem_cons] at hmem
            rcases hmem with rfl | hprev
            · exact absurd hid.symm htd_ne_self
            · exact absurd hid (htd_ne_prev e hprev)
        have ⟨hnav3, hwf3, hlk3⟩ := navigateValueModel_ok_spec m2 targetId
          (.fullscreenSettingsDetail cat none) tdId updatedList hwf2 hlk2 hfresh_td
        let detailHead : BackstackEntry AppNavDest :=
          .node (.fullscreenSettingsDetail cat none) updatedList tdId
        let m3 : BackstackMap AppNavDest := mapPut m2 tdId detailHead
        have hgram_upd : AppBackstackGrammar updatedList := by
          refine ⟨hgram_tar.1, ?_, ?_⟩
          · intro c t hv; cases hv
          · intro c td' hv
            injection hv with _ htd'
            subst htd'
            exact ⟨htd_ne_self, htd_ne_prev⟩
        have hgram3 : AppBackstackGrammar detailHead := by
          refine ⟨hgram_upd, ?_, ?_⟩
          · intro c t _
            exact ⟨cat, tdId, rfl⟩
          · intro c td' hv; cases hv
        have hbound_upd : AllIdsBelow s.nextFreshId updatedList := by
          intro e he
          simp only [updatedList, BackstackEntry.toChain, List.mem_cons] at he
          rcases he with rfl | hprev
          · refine ⟨htarId_lt, ?_⟩
            intro c td' hv
            injection hv with _ htd'
            subst htd'
            exact htd_lt
          · exact hbound_tar e (by simp only [BackstackEntry.toChain, List.mem_cons]; exact Or.inr hprev)
        have hbound3 : AllIdsBelow s.nextFreshId detailHead := by
          intro e he
          simp only [detailHead, BackstackEntry.toChain, List.mem_cons] at he
          rcases he with rfl | hprev
          · refine ⟨htd_lt, ?_⟩
            intro c td' hv; cases hv
          · exact hbound_upd e hprev
        let s3 : AppBackstackState := {
          entryMap := m3
          currentEntryId := tdId
          nextFreshId := s.nextFreshId
        }
        have hvalid3 : AppBackstackValid s3 := {
          wf := hwf3
          grammar := by
            intro h0 hh0
            change mapLookup m3 tdId = some h0 at hh0
            rw [hlk3] at hh0
            have heq := Option.some.inj hh0
            subst heq
            exact hgram3
          freshBound := by
            intro h0 hh0
            change mapLookup m3 tdId = some h0 at hh0
            rw [hlk3] at hh0
            have heq := Option.some.inj hh0
            subst heq
            exact hbound3
        }
        refine ⟨s3, ?_, hvalid3⟩
        dsimp only [stepAppNav]
        have hpop_eq : ∀ f : BackstackEntry AppNavDest → Bool,
            (∀ e, f e = isList e) → popUpToModel s.entryMap s.currentEntryId f false = .ok m1 targetId := by
          intro f hf
          have hfeq : f = isList := funext hf
          rw [hfeq]
          exact hpop_ok
        have hlk1_eq : mapLookup m1 targetId =
            some (.node (.fullscreenSettingsList oldCat tdId) prev targetId) := hlk1
        have hnav3_eq : navigateValueModel m2 targetId (.fullscreenSettingsDetail cat none) tdId =
            .ok m3 tdId := hnav3
        rw [hpop_eq _ (fun e => by dsimp only [isList]; cases e.value <;> rfl)]
        dsimp only []
        rw [hlk1_eq]
        dsimp only [BackstackEntry.value]
        rw [hupd_eq]
        change (match navigateValueModel m2 targetId (.fullscreenSettingsDetail cat none) tdId with
          | .ok m3 cur3 => some { entryMap := m3, currentEntryId := cur3, nextFreshId := s.nextFreshId }
          | .error _ => none) = some s3
        rw [hnav3_eq]
  | onViewDeserializationInfo resId =>
    let infoId : Nat := s.nextFreshId
    have hfresh : mapLookup s.entryMap infoId = none :=
      allIdsBelow_lookup_none hvalid.wf hhead hbound (Nat.le_refl _)
    have ⟨hnav, hwf', hlk'⟩ := navigateValueModel_ok_spec s.entryMap s.currentEntryId
      (.deserializationInfo resId) infoId head hvalid.wf hhead hfresh
    let head' : BackstackEntry AppNavDest := .node (.deserializationInfo resId) head infoId
    let m' : BackstackMap AppNavDest := mapPut s.entryMap infoId head'
    have hgram' : AppBackstackGrammar head' := by
      refine ⟨hgram, ?_, ?_⟩
      · intro c t hv; cases hv
      · intro c td' hv; cases hv
    have hbound' : AllIdsBelow (s.nextFreshId + 1) head' := by
      intro e he
      simp only [head', BackstackEntry.toChain, List.mem_cons] at he
      rcases he with rfl | hprev
      · refine ⟨Nat.lt_succ_self s.nextFreshId, ?_⟩
        intro c td' hv; cases hv
      · exact allIdsBelow_mono hbound (Nat.le_succ s.nextFreshId) e hprev
    let s' : AppBackstackState := {
      entryMap := m'
      currentEntryId := infoId
      nextFreshId := s.nextFreshId + 1
    }
    have hvalid' : AppBackstackValid s' := {
      wf := hwf'
      grammar := by
        intro h0 hh0
        change mapLookup m' infoId = some h0 at hh0
        rw [hlk'] at hh0
        have heq := Option.some.inj hh0
        subst heq
        exact hgram'
      freshBound := by
        intro h0 hh0
        change mapLookup m' infoId = some h0 at hh0
        rw [hlk'] at hh0
        have heq := Option.some.inj hh0
        subst heq
        exact hbound'
    }
    exact ⟨s', by simp [stepAppNav, infoId, hnav, s', m', head'], hvalid'⟩
  | onBackPressed w =>
    cases hcan : s.canNavigateBack with
    | false =>
      exact ⟨s, by simp [stepAppNav, hcan], hvalid⟩
    | true =>
      obtain ⟨s', hstep, hvalid', _⟩ := step_onBackPressed_of_canNavigateBack s w hvalid hcan
      exact ⟨s', hstep, hvalid'⟩

theorem reachable_appBackstack_valid_Impl (s : AppBackstackState)
    (hreach : AppBackstackReachable s) : AppBackstackValid s := by
  induction hreach with
  | init => exact initialAppBackstack_valid_Impl.1
  | step _ hen hstep ih =>
    obtain ⟨s', hstep', hvalid'⟩ := stepAppNav_preserves_valid_Impl _ _ ih hen
    rw [hstep] at hstep'
    have heq := Option.some.inj hstep'
    subst heq
    exact hvalid'

theorem reachable_never_empty_Impl (s : AppBackstackState)
    (hreach : AppBackstackReachable s) :
    s.depth ≥ 1 ∧ ∃ head, Navigation.Model.mapLookup s.entryMap s.currentEntryId = some head := by
  have hvalid := reachable_appBackstack_valid_Impl s hreach
  obtain ⟨head, hhead⟩ := hvalid.wf.headSome
  refine ⟨?_, head, hhead⟩
  simpa [AppBackstackState.depth, hhead] using backstackEntry_depth_pos head

theorem toUiNav_never_crashes_and_pane_visible_Impl (s : AppBackstackState)
    (head : BackstackEntry AppNavDest) (w : WindowMetrics)
    (hvalid : AppBackstackValid s)
    (hhead : mapLookup s.entryMap s.currentEntryId = some head) :
    ∃ ui, projectCurrentUiDest w head = some ui ∧ ui.hasVisiblePane = true :=
  projectCurrentUiDest_of_grammar w head (hvalid.grammar head hhead)

theorem settings_visibility_breakpoints_Impl (w : WindowMetrics) (isDetailPresent : Bool) :
    (settingsIsListVisible w isDetailPresent || settingsIsDetailVisible w isDetailPresent) = true ∧
    (w.widthAtLeastMedium = false →
      settingsIsListVisible w isDetailPresent = !settingsIsDetailVisible w isDetailPresent) ∧
    (w.widthAtLeastMedium = true →
      settingsIsListVisible w isDetailPresent = true ∧ settingsIsDetailVisible w isDetailPresent = true) := by
  cases w with
  | mk wm hm w12 =>
    cases wm <;> cases isDetailPresent <;>
      simp [settingsIsListVisible, settingsIsDetailVisible]

theorem onBackPressed_strictly_decreases_depth_Impl (s : AppBackstackState) (w : WindowMetrics)
    (hvalid : AppBackstackValid s) (hcan : s.canNavigateBack = true) :
    ∃ s', stepAppNav s (.onBackPressed w) = some s' ∧ AppBackstackValid s' ∧ s'.depth < s.depth :=
  step_onBackPressed_of_canNavigateBack s w hvalid hcan

theorem repeated_back_exits_app_bounded_Impl (s : AppBackstackState) (w : WindowMetrics)
    (hvalid : AppBackstackValid s) :
    ∃ k ≤ s.depth - 1, ∃ sEnd,
      pressBackN w k s = some sEnd ∧
      AppBackstackValid sEnd ∧
      sEnd.depth = 1 ∧
      sEnd.canNavigateBack = false :=
  repeated_back_aux w s.depth s hvalid (Nat.le_refl _)

theorem settings_navigation_reachable_from_root_Impl (setting : SettingModel) (w : WindowMetrics) :
    (∃ s1 sA headA,
      stepAppNav initialAppBackstack .onSeeMoreSettings = some s1 ∧
      stepAppNav s1 (.onSettingsCategoryClicked setting.category) = some sA ∧
      AppBackstackReachable sA ∧
      AppBackstackValid sA ∧
      mapLookup sA.entryMap sA.currentEntryId = some headA ∧
      projectCurrentUiDest w headA =
        some (.fullscreenSettingsDetail setting.category none
          (settingsIsListVisible w true) (settingsIsDetailVisible w true) (settingsIsDialog w))) ∧
    (∃ sB headB,
      stepAppNav initialAppBackstack (.onOpenInSettings setting) = some sB ∧
      AppBackstackReachable sB ∧
      AppBackstackValid sB ∧
      mapLookup sB.entryMap sB.currentEntryId = some headB ∧
      projectCurrentUiDest w headB =
        some (.fullscreenSettingsDetail setting.category (some setting)
          (settingsIsListVisible w true) (settingsIsDetailVisible w true) (settingsIsDialog w))) := by
  constructor
  · let rootE : BackstackEntry AppNavDest := .root .cellUniverse 0
    let listE1 : BackstackEntry AppNavDest := .node (.fullscreenSettingsList .algorithm 2) rootE 1
    let s1 : AppBackstackState := {
      entryMap := [(1, listE1), (0, rootE)]
      currentEntryId := 1
      nextFreshId := 3
    }
    have hstep1 : stepAppNav initialAppBackstack .onSeeMoreSettings = some s1 := rfl
    have hreach1 : AppBackstackReachable s1 :=
      AppBackstackReachable.step (act := .onSeeMoreSettings) AppBackstackReachable.init trivial hstep1
    have hen1 : actionEnabled s1 (.onSettingsCategoryClicked setting.category) :=
      ⟨listE1, rfl, listE1, mem_toChain_self listE1, .algorithm, 2, rfl⟩
    let listE2 : BackstackEntry AppNavDest := .node (.fullscreenSettingsList setting.category 2) rootE 1
    let headA : BackstackEntry AppNavDest := .node (.fullscreenSettingsDetail setting.category none) listE2 2
    let sA : AppBackstackState := {
      entryMap := [(2, headA), (1, listE2), (0, rootE)]
      currentEntryId := 2
      nextFreshId := 3
    }
    have hstepA : stepAppNav s1 (.onSettingsCategoryClicked setting.category) = some sA := rfl
    have hreachA : AppBackstackReachable sA :=
      AppBackstackReachable.step (act := .onSettingsCategoryClicked setting.category) hreach1 hen1 hstepA
    have hvalidA : AppBackstackValid sA := reachable_appBackstack_valid_Impl sA hreachA
    exact ⟨s1, sA, headA, hstep1, hstepA, hreachA, hvalidA, rfl, rfl⟩
  · let rootE : BackstackEntry AppNavDest := .root .cellUniverse 0
    let listEB : BackstackEntry AppNavDest := .node (.fullscreenSettingsList setting.category 2) rootE 1
    let headB : BackstackEntry AppNavDest :=
      .node (.fullscreenSettingsDetail setting.category (some setting)) listEB 3
    let sB : AppBackstackState := {
      entryMap := [(3, headB), (1, listEB), (0, rootE)]
      currentEntryId := 3
      nextFreshId := 4
    }
    have hstepB : stepAppNav initialAppBackstack (.onOpenInSettings setting) = some sB := rfl
    have hreachB : AppBackstackReachable sB :=
      AppBackstackReachable.step (act := .onOpenInSettings setting) AppBackstackReachable.init trivial hstepB
    have hvalidB : AppBackstackValid sB := reachable_appBackstack_valid_Impl sB hreachB
    exact ⟨sB, headB, hstepB, hreachB, hvalidB, rfl, rfl⟩

theorem window_resize_continuity_Impl (s : AppBackstackState) (head : BackstackEntry AppNavDest)
    (w1 w2 : WindowMetrics) (hvalid : AppBackstackValid s)
    (hhead : mapLookup s.entryMap s.currentEntryId = some head) :
    ∃ ui1 ui2,
      projectCurrentUiDest w1 head = some ui1 ∧
      projectCurrentUiDest w2 head = some ui2 ∧
      ui1.hasVisiblePane = true ∧
      ui2.hasVisiblePane = true ∧
      ui1.activeSettingsCategory? = ui2.activeSettingsCategory? := by
  obtain ⟨ui1, hp1, hv1⟩ := toUiNav_never_crashes_and_pane_visible_Impl s head w1 hvalid hhead
  obtain ⟨ui2, hp2, hv2⟩ := toUiNav_never_crashes_and_pane_visible_Impl s head w2 hvalid hhead
  have hc1 := projectCurrentUiDest_activeSettingsCategory w1 head ui1 hp1
  have hc2 := projectCurrentUiDest_activeSettingsCategory w2 head ui2 hp2
  exact ⟨ui1, ui2, hp1, hp2, hv1, hv2, hc1.trans hc2.symm⟩

end ComposeLife.UiApp.NavigationModel

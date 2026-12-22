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

import models.InteractiveUniverseModel
import theorems.AppNavigationModelTheorems

namespace ComposeLife.UiApp.InteractiveUniverseModel

open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiCells.Model
open ComposeLife.Algorithm.Model
open Navigation.Model

/-! ### Auxiliary Structural & Rank Lemmas -/

private theorem backstackEntry_depth_pos {α : Type} (e : BackstackEntry α) : 1 ≤ e.depth := by
  cases e <;> simp [BackstackEntry.depth]

private theorem nav_depth_pos {nav : AppBackstackState} (h : AppBackstackValid nav) :
    1 ≤ nav.depth := by
  obtain ⟨head, hhead⟩ := h.wf.headSome
  simpa [AppBackstackState.depth, hhead] using backstackEntry_depth_pos head

private theorem nav_depth_gt_one_of_canNavigateBack {nav : AppBackstackState}
    (h : AppBackstackValid nav) (hcan : nav.canNavigateBack = true) :
    1 < nav.depth := by
  obtain ⟨head, hhead⟩ := h.wf.headSome
  have hprev : head.previous.isSome = true := by
    simpa [AppBackstackState.canNavigateBack, canNavigateBackModel, hhead] using hcan
  cases head with
  | root v eid => simp [BackstackEntry.previous] at hprev
  | node v prev eid =>
    have hpos := backstackEntry_depth_pos prev
    simp only [AppBackstackState.depth, hhead, BackstackEntry.depth]
    omega

private theorem nav_depth_eq_one_of_not_canNavigateBack {nav : AppBackstackState}
    (h : AppBackstackValid nav) (hcan : nav.canNavigateBack = false) :
    nav.depth = 1 := by
  obtain ⟨head, hhead⟩ := h.wf.headSome
  have hprev : head.previous.isSome = false := by
    simpa [AppBackstackState.canNavigateBack, canNavigateBackModel, hhead] using hcan
  cases head with
  | root v eid => simp [AppBackstackState.depth, hhead, BackstackEntry.depth]
  | node v prev eid => simp [BackstackEntry.previous] at hprev

private theorem pressBackUntilExit_exits_of_rank_decrease
    (step : FullBackState → BackOutcome)
    (hstep : ∀ s, FullBackValid s →
      (backRank s > 0 → ∃ s', step s = .handled s' ∧ FullBackValid s' ∧ backRank s' < backRank s) ∧
      (backRank s = 0 → step s = .exitApp)) :
    ∀ n s, FullBackValid s → backRank s ≤ n →
      ∃ k ≤ backRank s + 1, pressBackUntilExit step k s = .exitApp := by
  intro n
  induction n with
  | zero =>
    intro s hv hle
    have hz : backRank s = 0 := by omega
    have hexit : step s = .exitApp := (hstep s hv).2 hz
    exact ⟨1, by omega, by simp [pressBackUntilExit, hexit]⟩
  | succ n' ih =>
    intro s hv hle
    by_cases hz : backRank s = 0
    · have hexit : step s = .exitApp := (hstep s hv).2 hz
      exact ⟨1, by omega, by simp [pressBackUntilExit, hexit]⟩
    · have hpos : backRank s > 0 := by omega
      obtain ⟨s', hhandled, hv', hlt⟩ := (hstep s hv).1 hpos
      obtain ⟨k', hk', hpress⟩ := ih s' hv' (by omega)
      exact ⟨k' + 1, by omega, by simp [pressBackUntilExit, hhandled, hpress]⟩

private theorem fiveLayerBackWithBackgroundPane_strictly_decreases_rank
    (s : FullBackState) (w : WindowMetrics) (hv : FullBackValid s) :
    (backRank s > 0 →
      ∃ s', stepFiveLayerBackWithBackgroundPane w s = .handled s' ∧
        FullBackValid s' ∧ backRank s' < backRank s) ∧
    (backRank s = 0 → stepFiveLayerBackWithBackgroundPane w s = .exitApp) := by
  have hcards := hv.cardsValid
  cases hc : s.cards with
  | mk isInfo isAction isTop tab =>
    rw [hc] at hcards
    cases isInfo <;> cases isAction
    · -- isInfo = false, isAction = false: all card back layers disabled; defer to nav
      cases hcan : s.nav.canNavigateBack with
      | true =>
        have hgt : 1 < s.nav.depth := nav_depth_gt_one_of_canNavigateBack hv.navValid hcan
        constructor
        · intro _
          obtain ⟨nav', hstep, hnavValid', hlt⟩ :=
            onBackPressed_strictly_decreases_depth s.nav w hv.navValid hcan
          have hpos' : 1 ≤ nav'.depth := nav_depth_pos hnavValid'
          refine ⟨{ s with nav := nav' }, ?_, ⟨hnavValid', hv.cardsValid⟩, ?_⟩
          · simp [stepFiveLayerBackWithBackgroundPane, actionCardCanNavigateBack,
              actionCardBackEnabled, infoCardBackEnabled, hc, hcan, hstep]
          · simp only [backRank, hc, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            omega
        · intro hzero
          simp only [backRank, hc, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hzero
          omega
      | false =>
        have hdep1 : s.nav.depth = 1 := nav_depth_eq_one_of_not_canNavigateBack hv.navValid hcan
        constructor
        · intro hpos
          simp only [backRank, hc, hdep1, Bool.false_or, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte] at hpos
          omega
        · intro _
          simp [stepFiveLayerBackWithBackgroundPane, actionCardCanNavigateBack,
            actionCardBackEnabled, infoCardBackEnabled, hc, hcan]
    · -- isInfo = false, isAction = true
      have htop : isTop = true := hcards.actionTop rfl
      subst htop
      cases tab with
      | speed =>
        constructor
        · intro _
          let c' : InteractiveCardsState := setIsActionCardExpanded ⟨false, true, true, .speed⟩ false
          have hvCards' : CardsValid c' := {
            mutex := by simp [c', setIsActionCardExpanded]
            infoTop := by simp [c', setIsActionCardExpanded]
            actionTop := by simp [c', setIsActionCardExpanded]
          }
          refine ⟨{ s with cards := c' }, ?_, ⟨hv.navValid, hvCards'⟩, ?_⟩
          · simp [stepFiveLayerBackWithBackgroundPane, actionCardCanNavigateBack,
              actionCardBackEnabled, hc, c']
          · simp [backRank, hc, c', setIsActionCardExpanded]
        · intro hzero
          simp [backRank, hc] at hzero
      | edit =>
        constructor
        · intro _
          let c' : InteractiveCardsState := ⟨false, true, true, .speed⟩
          have hvCards' : CardsValid c' := {
            mutex := by simp [c']
            infoTop := by simp [c']
            actionTop := by simp [c']
          }
          refine ⟨{ s with cards := c' }, ?_, ⟨hv.navValid, hvCards'⟩, ?_⟩
          · simp [stepFiveLayerBackWithBackgroundPane, actionCardCanNavigateBack,
              inlineOnBackPressed, hc, c']
          · simp [backRank, hc, c']
        · intro hzero
          simp [backRank, hc] at hzero
      | settings =>
        constructor
        · intro _
          let c' : InteractiveCardsState := ⟨false, true, true, .speed⟩
          have hvCards' : CardsValid c' := {
            mutex := by simp [c']
            infoTop := by simp [c']
            actionTop := by simp [c']
          }
          refine ⟨{ s with cards := c' }, ?_, ⟨hv.navValid, hvCards'⟩, ?_⟩
          · simp [stepFiveLayerBackWithBackgroundPane, actionCardCanNavigateBack,
              inlineOnBackPressed, hc, c']
          · simp [backRank, hc, c']
        · intro hzero
          simp [backRank, hc] at hzero
    · -- isInfo = true, isAction = false
      have htop : isTop = false := hcards.infoTop rfl
      subst htop
      constructor
      · intro _
        let c' : InteractiveCardsState := setIsInfoCardExpanded ⟨true, false, false, tab⟩ false
        have hvCards' : CardsValid c' := {
          mutex := by simp [c', setIsInfoCardExpanded]
          infoTop := by simp [c', setIsInfoCardExpanded]
          actionTop := by simp [c', setIsInfoCardExpanded]
        }
        refine ⟨{ s with cards := c' }, ?_, ⟨hv.navValid, hvCards'⟩, ?_⟩
        · simp [stepFiveLayerBackWithBackgroundPane, actionCardCanNavigateBack,
            actionCardBackEnabled, infoCardBackEnabled, hc, c']
        · simp [backRank, hc, c', setIsInfoCardExpanded]
      · intro hzero
        simp [backRank, hc] at hzero
    · -- isInfo = true, isAction = true: impossible by mutex
      exact absurd ⟨rfl, rfl⟩ hcards.mutex

/-! ### Master Theorem Implementations -/

theorem initialCardsState_valid_Impl : CardsValid initialCardsState := {
  mutex := by simp [initialCardsState]
  infoTop := by simp [initialCardsState]
  actionTop := by simp [initialCardsState]
}

theorem stepCardAction_preserves_valid_Impl (c : InteractiveCardsState) (act : CardAction)
    (h : CardsValid c) : CardsValid (stepCardAction c act) := by
  cases act with
  | expandInfo v =>
    cases v with
    | true =>
      exact {
        mutex := by simp [stepCardAction, setIsInfoCardExpanded]
        infoTop := by simp [stepCardAction, setIsInfoCardExpanded]
        actionTop := by simp [stepCardAction, setIsInfoCardExpanded]
      }
    | false =>
      exact {
        mutex := by simp [stepCardAction, setIsInfoCardExpanded]
        infoTop := by simp [stepCardAction, setIsInfoCardExpanded]
        actionTop := fun ha => h.actionTop ha
      }
  | expandAction v =>
    cases v with
    | true =>
      exact {
        mutex := by simp [stepCardAction, setIsActionCardExpanded]
        infoTop := by simp [stepCardAction, setIsActionCardExpanded]
        actionTop := by simp [stepCardAction, setIsActionCardExpanded]
      }
    | false =>
      exact {
        mutex := by simp [stepCardAction, setIsActionCardExpanded]
        infoTop := fun hi => h.infoTop hi
        actionTop := by simp [stepCardAction, setIsActionCardExpanded]
      }
  | selectTab t =>
    exact {
      mutex := h.mutex
      infoTop := h.infoTop
      actionTop := h.actionTop
    }

theorem inline_back_never_errors_when_enabled_Impl (c : InteractiveCardsState)
    (hv : CardsValid c) (hen : actionCardCanNavigateBack c = true) :
    ∃ c', inlineOnBackPressed c = some c' ∧ c'.inlineTab = .speed ∧ CardsValid c' := by
  cases htab : c.inlineTab with
  | speed =>
    simp [actionCardCanNavigateBack, htab] at hen
  | edit =>
    refine ⟨{ c with inlineTab := .speed }, ?_, rfl, ⟨hv.mutex, hv.infoTop, hv.actionTop⟩⟩
    simp [inlineOnBackPressed, htab]
  | settings =>
    refine ⟨{ c with inlineTab := .speed }, ?_, rfl, ⟨hv.mutex, hv.infoTop, hv.actionTop⟩⟩
    simp [inlineOnBackPressed, htab]

theorem backRank_bounded_Impl (s : FullBackState) (hv : FullBackValid s) :
    backRank s ≤ s.nav.depth + 1 := by
  have hpos : 1 ≤ s.nav.depth := nav_depth_pos hv.navValid
  unfold backRank
  split <;> split <;> omega

theorem fiveLayerBack_strictly_decreases_rank_Impl (s : FullBackState) (w : WindowMetrics)
    (hv : FullBackValid s) :
    (backRank s > 0 →
      ∃ s', stepFiveLayerBack w s = .handled s' ∧ FullBackValid s' ∧ backRank s' < backRank s) ∧
    (backRank s = 0 →
      stepFiveLayerBack w s = .exitApp ∧
      s.nav.depth = 1 ∧
      s.nav.canNavigateBack = false ∧
      actionCardCanNavigateBack s.cards = false ∧
      actionCardBackEnabled s.cards = false ∧
      infoCardBackEnabled s.cards = false) := by
  cases hcan : s.nav.canNavigateBack with
  | true =>
    have hgt : 1 < s.nav.depth := nav_depth_gt_one_of_canNavigateBack hv.navValid hcan
    constructor
    · intro _
      obtain ⟨nav', hstep, hnavValid', hlt⟩ :=
        onBackPressed_strictly_decreases_depth s.nav w hv.navValid hcan
      have hpos' : 1 ≤ nav'.depth := nav_depth_pos hnavValid'
      refine ⟨{ s with nav := nav' }, ?_, ⟨hnavValid', hv.cardsValid⟩, ?_⟩
      · simp [stepFiveLayerBack, hcan, hstep]
      · unfold backRank
        dsimp only []
        omega
    · intro hzero
      unfold backRank at hzero
      omega
  | false =>
    have hdep1 : s.nav.depth = 1 := nav_depth_eq_one_of_not_canNavigateBack hv.navValid hcan
    have hcards := hv.cardsValid
    cases hc : s.cards with
    | mk isInfo isAction isTop tab =>
      rw [hc] at hcards
      cases isInfo <;> cases isAction
      · -- isInfo = false, isAction = false: rank = 0, exits app
        constructor
        · intro hpos
          simp only [backRank, hdep1, hc, Bool.false_or, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte] at hpos
          omega
        · intro _
          exact ⟨by simp [stepFiveLayerBack, hcan, actionCardCanNavigateBack,
              actionCardBackEnabled, infoCardBackEnabled, hc],
            hdep1, rfl,
            by simp [actionCardCanNavigateBack],
            by simp [actionCardBackEnabled],
            by simp [infoCardBackEnabled]⟩
      · -- isInfo = false, isAction = true
        have htop : isTop = true := hcards.actionTop rfl
        subst htop
        cases tab with
        | speed =>
          constructor
          · intro _
            let c' : InteractiveCardsState := setIsActionCardExpanded ⟨false, true, true, .speed⟩ false
            have hvCards' : CardsValid c' := {
              mutex := by simp [c', setIsActionCardExpanded]
              infoTop := by simp [c', setIsActionCardExpanded]
              actionTop := by simp [c', setIsActionCardExpanded]
            }
            refine ⟨{ s with cards := c' }, ?_, ⟨hv.navValid, hvCards'⟩, ?_⟩
            · simp [stepFiveLayerBack, hcan, actionCardCanNavigateBack,
                actionCardBackEnabled, hc, c']
            · simp [backRank, hdep1, hc, c', setIsActionCardExpanded]
          · intro hzero
            simp [backRank, hdep1, hc] at hzero
        | edit =>
          constructor
          · intro _
            let c' : InteractiveCardsState := ⟨false, true, true, .speed⟩
            have hvCards' : CardsValid c' := {
              mutex := by simp [c']
              infoTop := by simp [c']
              actionTop := by simp [c']
            }
            refine ⟨{ s with cards := c' }, ?_, ⟨hv.navValid, hvCards'⟩, ?_⟩
            · simp [stepFiveLayerBack, hcan, actionCardCanNavigateBack,
                inlineOnBackPressed, hc, c']
            · simp [backRank, hdep1, hc, c']
          · intro hzero
            simp [backRank, hdep1, hc] at hzero
        | settings =>
          constructor
          · intro _
            let c' : InteractiveCardsState := ⟨false, true, true, .speed⟩
            have hvCards' : CardsValid c' := {
              mutex := by simp [c']
              infoTop := by simp [c']
              actionTop := by simp [c']
            }
            refine ⟨{ s with cards := c' }, ?_, ⟨hv.navValid, hvCards'⟩, ?_⟩
            · simp [stepFiveLayerBack, hcan, actionCardCanNavigateBack,
                inlineOnBackPressed, hc, c']
            · simp [backRank, hdep1, hc, c']
          · intro hzero
            simp [backRank, hdep1, hc] at hzero
      · -- isInfo = true, isAction = false
        have htop : isTop = false := hcards.infoTop rfl
        subst htop
        constructor
        · intro _
          let c' : InteractiveCardsState := setIsInfoCardExpanded ⟨true, false, false, tab⟩ false
          have hvCards' : CardsValid c' := {
            mutex := by simp [c', setIsInfoCardExpanded]
            infoTop := by simp [c', setIsInfoCardExpanded]
            actionTop := by simp [c', setIsInfoCardExpanded]
          }
          refine ⟨{ s with cards := c' }, ?_, ⟨hv.navValid, hvCards'⟩, ?_⟩
          · simp [stepFiveLayerBack, hcan, actionCardCanNavigateBack,
              actionCardBackEnabled, infoCardBackEnabled, hc, c']
          · simp [backRank, hdep1, hc, c', setIsInfoCardExpanded]
        · intro hzero
          simp [backRank, hdep1, hc] at hzero
      · -- isInfo = true, isAction = true: impossible by mutex
        exact absurd ⟨rfl, rfl⟩ hcards.mutex

theorem universal_fiveLayerBack_exits_bounded_Impl (s : FullBackState) (w : WindowMetrics)
    (hv : FullBackValid s) :
    ∃ k ≤ s.nav.depth + 2, pressBackUntilExit (stepFiveLayerBack w) k s = .exitApp := by
  have hstep : ∀ st, FullBackValid st →
      (backRank st > 0 →
        ∃ st', stepFiveLayerBack w st = .handled st' ∧ FullBackValid st' ∧ backRank st' < backRank st) ∧
      (backRank st = 0 → stepFiveLayerBack w st = .exitApp) := by
    intro st hst
    have h5 := fiveLayerBack_strictly_decreases_rank_Impl st w hst
    exact ⟨h5.1, fun hz => (h5.2 hz).1⟩
  have hbound : backRank s ≤ s.nav.depth + 1 := backRank_bounded_Impl s hv
  obtain ⟨k, hk, hexit⟩ :=
    pressBackUntilExit_exits_of_rank_decrease (stepFiveLayerBack w) hstep (backRank s) s hv (Nat.le_refl _)
  exact ⟨k, by omega, hexit⟩

theorem universal_fiveLayerBackWithBackgroundPane_exits_bounded_Impl
    (s : FullBackState) (w : WindowMetrics) (hv : FullBackValid s) :
    ∃ k ≤ s.nav.depth + 2,
      pressBackUntilExit (stepFiveLayerBackWithBackgroundPane w) k s = .exitApp := by
  have hstep : ∀ st, FullBackValid st →
      (backRank st > 0 →
        ∃ st', stepFiveLayerBackWithBackgroundPane w st = .handled st' ∧
          FullBackValid st' ∧ backRank st' < backRank st) ∧
      (backRank st = 0 → stepFiveLayerBackWithBackgroundPane w st = .exitApp) :=
    fun st hst => fiveLayerBackWithBackgroundPane_strictly_decreases_rank st w hst
  have hbound : backRank s ≤ s.nav.depth + 1 := backRank_bounded_Impl s hv
  obtain ⟨k, hk, hexit⟩ :=
    pressBackUntilExit_exits_of_rank_decrease
      (stepFiveLayerBackWithBackgroundPane w) hstep (backRank s) s hv (Nat.le_refl _)
  exact ⟨k, by omega, hexit⟩

theorem keyboard_actionRow_equivalence_Impl (st : UniverseEditingState) (pasteOffset : Int × Int) :
    handleKeyEvent st ⟨true, .spacebar, false⟩ pasteOffset = (true, { st with isRunning := !st.isRunning }) ∧
    handleKeyEvent st ⟨true, .keyA, true⟩ pasteOffset = (true, editingOnSelectAll st) ∧
    handleKeyEvent st ⟨true, .keyC, true⟩ pasteOffset = editingOnCopy st ∧
    handleKeyEvent st ⟨true, .keyV, true⟩ pasteOffset = (true, editingOnPaste st pasteOffset) ∧
    handleKeyEvent st ⟨true, .keyX, true⟩ pasteOffset = editingOnCut st ∧
    handleKeyEvent st ⟨true, .escape, false⟩ pasteOffset = (true, editingOnClearSelection st) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem unhandled_key_noninterference_Impl (st : UniverseEditingState) (ev : KeyEventModel)
    (pasteOffset : Int × Int) (h : isUnhandledKeyEvent ev = true) :
    handleKeyEvent st ev pasteOffset = (false, st) := by
  cases ev with
  | mk isDown key isCtrl =>
    cases isDown
    · rfl
    · cases key <;> cases isCtrl <;> simp [isUnhandledKeyEvent, handleKeyEvent] at h ⊢

theorem editing_copy_cut_applyPaste_exact_grid_Impl (st : UniverseEditingState) :
    (editingOnCopy st).2.board = st.board ∧
    (∀ tl w h, st.selection = .fixedSelectingBox tl w h → w ≠ 0 → h ≠ 0 →
      (editingOnCopy st).1 = true ∧
      (editingOnCut st).1 = true ∧
      ∀ c, ComposeLife.Algorithm.Model.gridOfCells (editingOnCut st).2.board c =
        (ComposeLife.Algorithm.Model.gridOfCells st.board c &&
          !ComposeLife.UiCells.Model.inFixedBox tl w h c)) ∧
    (∀ cells off, st.selection = .selection cells off →
      let bb := ComposeLife.Algorithm.Model.boundingBoxCells cells
      (editingOnApplyPaste st).1 = true ∧
      (editingOnApplyPaste st).2.selection = .noSelection ∧
      ∀ c, ComposeLife.Algorithm.Model.gridOfCells (editingOnApplyPaste st).2.board c =
        (ComposeLife.Algorithm.Model.gridOfCells st.board c ||
          ComposeLife.Algorithm.Model.translateGridFn (off.1 - bb.1) (off.2 - bb.2.1)
            (ComposeLife.Algorithm.Model.gridOfCells cells) c)) ∧
    (editingOnClearSelection st).selection = .noSelection ∧
    (editingOnClearSelection st).board = st.board := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · unfold editingOnCopy editingOnCopyCut
    cases st.selection with
    | fixedSelectingBox tl w h =>
      dsimp only []
      split <;> rfl
    | noSelection | transientSelectingBox | selection _ _ => rfl
  · intro tl w h hsel hw hh
    have hw' : (w != 0) = true := bne_iff_ne.mpr hw
    have hh' : (h != 0) = true := bne_iff_ne.mpr hh
    refine ⟨?_, ?_, ?_⟩
    · simp [editingOnCopy, editingOnCopyCut, hsel, hw', hh']
    · simp [editingOnCut, editingOnCopyCut, hsel, hw', hh']
    · intro c
      simp only [editingOnCut, editingOnCopyCut, hsel, hw', hh', Bool.and_self, ↓reduceIte]
      exact cutSelectedCellsModel_fixedBox_grid st.board tl w h c
  · intro cells off hsel
    dsimp only []
    refine ⟨?_, ?_, ?_⟩
    · simp [editingOnApplyPaste, hsel]
    · simp [editingOnApplyPaste, hsel]
    · intro c
      simp only [editingOnApplyPaste, hsel]
      rw [gridOfCells_union, gridOfCells_translate]

end ComposeLife.UiApp.InteractiveUniverseModel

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

import models.SceneStrategiesModel

namespace UiMobile.SceneStrategiesModel
open ComposeJvm

/-! ### `DialogSceneStrategy` & `DialogScene` Master Theorem Proofs -/

theorem dialogSceneStrategy_none_when_wrapped_none_Impl (onBack : String) :
    calculateDialogScene none onBack = .none :=
  rfl

theorem dialogSceneStrategy_wraps_iff_all_dialogable_Impl
    (wrapped : SceneModel) (onBack : String) :
    (calculateDialogScene (some wrapped) onBack =
      .dialog { key := wrapped.key, wrappedScene := wrapped, onBackButtonPressed := onBack }) ↔
    (∀ e ∈ wrapped.entries, e.isDialogableTrue = true) := by
  unfold calculateDialogScene
  cases h : wrapped.entries.all NavEntryModel.isDialogableTrue with
  | true =>
    simp only [h, ↓reduceIte, true_iff]
    exact List.all_eq_true.mp h
  | false =>
    simp only [h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
    intro hall
    have hTrue : wrapped.entries.all NavEntryModel.isDialogableTrue = true :=
      List.all_eq_true.mpr hall
    simp [h] at hTrue

theorem dialogSceneStrategy_passthrough_when_not_all_dialogable_Impl
    (wrapped : SceneModel) (onBack : String) (e : NavEntryModel)
    (he : e ∈ wrapped.entries) (hNotDialog : e.isDialogableTrue = false) :
    calculateDialogScene (some wrapped) onBack = .wrapped wrapped := by
  unfold calculateDialogScene
  have hFalse : wrapped.entries.all NavEntryModel.isDialogableTrue = false := by
    cases h : wrapped.entries.all NavEntryModel.isDialogableTrue with
    | false => rfl
    | true =>
      have hall := List.all_eq_true.mp h
      have hTrue := hall e he
      simp [hNotDialog] at hTrue
  simp [hFalse]

theorem dialogScene_overlaidEntries_eq_previousEntries_Impl (s : DialogSceneModel) :
    s.overlaidEntries = s.previousEntries ∧ s.previousEntries = s.wrappedScene.previousEntries :=
  ⟨rfl, rfl⟩

theorem dialogScene_entries_eq_wrapped_Impl (s : DialogSceneModel) :
    s.entries = s.wrappedScene.entries :=
  rfl

theorem dialogScene_clears_shared_transition_scope_Impl
    (onBack : String) (wrappedNodes : List UiNode) :
    UiNode.existsNode
      (fun
        | .custom "PlatformEdgeToEdgeDialog" props _ cs =>
          props.contains ("onDismissRequest", onBack) &&
          UiNode.existsNode
            (fun
              | .custom "SharedTransitionLayout" _ _ inner =>
                inner.any (fun
                  | .custom "CompositionLocalProvider" lp _ body =>
                    lp.contains ("LocalSharedTransitionScope", "null") &&
                    body.length == wrappedNodes.length
                  | _ => false)
              | _ => false)
            cs
        | _ => false)
      (dialogSceneContentUi onBack wrappedNodes) = true := by
  simp [dialogSceneContentUi, UiNode.existsNode, UiNode.allNodes, UiNode.allNodesList, UiNode.allNodesOne]

theorem dialogScene_equals_refl_Impl (s : DialogSceneModel) :
    s.equals s = true := by
  simp [DialogSceneModel.equals]

/-! ### `ListDetailSceneStrategy` & `ListDetailPaneScene` Master Theorem Proofs -/

private theorem getLast?_append_singleton {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).getLast? = some x := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      simpa using ih

private theorem getLast?_append_pair {α : Type} (xs : List α) (x y : α) :
    (xs ++ [x, y]).getLast? = some y := by
  have h : xs ++ [x, y] = (xs ++ [x]) ++ [y] := by simp [List.append_assoc]
  rw [h]
  exact getLast?_append_singleton (xs ++ [x]) y

theorem listDetailSceneStrategy_none_when_too_short_Impl
    (entries : List NavEntryModel) (onBack : String) (hLen : entries.length < 2) :
    calculateListDetailScene entries onBack = none := by
  unfold calculateListDetailScene
  cases hLast : entries.getLast? with
  | none => rfl
  | some detailEntry =>
    simp only
    by_cases hd : detailEntry.isVisibleDetail = true
    · simp [hd, hLen]
    · have hdF : detailEntry.isVisibleDetail = false := Bool.eq_false_iff.mpr hd
      simp [hdF]

theorem listDetailSceneStrategy_none_when_detail_hidden_Impl
    (prefixEntries : List NavEntryModel) (detailEntry : NavEntryModel) (onBack : String)
    (hHidden : detailEntry.isVisibleDetail = false) :
    calculateListDetailScene (prefixEntries ++ [detailEntry]) onBack = none := by
  unfold calculateListDetailScene
  rw [getLast?_append_singleton]
  simp [hHidden]

theorem listDetailSceneStrategy_none_when_list_hidden_Impl
    (prefixEntries : List NavEntryModel) (listEntry detailEntry : NavEntryModel) (onBack : String)
    (hHidden : listEntry.isVisibleList = false) :
    calculateListDetailScene (prefixEntries ++ [listEntry, detailEntry]) onBack = none := by
  unfold calculateListDetailScene
  have hLast : (prefixEntries ++ [listEntry, detailEntry]).getLast? = some detailEntry :=
    getLast?_append_pair prefixEntries listEntry detailEntry
  have hLen : (prefixEntries ++ [listEntry, detailEntry]).length = prefixEntries.length + 2 := by
    simp
  have hIdx : (prefixEntries ++ [listEntry, detailEntry])[prefixEntries.length]? = some listEntry := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  rw [hLast]
  simp only
  by_cases hd : detailEntry.isVisibleDetail = true
  · have hNotLt : ¬((prefixEntries ++ [listEntry, detailEntry]).length < 2) := by omega
    have hSub : (prefixEntries ++ [listEntry, detailEntry]).length - 2 = prefixEntries.length := by omega
    simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNotLt, hSub, hIdx]
    simp [hHidden]
  · have hdF : detailEntry.isVisibleDetail = false := Bool.eq_false_iff.mpr hd
    simp [hdF]

theorem listDetailSceneStrategy_pairs_last_two_and_drops_two_Impl
    (prefixEntries : List NavEntryModel) (listEntry detailEntry : NavEntryModel) (onBack : String)
    (hList : listEntry.isVisibleList = true) (hDetail : detailEntry.isVisibleDetail = true) :
    calculateListDetailScene (prefixEntries ++ [listEntry, detailEntry]) onBack =
      some
        { key := listEntry.contentKey
          listEntry := listEntry
          detailEntry := detailEntry
          previousEntries := prefixEntries
          onBackButtonPressed := onBack } := by
  unfold calculateListDetailScene dropLastEntries
  have hLast : (prefixEntries ++ [listEntry, detailEntry]).getLast? = some detailEntry :=
    getLast?_append_pair prefixEntries listEntry detailEntry
  have hLen : (prefixEntries ++ [listEntry, detailEntry]).length = prefixEntries.length + 2 := by
    simp
  have hNotLt : ¬((prefixEntries ++ [listEntry, detailEntry]).length < 2) := by omega
  have hSub : (prefixEntries ++ [listEntry, detailEntry]).length - 2 = prefixEntries.length := by omega
  have hIdx : (prefixEntries ++ [listEntry, detailEntry])[prefixEntries.length]? = some listEntry := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  have hTake : (prefixEntries ++ [listEntry, detailEntry]).take prefixEntries.length = prefixEntries := by
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  rw [hLast]
  simp only [hDetail, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNotLt, hSub, hIdx]
  simp [hList, hTake]

theorem listDetailPaneScene_entries_eq_pair_Impl (s : ListDetailPaneSceneModel) :
    s.entries = [s.listEntry, s.detailEntry] :=
  rfl

theorem listDetailPaneScene_disables_internal_size_animation_Impl
    (showList showDetail : Bool) (onBack detailKey : String)
    (listNodes detailNodes : List UiNode) :
    UiNode.existsNode
      (fun
        | .custom "ListDetailPaneScaffold" props _ cs =>
          props.contains ("showList", if showList then "true" else "false") &&
          props.contains ("showDetail", if showDetail then "true" else "false") &&
          props.contains ("onBackButtonPressed", onBack) &&
          UiNode.existsNode
            (fun
              | .custom "AnimatedContent" acProps _ _ =>
                acProps.contains ("targetState", s!"Single({detailKey})") &&
                acProps.contains ("contentKey", detailKey) &&
                acProps.contains ("animateInternalContentSizeChanges", "false") &&
                acProps.contains ("label", "ListDetailPaneScene AnimatedContent")
              | _ => false)
            cs
        | _ => false)
      (listDetailPaneSceneContentUi showList showDetail onBack detailKey listNodes detailNodes) = true := by
  simp [listDetailPaneSceneContentUi, UiNode.existsNode, UiNode.allNodes,
    UiNode.allNodesList, UiNode.allNodesOne]

theorem listDetailPaneScene_equals_refl_Impl (s : ListDetailPaneSceneModel) :
    s.equals s = true := by
  simp [ListDetailPaneSceneModel.equals]

end UiMobile.SceneStrategiesModel

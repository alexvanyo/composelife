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
import proofs.SceneStrategiesModelProofs

namespace UiMobile.SceneStrategiesModel
open ComposeJvm

theorem dialogSceneStrategy_none_when_wrapped_none (onBack : String) :
    calculateDialogScene none onBack = .none :=
  dialogSceneStrategy_none_when_wrapped_none_Impl onBack

theorem dialogSceneStrategy_wraps_iff_all_dialogable
    (wrapped : SceneModel) (onBack : String) :
    (calculateDialogScene (some wrapped) onBack =
      .dialog { key := wrapped.key, wrappedScene := wrapped, onBackButtonPressed := onBack }) ↔
    (∀ e ∈ wrapped.entries, e.isDialogableTrue = true) :=
  dialogSceneStrategy_wraps_iff_all_dialogable_Impl wrapped onBack

theorem dialogSceneStrategy_passthrough_when_not_all_dialogable
    (wrapped : SceneModel) (onBack : String) (e : NavEntryModel)
    (he : e ∈ wrapped.entries) (hNotDialog : e.isDialogableTrue = false) :
    calculateDialogScene (some wrapped) onBack = .wrapped wrapped :=
  dialogSceneStrategy_passthrough_when_not_all_dialogable_Impl wrapped onBack e he hNotDialog

theorem dialogScene_overlaidEntries_eq_previousEntries (s : DialogSceneModel) :
    s.overlaidEntries = s.previousEntries ∧ s.previousEntries = s.wrappedScene.previousEntries :=
  dialogScene_overlaidEntries_eq_previousEntries_Impl s

theorem dialogScene_entries_eq_wrapped (s : DialogSceneModel) :
    s.entries = s.wrappedScene.entries :=
  dialogScene_entries_eq_wrapped_Impl s

theorem dialogScene_clears_shared_transition_scope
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
      (dialogSceneContentUi onBack wrappedNodes) = true :=
  dialogScene_clears_shared_transition_scope_Impl onBack wrappedNodes

theorem dialogScene_equals_refl (s : DialogSceneModel) :
    s.equals s = true :=
  dialogScene_equals_refl_Impl s

theorem listDetailSceneStrategy_none_when_too_short
    (entries : List NavEntryModel) (onBack : String) (hLen : entries.length < 2) :
    calculateListDetailScene entries onBack = none :=
  listDetailSceneStrategy_none_when_too_short_Impl entries onBack hLen

theorem listDetailSceneStrategy_none_when_detail_hidden
    (prefixEntries : List NavEntryModel) (detailEntry : NavEntryModel) (onBack : String)
    (hHidden : detailEntry.isVisibleDetail = false) :
    calculateListDetailScene (prefixEntries ++ [detailEntry]) onBack = none :=
  listDetailSceneStrategy_none_when_detail_hidden_Impl prefixEntries detailEntry onBack hHidden

theorem listDetailSceneStrategy_none_when_list_hidden
    (prefixEntries : List NavEntryModel) (listEntry detailEntry : NavEntryModel) (onBack : String)
    (hHidden : listEntry.isVisibleList = false) :
    calculateListDetailScene (prefixEntries ++ [listEntry, detailEntry]) onBack = none :=
  listDetailSceneStrategy_none_when_list_hidden_Impl prefixEntries listEntry detailEntry onBack hHidden

theorem listDetailSceneStrategy_pairs_last_two_and_drops_two
    (prefixEntries : List NavEntryModel) (listEntry detailEntry : NavEntryModel) (onBack : String)
    (hList : listEntry.isVisibleList = true) (hDetail : detailEntry.isVisibleDetail = true) :
    calculateListDetailScene (prefixEntries ++ [listEntry, detailEntry]) onBack =
      some
        { key := listEntry.contentKey
          listEntry := listEntry
          detailEntry := detailEntry
          previousEntries := prefixEntries
          onBackButtonPressed := onBack } :=
  listDetailSceneStrategy_pairs_last_two_and_drops_two_Impl prefixEntries listEntry detailEntry onBack hList hDetail

theorem listDetailPaneScene_entries_eq_pair (s : ListDetailPaneSceneModel) :
    s.entries = [s.listEntry, s.detailEntry] :=
  listDetailPaneScene_entries_eq_pair_Impl s

theorem listDetailPaneScene_disables_internal_size_animation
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
      (listDetailPaneSceneContentUi showList showDetail onBack detailKey listNodes detailNodes) = true :=
  listDetailPaneScene_disables_internal_size_animation_Impl
    showList showDetail onBack detailKey listNodes detailNodes

theorem listDetailPaneScene_equals_refl (s : ListDetailPaneSceneModel) :
    s.equals s = true :=
  listDetailPaneScene_equals_refl_Impl s

end UiMobile.SceneStrategiesModel

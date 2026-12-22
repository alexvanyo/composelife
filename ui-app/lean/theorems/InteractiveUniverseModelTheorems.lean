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
import proofs.InteractiveUniverseModelProofs

namespace ComposeLife.UiApp.InteractiveUniverseModel

open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiCells.Model
open ComposeLife.Algorithm.Model

theorem initialCardsState_valid : CardsValid initialCardsState :=
  initialCardsState_valid_Impl

theorem stepCardAction_preserves_valid (c : InteractiveCardsState) (act : CardAction)
    (h : CardsValid c) : CardsValid (stepCardAction c act) :=
  stepCardAction_preserves_valid_Impl c act h

theorem inline_back_never_errors_when_enabled (c : InteractiveCardsState)
    (hv : CardsValid c) (hen : actionCardCanNavigateBack c = true) :
    ∃ c', inlineOnBackPressed c = some c' ∧ c'.inlineTab = .speed ∧ CardsValid c' :=
  inline_back_never_errors_when_enabled_Impl c hv hen

theorem backRank_bounded (s : FullBackState) (hv : FullBackValid s) :
    backRank s ≤ s.nav.depth + 1 :=
  backRank_bounded_Impl s hv

theorem fiveLayerBack_strictly_decreases_rank (s : FullBackState) (w : WindowMetrics)
    (hv : FullBackValid s) :
    (backRank s > 0 →
      ∃ s', stepFiveLayerBack w s = .handled s' ∧ FullBackValid s' ∧ backRank s' < backRank s) ∧
    (backRank s = 0 →
      stepFiveLayerBack w s = .exitApp ∧
      s.nav.depth = 1 ∧
      s.nav.canNavigateBack = false ∧
      actionCardCanNavigateBack s.cards = false ∧
      actionCardBackEnabled s.cards = false ∧
      infoCardBackEnabled s.cards = false) :=
  fiveLayerBack_strictly_decreases_rank_Impl s w hv

theorem universal_fiveLayerBack_exits_bounded (s : FullBackState) (w : WindowMetrics)
    (hv : FullBackValid s) :
    ∃ k ≤ s.nav.depth + 2, pressBackUntilExit (stepFiveLayerBack w) k s = .exitApp :=
  universal_fiveLayerBack_exits_bounded_Impl s w hv

theorem universal_fiveLayerBackWithBackgroundPane_exits_bounded
    (s : FullBackState) (w : WindowMetrics) (hv : FullBackValid s) :
    ∃ k ≤ s.nav.depth + 2,
      pressBackUntilExit (stepFiveLayerBackWithBackgroundPane w) k s = .exitApp :=
  universal_fiveLayerBackWithBackgroundPane_exits_bounded_Impl s w hv

theorem keyboard_actionRow_equivalence (st : UniverseEditingState) (pasteOffset : Int × Int) :
    handleKeyEvent st ⟨true, .spacebar, false⟩ pasteOffset = (true, { st with isRunning := !st.isRunning }) ∧
    handleKeyEvent st ⟨true, .keyA, true⟩ pasteOffset = (true, editingOnSelectAll st) ∧
    handleKeyEvent st ⟨true, .keyC, true⟩ pasteOffset = editingOnCopy st ∧
    handleKeyEvent st ⟨true, .keyV, true⟩ pasteOffset = (true, editingOnPaste st pasteOffset) ∧
    handleKeyEvent st ⟨true, .keyX, true⟩ pasteOffset = editingOnCut st ∧
    handleKeyEvent st ⟨true, .escape, false⟩ pasteOffset = (true, editingOnClearSelection st) :=
  keyboard_actionRow_equivalence_Impl st pasteOffset

theorem unhandled_key_noninterference (st : UniverseEditingState) (ev : KeyEventModel)
    (pasteOffset : Int × Int) (h : isUnhandledKeyEvent ev = true) :
    handleKeyEvent st ev pasteOffset = (false, st) :=
  unhandled_key_noninterference_Impl st ev pasteOffset h

theorem editing_copy_cut_applyPaste_exact_grid (st : UniverseEditingState) :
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
    (editingOnClearSelection st).board = st.board :=
  editing_copy_cut_applyPaste_exact_grid_Impl st

end ComposeLife.UiApp.InteractiveUniverseModel

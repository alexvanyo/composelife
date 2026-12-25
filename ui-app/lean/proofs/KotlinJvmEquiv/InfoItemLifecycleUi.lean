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

import proofs.KotlinJvmEquiv.InfoItemSkipFFUi
import proofs.KotlinJvmEquiv.InfoItemSkipFTUi
import proofs.KotlinJvmEquiv.InfoItemSkipTFUi
import proofs.KotlinJvmEquiv.InfoItemSkipTTUi

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open UiApp.InfoItemUiModel
open ComposeJvm

/-- UI Theorem 4: Recomposition skipping soundness — recomposing `InfoItem` with unchanged inputs
    (`$changed = 0`, `$default = 0`) skips via `skipToGroupEnd` and emits no nodes, while toggling
    `isEditing` does not skip and re-emits the updated tree. -/
theorem infoItem_skipping_soundness (isEditing isChecked : Bool) (labelText : String) :
    ∃ st1 st2 st3,
      Jvm.runJvmRes (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
        CellUniverseInfoItemKt_InfoItem_prog
        (infoInitState isEditing isChecked labelText) =
        some (.unit, st1) ∧
      Jvm.runJvmRes (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
        CellUniverseInfoItemKt_InfoItem_prog
        (infoInitState isEditing isChecked labelText (beginRecomposeHeap st1.heap) st1.jvmHeap) =
        some (.unit, st2) ∧
      st2.heap.skipped = true ∧
      st2.heap.rootNodes = [] ∧
      Jvm.runJvmRes (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
        CellUniverseInfoItemKt_InfoItem_prog
        (infoInitState (!isEditing) isChecked labelText (beginRecomposeHeap st2.heap) st2.jvmHeap) =
        some (.unit, st3) ∧
      st3.heap.skipped = false ∧
      st3.heap.rootNodes = infoItemUi (!isEditing) isChecked labelText := by
  have heval : infoRunThreePass isEditing isChecked labelText =
      some (.unit, .unit, .unit, true, [], false, infoItemUi (!isEditing) isChecked labelText) := by
    cases isEditing <;> cases isChecked
    · exact infoRunThreePass_ff labelText
    · exact infoRunThreePass_ft labelText
    · exact infoRunThreePass_tf labelText
    · exact infoRunThreePass_tt labelText
  unfold infoRunThreePass at heval
  dsimp only at heval ⊢
  cases h1 : Jvm.runJvmResFast (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
      CellUniverseInfoItemKt_InfoItem_prog 0 CellUniverseInfoItemKt_InfoItem_prog
      (infoInitState isEditing isChecked labelText) with
  | none => simp [h1] at heval
  | some p1 =>
    rcases p1 with ⟨r1, st1⟩
    simp only [h1] at heval
    cases h2 : Jvm.runJvmResFast (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
        CellUniverseInfoItemKt_InfoItem_prog 0 CellUniverseInfoItemKt_InfoItem_prog
        (infoInitState isEditing isChecked labelText (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => simp [h2] at heval
    | some p2 =>
      rcases p2 with ⟨r2, st2⟩
      simp only [h2] at heval
      cases h3 : Jvm.runJvmResFast (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
          CellUniverseInfoItemKt_InfoItem_prog 0 CellUniverseInfoItemKt_InfoItem_prog
          (infoInitState (!isEditing) isChecked labelText (beginRecomposeHeap st2.heap) st2.jvmHeap) with
      | none => simp [h3] at heval
      | some p3 =>
        rcases p3 with ⟨r3, st3⟩
        simp only [h3, Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl, hsk2, hrn2, hsk3, hrn3⟩
        exact ⟨st1, st2, st3,
          Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl h1,
          Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl h2,
          hsk2, hrn2,
          Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl h3,
          hsk3, hrn3⟩

end UiApp.KotlinJvmVerification

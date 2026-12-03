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

import SessionValueDefs
import models.SessionValueHolderModel

namespace SessionValue.HolderTheorems

open SessionValue.HolderModel

theorem removeStaleUpdates_head_current_Impl {α : Type} (info : LocalSessionInfo)
    (xs : List (SessionValue α × SessionValue α)) :
    match removeStaleUpdates info xs with
    | [] => True
    | p :: _ => info.isCurrentSessionUpdate p.2 = true := by
  induction xs with
  | nil => simp [removeStaleUpdates]
  | cons p ps ih =>
    unfold removeStaleUpdates
    cases h : info.isCurrentSessionUpdate p.2
    · exact ih
    · simp [h]

theorem removeStaleUpdates_idempotent_Impl {α : Type} (info : LocalSessionInfo)
    (xs : List (SessionValue α × SessionValue α)) :
    removeStaleUpdates info (removeStaleUpdates info xs) = removeStaleUpdates info xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [removeStaleUpdates]
    cases h : info.isCurrentSessionUpdate p.2
    · simpa [h] using ih
    · simp [removeStaleUpdates, h]

theorem removeStaleUpdates_length_le_Impl {α : Type} (info : LocalSessionInfo)
    (xs : List (SessionValue α × SessionValue α)) :
    (removeStaleUpdates info xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [removeStaleUpdates]
  | cons p ps ih =>
    unfold removeStaleUpdates
    cases info.isCurrentSessionUpdate p.2
    · exact Nat.le_succ_of_le ih
    · exact Nat.le_refl _

theorem removeStaleUpdates_eq_pruneStaleUpdates_Impl {α : Type} (info : LocalSessionInfo)
    (xs : List (SessionValue α × SessionValue α)) :
    removeStaleUpdates info xs = SessionValue.pruneStaleUpdates info xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    unfold removeStaleUpdates SessionValue.pruneStaleUpdates
    cases h : info.isCurrentSessionUpdate p.2 with
    | true => simp [h, List.dropWhile]
    | false =>
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.dropWhile, Bool.not_false]
      exact ih

theorem mappedSessionValue_id_Impl {α : Type} (sv : SessionValue α) :
    mappedSessionValue sv id = sv := by
  cases sv
  rfl

theorem mappedSessionValue_comp_Impl {α β γ : Type} (sv : SessionValue α)
    (f : α → β) (g : β → γ) :
    mappedSessionValue (mappedSessionValue sv f) g = mappedSessionValue sv (g ∘ f) := by
  cases sv
  rfl

end SessionValue.HolderTheorems

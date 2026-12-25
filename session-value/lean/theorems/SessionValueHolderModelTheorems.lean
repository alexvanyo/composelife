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
import proofs.SessionValueHolderModelProofs

namespace SessionValue.HolderTheorems

open SessionValue.HolderModel

theorem removeStaleUpdates_head_current {α : Type} (info : LocalSessionInfo)
    (xs : List (SessionValue α × SessionValue α)) :
    match removeStaleUpdates info xs with
    | [] => True
    | p :: _ => info.isCurrentSessionUpdate p.2 = true :=
  removeStaleUpdates_head_current_Impl info xs

theorem removeStaleUpdates_idempotent {α : Type} (info : LocalSessionInfo)
    (xs : List (SessionValue α × SessionValue α)) :
    removeStaleUpdates info (removeStaleUpdates info xs) = removeStaleUpdates info xs :=
  removeStaleUpdates_idempotent_Impl info xs

theorem removeStaleUpdates_length_le {α : Type} (info : LocalSessionInfo)
    (xs : List (SessionValue α × SessionValue α)) :
    (removeStaleUpdates info xs).length ≤ xs.length :=
  removeStaleUpdates_length_le_Impl info xs

theorem removeStaleUpdates_eq_pruneStaleUpdates {α : Type} (info : LocalSessionInfo)
    (xs : List (SessionValue α × SessionValue α)) :
    removeStaleUpdates info xs = SessionValue.pruneStaleUpdates info xs :=
  removeStaleUpdates_eq_pruneStaleUpdates_Impl info xs

theorem mappedSessionValue_id {α : Type} (sv : SessionValue α) :
    mappedSessionValue sv id = sv :=
  mappedSessionValue_id_Impl sv

theorem mappedSessionValue_comp {α β γ : Type} (sv : SessionValue α)
    (f : α → β) (g : β → γ) :
    mappedSessionValue (mappedSessionValue sv f) g = mappedSessionValue sv (g ∘ f) :=
  mappedSessionValue_comp_Impl sv f g

end SessionValue.HolderTheorems

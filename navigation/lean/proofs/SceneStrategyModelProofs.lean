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

import models.SceneStrategyModel

namespace Navigation.SceneTheorems

open Navigation.SceneModel

theorem thenStrategy_assoc_Impl {E S : Type} (a b c : List E → Option S) (entries : List E) :
    thenStrategy (thenStrategy a b) c entries = thenStrategy a (thenStrategy b c) entries := by
  unfold thenStrategy
  cases a entries <;> rfl

theorem thenStrategy_shortCircuit_Impl {E S : Type} (a b : List E → Option S) (entries : List E) (s : S)
    (h : a entries = some s) :
    thenStrategy a b entries = some s := by
  simp [thenStrategy, h]

private theorem dropLast_append_getLast_aux {α : Type} :
    ∀ (xs : List α) (h : xs ≠ []), xs.dropLast ++ [xs.getLast h] = xs
  | [], h => absurd rfl h
  | [_], _ => rfl
  | x :: y :: rest, _ => by
    simp [List.dropLast, List.getLast, dropLast_append_getLast_aux (y :: rest) (by simp)]

theorem singlePaneCalculate_partition_Impl {K E : Type} (contentKey : E → K) (entries : List E)
    (scene : SinglePaneSceneModel K E) (h : singlePaneCalculate contentKey entries = some scene) :
    scene.previousEntries ++ scene.entries = entries := by
  unfold singlePaneCalculate at h
  cases hlast : entries.getLast? with
  | none => simp [hlast] at h
  | some last =>
    simp [hlast] at h
    subst h
    have hne : entries ≠ [] := by
      intro hempty; subst hempty; simp at hlast
    have heq : entries.getLast hne = last := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      exact Option.some.inj hlast
    simpa [SinglePaneSceneModel.entries, heq] using dropLast_append_getLast_aux entries hne

theorem calculateWithFallback_primary_Impl {E S : Type} (s : List E → Option S)
    (fallback : List E → S) (entries : List E) (scene : S) (h : s entries = some scene) :
    calculateWithFallback s fallback entries = scene := by
  simp [calculateWithFallback, h]

theorem calculateWithFallback_none_Impl {E S : Type} (s : List E → Option S)
    (fallback : List E → S) (entries : List E) (h : s entries = none) :
    calculateWithFallback s fallback entries = fallback entries := by
  simp [calculateWithFallback, h]

end Navigation.SceneTheorems

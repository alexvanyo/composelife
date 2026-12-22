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

namespace SessionValue.Model

/-- Pure core Lean model of `com.alexvanyo.composelife.sessionvalue.SessionValue<T>`,
    exported without compiler-plugin dependencies so upper modules can import it cleanly. -/
structure SessionValueModel (α : Type u) where
  sessionId : Nat
  valueId : Nat
  value : α
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `SessionValue.map`, preserving `sessionId` and `valueId`. -/
def SessionValueModel.map {α : Type u} {β : Type v}
    (sv : SessionValueModel α) (f : α → β) : SessionValueModel β :=
  { sessionId := sv.sessionId, valueId := sv.valueId, value := f sv.value }

theorem SessionValueModel.map_id {α : Type u} (sv : SessionValueModel α) :
    sv.map id = sv := by
  cases sv
  rfl

theorem SessionValueModel.map_comp {α : Type u} {β : Type v} {γ : Type w}
    (sv : SessionValueModel α) (f : α → β) (g : β → γ) :
    (sv.map f).map g = sv.map (g ∘ f) := rfl

theorem SessionValueModel.map_sessionId {α : Type u} {β : Type v}
    (sv : SessionValueModel α) (f : α → β) :
    (sv.map f).sessionId = sv.sessionId := rfl

theorem SessionValueModel.map_valueId {α : Type u} {β : Type v}
    (sv : SessionValueModel α) (f : α → β) :
    (sv.map f).valueId = sv.valueId := rfl

theorem SessionValueModel.map_value {α : Type u} {β : Type v}
    (sv : SessionValueModel α) (f : α → β) :
    (sv.map f).value = f sv.value := rfl

end SessionValue.Model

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

import models.PreferencesModel

namespace Preferences.Theorems

open Preferences.Model

theorem roundRectangle_roundtrip_Impl (r : RoundRectangleModel) :
    resolveRoundRectangle (some r) = r := rfl

theorem touchToolConfig_roundtrip_Impl (t : ToolConfigModel) :
    resolveTouchToolConfig t.toProto = t := by
  cases t <;> rfl

theorem stylusOrMouseToolConfig_roundtrip_Impl (t : ToolConfigModel) :
    resolveStylusOrMouseToolConfig t.toProto = t := by
  cases t <;> rfl

theorem algorithm_roundtrip_Impl (a : AlgorithmTypeModel) :
    resolveAlgorithm a.toProto = a := by
  cases a <;> rfl

theorem currentShapeType_roundtrip_Impl (c : CurrentShapeTypeModel) :
    resolveCurrentShapeType c.toProto = c := by
  cases c <;> rfl

theorem darkThemeConfig_roundtrip_Impl (d : DarkThemeConfigModel) :
    resolveDarkThemeConfig d.toProto = d := by
  cases d <;> rfl

theorem quickAccessSetting_roundtrip_Impl (q : QuickAccessSettingModel) :
    resolveQuickAccessSetting q.toProto = some q := by
  cases q <;> rfl

theorem casUpdate_none_Impl {α : Type} [DecidableEq α] (oldVal newVal : α) :
    casUpdate oldVal none newVal = newVal := rfl

theorem casUpdate_match_Impl {α : Type} [DecidableEq α] (oldVal newVal : α) :
    casUpdate oldVal (some oldVal) newVal = newVal := by
  simp [casUpdate]

theorem casUpdate_mismatch_Impl {α : Type} [DecidableEq α] (oldVal exp newVal : α) (h : exp ≠ oldVal) :
    casUpdate oldVal (some exp) newVal = oldVal := by
  simp [casUpdate, h]

theorem updateQuickAccessList_add_mem_Impl (xs : List QuickAccessSettingProtoModel)
    (q : QuickAccessSettingModel) :
    (updateQuickAccessList xs true q).contains q.toProto = true := by
  unfold updateQuickAccessList
  by_cases h : q.toProto ∈ xs <;> simp [h]

theorem updateQuickAccessList_remove_not_mem_Impl (xs : List QuickAccessSettingProtoModel)
    (q : QuickAccessSettingModel) :
    (updateQuickAccessList xs false q).contains q.toProto = false := by
  unfold updateQuickAccessList
  simp

end Preferences.Theorems

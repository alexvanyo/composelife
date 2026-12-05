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
import proofs.PreferencesModelProofs

namespace Preferences.Theorems

open Preferences.Model

theorem roundRectangle_roundtrip (r : RoundRectangleModel) :
    resolveRoundRectangle (some r) = r :=
  roundRectangle_roundtrip_Impl r

theorem touchToolConfig_roundtrip (t : ToolConfigModel) :
    resolveTouchToolConfig t.toProto = t :=
  touchToolConfig_roundtrip_Impl t

theorem stylusOrMouseToolConfig_roundtrip (t : ToolConfigModel) :
    resolveStylusOrMouseToolConfig t.toProto = t :=
  stylusOrMouseToolConfig_roundtrip_Impl t

theorem algorithm_roundtrip (a : AlgorithmTypeModel) :
    resolveAlgorithm a.toProto = a :=
  algorithm_roundtrip_Impl a

theorem currentShapeType_roundtrip (c : CurrentShapeTypeModel) :
    resolveCurrentShapeType c.toProto = c :=
  currentShapeType_roundtrip_Impl c

theorem darkThemeConfig_roundtrip (d : DarkThemeConfigModel) :
    resolveDarkThemeConfig d.toProto = d :=
  darkThemeConfig_roundtrip_Impl d

theorem quickAccessSetting_roundtrip (q : QuickAccessSettingModel) :
    resolveQuickAccessSetting q.toProto = some q :=
  quickAccessSetting_roundtrip_Impl q

theorem casUpdate_none {α : Type} [DecidableEq α] (oldVal newVal : α) :
    casUpdate oldVal none newVal = newVal :=
  casUpdate_none_Impl oldVal newVal

theorem casUpdate_match {α : Type} [DecidableEq α] (oldVal newVal : α) :
    casUpdate oldVal (some oldVal) newVal = newVal :=
  casUpdate_match_Impl oldVal newVal

theorem casUpdate_mismatch {α : Type} [DecidableEq α] (oldVal exp newVal : α) (h : exp ≠ oldVal) :
    casUpdate oldVal (some exp) newVal = oldVal :=
  casUpdate_mismatch_Impl oldVal exp newVal h

theorem updateQuickAccessList_add_mem (xs : List QuickAccessSettingProtoModel)
    (q : QuickAccessSettingModel) :
    (updateQuickAccessList xs true q).contains q.toProto = true :=
  updateQuickAccessList_add_mem_Impl xs q

theorem updateQuickAccessList_remove_not_mem (xs : List QuickAccessSettingProtoModel)
    (q : QuickAccessSettingModel) :
    (updateQuickAccessList xs false q).contains q.toProto = false :=
  updateQuickAccessList_remove_not_mem_Impl xs q

end Preferences.Theorems

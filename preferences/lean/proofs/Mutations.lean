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

namespace Preferences.Mutations

open Preferences.Model

theorem unknown_tool_defaults_distinct :
    resolveTouchToolConfig .unknown = .pan ∧ resolveStylusOrMouseToolConfig .unknown = .draw := by
  decide +kernel

/-- Mutant: skipping the CAS equality check unconditionally overwrites `oldVal`. -/
def mutantCasAlwaysOverwrite {α : Type} (_oldVal : α) (_expected : Option α) (newVal : α) : α :=
  newVal

theorem mutantCasAlwaysOverwrite_violates_mismatch :
    mutantCasAlwaysOverwrite (1 : Nat) (some 2) 3 ≠ 1 := by
  decide +kernel

/-- Mutant: swapping `hashLife` and `naive` in `resolveAlgorithm` breaks roundtrip bijection. -/
def mutantResolveAlgorithmSwap : AlgorithmProtoModel → AlgorithmTypeModel
  | .unknown | .default | .hashLife => .naive
  | .leanHashLife => .leanHashLife
  | .flatLeanHashLife => .flatLeanHashLife
  | .naive => .hashLife

theorem mutantResolveAlgorithmSwap_violates_roundtrip :
    mutantResolveAlgorithmSwap AlgorithmTypeModel.hashLife.toProto ≠ .hashLife := by
  decide +kernel

/-- Mutant: swapping `dark` and `light` in `resolveDarkThemeConfig` breaks roundtrip bijection. -/
def mutantResolveDarkThemeSwap : DarkThemeConfigProtoModel → DarkThemeConfigModel
  | .unknown | .system => .followSystem
  | .dark => .light
  | .light => .dark

theorem mutantResolveDarkThemeSwap_violates_roundtrip :
    mutantResolveDarkThemeSwap DarkThemeConfigModel.dark.toProto ≠ .dark := by
  decide +kernel

/-- Mutant: swapping `pan` and `draw` in `resolveTouchToolConfig` breaks roundtrip bijection. -/
def mutantResolveTouchToolSwap : ToolConfigProtoModel → ToolConfigModel
  | .unknown | .pan => .draw
  | .draw => .pan
  | .erase => .erase
  | .select => .select
  | .none => .none

theorem mutantResolveTouchToolSwap_violates_roundtrip :
    mutantResolveTouchToolSwap ToolConfigModel.pan.toProto ≠ .pan := by
  decide +kernel

/-- Mutant: dropping `cellStatePruningPeriod` to `none` in `resolveQuickAccessSetting` breaks roundtrip. -/
def mutantResolveQuickAccessDrop : QuickAccessSettingProtoModel → Option QuickAccessSettingModel
  | .cellStatePruningPeriod => none
  | q => resolveQuickAccessSetting q

theorem mutantResolveQuickAccessDrop_violates_roundtrip :
    mutantResolveQuickAccessDrop QuickAccessSettingModel.cellStatePruningPeriod.toProto ≠
      some .cellStatePruningPeriod := by
  decide +kernel

/-- Mutant: mapping `.unknown` to `some .algorithmImplementation` violates unknown filtering. -/
def mutantResolveQuickAccessUnknown : QuickAccessSettingProtoModel → Option QuickAccessSettingModel
  | .unknown => some .algorithmImplementation
  | q => resolveQuickAccessSetting q

theorem mutantResolveQuickAccessUnknown_violates_unknown_none :
    mutantResolveQuickAccessUnknown .unknown ≠ none := by
  decide +kernel

/-- Mutant: using `0.0f` instead of `1.0f` for default `RoundRectangle.sizeFraction`. -/
def mutantDefaultRoundRectangle : RoundRectangleModel :=
  { sizeFraction := Float32.ofBits 0, cornerFraction := Float32.ofBits 0 }

theorem mutantDefaultRoundRectangle_violates_default :
    mutantDefaultRoundRectangle ≠ defaultRoundRectangle := by
  decide +kernel

end Preferences.Mutations

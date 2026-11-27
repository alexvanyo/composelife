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

end Preferences.Mutations

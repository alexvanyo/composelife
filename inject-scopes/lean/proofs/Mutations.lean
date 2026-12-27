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

import models.InjectScopesModel

namespace InjectScopes.Mutations
open InjectScopes.Model

/-- Non-vacuity witness: binding both nullable and non-null `WindowState` alongside a `Clipboard`
through the Metro factories yields distinct outputs matching the input `UiGraphArgumentsModel`. -/
theorem desktop_ui_bindings_nonvacuous :
    let p1 : UiGraphArgumentsProvider := { get := { windowState := some 7, clipboard := 42 } }
    let p2 : UiGraphArgumentsProvider := { get := { windowState := none, clipboard := 99 } }
    invokeBindWindowStateFactory (createBindWindowStateFactory p1) = some 7 ∧
    invokeBindClipboardFactory (createBindClipboardFactory p1) = 42 ∧
    invokeBindWindowStateFactory (createBindWindowStateFactory p2) = none ∧
    invokeBindClipboardFactory (createBindClipboardFactory p2) = 99 := by
  decide +kernel

/-- Mutant 1: `bindWindowState` always returning `none` violates `bindWindowState_preserves_some`. -/
def mutantBindWindowStateAlwaysNone (_args : UiGraphArgumentsModel) : Option Nat := none

theorem mutantBindWindowStateAlwaysNone_violates_preserves_some :
    mutantBindWindowStateAlwaysNone { windowState := some 1, clipboard := 2 } ≠ some 1 := by
  decide +kernel

/-- Mutant 2: `bindClipboard` returning a constant `0` violates `bindClipboard_returns_clipboard`. -/
def mutantBindClipboardConstZero (_args : UiGraphArgumentsModel) : Nat := 0

theorem mutantBindClipboardConstZero_violates_clipboard :
    mutantBindClipboardConstZero { windowState := none, clipboard := 5 } ≠ 5 := by
  decide +kernel

end InjectScopes.Mutations

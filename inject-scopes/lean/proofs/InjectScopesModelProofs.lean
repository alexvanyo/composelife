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

namespace InjectScopes
open InjectScopes.Model

theorem appScope_ne_uiScope_Impl :
    DiScope.appScope ≠ DiScope.uiScope := by
  decide +kernel

theorem bindWindowState_preserves_none_Impl (clip : Nat) :
    bindWindowState { windowState := none, clipboard := clip } = none := rfl

theorem bindWindowState_preserves_some_Impl (ws clip : Nat) :
    bindWindowState { windowState := some ws, clipboard := clip } = some ws := rfl

theorem bindClipboard_returns_clipboard_Impl (args : UiGraphArgumentsModel) :
    bindClipboard args = args.clipboard := rfl

theorem bindWindowState_factory_matches_binding_Impl (p : UiGraphArgumentsProvider) :
    invokeBindWindowStateFactory (createBindWindowStateFactory p) = bindWindowState p.get := rfl

theorem bindClipboard_factory_matches_binding_Impl (p : UiGraphArgumentsProvider) :
    invokeBindClipboardFactory (createBindClipboardFactory p) = bindClipboard p.get := rfl

theorem desktopUiBindingsInvariant_holds_Impl (p : UiGraphArgumentsProvider) :
    DesktopUiBindingsInvariant p :=
  ⟨rfl, rfl⟩

end InjectScopes

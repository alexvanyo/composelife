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
import proofs.InjectScopesModelProofs

namespace InjectScopes
open InjectScopes.Model

theorem appScope_ne_uiScope :
    DiScope.appScope ≠ DiScope.uiScope :=
  appScope_ne_uiScope_Impl

theorem bindWindowState_preserves_none (clip : Nat) :
    bindWindowState { windowState := none, clipboard := clip } = none :=
  bindWindowState_preserves_none_Impl clip

theorem bindWindowState_preserves_some (ws clip : Nat) :
    bindWindowState { windowState := some ws, clipboard := clip } = some ws :=
  bindWindowState_preserves_some_Impl ws clip

theorem bindClipboard_returns_clipboard (args : UiGraphArgumentsModel) :
    bindClipboard args = args.clipboard :=
  bindClipboard_returns_clipboard_Impl args

theorem bindWindowState_factory_matches_binding (p : UiGraphArgumentsProvider) :
    invokeBindWindowStateFactory (createBindWindowStateFactory p) = bindWindowState p.get :=
  bindWindowState_factory_matches_binding_Impl p

theorem bindClipboard_factory_matches_binding (p : UiGraphArgumentsProvider) :
    invokeBindClipboardFactory (createBindClipboardFactory p) = bindClipboard p.get :=
  bindClipboard_factory_matches_binding_Impl p

theorem desktopUiBindingsInvariant_holds (p : UiGraphArgumentsProvider) :
    DesktopUiBindingsInvariant p :=
  desktopUiBindingsInvariant_holds_Impl p

end InjectScopes

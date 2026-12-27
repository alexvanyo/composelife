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

namespace InjectScopes.Model

/-- Dependency-injection scope markers in `:inject-scopes`. -/
inductive DiScope where
  | appScope
  | uiScope
  deriving DecidableEq, Repr, Inhabited

/-- Abstract desktop `UiGraphArguments` carrying an optional `WindowState` handle and a required
`Clipboard` handle. -/
structure UiGraphArgumentsModel where
  windowState : Option Nat
  clipboard : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Model of `DesktopUiBindings.Companion.bindWindowState(uiGraphArguments)`. -/
def bindWindowState (args : UiGraphArgumentsModel) : Option Nat :=
  args.windowState

/-- Model of `DesktopUiBindings.Companion.bindClipboard(uiGraphArguments)`. -/
def bindClipboard (args : UiGraphArgumentsModel) : Nat :=
  args.clipboard

/-- Model of a Metro `Provider<UiGraphArguments>` wrapping a pure supplier. -/
structure UiGraphArgumentsProvider where
  get : UiGraphArgumentsModel
  deriving DecidableEq, Repr, Inhabited

/-- Model of `DesktopUiBindings$Companion$BindWindowStateMetroFactory`. -/
structure BindWindowStateFactoryModel where
  uiGraphArguments : UiGraphArgumentsProvider
  deriving DecidableEq, Repr, Inhabited

/-- Model of `DesktopUiBindings$Companion$BindClipboardMetroFactory`. -/
structure BindClipboardFactoryModel where
  uiGraphArguments : UiGraphArgumentsProvider
  deriving DecidableEq, Repr, Inhabited

/-- Factory creation for `BindWindowStateMetroFactory.create(provider)`. -/
def createBindWindowStateFactory (p : UiGraphArgumentsProvider) : BindWindowStateFactoryModel :=
  { uiGraphArguments := p }

/-- Factory creation for `BindClipboardMetroFactory.create(provider)`. -/
def createBindClipboardFactory (p : UiGraphArgumentsProvider) : BindClipboardFactoryModel :=
  { uiGraphArguments := p }

/-- Factory invocation for `BindWindowStateMetroFactory.invoke()`. -/
def invokeBindWindowStateFactory (f : BindWindowStateFactoryModel) : Option Nat :=
  bindWindowState f.uiGraphArguments.get

/-- Factory invocation for `BindClipboardMetroFactory.invoke()`. -/
def invokeBindClipboardFactory (f : BindClipboardFactoryModel) : Nat :=
  bindClipboard f.uiGraphArguments.get

/-- Structural resolution invariant: Metro factories for `DesktopUiBindings` preserve the exact
`windowState` and `clipboard` projections of the provided `UiGraphArguments`. -/
def DesktopUiBindingsInvariant (p : UiGraphArgumentsProvider) : Prop :=
  invokeBindWindowStateFactory (createBindWindowStateFactory p) = p.get.windowState ∧
  invokeBindClipboardFactory (createBindClipboardFactory p) = p.get.clipboard

end InjectScopes.Model

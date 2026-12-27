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

import Jvm.Semantics
import ComposeLife.InjectScopes.Model

namespace ComposeLife.InjectScopes.Contract

open InjectScopes.Model

/-- Exact JVM class, method, and descriptor strings for `:inject-scopes`. -/
def uiScopeClass : String := "com/alexvanyo/composelife/scopes/UiScope"
def applicationGraphClass : String := "com/alexvanyo/composelife/scopes/ApplicationGraph"
def applicationGraphArgumentsClass : String :=
  "com/alexvanyo/composelife/scopes/ApplicationGraphArguments"
def uiGraphClass : String := "com/alexvanyo/composelife/scopes/UiGraph"
def uiGraphArgumentsClass : String := "com/alexvanyo/composelife/scopes/UiGraphArguments"
def desktopUiBindingsClass : String := "com/alexvanyo/composelife/scopes/DesktopUiBindings"
def desktopUiBindingsCompanionClass : String :=
  "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion"
def bindClipboardFactoryClass : String :=
  "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindClipboardMetroFactory"
def bindWindowStateFactoryClass : String :=
  "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindWindowStateMetroFactory"
def bindWindowStateMethod : String := "bindWindowState"
def bindWindowStateDesc : String :=
  "(Lcom/alexvanyo/composelife/scopes/UiGraphArguments;)Landroidx/compose/ui/window/WindowState;"
def bindClipboardMethod : String := "bindClipboard"
def bindClipboardDesc : String :=
  "(Lcom/alexvanyo/composelife/scopes/UiGraphArguments;)Landroidx/compose/ui/platform/Clipboard;"

/-- Cross-module assume-guarantee contract for `:inject-scopes` desktop UI bindings exported to
downstream modules (`:desktop-app`, `:ui-app`, etc.):
- `bindWindowStateProjects`: `DesktopUiBindings.Companion.bindWindowState(args)` returns the exact
  nullable `windowState` from `args`.
- `bindClipboardProjects`: `DesktopUiBindings.Companion.bindClipboard(args)` returns the exact
  `clipboard` from `args`.
- `windowStateFactorySound`: `BindWindowStateMetroFactory.invoke()` invokes the wrapped provider
  and returns its `windowState`.
- `clipboardFactorySound`: `BindClipboardMetroFactory.invoke()` invokes the wrapped provider and
  returns its `clipboard`.

Discharged against compiled `:inject-scopes` JVM bytecode in
`inject-scopes/lean/proofs/KotlinJvmEquiv.lean`. -/
structure InjectScopesCalleeContract {Ext : Type}
    (encodeWindowState : Option Nat → Jvm.JvmVal Ext)
    (encodeClipboard : Nat → Jvm.JvmVal Ext)
    (invokeBindWindowState : UiGraphArgumentsModel → Option (Jvm.JvmVal Ext))
    (invokeBindClipboard : UiGraphArgumentsModel → Option (Jvm.JvmVal Ext))
    (invokeWindowStateFactory : UiGraphArgumentsModel → Option (Jvm.JvmVal Ext))
    (invokeClipboardFactory : UiGraphArgumentsModel → Option (Jvm.JvmVal Ext)) : Prop where
  bindWindowStateProjects :
    ∀ args, invokeBindWindowState args = some (encodeWindowState args.windowState)
  bindClipboardProjects :
    ∀ args, invokeBindClipboard args = some (encodeClipboard args.clipboard)
  windowStateFactorySound :
    ∀ args, invokeWindowStateFactory args = some (encodeWindowState args.windowState)
  clipboardFactorySound :
    ∀ args, invokeClipboardFactory args = some (encodeClipboard args.clipboard)

end ComposeLife.InjectScopes.Contract

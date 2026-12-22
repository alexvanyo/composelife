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

import ComposeLife.UiApp.Contract
import ComposeLife.UiMobile.Model
import ComposeLife.Preferences.Model

namespace ComposeLife.DesktopApp.Model

open ResourceState.Model
open Preferences.Model
open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiApp.InteractiveUniverseModel
open ComposeLife.UiApp.MasterModel
open ComposeLife.UiApp.Contract

/-- Runtime state of the Desktop `ApplicationScope` window host in `desktop-app/Main.kt`. -/
structure DesktopHostState where
  exited : Bool
  appGraphClosed : Bool
  uiGraphClosed : Bool
  appUpdatablesLaunched : Bool
  uiUpdatablesLaunched : Bool
  windowTitle : String
  deriving DecidableEq, Repr, Inhabited

/-- Initial active desktop host state after `main()` enters `application { Window(...) { ... } }`. -/
def initialDesktopHostState : DesktopHostState where
  exited := false
  appGraphClosed := false
  uiGraphClosed := false
  appUpdatablesLaunched := true
  uiUpdatablesLaunched := true
  windowTitle := "ComposeLife"

/-- Layer-5 fallback action installed by `Main.kt` into
    `NavigationEventDispatcher(onBackCompletedFallback = { currentExitApplication() })`
    and `Window(onCloseRequest = currentExitApplication)`. -/
def desktopExitApplication (h : DesktopHostState) : DesktopHostState :=
  { h with exited := true }

/-- `DisposableEffect` cleanup invoked when `Window` / `application` disposes. -/
def desktopDisposeGraphs (h : DesktopHostState) : DesktopHostState :=
  { h with uiGraphClosed := true, appGraphClosed := true }

/-- Combined desktop application state coupling the Layer 1–4 `:ui-app` `FullBackState` with the
    Layer 5 `:desktop-app` `DesktopHostState`. -/
structure DesktopFullState where
  host : DesktopHostState
  app : FullBackState
  deriving DecidableEq, Repr

/-- Single system back press on Desktop: runs `:ui-app`'s 5-layer back handler stack and, when
    Layer 1–4 fall through (`.exitApp`), invokes Layer 5 `desktopExitApplication`. -/
def stepDesktopBack (w : WindowMetrics) (ds : DesktopFullState) : DesktopFullState :=
  if ds.host.exited then
    ds
  else
    match stepFiveLayerBack w ds.app with
    | .handled app' => { ds with app := app' }
    | .exitApp => { ds with host := desktopExitApplication ds.host }
    | .crashed => ds

/-- Iterates `stepDesktopBack` `k` times. -/
def pressDesktopBackN (w : WindowMetrics) : Nat → DesktopFullState → DesktopFullState
  | 0, ds => ds
  | k + 1, ds => pressDesktopBackN w k (stepDesktopBack w ds)

/-- Theme selection wired by `Main.kt`: `ComposeLifeTheme(shouldUseDarkTheme())`. -/
def desktopThemeDark (prefsRes : ResourceState LoadedPreferencesModel) (systemDark : Bool) : Bool :=
  match prefsRes with
  | .success prefs =>
    match prefs.darkThemeConfig with
    | .followSystem => systemDark
    | .dark => true
    | .light => false
  | .loading | .failure _ => systemDark

end ComposeLife.DesktopApp.Model

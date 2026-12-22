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

import ComposeLife.ResourceState.Model
import ComposeLife.Preferences.Model
import ComposeLife.Navigation.Model
import ComposeLife.Algorithm.Model
import ComposeLife.Database.Model
import ComposeLife.UiSettings.Model
import ComposeLife.UiCells.Model
import ComposeLife.UiApp.NavigationModel
import ComposeLife.UiApp.InteractiveUniverseModel
import ComposeLife.UiApp.AppSettingsE2EModel
import ComposeLife.UiApp.AppSimulationE2EModel

namespace ComposeLife.UiApp.MasterModel

open ResourceState.Model
open Preferences.Model
open Navigation.Model
open ComposeLife.Algorithm.Model
open Database.Model
open ComposeLife.UiSettings.Model
open ComposeLife.UiCells.Model
open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiApp.InteractiveUniverseModel
open ComposeLife.UiApp.AppSettingsE2EModel
open ComposeLife.UiApp.AppSimulationE2EModel

/-- Top-level `ComposeLifeAppState` phase produced by `rememberComposeLifeAppState`. -/
inductive ComposeLifeAppPhase where
  | errorLoadingPreferences
  | loadingPreferences
  | loadedPreferences (prefs : LoadedPreferencesModel) (initialBack : FullBackState)
  deriving DecidableEq, Repr, Inhabited

/-- Pure specification of `rememberComposeLifeAppState`: total dispatch over
    `ResourceState<LoadedComposeLifePreferences>`. -/
def resolveComposeLifeAppPhase
    (res : ResourceState LoadedPreferencesModel) : ComposeLifeAppPhase :=
  match res with
  | .failure _ => .errorLoadingPreferences
  | .loading => .loadingPreferences
  | .success prefs => .loadedPreferences prefs ⟨initialAppBackstack, initialCardsState⟩

/-- Crossfade `contentKey` function in `ComposeLifeAppUi`: maps the 3 sealed `ComposeLifeAppState`
    subtypes to `{0, 1, 2}` (`ErrorLoadingPreferences -> 0`, `LoadedPreferences -> 1`,
    `LoadingPreferences -> 2`). -/
def appPhaseContentKey : ComposeLifeAppPhase → Nat
  | .errorLoadingPreferences => 0
  | .loadedPreferences _ _ => 1
  | .loadingPreferences => 2

/-- Top-level `ComposeLifeAppUi` rendering branch dispatched inside `transition.Crossfade`. -/
inductive AppUiBranch where
  | emptyError
  | loadingIndicator
  | drawnLoadedUi (prefs : LoadedPreferencesModel) (clipUsingWindowShape : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Pure specification of `ComposeLifeAppUi` Crossfade body:
    - `ErrorLoadingPreferences` renders `Unit` (`emptyError`),
    - `LoadingPreferences` renders centered `CircularProgressIndicator`,
    - `LoadedPreferences` calls `ReportDrawn()` and renders `ComposeLifeAppUiWithLoadedPreferences`
      forwarding `clipUsingWindowShape = prefs.enableWindowShapeClipping`. -/
def resolveAppUiBranch : ComposeLifeAppPhase → AppUiBranch
  | .errorLoadingPreferences => .emptyError
  | .loadingPreferences => .loadingIndicator
  | .loadedPreferences prefs _ => .drawnLoadedUi prefs prefs.enableWindowShapeClipping

/-- Process-death surrogate round-trip model for an `AppBackstackState` entry map:
    each `AppNavDest` survives surrogate encoding/decoding verbatim. -/
def appNavDestSurrogateRoundTrip (d : AppNavDest) : AppNavDest :=
  match d with
  | .cellUniverse => .cellUniverse
  | .fullscreenSettingsList cat detailId => .fullscreenSettingsList cat detailId
  | .fullscreenSettingsDetail cat scroll => .fullscreenSettingsDetail cat scroll
  | .deserializationInfo id => .deserializationInfo id

/-- Total startup state combining `ComposeLifeAppPhase` and `CellUniversePanePhase`. -/
structure WholeAppStartupSummary where
  appPhase : ComposeLifeAppPhase
  uiBranch : AppUiBranch
  panePhase : CellUniversePanePhase
  deriving DecidableEq, Repr

/-- Pure whole-app cold-start summary given preference resource state and optional autosaved
    cell state in `:database`. -/
def resolveWholeAppStartup
    (prefsRes : ResourceState LoadedPreferencesModel)
    (retainedInitial : Option CellGrid)
    (retainedTemporal : Option ColdStartTemporalState) : WholeAppStartupSummary :=
  let phase := resolveComposeLifeAppPhase prefsRes
  { appPhase := phase
    uiBranch := resolveAppUiBranch phase
    panePhase := resolvePanePhase retainedInitial retainedTemporal }

end ComposeLife.UiApp.MasterModel

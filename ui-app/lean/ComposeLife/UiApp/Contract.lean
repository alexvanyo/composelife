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
import ComposeLife.UiApp.ComposeLifeAppMasterModel

namespace ComposeLife.UiApp.Contract

open ResourceState.Model
open Preferences.Model
open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiApp.InteractiveUniverseModel
open ComposeLife.UiApp.MasterModel

/-- Exact JVM class & method signatures for `:ui-app`'s top-level `ComposeLifeAppUi` entry points
    called by `:desktop-app`'s `Main.kt`. -/
def composeLifeAppUiClass : String := "com/alexvanyo/composelife/ui/app/ComposeLifeAppUi"
def composeLifeAppKtClass : String := "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt"
def composeLifeAppGeneratedCallablesClass : String :=
  "com/alexvanyo/composelife/ui/app/__GENERATED__CALLABLES__Kt"
def composeLifeAppUiMethod : String := "ComposeLifeAppUi"
def composeLifeAppUiWithLoadedPrefsMethod : String := "ComposeLifeAppUiWithLoadedPreferences"

/-- Behavioral contract exported by `:ui-app` for `:desktop-app` (zero stubs!):
    summarizes the Layer 1–4 bounded-exit invariant and total startup phase safety already
    discharged in `:ui-app`'s `ComposeLifeAppMasterTheorems` and `ComposeLifeAppEntryEquiv`. -/
structure UiAppEntryContract where
  fiveLayerExitBounded :
    ∀ (s : FullBackState) (w : WindowMetrics),
      AppBackstackReachable s.nav →
      CardsValid s.cards →
      AppBackstackValid s.nav ∧
      s.nav.depth ≥ 1 ∧
      ∃ k ≤ s.nav.depth + 2, pressBackUntilExit (stepFiveLayerBack w) k s = .exitApp
  startupPhaseTotal :
    ∀ (prefsRes : ResourceState LoadedPreferencesModel),
      (∀ t, prefsRes = .failure t →
        resolveAppUiBranch (resolveComposeLifeAppPhase prefsRes) = .emptyError) ∧
      (prefsRes = .loading →
        resolveAppUiBranch (resolveComposeLifeAppPhase prefsRes) = .loadingIndicator) ∧
      (∀ prefs, prefsRes = .success prefs →
        resolveAppUiBranch (resolveComposeLifeAppPhase prefsRes) =
          .drawnLoadedUi prefs prefs.enableWindowShapeClipping)

end ComposeLife.UiApp.Contract

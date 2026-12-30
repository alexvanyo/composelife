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

import ComposeLife.DesktopApp.ClosedWorld
import models.DesktopMainModel
import proofs.DesktopMainModelProofs

namespace ComposeLife.DesktopApp.Model

open ResourceState.Model
open Preferences.Model
open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiApp.InteractiveUniverseModel
open ComposeLife.UiApp.MasterModel
open ComposeLife.UiApp.Contract

/-- Desktop Master Theorem 1 (End-to-End 5-Layer Back-Button Exit Closure):
    Closing `:ui-app`'s Layers 1–4 with `:desktop-app`'s Layer-5 `NavigationEventDispatcher`
    fallback (`onBackCompletedFallback = { currentExitApplication() }`), pressing Back at most
    `nav.depth + 2` times from ANY reachable app state ALWAYS exits the desktop app. -/
theorem desktop_fiveLayer_back_always_exits
    (contract : UiAppEntryContract)
    (ds : DesktopFullState) (w : WindowMetrics)
    (hreach : AppBackstackReachable ds.app.nav)
    (hcards : CardsValid ds.app.cards) :
    AppBackstackValid ds.app.nav ∧
    ds.app.nav.depth ≥ 1 ∧
    ∃ k ≤ ds.app.nav.depth + 2,
      (pressDesktopBackN w k ds).host.exited = true ∧
      ∀ extra, (pressDesktopBackN w (k + extra) ds).host.exited = true :=
  desktop_fiveLayer_back_always_exits_Impl contract ds w hreach hcards

/-- Desktop Master Theorem 2 (Window Close Request & Graph Disposal Safety). -/
theorem desktop_window_close_and_graph_disposal (h : DesktopHostState) :
    (desktopExitApplication h).exited = true ∧
    (desktopDisposeGraphs h).uiGraphClosed = true ∧
    (desktopDisposeGraphs h).appGraphClosed = true ∧
    initialDesktopHostState.windowTitle = "ComposeLife" ∧
    initialDesktopHostState.appUpdatablesLaunched = true ∧
    initialDesktopHostState.uiUpdatablesLaunched = true :=
  desktop_window_close_and_graph_disposal_Impl h

/-- Desktop Master Theorem 3 (Desktop Theme & Startup Phase Integration with `:ui-app`). -/
theorem desktop_theme_and_startup_integration
    (contract : UiAppEntryContract)
    (prefsRes : ResourceState LoadedPreferencesModel) (systemDark : Bool) :
    (∀ prefs, prefsRes = .success prefs →
      prefs.darkThemeConfig = .dark → desktopThemeDark prefsRes systemDark = true) ∧
    (∀ prefs, prefsRes = .success prefs →
      prefs.darkThemeConfig = .light → desktopThemeDark prefsRes systemDark = false) ∧
    (∀ prefs, prefsRes = .success prefs →
      prefs.darkThemeConfig = .followSystem → desktopThemeDark prefsRes systemDark = systemDark) ∧
    (prefsRes = .loading → desktopThemeDark prefsRes systemDark = systemDark) ∧
    (∀ t, prefsRes = .failure t → desktopThemeDark prefsRes systemDark = systemDark) ∧
    (∀ prefs, prefsRes = .success prefs →
      resolveAppUiBranch (resolveComposeLifeAppPhase prefsRes) =
        .drawnLoadedUi prefs prefs.enableWindowShapeClipping) :=
  desktop_theme_and_startup_integration_Impl contract prefsRes systemDark

/-- Desktop Master Theorem 4 (Closed-World Application Interface & Abstract-Class Discharge):
    Under `ClosedWorldRuntimeAssumptions`:
    - `classpathClosed` is enforced at build/test time against `:desktop-app`'s final non-test
      runtime classpath by `JvmClosedWorldInterfaceAuditor.auditClosedWorldInterfaces`.
    - `manifestVerified` is constructively discharged (without unproven assumptions) for all 9
      `:desktop-app`-implemented closed-world interfaces via `ClosedWorldInterfaceWitness` and
      `closedWorld_witness_dispatch_sound` in `proofs/KotlinJvmEquiv/ClosedWorldWitnesses.lean`,
      and verified for every upstream module's concrete implementations via its own `KotlinJvmEquiv`
      + `#audit_jvm_equiv_axioms` + `LeanReplayAuditor`.
    Together they ensure every runtime receiver of every manifested non-sealed interface or
    abstract class satisfies its Lean-verified contract AND the 5-layer back-button exit invariant
    holds for the running desktop application. -/
theorem desktop_closedWorld_fiveLayer_back_always_exits
    {runtimeImplements satisfies : String → String → Prop}
    (hcw : ComposeLife.DesktopApp.ClosedWorld.ClosedWorldRuntimeAssumptions
      runtimeImplements satisfies)
    (contract : UiAppEntryContract)
    (ds : DesktopFullState) (w : WindowMetrics)
    (hreach : AppBackstackReachable ds.app.nav)
    (hcards : CardsValid ds.app.cards) :
    (∀ iface cls impls,
      ComposeLife.DesktopApp.ClosedWorld.closedWorldImplsOf iface = some impls →
      runtimeImplements cls iface →
      satisfies cls iface) ∧
    AppBackstackValid ds.app.nav ∧
    ds.app.nav.depth ≥ 1 ∧
    ∃ k ≤ ds.app.nav.depth + 2,
      (pressDesktopBackN w k ds).host.exited = true ∧
      ∀ extra, (pressDesktopBackN w (k + extra) ds).host.exited = true :=
  desktop_closedWorld_fiveLayer_back_always_exits_Impl hcw contract ds w hreach hcards

end ComposeLife.DesktopApp.Model

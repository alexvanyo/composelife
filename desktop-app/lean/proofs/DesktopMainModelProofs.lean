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

namespace ComposeLife.DesktopApp.Model

open ResourceState.Model
open Preferences.Model
open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiApp.InteractiveUniverseModel
open ComposeLife.UiApp.MasterModel
open ComposeLife.UiApp.Contract

private theorem pressDesktopBackN_exited (w : WindowMetrics) (k : Nat) (ds : DesktopFullState)
    (hex : ds.host.exited = true) :
    (pressDesktopBackN w k ds).host.exited = true := by
  induction k generalizing ds with
  | zero => exact hex
  | succ k ih =>
    dsimp only [pressDesktopBackN, stepDesktopBack]
    rw [hex]
    simp only [↓reduceIte]
    exact ih ds hex

private theorem pressDesktopBackN_of_pressBackUntilExit
    (w : WindowMetrics) (k : Nat) (h : DesktopHostState) (s : FullBackState)
    (hex : pressBackUntilExit (stepFiveLayerBack w) k s = .exitApp) :
    (pressDesktopBackN w k ⟨h, s⟩).host.exited = true := by
  induction k generalizing h s with
  | zero =>
    simp [pressBackUntilExit] at hex
  | succ k ih =>
    by_cases h0 : h.exited = true
    · exact pressDesktopBackN_exited w (k + 1) ⟨h, s⟩ h0
    · have h0f : h.exited = false := Bool.eq_false_iff.mpr h0
      dsimp only [pressDesktopBackN, stepDesktopBack]
      rw [h0f]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [pressBackUntilExit] at hex
      cases hstep : stepFiveLayerBack w s with
      | exitApp =>
        exact pressDesktopBackN_exited w k ⟨desktopExitApplication h, s⟩ rfl
      | handled s' =>
        rw [hstep] at hex
        exact ih h s' hex
      | crashed =>
        rw [hstep] at hex
        simp at hex

/-- Proof of Master Theorem 1 (End-to-End 5-Layer Desktop Back-Button Closure):
    Combining `:ui-app`'s discharged `UiAppEntryContract` with `:desktop-app`'s Layer-5
    `NavigationEventDispatcher(onBackCompletedFallback = { currentExitApplication() })`,
    pressing Back at most `nav.depth + 2` times from ANY reachable app state ALWAYS exits the
    desktop application (`exited = true`), and once exited stays exited. -/
theorem desktop_fiveLayer_back_always_exits_Impl
    (contract : UiAppEntryContract)
    (ds : DesktopFullState) (w : WindowMetrics)
    (hreach : AppBackstackReachable ds.app.nav)
    (hcards : CardsValid ds.app.cards) :
    AppBackstackValid ds.app.nav ∧
    ds.app.nav.depth ≥ 1 ∧
    ∃ k ≤ ds.app.nav.depth + 2,
      (pressDesktopBackN w k ds).host.exited = true ∧
      ∀ extra, (pressDesktopBackN w (k + extra) ds).host.exited = true := by
  rcases contract.fiveLayerExitBounded ds.app w hreach hcards with
    ⟨hval, hdepth, k, hk, hex⟩
  refine ⟨hval, hdepth, k, hk, ?_, ?_⟩
  · exact pressDesktopBackN_of_pressBackUntilExit w k ds.host ds.app hex
  · intro extra
    have hsplit : ∀ a b st,
        pressDesktopBackN w (a + b) st = pressDesktopBackN w b (pressDesktopBackN w a st) := by
      intro a b
      induction a with
      | zero => intro st; simp [pressDesktopBackN]
      | succ a ih =>
        intro st
        rw [Nat.succ_add]
        exact ih (stepDesktopBack w st)
    rw [hsplit k extra ds]
    exact pressDesktopBackN_exited w extra (pressDesktopBackN w k ds)
      (pressDesktopBackN_of_pressBackUntilExit w k ds.host ds.app hex)

/-- Proof of Master Theorem 2 (Desktop Window Close Request & Graph Disposal Safety):
    Closing the desktop window invokes `exitApplication` immediately and `DisposableEffect`
    closes both `UiGraph` and `ApplicationGraph`. -/
theorem desktop_window_close_and_graph_disposal_Impl (h : DesktopHostState) :
    (desktopExitApplication h).exited = true ∧
    (desktopDisposeGraphs h).uiGraphClosed = true ∧
    (desktopDisposeGraphs h).appGraphClosed = true ∧
    initialDesktopHostState.windowTitle = "ComposeLife" ∧
    initialDesktopHostState.appUpdatablesLaunched = true ∧
    initialDesktopHostState.uiUpdatablesLaunched = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Proof of Master Theorem 3 (Desktop Theme & Startup Phase Integration with `:ui-app`):
    `Main.kt` computes `shouldUseDarkTheme()` totally for every preference resource state and
    composes with `:ui-app`'s `UiAppEntryContract` startup phase safety without any error states. -/
theorem desktop_theme_and_startup_integration_Impl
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
        .drawnLoadedUi prefs prefs.enableWindowShapeClipping) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, (contract.startupPhaseTotal prefsRes).2.2⟩
  · intro prefs hp hd; subst hp; simp [desktopThemeDark, hd]
  · intro prefs hp hl; subst hp; simp [desktopThemeDark, hl]
  · intro prefs hp hf; subst hp; simp [desktopThemeDark, hf]
  · intro hl; subst hl; rfl
  · intro t ht; subst ht; rfl

/-- Proof of Master Theorem 4 (Closed-World Application Interface & Abstract-Class Discharge). -/
theorem desktop_closedWorld_fiveLayer_back_always_exits_Impl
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
  ⟨fun _ _ _ hmanifest himpl =>
      ComposeLife.DesktopApp.ClosedWorld.closedWorld_dispatch_sound hcw hmanifest himpl,
   desktop_fiveLayer_back_always_exits_Impl contract ds w hreach hcards⟩

end ComposeLife.DesktopApp.Model

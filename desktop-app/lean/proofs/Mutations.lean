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

import theorems.DesktopMainModelTheorems

namespace DesktopApp.Mutations

open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiApp.InteractiveUniverseModel
open ComposeLife.DesktopApp.Model

/-- Non-vacuity witness: from root `[CellUniverse]` with collapsed cards on Desktop, a single
    Back press triggers Layer-5 `desktopExitApplication` (`exited = true`). -/
theorem nonvacuity_desktop_root_back_exits :
    let ds0 : DesktopFullState :=
      { host := initialDesktopHostState, app := ⟨initialAppBackstack, initialCardsState⟩ }
    (pressDesktopBackN ⟨false, false, false⟩ 1 ds0).host.exited = true := by
  decide +kernel

/-- Mutant: buggy Layer-5 fallback that forgets to call `exitApplication` leaves the desktop
    host stuck (`exited = false`) when Back is pressed at root. -/
def buggyStepDesktopBackNoFallback (w : WindowMetrics) (ds : DesktopFullState) : DesktopFullState :=
  match stepFiveLayerBack w ds.app with
  | .handled app' => { ds with app := app' }
  | .exitApp => ds
  | .crashed => ds

theorem mutation_buggy_missing_layer5_fallback_gets_stuck :
    let ds0 : DesktopFullState :=
      { host := initialDesktopHostState, app := ⟨initialAppBackstack, initialCardsState⟩ }
    (buggyStepDesktopBackNoFallback ⟨false, false, false⟩ ds0).host.exited = false := by
  decide +kernel

/-- Non-vacuity witness for `ClasspathClosed` and `closedWorldInterfaceImpls`:
    `manifestRuntimeImplements` satisfies `ClasspathClosed`, and all 95 manifested interfaces /
    abstract classes have non-empty, duplicate-free implementation lists. -/
theorem nonvacuity_closedWorld_manifest_inhabited :
    ComposeLife.DesktopApp.ClosedWorld.ClasspathClosed
      ComposeLife.DesktopApp.ClosedWorld.manifestRuntimeImplements ∧
    ComposeLife.DesktopApp.ClosedWorld.closedWorldInterfaceImpls.length = 95 :=
  ⟨ComposeLife.DesktopApp.ClosedWorld.classpathClosed_manifestRuntimeImplements, by decide⟩

end DesktopApp.Mutations

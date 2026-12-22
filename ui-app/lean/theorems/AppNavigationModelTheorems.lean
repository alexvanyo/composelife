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

import models.AppNavigationModel
import proofs.AppNavigationModelProofs

namespace ComposeLife.UiApp.NavigationModel

open Navigation.Model
open ComposeLife.UiSettings.Model

theorem initialAppBackstack_valid :
    AppBackstackValid initialAppBackstack ∧
    initialAppBackstack.depth = 1 ∧
    initialAppBackstack.canNavigateBack = false :=
  initialAppBackstack_valid_Impl

theorem stepAppNav_preserves_valid (s : AppBackstackState) (act : AppNavAction)
    (hvalid : AppBackstackValid s) (hen : actionEnabled s act) :
    ∃ s', stepAppNav s act = some s' ∧ AppBackstackValid s' :=
  stepAppNav_preserves_valid_Impl s act hvalid hen

theorem reachable_appBackstack_valid (s : AppBackstackState) (hreach : AppBackstackReachable s) :
    AppBackstackValid s :=
  reachable_appBackstack_valid_Impl s hreach

theorem reachable_never_empty (s : AppBackstackState) (hreach : AppBackstackReachable s) :
    s.depth ≥ 1 ∧ ∃ head, Navigation.Model.mapLookup s.entryMap s.currentEntryId = some head :=
  reachable_never_empty_Impl s hreach

theorem toUiNav_never_crashes_and_pane_visible (s : AppBackstackState)
    (head : BackstackEntry AppNavDest) (w : WindowMetrics)
    (hvalid : AppBackstackValid s)
    (hhead : mapLookup s.entryMap s.currentEntryId = some head) :
    ∃ ui, projectCurrentUiDest w head = some ui ∧ ui.hasVisiblePane = true :=
  toUiNav_never_crashes_and_pane_visible_Impl s head w hvalid hhead

theorem settings_visibility_breakpoints (w : WindowMetrics) (isDetailPresent : Bool) :
    (settingsIsListVisible w isDetailPresent || settingsIsDetailVisible w isDetailPresent) = true ∧
    (w.widthAtLeastMedium = false →
      settingsIsListVisible w isDetailPresent = !settingsIsDetailVisible w isDetailPresent) ∧
    (w.widthAtLeastMedium = true →
      settingsIsListVisible w isDetailPresent = true ∧ settingsIsDetailVisible w isDetailPresent = true) :=
  settings_visibility_breakpoints_Impl w isDetailPresent

theorem onBackPressed_strictly_decreases_depth (s : AppBackstackState) (w : WindowMetrics)
    (hvalid : AppBackstackValid s) (hcan : s.canNavigateBack = true) :
    ∃ s', stepAppNav s (.onBackPressed w) = some s' ∧ AppBackstackValid s' ∧ s'.depth < s.depth :=
  onBackPressed_strictly_decreases_depth_Impl s w hvalid hcan

theorem repeated_back_exits_app_bounded (s : AppBackstackState) (w : WindowMetrics)
    (hvalid : AppBackstackValid s) :
    ∃ k ≤ s.depth - 1, ∃ sEnd,
      pressBackN w k s = some sEnd ∧
      AppBackstackValid sEnd ∧
      sEnd.depth = 1 ∧
      sEnd.canNavigateBack = false :=
  repeated_back_exits_app_bounded_Impl s w hvalid

theorem settings_navigation_reachable_from_root (setting : SettingModel) (w : WindowMetrics) :
    (∃ s1 sA headA,
      stepAppNav initialAppBackstack .onSeeMoreSettings = some s1 ∧
      stepAppNav s1 (.onSettingsCategoryClicked setting.category) = some sA ∧
      AppBackstackReachable sA ∧
      AppBackstackValid sA ∧
      mapLookup sA.entryMap sA.currentEntryId = some headA ∧
      projectCurrentUiDest w headA =
        some (.fullscreenSettingsDetail setting.category none
          (settingsIsListVisible w true) (settingsIsDetailVisible w true) (settingsIsDialog w))) ∧
    (∃ sB headB,
      stepAppNav initialAppBackstack (.onOpenInSettings setting) = some sB ∧
      AppBackstackReachable sB ∧
      AppBackstackValid sB ∧
      mapLookup sB.entryMap sB.currentEntryId = some headB ∧
      projectCurrentUiDest w headB =
        some (.fullscreenSettingsDetail setting.category (some setting)
          (settingsIsListVisible w true) (settingsIsDetailVisible w true) (settingsIsDialog w))) :=
  settings_navigation_reachable_from_root_Impl setting w

theorem window_resize_continuity (s : AppBackstackState) (head : BackstackEntry AppNavDest)
    (w1 w2 : WindowMetrics) (hvalid : AppBackstackValid s)
    (hhead : mapLookup s.entryMap s.currentEntryId = some head) :
    ∃ ui1 ui2,
      projectCurrentUiDest w1 head = some ui1 ∧
      projectCurrentUiDest w2 head = some ui2 ∧
      ui1.hasVisiblePane = true ∧
      ui2.hasVisiblePane = true ∧
      ui1.activeSettingsCategory? = ui2.activeSettingsCategory? :=
  window_resize_continuity_Impl s head w1 w2 hvalid hhead

end ComposeLife.UiApp.NavigationModel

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

import ComposeJvmSemantics

namespace UiApp.ActionCardNavigationBarUiModel
open ComposeJvm

/-- The 3 tabs of `InlineActionCardNavigation`. -/
inductive ActionCardTab where
  | speed
  | edit
  | settings
  deriving DecidableEq, Repr, Inhabited

/-- Pure UI-tree specification of `ActionCardNavigationBar`. -/
def actionCardNavBarUi (activeTab : ActionCardTab) (isElevated : Bool) : List UiNode :=
  let color : UInt64 := if isElevated then 0xFF20202000000000 else 0xFF10101000000000
  let speedSel := activeTab == .speed
  let editSel := activeTab == .edit
  let settingsSel := activeTab == .settings
  [ .navigationBar color []
      [ .navigationBarItem speedSel
          "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$1$1"
          [.icon (if speedSel then "Icons.Filled.Speed" else "Icons.Outlined.Speed") (some "") []]
          [.text "Speed" []]
          [],
        .navigationBarItem editSel
          "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$3$1"
          [.icon (if editSel then "Icons.Filled.Edit" else "Icons.Outlined.Edit") (some "") []]
          [.text "Edit" []]
          [],
        .navigationBarItem settingsSel
          "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt$ActionCardNavigationBar$1$5$1"
          [.icon (if settingsSel then "Icons.Filled.Settings" else "Icons.Outlined.Settings") (some "") []]
          [.text "Settings" []]
          [] ] ]

end UiApp.ActionCardNavigationBarUiModel

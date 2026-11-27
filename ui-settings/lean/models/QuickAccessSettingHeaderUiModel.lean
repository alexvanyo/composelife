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

namespace UiSettings.QuickAccessSettingHeaderUiModel
open ComposeJvm

/-- Pure UI-tree specification of `QuickAccessSettingHeader`. -/
def quickAccessHeaderUi (isFavorite : Bool) (setIsFavoriteName : String)
    (openInSettingsOpt : Option String) : List UiNode :=
  let favIcon := if isFavorite then "Icons.Filled.Bookmark" else "Icons.Outlined.BookmarkBorder"
  let favText := if isFavorite then "RemoveSettingFromQuickAccess" else "AddSettingToQuickAccess"
  let openNodes : List UiNode :=
    match openInSettingsOpt with
    | some cb =>
      [ .tooltipBox
          [.plainTooltip [] [.text "OpenInSettings" []]]
          []
          [.iconButton cb [] [.icon "Icons.Filled.OpenInFull" (some "OpenInSettings") []]],
        .divider [.widthDp (Jvm.i32ToFloat32 16).toBits] ]
    | none => []
  let favNode : UiNode :=
    .tooltipBox
      [.plainTooltip [] [.text favText []]]
      []
      [.iconToggleButton isFavorite setIsFavoriteName [] [.icon favIcon (some favText) []]]
  [ .layout "Row" [.fillMaxWidth none]
      ([.divider [.weight (Float32.ofBits 0x3f800000).toBits]] ++ openNodes ++
        [favNode, .divider [.widthDp (Jvm.i32ToFloat32 16).toBits]]) ]

end UiSettings.QuickAccessSettingHeaderUiModel

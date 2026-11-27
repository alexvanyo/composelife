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

import models.QuickAccessSettingHeaderUiModel

namespace UiSettings.QuickAccessSettingHeaderUiModel
open ComposeJvm

theorem quickAccessHeader_accessible_Impl (isFavorite : Bool) (setFav : String) (openOpt : Option String) :
    UiNode.allInteractiveNodesAccessible (quickAccessHeaderUi isFavorite setFav openOpt) = true := by
  cases isFavorite <;> cases openOpt <;> rfl

theorem quickAccessHeader_openInSettings_iff_Impl (isFavorite : Bool) (setFav : String) (openOpt : Option String) :
    UiNode.hasIconWithDesc "Icons.Filled.OpenInFull" "OpenInSettings"
      (quickAccessHeaderUi isFavorite setFav openOpt) = openOpt.isSome := by
  cases isFavorite <;> cases openOpt <;> rfl

theorem quickAccessHeader_favorite_icon_bijection_Impl (isFavorite : Bool) (setFav : String) (openOpt : Option String) :
    UiNode.hasIconWithDesc "Icons.Filled.Bookmark" "RemoveSettingFromQuickAccess"
      (quickAccessHeaderUi isFavorite setFav openOpt) = isFavorite ∧
    UiNode.hasIconWithDesc "Icons.Outlined.BookmarkBorder" "AddSettingToQuickAccess"
      (quickAccessHeaderUi isFavorite setFav openOpt) = !isFavorite := by
  cases isFavorite <;> cases openOpt <;> exact ⟨rfl, rfl⟩

theorem quickAccessHeader_divider_count_Impl (isFavorite : Bool) (setFav : String) (openOpt : Option String) :
    UiNode.countNodes (fun | .divider _ => true | _ => false)
      (quickAccessHeaderUi isFavorite setFav openOpt) = if openOpt.isSome then 3 else 2 := by
  cases isFavorite <;> cases openOpt <;> rfl

end UiSettings.QuickAccessSettingHeaderUiModel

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

namespace UiSettings.Mutations
open UiSettings.QuickAccessSettingHeaderUiModel
open ComposeJvm

/-- Dropping the content description from the favorite icon violates `allInteractiveNodesAccessible`. -/
theorem mutation_missing_content_description_fails_accessibility :
    UiNode.allInteractiveNodesAccessible
      [.iconToggleButton true "setIsFavorite" [] [.icon "Icons.Filled.Bookmark" none []]] = false := rfl

/-- Omitting the open-in-settings button when callback is present violates `openInSettings_iff`. -/
theorem mutation_omitted_openInSettings_detectable :
    UiNode.hasIconWithDesc "Icons.Filled.OpenInFull" "OpenInSettings"
      (quickAccessHeaderUi false "setIsFavorite" none) ≠ (some "onOpen").isSome := by
  decide

end UiSettings.Mutations

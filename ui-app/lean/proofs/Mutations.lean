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

import models.InfoItemUiModel

namespace UiApp.Mutations
open UiApp.InfoItemUiModel
open ComposeJvm

/-- Emitting a `Checkbox` when not editing violates `infoItemTrailing_checkbox_iff_editing`. -/
theorem mutation_checkbox_when_not_editing_detectable :
    UiNode.existsNode (fun | .checkbox _ _ _ => true | _ => false)
      (infoItemTrailingUi false true) = false := rfl

/-- Omitting `semantics(mergeDescendants = true)` violates `infoItemBox_always_merges_semantics`. -/
theorem mutation_missing_merge_semantics_detectable :
    UiNode.existsNode
      (fun | .layout "Box" mods _ => mods.contains (.semantics true) | _ => false)
      [.layout "Box" [] []] = false := rfl

end UiApp.Mutations

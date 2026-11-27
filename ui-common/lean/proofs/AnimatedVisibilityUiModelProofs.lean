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

import models.AnimatedVisibilityUiModel

namespace UiCommon.AnimatedVisibilityUiModel
open ComposeJvm

theorem animatedVisibility_hidden_empty_Impl (contentNodes : List UiNode) :
    animatedVisibilityInnerUi false contentNodes = [] := rfl

theorem animatedVisibility_visible_content_Impl (contentNodes : List UiNode) :
    animatedVisibilityInnerUi true contentNodes = contentNodes := rfl

theorem columnAnimatedVisibility_hidden_spacer_Impl (contentNodes : List UiNode) :
    columnAnimatedVisibilityInnerUi false contentNodes = [.spacer [.fillMaxWidth none]] := rfl

theorem columnAnimatedVisibility_visible_content_Impl (contentNodes : List UiNode) :
    columnAnimatedVisibilityInnerUi true contentNodes = contentNodes := rfl

end UiCommon.AnimatedVisibilityUiModel

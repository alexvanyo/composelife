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

import proofs.AnimatedVisibilityUiModelProofs

namespace UiCommon.AnimatedVisibilityUiModel
open ComposeJvm

theorem animatedVisibility_hidden_empty (contentNodes : List UiNode) :
    animatedVisibilityInnerUi false contentNodes = [] :=
  animatedVisibility_hidden_empty_Impl contentNodes

theorem animatedVisibility_visible_content (contentNodes : List UiNode) :
    animatedVisibilityInnerUi true contentNodes = contentNodes :=
  animatedVisibility_visible_content_Impl contentNodes

theorem columnAnimatedVisibility_hidden_spacer (contentNodes : List UiNode) :
    columnAnimatedVisibilityInnerUi false contentNodes = [.spacer [.fillMaxWidth none]] :=
  columnAnimatedVisibility_hidden_spacer_Impl contentNodes

theorem columnAnimatedVisibility_visible_content (contentNodes : List UiNode) :
    columnAnimatedVisibilityInnerUi true contentNodes = contentNodes :=
  columnAnimatedVisibility_visible_content_Impl contentNodes

end UiCommon.AnimatedVisibilityUiModel

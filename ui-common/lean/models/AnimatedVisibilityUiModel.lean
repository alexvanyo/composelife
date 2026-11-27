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

namespace UiCommon.AnimatedVisibilityUiModel
open ComposeJvm

/-- UI tree emitted by top-level `AnimatedVisibility`'s inner lambda for a boolean visibility state. -/
def animatedVisibilityInnerUi (isVisible : Bool) (contentNodes : List UiNode) : List UiNode :=
  if isVisible then contentNodes else []

/-- UI tree emitted by `ColumnScope.AnimatedVisibility`'s inner lambda: renders `contentNodes`
    when visible, or a `fillMaxWidth` `Spacer` placeholder when hidden. -/
def columnAnimatedVisibilityInnerUi (isVisible : Bool) (contentNodes : List UiNode) : List UiNode :=
  if isVisible then contentNodes else [.spacer [.fillMaxWidth none]]

end UiCommon.AnimatedVisibilityUiModel

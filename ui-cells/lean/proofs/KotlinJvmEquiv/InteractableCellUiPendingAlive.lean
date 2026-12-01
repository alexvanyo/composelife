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

import proofs.KotlinJvmEquiv.InteractableCellUiBase

namespace UiCells.KotlinJvmVerification
open UiCells.InteractableCellUiModel

set_option maxRecDepth 8000
set_option maxHeartbeats 3200000

private theorem interactableCell_ui_pendingAlive_false (desc : String) (sf cf : Float32) :
    runInteractableCellCheck .pendingAlive desc sf cf false =
      some (.unit, interactableCellUi cellLam00Sig cellLam10Sig cellLam20Sig cellLam30Sig none, true,
        expectedCellLambdasTail .pendingAlive desc sf cf) := rfl

private theorem interactableCell_ui_pendingAlive_true (desc : String) (sf cf : Float32) :
    runInteractableCellCheck .pendingAlive desc sf cf true =
      some (.unit, interactableCellUi cellLam00Sig cellLam10Sig cellLam20Sig cellLam30Sig (some "onLongClick"), true,
        expectedCellLambdasTail .pendingAlive desc sf cf) := rfl

theorem interactableCell_ui_pendingAlive (desc : String) (sf cf : Float32) (b : Bool) :
    runInteractableCellCheck .pendingAlive desc sf cf b =
      some (.unit, interactableCellUi cellLam00Sig cellLam10Sig cellLam20Sig cellLam30Sig
        (if b then some "onLongClick" else none), true,
        expectedCellLambdasTail .pendingAlive desc sf cf) := by
  cases b
  · exact interactableCell_ui_pendingAlive_false desc sf cf
  · exact interactableCell_ui_pendingAlive_true desc sf cf

end UiCells.KotlinJvmVerification

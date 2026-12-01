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

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem cellRunTwoPass_alive : cellRunTwoPass .alive = some (.unit, .unit, true, []) := rfl
theorem cellRunTwoPass_pendingAlive : cellRunTwoPass .pendingAlive = some (.unit, .unit, true, []) := rfl

end UiCells.KotlinJvmVerification

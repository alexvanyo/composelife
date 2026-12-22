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

import proofs.KotlinJvmEquiv.ActionCardNavigationBarBaseUi

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open UiApp.ActionCardNavigationBarUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

def navBarCheckPass1 (tab : ActionCardTab) (isElevated : Bool) :
    Option (Compose.GroupPath × Int32 × Option NavBarVal × Bool × Bool × List NavBarVal) :=
  match Jvm.runJvmResFast (navBarHooks navBarExecBody) 250 ActionCardNavigationBarKt_ActionCardNavigationBar_prog 0
      ActionCardNavigationBarKt_ActionCardNavigationBar_prog (navBarInitState tab isElevated) with
  | some (.unit, st1) =>
    match st1.heap.composer.groups with
    | g :: _ => some (g.path, g.key, g.dataKey?, g.dirty, st1.heap.composer.traceEnabled, g.slots.take 3)
    | [] => none
  | _ => none

def navBarExpectedPass1 (_tab : ActionCardTab) (isElevated : Bool) :
    Compose.GroupPath × Int32 × Option NavBarVal × Bool × Bool × List NavBarVal :=
  ([(0, 1817923386)], 1817923386, none, false, false,
   [.ext (.user (.actionCardState 0)), .i32 (if isElevated then 1 else 0), .ext (.modifier [])])

theorem navBarCheckPass1_speed_false :
    navBarCheckPass1 .speed false = some (navBarExpectedPass1 .speed false) := by jvm_rfl

end UiApp.KotlinJvmVerification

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

import proofs.KotlinJvmEquiv.QuickAccessSettingHeaderUiFT1

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode
open UiSettings.QuickAccessSettingHeaderUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

private theorem qah_ui_tree_ft_half2 :
    qahProjRes
      (Jvm.runJvmResFast (qahHooks qahExecMid) 222 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog 356
        (QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog.drop 356)
        (qahUiOpenMidState false)) =
      some (.unit, quickAccessHeaderUi false "setIsFavorite" (some "onOpenInSettings"), false, true) := rfl

theorem qah_ui_tree_ft :
    ∃ endSt,
      Jvm.runJvmRes (qahHooks qahExecMid) 550 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (initComposeState
          [(0, .i32 0), (1, .ext (.lambda "setIsFavorite" 0)), (2, .ext (.modifier [])),
           (3, .ext (.lambda "onOpenInSettings" 0)), (4, .ext .composer), (5, .i32 0), (6, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = quickAccessHeaderUi false "setIsFavorite" (some "onOpenInSettings") := by
  refine qah_of_proj_eq rfl ?_
  rw [show (550 : Nat) = 222 + 328 from rfl, qah_ui_tree_ft_half1 222]
  exact qah_ui_tree_ft_half2

end UiSettings.KotlinJvmVerification

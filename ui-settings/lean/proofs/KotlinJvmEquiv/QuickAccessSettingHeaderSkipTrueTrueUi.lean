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

import proofs.KotlinJvmEquiv.QuickAccessSettingHeaderSkipTrueUi
import proofs.KotlinJvmEquiv.QuickAccessSettingHeaderUiTT1

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode
open UiSettings.QuickAccessSettingHeaderUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

private theorem qahCheckPass1_tt_half2 :
    qahProjPass1
      (Jvm.runJvmResFast (qahHooks qahExecMid) 222 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog 356
        (QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog.drop 356) (qahUiOpenMidState true)) =
      some (qahExpectedPass1 true true) := rfl

theorem qahCheckPass1_true_true :
    qahCheckPass1 true true = some (qahExpectedPass1 true true) :=
  (congrArg qahProjPass1 (qah_ui_tree_tt_half1 222)).trans qahCheckPass1_tt_half2

end UiSettings.KotlinJvmVerification

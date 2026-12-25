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

import proofs.KotlinJvmEquiv.QuickAccessSettingHeaderBaseUi

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode
open UiSettings.QuickAccessSettingHeaderUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

def qahTraceHeap : QahHeap := { composer := { traceEnabled := true }, user := () }

theorem qah_trace_ff :
    ∃ endSt,
      Jvm.runJvmRes (qahHooks qahExecMid) 600 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (initComposeState
          [(0, .i32 0), (1, .ext (.lambda "setIsFavorite" 0)), (2, .ext (.modifier [])),
           (3, .null), (4, .ext .composer), (5, .i32 0), (6, .i32 0)] qahTraceHeap) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = quickAccessHeaderUi false "setIsFavorite" none :=
  runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl

end UiSettings.KotlinJvmVerification

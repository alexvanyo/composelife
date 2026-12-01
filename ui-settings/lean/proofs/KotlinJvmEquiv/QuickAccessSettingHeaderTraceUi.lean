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

import proofs.KotlinJvmEquiv.QuickAccessSettingHeaderTraceTTUi

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode
open UiSettings.QuickAccessSettingHeaderUiModel
open ComposeJvm

/-- UI Theorem 1b: `QuickAccessSettingHeader` with `traceEnabled = true` exercises `traceEventStart`/`traceEventEnd`
    and produces the exact same UI tree. -/
theorem quickAccessSettingHeader_traceEnabled_ui_equiv (isFavorite hasOpen : Bool) :
    let openArg : QahVal := if hasOpen then .ext (.lambda "onOpenInSettings" 0) else .null
    let openOpt : Option String := if hasOpen then some "onOpenInSettings" else none
    let hpTrace : QahHeap := { composer := { traceEnabled := true }, user := () }
    ∃ endSt,
      Jvm.runJvmRes (qahHooks qahExecMid) 600 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
        (initComposeState
          [(0, .i32 (if isFavorite then 1 else 0)),
           (1, .ext (.lambda "setIsFavorite" 0)),
           (2, .ext (.modifier [])),
           (3, openArg),
           (4, .ext .composer),
           (5, .i32 0),
           (6, .i32 0)] hpTrace) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = quickAccessHeaderUi isFavorite "setIsFavorite" openOpt := by
  cases isFavorite <;> cases hasOpen
  · exact qah_trace_ff
  · exact qah_trace_ft
  · exact qah_trace_tf
  · exact qah_trace_tt

end UiSettings.KotlinJvmVerification

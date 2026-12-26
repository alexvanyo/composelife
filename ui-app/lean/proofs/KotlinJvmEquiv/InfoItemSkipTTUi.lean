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

import proofs.KotlinJvmEquiv.InfoItemSkipTTPass1Ui

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open UiApp.InfoItemUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

private theorem infoPass3_tt (s : String) :
    (Jvm.runJvmResFast (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
        CellUniverseInfoItemKt_InfoItem_prog 0
        CellUniverseInfoItemKt_InfoItem_prog (infoInitState false true s (infoPass2HeapTrue true s) infoPass1JvmHeapTrue)).map
      (fun p => (p.1, p.2.heap.skipped, p.2.heap.rootNodes)) =
      some (.unit, false, infoItemUi false true s) := by jvm_rfl

theorem infoRunThreePass_tt (s : String) :
    infoRunThreePass true true s = some (.unit, .unit, .unit, true, [], false, infoItemUi false true s) :=
  infoRunThreePass_of_parts true true s (infoPass1HeapTrue true s) (infoPass2HeapTrue true s) infoPass1JvmHeapTrue infoPass1JvmHeapTrue
    (infoPass1_tt s) (infoPass2_tt s) (infoPass3_tt s)

end UiApp.KotlinJvmVerification

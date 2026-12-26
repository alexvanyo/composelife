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

import proofs.KotlinJvmEquiv.InfoItemSkipFFUi

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open UiApp.InfoItemUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

private theorem infoPass1_tf (s : String) :
    (Jvm.runJvmResFast (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
        CellUniverseInfoItemKt_InfoItem_prog 0
        CellUniverseInfoItemKt_InfoItem_prog (infoInitState true false s)).map
      (fun p => (p.1, beginRecomposeHeap p.2.heap, p.2.jvmHeap)) =
      some (.unit, infoPass1HeapTrue false s, infoPass1JvmHeapTrue) := by jvm_rfl

private theorem infoPass2_tf (s : String) :
    (Jvm.runJvmResFast (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
        CellUniverseInfoItemKt_InfoItem_prog 0
        CellUniverseInfoItemKt_InfoItem_prog (infoInitState true false s (infoPass1HeapTrue false s) infoPass1JvmHeapTrue)).map
      (fun p => (p.1, p.2.heap.skipped, p.2.heap.rootNodes, beginRecomposeHeap p.2.heap, p.2.jvmHeap)) =
      some (.unit, true, [], infoPass2HeapTrue false s, infoPass1JvmHeapTrue) := by jvm_rfl

private theorem infoPass3_tf (s : String) :
    (Jvm.runJvmResFast (infoHooks (fun _ _ _ _ _ => none) infoExecMid) 300
        CellUniverseInfoItemKt_InfoItem_prog 0
        CellUniverseInfoItemKt_InfoItem_prog (infoInitState false false s (infoPass2HeapTrue false s) infoPass1JvmHeapTrue)).map
      (fun p => (p.1, p.2.heap.skipped, p.2.heap.rootNodes)) =
      some (.unit, false, infoItemUi false false s) := by jvm_rfl

theorem infoRunThreePass_tf (s : String) :
    infoRunThreePass true false s = some (.unit, .unit, .unit, true, [], false, infoItemUi false false s) :=
  infoRunThreePass_of_parts true false s (infoPass1HeapTrue false s) (infoPass2HeapTrue false s) infoPass1JvmHeapTrue infoPass1JvmHeapTrue
    (infoPass1_tf s) (infoPass2_tf s) (infoPass3_tf s)

end UiApp.KotlinJvmVerification

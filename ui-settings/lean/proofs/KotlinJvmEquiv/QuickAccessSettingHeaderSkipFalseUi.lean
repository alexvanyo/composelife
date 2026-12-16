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

def qahProjPass1 (r : Option (QahVal × Jvm.JvmState QahExt QahHeap)) :
    Option (Compose.GroupPath × Int32 × Option QahVal × Bool × Bool × List QahVal) :=
  match r with
  | some (.unit, st1) =>
    match st1.heap.composer.groups with
    | g :: _ => some (g.path, g.key, g.dataKey?, g.dirty, st1.heap.composer.traceEnabled, g.slots.take 4)
    | [] => none
  | _ => none

def qahCheckPass1 (isFavorite hasOpen : Bool) :
    Option (Compose.GroupPath × Int32 × Option QahVal × Bool × Bool × List QahVal) :=
  qahProjPass1
    (Jvm.runJvmResFast (qahHooks qahExecMid) 550 QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog 0
      QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog (qahInitState isFavorite hasOpen))

def qahExpectedPass1 (isFavorite hasOpen : Bool) :
    Compose.GroupPath × Int32 × Option QahVal × Bool × Bool × List QahVal :=
  ([(0, -563313641)], -563313641, none, false, false,
   [.i32 (if isFavorite then 1 else 0),
    .ext (.lambda "setIsFavorite" 0),
    .ext (.modifier []),
    if hasOpen then .ext (.lambda "onOpenInSettings" 0) else .null])

theorem qahCheckPass1_false_false :
    qahCheckPass1 false false = some (qahExpectedPass1 false false) := rfl

end UiSettings.KotlinJvmVerification

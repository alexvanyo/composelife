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

import models.SelectionAndDropModel
import proofs.SelectionAndDropModelProofs

namespace UiCells.SelectionDropTheorems

open UiCells.SelectionDropModel

theorem viewportHashCode_congr (oh : UInt64 → UInt32) (fh : Float32 → UInt32)
    (a b : ViewportModel) (h : a = b) :
    viewportHashCode oh fh a = viewportHashCode oh fh b :=
  viewportHashCode_congr_Impl oh fh a b h

theorem dropPreviewHashCode_congr (oh : UInt64 → UInt32) (ch : Nat → UInt32)
    (a b : DropPreviewModel) (h : a = b) :
    dropPreviewHashCode oh ch a = dropPreviewHashCode oh ch b :=
  dropPreviewHashCode_congr_Impl oh ch a b h

theorem resolveDefaultSyncable_set {α : Type} (xs : List α) (mask bit : UInt32)
    (h : (mask &&& bit) ≠ 0) :
    resolveDefaultSyncable xs mask bit = [] :=
  resolveDefaultSyncable_set_Impl xs mask bit h

theorem resolveDefaultSyncable_clear {α : Type} (xs : List α) (mask bit : UInt32)
    (h : (mask &&& bit) = 0) :
    resolveDefaultSyncable xs mask bit = xs :=
  resolveDefaultSyncable_clear_Impl xs mask bit h

end UiCells.SelectionDropTheorems

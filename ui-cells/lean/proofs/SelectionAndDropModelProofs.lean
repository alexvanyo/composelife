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

namespace UiCells.SelectionDropTheorems

open UiCells.SelectionDropModel

theorem viewportHashCode_congr_Impl (oh : UInt64 → UInt32) (fh : Float32 → UInt32)
    (a b : ViewportModel) (h : a = b) :
    viewportHashCode oh fh a = viewportHashCode oh fh b := by
  subst h; rfl

theorem dropPreviewHashCode_congr_Impl (oh : UInt64 → UInt32) (ch : Nat → UInt32)
    (a b : DropPreviewModel) (h : a = b) :
    dropPreviewHashCode oh ch a = dropPreviewHashCode oh ch b := by
  subst h; rfl

theorem resolveDefaultSyncable_set_Impl {α : Type} (xs : List α) (mask bit : UInt32)
    (h : (mask &&& bit) ≠ 0) :
    resolveDefaultSyncable xs mask bit = [] := by
  unfold resolveDefaultSyncable
  simp [h]

theorem resolveDefaultSyncable_clear_Impl {α : Type} (xs : List α) (mask bit : UInt32)
    (h : (mask &&& bit) = 0) :
    resolveDefaultSyncable xs mask bit = xs := by
  unfold resolveDefaultSyncable
  simp [h]

end UiCells.SelectionDropTheorems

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

namespace UiCells.SelectionDropModel

/-- Pure model of `CellWindowViewport(offset, scale)`. -/
structure ViewportModel where
  offset : UInt64
  scale : Float32
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `CellWindowViewport.hashCode`. -/
def viewportHashCode (offsetHash : UInt64 → UInt32) (floatHash : Float32 → UInt32) (v : ViewportModel) : UInt32 :=
  offsetHash v.offset * 31 + floatHash v.scale

/-- Pure model of `CellStateDropState.DropPreview(offset, cellState)`. -/
structure DropPreviewModel where
  offset : UInt64
  cellStateId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `DropPreview.hashCode`. -/
def dropPreviewHashCode (offsetHash : UInt64 → UInt32) (csHash : Nat → UInt32) (d : DropPreviewModel) : UInt32 :=
  offsetHash d.offset * 31 + csHash d.cellStateId

/-- Pure model of default syncable list resolution (`mask &&& bit != 0 → []`). -/
def resolveDefaultSyncable {α : Type} (xs : List α) (mask bit : UInt32) : List α :=
  if (mask &&& bit) != 0 then [] else xs

end UiCells.SelectionDropModel

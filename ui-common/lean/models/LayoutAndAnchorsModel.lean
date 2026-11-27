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

namespace UiCommon.LayoutAnchorsModel

/-- Pack `(width, height)` into Compose's `IntSize` 64-bit representation. -/
def packIntSize (w h : UInt32) : UInt64 :=
  (w.toUInt64 <<< 32) ||| (h.toUInt64 &&& 0xFFFFFFFF)

/-- Pure model of `MapDraggableAnchors2D.positionOf`. -/
def positionOf {K : Type} [BEq K] (anchors : List (K × UInt64)) (unspecified : UInt64) (key : K) : UInt64 :=
  match anchors.lookup key with
  | some o => o
  | none => unspecified

/-- Pure model of `MapDraggableAnchors2D.hasPositionFor`. -/
def hasPositionFor {K : Type} [BEq K] (anchors : List (K × UInt64)) (key : K) : Bool :=
  (anchors.lookup key).isSome

end UiCommon.LayoutAnchorsModel

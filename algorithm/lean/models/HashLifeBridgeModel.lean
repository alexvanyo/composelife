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

namespace Algorithm.KotlinModel

/-- Pack `(x, y)` into Compose's `IntOffset` 64-bit representation. -/
def packIntOffset (x y : UInt32) : UInt64 :=
  (x.toUInt64 <<< 32) ||| (y.toUInt64 &&& 0xFFFFFFFF)

/-- Extract signed 32-bit `x` from packed `IntOffset`. -/
def unpackIntOffsetX (packed : UInt64) : UInt32 :=
  (packed >>> 32).toUInt32

/-- Extract signed 32-bit `y` from packed `IntOffset`. -/
def unpackIntOffsetY (packed : UInt64) : UInt32 :=
  packed.toUInt32

/-- Add two packed `IntOffset`s component-wise (wrapping 32-bit). -/
def addIntOffset (a b : UInt64) : UInt64 :=
  packIntOffset (unpackIntOffsetX a + unpackIntOffsetX b) (unpackIntOffsetY a + unpackIntOffsetY b)

/-- Subtract two packed `IntOffset`s component-wise (wrapping 32-bit). -/
def subIntOffset (a b : UInt64) : UInt64 :=
  packIntOffset (unpackIntOffsetX a - unpackIntOffsetX b) (unpackIntOffsetY a - unpackIntOffsetY b)

/-- Centered-expansion offset delta in `HashLifeCellStateKt.expandCentered`: `(-3) * 2^(level - 1)`. -/
def expandCenteredDelta (level : UInt32) : UInt32 :=
  (4294967293 : UInt32) * ((1 : UInt32) <<< (level - 1))

/-- Model of `HashLifeCellState.offsetBy`: translates the corner offset without changing the tree. -/
def hashLifeOffsetBy (curOffset delta : UInt64) : UInt64 :=
  addIntOffset curOffset delta

/-- Model of `HashLifeCellStateKt.expandCentered` offset update. -/
def hashLifeExpandOffset (curOffset : UInt64) (level : UInt32) : UInt64 :=
  let d := expandCenteredDelta level
  addIntOffset curOffset (packIntOffset d d)

/-- Whether `(tx, ty)` lies in `[0, size) × [0, size)` (signed 32-bit comparison). -/
def targetInBounds (tx ty size : Int32) : Bool :=
  0 ≤ tx && tx < size && 0 ≤ ty && ty < size

/-- Pure model of `LeafNode.containsAll` over a list of local coordinates. -/
def leafContainsAll (leaf : UInt64) (maskAt : UInt32 → UInt32 → UInt64) (targets : List UInt64) : Bool :=
  targets.all fun t => (leaf &&& maskAt (unpackIntOffsetX t) (unpackIntOffsetY t)) != 0

end Algorithm.KotlinModel

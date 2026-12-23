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

/-!
Shared mathematical models for verified extra-project JVM dependencies (`androidx.compose.ui.unit.*`,
`androidx.compose.ui.geometry.*`, `androidx.compose.ui.util.MathHelpersKt`, `kotlin.TuplesKt`).

Collision-free export module (`ComposeLife.ExternalDeps.Model`) imported across all ComposeLife
Lean packages without duplicating third-party dependency specifications.
-/

namespace ComposeLife.ExternalDeps.Model

/-- Pack two 32-bit signed integers `(hi, lo)` into a 64-bit word (`IntOffset`, `IntSize`). -/
def packIntPair (hi lo : UInt32) : UInt64 :=
  (hi.toUInt64 <<< 32) ||| (lo.toUInt64 &&& 0xFFFFFFFF)

/-- Unpack the upper 32-bit lane of a packed `IntOffset` (`x`) or `IntSize` (`width`). -/
def unpackHighI32 (packed : UInt64) : UInt32 :=
  (packed >>> 32).toUInt32

/-- Unpack the lower 32-bit lane of a packed `IntOffset` (`y`) or `IntSize` (`height`). -/
def unpackLowI32 (packed : UInt64) : UInt32 :=
  packed.toUInt32

/-- Pack two IEEE-754 binary32 floats `(hi, lo)` into a 64-bit word (`Offset`, `DpOffset`). -/
def packFloatPair (hi lo : Float32) : UInt64 :=
  packIntPair hi.toBits lo.toBits

/-- Unpack the upper 32-bit IEEE-754 float lane (`Offset.x`, `DpOffset.x`). -/
def unpackHighF32 (packed : UInt64) : Float32 :=
  Float32.ofBits (unpackHighI32 packed)

/-- Unpack the lower 32-bit IEEE-754 float lane (`Offset.y`, `DpOffset.y`). -/
def unpackLowF32 (packed : UInt64) : Float32 :=
  Float32.ofBits (unpackLowI32 packed)

/-- Componentwise 32-bit wrapping addition on packed `IntOffset`. -/
def intOffsetPlus (a b : UInt64) : UInt64 :=
  packIntPair (unpackHighI32 a + unpackHighI32 b) (unpackLowI32 a + unpackLowI32 b)

/-- Componentwise 32-bit wrapping subtraction on packed `IntOffset`. -/
def intOffsetMinus (a b : UInt64) : UInt64 :=
  packIntPair (unpackHighI32 a - unpackHighI32 b) (unpackLowI32 a - unpackLowI32 b)

/-- Componentwise 32-bit wrapping negation on packed `IntOffset`. -/
def intOffsetUnaryMinus (a : UInt64) : UInt64 :=
  packIntPair (0 - unpackHighI32 a) (0 - unpackLowI32 a)

/-- Sentinel value for `Offset.Unspecified` (`packFloats(Float.NaN, Float.NaN)` = `0x7FC000007FC00000`). -/
def offsetUnspecifiedBits : UInt64 := 0x7FC000007FC00000

/-- Compose `LayoutDirection` enum model matching `androidx.compose.ui.unit.LayoutDirection`. -/
inductive LayoutDirectionModel where
  | ltr
  | rtl
  deriving DecidableEq, Repr, Inhabited

def LayoutDirectionModel.ordinal : LayoutDirectionModel → UInt32
  | .ltr => 0
  | .rtl => 1

def LayoutDirectionModel.ofOrdinal? : UInt32 → Option LayoutDirectionModel
  | 0 => some .ltr
  | 1 => some .rtl
  | _ => none

end ComposeLife.ExternalDeps.Model

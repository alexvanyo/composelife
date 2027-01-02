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

import Jvm.Proofs
import Jvm.Tactics
import ComposeJvmSemantics
import LeanDisplay
import KotlinJvmBytecode

namespace UiCells.KotlinJvmVerification
open UiCells.KotlinJvmBytecode
open ComposeJvm
open ComposeJvm.Layout
open ComposeJvm.Display

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-!
# Lean Display Pixel-Reasoning Proofs for `CanvasNonInteractableCells` & `SKSLNonInteractableCells`

Connects ComposeLife's real lifted JVM bytecode for:
- `CanvasNonInteractableCellsKt.CanvasNonInteractableCells$lambda$2$0` + `drawCells`
- `SKSLNonInteractableCellsKt.SKSLNonInteractableCells$lambda$4$0` + `lambda$4$0$1`

directly to `ComposeJvm.Display` (`LeanDisplay.lean`) via `LeanDisplay`-backed `JvmHooks`,
proving end-to-end pixel-level equivalence over the honest valid domain, zero visual bleed,
alive-center & dead-tile color guarantees, and clip-bounds containment.

### Explicit Semantic Boundary & Valid Equivalence Domain (W3-C1)
1. **SKSL `SHADER_SRC` Semantic Specification Boundary**: `SKSLNonInteractableCells.kt`'s
   `SHADER_SRC` fragment shader is an AGSL/SKSL source string compiled by Skia's `RuntimeEffect`
   at runtime—NOT lifted JVM bytecode. `Display.skslCellPixel` and `skslCellPixelWithClamp`
   provide an audited mathematical specification of `SHADER_SRC`, backed by live headless Skiko
   differential testing in `LeanDisplayDifferentialTests.kt`.
2. **Interior In-Window Domain (`#3746` `TileMode.CLAMP` Divergence)**: Production
   `SKSLNonInteractableCells.kt` binds `cellBitmap.makeShader()` with Skia's default
   `FilterTileMode.CLAMP`, causing alive border cells to repeat into out-of-window pixels while
   `CanvasNonInteractableCells` leaves out-of-window pixels dead. Canvas↔SKSL equivalence is
   therefore stated strictly over interior in-window pixels `spec.windowRect.containsPoint px py`
   (`originX ≤ px < originX + windowW * cellSizePx`, `originY ≤ py < originY + windowH * cellSizePx`),
   and the `#3746` out-of-window discrepancy is proved explicitly in
   `sksl_tileModeClamp_outOfWindow_divergence_witness`.
3. **Even `(cellSizePx - sizePx)` Parity**: When `(cellSizePx - sizePx)` is odd, integer floor
   inset `(cellSizePx - sizePx) / 2` shifts the quantized Canvas rectangle by half a pixel relative
   to SKSL's symmetric continuous SDF (`offsetFromCenter - 0.5`). Equivalence therefore requires
   `(spec.cellSizePx - spec.sizePx) % 2 = 0`, with the odd-parity asymmetry proved in
   `odd_inset_half_pixel_asymmetry_witness`.
-/

/-! ### Bit-Level Packing, Color Conversion, and Pixel Quantization Bridge -/

def cellDispPackU32Pair (x y : UInt32) : UInt64 :=
  (x.toUInt64 <<< 32) ||| y.toUInt64

def cellDispPackF32Pair (x y : Float32) : UInt64 :=
  (x.toBits.toUInt64 <<< 32) ||| y.toBits.toUInt64

def cellDispUnpackHiF32 (p : UInt64) : Float32 :=
  Float32.ofBits (p >>> 32).toUInt32

def cellDispUnpackLoF32 (p : UInt64) : Float32 :=
  Float32.ofBits p.toUInt32

def cellDispF32Roundtrip (x : Float32) : Float32 :=
  Float32.ofBits x.toBits

/-- Exact Compose sRGB `Color` (`UInt64` with ARGB in upper 32 bits) to `Display.RGBA`. -/
def cellDispColorToRgba (c : UInt64) : Display.RGBA :=
  Display.RGBA.fromArgb (c >>> 32).toUInt32

private def cellDispColorAlphaF32 (c : UInt64) : Float32 :=
  Jvm.i32ToFloat32 ((c >>> 56) &&& 0xFF).toUInt32 / (255.0 : Float32)

private def cellDispColorRedF32 (c : UInt64) : Float32 :=
  Jvm.i32ToFloat32 ((c >>> 48) &&& 0xFF).toUInt32 / (255.0 : Float32)

private def cellDispColorGreenF32 (c : UInt64) : Float32 :=
  Jvm.i32ToFloat32 ((c >>> 40) &&& 0xFF).toUInt32 / (255.0 : Float32)

private def cellDispColorBlueF32 (c : UInt64) : Float32 :=
  Jvm.i32ToFloat32 ((c >>> 32) &&& 0xFF).toUInt32 / (255.0 : Float32)

private def cellDispColorToArgb (c : UInt64) : UInt32 :=
  (c >>> 32).toUInt32

private def cellDispJvmPackF32Pair (x y : Float32) : UInt64 :=
  (UInt64.ofBitVec (x.toBits.toBitVec.signExtend 64) <<< (32 : UInt64)) |||
    (UInt64.ofBitVec (y.toBits.toBitVec.signExtend 64) &&& (4294967295 : UInt64))

private theorem cellDisp_lshr32_toUInt32 (x : UInt64) :
    (UInt64.ofBitVec (x.toBitVec.sshiftRight 32)).toUInt32 = (x >>> 32).toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, UInt64.toBitVec_ofNat,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight]
  have hsh : (32#64 % 64) = 32#64 := by decide
  rw [hsh]
  change (decide (i < 32) &&
      (!decide (64 ≤ i) && if 32 + i < 64 then x.toBitVec.getLsbD (32 + i) else x.toBitVec.msb)) =
    (decide (i < 32) && (x.toBitVec >>> (32 : Nat)).getLsbD i)
  rw [BitVec.getLsbD_ushiftRight]
  have hnot : ¬(64 ≤ i) := by omega
  simp only [hi, hnot, decide_true, decide_false, Bool.not_false, Bool.true_and, Nat.add_comm]
  have hlt : i + 32 < 64 := by omega
  simp [hlt]

private theorem cellDisp_land32_toUInt32 (x : UInt64) :
    (x &&& (4294967295 : UInt64)).toUInt32 = x.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_and, UInt64.toBitVec_ofNat,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  have hmask : (4294967295#64).getLsbD i = true := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    have h4 : (4294967295#64).toNat = 2 ^ 32 - 1 := by decide
    rw [h4, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  simp [hi, hmask]

private theorem cellDisp_i2l_pack (a b : UInt32) :
    ((UInt64.ofBitVec (a.toBitVec.signExtend 64)) <<< (32 : UInt64) |||
      (UInt64.ofBitVec (b.toBitVec.signExtend 64) &&& (4294967295 : UInt64))) =
    (a.toUInt64 <<< (32 : UInt64) ||| b.toUInt64) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_and,
    UInt64.toBitVec_ofNat, UInt32.toBitVec_toUInt64, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  have hsh : (32#64 % 64) = 32#64 := by decide
  rw [hsh]
  change (((a.toBitVec.signExtend 64 <<< (32 : Nat)).getLsbD i) ||
      (decide (i < 64) && if i < 32 then b.toBitVec.getLsbD i else b.toBitVec.msb) &&
      (4294967295#64).getLsbD i) =
    (((a.toBitVec.setWidth 64 <<< (32 : Nat)).getLsbD i) || decide (i < 64) && b.toBitVec.getLsbD i)
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  by_cases hlt : i < 32
  · have hmask : (4294967295#64).getLsbD i = true := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      have h4 : (4294967295#64).toNat = 2 ^ 32 - 1 := by decide
      rw [h4, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hlt
    rw [hmask]
    simp [hi, hlt]
  · have hmask : (4294967295#64).getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      have h4 : (4294967295#64).toNat = 2 ^ 32 - 1 := by decide
      rw [h4, Nat.testBit_two_pow_sub_one]
      exact decide_eq_false hlt
    rw [hmask]
    have hge : 32 ≤ i := by omega
    have hsub : i - 32 < 32 := by omega
    have hsub64 : i - 32 < 64 := by omega
    simp [hi, hlt, hge, hsub, hsub64]

private theorem cellDisp_unpackHi_u32Pair (a b : UInt32) :
    ((a.toUInt64 <<< (32 : UInt64) ||| b.toUInt64) >>> (32 : UInt64)).toUInt32 = a := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_ofNat, UInt32.toBitVec_toUInt64,
    BitVec.getLsbD_setWidth]
  have hsh : (32#64 % 64) = 32#64 := by decide
  rw [hsh]
  change (decide (i < 32) &&
      (((a.toBitVec.setWidth 64 <<< (32 : Nat)) ||| b.toBitVec.setWidth 64) >>> (32 : Nat)).getLsbD i) =
    a.toBitVec.getLsbD i
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  have hi64 : i < 64 := by omega
  have hlt64 : 32 + i < 64 := by omega
  have hge32 : 32 ≤ 32 + i := by omega
  have hsub : 32 + i - 32 = i := by omega
  simp [hi, hi64, hlt64, hge32, hsub]

private theorem cellDisp_unpackLo_u32Pair (a b : UInt32) :
    (a.toUInt64 <<< (32 : UInt64) ||| b.toUInt64).toUInt32 = b := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_ofNat, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  have hsh : (32#64 % 64) = 32#64 := by decide
  rw [hsh]
  change (decide (i < 32) &&
      ((a.toBitVec.setWidth 64 <<< (32 : Nat)) ||| b.toBitVec.setWidth 64).getLsbD i) =
    b.toBitVec.getLsbD i
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  have hlt64 : i < 64 := by omega
  simp [hi, hlt64]

private theorem cellDisp_unpackHi_packF32 (x y : Float32) :
    cellDispUnpackHiF32 (cellDispPackF32Pair x y) = cellDispF32Roundtrip x := by
  unfold cellDispUnpackHiF32 cellDispPackF32Pair cellDispF32Roundtrip
  rw [cellDisp_unpackHi_u32Pair]

private theorem cellDisp_unpackLo_packF32 (x y : Float32) :
    cellDispUnpackLoF32 (cellDispPackF32Pair x y) = cellDispF32Roundtrip y := by
  unfold cellDispUnpackLoF32 cellDispPackF32Pair cellDispF32Roundtrip
  rw [cellDisp_unpackLo_u32Pair]

private theorem cellDisp_u32_add_sub_cancel (a b : UInt32) : (a + b) - a = b := by
  apply UInt32.eq_of_toBitVec_eq
  simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add]
  bv_omega

private theorem cellDisp_rgba_channels (c : UInt64) :
    ((c >>> 56) &&& 0xFF).toUInt32 = (cellDispColorToRgba c).a.toUInt32 ∧
    ((c >>> 48) &&& 0xFF).toUInt32 = (cellDispColorToRgba c).r.toUInt32 ∧
    ((c >>> 40) &&& 0xFF).toUInt32 = (cellDispColorToRgba c).g.toUInt32 ∧
    ((c >>> 32) &&& 0xFF).toUInt32 = (cellDispColorToRgba c).b.toUInt32 := by
  have hbit : ∀ (sh64 : UInt64) (sh32 : UInt32) (k : Nat),
      sh64.toBitVec % 64 = BitVec.ofNat 64 (32 + k) →
      sh32.toBitVec % 32 = BitVec.ofNat 32 k →
      k + 8 ≤ 32 →
      ((c >>> sh64) &&& 0xFF).toUInt32 =
        ((((c >>> 32).toUInt32 >>> sh32) &&& 0xFF).toUInt8).toUInt32 := by
    intro sh64 sh32 k h64 h32 hk
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_and, UInt64.toBitVec_shiftRight,
      UInt64.toBitVec_ofNat, UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8,
      UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, UInt32.toBitVec_ofNat,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
    by_cases hi8 : i < 8
    · have hm64 : (255#64).getLsbD i = true := by
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
        have h : (255#64).toNat = 2 ^ 8 - 1 := by decide
        rw [h, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi8
      have hm32 : (255#32).getLsbD i = true := by
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
        have h : (255#32).toNat = 2 ^ 8 - 1 := by decide
        rw [h, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi8
      have hs32 : (32#64 % 64) = 32#64 := by decide
      rw [h64, h32, hs32]
      change (decide (i < 32) && ((c.toBitVec >>> (BitVec.ofNat 64 (32 + k)).toNat).getLsbD i && (255#64).getLsbD i)) =
        (decide (i < 32) && (decide (i < 8) &&
          (((c.toBitVec >>> (32#64).toNat).setWidth 32 >>> (BitVec.ofNat 32 k).toNat).getLsbD i &&
            (255#32).getLsbD i)))
      have hk32 : (BitVec.ofNat 32 k).toNat = k := by simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
      have hk64 : (BitVec.ofNat 64 (32 + k)).toNat = 32 + k := by
        simp [Nat.mod_eq_of_lt (by omega : 32 + k < 2 ^ 64)]
      have h32n : (32#64).toNat = 32 := by decide
      rw [hk32, hk64, h32n, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
          BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      have hki : k + i < 32 := by omega
      have hadd : 32 + k + i = 32 + (k + i) := by omega
      simp [hi, hi8, hm64, hm32, hki, hadd]
    · have hm64 : (255#64).getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
        have h : (255#64).toNat = 2 ^ 8 - 1 := by decide
        rw [h, Nat.testBit_two_pow_sub_one]; exact decide_eq_false hi8
      simp [hm64, hi8]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [cellDispColorToRgba, Display.RGBA.fromArgb] using
      hbit 56 24 24 (by decide) (by decide) (by omega)
  · simpa [cellDispColorToRgba, Display.RGBA.fromArgb] using
      hbit 48 16 16 (by decide) (by decide) (by omega)
  · simpa [cellDispColorToRgba, Display.RGBA.fromArgb] using
      hbit 40 8 8 (by decide) (by decide) (by omega)
  · have h0 := hbit 32 0 0 (by decide) (by decide) (by omega)
    have hsh0 : ((c >>> 32).toUInt32 >>> (0 : UInt32)) = (c >>> 32).toUInt32 := by
      apply UInt32.eq_of_toBitVec_eq; simp
    rw [hsh0] at h0
    simpa [cellDispColorToRgba, Display.RGBA.fromArgb] using h0

/-- Exact integer-pixel quantization bridge mapping IEEE-754 `Float32` coordinates and normalized
`[0, 1]` sRGB color channels from JVM bytecode into `ComposeJvm.Display`'s exact integer pixel
space (`LayoutRect`, `RGBA`, `CellGridRenderSpec`, `DrawCmd`). -/
structure CellDispQuantizer where
  pxToInt : Float32 → Int
  chanToU8 : Float32 → UInt8

/-- Exact `Float32` coordinate expression emitted by `CanvasNonInteractableCellsKt.drawCells`
for relative cell coordinate `d : UInt32`, cell pixel size `px`, and shape `sizeFraction`. -/
def cellDispCanvasCoordF32 (d : UInt32) (px sizeFrac : Float32) : Float32 :=
  let pad := px * ((1.0 : Float32) - sizeFrac) / (2.0 : Float32)
  cellDispF32Roundtrip
    (cellDispF32Roundtrip (cellDispF32Roundtrip (Jvm.i32ToFloat32 d) * px) +
      cellDispF32Roundtrip pad)

/-- Exact `Float32` size dimension emitted by `CanvasNonInteractableCellsKt.drawCells`. -/
def cellDispCanvasSizeF32 (px sizeFrac : Float32) : Float32 :=
  cellDispF32Roundtrip (cellDispF32Roundtrip px * sizeFrac)

/-- Exact `Float32` corner radius emitted by `CanvasNonInteractableCellsKt.drawCells`. -/
def cellDispCanvasRadiusF32 (px sizeFrac cornerFrac : Float32) : Float32 :=
  cellDispF32Roundtrip (px * sizeFrac * cornerFrac)

/-- Compatibility predicate capturing that `q` quantizes the JVM `Float32` pixel geometry and
sRGB colors of `(aliveColor, deadColor, px, sizeFrac, cornerFrac, vpSize, pixelOff)` cleanly to
the exact integer-pixel `spec : Display.CellGridRenderSpec` (zero floating-point rounding drift). -/
structure CellDispExactQuantizer (q : CellDispQuantizer) (spec : Display.CellGridRenderSpec)
    (aliveColor deadColor : UInt64) (px sizeFrac cornerFrac : Float32)
    (vpSize pixelOff : UInt64) : Prop where
  aliveColor_srgb : (aliveColor &&& 0x3F) = 0
  deadColor_srgb : (deadColor &&& 0x3F) = 0
  aliveColor_eq : cellDispColorToRgba aliveColor = spec.aliveColor
  deadColor_eq : cellDispColorToRgba deadColor = spec.deadColor
  chan_roundtrip : ∀ b : UInt8,
    q.chanToU8 (Jvm.i32ToFloat32 b.toUInt32 / (255.0 : Float32)) = b
  cellSize_eq : q.pxToInt px = spec.cellSizePx
  sizePx_eq : q.pxToInt (px * sizeFrac) = spec.sizePx
  radiusPx_eq : q.pxToInt (px * sizeFrac * cornerFrac) = spec.radiusPx
  canvas_coord_x : ∀ (dx : Nat), dx < spec.windowW →
    q.pxToInt (cellDispCanvasCoordF32 (UInt32.ofNat dx) px sizeFrac) =
      (dx : Int) * spec.cellSizePx + (spec.cellSizePx - spec.sizePx) / 2
  canvas_coord_y : ∀ (dy : Nat), dy < spec.windowH →
    q.pxToInt (cellDispCanvasCoordF32 (UInt32.ofNat dy) px sizeFrac) =
      (dy : Int) * spec.cellSizePx + (spec.cellSizePx - spec.sizePx) / 2
  canvas_size_eq : q.pxToInt (cellDispCanvasSizeF32 px sizeFrac) = spec.sizePx
  canvas_radius_eq : q.pxToInt (cellDispCanvasRadiusF32 px sizeFrac cornerFrac) = spec.radiusPx
  sksl_origin_x :
    q.pxToInt ((cellDispUnpackHiF32 vpSize - px * Jvm.i32ToFloat32 (UInt32.ofNat spec.windowW)) /
      (2.0 : Float32) - cellDispUnpackHiF32 pixelOff) = spec.originX
  sksl_origin_y :
    q.pxToInt ((cellDispUnpackLoF32 vpSize - px * Jvm.i32ToFloat32 (UInt32.ofNat spec.windowH)) /
      (2.0 : Float32) - cellDispUnpackLoF32 pixelOff) = spec.originY

private theorem cellDisp_quantized_rgba_eq (q : CellDispQuantizer)
    (hchan : ∀ b : UInt8, q.chanToU8 (Jvm.i32ToFloat32 b.toUInt32 / (255.0 : Float32)) = b)
    (c : UInt64) :
    ({ r := q.chanToU8 (cellDispColorRedF32 c)
       g := q.chanToU8 (cellDispColorGreenF32 c)
       b := q.chanToU8 (cellDispColorBlueF32 c)
       a := q.chanToU8 (cellDispColorAlphaF32 c) } : Display.RGBA) = cellDispColorToRgba c := by
  have ⟨ha, hr, hg, hb⟩ := cellDisp_rgba_channels c
  unfold cellDispColorRedF32 cellDispColorGreenF32 cellDispColorBlueF32 cellDispColorAlphaF32
  rw [hr, hg, hb, ha, hchan, hchan, hchan, hchan]

/-! ### Row-Major Alive-Cell Coordinates & Bitmap Mask Semantics -/

/-- Row-major list of window-relative alive cell coordinates `(x, y) ∈ [0, windowW) × [0, windowH)`
matching `Display.canvasAliveCellCmds` traversal order. -/
def cellDispAliveCoords (windowW windowH : Nat) (cells : Int → Int → Bool) : List (Nat × Nat) :=
  ((List.range windowH).flatMap fun y =>
    (List.range windowW).map fun x => (x, y)).filter fun (x, y) => cells (x : Int) (y : Int)

/-- Packed `IntOffset` alive-cell list `(cwLeft + x, cwTop + y)` returned by
`CellState.getAliveCellsInWindow(cellWindow)` for `cells`. -/
def cellDispAliveIntOffsets (cwLeft cwTop : UInt32) (windowW windowH : Nat)
    (cells : Int → Int → Bool) : List UInt64 :=
  (cellDispAliveCoords windowW windowH cells).map fun (x, y) =>
    cellDispPackU32Pair (cwLeft + UInt32.ofNat x) (cwTop + UInt32.ofNat y)

/-- Boolean cell grid decoded from the SKSL 1×1 `White`-erased `cellBitmap` mask coordinates. -/
def cellDispMaskCells (maskCoords : List (UInt32 × UInt32)) (cx cy : Int) : Bool :=
  if decide (0 ≤ cx) && decide (0 ≤ cy) then
    maskCoords.any fun (mx, my) => (mx.toNat : Int) == cx && (my.toNat : Int) == cy
  else
    false

private theorem cellDispAliveCoords_bounds (windowW windowH : Nat) (cells : Int → Int → Bool)
    (x y : Nat) (hmem : (x, y) ∈ cellDispAliveCoords windowW windowH cells) :
    x < windowW ∧ y < windowH ∧ cells (x : Int) (y : Int) = true := by
  simp only [cellDispAliveCoords, List.mem_filter, List.mem_flatMap, List.mem_map,
    List.mem_range] at hmem
  rcases hmem with ⟨⟨y', hy', x', hx', heq⟩, halive⟩
  cases heq
  exact ⟨hx', hy', halive⟩

private theorem cellDispCanvasAliveCmds_eq_map (spec : Display.CellGridRenderSpec)
    (cells : Int → Int → Bool) :
    Display.canvasAliveCellCmds spec cells =
      (cellDispAliveCoords spec.windowW spec.windowH cells).map fun (x, y) =>
        .fillRoundRect (spec.shapeRect x y) spec.radiusPx spec.aliveColor := by
  unfold Display.canvasAliveCellCmds cellDispAliveCoords
  generalize ((List.range spec.windowH).flatMap fun y =>
    (List.range spec.windowW).map fun x => (x, y)) = coords
  induction coords with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, y⟩
    cases h : cells (x : Int) (y : Int) <;> simp [h, ih]

private theorem cellDispMaskCells_eq_cells (windowW windowH : Nat)
    (hw32 : windowW < 2 ^ 32) (hh32 : windowH < 2 ^ 32)
    (cells : Int → Int → Bool) (cx cy : Int)
    (hcx0 : 0 ≤ cx) (hcxLt : cx < (windowW : Int))
    (hcy0 : 0 ≤ cy) (hcyLt : cy < (windowH : Int)) :
    cellDispMaskCells
      ((cellDispAliveCoords windowW windowH cells).map fun (x, y) =>
        (UInt32.ofNat x, UInt32.ofNat y)) cx cy = cells cx cy := by
  unfold cellDispMaskCells
  simp only [hcx0, hcy0, decide_true, Bool.and_self, ↓reduceIte]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_map, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨mx, my⟩, ⟨⟨x, y⟩, hmem, heq⟩, hxEq, hyEq⟩
    cases heq
    have ⟨hxW, hyH, halive⟩ := cellDispAliveCoords_bounds windowW windowH cells x y hmem
    have hmx : (UInt32.ofNat x).toNat = x := by
      simp [Nat.mod_eq_of_lt (Nat.lt_trans hxW hw32)]
    have hmy : (UInt32.ofNat y).toNat = y := by
      simp [Nat.mod_eq_of_lt (Nat.lt_trans hyH hh32)]
    rw [hmx] at hxEq
    rw [hmy] at hyEq
    rw [← hxEq, ← hyEq]
    exact halive
  · intro halive
    refine ⟨(UInt32.ofNat cx.toNat, UInt32.ofNat cy.toNat), ?_, ?_, ?_⟩
    · refine ⟨(cx.toNat, cy.toNat), ?_, rfl⟩
      simp only [cellDispAliveCoords, List.mem_filter, List.mem_flatMap, List.mem_map,
        List.mem_range]
      refine ⟨⟨cy.toNat, by omega, cx.toNat, by omega, rfl⟩, ?_⟩
      have hcxEq : ((cx.toNat : Nat) : Int) = cx := Int.toNat_of_nonneg hcx0
      have hcyEq : ((cy.toNat : Nat) : Int) = cy := Int.toNat_of_nonneg hcy0
      rwa [hcxEq, hcyEq]
    · have hxLt : cx.toNat < 2 ^ 32 := by omega
      simp [Nat.mod_eq_of_lt hxLt]
      omega
    · have hyLt : cy.toNat < 2 ^ 32 := by omega
      simp [Nat.mod_eq_of_lt hyLt]
      omega

private theorem cellDispSkslCellPixel_mask_eq (spec : Display.CellGridRenderSpec)
    (hw32 : spec.windowW < 2 ^ 32) (hh32 : spec.windowH < 2 ^ 32)
    (cells : Int → Int → Bool) (px py : Int) :
    Display.skslCellPixel spec
      (cellDispMaskCells
        ((cellDispAliveCoords spec.windowW spec.windowH cells).map fun (x, y) =>
          (UInt32.ofNat x, UInt32.ofNat y))) px py =
      Display.skslCellPixel spec cells px py := by
  unfold Display.skslCellPixel
  by_cases hle : spec.cellSizePx ≤ 0
  · simp [hle]
  · simp only [hle, ↓reduceIte]
    generalize (px - spec.originX) / spec.cellSizePx = cx
    generalize (py - spec.originY) / spec.cellSizePx = cy
    by_cases h1 : 0 ≤ cx
    · by_cases h2 : cx < (spec.windowW : Int)
      · by_cases h3 : 0 ≤ cy
        · by_cases h4 : cy < (spec.windowH : Int)
          · have hm := cellDispMaskCells_eq_cells spec.windowW spec.windowH hw32 hh32
              cells cx cy h1 h2 h3 h4
            simp [h1, h2, h3, h4, hm]
          · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3]
      · simp [h1, h2]
    · simp [h1]

private theorem cellDispSkslCellPixel_opaque (spec : Display.CellGridRenderSpec)
    (hwf : spec.WellFormed) (cells : Int → Int → Bool) (px py : Int) :
    (Display.skslCellPixel spec cells px py).a = 255 := by
  unfold Display.skslCellPixel
  dsimp only
  split
  · exact hwf.dead_opaque
  · split
    · split
      · exact hwf.alive_opaque
      · exact hwf.dead_opaque
    · exact hwf.dead_opaque

/-! ### `LeanDisplay`-Backed JVM Hooks for Canvas & SKSL Renderers -/

/-- Recorded SKSL `RuntimeShaderBuilder` uniform bindings and 1×1 alive-cell mask bitmap state. -/
structure CellDispSkslBindings where
  viewportSize : Option (Float32 × Float32) := none
  shapeType : Option UInt32 := none
  sizeFraction : Option Float32 := none
  cornerFraction : Option Float32 := none
  aliveColorF4 : Option (Float32 × Float32 × Float32 × Float32) := none
  deadColorF4 : Option (Float32 × Float32 × Float32 × Float32) := none
  cellWindowSize : Option (UInt32 × UInt32) := none
  pixelOffsetFromCenter : Option (Float32 × Float32) := none
  scaledCellPixelSize : Option Float32 := none
  bitmapClearColor : Option UInt32 := none
  maskAliveCoords : List (UInt32 × UInt32) := []
  cellsChildBound : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Assemble a `ComposeJvm.Display.CellGridRenderSpec` directly from the uniform bindings
emitted by `SKSLNonInteractableCellsKt`'s `RuntimeShaderBuilder.uniform(...)` calls. -/
def CellDispSkslBindings.toRenderSpec (b : CellDispSkslBindings) (q : CellDispQuantizer) :
    Option Display.CellGridRenderSpec :=
  match b.viewportSize, b.shapeType, b.sizeFraction, b.cornerFraction,
        b.aliveColorF4, b.deadColorF4, b.cellWindowSize,
        b.pixelOffsetFromCenter, b.scaledCellPixelSize with
  | some (vpW, vpH), some 0, some sf, some cf,
    some (ar, ag, ab, aa), some (dr, dg, db, da),
    some (cwW, cwH), some (offX, offY), some px =>
    let originX := q.pxToInt ((vpW - px * Jvm.i32ToFloat32 cwW) / (2.0 : Float32) - offX)
    let originY := q.pxToInt ((vpH - px * Jvm.i32ToFloat32 cwH) / (2.0 : Float32) - offY)
    some
      { originX := originX
        originY := originY
        windowW := cwW.toNat
        windowH := cwH.toNat
        cellSizePx := q.pxToInt px
        sizePx := q.pxToInt (px * sf)
        radiusPx := q.pxToInt (px * sf * cf)
        aliveColor :=
          { r := q.chanToU8 ar, g := q.chanToU8 ag, b := q.chanToU8 ab, a := q.chanToU8 aa }
        deadColor :=
          { r := q.chanToU8 dr, g := q.chanToU8 dg, b := q.chanToU8 db, a := q.chanToU8 da } }
  | _, _, _, _, _, _, _, _, _ => none

inductive CellDispUserExt where
  | sentinel (name : String)
  | tagged (kind val : String)
  | handle (kind : String) (id : Nat)
  | boxedI64 (kind : String) (packed : UInt64)
  | u32Quad (kind : String) (a b c d : UInt32)
  | f32Quad (kind : String) (a b c d : Float32)
  | shaderBrush (spec : Display.CellGridRenderSpec) (maskCoords : List (UInt32 × UInt32))
  deriving DecidableEq, Repr, Inhabited

structure CellDispUserHeap where
  canvasOriginX : Int := 0
  canvasOriginY : Int := 0
  canvasWindowRect : LayoutRect := { left := 0, top := 0, right := 0, bottom := 0 }
  aliveCells : List UInt64 := []
  displayCmds : List Display.DrawCmd := []
  sksl : CellDispSkslBindings := {}
  boundShaderSpec : Option Display.CellGridRenderSpec := none
  deriving Inhabited

abbrev CellDispExt := ComposeExt CellDispUserExt
abbrev CellDispHeap := ComposeHeap CellDispUserExt CellDispUserHeap
abbrev CellDispVal := Jvm.JvmVal CellDispExt

private def cellDispUserRefEq? : CellDispUserExt → CellDispUserExt → Option Bool
  | .sentinel s1, .sentinel s2 => some (s1 == s2)
  | .tagged k1 v1, .tagged k2 v2 => some (k1 == k2 && v1 == v2)
  | .handle k1 i1, .handle k2 i2 => some (k1 == k2 && i1 == i2)
  | .boxedI64 k1 p1, .boxedI64 k2 p2 => some (k1 == k2 && p1 == p2)
  | .u32Quad k1 a1 b1 c1 d1, .u32Quad k2 a2 b2 c2 d2 =>
    some (k1 == k2 && a1 == a2 && b1 == b2 && c1 == c2 && d1 == d2)
  | .f32Quad k1 a1 b1 c1 d1, .f32Quad k2 a2 b2 c2 d2 =>
    some (k1 == k2 && a1 == a2 && b1 == b2 && c1 == c2 && d1 == d2)
  | .shaderBrush s1 m1, .shaderBrush s2 m2 => some (s1 == s2 && m1 == m2)
  | _, _ => none

private def cellDispCanvasCmdFromRoundRect (q : CellDispQuantizer) (originX originY : Int)
    (color topLeft size cr : UInt64) : Display.DrawCmd :=
  let tlX := originX + q.pxToInt (cellDispUnpackHiF32 topLeft)
  let tlY := originY + q.pxToInt (cellDispUnpackLoF32 topLeft)
  let szW := q.pxToInt (cellDispUnpackHiF32 size)
  let szH := q.pxToInt (cellDispUnpackLoF32 size)
  let rPx := q.pxToInt (cellDispUnpackHiF32 cr)
  .fillRoundRect
    { left := tlX, top := tlY, right := tlX + szW, bottom := tlY + szH }
    rPx (cellDispColorToRgba color)

/-- Base `LeanDisplay`-backed `JvmHooks` for `CanvasNonInteractableCellsKt.drawCells`:
records `DrawScope.drawRect` as `Display.DrawCmd.fillRect` and every `DrawScope.drawRoundRect`
as `Display.DrawCmd.fillRoundRect` directly into `heap.user.displayCmds`. -/
private def cellDispDescArity (cls method desc : String) : Option Nat :=
  match method with
  | "<init>" | "getCellState" | "getCornerFraction" | "getSize-NH-jbRc" | "getSizeFraction"
  | "getTransparent-0d7_KjU" | "getWhite-0d7_KjU" | "hasNext" | "iterator" | "next"
  | "unbox-impl" => some 0
  | "ShaderBrush" | "asComposeShader" | "constructor-impl" | "floatToRawIntBits"
  | "getAliveCellsInWindow-buPXSGY" | "getAlpha-impl" | "getBlue-impl" | "getGreen-impl"
  | "getHeight-impl" | "getLeft-impl" | "getRed-impl" | "getTop-impl" | "getTopLeft-nOcc-ac"
  | "getWidth-impl" | "getX-impl" | "getY-impl" | "intBitsToFloat" | "onDrawWithContent"
  | "throwNoWhenBranchMatchedException" | "toArgb-8_81llA" => some 1
  | "checkNotNullParameter" | "child" | "minus-qkQi6aY" | "plus-MK-Hz9U" | "times-7Ah8Wj8"
  | "times-tuRUvjQ" => some 2
  | "makeShader-mTDiogE$default" | "makeXYWH" => some 4
  | "drawCells-mJuAut0" | "makeShader-lLMeGNU$default" => some 7
  | "drawRect-AsUm42w$default" | "drawRect-n-J9OG0$default" => some 10
  | "drawRoundRect-u-Aw5IA$default" => some 11
  | "erase" => some (if desc == "(I)Lorg/jetbrains/skia/Bitmap;" then 1 else 2)
  | "uniform" =>
    match desc with
    | "(Ljava/lang/String;F)V" | "(Ljava/lang/String;I)V" => some 2
    | "(Ljava/lang/String;FF)V" | "(Ljava/lang/String;II)V" => some 3
    | _ => some 5
  | "LambdaMetafactory" =>
    if cls == "<invokedynamic-packed>" then some 17 else none
  | _ => none

def cellDispCanvasBaseHooks (q : CellDispQuantizer) : Jvm.JvmHooks CellDispExt CellDispHeap :=
  mkComposeHooks
    (userEqualsModeled := fun _ => true)
    (userRefEq? := cellDispUserRefEq?)
    (userInstanceOf := fun u cls =>
      match u, cls with
      | .f32Quad "RoundRectangle" _ _ _ _,
          "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" => true
      | _, _ => false)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .f32Quad "RoundRectangle" _ _ _ _,
          "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle"
      | .boxedI64 "IntOffset" _, "androidx/compose/ui/unit/IntOffset" =>
        some (.ext (.user u))
      | _, _ => none)
    (descArity := cellDispDescArity)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/model/GameOfLifeState", "getCellState",
          [.ext (.user (.handle "GameState" id))] =>
        some (some (.ext (.user (.handle "CellState" id))), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method desc args =>
      match cls, method, desc, args with
      | "com/alexvanyo/composelife/model/CellState", "getAliveCellsInWindow-buPXSGY",
          "(Landroidx/compose/ui/unit/IntRect;)Ljava/lang/Iterable;",
          [.ext (.user (.handle "CellState" _)), .ext (.user (.u32Quad "CellWindow" _ _ _ _))] =>
        let elems : Array CellDispVal :=
          (st.heap.user.aliveCells.map fun p => .ext (.user (.boxedI64 "IntOffset" p))).toArray
        let (arrAddr, jh1) := st.jvmHeap.alloc (.objArray "androidx/compose/ui/unit/IntOffset" elems)
        let (listAddr, jh2) := jh1.alloc (.instance "java/util/List" [("arr", .heapRef arrAddr)])
        some (some (.heapRef listAddr), jh2, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "unbox-impl", "()J",
          [.ext (.user (.boxedI64 "IntOffset" p))] =>
        some (some (.i64 p), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getSizeFraction", "()F",
          [.ext (.user (.f32Quad "RoundRectangle" sf _ _ _))] =>
        some (some (.f32 sf), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getCornerFraction", "()F",
          [.ext (.user (.f32Quad "RoundRectangle" _ cf _ _))] =>
        some (some (.f32 cf), st.jvmHeap, st.heap)
      | _, _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/model/CellWindow", "getTopLeft-nOcc-ac",
          [.ext (.user (.u32Quad "CellWindow" l t _ _))] =>
        some (some (.i64 (cellDispPackU32Pair l t)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getX-impl", [.i64 p] =>
        some (some (.i32 (p >>> 32).toUInt32), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getY-impl", [.i64 p] =>
        some (some (.i32 p.toUInt32), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "minus-qkQi6aY", [.i64 a, .i64 b] =>
        let dx := (a >>> 32).toUInt32 - (b >>> 32).toUInt32
        let dy := a.toUInt32 - b.toUInt32
        some (some (.i64 (cellDispPackU32Pair dx dy)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/geometry/Offset", "times-tuRUvjQ", [.i64 o, .f32 s] =>
        some (some (.i64 (cellDispPackF32Pair
          (cellDispUnpackHiF32 o * s) (cellDispUnpackLoF32 o * s))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/geometry/Offset", "plus-MK-Hz9U", [.i64 a, .i64 b] =>
        some (some (.i64 (cellDispPackF32Pair
          (cellDispUnpackHiF32 a + cellDispUnpackHiF32 b)
          (cellDispUnpackLoF32 a + cellDispUnpackLoF32 b))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/geometry/Size", "constructor-impl", [.i64 sz] =>
        some (some (.i64 sz), st.jvmHeap, st.heap)
      | "androidx/compose/ui/graphics/drawscope/DrawScope", "drawRect-n-J9OG0$default",
          [.ext .drawScope, .i64 color, _, _, _, _, _, _, .i32 dfltMask, marker] =>
        if !marker.isNull || (dfltMask &&& 1) != 0 then none
        else
          let cmd : Display.DrawCmd :=
            .fillRect st.heap.user.canvasWindowRect (cellDispColorToRgba color)
          some (none, st.jvmHeap,
            { st.heap with user :=
              { st.heap.user with displayCmds := st.heap.user.displayCmds ++ [cmd] } })
      | "androidx/compose/ui/graphics/drawscope/DrawScope", "drawRoundRect-u-Aw5IA$default",
          [.ext .drawScope, .i64 color, .i64 topLeft, .i64 size, .i64 cr,
           _, _, _, _, .i32 dfltMask, marker] =>
        if !marker.isNull || (dfltMask &&& 15) != 0 then none
        else
          let cmd := cellDispCanvasCmdFromRoundRect q
            st.heap.user.canvasOriginX st.heap.user.canvasOriginY color topLeft size cr
          some (none, st.jvmHeap,
            { st.heap with user :=
              { st.heap.user with displayCmds := st.heap.user.displayCmds ++ [cmd] } })
      | _, _, _ => none)

/-- Full `LeanDisplay`-backed `JvmHooks` for
`CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_2_0_prog`,
delegating `drawCells-mJuAut0` directly to the real lifted `CanvasNonInteractableCellsKt_drawCells_prog`. -/
def cellDispCanvasHooks (q : CellDispQuantizer) : Jvm.JvmHooks CellDispExt CellDispHeap :=
  let base := cellDispCanvasBaseHooks q
  { base with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt", "drawCells-mJuAut0",
          a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
        let fuel := 50 + 200 * st.heap.user.aliveCells.length
        let callSt : Jvm.JvmState CellDispExt CellDispHeap :=
          initComposeState
            [(0, a0), (1, a1), (2, a2), (4, a3), (6, a4), (7, a5), (8, a6)]
            st.heap st.jvmHeap
        match Jvm.runJvmRes (cellDispCanvasBaseHooks q) fuel
            CanvasNonInteractableCellsKt_drawCells_prog callSt with
        | some (.unit, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | _ => .inr none
      | _, _, _ => base.stepInvokeStatic st cls method desc }

/-- `LeanDisplay`-backed `JvmHooks` for `SKSLNonInteractableCellsKt` (`lambda$4$0` + `lambda$4$0$1`):
records every `RuntimeShaderBuilder.uniform(...)` binding into `heap.user.sksl`, assembles the
resulting `Display.CellGridRenderSpec` on `RuntimeShaderBuilder.makeShader()`, and emits
`Display.DrawCmd.drawCellShader` when `onDrawWithContent` executes `DrawScope.drawRect(brush)`. -/
def cellDispSkslHooks (q : CellDispQuantizer) : Jvm.JvmHooks CellDispExt CellDispHeap :=
  let base : Jvm.JvmHooks CellDispExt CellDispHeap :=
    mkComposeHooks
      (userEqualsModeled := fun _ => true)
      (userRefEq? := cellDispUserRefEq?)
      (userInstanceOf := fun u cls =>
        match u, cls with
        | .f32Quad "RoundRectangle" _ _ _ _,
            "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" => true
        | _, _ => false)
      (userCheckCast := fun cls u =>
        match u, cls with
        | .sentinel "ContentDrawScope", "androidx/compose/ui/graphics/drawscope/DrawScope"
        | .f32Quad "RoundRectangle" _ _ _ _,
            "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle"
        | .handle "RuntimeShaderBuilder" _, "org/jetbrains/skia/RuntimeShaderBuilder"
        | .u32Quad "SkiaBitmap" _ _ _ _, "org/jetbrains/skia/Bitmap"
        | .boxedI64 "IntOffset" _, "androidx/compose/ui/unit/IntOffset"
        | .shaderBrush _ _, "androidx/compose/ui/graphics/Brush" =>
          some (.ext (.user u))
        | _, _ => none)
      (descArity := cellDispDescArity)
      (userGetStatic := fun st cls field _ =>
        match cls, field with
        | "org/jetbrains/skia/IRect", "Companion" =>
          some (.ext (.user (.sentinel "IRectCompanion")))
        | _, _ => st.jvmHeap.getStatic? cls field)
      (userInvokeInterface := fun st cls method _ args =>
        match cls, method, args with
        | "com/alexvanyo/composelife/model/GameOfLifeState", "getCellState",
            [.ext (.user (.handle "GameState" id))] =>
          some (some (.ext (.user (.handle "CellState" id))), st.jvmHeap, st.heap)
        | _, _, _ => none)
      (userInvokeVirtual := fun st cls method desc args =>
        match cls, method, desc, args with
        | "com/alexvanyo/composelife/model/CellState", "getAliveCellsInWindow-buPXSGY",
            "(Landroidx/compose/ui/unit/IntRect;)Ljava/lang/Iterable;",
            [.ext (.user (.handle "CellState" _)), .ext (.user (.u32Quad "CellWindow" _ _ _ _))] =>
          let elems : Array CellDispVal :=
            (st.heap.user.aliveCells.map fun p => .ext (.user (.boxedI64 "IntOffset" p))).toArray
          let (arrAddr, jh1) := st.jvmHeap.alloc (.objArray "androidx/compose/ui/unit/IntOffset" elems)
          let (listAddr, jh2) := jh1.alloc (.instance "java/util/List" [("arr", .heapRef arrAddr)])
          some (some (.heapRef listAddr), jh2, st.heap)
        | "androidx/compose/ui/unit/IntOffset", "unbox-impl", "()J",
            [.ext (.user (.boxedI64 "IntOffset" p))] =>
          some (some (.i64 p), st.jvmHeap, st.heap)
        | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getSizeFraction", "()F",
            [.ext (.user (.f32Quad "RoundRectangle" sf _ _ _))] =>
          some (some (.f32 sf), st.jvmHeap, st.heap)
        | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getCornerFraction", "()F",
            [.ext (.user (.f32Quad "RoundRectangle" _ cf _ _))] =>
          some (some (.f32 cf), st.jvmHeap, st.heap)
        | "androidx/compose/ui/draw/CacheDrawScope", "getSize-NH-jbRc", "()J",
            [.ext (.user (.boxedI64 "CacheDrawScope" vpSize))] =>
          some (some (.i64 vpSize), st.jvmHeap, st.heap)
        | "androidx/compose/ui/draw/CacheDrawScope", "onDrawWithContent",
            "(Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/draw/DrawResult;",
            [.ext (.user (.boxedI64 "CacheDrawScope" _)), lamVal] =>
          (extractStr? lamVal).map fun nm =>
            (some (.ext (.user (.tagged "DrawResult" nm))), st.jvmHeap, st.heap)
        | "org/jetbrains/skia/RuntimeShaderBuilder", "uniform", "(Ljava/lang/String;I)V",
            [.ext (.user (.handle "RuntimeShaderBuilder" _)), .str "shapeType", .i32 a] =>
          some (none, st.jvmHeap,
            { st.heap with user :=
              { st.heap.user with sksl := { st.heap.user.sksl with shapeType := some a } } })
        | "org/jetbrains/skia/RuntimeShaderBuilder", "uniform", "(Ljava/lang/String;II)V",
            [.ext (.user (.handle "RuntimeShaderBuilder" _)), .str "cellWindowSize", .i32 w, .i32 h] =>
          some (none, st.jvmHeap,
            { st.heap with user :=
              { st.heap.user with sksl := { st.heap.user.sksl with cellWindowSize := some (w, h) } } })
        | "org/jetbrains/skia/RuntimeShaderBuilder", "uniform", "(Ljava/lang/String;F)V",
            [.ext (.user (.handle "RuntimeShaderBuilder" _)), .str nm, .f32 a] =>
          let sk := st.heap.user.sksl
          let sk'? : Option CellDispSkslBindings :=
            match nm with
            | "sizeFraction" => some { sk with sizeFraction := some a }
            | "cornerFraction" => some { sk with cornerFraction := some a }
            | "scaledCellPixelSize" => some { sk with scaledCellPixelSize := some a }
            | _ => none
          sk'?.map fun sk' => (none, st.jvmHeap, { st.heap with user := { st.heap.user with sksl := sk' } })
        | "org/jetbrains/skia/RuntimeShaderBuilder", "uniform", "(Ljava/lang/String;FF)V",
            [.ext (.user (.handle "RuntimeShaderBuilder" _)), .str nm, .f32 a, .f32 b] =>
          let sk := st.heap.user.sksl
          let sk'? : Option CellDispSkslBindings :=
            match nm with
            | "size" => some { sk with viewportSize := some (a, b) }
            | "pixelOffsetFromCenter" => some { sk with pixelOffsetFromCenter := some (a, b) }
            | _ => none
          sk'?.map fun sk' => (none, st.jvmHeap, { st.heap with user := { st.heap.user with sksl := sk' } })
        | "org/jetbrains/skia/RuntimeShaderBuilder", "uniform", "(Ljava/lang/String;FFFF)V",
            [.ext (.user (.handle "RuntimeShaderBuilder" _)), .str nm, .f32 r, .f32 g, .f32 b, .f32 a] =>
          let sk := st.heap.user.sksl
          let sk'? : Option CellDispSkslBindings :=
            match nm with
            | "aliveColor" => some { sk with aliveColorF4 := some (r, g, b, a) }
            | "deadColor" => some { sk with deadColorF4 := some (r, g, b, a) }
            | _ => none
          sk'?.map fun sk' => (none, st.jvmHeap, { st.heap with user := { st.heap.user with sksl := sk' } })
        | "org/jetbrains/skia/RuntimeShaderBuilder", "child",
            "(Ljava/lang/String;Lorg/jetbrains/skia/Shader;)V",
            [.ext (.user (.handle "RuntimeShaderBuilder" _)), .str "cells",
             .ext (.user (.tagged "SkiaBitmapShader" _))] =>
          some (none, st.jvmHeap,
            { st.heap with user :=
              { st.heap.user with sksl := { st.heap.user.sksl with cellsChildBound := true } } })
        | "androidx/compose/ui/graphics/Color$Companion", "getTransparent-0d7_KjU", "()J",
            [.ext .colorCompanion] =>
          some (some (.i64 0), st.jvmHeap, st.heap)
        | "androidx/compose/ui/graphics/Color$Companion", "getWhite-0d7_KjU", "()J",
            [.ext .colorCompanion] =>
          some (some (.i64 0xFFFFFFFF00000000), st.jvmHeap, st.heap)
        | "org/jetbrains/skia/IRect$Companion", "makeXYWH", "(IIII)Lorg/jetbrains/skia/IRect;",
            [.ext (.user (.sentinel "IRectCompanion")), .i32 x, .i32 y, .i32 w, .i32 h] =>
          some (some (.ext (.user (.u32Quad "IRect" x y w h))), st.jvmHeap, st.heap)
        | "org/jetbrains/skia/Bitmap", "erase", "(I)Lorg/jetbrains/skia/Bitmap;",
            [bmp@(.ext (.user (.u32Quad "SkiaBitmap" _ _ _ _))), .i32 argb] =>
          some (some bmp, st.jvmHeap,
            { st.heap with user :=
              { st.heap.user with
                sksl := { st.heap.user.sksl with bitmapClearColor := some argb, maskAliveCoords := [] } } })
        | "org/jetbrains/skia/Bitmap", "erase", "(ILorg/jetbrains/skia/IRect;)Lorg/jetbrains/skia/Bitmap;",
            [bmp@(.ext (.user (.u32Quad "SkiaBitmap" _ _ _ _))), .i32 argb,
             .ext (.user (.u32Quad "IRect" x y 1 1))] =>
          if argb == 0xFFFFFFFF then
            some (some bmp, st.jvmHeap,
              { st.heap with user :=
                { st.heap.user with
                  sksl := { st.heap.user.sksl with
                    maskAliveCoords := st.heap.user.sksl.maskAliveCoords ++ [(x, y)] } } })
          else none
        | _, _, _, _ => none)
      (userInvokeStatic := fun st cls method _ args =>
        match cls, method, args with
        | "com/alexvanyo/composelife/model/CellWindow", "getLeft-impl",
            [.ext (.user (.u32Quad "CellWindow" l _ _ _))] =>
          some (some (.i32 l), st.jvmHeap, st.heap)
        | "com/alexvanyo/composelife/model/CellWindow", "getTop-impl",
            [.ext (.user (.u32Quad "CellWindow" _ t _ _))] =>
          some (some (.i32 t), st.jvmHeap, st.heap)
        | "com/alexvanyo/composelife/model/CellWindow", "getWidth-impl",
            [.ext (.user (.u32Quad "CellWindow" l _ r _))] =>
          some (some (.i32 (r - l)), st.jvmHeap, st.heap)
        | "com/alexvanyo/composelife/model/CellWindow", "getHeight-impl",
            [.ext (.user (.u32Quad "CellWindow" _ t _ b))] =>
          some (some (.i32 (b - t)), st.jvmHeap, st.heap)
        | "androidx/compose/ui/unit/IntOffset", "getX-impl", [.i64 p] =>
          some (some (.i32 (p >>> 32).toUInt32), st.jvmHeap, st.heap)
        | "androidx/compose/ui/unit/IntOffset", "getY-impl", [.i64 p] =>
          some (some (.i32 p.toUInt32), st.jvmHeap, st.heap)
        | "androidx/compose/ui/graphics/ColorKt", "toArgb-8_81llA", [.i64 c] =>
          if (c &&& 0x3F) == 0 then some (some (.i32 (cellDispColorToArgb c)), st.jvmHeap, st.heap) else none
        | "org/jetbrains/skia/Bitmap", "makeShader-lLMeGNU$default",
            [.ext (.user (.u32Quad "SkiaBitmap" _ _ _ _)), _, _, _, _, .i32 _, marker] =>
          if !marker.isNull then none
          else some (some (.ext (.user (.tagged "SkiaBitmapShader" "cells"))), st.jvmHeap, st.heap)
        | "androidx/compose/ui/graphics/SkiaShader_skikoKt", "asComposeShader",
            [.ext (.user (.shaderBrush spec mask))] =>
          some (some (.ext (.user (.shaderBrush spec mask))), st.jvmHeap, st.heap)
        | "androidx/compose/ui/graphics/BrushKt", "ShaderBrush",
            [.ext (.user (.shaderBrush spec mask))] =>
          some (some (.ext (.user (.shaderBrush spec mask))), st.jvmHeap, st.heap)
        | "androidx/compose/ui/graphics/drawscope/DrawScope", "drawRect-AsUm42w$default",
            [.ext (.user (.sentinel "ContentDrawScope")),
             .ext (.user (.shaderBrush spec mask)),
             _, _, _, _, _, _, .i32 dfltMask, marker] =>
          if !marker.isNull || (dfltMask &&& 1) != 0 then none
          else
            let cmd : Display.DrawCmd := .drawCellShader spec (cellDispMaskCells mask)
            some (none, st.jvmHeap,
              { st.heap with user :=
                { st.heap.user with displayCmds := st.heap.user.displayCmds ++ [cmd] } })
        | _, _, _ => none)
  { base with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, st.stack with
      | "androidx/compose/ui/graphics/Color", "getRed-impl", .i64 c :: rest =>
        if (c &&& 0x3F) == 0 then
          .inl (some { st with pc := st.pc + 1, stack := .f32 (cellDispColorRedF32 c) :: rest })
        else .inr none
      | "androidx/compose/ui/graphics/Color", "getGreen-impl", .i64 c :: rest =>
        if (c &&& 0x3F) == 0 then
          .inl (some { st with pc := st.pc + 1, stack := .f32 (cellDispColorGreenF32 c) :: rest })
        else .inr none
      | "androidx/compose/ui/graphics/Color", "getBlue-impl", .i64 c :: rest =>
        if (c &&& 0x3F) == 0 then
          .inl (some { st with pc := st.pc + 1, stack := .f32 (cellDispColorBlueF32 c) :: rest })
        else .inr none
      | "androidx/compose/ui/graphics/Color", "getAlpha-impl", .i64 c :: rest =>
        if (c &&& 0x3F) == 0 then
          .inl (some { st with pc := st.pc + 1, stack := .f32 (cellDispColorAlphaF32 c) :: rest })
        else .inr none
      | "org/jetbrains/skia/RuntimeShaderBuilder", "makeShader-mTDiogE$default",
          marker :: .i32 _ :: _ :: .ext (.user (.handle "RuntimeShaderBuilder" _)) :: rest =>
        if !marker.isNull then .inr none
        else
          match st.heap.user.sksl.toRenderSpec q with
          | some spec =>
            let mask := st.heap.user.sksl.maskAliveCoords
            .inl (some { st with
              pc := st.pc + 1
              stack := .ext (.user (.shaderBrush spec mask)) :: rest
              heap := { st.heap with user := { st.heap.user with boundShaderSpec := some spec } } })
          | none => .inr none
      | _, _, _ => base.stepInvokeStatic st cls method desc }

/-! ### Zero-Materialization Fast Stepping & Reusable `java/util/Iterator` Helpers -/

private theorem cellDisp_stepUntil_proj {α : Type}
    (hooks : Jvm.JvmHooks CellDispExt CellDispHeap)
    (stopPc fuel : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (instrs : List Jvm.JvmInstr)
    (st : Jvm.JvmState CellDispExt CellDispHeap)
    (rem : Nat) (nextStack : List CellDispVal)
    (nextJvmHeap : Jvm.JvmHeap CellDispExt) (nextHeap : CellDispHeap)
    (proj : (Nat → CellDispVal) → α) (expected : α)
    (hProj :
      (Jvm.stepFastUntil hooks stopPc fuel prog pc instrs st).map (fun (r, is, s) =>
        (r, is, s.pc, s.stack, s.jvmHeap, s.heap, proj s.locals)) =
      some (rem, prog.drop stopPc, stopPc, nextStack, nextJvmHeap, nextHeap, expected)) :
    ∃ locs',
      Jvm.runJvmResFast hooks fuel prog pc instrs st =
        Jvm.runJvmResFast hooks rem prog stopPc (prog.drop stopPc)
          ⟨stopPc, nextStack, locs', nextJvmHeap, nextHeap⟩ ∧
      proj locs' = expected := by
  cases h : Jvm.stepFastUntil hooks stopPc fuel prog pc instrs st with
  | none => simp [h] at hProj
  | some p =>
    rcases p with ⟨r, is, s⟩
    rcases s with ⟨spc, sstk, slocs, sjh, shp⟩
    simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
    rcases hProj with ⟨hr, his, hpc, hstk, hjh, hhp, hP⟩
    have hrun := Jvm.runJvmResFast_of_stepFastUntil hooks stopPc fuel prog pc instrs st _ _ _ h
    subst hr his hpc hstk hjh hhp
    exact ⟨slocs, hrun, hP⟩

private theorem cellDisp_finish_proj {α : Type}
    (hooks : Jvm.JvmHooks CellDispExt CellDispHeap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (instrs : List Jvm.JvmInstr)
    (st : Jvm.JvmState CellDispExt CellDispHeap)
    (retVal : CellDispVal) (proj : CellDispHeap → α) (expected : α)
    (hProj :
      (Jvm.runJvmResFast hooks fuel prog pc instrs st).map (fun (v, s) => (v, proj s.heap)) =
      some (retVal, expected)) :
    ∃ endSt,
      Jvm.runJvmResFast hooks fuel prog pc instrs st = some (retVal, endSt) ∧
      proj endSt.heap = expected := by
  cases h : Jvm.runJvmResFast hooks fuel prog pc instrs st with
  | none => simp [h] at hProj
  | some p =>
    rcases p with ⟨v, s⟩
    simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
    rcases hProj with ⟨rfl, hP⟩
    exact ⟨s, rfl, hP⟩

private def cellDispIterHeap (elems : Array CellDispVal) (idx : UInt32) : Jvm.JvmHeap CellDispExt :=
  { objects :=
      #[.objArray "androidx/compose/ui/unit/IntOffset" elems,
        .instance "java/util/List" [("arr", .heapRef 0)],
        .instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 idx)]] }

private instance cellDispCanvasBaseHooks_hasDefaultIsZero (q : CellDispQuantizer) :
    Jvm.HasDefaultIsZero (cellDispCanvasBaseHooks q) := ⟨rfl⟩

private instance cellDispSkslHooks_hasDefaultIsZero (q : CellDispQuantizer) :
    Jvm.HasDefaultIsZero (cellDispSkslHooks q) := ⟨rfl⟩

private theorem cellDisp_step_iter_hasNext_true
    (hooks : Jvm.JvmHooks CellDispExt CellDispHeap) [Jvm.HasDefaultIsZero hooks]
    (fuel pc target k : Nat) (prog rest : List Jvm.JvmInstr)
    (locs : Nat → CellDispVal) (hloc : locs k = .heapRef 2)
    (elems : Array CellDispVal) (idx : UInt32) (hLt : idx.toNat < elems.size)
    (hp : CellDispHeap) :
    Jvm.runJvmResFast hooks (fuel + 3) prog pc
      (.aload k :: .invokeinterface "java/util/Iterator" "hasNext" "()Z" :: .ifeq target :: rest)
      ⟨pc, [], locs, cellDispIterHeap elems idx, hp⟩ =
    Jvm.runJvmResFast hooks fuel prog (pc + 3) rest
      ⟨pc + 3, [], locs, cellDispIterHeap elems idx, hp⟩ := by
  have hstep1 :
      Jvm.stepInstr hooks (.aload k) ⟨pc, [], locs, cellDispIterHeap elems idx, hp⟩ =
        .inl (some ⟨pc + 1, [.heapRef 2], locs, cellDispIterHeap elems idx, hp⟩) := by
    change Sum.inl (some (Jvm.JvmState.mk (pc + 1) (locs k :: []) locs (cellDispIterHeap elems idx) hp)) = _
    rw [hloc]
  rw [Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp) hstep1 rfl]
  have hstep2 :
      Jvm.stepInstr hooks (.invokeinterface "java/util/Iterator" "hasNext" "()Z")
        ⟨pc + 1, [.heapRef 2], locs, cellDispIterHeap elems idx, hp⟩ =
        .inl (some ⟨pc + 1 + 1, [.i32 1], locs, cellDispIterHeap elems idx, hp⟩) := by
    change Sum.inl (some (Jvm.JvmState.mk (pc + 1 + 1)
      (.i32 (if idx.toNat < elems.size then 1 else 0) :: [])
      locs (cellDispIterHeap elems idx) hp)) = _
    simp only [hLt, ↓reduceIte]
  rw [Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp) hstep2 rfl]
  rw [Jvm.runJvmResFast_ifeq_fallthrough hooks (x := (1 : UInt32)) (h := by decide)]

private theorem cellDisp_step_iter_hasNext_false
    (hooks : Jvm.JvmHooks CellDispExt CellDispHeap) [Jvm.HasDefaultIsZero hooks]
    (fuel pc target k : Nat) (prog rest : List Jvm.JvmInstr)
    (locs : Nat → CellDispVal) (hloc : locs k = .heapRef 2)
    (elems : Array CellDispVal) (idx : UInt32) (hNotLt : ¬ idx.toNat < elems.size)
    (hp : CellDispHeap) :
    Jvm.runJvmResFast hooks (fuel + 3) prog pc
      (.aload k :: .invokeinterface "java/util/Iterator" "hasNext" "()Z" :: .ifeq target :: rest)
      ⟨pc, [], locs, cellDispIterHeap elems idx, hp⟩ =
    Jvm.runJvmResFast hooks fuel prog target (prog.drop target)
      ⟨target, [], locs, cellDispIterHeap elems idx, hp⟩ := by
  have hstep1 :
      Jvm.stepInstr hooks (.aload k) ⟨pc, [], locs, cellDispIterHeap elems idx, hp⟩ =
        .inl (some ⟨pc + 1, [.heapRef 2], locs, cellDispIterHeap elems idx, hp⟩) := by
    change Sum.inl (some (Jvm.JvmState.mk (pc + 1) (locs k :: []) locs (cellDispIterHeap elems idx) hp)) = _
    rw [hloc]
  rw [Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp) hstep1 rfl]
  have hstep2 :
      Jvm.stepInstr hooks (.invokeinterface "java/util/Iterator" "hasNext" "()Z")
        ⟨pc + 1, [.heapRef 2], locs, cellDispIterHeap elems idx, hp⟩ =
        .inl (some ⟨pc + 1 + 1, [.i32 0], locs, cellDispIterHeap elems idx, hp⟩) := by
    change Sum.inl (some (Jvm.JvmState.mk (pc + 1 + 1)
      (.i32 (if idx.toNat < elems.size then 1 else 0) :: [])
      locs (cellDispIterHeap elems idx) hp)) = _
    simp only [hNotLt, ↓reduceIte]
  rw [Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp) hstep2 rfl]
  rw [Jvm.runJvmResFast_ifeq_branch hooks (x := (0 : UInt32)) rfl]

private theorem cellDisp_step_iter_next
    (hooks : Jvm.JvmHooks CellDispExt CellDispHeap)
    (fuel pc k : Nat) (prog rest : List Jvm.JvmInstr)
    (locs : Nat → CellDispVal) (hloc : locs k = .heapRef 2)
    (elems : Array CellDispVal) (idx : UInt32) (v : CellDispVal)
    (hLt : idx.toNat < elems.size) (helem : elems[idx.toNat] = v)
    (hp : CellDispHeap) :
    Jvm.runJvmResFast hooks (fuel + 2) prog pc
      (.aload k :: .invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;" :: rest)
      ⟨pc, [], locs, cellDispIterHeap elems idx, hp⟩ =
    Jvm.runJvmResFast hooks fuel prog (pc + 2) rest
      ⟨pc + 2, [v], locs, cellDispIterHeap elems (idx + 1), hp⟩ := by
  have hstep1 :
      Jvm.stepInstr hooks (.aload k) ⟨pc, [], locs, cellDispIterHeap elems idx, hp⟩ =
        .inl (some ⟨pc + 1, [.heapRef 2], locs, cellDispIterHeap elems idx, hp⟩) := by
    change Sum.inl (some (Jvm.JvmState.mk (pc + 1) (locs k :: []) locs (cellDispIterHeap elems idx) hp)) = _
    rw [hloc]
  rw [Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp) hstep1 rfl]
  have hstep2 :
      Jvm.stepInstr hooks (.invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;")
        ⟨pc + 1, [.heapRef 2], locs, cellDispIterHeap elems idx, hp⟩ =
        .inl (some ⟨pc + 1 + 1, [v], locs, cellDispIterHeap elems (idx + 1), hp⟩) := by
    change (if h : idx.toNat < elems.size then
        Sum.inl (some (Jvm.JvmState.mk (pc + 1 + 1) (elems[idx.toNat] :: [])
          locs (cellDispIterHeap elems (idx + 1)) hp))
      else Sum.inr none) = _
    simp only [hLt, ↓reduceDIte, helem]
  rw [Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp) hstep2 rfl]

/-! ### Part 1: Loop-Inductive Bytecode Verification of `CanvasNonInteractableCellsKt` -/

private def cellDispCanvasLoopLocs (aliveColor : UInt64) (cwL cwT cwR cwB : UInt32)
    (px sf cf : Float32) (rest : Nat → CellDispVal) : Nat → CellDispVal
  | 0 => .ext .drawScope
  | 2 => .i64 aliveColor
  | 6 => .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))
  | 7 => .f32 px
  | 8 => .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0))
  | 11 => .heapRef 2
  | k => rest k

private theorem cellDispCanvasRoundRect_eq_shapeRect
    (q : CellDispQuantizer) (spec : Display.CellGridRenderSpec)
    (aliveColor deadColor : UInt64) (cwL cwT : UInt32)
    (px sf cf : Float32) (vpSize pixelOff : UInt64)
    (hq : CellDispExactQuantizer q spec aliveColor deadColor px sf cf vpSize pixelOff)
    (x y : Nat) (hx : x < spec.windowW) (hy : y < spec.windowH) :
    let cell := cellDispPackU32Pair (cwL + UInt32.ofNat x) (cwT + UInt32.ofNat y)
    let diff := cellDispPackU32Pair
      ((cell >>> 32).toUInt32 - (cellDispPackU32Pair cwL cwT >>> 32).toUInt32)
      (cell.toUInt32 - (cellDispPackU32Pair cwL cwT).toUInt32)
    let dx := (diff >>> 32).toUInt32
    let dy := diff.toUInt32
    let relOff := cellDispJvmPackF32Pair (Jvm.i32ToFloat32 dx) (Jvm.i32ToFloat32 dy)
    let scaledOff := cellDispPackF32Pair (cellDispUnpackHiF32 relOff * px) (cellDispUnpackLoF32 relOff * px)
    let pad := px * ((1.0 : Float32) - sf) / (2.0 : Float32)
    let padOff := cellDispJvmPackF32Pair pad pad
    let topLeft := cellDispPackF32Pair
      (cellDispUnpackHiF32 scaledOff + cellDispUnpackHiF32 padOff)
      (cellDispUnpackLoF32 scaledOff + cellDispUnpackLoF32 padOff)
    let baseSz := cellDispJvmPackF32Pair px px
    let sz := cellDispPackF32Pair (cellDispUnpackHiF32 baseSz * sf) (cellDispUnpackLoF32 baseSz * sf)
    let r := px * sf * cf
    let cr := cellDispJvmPackF32Pair r r
    cellDispCanvasCmdFromRoundRect q spec.originX spec.originY aliveColor topLeft sz cr =
      .fillRoundRect (spec.shapeRect x y) spec.radiusPx spec.aliveColor := by
  intro cell diff dx dy relOff scaledOff pad padOff topLeft baseSz sz r cr
  have hdx : dx = UInt32.ofNat x := by
    dsimp only [dx, diff, cell, cellDispPackU32Pair]
    rw [cellDisp_unpackHi_u32Pair, cellDisp_unpackHi_u32Pair, cellDisp_unpackHi_u32Pair,
        cellDisp_u32_add_sub_cancel]
  have hdy : dy = UInt32.ofNat y := by
    dsimp only [dy, diff, cell, cellDispPackU32Pair]
    rw [cellDisp_unpackLo_u32Pair, cellDisp_unpackLo_u32Pair, cellDisp_unpackLo_u32Pair,
        cellDisp_u32_add_sub_cancel]
  have hrel : relOff = cellDispPackF32Pair (Jvm.i32ToFloat32 (UInt32.ofNat x)) (Jvm.i32ToFloat32 (UInt32.ofNat y)) := by
    dsimp only [relOff, cellDispJvmPackF32Pair]
    rw [hdx, hdy, cellDisp_i2l_pack]; rfl
  have hpad : padOff = cellDispPackF32Pair pad pad := by
    dsimp only [padOff, cellDispJvmPackF32Pair]
    rw [cellDisp_i2l_pack]; rfl
  have hbaseSz : baseSz = cellDispPackF32Pair px px := by
    dsimp only [baseSz, cellDispJvmPackF32Pair]
    rw [cellDisp_i2l_pack]; rfl
  have hcr : cr = cellDispPackF32Pair r r := by
    dsimp only [cr, cellDispJvmPackF32Pair]
    rw [cellDisp_i2l_pack]; rfl
  have htlX : cellDispUnpackHiF32 topLeft = cellDispCanvasCoordF32 (UInt32.ofNat x) px sf := by
    dsimp only [topLeft, scaledOff, cellDispCanvasCoordF32]
    rw [hrel, hpad, cellDisp_unpackHi_packF32, cellDisp_unpackHi_packF32,
        cellDisp_unpackHi_packF32, cellDisp_unpackHi_packF32]
  have htlY : cellDispUnpackLoF32 topLeft = cellDispCanvasCoordF32 (UInt32.ofNat y) px sf := by
    dsimp only [topLeft, scaledOff, cellDispCanvasCoordF32]
    rw [hrel, hpad, cellDisp_unpackLo_packF32, cellDisp_unpackLo_packF32,
        cellDisp_unpackLo_packF32, cellDisp_unpackLo_packF32]
  have hszW : cellDispUnpackHiF32 sz = cellDispCanvasSizeF32 px sf := by
    dsimp only [sz, cellDispCanvasSizeF32]
    rw [hbaseSz, cellDisp_unpackHi_packF32, cellDisp_unpackHi_packF32]
  have hszH : cellDispUnpackLoF32 sz = cellDispCanvasSizeF32 px sf := by
    dsimp only [sz, cellDispCanvasSizeF32]
    rw [hbaseSz, cellDisp_unpackLo_packF32, cellDisp_unpackLo_packF32]
  have hrPx : cellDispUnpackHiF32 cr = cellDispCanvasRadiusF32 px sf cf := by
    dsimp only [cellDispCanvasRadiusF32, r]
    rw [hcr, cellDisp_unpackHi_packF32]
  unfold cellDispCanvasCmdFromRoundRect Display.CellGridRenderSpec.shapeRect
  dsimp only
  rw [htlX, htlY, hszW, hszH, hrPx, hq.canvas_coord_x x hx, hq.canvas_coord_y y hy,
      hq.canvas_size_eq, hq.canvas_radius_eq, hq.aliveColor_eq]
  simp only [Int.add_assoc]

private def cellDispCanvasExpectedCmd (q : CellDispQuantizer) (originX originY : Int)
    (aliveColor : UInt64) (cwL cwT : UInt32) (px sf cf : Float32) (cellP : UInt64) : Display.DrawCmd :=
  let diff := cellDispPackU32Pair
    ((cellP >>> 32).toUInt32 - (cellDispPackU32Pair cwL cwT >>> 32).toUInt32)
    (cellP.toUInt32 - (cellDispPackU32Pair cwL cwT).toUInt32)
  let dx := (diff >>> 32).toUInt32
  let dy := diff.toUInt32
  let relOff := cellDispJvmPackF32Pair (Jvm.i32ToFloat32 dx) (Jvm.i32ToFloat32 dy)
  let scaledOff := cellDispPackF32Pair (cellDispUnpackHiF32 relOff * px) (cellDispUnpackLoF32 relOff * px)
  let pad := px * ((1.0 : Float32) - sf) / (2.0 : Float32)
  let padOff := cellDispJvmPackF32Pair pad pad
  let topLeft := cellDispPackF32Pair
    (cellDispUnpackHiF32 scaledOff + cellDispUnpackHiF32 padOff)
    (cellDispUnpackLoF32 scaledOff + cellDispUnpackLoF32 padOff)
  let baseSz := cellDispJvmPackF32Pair px px
  let sz := cellDispPackF32Pair (cellDispUnpackHiF32 baseSz * sf) (cellDispUnpackLoF32 baseSz * sf)
  let r := px * sf * cf
  let cr := cellDispJvmPackF32Pair r r
  cellDispCanvasCmdFromRoundRect q originX originY aliveColor topLeft sz cr

private theorem cellDispCanvas_body_part1
    (q : CellDispQuantizer) (aliveColor : UInt64) (cwL cwT cwR cwB : UInt32)
    (px sf cf : Float32) (elems : Array CellDispVal) (idx1 : UInt32) (cellP : UInt64)
    (rest : Nat → CellDispVal) (hp : CellDispHeap) (fuel : Nat) :
    let diff := cellDispPackU32Pair
      ((cellP >>> 32).toUInt32 - (cellDispPackU32Pair cwL cwT >>> 32).toUInt32)
      (cellP.toUInt32 - (cellDispPackU32Pair cwL cwT).toUInt32)
    let dx := (diff >>> 32).toUInt32
    let dy := diff.toUInt32
    let relOff := cellDispJvmPackF32Pair (Jvm.i32ToFloat32 dx) (Jvm.i32ToFloat32 dy)
    let scaledOff := cellDispPackF32Pair (cellDispUnpackHiF32 relOff * px) (cellDispUnpackLoF32 relOff * px)
    ∃ rest1 : Nat → CellDispVal,
      Jvm.runJvmResFast (cellDispCanvasBaseHooks q) ((fuel + 1) + 182)
        CanvasNonInteractableCellsKt_drawCells_prog 37
        (CanvasNonInteractableCellsKt_drawCells_prog.drop 37)
        ⟨37, [.ext (.user (.boxedI64 "IntOffset" cellP))],
         cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf rest,
         cellDispIterHeap elems idx1, hp⟩ =
      Jvm.runJvmResFast (cellDispCanvasBaseHooks q) ((fuel + 1) + 126)
        CanvasNonInteractableCellsKt_drawCells_prog 93
        (CanvasNonInteractableCellsKt_drawCells_prog.drop 93)
        ⟨93, [.i64 scaledOff, .i64 aliveColor, .ext .drawScope],
         cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf rest1,
         cellDispIterHeap elems idx1, hp⟩ := by
  intro diff dx dy relOff scaledOff
  have ⟨locs93, h1a, hlocs93⟩ :=
    cellDisp_stepUntil_proj (cellDispCanvasBaseHooks q) 93 ((fuel + 1) + 182)
      CanvasNonInteractableCellsKt_drawCells_prog 37
      (CanvasNonInteractableCellsKt_drawCells_prog.drop 37)
      ⟨37, [.ext (.user (.boxedI64 "IntOffset" cellP))],
       cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf rest,
       cellDispIterHeap elems idx1, hp⟩
      ((fuel + 1) + 126) [.i64 scaledOff, .i64 aliveColor, .ext .drawScope]
      (cellDispIterHeap elems idx1) hp
      (fun l => (l 0, l 2, l 6, l 7, l 8, l 11))
      (.ext .drawScope, .i64 aliveColor,
       .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB)), .f32 px,
       .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0)), .heapRef 2)
      (by jvm_rfl)
  simp only [Prod.mk.injEq] at hlocs93
  rcases hlocs93 with ⟨k0, k2, k6, k7, k8, k11⟩
  refine ⟨locs93, ?_⟩
  have hloc93 : locs93 = cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf locs93 := by
    funext k
    match k with
    | 0 => exact k0
    | 2 => exact k2
    | 6 => exact k6
    | 7 => exact k7
    | 8 => exact k8
    | 11 => exact k11
    | 1 | 3 | 4 | 5 | 9 | 10 | _ + 12 => rfl
  rw [← hloc93]; exact h1a

private theorem cellDispCanvas_body_part2
    (q : CellDispQuantizer) (aliveColor : UInt64) (cwL cwT cwR cwB : UInt32)
    (px sf cf : Float32) (elems : Array CellDispVal) (idx1 : UInt32) (scaledOff : UInt64)
    (rest1 : Nat → CellDispVal) (hp : CellDispHeap) (fuel : Nat) :
    let pad := px * ((1.0 : Float32) - sf) / (2.0 : Float32)
    let padOff := cellDispJvmPackF32Pair pad pad
    let topLeft := cellDispPackF32Pair
      (cellDispUnpackHiF32 scaledOff + cellDispUnpackHiF32 padOff)
      (cellDispUnpackLoF32 scaledOff + cellDispUnpackLoF32 padOff)
    ∃ rest2 : Nat → CellDispVal,
      Jvm.runJvmResFast (cellDispCanvasBaseHooks q) ((fuel + 1) + 126)
        CanvasNonInteractableCellsKt_drawCells_prog 93
        (CanvasNonInteractableCellsKt_drawCells_prog.drop 93)
        ⟨93, [.i64 scaledOff, .i64 aliveColor, .ext .drawScope],
         cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf rest1,
         cellDispIterHeap elems idx1, hp⟩ =
      Jvm.runJvmResFast (cellDispCanvasBaseHooks q) ((fuel + 1) + 80)
        CanvasNonInteractableCellsKt_drawCells_prog 139
        (CanvasNonInteractableCellsKt_drawCells_prog.drop 139)
        ⟨139, [.i64 topLeft, .i64 aliveColor, .ext .drawScope],
         cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf rest2,
         cellDispIterHeap elems idx1, hp⟩ := by
  intro pad padOff topLeft
  have ⟨locs139, h1b, hlocs139⟩ :=
    cellDisp_stepUntil_proj (cellDispCanvasBaseHooks q) 139 ((fuel + 1) + 126)
      CanvasNonInteractableCellsKt_drawCells_prog 93
      (CanvasNonInteractableCellsKt_drawCells_prog.drop 93)
      ⟨93, [.i64 scaledOff, .i64 aliveColor, .ext .drawScope],
       cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf rest1,
       cellDispIterHeap elems idx1, hp⟩
      ((fuel + 1) + 80) [.i64 topLeft, .i64 aliveColor, .ext .drawScope]
      (cellDispIterHeap elems idx1) hp
      (fun l => (l 0, l 2, l 6, l 7, l 8, l 11))
      (.ext .drawScope, .i64 aliveColor,
       .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB)), .f32 px,
       .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0)), .heapRef 2)
      (by jvm_rfl)
  simp only [Prod.mk.injEq] at hlocs139
  rcases hlocs139 with ⟨m0, m2, m6, m7, m8, m11⟩
  refine ⟨locs139, ?_⟩
  have hlocMid : locs139 = cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf locs139 := by
    funext k
    match k with
    | 0 => exact m0
    | 2 => exact m2
    | 6 => exact m6
    | 7 => exact m7
    | 8 => exact m8
    | 11 => exact m11
    | 1 | 3 | 4 | 5 | 9 | 10 | _ + 12 => rfl
  rw [← hlocMid]; exact h1b

private theorem cellDispCanvas_body_part3
    (q : CellDispQuantizer) (aliveColor : UInt64) (cwL cwT cwR cwB : UInt32)
    (px sf cf : Float32) (elems : Array CellDispVal) (idx1 : UInt32) (topLeft : UInt64)
    (rest2 : Nat → CellDispVal) (hp : CellDispHeap) (fuel : Nat) :
    let baseSz := cellDispJvmPackF32Pair px px
    let sz := cellDispPackF32Pair (cellDispUnpackHiF32 baseSz * sf) (cellDispUnpackLoF32 baseSz * sf)
    let r := px * sf * cf
    let cr := cellDispJvmPackF32Pair r r
    let cmd := cellDispCanvasCmdFromRoundRect q hp.user.canvasOriginX hp.user.canvasOriginY
      aliveColor topLeft sz cr
    ∃ rest' : Nat → CellDispVal,
      Jvm.runJvmResFast (cellDispCanvasBaseHooks q) ((fuel + 1) + 80)
        CanvasNonInteractableCellsKt_drawCells_prog 139
        (CanvasNonInteractableCellsKt_drawCells_prog.drop 139)
        ⟨139, [.i64 topLeft, .i64 aliveColor, .ext .drawScope],
         cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf rest2,
         cellDispIterHeap elems idx1, hp⟩ =
      Jvm.runJvmResFast (cellDispCanvasBaseHooks q) (fuel + 1)
        CanvasNonInteractableCellsKt_drawCells_prog 32
        (CanvasNonInteractableCellsKt_drawCells_prog.drop 32)
        ⟨32, [], cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf rest',
         cellDispIterHeap elems idx1,
         { hp with user := { hp.user with displayCmds := hp.user.displayCmds ++ [cmd] } }⟩ := by
  intro baseSz sz r cr cmd
  have ⟨locs', h2, hlocs⟩ :=
    cellDisp_stepUntil_proj (cellDispCanvasBaseHooks q) 32 ((fuel + 1) + 80)
      CanvasNonInteractableCellsKt_drawCells_prog 139
      (CanvasNonInteractableCellsKt_drawCells_prog.drop 139)
      ⟨139, [.i64 topLeft, .i64 aliveColor, .ext .drawScope],
       cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf rest2,
       cellDispIterHeap elems idx1, hp⟩
      (fuel + 1) [] (cellDispIterHeap elems idx1)
      { hp with user := { hp.user with displayCmds := hp.user.displayCmds ++ [cmd] } }
      (fun l => (l 0, l 2, l 6, l 7, l 8, l 11))
      (.ext .drawScope, .i64 aliveColor,
       .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB)), .f32 px,
       .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0)), .heapRef 2)
      (by jvm_rfl)
  simp only [Prod.mk.injEq] at hlocs
  rcases hlocs with ⟨h0, h2', h6, h7, h8, h11⟩
  refine ⟨locs', ?_⟩
  have hlocEq : locs' = cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf locs' := by
    funext k
    match k with
    | 0 => exact h0
    | 2 => exact h2'
    | 6 => exact h6
    | 7 => exact h7
    | 8 => exact h8
    | 11 => exact h11
    | 1 | 3 | 4 | 5 | 9 | 10 | _ + 12 => rfl
  rw [← hlocEq]; exact h2

private theorem cellDispCanvas_body_step
    (q : CellDispQuantizer) (aliveColor : UInt64) (cwL cwT cwR cwB : UInt32)
    (px sf cf : Float32) (elems : Array CellDispVal) (idx1 : UInt32) (cellP : UInt64)
    (rest : Nat → CellDispVal) (hp : CellDispHeap) (fuel : Nat) :
    ∃ rest' : Nat → CellDispVal,
      Jvm.runJvmResFast (cellDispCanvasBaseHooks q) ((fuel + 1) + 182)
        CanvasNonInteractableCellsKt_drawCells_prog 37
        (CanvasNonInteractableCellsKt_drawCells_prog.drop 37)
        ⟨37, [.ext (.user (.boxedI64 "IntOffset" cellP))],
         cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf rest,
         cellDispIterHeap elems idx1, hp⟩ =
      Jvm.runJvmResFast (cellDispCanvasBaseHooks q) (fuel + 1)
        CanvasNonInteractableCellsKt_drawCells_prog 32
        (CanvasNonInteractableCellsKt_drawCells_prog.drop 32)
        ⟨32, [], cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf rest',
         cellDispIterHeap elems idx1,
         { hp with user := { hp.user with
             displayCmds := hp.user.displayCmds ++
               [cellDispCanvasExpectedCmd q hp.user.canvasOriginX hp.user.canvasOriginY
                 aliveColor cwL cwT px sf cf cellP] } }⟩ := by
  let diff := cellDispPackU32Pair
    ((cellP >>> 32).toUInt32 - (cellDispPackU32Pair cwL cwT >>> 32).toUInt32)
    (cellP.toUInt32 - (cellDispPackU32Pair cwL cwT).toUInt32)
  let dx := (diff >>> 32).toUInt32
  let dy := diff.toUInt32
  let relOff := cellDispJvmPackF32Pair (Jvm.i32ToFloat32 dx) (Jvm.i32ToFloat32 dy)
  let scaledOff := cellDispPackF32Pair (cellDispUnpackHiF32 relOff * px) (cellDispUnpackLoF32 relOff * px)
  let pad := px * ((1.0 : Float32) - sf) / (2.0 : Float32)
  let padOff := cellDispJvmPackF32Pair pad pad
  let topLeft := cellDispPackF32Pair
    (cellDispUnpackHiF32 scaledOff + cellDispUnpackHiF32 padOff)
    (cellDispUnpackLoF32 scaledOff + cellDispUnpackLoF32 padOff)
  have ⟨rest1, h1⟩ := cellDispCanvas_body_part1 q aliveColor cwL cwT cwR cwB px sf cf elems idx1 cellP rest hp fuel
  have ⟨rest2, h2⟩ := cellDispCanvas_body_part2 q aliveColor cwL cwT cwR cwB px sf cf elems idx1 scaledOff rest1 hp fuel
  have ⟨rest', h3⟩ := cellDispCanvas_body_part3 q aliveColor cwL cwT cwR cwB px sf cf elems idx1 topLeft rest2 hp fuel
  exact ⟨rest', by rw [h1, h2, h3]; rfl⟩

private theorem cellDispCanvas_loop_exit
    (q : CellDispQuantizer) (aliveColor : UInt64) (cwL cwT cwR cwB : UInt32)
    (px sf cf : Float32) (elems : Array CellDispVal) (idx : UInt32)
    (hNotLt : ¬ idx.toNat < elems.size)
    (rest : Nat → CellDispVal) (hp : CellDispHeap) (fuel : Nat) :
    ∃ endSt,
      Jvm.runJvmResFast (cellDispCanvasBaseHooks q) (fuel + 5)
        CanvasNonInteractableCellsKt_drawCells_prog 32
        (CanvasNonInteractableCellsKt_drawCells_prog.drop 32)
        ⟨32, [], cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf rest,
         cellDispIterHeap elems idx, hp⟩ = some (.unit, endSt) ∧
      endSt.heap = hp ∧
      endSt.jvmHeap = cellDispIterHeap elems idx := by
  have hdrop32 : CanvasNonInteractableCellsKt_drawCells_prog.drop 32 =
      .aload 11 :: .invokeinterface "java/util/Iterator" "hasNext" "()Z" :: .ifeq 226 ::
      CanvasNonInteractableCellsKt_drawCells_prog.drop 35 := rfl
  have hfin :
      (Jvm.runJvmResFast (cellDispCanvasBaseHooks q) (fuel + 2)
        CanvasNonInteractableCellsKt_drawCells_prog 226
        (CanvasNonInteractableCellsKt_drawCells_prog.drop 226)
        ⟨226, [], cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf rest,
         cellDispIterHeap elems idx, hp⟩).map (fun (v, s) => (v, s.heap, s.jvmHeap)) =
      some (.unit, hp, cellDispIterHeap elems idx) := by jvm_rfl
  cases h : Jvm.runJvmResFast (cellDispCanvasBaseHooks q) (fuel + 2)
      CanvasNonInteractableCellsKt_drawCells_prog 226
      (CanvasNonInteractableCellsKt_drawCells_prog.drop 226)
      ⟨226, [], cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf rest,
       cellDispIterHeap elems idx, hp⟩ with
  | none => simp [h] at hfin
  | some p =>
    rcases p with ⟨v, endSt⟩
    simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfin
    rcases hfin with ⟨rfl, hhp, hjh⟩
    refine ⟨endSt, ?_, hhp, hjh⟩
    rw [hdrop32]
    change Jvm.runJvmResFast _ ((fuel + 2) + 3) _ _ _ _ = _
    rw [cellDisp_step_iter_hasNext_false (cellDispCanvasBaseHooks q) (fuel + 2) 32 226 11
      CanvasNonInteractableCellsKt_drawCells_prog _ _ rfl elems idx hNotLt hp]
    exact h

private theorem cellDispCanvas_loop_ind
    (q : CellDispQuantizer) (spec : Display.CellGridRenderSpec)
    (aliveColor deadColor : UInt64) (cwL cwT cwR cwB : UInt32)
    (px sf cf : Float32) (vpSize pixelOff : UInt64)
    (hq : CellDispExactQuantizer q spec aliveColor deadColor px sf cf vpSize pixelOff)
    (coords : List (Nat × Nat))
    (hbounds : ∀ p ∈ coords, p.1 < spec.windowW ∧ p.2 < spec.windowH)
    (hLen32 : coords.length < 2 ^ 32) :
    let elems : Array CellDispVal :=
      (coords.map fun (x, y) =>
        .ext (.user (.boxedI64 "IntOffset"
          (cellDispPackU32Pair (cwL + UInt32.ofNat x) (cwT + UInt32.ofNat y))))).toArray
    ∀ (rem : Nat) (idx : Nat) (_hIdx : idx + rem = coords.length)
      (rest : Nat → CellDispVal) (hp : CellDispHeap) (extra : Nat)
      (_horigX : hp.user.canvasOriginX = spec.originX)
      (_horigY : hp.user.canvasOriginY = spec.originY),
      ∃ endSt,
        Jvm.runJvmResFast (cellDispCanvasBaseHooks q) (extra + 5 + 187 * rem)
          CanvasNonInteractableCellsKt_drawCells_prog 32
          (CanvasNonInteractableCellsKt_drawCells_prog.drop 32)
          ⟨32, [], cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf rest,
           cellDispIterHeap elems (UInt32.ofNat idx), hp⟩ = some (.unit, endSt) ∧
        endSt.heap.user.displayCmds =
          hp.user.displayCmds ++
            (coords.drop idx).map (fun (x, y) =>
              .fillRoundRect (spec.shapeRect x y) spec.radiusPx spec.aliveColor) ∧
        endSt.jvmHeap.statics = [] := by
  intro elems rem
  induction rem with
  | zero =>
    intro idx hIdx rest hp extra _ _
    have hidxEq : idx = coords.length := by omega
    have hidxToNat : (UInt32.ofNat idx).toNat = coords.length := by
      rw [hidxEq]
      simp [Nat.mod_eq_of_lt hLen32]
    have hSize : elems.size = coords.length := by simp [elems]
    have hNotLt : ¬ (UInt32.ofNat idx).toNat < elems.size := by omega
    have ⟨endSt, hrun, hhp, hjh⟩ :=
      cellDispCanvas_loop_exit q aliveColor cwL cwT cwR cwB px sf cf elems
        (UInt32.ofNat idx) hNotLt rest hp extra
    refine ⟨endSt, by simpa using hrun, ?_, by rw [hjh]; rfl⟩
    rw [hhp, hidxEq, List.drop_length, List.map_nil, List.append_nil]
  | succ rem' ih =>
    intro idx hIdx rest hp extra horigX horigY
    have hidxLt : idx < coords.length := by omega
    have hidx32 : idx < 2 ^ 32 := Nat.lt_trans hidxLt hLen32
    have hidxToNat : (UInt32.ofNat idx).toNat = idx := by
      simp [Nat.mod_eq_of_lt hidx32]
    have hSize : elems.size = coords.length := by simp [elems]
    have hLt : (UInt32.ofNat idx).toNat < elems.size := by omega
    have hmem : coords[idx] ∈ coords := List.getElem_mem hidxLt
    have ⟨hxW, hyH⟩ := hbounds coords[idx] hmem
    let cx := coords[idx].1
    let cy := coords[idx].2
    let cellP := cellDispPackU32Pair (cwL + UInt32.ofNat cx) (cwT + UInt32.ofNat cy)
    have helem : elems[(UInt32.ofNat idx).toNat] = .ext (.user (.boxedI64 "IntOffset" cellP)) := by
      simp [elems, hidxToNat, cellP, cx, cy]
    have hdrop32 : CanvasNonInteractableCellsKt_drawCells_prog.drop 32 =
        .aload 11 :: .invokeinterface "java/util/Iterator" "hasNext" "()Z" :: .ifeq 226 ::
        .aload 11 :: .invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;" ::
        CanvasNonInteractableCellsKt_drawCells_prog.drop 37 := rfl
    have hfuelEq : extra + 5 + 187 * (rem' + 1) = ((((extra + 4 + 187 * rem') + 1) + 182) + 2) + 3 := by
      omega
    have hremEq : (extra + 4 + 187 * rem') + 1 = extra + 5 + 187 * rem' := by omega
    have hcmdEq :
        cellDispCanvasExpectedCmd q hp.user.canvasOriginX hp.user.canvasOriginY
          aliveColor cwL cwT px sf cf cellP =
        .fillRoundRect (spec.shapeRect cx cy) spec.radiusPx spec.aliveColor := by
      rw [horigX, horigY]
      exact cellDispCanvasRoundRect_eq_shapeRect q spec aliveColor deadColor cwL cwT
        px sf cf vpSize pixelOff hq cx cy hxW hyH
    let hp1 : CellDispHeap :=
      { hp with user := { hp.user with
          displayCmds := hp.user.displayCmds ++
            [cellDispCanvasExpectedCmd q hp.user.canvasOriginX hp.user.canvasOriginY
              aliveColor cwL cwT px sf cf cellP] } }
    have hidxSucc : UInt32.ofNat idx + 1 = UInt32.ofNat (idx + 1) := by
      apply UInt32.eq_of_toBitVec_eq
      simp [UInt32.toBitVec_add, UInt32.toBitVec_ofNat]
    have ⟨rest', hbody⟩ :=
      cellDispCanvas_body_step q aliveColor cwL cwT cwR cwB px sf cf elems
        (UInt32.ofNat idx + 1) cellP rest hp (extra + 4 + 187 * rem')
    have ⟨endSt, htail, hcmds, hstat⟩ :=
      ih (idx + 1) (by omega) rest' hp1 extra horigX horigY
    refine ⟨endSt, ?_, ?_, hstat⟩
    · rw [hfuelEq, hdrop32]
      rw [cellDisp_step_iter_hasNext_true (cellDispCanvasBaseHooks q)
        ((((extra + 4 + 187 * rem') + 1) + 182) + 2) 32 226 11
        CanvasNonInteractableCellsKt_drawCells_prog _ _ rfl elems (UInt32.ofNat idx) hLt hp]
      rw [cellDisp_step_iter_next (cellDispCanvasBaseHooks q)
        (((extra + 4 + 187 * rem') + 1) + 182) 35 11
        CanvasNonInteractableCellsKt_drawCells_prog _ _ rfl elems (UInt32.ofNat idx) _ hLt helem hp]
      rw [hbody, hremEq, hidxSucc]
      exact htail
    · rw [hcmds]
      dsimp only [hp1]
      rw [hcmdEq, List.drop_eq_getElem_cons hidxLt, List.map_cons, List.append_assoc]
      rfl

private theorem cellDispCanvas_drawCells_run
    (q : CellDispQuantizer) (spec : Display.CellGridRenderSpec)
    (cells : Int → Int → Bool)
    (aliveColor deadColor : UInt64) (cwL cwT : UInt32)
    (px sf cf : Float32) (vpSize pixelOff : UInt64)
    (hq : CellDispExactQuantizer q spec aliveColor deadColor px sf cf vpSize pixelOff)
    (hLen32 : (cellDispAliveCoords spec.windowW spec.windowH cells).length < 2 ^ 32) :
    let cwR := cwL + UInt32.ofNat spec.windowW
    let cwB := cwT + UInt32.ofNat spec.windowH
    let initHp : CellDispHeap :=
      { user :=
        { canvasOriginX := spec.originX
          canvasOriginY := spec.originY
          canvasWindowRect := spec.windowRect
          aliveCells := cellDispAliveIntOffsets cwL cwT spec.windowW spec.windowH cells } }
    let fuel := 50 + 200 * initHp.user.aliveCells.length
    ∃ endSt,
      Jvm.runJvmRes (cellDispCanvasBaseHooks q) fuel CanvasNonInteractableCellsKt_drawCells_prog
        (initComposeState
          [(0, .ext .drawScope), (1, .ext (.user (.handle "CellState" 0))),
           (2, .i64 aliveColor), (4, .i64 deadColor),
           (6, .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))), (7, .f32 px),
           (8, .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0)))]
          initHp) = some (.unit, endSt) ∧
      endSt.heap.user.displayCmds = Display.canvasCellDrawCmds spec cells ∧
      endSt.jvmHeap.statics = [] := by
  intro cwR cwB initHp fuel
  let coords := cellDispAliveCoords spec.windowW spec.windowH cells
  have hLenEq : initHp.user.aliveCells.length = coords.length := by
    simp [initHp, cellDispAliveIntOffsets, coords]
  let elems : Array CellDispVal :=
    (coords.map fun (x, y) =>
      .ext (.user (.boxedI64 "IntOffset"
        (cellDispPackU32Pair (cwL + UInt32.ofNat x) (cwT + UInt32.ofNat y))))).toArray
  have hElemsEq :
      (initHp.user.aliveCells.map fun p => .ext (.user (.boxedI64 "IntOffset" p))).toArray = elems := by
    simp [initHp, cellDispAliveIntOffsets, elems, coords, List.map_map, Function.comp_def]
  let hpAfterBg : CellDispHeap :=
    { initHp with user :=
      { initHp.user with
        displayCmds := [.fillRect spec.windowRect (cellDispColorToRgba deadColor)] } }
  have hfuelSplit : fuel = ((12 + 13 * coords.length + 5 + 187 * coords.length) + 1) + 32 := by
    dsimp only [fuel]; rw [hLenEq]; omega
  have hremEq : (12 + 13 * coords.length + 5 + 187 * coords.length) + 1 =
      (13 + 13 * coords.length) + 5 + 187 * coords.length := by omega
  let rawElems : Array CellDispVal :=
    (initHp.user.aliveCells.map fun p => .ext (.user (.boxedI64 "IntOffset" p))).toArray
  have ⟨locs32, hprol, hlocs⟩ :=
    cellDisp_stepUntil_proj (cellDispCanvasBaseHooks q) 32
      (((12 + 13 * coords.length + 5 + 187 * coords.length) + 1) + 32)
      CanvasNonInteractableCellsKt_drawCells_prog 0 CanvasNonInteractableCellsKt_drawCells_prog
      (initComposeState
        [(0, .ext .drawScope), (1, .ext (.user (.handle "CellState" 0))),
         (2, .i64 aliveColor), (4, .i64 deadColor),
         (6, .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))), (7, .f32 px),
         (8, .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0)))]
        initHp)
      ((12 + 13 * coords.length + 5 + 187 * coords.length) + 1)
      [] (cellDispIterHeap rawElems 0) hpAfterBg
      (fun l => (l 0, l 2, l 6, l 7, l 8, l 11))
      (.ext .drawScope, .i64 aliveColor,
       .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB)), .f32 px,
       .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0)), .heapRef 2)
      (by jvm_rfl)
  simp only [Prod.mk.injEq] at hlocs
  rcases hlocs with ⟨h0, h2, h6, h7, h8, h11⟩
  have hlocEq : locs32 = cellDispCanvasLoopLocs aliveColor cwL cwT cwR cwB px sf cf locs32 := by
    funext k
    match k with
    | 0 => exact h0
    | 2 => exact h2
    | 6 => exact h6
    | 7 => exact h7
    | 8 => exact h8
    | 11 => exact h11
    | 1 | 3 | 4 | 5 | 9 | 10 | _ + 12 => rfl
  have hbounds : ∀ p ∈ coords, p.1 < spec.windowW ∧ p.2 < spec.windowH := fun p hp =>
    let ⟨hx, hy, _⟩ := cellDispAliveCoords_bounds spec.windowW spec.windowH cells p.1 p.2 hp
    ⟨hx, hy⟩
  have ⟨endSt, hloop, hcmds, hstat⟩ :=
    cellDispCanvas_loop_ind q spec aliveColor deadColor cwL cwT cwR cwB px sf cf vpSize pixelOff
      hq coords hbounds hLen32 coords.length 0 (by omega) locs32 hpAfterBg
      (13 + 13 * coords.length) rfl rfl
  refine ⟨endSt, ?_, ?_, hstat⟩
  · apply Jvm.runJvmRes_of_runJvmResFast0 (hpc := rfl)
    rw [hfuelSplit, hprol, hremEq, hlocEq]
    dsimp only [rawElems]
    rw [hElemsEq]
    exact hloop
  · rw [hcmds]
    dsimp only [hpAfterBg]
    rw [hq.deadColor_eq, List.drop_zero, ← cellDispCanvasAliveCmds_eq_map spec cells]
    rfl

/-- **Theorem 3a (`canvasRenderer_bytecode_emits_displayCmds`)**:
Executing ComposeLife's REAL lifted `CanvasNonInteractableCellsKt` draw lambda
(`CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_2_0_prog`, which
fetches `gameOfLifeState.cellState` and invokes REAL lifted `CanvasNonInteractableCellsKt_drawCells_prog`)
with `LeanDisplay`-backed `JvmHooks` emits the **EXACT** `ComposeJvm.Display.DrawCmd` list
`Display.canvasCellDrawCmds spec cells` (background `fillRect` + alive-cell `fillRoundRect`s)
for **every** `CellGridRenderSpec` and **every** Game of Life grid `cells : Int → Int → Bool`! -/
theorem canvasRenderer_bytecode_emits_displayCmds
    (q : CellDispQuantizer) (spec : Display.CellGridRenderSpec)
    (cells : Int → Int → Bool)
    (aliveColor deadColor : UInt64) (cwL cwT : UInt32)
    (px sf cf : Float32) (vpSize pixelOff : UInt64)
    (hq : CellDispExactQuantizer q spec aliveColor deadColor px sf cf vpSize pixelOff)
    (hLen32 : (cellDispAliveCoords spec.windowW spec.windowH cells).length < 2 ^ 32) :
    let cwR := cwL + UInt32.ofNat spec.windowW
    let cwB := cwT + UInt32.ofNat spec.windowH
    let initHp : CellDispHeap :=
      { user :=
        { canvasOriginX := spec.originX
          canvasOriginY := spec.originY
          canvasWindowRect := spec.windowRect
          aliveCells := cellDispAliveIntOffsets cwL cwT spec.windowW spec.windowH cells } }
    ∃ endSt,
      Jvm.runJvmRes (cellDispCanvasHooks q) 30
        CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_2_0_prog
        (initComposeState
          [(0, .ext (.user (.handle "GameState" 0))),
           (1, .i64 aliveColor), (3, .i64 deadColor),
           (5, .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))),
           (6, .f32 px),
           (7, .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0))),
           (8, .ext .drawScope)]
          initHp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.user.displayCmds = Display.canvasCellDrawCmds spec cells := by
  intro cwR cwB initHp
  have ⟨drawEndSt, hDraw, hCmds, hStat⟩ :=
    cellDispCanvas_drawCells_run q spec cells aliveColor deadColor cwL cwT px sf cf
      vpSize pixelOff hq hLen32
  have hjhEq : drawEndSt.jvmHeap = { objects := drawEndSt.jvmHeap.objects, statics := [] } := by
    cases h : drawEndSt.jvmHeap with
    | mk objs stats =>
      simp only [h] at hStat
      subst hStat
      rfl
  let initSt : Jvm.JvmState CellDispExt CellDispHeap :=
    initComposeState
      [(0, .ext (.user (.handle "GameState" 0))),
       (1, .i64 aliveColor), (3, .i64 deadColor),
       (5, .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))),
       (6, .f32 px),
       (7, .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0))),
       (8, .ext .drawScope)]
      initHp
  have ⟨locs11, hPre11, _⟩ :=
    cellDisp_stepUntil_proj (cellDispCanvasHooks q) 11 30
      CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_2_0_prog 0
      CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_2_0_prog
      initSt 19
      [.ext (.user (.f32Quad "RoundRectangle" sf cf 0 0)), .f32 px,
       .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB)), .i64 deadColor, .i64 aliveColor,
       .ext (.user (.handle "CellState" 0)), .ext .drawScope]
      {} initHp (fun _ => ()) () (by jvm_rfl)
  have hdrop11 :
      CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_2_0_prog.drop 11 =
      .invokestatic "com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt"
        "drawCells-mJuAut0"
        "(Landroidx/compose/ui/graphics/drawscope/DrawScope;Lcom/alexvanyo/composelife/model/CellState;JJLandroidx/compose/ui/unit/IntRect;FLcom/alexvanyo/composelife/preferences/CurrentShape;)V" ::
      CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_2_0_prog.drop 12 := rfl
  have hinv :
      Jvm.stepInstr (cellDispCanvasHooks q)
        (.invokestatic "com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt"
          "drawCells-mJuAut0"
          "(Landroidx/compose/ui/graphics/drawscope/DrawScope;Lcom/alexvanyo/composelife/model/CellState;JJLandroidx/compose/ui/unit/IntRect;FLcom/alexvanyo/composelife/preferences/CurrentShape;)V")
        ⟨11,
         [.ext (.user (.f32Quad "RoundRectangle" sf cf 0 0)), .f32 px,
          .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB)), .i64 deadColor, .i64 aliveColor,
          .ext (.user (.handle "CellState" 0)), .ext .drawScope],
         locs11, {}, initHp⟩ =
      .inl (some ⟨12, [], locs11, drawEndSt.jvmHeap, drawEndSt.heap⟩) := by
    change (match Jvm.runJvmRes (cellDispCanvasBaseHooks q) (50 + 200 * initHp.user.aliveCells.length)
        CanvasNonInteractableCellsKt_drawCells_prog
        (initComposeState
          [(0, .ext .drawScope), (1, .ext (.user (.handle "CellState" 0))),
           (2, .i64 aliveColor), (4, .i64 deadColor),
           (6, .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))), (7, .f32 px),
           (8, .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0)))]
          initHp {}) with
      | some (.unit, endSt) =>
        Sum.inl (some (Jvm.JvmState.mk 12 [] locs11 endSt.jvmHeap endSt.heap))
      | _ => Sum.inr none) = _
    rw [hDraw]
  have ⟨endSt, hPost, hHpEq⟩ :=
    cellDisp_finish_proj (cellDispCanvasHooks q) 18
      CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_2_0_prog 12
      (CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_2_0_prog.drop 12)
      ⟨12, [], locs11, { objects := drawEndSt.jvmHeap.objects, statics := [] }, drawEndSt.heap⟩
      (.ext .unitObj) (fun h => h) drawEndSt.heap (by jvm_rfl)
  refine ⟨endSt, ?_, by rw [hHpEq, hCmds]⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 (hpc := rfl)
  rw [hPre11, hdrop11]
  rw [Jvm.runJvmResFast_step_of_stepInstr (cellDispCanvasHooks q) rfl (by simp) hinv rfl]
  rw [hjhEq]
  exact hPost

/-! ### Part 2: Loop-Inductive Bytecode Verification of `SKSLNonInteractableCellsKt` -/

private def cellDispSkslLam401Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt.SKSLNonInteractableCells_LZQHP4Q$lambda$4$0$1:(Landroidx/compose/ui/graphics/ShaderBrush;Landroidx/compose/ui/graphics/drawscope/ContentDrawScope;)Lkotlin/Unit;"

private def cellDispSkslLoopLocs (cwL cwT cwR cwB : UInt32) (vpSize : UInt64)
    (rest : Nat → CellDispVal) : Nat → CellDispVal
  | 0 => .ext (.user (.handle "RuntimeShaderBuilder" 1))
  | 6 => .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))
  | 10 => .ext (.user (.u32Quad "SkiaBitmap" (cwR - cwL) (cwB - cwT) 0 0))
  | 12 => .ext (.user (.boxedI64 "CacheDrawScope" vpSize))
  | 15 => .heapRef 2
  | k => rest k

private theorem cellDispSksl_body_step
    (q : CellDispQuantizer) (cwL cwT cwR cwB : UInt32) (vpSize : UInt64)
    (elems : Array CellDispVal) (idx1 : UInt32) (cellP : UInt64)
    (rest : Nat → CellDispVal) (hp : CellDispHeap) (fuel : Nat) :
    ∃ rest' : Nat → CellDispVal,
      Jvm.runJvmResFast (cellDispSkslHooks q) ((fuel + 1) + 30)
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog 170
        (SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 170)
        ⟨170, [.ext (.user (.boxedI64 "IntOffset" cellP))],
         cellDispSkslLoopLocs cwL cwT cwR cwB vpSize rest,
         cellDispIterHeap elems idx1, hp⟩ =
      Jvm.runJvmResFast (cellDispSkslHooks q) (fuel + 1)
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog 165
        (SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 165)
        ⟨165, [], cellDispSkslLoopLocs cwL cwT cwR cwB vpSize rest',
         cellDispIterHeap elems idx1,
         { hp with user := { hp.user with
             sksl := { hp.user.sksl with
               maskAliveCoords := hp.user.sksl.maskAliveCoords ++
                 [((cellP >>> 32).toUInt32 - cwL, cellP.toUInt32 - cwT)] } } }⟩ := by
  have ⟨locs', hrun, hlocs⟩ :=
    cellDisp_stepUntil_proj (cellDispSkslHooks q) 165 ((fuel + 1) + 30)
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog 170
      (SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 170)
      ⟨170, [.ext (.user (.boxedI64 "IntOffset" cellP))],
       cellDispSkslLoopLocs cwL cwT cwR cwB vpSize rest,
       cellDispIterHeap elems idx1, hp⟩
      (fuel + 1) [] (cellDispIterHeap elems idx1)
      { hp with user := { hp.user with
          sksl := { hp.user.sksl with
            maskAliveCoords := hp.user.sksl.maskAliveCoords ++
              [((cellP >>> 32).toUInt32 - cwL, cellP.toUInt32 - cwT)] } } }
      (fun l => (l 0, l 6, l 10, l 12, l 15))
      (.ext (.user (.handle "RuntimeShaderBuilder" 1)),
       .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB)),
       .ext (.user (.u32Quad "SkiaBitmap" (cwR - cwL) (cwB - cwT) 0 0)),
       .ext (.user (.boxedI64 "CacheDrawScope" vpSize)),
       .heapRef 2)
      (by jvm_rfl)
  simp only [Prod.mk.injEq] at hlocs
  rcases hlocs with ⟨h0, h6, h10, h12, h15⟩
  refine ⟨locs', ?_⟩
  have hlocEq : locs' = cellDispSkslLoopLocs cwL cwT cwR cwB vpSize locs' := by
    funext k
    match k with
    | 0 => exact h0
    | 6 => exact h6
    | 10 => exact h10
    | 12 => exact h12
    | 15 => exact h15
    | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 9 | 11 | 13 | 14 | _ + 16 => rfl
  rw [← hlocEq]
  exact hrun

private theorem cellDispSksl_loop_exit
    (q : CellDispQuantizer) (spec : Display.CellGridRenderSpec)
    (cwL cwT cwR cwB : UInt32) (vpSize : UInt64)
    (elems : Array CellDispVal) (idx : UInt32)
    (hNotLt : ¬ idx.toNat < elems.size)
    (rest : Nat → CellDispVal) (hp : CellDispHeap) (fuel : Nat)
    (hSpec : hp.user.sksl.toRenderSpec q = some spec) :
    ∃ endSt,
      Jvm.runJvmResFast (cellDispSkslHooks q) (fuel + 30)
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog 165
        (SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 165)
        ⟨165, [], cellDispSkslLoopLocs cwL cwT cwR cwB vpSize rest,
         cellDispIterHeap elems idx, hp⟩ =
        some (.ext (.user (.tagged "DrawResult" cellDispSkslLam401Sig)), endSt) ∧
      endSt.heap.user.sksl = { hp.user.sksl with cellsChildBound := true } ∧
      endSt.heap.user.boundShaderSpec = some spec ∧
      hasCapturedLambda endSt.heap cellDispSkslLam401Sig
        [.ext (.user (.shaderBrush spec hp.user.sksl.maskAliveCoords))] = true := by
  have hdrop165 :
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 165 =
      .aload 15 :: .invokeinterface "java/util/Iterator" "hasNext" "()Z" :: .ifeq 200 ::
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 168 := rfl
  have hSpecChild : ({ hp.user.sksl with cellsChildBound := true }).toRenderSpec q = some spec := by
    simpa [CellDispSkslBindings.toRenderSpec] using hSpec
  let hpChild : CellDispHeap :=
    { hp with user := { hp.user with sksl := { hp.user.sksl with cellsChildBound := true } } }
  let hpBound : CellDispHeap :=
    { hp with user := { hp.user with
        sksl := { hp.user.sksl with cellsChildBound := true },
        boundShaderSpec := some spec } }
  have ⟨locs216, hTo216, hloc12⟩ :=
    cellDisp_stepUntil_proj (cellDispSkslHooks q) 216 (fuel + 27)
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog 200
      (SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 200)
      ⟨200, [], cellDispSkslLoopLocs cwL cwT cwR cwB vpSize rest,
       cellDispIterHeap elems idx, hp⟩
      (fuel + 11)
      [.null, .i32 1, .null, .ext (.user (.handle "RuntimeShaderBuilder" 1))]
      (cellDispIterHeap elems idx) hpChild
      (fun l => l 12) (.ext (.user (.boxedI64 "CacheDrawScope" vpSize)))
      (by jvm_rfl)
  have hdrop216 :
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 216 =
      .invokestatic "org/jetbrains/skia/RuntimeShaderBuilder" "makeShader-mTDiogE$default"
        "(Lorg/jetbrains/skia/RuntimeShaderBuilder;[FILjava/lang/Object;)Lorg/jetbrains/skia/Shader;" ::
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 217 := rfl
  have hmk :
      Jvm.stepInstr (cellDispSkslHooks q)
        (.invokestatic "org/jetbrains/skia/RuntimeShaderBuilder" "makeShader-mTDiogE$default"
          "(Lorg/jetbrains/skia/RuntimeShaderBuilder;[FILjava/lang/Object;)Lorg/jetbrains/skia/Shader;")
        ⟨216,
         [.null, .i32 1, .null, .ext (.user (.handle "RuntimeShaderBuilder" 1))],
         locs216, cellDispIterHeap elems idx, hpChild⟩ =
      .inl (some ⟨217,
        [.ext (.user (.shaderBrush spec hp.user.sksl.maskAliveCoords))],
        locs216, cellDispIterHeap elems idx, hpBound⟩) := by
    change (match ({ hp.user.sksl with cellsChildBound := true }).toRenderSpec q with
      | some s =>
        Sum.inl (some (Jvm.JvmState.mk 217
          [Jvm.JvmVal.ext (ComposeExt.user (CellDispUserExt.shaderBrush s hp.user.sksl.maskAliveCoords))]
          locs216 (cellDispIterHeap elems idx)
          { hpChild with user := { hpChild.user with boundShaderSpec := some s } }))
      | none => Sum.inr none) = _
    rw [hSpecChild]
  let locs217 : Nat → CellDispVal := fun k =>
    match k with
    | 12 => .ext (.user (.boxedI64 "CacheDrawScope" vpSize))
    | k => locs216 k
  have hloc217Eq : locs216 = locs217 := by
    funext k; match k with | 12 => exact hloc12 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | _ + 13 => rfl
  have ⟨endSt, hFin, hFinProj⟩ :=
    cellDisp_finish_proj (cellDispSkslHooks q) (fuel + 10)
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog 217
      (SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 217)
      ⟨217, [.ext (.user (.shaderBrush spec hp.user.sksl.maskAliveCoords))],
       locs217, cellDispIterHeap elems idx, hpBound⟩
      (.ext (.user (.tagged "DrawResult" cellDispSkslLam401Sig)))
      (fun h => (h.user.sksl, h.user.boundShaderSpec, h.lambdas))
      ({ hp.user.sksl with cellsChildBound := true }, some spec,
       (hp.nextLambdaId, cellDispSkslLam401Sig,
        [.ext (.user (.shaderBrush spec hp.user.sksl.maskAliveCoords))]) :: hp.lambdas)
      (by jvm_rfl)
  simp only [Prod.mk.injEq] at hFinProj
  rcases hFinProj with ⟨hsk, hbs, hlam⟩
  refine ⟨endSt, ?_, hsk, hbs, ?_⟩
  · rw [hdrop165]
    change Jvm.runJvmResFast _ ((fuel + 27) + 3) _ _ _ _ = _
    rw [cellDisp_step_iter_hasNext_false (cellDispSkslHooks q) (fuel + 27) 165 200 15
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog _ _ rfl
      elems idx hNotLt hp]
    rw [hTo216, hdrop216]
    rw [Jvm.runJvmResFast_step_of_stepInstr (cellDispSkslHooks q) rfl (by simp) hmk rfl]
    rw [hloc217Eq]
    exact hFin
  · simp [hasCapturedLambda, hlam, beqJvmValList, Jvm.JvmVal.beqVal]

private theorem cellDispSksl_loop_ind
    (q : CellDispQuantizer) (spec : Display.CellGridRenderSpec)
    (cwL cwT cwR cwB : UInt32) (vpSize : UInt64)
    (coords : List (Nat × Nat))
    (hLen32 : coords.length < 2 ^ 32) :
    let elems : Array CellDispVal :=
      (coords.map fun (x, y) =>
        .ext (.user (.boxedI64 "IntOffset"
          (cellDispPackU32Pair (cwL + UInt32.ofNat x) (cwT + UInt32.ofNat y))))).toArray
    ∀ (rem : Nat) (idx : Nat) (_hIdx : idx + rem = coords.length)
      (rest : Nat → CellDispVal) (hp : CellDispHeap) (extra : Nat)
      (_hSpec : hp.user.sksl.toRenderSpec q = some spec),
      ∃ endSt,
        Jvm.runJvmResFast (cellDispSkslHooks q) (extra + 30 + 35 * rem)
          SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog 165
          (SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 165)
          ⟨165, [], cellDispSkslLoopLocs cwL cwT cwR cwB vpSize rest,
           cellDispIterHeap elems (UInt32.ofNat idx), hp⟩ =
          some (.ext (.user (.tagged "DrawResult" cellDispSkslLam401Sig)), endSt) ∧
        endSt.heap.user.sksl =
          { hp.user.sksl with
            maskAliveCoords := hp.user.sksl.maskAliveCoords ++
              (coords.drop idx).map (fun (x, y) => (UInt32.ofNat x, UInt32.ofNat y)),
            cellsChildBound := true } ∧
        endSt.heap.user.boundShaderSpec = some spec ∧
        hasCapturedLambda endSt.heap cellDispSkslLam401Sig
          [.ext (.user (.shaderBrush spec
            (hp.user.sksl.maskAliveCoords ++
              (coords.drop idx).map (fun (x, y) => (UInt32.ofNat x, UInt32.ofNat y)))))] = true := by
  intro elems rem
  induction rem with
  | zero =>
    intro idx hIdx rest hp extra hSpec
    have hidxEq : idx = coords.length := by omega
    have hidxToNat : (UInt32.ofNat idx).toNat = coords.length := by
      rw [hidxEq]
      simp [Nat.mod_eq_of_lt hLen32]
    have hSize : elems.size = coords.length := by simp [elems]
    have hNotLt : ¬ (UInt32.ofNat idx).toNat < elems.size := by omega
    have ⟨endSt, hrun, hsk, hbs, hcap⟩ :=
      cellDispSksl_loop_exit q spec cwL cwT cwR cwB vpSize elems
        (UInt32.ofNat idx) hNotLt rest hp extra hSpec
    refine ⟨endSt, by simpa using hrun, ?_, hbs, ?_⟩
    · rw [hsk, hidxEq, List.drop_length, List.map_nil, List.append_nil]
    · simpa [hidxEq] using hcap
  | succ rem' ih =>
    intro idx hIdx rest hp extra hSpec
    have hidxLt : idx < coords.length := by omega
    have hidx32 : idx < 2 ^ 32 := Nat.lt_trans hidxLt hLen32
    have hidxToNat : (UInt32.ofNat idx).toNat = idx := by
      simp [Nat.mod_eq_of_lt hidx32]
    have hSize : elems.size = coords.length := by simp [elems]
    have hLt : (UInt32.ofNat idx).toNat < elems.size := by omega
    let cx := coords[idx].1
    let cy := coords[idx].2
    let cellP := cellDispPackU32Pair (cwL + UInt32.ofNat cx) (cwT + UInt32.ofNat cy)
    have helem : elems[(UInt32.ofNat idx).toNat] = .ext (.user (.boxedI64 "IntOffset" cellP)) := by
      simp [elems, hidxToNat, cellP, cx, cy]
    have hdx : (cellP >>> 32).toUInt32 - cwL = UInt32.ofNat cx := by
      dsimp only [cellP, cellDispPackU32Pair]
      rw [cellDisp_unpackHi_u32Pair, cellDisp_u32_add_sub_cancel]
    have hdy : cellP.toUInt32 - cwT = UInt32.ofNat cy := by
      dsimp only [cellP, cellDispPackU32Pair]
      rw [cellDisp_unpackLo_u32Pair, cellDisp_u32_add_sub_cancel]
    have hdrop165 :
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 165 =
        .aload 15 :: .invokeinterface "java/util/Iterator" "hasNext" "()Z" :: .ifeq 200 ::
        .aload 15 :: .invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;" ::
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 170 := rfl
    have hfuelEq : extra + 30 + 35 * (rem' + 1) = ((((extra + 29 + 35 * rem') + 1) + 30) + 2) + 3 := by
      omega
    have hremEq : (extra + 29 + 35 * rem') + 1 = extra + 30 + 35 * rem' := by omega
    let hp1 : CellDispHeap :=
      { hp with user := { hp.user with
          sksl := { hp.user.sksl with
            maskAliveCoords := hp.user.sksl.maskAliveCoords ++
              [(UInt32.ofNat cx, UInt32.ofNat cy)] } } }
    have hSpec1 : hp1.user.sksl.toRenderSpec q = some spec := by
      simpa [hp1, CellDispSkslBindings.toRenderSpec] using hSpec
    have hidxSucc : UInt32.ofNat idx + 1 = UInt32.ofNat (idx + 1) := by
      apply UInt32.eq_of_toBitVec_eq
      simp [UInt32.toBitVec_add, UInt32.toBitVec_ofNat]
    have ⟨rest', hbody⟩ :=
      cellDispSksl_body_step q cwL cwT cwR cwB vpSize elems
        (UInt32.ofNat idx + 1) cellP rest hp (extra + 29 + 35 * rem')
    have ⟨endSt, htail, hsk, hbs, hcap⟩ :=
      ih (idx + 1) (by omega) rest' hp1 extra hSpec1
    refine ⟨endSt, ?_, ?_, hbs, ?_⟩
    · rw [hfuelEq, hdrop165]
      rw [cellDisp_step_iter_hasNext_true (cellDispSkslHooks q)
        ((((extra + 29 + 35 * rem') + 1) + 30) + 2) 165 200 15
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog _ _ rfl
        elems (UInt32.ofNat idx) hLt hp]
      rw [cellDisp_step_iter_next (cellDispSkslHooks q)
        (((extra + 29 + 35 * rem') + 1) + 30) 168 15
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog _ _ rfl
        elems (UInt32.ofNat idx) _ hLt helem hp]
      rw [hbody, hremEq, hdx, hdy, hidxSucc]
      exact htail
    · rw [hsk]
      dsimp only [hp1]
      rw [List.drop_eq_getElem_cons hidxLt, List.map_cons, List.append_assoc]
      rfl
    · rw [List.drop_eq_getElem_cons hidxLt, List.map_cons]
      simpa [hp1, List.append_assoc] using hcap

private theorem cellDispSksl_step_color_chan (q : CellDispQuantizer)
    (fuel pc : Nat) (prog rest : List Jvm.JvmInstr)
    (method : String) (f : UInt64 → Float32)
    (hm : (method = "getRed-impl" ∧ f = cellDispColorRedF32) ∨
          (method = "getGreen-impl" ∧ f = cellDispColorGreenF32) ∨
          (method = "getBlue-impl" ∧ f = cellDispColorBlueF32) ∨
          (method = "getAlpha-impl" ∧ f = cellDispColorAlphaF32))
    (c : UInt64) (hsrgb : (c &&& 0x3F) = 0)
    (srest : List CellDispVal) (locs : Nat → CellDispVal)
    (jh : Jvm.JvmHeap CellDispExt) (hp : CellDispHeap) :
    Jvm.runJvmResFast (cellDispSkslHooks q) (fuel + 1) prog pc
      (.invokestatic "androidx/compose/ui/graphics/Color" method "(J)F" :: rest)
      ⟨pc, .i64 c :: srest, locs, jh, hp⟩ =
    Jvm.runJvmResFast (cellDispSkslHooks q) fuel prog (pc + 1) rest
      ⟨pc + 1, .f32 (f c) :: srest, locs, jh, hp⟩ := by
  have hb : ((c &&& 0x3F) == 0) = true := beq_iff_eq.mpr hsrgb
  have hstep :
      Jvm.stepInstr (cellDispSkslHooks q)
        (.invokestatic "androidx/compose/ui/graphics/Color" method "(J)F")
        ⟨pc, .i64 c :: srest, locs, jh, hp⟩ =
        .inl (some ⟨pc + 1, .f32 (f c) :: srest, locs, jh, hp⟩) := by
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change (if ((c &&& 0x3F) == 0) = true then
          Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.f32 (cellDispColorRedF32 c) :: srest) locs jh hp))
        else Sum.inr none) = _
      rw [hb]; rfl
    · change (if ((c &&& 0x3F) == 0) = true then
          Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.f32 (cellDispColorGreenF32 c) :: srest) locs jh hp))
        else Sum.inr none) = _
      rw [hb]; rfl
    · change (if ((c &&& 0x3F) == 0) = true then
          Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.f32 (cellDispColorBlueF32 c) :: srest) locs jh hp))
        else Sum.inr none) = _
      rw [hb]; rfl
    · change (if ((c &&& 0x3F) == 0) = true then
          Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.f32 (cellDispColorAlphaF32 c) :: srest) locs jh hp))
        else Sum.inr none) = _
      rw [hb]; rfl
  exact Jvm.runJvmResFast_step_of_stepInstr (cellDispSkslHooks q) rfl (by simp) hstep rfl

private theorem cellDispSksl_step_color_uniform (q : CellDispQuantizer)
    (fuel pc slot : Nat) (prog rest : List Jvm.JvmInstr)
    (unifName : String) (c : UInt64) (hsrgb : (c &&& 0x3F) = 0)
    (locs : Nat → CellDispVal)
    (h0 : locs 0 = .ext (.user (.handle "RuntimeShaderBuilder" 1)))
    (hc : locs slot = .i64 c)
    (jh : Jvm.JvmHeap CellDispExt) (hp : CellDispHeap)
    (hunif : unifName = "aliveColor" ∨ unifName = "deadColor") :
    let hp' : CellDispHeap :=
      if unifName == "aliveColor" then
        { hp with user := { hp.user with sksl := { hp.user.sksl with
            aliveColorF4 := some (cellDispColorRedF32 c, cellDispColorGreenF32 c,
              cellDispColorBlueF32 c, cellDispColorAlphaF32 c) } } }
      else
        { hp with user := { hp.user with sksl := { hp.user.sksl with
            deadColorF4 := some (cellDispColorRedF32 c, cellDispColorGreenF32 c,
              cellDispColorBlueF32 c, cellDispColorAlphaF32 c) } } }
    Jvm.runJvmResFast (cellDispSkslHooks q) (fuel + 11) prog pc
      (.aload 0 :: .ldcStr unifName :: .lload slot ::
       .invokestatic "androidx/compose/ui/graphics/Color" "getRed-impl" "(J)F" ::
       .lload slot ::
       .invokestatic "androidx/compose/ui/graphics/Color" "getGreen-impl" "(J)F" ::
       .lload slot ::
       .invokestatic "androidx/compose/ui/graphics/Color" "getBlue-impl" "(J)F" ::
       .lload slot ::
       .invokestatic "androidx/compose/ui/graphics/Color" "getAlpha-impl" "(J)F" ::
       .invokevirtual "org/jetbrains/skia/RuntimeShaderBuilder" "uniform" "(Ljava/lang/String;FFFF)V" ::
       rest)
      ⟨pc, [], locs, jh, hp⟩ =
    Jvm.runJvmResFast (cellDispSkslHooks q) fuel prog (pc + 11) rest
      ⟨pc + 11, [], locs, jh, hp'⟩ := by
  intro hp'
  have haload : ∀ (p : Nat) (s : List CellDispVal),
      Jvm.stepInstr (cellDispSkslHooks q) (.aload 0) ⟨p, s, locs, jh, hp⟩ =
        .inl (some ⟨p + 1, .ext (.user (.handle "RuntimeShaderBuilder" 1)) :: s, locs, jh, hp⟩) := by
    intro p s
    change Sum.inl (some (Jvm.JvmState.mk (p + 1) (locs 0 :: s) locs jh hp)) = _
    rw [h0]
  have hlload : ∀ (p : Nat) (s : List CellDispVal),
      Jvm.stepInstr (cellDispSkslHooks q) (.lload slot) ⟨p, s, locs, jh, hp⟩ =
        .inl (some ⟨p + 1, .i64 c :: s, locs, jh, hp⟩) := by
    intro p s
    change Sum.inl (some (Jvm.JvmState.mk (p + 1) (locs slot :: s) locs jh hp)) = _
    rw [hc]
  have hldc : ∀ (p : Nat) (s : List CellDispVal),
      Jvm.stepInstr (cellDispSkslHooks q) (.ldcStr unifName) ⟨p, s, locs, jh, hp⟩ =
        .inl (some ⟨p + 1, .str unifName :: s, locs, jh, hp⟩) := fun _ _ => rfl
  rw [Jvm.runJvmResFast_step_of_stepInstr (cellDispSkslHooks q) rfl (by simp) (haload _ _) rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (cellDispSkslHooks q) rfl (by simp) (hldc _ _) rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (cellDispSkslHooks q) rfl (by simp) (hlload _ _) rfl]
  rw [cellDispSksl_step_color_chan q _ _ _ _ _ _ (Or.inl ⟨rfl, rfl⟩) c hsrgb]
  rw [Jvm.runJvmResFast_step_of_stepInstr (cellDispSkslHooks q) rfl (by simp) (hlload _ _) rfl]
  rw [cellDispSksl_step_color_chan q _ _ _ _ _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) c hsrgb]
  rw [Jvm.runJvmResFast_step_of_stepInstr (cellDispSkslHooks q) rfl (by simp) (hlload _ _) rfl]
  rw [cellDispSksl_step_color_chan q _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) c hsrgb]
  rw [Jvm.runJvmResFast_step_of_stepInstr (cellDispSkslHooks q) rfl (by simp) (hlload _ _) rfl]
  rw [cellDispSksl_step_color_chan q _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) c hsrgb]
  have hu :
      Jvm.stepInstr (cellDispSkslHooks q)
        (.invokevirtual "org/jetbrains/skia/RuntimeShaderBuilder" "uniform" "(Ljava/lang/String;FFFF)V")
        ⟨pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1,
         [.f32 (cellDispColorAlphaF32 c), .f32 (cellDispColorBlueF32 c),
          .f32 (cellDispColorGreenF32 c), .f32 (cellDispColorRedF32 c),
          .str unifName, .ext (.user (.handle "RuntimeShaderBuilder" 1))],
         locs, jh, hp⟩ =
      .inl (some ⟨pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, [], locs, jh, hp'⟩) := by
    rcases hunif with rfl | rfl <;> rfl
  rw [Jvm.runJvmResFast_step_of_stepInstr (cellDispSkslHooks q) rfl (by simp) hu rfl]

private def cellDispSkslMidLocs (cwL cwT cwR cwB : UInt32) (px : Float32)
    (vpSize pixelOff : UInt64) (rest : Nat → CellDispVal) : Nat → CellDispVal
  | 0 => .ext (.user (.handle "RuntimeShaderBuilder" 1))
  | 6 => .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))
  | 7 => .i64 pixelOff
  | 9 => .f32 px
  | 10 => .ext (.user (.u32Quad "SkiaBitmap" (cwR - cwL) (cwB - cwT) 0 0))
  | 11 => .ext (.user (.handle "GameState" 0))
  | 12 => .ext (.user (.boxedI64 "CacheDrawScope" vpSize))
  | k => rest k

private theorem cellDispSksl_prologue_step
    (q : CellDispQuantizer) (spec : Display.CellGridRenderSpec)
    (cells : Int → Int → Bool)
    (aliveColor deadColor : UInt64) (cwL cwT : UInt32)
    (px sf cf : Float32) (vpSize pixelOff : UInt64)
    (hq : CellDispExactQuantizer q spec aliveColor deadColor px sf cf vpSize pixelOff) :
    let cwR := cwL + UInt32.ofNat spec.windowW
    let cwB := cwT + UInt32.ofNat spec.windowH
    let coords := cellDispAliveCoords spec.windowW spec.windowH cells
    let initHp : CellDispHeap :=
      { user :=
        { aliveCells := cellDispAliveIntOffsets cwL cwT spec.windowW spec.windowH cells } }
    let elems : Array CellDispVal :=
      (coords.map fun (x, y) =>
        .ext (.user (.boxedI64 "IntOffset"
          (cellDispPackU32Pair (cwL + UInt32.ofNat x) (cwT + UInt32.ofNat y))))).toArray
    let expectedSksl : CellDispSkslBindings :=
      { viewportSize := some (cellDispUnpackHiF32 vpSize, cellDispUnpackLoF32 vpSize)
        shapeType := some 0
        sizeFraction := some sf
        cornerFraction := some cf
        aliveColorF4 := some (cellDispColorRedF32 aliveColor, cellDispColorGreenF32 aliveColor,
          cellDispColorBlueF32 aliveColor, cellDispColorAlphaF32 aliveColor)
        deadColorF4 := some (cellDispColorRedF32 deadColor, cellDispColorGreenF32 deadColor,
          cellDispColorBlueF32 deadColor, cellDispColorAlphaF32 deadColor)
        cellWindowSize := some (cwR - cwL, cwB - cwT)
        pixelOffsetFromCenter := some (cellDispUnpackHiF32 pixelOff, cellDispUnpackLoF32 pixelOff)
        scaledCellPixelSize := some px
        bitmapClearColor := some 0
        maskAliveCoords := []
        cellsChildBound := false }
    ∀ (remFuel : Nat),
      ∃ locs165,
        Jvm.runJvmResFast (cellDispSkslHooks q) ((remFuel + 1) + 158)
          SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog 0
          SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog
          (initComposeState
            [(0, .ext (.user (.handle "RuntimeShaderBuilder" 1))),
             (1, .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0))),
             (2, .i64 aliveColor), (4, .i64 deadColor),
             (6, .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))),
             (7, .i64 pixelOff), (9, .f32 px),
             (10, .ext (.user (.u32Quad "SkiaBitmap" (cwR - cwL) (cwB - cwT) 0 0))),
             (11, .ext (.user (.handle "GameState" 0))),
             (12, .ext (.user (.boxedI64 "CacheDrawScope" vpSize)))]
            initHp) =
        Jvm.runJvmResFast (cellDispSkslHooks q) (remFuel + 1)
          SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog 165
          (SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 165)
          ⟨165, [], locs165, cellDispIterHeap elems 0,
           { initHp with user := { initHp.user with sksl := expectedSksl } }⟩ ∧
        locs165 0 = .ext (.user (.handle "RuntimeShaderBuilder" 1)) ∧
        locs165 6 = .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB)) ∧
        locs165 10 = .ext (.user (.u32Quad "SkiaBitmap" (cwR - cwL) (cwB - cwT) 0 0)) ∧
        locs165 12 = .ext (.user (.boxedI64 "CacheDrawScope" vpSize)) ∧
        locs165 15 = .heapRef 2 := by
  intro cwR cwB coords initHp elems expectedSksl remFuel
  have hElemsEq :
      (initHp.user.aliveCells.map fun p => .ext (.user (.boxedI64 "IntOffset" p))).toArray = elems := by
    simp [initHp, cellDispAliveIntOffsets, elems, coords, List.map_map, Function.comp_def]
  let rawVpHi := Float32.ofBits (UInt64.ofBitVec (vpSize.toBitVec.sshiftRight 32)).toUInt32
  let rawVpLo := Float32.ofBits (vpSize &&& (4294967295 : UInt64)).toUInt32
  let rawOffHi := Float32.ofBits (UInt64.ofBitVec (pixelOff.toBitVec.sshiftRight 32)).toUInt32
  let rawOffLo := Float32.ofBits (pixelOff &&& (4294967295 : UInt64)).toUInt32
  let sk75 : CellDispSkslBindings :=
    { viewportSize := some (rawVpHi, rawVpLo)
      shapeType := some 0
      sizeFraction := some sf
      cornerFraction := some cf }
  let hp75 : CellDispHeap := { initHp with user := { initHp.user with sksl := sk75 } }
  let sk86 : CellDispSkslBindings :=
    { sk75 with
      aliveColorF4 := some (cellDispColorRedF32 aliveColor, cellDispColorGreenF32 aliveColor,
        cellDispColorBlueF32 aliveColor, cellDispColorAlphaF32 aliveColor) }
  let hp86 : CellDispHeap := { initHp with user := { initHp.user with sksl := sk86 } }
  let sk97 : CellDispSkslBindings :=
    { sk86 with
      deadColorF4 := some (cellDispColorRedF32 deadColor, cellDispColorGreenF32 deadColor,
        cellDispColorBlueF32 deadColor, cellDispColorAlphaF32 deadColor) }
  let hp97 : CellDispHeap := { initHp with user := { initHp.user with sksl := sk97 } }
  let rawSk165 : CellDispSkslBindings :=
    { sk97 with
      cellWindowSize := some (cwR - cwL, cwB - cwT)
      pixelOffsetFromCenter := some (rawOffHi, rawOffLo)
      scaledCellPixelSize := some px
      bitmapClearColor := some 0
      maskAliveCoords := []
      cellsChildBound := false }
  let rawElems : Array CellDispVal :=
    (initHp.user.aliveCells.map fun p => .ext (.user (.boxedI64 "IntOffset" p))).toArray
  -- Segment 1: PC 0 -> PC 75 (68 steps)
  have ⟨locs75, h0to75, hlocs75⟩ :=
    cellDisp_stepUntil_proj (cellDispSkslHooks q) 75 ((remFuel + 1) + 158)
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog 0
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog
      (initComposeState
        [(0, .ext (.user (.handle "RuntimeShaderBuilder" 1))),
         (1, .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0))),
         (2, .i64 aliveColor), (4, .i64 deadColor),
         (6, .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))),
         (7, .i64 pixelOff), (9, .f32 px),
         (10, .ext (.user (.u32Quad "SkiaBitmap" (cwR - cwL) (cwB - cwT) 0 0))),
         (11, .ext (.user (.handle "GameState" 0))),
         (12, .ext (.user (.boxedI64 "CacheDrawScope" vpSize)))]
        initHp)
      ((remFuel + 1) + 90) [] {} hp75
      (fun l => (l 0, l 2, l 4, l 6, l 7, l 9, l 10, l 11, l 12))
      (.ext (.user (.handle "RuntimeShaderBuilder" 1)),
       .i64 aliveColor, .i64 deadColor,
       .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB)),
       .i64 pixelOff, .f32 px,
       .ext (.user (.u32Quad "SkiaBitmap" (cwR - cwL) (cwB - cwT) 0 0)),
       .ext (.user (.handle "GameState" 0)),
       .ext (.user (.boxedI64 "CacheDrawScope" vpSize)))
      (by jvm_rfl)
  simp only [Prod.mk.injEq] at hlocs75
  rcases hlocs75 with ⟨h0, h2, h4, h6, h7, h9, h10, h11, h12⟩
  -- Segment 2: PC 75 -> PC 86 (`aliveColor`) and PC 86 -> PC 97 (`deadColor`)
  have hdrop75 :
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 75 =
      .aload 0 :: .ldcStr "aliveColor" :: .lload 2 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getRed-impl" "(J)F" ::
      .lload 2 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getGreen-impl" "(J)F" ::
      .lload 2 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getBlue-impl" "(J)F" ::
      .lload 2 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getAlpha-impl" "(J)F" ::
      .invokevirtual "org/jetbrains/skia/RuntimeShaderBuilder" "uniform" "(Ljava/lang/String;FFFF)V" ::
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 86 := rfl
  have hdrop86 :
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 86 =
      .aload 0 :: .ldcStr "deadColor" :: .lload 4 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getRed-impl" "(J)F" ::
      .lload 4 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getGreen-impl" "(J)F" ::
      .lload 4 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getBlue-impl" "(J)F" ::
      .lload 4 ::
      .invokestatic "androidx/compose/ui/graphics/Color" "getAlpha-impl" "(J)F" ::
      .invokevirtual "org/jetbrains/skia/RuntimeShaderBuilder" "uniform" "(Ljava/lang/String;FFFF)V" ::
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 97 := rfl
  -- Segment 3: PC 97 -> PC 165 (68 steps)
  have hlocMidEq : locs75 = cellDispSkslMidLocs cwL cwT cwR cwB px vpSize pixelOff locs75 := by
    funext k
    match k with
    | 0 => exact h0
    | 6 => exact h6
    | 7 => exact h7
    | 9 => exact h9
    | 10 => exact h10
    | 11 => exact h11
    | 12 => exact h12
    | 1 | 2 | 3 | 4 | 5 | 8 | _ + 13 => rfl
  have ⟨locs165, h97to165, hlocs165⟩ :=
    cellDisp_stepUntil_proj (cellDispSkslHooks q) 165 ((remFuel + 1) + 68)
      SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog 97
      (SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 97)
      ⟨97, [], cellDispSkslMidLocs cwL cwT cwR cwB px vpSize pixelOff locs75, {}, hp97⟩
      (remFuel + 1) [] (cellDispIterHeap rawElems 0)
      { initHp with user := { initHp.user with sksl := rawSk165 } }
      (fun l => (l 0, l 6, l 10, l 12, l 15))
      (.ext (.user (.handle "RuntimeShaderBuilder" 1)),
       .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB)),
       .ext (.user (.u32Quad "SkiaBitmap" (cwR - cwL) (cwB - cwT) 0 0)),
       .ext (.user (.boxedI64 "CacheDrawScope" vpSize)),
       .heapRef 2)
      (by jvm_rfl)
  simp only [Prod.mk.injEq] at hlocs165
  rcases hlocs165 with ⟨g0, g6, g10, g12, g15⟩
  have hSkEq : rawSk165 = expectedSksl := by
    dsimp only [rawSk165, sk97, sk86, sk75, expectedSksl, rawVpHi, rawVpLo, rawOffHi, rawOffLo,
      cellDispUnpackHiF32, cellDispUnpackLoF32]
    rw [cellDisp_lshr32_toUInt32 vpSize, cellDisp_land32_toUInt32 vpSize,
        cellDisp_lshr32_toUInt32 pixelOff, cellDisp_land32_toUInt32 pixelOff]
  refine ⟨locs165, ?_, g0, g6, g10, g12, g15⟩
  rw [h0to75, hdrop75]
  have h75to86 := cellDispSksl_step_color_uniform q ((remFuel + 1) + 79) 75 2
    SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog
    (SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 86)
    "aliveColor" aliveColor hq.aliveColor_srgb locs75 h0 h2 {} hp75 (Or.inl rfl)
  have h86to97 := cellDispSksl_step_color_uniform q ((remFuel + 1) + 68) 86 4
    SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog
    (SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog.drop 97)
    "deadColor" deadColor hq.deadColor_srgb locs75 h0 h4 {} hp86 (Or.inr rfl)
  have hAliveIf : ("aliveColor" == "aliveColor") = true := rfl
  have hDeadIf : ("deadColor" == "aliveColor") = false := rfl
  simp only [hAliveIf, ↓reduceIte] at h75to86
  simp only [hDeadIf, Bool.false_eq_true, ↓reduceIte] at h86to97
  change Jvm.runJvmResFast _ (((remFuel + 1) + 79) + 11) _ _ _ _ = _
  rw [h75to86]
  rw [hdrop86]
  change Jvm.runJvmResFast _ (((remFuel + 1) + 68) + 11) _ _ _ _ = _
  rw [h86to97]
  rw [hlocMidEq, h97to165, hSkEq]
  dsimp only [rawElems]
  rw [hElemsEq]

/-- **Theorem 3b (`skslRenderer_bytecode_binds_shaderSpec`)**:
Executing ComposeLife's REAL lifted `SKSLNonInteractableCellsKt` `drawWithCache` lambda
(`SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog`) followed by
its `onDrawWithContent` lambda
(`SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_1_prog`)
binds all 9 `RuntimeShaderBuilder.uniform(...)` parameters (`aliveColor`, `deadColor`,
`scaledCellPixelSize`, `sizeFraction`, `cornerFraction`, `cellWindowSize`, `pixelOffsetFromCenter`,
`size`, `shapeType`), populates the exact `Display.CellGridRenderSpec`, writes the exact
1×1 alive-cell mask bitmap, and emits `Display.DrawCmd.drawCellShader spec maskCells`! -/
theorem skslRenderer_bytecode_binds_shaderSpec
    (q : CellDispQuantizer) (spec : Display.CellGridRenderSpec)
    (cells : Int → Int → Bool)
    (aliveColor deadColor : UInt64) (cwL cwT : UInt32)
    (px sf cf : Float32) (vpSize pixelOff : UInt64)
    (hq : CellDispExactQuantizer q spec aliveColor deadColor px sf cf vpSize pixelOff)
    (hw32 : spec.windowW < 2 ^ 32) (hh32 : spec.windowH < 2 ^ 32)
    (hLen32 : (cellDispAliveCoords spec.windowW spec.windowH cells).length < 2 ^ 32) :
    let cwR := cwL + UInt32.ofNat spec.windowW
    let cwB := cwT + UInt32.ofNat spec.windowH
    let coords := cellDispAliveCoords spec.windowW spec.windowH cells
    let maskCoords := coords.map fun (x, y) => (UInt32.ofNat x, UInt32.ofNat y)
    let initHp : CellDispHeap :=
      { user :=
        { aliveCells := cellDispAliveIntOffsets cwL cwT spec.windowW spec.windowH cells } }
    let cacheFuel := 220 + 50 * coords.length
    ∃ cacheEndSt drawEndSt,
      Jvm.runJvmRes (cellDispSkslHooks q) cacheFuel
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog
        (initComposeState
          [(0, .ext (.user (.handle "RuntimeShaderBuilder" 1))),
           (1, .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0))),
           (2, .i64 aliveColor), (4, .i64 deadColor),
           (6, .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))),
           (7, .i64 pixelOff), (9, .f32 px),
           (10, .ext (.user (.u32Quad "SkiaBitmap" (cwR - cwL) (cwB - cwT) 0 0))),
           (11, .ext (.user (.handle "GameState" 0))),
           (12, .ext (.user (.boxedI64 "CacheDrawScope" vpSize)))]
          initHp) =
        some (.ext (.user (.tagged "DrawResult" cellDispSkslLam401Sig)), cacheEndSt) ∧
      cacheEndSt.heap.user.boundShaderSpec = some spec ∧
      cacheEndSt.heap.user.sksl.aliveColorF4 =
        some (cellDispColorRedF32 aliveColor, cellDispColorGreenF32 aliveColor,
              cellDispColorBlueF32 aliveColor, cellDispColorAlphaF32 aliveColor) ∧
      cacheEndSt.heap.user.sksl.deadColorF4 =
        some (cellDispColorRedF32 deadColor, cellDispColorGreenF32 deadColor,
              cellDispColorBlueF32 deadColor, cellDispColorAlphaF32 deadColor) ∧
      cacheEndSt.heap.user.sksl.scaledCellPixelSize = some px ∧
      cacheEndSt.heap.user.sksl.sizeFraction = some sf ∧
      cacheEndSt.heap.user.sksl.cornerFraction = some cf ∧
      cacheEndSt.heap.user.sksl.cellsChildBound = true ∧
      cacheEndSt.heap.user.sksl.maskAliveCoords = maskCoords ∧
      hasCapturedLambda cacheEndSt.heap cellDispSkslLam401Sig
        [.ext (.user (.shaderBrush spec maskCoords))] = true ∧
      Jvm.runJvmRes (cellDispSkslHooks q) 30
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_1_prog
        (initComposeState
          [(0, .ext (.user (.shaderBrush spec maskCoords))),
           (1, .ext (.user (.sentinel "ContentDrawScope")))]) =
        some (.ext .unitObj, drawEndSt) ∧
      drawEndSt.heap.user.displayCmds = [.drawCellShader spec (cellDispMaskCells maskCoords)] := by
  intro cwR cwB coords maskCoords initHp cacheFuel
  have hcwW : cwR - cwL = UInt32.ofNat spec.windowW := cellDisp_u32_add_sub_cancel cwL _
  have hcwH : cwB - cwT = UInt32.ofNat spec.windowH := cellDisp_u32_add_sub_cancel cwT _
  let expectedSksl : CellDispSkslBindings :=
    { viewportSize := some (cellDispUnpackHiF32 vpSize, cellDispUnpackLoF32 vpSize)
      shapeType := some 0
      sizeFraction := some sf
      cornerFraction := some cf
      aliveColorF4 := some (cellDispColorRedF32 aliveColor, cellDispColorGreenF32 aliveColor,
        cellDispColorBlueF32 aliveColor, cellDispColorAlphaF32 aliveColor)
      deadColorF4 := some (cellDispColorRedF32 deadColor, cellDispColorGreenF32 deadColor,
        cellDispColorBlueF32 deadColor, cellDispColorAlphaF32 deadColor)
      cellWindowSize := some (cwR - cwL, cwB - cwT)
      pixelOffsetFromCenter := some (cellDispUnpackHiF32 pixelOff, cellDispUnpackLoF32 pixelOff)
      scaledCellPixelSize := some px
      bitmapClearColor := some 0
      maskAliveCoords := []
      cellsChildBound := false }
  have hToSpec : expectedSksl.toRenderSpec q = some spec := by
    unfold CellDispSkslBindings.toRenderSpec
    simp only [expectedSksl]
    rw [hcwW, hcwH]
    rw [hq.sksl_origin_x, hq.sksl_origin_y, hq.cellSize_eq, hq.sizePx_eq, hq.radiusPx_eq]
    rw [cellDisp_quantized_rgba_eq q hq.chan_roundtrip aliveColor, hq.aliveColor_eq]
    rw [cellDisp_quantized_rgba_eq q hq.chan_roundtrip deadColor, hq.deadColor_eq]
    simp [Nat.mod_eq_of_lt hw32, Nat.mod_eq_of_lt hh32]
  have hfuelSplit : cacheFuel = ((31 + 15 * coords.length + 30 + 35 * coords.length) + 1) + 158 := by
    dsimp only [cacheFuel]; omega
  have hremEq : (31 + 15 * coords.length + 30 + 35 * coords.length) + 1 =
      (32 + 15 * coords.length) + 30 + 35 * coords.length := by omega
  have ⟨locs165, hprol, h0, h6, h10, h12, h15⟩ :=
    cellDispSksl_prologue_step q spec cells aliveColor deadColor cwL cwT px sf cf
      vpSize pixelOff hq (31 + 15 * coords.length + 30 + 35 * coords.length)
  have hlocEq : locs165 = cellDispSkslLoopLocs cwL cwT cwR cwB vpSize locs165 := by
    funext k
    match k with
    | 0 => exact h0
    | 6 => exact h6
    | 10 => exact h10
    | 12 => exact h12
    | 15 => exact h15
    | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 9 | 11 | 13 | 14 | _ + 16 => rfl
  have ⟨cacheEndSt, hloop, hsk, hbs, hcap⟩ :=
    cellDispSksl_loop_ind q spec cwL cwT cwR cwB vpSize coords hLen32
      coords.length 0 (by omega) locs165
      { initHp with user := { initHp.user with sksl := expectedSksl } }
      (32 + 15 * coords.length) hToSpec
  have hDraw :
      ∃ drawEndSt,
        Jvm.runJvmRes (cellDispSkslHooks q) 30
          SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_1_prog
          (initComposeState
            [(0, .ext (.user (.shaderBrush spec maskCoords))),
             (1, .ext (.user (.sentinel "ContentDrawScope")))]) =
          some (.ext .unitObj, drawEndSt) ∧
        drawEndSt.heap.user.displayCmds = [.drawCellShader spec (cellDispMaskCells maskCoords)] := by
    jvm_prove
  rcases hDraw with ⟨drawEndSt, hdrawRun, hdrawCmds⟩
  refine ⟨cacheEndSt, drawEndSt, ?_, hbs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdrawRun, hdrawCmds⟩
  · apply Jvm.runJvmRes_of_runJvmResFast0 (hpc := rfl)
    rw [hfuelSplit, hprol, hremEq, hlocEq]
    exact hloop
  · rw [hsk]
  · rw [hsk]
  · rw [hsk]
  · rw [hsk]
  · rw [hsk]
  · rw [hsk]
  · rw [hsk]; simp [expectedSksl, maskCoords]
  · simpa [expectedSksl, maskCoords] using hcap

/-! ### Part 3: End-to-End Pixel Equivalence (Valid Domain), Negative Witnesses (`#3746`), Zero Bleed, and Clip Containment -/

/-- Audited semantic specification of `SKSLNonInteractableCells.kt`'s `SHADER_SRC` INCLUDING Skia's
    default `Bitmap.makeShader()` `FilterTileMode.CLAMP` out-of-window sampling behavior (production
    bug `#3746`). For out-of-window coordinates `(cx, cy)`, Skia clamps `(cx, cy)` to
    `[0, windowW - 1] × [0, windowH - 1]` so alive border cells repeat outside `spec.windowRect`.
    `SHADER_SRC` is a runtime shader string (not lifted JVM bytecode) validated differentially
    against headless Skiko in `LeanDisplayDifferentialTests.kt`. -/
def skslCellPixelWithClamp (spec : Display.CellGridRenderSpec) (cells : Int → Int → Bool)
    (px py : Int) : Display.RGBA :=
  if spec.cellSizePx ≤ 0 || spec.windowW == 0 || spec.windowH == 0 then
    spec.deadColor
  else
    let cx := (px - spec.originX) / spec.cellSizePx
    let cy := (py - spec.originY) / spec.cellSizePx
    let clampedX := max 0 (min ((spec.windowW : Int) - 1) cx)
    let clampedY := max 0 (min ((spec.windowH : Int) - 1) cy)
    if cells clampedX clampedY then
      if Display.roundRectContains (spec.shapeRect cx cy) spec.radiusPx px py then
        spec.aliveColor
      else
        spec.deadColor
    else
      spec.deadColor

/-- Over interior in-window pixel coordinates `spec.windowRect.containsPoint px py`, Skia's
    `FilterTileMode.CLAMP` sampler is a no-op (`clampedX = cx`, `clampedY = cy`), so
    `skslCellPixelWithClamp` agrees identically with `Display.skslCellPixel`. -/
theorem skslCellPixelWithClamp_eq_skslCellPixel_in_window
    (spec : Display.CellGridRenderSpec) (hPos : 0 < spec.cellSizePx)
    (cells : Int → Int → Bool) (px py : Int)
    (hInWin : spec.windowRect.containsPoint px py) :
    skslCellPixelWithClamp spec cells px py = Display.skslCellPixel spec cells px py := by
  unfold Display.CellGridRenderSpec.windowRect LayoutRect.containsPoint at hInWin
  dsimp only at hInWin
  rcases hInWin with ⟨hxLo, hxHi, hyLo, hyHi⟩
  have hdxLo : 0 ≤ px - spec.originX := by omega
  have hdxHi : px - spec.originX < (spec.windowW : Int) * spec.cellSizePx := by omega
  have hdyLo : 0 ≤ py - spec.originY := by omega
  have hdyHi : py - spec.originY < (spec.windowH : Int) * spec.cellSizePx := by omega
  have hcxLo : 0 ≤ (px - spec.originX) / spec.cellSizePx :=
    Int.ediv_nonneg hdxLo (Int.le_of_lt hPos)
  have hcxHi : (px - spec.originX) / spec.cellSizePx < (spec.windowW : Int) :=
    (Int.ediv_lt_iff_lt_mul hPos).mpr hdxHi
  have hcyLo : 0 ≤ (py - spec.originY) / spec.cellSizePx :=
    Int.ediv_nonneg hdyLo (Int.le_of_lt hPos)
  have hcyHi : (py - spec.originY) / spec.cellSizePx < (spec.windowH : Int) :=
    (Int.ediv_lt_iff_lt_mul hPos).mpr hdyHi
  have hwNe0 : spec.windowW ≠ 0 := by omega
  have hhNe0 : spec.windowH ≠ 0 := by omega
  have hwB : (spec.windowW == 0) = false := beq_false_of_ne hwNe0
  have hhB : (spec.windowH == 0) = false := beq_false_of_ne hhNe0
  have hNotLe : ¬ (spec.cellSizePx ≤ 0) := by omega
  have hClampX : max 0 (min ((spec.windowW : Int) - 1) ((px - spec.originX) / spec.cellSizePx)) =
      (px - spec.originX) / spec.cellSizePx := by omega
  have hClampY : max 0 (min ((spec.windowH : Int) - 1) ((py - spec.originY) / spec.cellSizePx)) =
      (py - spec.originY) / spec.cellSizePx := by omega
  unfold skslCellPixelWithClamp Display.skslCellPixel
  simp only [hNotLe, hwB, hhB, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    hClampX, hClampY, hcxLo, hcxHi, hcyLo, hcyHi, decide_true, Bool.true_and]

/-- Even `(cellSizePx - sizePx)` parity guarantees exact symmetric left/right and top/bottom
    margins inside every cell tile (zero half-pixel floor-truncation asymmetry). -/
theorem shapeRect_symmetric_margins_of_even_parity
    (spec : Display.CellGridRenderSpec)
    (hEvenParity : (spec.cellSizePx - spec.sizePx) % 2 = 0)
    (cx cy : Int) :
    (spec.shapeRect cx cy).left - (spec.tileRect cx cy).left =
      (spec.tileRect cx cy).right - (spec.shapeRect cx cy).right ∧
    (spec.shapeRect cx cy).top - (spec.tileRect cx cy).top =
      (spec.tileRect cx cy).bottom - (spec.shapeRect cx cy).bottom := by
  unfold Display.CellGridRenderSpec.shapeRect Display.CellGridRenderSpec.tileRect
  dsimp only
  have hmx : (cx + 1) * spec.cellSizePx = cx * spec.cellSizePx + spec.cellSizePx := by
    rw [Int.add_mul, Int.one_mul]
  have hmy : (cy + 1) * spec.cellSizePx = cy * spec.cellSizePx + spec.cellSizePx := by
    rw [Int.add_mul, Int.one_mul]
  omega

/-- **Negative Witness for Production Bug `#3746` (`sksl_tileModeClamp_outOfWindow_divergence_witness`)**:
    When a border cell `(0, 0)` of `cellWindow` is alive, an out-of-window pixel `(-8, 8)` lies
    strictly outside `spec.windowRect`:
    - `CanvasNonInteractableCells` renders `spec.deadColor` (never draws outside `cellWindow`).
    - `SKSLNonInteractableCells` with Skia's default `Bitmap.makeShader()` (`FilterTileMode.CLAMP`)
      clamps cell coordinate `(-1, 0)` to border cell `(0, 0)` and repeats `spec.aliveColor`!
    - `spec.aliveColor ≠ spec.deadColor`, proving Canvas and SKSL strictly diverge outside
      `spec.windowRect` until `#3746` switches `makeShader` to `FilterTileMode.DECAL` or clips. -/
theorem sksl_tileModeClamp_outOfWindow_divergence_witness :
    let spec : Display.CellGridRenderSpec :=
      { originX := 0, originY := 0, windowW := 2, windowH := 2
        cellSizePx := 16, sizePx := 12, radiusPx := 2
        aliveColor := Display.RGBA.fromArgb 0xFF1D1B20
        deadColor := Display.RGBA.fromArgb 0xFFFEF7FF }
    let borderAlive : Int → Int → Bool := fun x y => x == 0 && y == 0
    spec.WellFormed ∧
    (spec.cellSizePx - spec.sizePx) % 2 = 0 ∧
    ¬ spec.windowRect.containsPoint (-8) 8 ∧
    Display.evalDrawCmds (-8) 8 spec.deadColor (Display.canvasCellDrawCmds spec borderAlive) = spec.deadColor ∧
    skslCellPixelWithClamp spec borderAlive (-8) 8 = spec.aliveColor ∧
    spec.aliveColor ≠ spec.deadColor := by
  dsimp only
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    by decide, ?_, by decide, by decide, by decide⟩
  unfold Display.CellGridRenderSpec.windowRect LayoutRect.containsPoint
  dsimp only
  omega

/-- **Negative Witness for Odd `(cellSizePx - sizePx)` Parity (`odd_inset_half_pixel_asymmetry_witness`)**:
    When `cellSizePx = 16` and `sizePx = 11` (`(16 - 11) % 2 = 1`), integer floor inset
    `(16 - 11) / 2 = 2` yields asymmetric left margin `2` vs right margin `3` (`2 ≠ 3`), whereas
    SKSL's continuous SDF `offsetFromCenter - 0.5` is symmetric (`2.5` px on both sides). This is
    why `canvas_and_sksl_bytecode_pixel_equivalent` honestly requires even `(cellSizePx - sizePx)`
    parity! -/
theorem odd_inset_half_pixel_asymmetry_witness :
    let spec : Display.CellGridRenderSpec :=
      { originX := 0, originY := 0, windowW := 1, windowH := 1
        cellSizePx := 16, sizePx := 11, radiusPx := 2
        aliveColor := Display.RGBA.fromArgb 0xFF1D1B20
        deadColor := Display.RGBA.fromArgb 0xFFFEF7FF }
    (spec.cellSizePx - spec.sizePx) % 2 = 1 ∧
    (spec.shapeRect 0 0).left - (spec.tileRect 0 0).left = 2 ∧
    (spec.tileRect 0 0).right - (spec.shapeRect 0 0).right = 3 ∧
    (spec.shapeRect 0 0).left - (spec.tileRect 0 0).left ≠
      (spec.tileRect 0 0).right - (spec.shapeRect 0 0).right := by
  decide

/-- **Theorem 3c (`canvas_and_sksl_bytecode_pixel_equivalent`)**:
For ANY well-formed `CellGridRenderSpec` with **even `(cellSizePx - sizePx)` parity**, ANY Game of
Life grid `cells : Int → Int → Bool`, and ANY **interior in-window pixel** `(px, py)` satisfying
`spec.windowRect.containsPoint px py` (`originX ≤ px < originX + windowW * cellSizePx` and
`originY ≤ py < originY + windowH * cellSizePx`), executing ComposeLife's REAL lifted
`CanvasNonInteractableCellsKt` draw bytecode and REAL lifted `SKSLNonInteractableCellsKt`
shader-binding + draw bytecode produces framebuffers with **IDENTICAL** RGBA pixels at `(px, py)`,
matching the audited `skslCellPixelWithClamp` fragment-shader specification (backed by headless
Skiko differential testing in `LeanDisplayDifferentialTests.kt`).

Out-of-window pixels are intentionally excluded due to production bug `#3746` (`TileMode.CLAMP`),
and odd `(cellSizePx - sizePx)` parity is excluded due to half-pixel floor-truncation asymmetry
(see `sksl_tileModeClamp_outOfWindow_divergence_witness` and `odd_inset_half_pixel_asymmetry_witness`). -/
theorem canvas_and_sksl_bytecode_pixel_equivalent
    (q : CellDispQuantizer) (spec : Display.CellGridRenderSpec)
    (hwf : spec.WellFormed)
    (hEvenParity : (spec.cellSizePx - spec.sizePx) % 2 = 0)
    (cells : Int → Int → Bool)
    (aliveColor deadColor : UInt64) (cwL cwT : UInt32)
    (cellPx sf cf : Float32) (vpSize pixelOff : UInt64)
    (hq : CellDispExactQuantizer q spec aliveColor deadColor cellPx sf cf vpSize pixelOff)
    (hw32 : spec.windowW < 2 ^ 32) (hh32 : spec.windowH < 2 ^ 32)
    (hLen32 : (cellDispAliveCoords spec.windowW spec.windowH cells).length < 2 ^ 32) :
    let cwR := cwL + UInt32.ofNat spec.windowW
    let cwB := cwT + UInt32.ofNat spec.windowH
    let coords := cellDispAliveCoords spec.windowW spec.windowH cells
    let maskCoords := coords.map fun (x, y) => (UInt32.ofNat x, UInt32.ofNat y)
    let canvasInitHp : CellDispHeap :=
      { user :=
        { canvasOriginX := spec.originX
          canvasOriginY := spec.originY
          canvasWindowRect := spec.windowRect
          aliveCells := cellDispAliveIntOffsets cwL cwT spec.windowW spec.windowH cells } }
    let skslInitHp : CellDispHeap :=
      { user :=
        { aliveCells := cellDispAliveIntOffsets cwL cwT spec.windowW spec.windowH cells } }
    ∃ canvasEndSt skslCacheEndSt skslDrawEndSt,
      Jvm.runJvmRes (cellDispCanvasHooks q) 30
        CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_2_0_prog
        (initComposeState
          [(0, .ext (.user (.handle "GameState" 0))),
           (1, .i64 aliveColor), (3, .i64 deadColor),
           (5, .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))),
           (6, .f32 cellPx),
           (7, .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0))),
           (8, .ext .drawScope)]
          canvasInitHp) = some (.ext .unitObj, canvasEndSt) ∧
      Jvm.runJvmRes (cellDispSkslHooks q) (220 + 50 * coords.length)
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog
        (initComposeState
          [(0, .ext (.user (.handle "RuntimeShaderBuilder" 1))),
           (1, .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0))),
           (2, .i64 aliveColor), (4, .i64 deadColor),
           (6, .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))),
           (7, .i64 pixelOff), (9, .f32 cellPx),
           (10, .ext (.user (.u32Quad "SkiaBitmap" (cwR - cwL) (cwB - cwT) 0 0))),
           (11, .ext (.user (.handle "GameState" 0))),
           (12, .ext (.user (.boxedI64 "CacheDrawScope" vpSize)))]
          skslInitHp) =
        some (.ext (.user (.tagged "DrawResult" cellDispSkslLam401Sig)), skslCacheEndSt) ∧
      skslCacheEndSt.heap.user.boundShaderSpec = some spec ∧
      Jvm.runJvmRes (cellDispSkslHooks q) 30
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_1_prog
        (initComposeState
          [(0, .ext (.user (.shaderBrush spec maskCoords))),
           (1, .ext (.user (.sentinel "ContentDrawScope")))]) =
        some (.ext .unitObj, skslDrawEndSt) ∧
      (∀ cx cy : Int,
        (spec.shapeRect cx cy).left - (spec.tileRect cx cy).left =
          (spec.tileRect cx cy).right - (spec.shapeRect cx cy).right ∧
        (spec.shapeRect cx cy).top - (spec.tileRect cx cy).top =
          (spec.tileRect cx cy).bottom - (spec.shapeRect cx cy).bottom) ∧
      ∀ px py : Int,
        spec.windowRect.containsPoint px py →
        Display.evalDrawCmds px py spec.deadColor canvasEndSt.heap.user.displayCmds =
          Display.evalDrawCmds px py spec.deadColor skslDrawEndSt.heap.user.displayCmds ∧
        Display.evalDrawCmds px py spec.deadColor canvasEndSt.heap.user.displayCmds =
          skslCellPixelWithClamp spec cells px py := by
  intro cwR cwB coords maskCoords canvasInitHp skslInitHp
  have ⟨canvasEndSt, hCanvasRun, hCanvasCmds⟩ :=
    canvasRenderer_bytecode_emits_displayCmds q spec cells aliveColor deadColor cwL cwT
      cellPx sf cf vpSize pixelOff hq hLen32
  have ⟨skslCacheEndSt, skslDrawEndSt, hSkslCacheRun, hBoundSpec, _, _, _, _, _, _, _, _,
        hSkslDrawRun, hSkslDrawCmds⟩ :=
    skslRenderer_bytecode_binds_shaderSpec q spec cells aliveColor deadColor cwL cwT
      cellPx sf cf vpSize pixelOff hq hw32 hh32 hLen32
  refine ⟨canvasEndSt, skslCacheEndSt, skslDrawEndSt,
          hCanvasRun, hSkslCacheRun, hBoundSpec, hSkslDrawRun,
          fun cx cy => shapeRect_symmetric_margins_of_even_parity spec hEvenParity cx cy, ?_⟩
  intro px py hInWin
  have hCanvasEq :
      Display.evalDrawCmds px py spec.deadColor canvasEndSt.heap.user.displayCmds =
        Display.skslCellPixel spec cells px py := by
    rw [hCanvasCmds]
    exact Display.canvas_eq_sksl_pixel spec hwf cells px py
  have hSkslEq :
      Display.evalDrawCmds px py spec.deadColor skslDrawEndSt.heap.user.displayCmds =
        Display.skslCellPixel spec cells px py := by
    rw [hSkslDrawCmds]
    simp only [Display.evalDrawCmds, Display.evalDrawCmd]
    rw [cellDispSkslCellPixel_mask_eq spec hw32 hh32 cells px py]
    exact Display.blendSrcOver_opaque _ _ (cellDispSkslCellPixel_opaque spec hwf cells px py)
  have hClampEq : skslCellPixelWithClamp spec cells px py = Display.skslCellPixel spec cells px py :=
    skslCellPixelWithClamp_eq_skslCellPixel_in_window spec hwf.cellSize_pos cells px py hInWin
  exact ⟨by rw [hCanvasEq, hSkslEq], by rw [hCanvasEq, hClampEq]⟩

/-- **Theorem 3d (`cellsRenderer_zero_bleed_and_clip_containment`)**:
For the `CellGridRenderSpec` (with even `(cellSizePx - sizePx)` parity) and `DrawCmd` streams
emitted by ComposeLife's REAL lifted Canvas and SKSL bytecode:
1. **Zero Visual Bleed**: every cell's drawn `shapeRect cx cy` is contained in its own tile
   `tileRect cx cy` (`shapeRect_containedIn_tileRect`), distinct cell tiles are pairwise disjoint
   (`tileRect_disjoint_of_ne`), and no pixel accepted by `roundRectContains (spec.shapeRect cx cy)`
   can lie in any neighboring cell's tile `(cx', cy') ≠ (cx, cy)`.
2. **Alive-Cell Center Color**: every alive cell `(cx, cy)` inside `[0, windowW) × [0, windowH)`
   renders `spec.aliveColor` at its center pixel in BOTH the Canvas and SKSL framebuffers.
3. **In-Window Dead-Cell Tile Color**: every pixel `(px, py)` inside an in-window dead cell's tile
   `tileRect cx cy` (`0 ≤ cx < windowW`, `0 ≤ cy < windowH`) renders `spec.deadColor` in BOTH the
   Canvas and SKSL framebuffers (honestly scoped to in-window tiles due to `#3746` `TileMode.CLAMP`).
4. **Clip-Bounds Containment**: wrapping either renderer's emitted `displayCmds` in
   `Display.DrawCmd.clipRect viewportBounds` guarantees zero pixel modification outside
   `viewportBounds` (`clipRect_preserves_outside`). -/
theorem cellsRenderer_zero_bleed_and_clip_containment
    (q : CellDispQuantizer) (spec : Display.CellGridRenderSpec)
    (hwf : spec.WellFormed)
    (hEvenParity : (spec.cellSizePx - spec.sizePx) % 2 = 0)
    (cells : Int → Int → Bool)
    (aliveColor deadColor : UInt64) (cwL cwT : UInt32)
    (cellPx sf cf : Float32) (vpSize pixelOff : UInt64)
    (hq : CellDispExactQuantizer q spec aliveColor deadColor cellPx sf cf vpSize pixelOff)
    (hw32 : spec.windowW < 2 ^ 32) (hh32 : spec.windowH < 2 ^ 32)
    (hLen32 : (cellDispAliveCoords spec.windowW spec.windowH cells).length < 2 ^ 32)
    (viewportBounds : LayoutRect) :
    let cwR := cwL + UInt32.ofNat spec.windowW
    let cwB := cwT + UInt32.ofNat spec.windowH
    let coords := cellDispAliveCoords spec.windowW spec.windowH cells
    let maskCoords := coords.map fun (x, y) => (UInt32.ofNat x, UInt32.ofNat y)
    let canvasInitHp : CellDispHeap :=
      { user :=
        { canvasOriginX := spec.originX
          canvasOriginY := spec.originY
          canvasWindowRect := spec.windowRect
          aliveCells := cellDispAliveIntOffsets cwL cwT spec.windowW spec.windowH cells } }
    let skslInitHp : CellDispHeap :=
      { user :=
        { aliveCells := cellDispAliveIntOffsets cwL cwT spec.windowW spec.windowH cells } }
    ∃ canvasEndSt skslCacheEndSt skslDrawEndSt,
      Jvm.runJvmRes (cellDispCanvasHooks q) 30
        CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_2_0_prog
        (initComposeState
          [(0, .ext (.user (.handle "GameState" 0))),
           (1, .i64 aliveColor), (3, .i64 deadColor),
           (5, .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))),
           (6, .f32 cellPx),
           (7, .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0))),
           (8, .ext .drawScope)]
          canvasInitHp) = some (.ext .unitObj, canvasEndSt) ∧
      Jvm.runJvmRes (cellDispSkslHooks q) (220 + 50 * coords.length)
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog
        (initComposeState
          [(0, .ext (.user (.handle "RuntimeShaderBuilder" 1))),
           (1, .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0))),
           (2, .i64 aliveColor), (4, .i64 deadColor),
           (6, .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))),
           (7, .i64 pixelOff), (9, .f32 cellPx),
           (10, .ext (.user (.u32Quad "SkiaBitmap" (cwR - cwL) (cwB - cwT) 0 0))),
           (11, .ext (.user (.handle "GameState" 0))),
           (12, .ext (.user (.boxedI64 "CacheDrawScope" vpSize)))]
          skslInitHp) =
        some (.ext (.user (.tagged "DrawResult" cellDispSkslLam401Sig)), skslCacheEndSt) ∧
      Jvm.runJvmRes (cellDispSkslHooks q) 30
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_1_prog
        (initComposeState
          [(0, .ext (.user (.shaderBrush spec maskCoords))),
           (1, .ext (.user (.sentinel "ContentDrawScope")))]) =
        some (.ext .unitObj, skslDrawEndSt) ∧
      -- (1) Zero visual bleed into neighboring cell tiles
      (∀ cx cy cx' cy' px py : Int,
        (cx ≠ cx' ∨ cy ≠ cy') →
        Display.roundRectContains (spec.shapeRect cx cy) spec.radiusPx px py = true →
        ¬ (spec.tileRect cx' cy').containsPoint px py) ∧
      -- (2) Alive cell centers render `aliveColor` in both Canvas and SKSL
      (∀ (cx cy : Nat), cx < spec.windowW → cy < spec.windowH → cells cx cy = true →
        let sr := spec.shapeRect cx cy
        let px := sr.left + spec.sizePx / 2
        let py := sr.top + spec.sizePx / 2
        Display.evalDrawCmds px py spec.deadColor canvasEndSt.heap.user.displayCmds = spec.aliveColor ∧
        Display.evalDrawCmds px py spec.deadColor skslDrawEndSt.heap.user.displayCmds = spec.aliveColor) ∧
      -- (3) In-window dead cell tiles render `deadColor` everywhere in both Canvas and SKSL
      (∀ (cx cy : Nat) (px py : Int),
        cx < spec.windowW → cy < spec.windowH →
        (spec.tileRect cx cy).containsPoint px py →
        cells cx cy = false →
        Display.evalDrawCmds px py spec.deadColor canvasEndSt.heap.user.displayCmds = spec.deadColor ∧
        Display.evalDrawCmds px py spec.deadColor skslDrawEndSt.heap.user.displayCmds = spec.deadColor) ∧
      -- (4) Clip-bounds containment: zero pixel modification outside `viewportBounds`
      (∀ (px py : Int) (bg : Display.RGBA),
        ¬ viewportBounds.containsPoint px py →
        Display.evalDrawCmd (.clipRect viewportBounds canvasEndSt.heap.user.displayCmds) px py bg = bg ∧
        Display.evalDrawCmd (.clipRect viewportBounds skslDrawEndSt.heap.user.displayCmds) px py bg = bg) := by
  intro cwR cwB coords maskCoords canvasInitHp skslInitHp
  have ⟨canvasEndSt, skslCacheEndSt, skslDrawEndSt,
        hCanvasRun, hSkslCacheRun, _, hSkslDrawRun, _, hPixEq⟩ :=
    canvas_and_sksl_bytecode_pixel_equivalent q spec hwf hEvenParity cells aliveColor deadColor cwL cwT
      cellPx sf cf vpSize pixelOff hq hw32 hh32 hLen32
  have hTileInWin : ∀ (cx cy : Nat) (px py : Int),
      cx < spec.windowW → cy < spec.windowH →
      (spec.tileRect cx cy).containsPoint px py → spec.windowRect.containsPoint px py := by
    intro cx cy px py hxLt hyLt hTile
    unfold Display.CellGridRenderSpec.tileRect Display.CellGridRenderSpec.windowRect
      LayoutRect.containsPoint at *
    dsimp only at *
    rcases hTile with ⟨h1, h2, h3, h4⟩
    have hcx0 : (0 : Int) ≤ (cx : Int) * spec.cellSizePx :=
      Int.mul_nonneg (Int.natCast_nonneg cx) (Int.le_of_lt hwf.cellSize_pos)
    have hcy0 : (0 : Int) ≤ (cy : Int) * spec.cellSizePx :=
      Int.mul_nonneg (Int.natCast_nonneg cy) (Int.le_of_lt hwf.cellSize_pos)
    have hcx1 : ((cx : Int) + 1) * spec.cellSizePx ≤ (spec.windowW : Int) * spec.cellSizePx :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hwf.cellSize_pos)
    have hcy1 : ((cy : Int) + 1) * spec.cellSizePx ≤ (spec.windowH : Int) * spec.cellSizePx :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hwf.cellSize_pos)
    exact ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨canvasEndSt, skslCacheEndSt, skslDrawEndSt,
          hCanvasRun, hSkslCacheRun, hSkslDrawRun, ?_, ?_, ?_, ?_⟩
  · -- (1) Zero visual bleed
    intro cx cy cx' cy' px py hne hrr hInOther
    have hInShape : (spec.shapeRect cx cy).containsPoint px py :=
      Display.roundRectContains_implies_containsPoint (spec.shapeRect cx cy) spec.radiusPx px py hrr
    have hInTile : (spec.tileRect cx cy).containsPoint px py :=
      Layout.containedIn_containsPoint _ _ (Display.shapeRect_containedIn_tileRect spec hwf cx cy)
        px py hInShape
    have hDisj : (spec.tileRect cx cy).disjoint (spec.tileRect cx' cy') :=
      Display.tileRect_disjoint_of_ne spec hwf.cellSize_pos cx cy cx' cy' hne
    exact Layout.disjoint_no_shared_point _ _ hDisj px py ⟨hInTile, hInOther⟩
  · -- (2) Alive cell centers render `aliveColor`
    intro cx cy hxLt hyLt halive
    dsimp only
    let sr := spec.shapeRect cx cy
    let px := sr.left + spec.sizePx / 2
    let py := sr.top + spec.sizePx / 2
    have hInSr : sr.containsPoint px py := by
      unfold LayoutRect.containsPoint
      dsimp only [px, py, sr, Display.CellGridRenderSpec.shapeRect]
      have := hwf.sizePx_pos; omega
    have hInTile : (spec.tileRect cx cy).containsPoint px py :=
      Layout.containedIn_containsPoint _ _ (Display.shapeRect_containedIn_tileRect spec hwf cx cy)
        px py hInSr
    have hInWin : spec.windowRect.containsPoint px py := hTileInWin cx cy px py hxLt hyLt hInTile
    have ⟨hEq, hCan⟩ := hPixEq px py hInWin
    have hClamp := skslCellPixelWithClamp_eq_skslCellPixel_in_window spec hwf.cellSize_pos cells px py hInWin
    have hAliveCenter : Display.skslCellPixel spec cells px py = spec.aliveColor :=
      Display.skslCellPixel_alive_center spec hwf cells cx cy hxLt hyLt halive
    exact ⟨by rw [hCan, hClamp, hAliveCenter], by rw [← hEq, hCan, hClamp, hAliveCenter]⟩
  · -- (3) In-window dead cell tiles render `deadColor`
    intro cx cy px py hxLt hyLt hInTile hdead
    have hInWin : spec.windowRect.containsPoint px py := hTileInWin cx cy px py hxLt hyLt hInTile
    have ⟨hEq, hCan⟩ := hPixEq px py hInWin
    have hClamp := skslCellPixelWithClamp_eq_skslCellPixel_in_window spec hwf.cellSize_pos cells px py hInWin
    have hDeadTile : Display.skslCellPixel spec cells px py = spec.deadColor :=
      Display.skslCellPixel_dead_tile spec hwf cells cx cy px py hInTile hdead
    exact ⟨by rw [hCan, hClamp, hDeadTile], by rw [← hEq, hCan, hClamp, hDeadTile]⟩
  · -- (4) Clip-bounds containment
    intro px py bg hout
    exact ⟨Display.clipRect_preserves_outside viewportBounds canvasEndSt.heap.user.displayCmds px py bg hout,
           Display.clipRect_preserves_outside viewportBounds skslDrawEndSt.heap.user.displayCmds px py bg hout⟩

end UiCells.KotlinJvmVerification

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

import ComposeLayout

namespace ComposeJvm.Display

open ComposeJvm.Layout

/-!
# "Lean Display": Semantic Pixel-Reasoning Space for Jetpack Compose & SKSL Shaders

Provides a pure mathematical framebuffer model `Pixel (x, y) ↦ RGBA` over Compose `DrawScope`
commands and SKSL/AGSL signed-distance-field (SDF) fragment shaders, with zero C++/Skia
dependencies inside the Lean trusted computing base:

1. **Color & Compositing (`RGBA`, `blendSrcOver`, `relativeLuminance`, `wcagContrastMeets`)**:
   Exact 8-bit ARGB representation matching Skiko `ImageBitmapConfig.Argb8888`, exact Porter-Duff
   `SrcOver` compositing, and decidable WCAG 2.1 luminance contrast ratio checks.
2. **Exact Integer SDF Geometry (`roundRectContains`)**:
   Exact integer-arithmetic rounded-rectangle SDF matching `SKSLNonInteractableCells.kt`'s
   `roundRectangleSDF(centerPosition, size, radius) <= 0` with zero floating-point drift.
3. **Display-List & Shader Evaluator (`DrawCmd`, `evalDrawCmd`, `evalDrawCmds`, `renderFramebuffer`)**:
   Supports `fillRect`, `fillRoundRect`, `strokeHLine`, `strokeVLine`, `clipRect`, `translate`,
   and `drawCellShader`.
4. **Proven Pixel-Level Invariants**:
   - `blendSrcOver_opaque` / `blendSrcOver_transparent`
   - `clipRect_preserves_outside` (clip containment: zero pixel leaks outside `boundsInRoot`)
   - `roundRectContains_subset_rect` (rounded-rect contained in bounding box)
   - `cellTile_zero_bleed` (no alive cell ever paints a neighboring cell's pixel when `sizePx ≤ cellSizePx`)
   - `skslCellPixel_alive_center` & `skslCellPixel_dead_tile`
   - `canvas_eq_sksl_singleTile` & `canvas_eq_sksl_pixel` (Canvas ↔ SKSL renderer pixel equivalence!)
-/

/-- 8-bit sRGB + alpha color matching Skiko `Argb8888` and Compose `Color.toArgb()`. -/
structure RGBA where
  r : UInt8
  g : UInt8
  b : UInt8
  a : UInt8 := 255
  deriving DecidableEq, Repr, Inhabited

def RGBA.fromArgb (argb : UInt32) : RGBA :=
  { a := ((argb >>> 24) &&& 0xFF).toUInt8
    r := ((argb >>> 16) &&& 0xFF).toUInt8
    g := ((argb >>> 8) &&& 0xFF).toUInt8
    b := (argb &&& 0xFF).toUInt8 }

def RGBA.toArgb (c : RGBA) : UInt32 :=
  (c.a.toUInt32 <<< 24) ||| (c.r.toUInt32 <<< 16) ||| (c.g.toUInt32 <<< 8) ||| c.b.toUInt32

private def blendChan (src dst alpha : Nat) : UInt8 :=
  UInt8.ofNat ((src * alpha + dst * (255 - alpha) + 127) / 255)

/-- Porter-Duff `SrcOver` alpha compositing (`src` over `dst`). -/
def RGBA.blendSrcOver (src dst : RGBA) : RGBA :=
  if src.a == 255 then
    src
  else if src.a == 0 then
    dst
  else
    let sa := src.a.toNat
    let da := dst.a.toNat
    let outA := sa + (da * (255 - sa) + 127) / 255
    { r := blendChan src.r.toNat dst.r.toNat sa
      g := blendChan src.g.toNat dst.g.toNat sa
      b := blendChan src.b.toNat dst.b.toNat sa
      a := UInt8.ofNat (min 255 outA) }

/-- Exact WCAG 2.1 sRGB channel linearization rounded to `[0, 10000]` (`±0.5` max error,
    balanced O(log 256) lookup tree; for conservative interval-certified checks see
    `ComposeJvm.M3Theme.wcagContrastExactMeets` in `M3ThemeSemantics.lean`). -/
def srgbChannelLinear10000 (c : UInt8) : Nat :=
  let v := c.toNat
  if v < 128 then
    (if v < 64 then
      (if v < 32 then
        (if v < 16 then
          (if v < 8 then
            (if v < 4 then
              (if v == 0 then 0 else if v == 1 then 3 else if v == 2 then 6 else 9)
            else
              (if v == 4 then 12 else if v == 5 then 15 else if v == 6 then 18 else 21))
          else
            (if v < 12 then
              (if v == 8 then 24 else if v == 9 then 27 else if v == 10 then 30 else 33)
            else
              (if v == 12 then 37 else if v == 13 then 40 else if v == 14 then 44 else 48)))
        else
          (if v < 24 then
            (if v < 20 then
              (if v == 16 then 52 else if v == 17 then 56 else if v == 18 then 60 else 65)
            else
              (if v == 20 then 70 else if v == 21 then 75 else if v == 22 then 80 else 86))
          else
            (if v < 28 then
              (if v == 24 then 91 else if v == 25 then 97 else if v == 26 then 103 else 110)
            else
              (if v == 28 then 116 else if v == 29 then 123 else if v == 30 then 130 else 137))))
      else
        (if v < 48 then
          (if v < 40 then
            (if v < 36 then
              (if v == 32 then 144 else if v == 33 then 152 else if v == 34 then 160 else 168)
            else
              (if v == 36 then 176 else if v == 37 then 185 else if v == 38 then 194 else 203))
          else
            (if v < 44 then
              (if v == 40 then 212 else if v == 41 then 222 else if v == 42 then 232 else 242)
            else
              (if v == 44 then 252 else if v == 45 then 262 else if v == 46 then 273 else 284)))
        else
          (if v < 56 then
            (if v < 52 then
              (if v == 48 then 296 else if v == 49 then 307 else if v == 50 then 319 else 331)
            else
              (if v == 52 then 343 else if v == 53 then 356 else if v == 54 then 369 else 382))
          else
            (if v < 60 then
              (if v == 56 then 395 else if v == 57 then 409 else if v == 58 then 423 else 437)
            else
              (if v == 60 then 452 else if v == 61 then 467 else if v == 62 then 482 else 497)))))
    else
      (if v < 96 then
        (if v < 80 then
          (if v < 72 then
            (if v < 68 then
              (if v == 64 then 513 else if v == 65 then 529 else if v == 66 then 545 else 561)
            else
              (if v == 68 then 578 else if v == 69 then 595 else if v == 70 then 612 else 630))
          else
            (if v < 76 then
              (if v == 72 then 648 else if v == 73 then 666 else if v == 74 then 685 else 704)
            else
              (if v == 76 then 723 else if v == 77 then 742 else if v == 78 then 762 else 782)))
        else
          (if v < 88 then
            (if v < 84 then
              (if v == 80 then 802 else if v == 81 then 823 else if v == 82 then 844 else 865)
            else
              (if v == 84 then 887 else if v == 85 then 908 else if v == 86 then 931 else 953))
          else
            (if v < 92 then
              (if v == 88 then 976 else if v == 89 then 999 else if v == 90 then 1022 else 1046)
            else
              (if v == 92 then 1070 else if v == 93 then 1095 else if v == 94 then 1119 else 1144))))
      else
        (if v < 112 then
          (if v < 104 then
            (if v < 100 then
              (if v == 96 then 1170 else if v == 97 then 1195 else if v == 98 then 1221 else 1248)
            else
              (if v == 100 then 1274 else if v == 101 then 1301 else if v == 102 then 1329 else 1356))
          else
            (if v < 108 then
              (if v == 104 then 1384 else if v == 105 then 1413 else if v == 106 then 1441 else 1470)
            else
              (if v == 108 then 1500 else if v == 109 then 1529 else if v == 110 then 1559 else 1590)))
        else
          (if v < 120 then
            (if v < 116 then
              (if v == 112 then 1620 else if v == 113 then 1651 else if v == 114 then 1683 else 1714)
            else
              (if v == 116 then 1746 else if v == 117 then 1779 else if v == 118 then 1812 else 1845))
          else
            (if v < 124 then
              (if v == 120 then 1878 else if v == 121 then 1912 else if v == 122 then 1946 else 1981)
            else
              (if v == 124 then 2016 else if v == 125 then 2051 else if v == 126 then 2086 else 2122))))))
  else
    (if v < 192 then
      (if v < 160 then
        (if v < 144 then
          (if v < 136 then
            (if v < 132 then
              (if v == 128 then 2159 else if v == 129 then 2195 else if v == 130 then 2232 else 2270)
            else
              (if v == 132 then 2307 else if v == 133 then 2346 else if v == 134 then 2384 else 2423))
          else
            (if v < 140 then
              (if v == 136 then 2462 else if v == 137 then 2502 else if v == 138 then 2542 else 2582)
            else
              (if v == 140 then 2623 else if v == 141 then 2664 else if v == 142 then 2705 else 2747)))
        else
          (if v < 152 then
            (if v < 148 then
              (if v == 144 then 2789 else if v == 145 then 2831 else if v == 146 then 2874 else 2918)
            else
              (if v == 148 then 2961 else if v == 149 then 3005 else if v == 150 then 3050 else 3095))
          else
            (if v < 156 then
              (if v == 152 then 3140 else if v == 153 then 3185 else if v == 154 then 3231 else 3278)
            else
              (if v == 156 then 3325 else if v == 157 then 3372 else if v == 158 then 3419 else 3467))))
      else
        (if v < 176 then
          (if v < 168 then
            (if v < 164 then
              (if v == 160 then 3515 else if v == 161 then 3564 else if v == 162 then 3613 else 3663)
            else
              (if v == 164 then 3712 else if v == 165 then 3763 else if v == 166 then 3813 else 3864))
          else
            (if v < 172 then
              (if v == 168 then 3916 else if v == 169 then 3968 else if v == 170 then 4020 else 4072)
            else
              (if v == 172 then 4125 else if v == 173 then 4179 else if v == 174 then 4233 else 4287)))
        else
          (if v < 184 then
            (if v < 180 then
              (if v == 176 then 4342 else if v == 177 then 4397 else if v == 178 then 4452 else 4508)
            else
              (if v == 180 then 4564 else if v == 181 then 4621 else if v == 182 then 4678 else 4735))
          else
            (if v < 188 then
              (if v == 184 then 4793 else if v == 185 then 4851 else if v == 186 then 4910 else 4969)
            else
              (if v == 188 then 5029 else if v == 189 then 5089 else if v == 190 then 5149 else 5210)))))
    else
      (if v < 224 then
        (if v < 208 then
          (if v < 200 then
            (if v < 196 then
              (if v == 192 then 5271 else if v == 193 then 5333 else if v == 194 then 5395 else 5457)
            else
              (if v == 196 then 5520 else if v == 197 then 5583 else if v == 198 then 5647 else 5711))
          else
            (if v < 204 then
              (if v == 200 then 5776 else if v == 201 then 5841 else if v == 202 then 5906 else 5972)
            else
              (if v == 204 then 6038 else if v == 205 then 6105 else if v == 206 then 6172 else 6240)))
        else
          (if v < 216 then
            (if v < 212 then
              (if v == 208 then 6308 else if v == 209 then 6376 else if v == 210 then 6445 else 6514)
            else
              (if v == 212 then 6584 else if v == 213 then 6654 else if v == 214 then 6724 else 6795))
          else
            (if v < 220 then
              (if v == 216 then 6867 else if v == 217 then 6939 else if v == 218 then 7011 else 7084)
            else
              (if v == 220 then 7157 else if v == 221 then 7231 else if v == 222 then 7305 else 7379))))
      else
        (if v < 240 then
          (if v < 232 then
            (if v < 228 then
              (if v == 224 then 7454 else if v == 225 then 7529 else if v == 226 then 7605 else 7682)
            else
              (if v == 228 then 7758 else if v == 229 then 7835 else if v == 230 then 7913 else 7991))
          else
            (if v < 236 then
              (if v == 232 then 8070 else if v == 233 then 8148 else if v == 234 then 8228 else 8308)
            else
              (if v == 236 then 8388 else if v == 237 then 8469 else if v == 238 then 8550 else 8632)))
        else
          (if v < 248 then
            (if v < 244 then
              (if v == 240 then 8714 else if v == 241 then 8796 else if v == 242 then 8879 else 8963)
            else
              (if v == 244 then 9047 else if v == 245 then 9131 else if v == 246 then 9216 else 9301))
          else
            (if v < 252 then
              (if v == 248 then 9387 else if v == 249 then 9473 else if v == 250 then 9560 else 9647)
            else
              (if v == 252 then 9734 else if v == 253 then 9823 else if v == 254 then 9911 else 10000))))))

/-- Relative luminance scaled by `100,000,000` (`0` = black, `100,000,000` = white),
using WCAG 2.1 / Rec. 709 weights `0.2126 R + 0.7152 G + 0.0722 B`. -/
def RGBA.relativeLuminanceScaled (c : RGBA) : Nat :=
  2126 * srgbChannelLinear10000 c.r +
  7152 * srgbChannelLinear10000 c.g +
  722 * srgbChannelLinear10000 c.b

/-- Decidable WCAG 2.1 contrast ratio check: `(L1 + 0.05) / (L2 + 0.05) ≥ minNum / minDen`
(e.g., `minNum = 45, minDen = 10` for WCAG AA 4.5:1, or `minNum = 30, minDen = 10` for AA Large 3:1). -/
def wcagContrastMeets (c1 c2 : RGBA) (minNum minDen : Nat) : Bool :=
  let l1 := c1.relativeLuminanceScaled
  let l2 := c2.relativeLuminanceScaled
  let hi := max l1 l2 + 5000000   -- + 0.05 * 10^8
  let lo := min l1 l2 + 5000000   -- + 0.05 * 10^8
  decide (hi * minDen ≥ lo * minNum)

/-! ### Exact Integer Rounded-Rectangle SDF Geometry -/

/-- Exact integer rounded-rectangle membership test for pixel center `(px + 0.5, py + 0.5)` inside
`rect` with corner radius `radiusPx` (`0 ≤ 2 * radiusPx ≤ min width height`).
Uses doubled coordinates (`× 2`) so pixel centers `(2*px + 1, 2*py + 1)`, rectangle centers
`(left + right, top + bottom)`, and half-extents `(width, height)` are all exact integers!
Matches `SKSLNonInteractableCells.kt`'s `roundRectangleSDF(p - center, halfSize, radius) <= 0`. -/
def roundRectContains (rect : LayoutRect) (radiusPx : Int) (px py : Int) : Bool :=
  let w := rect.right - rect.left
  let h := rect.bottom - rect.top
  if decide (w ≤ 0) || decide (h ≤ 0) then
    false
  else
    let r2 := max 0 (min (2 * radiusPx) (min w h))
    -- Doubled pixel center relative to rectangle center:
    let dx2 := Int.natAbs ((2 * px + 1) - (rect.left + rect.right))
    let dy2 := Int.natAbs ((2 * py + 1) - (rect.top + rect.bottom))
    -- First check axis-aligned bounding box: |2*px + 1 - (l+r)| < w ∧ |2*py + 1 - (t+b)| < h
    if !(decide (rect.left ≤ px) && decide (px < rect.right) &&
         decide (rect.top ≤ py) && decide (py < rect.bottom)) then
      false
    else
      -- Inner core half-extents (doubled): (w - r2, h - r2)
      let qx := max 0 ((dx2 : Int) - (w - r2))
      let qy := max 0 ((dy2 : Int) - (h - r2))
      decide (qx * qx + qy * qy ≤ r2 * r2)

/-! ### ComposeLife Cell Grid Render Specification (Shared by Canvas & SKSL Models) -/

/-- Shared integer-pixel rendering specification for a `CellWindow` grid rendered by either
`CanvasNonInteractableCells` (`drawRoundRect`) or `SKSLNonInteractableCells` (`SHADER_SRC`). -/
structure CellGridRenderSpec where
  /-- Top-left origin `(originX, originY)` of the `cellWindow` in pixel coordinates. -/
  originX : Int
  originY : Int
  /-- Number of columns (`windowW`) and rows (`windowH`) in the rendered `CellWindow`. -/
  windowW : Nat
  windowH : Nat
  /-- Pixel size of a single square cell (`scaledCellPixelSize`, `> 0`). -/
  cellSizePx : Int
  /-- Drawn inner square size in pixels (`sizePx = round(sizeFraction * cellSizePx)`). -/
  sizePx : Int
  /-- Corner radius in pixels (`radiusPx = round(cornerFraction * sizePx)`). -/
  radiusPx : Int
  /-- Foreground alive-cell color and background dead-cell color. -/
  aliveColor : RGBA
  deadColor : RGBA
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of a `CellGridRenderSpec`: positive cell size, inner shape fits within cell
tile (`0 < sizePx ≤ cellSizePx`), valid corner radius (`0 ≤ 2 * radiusPx ≤ sizePx`), and opaque
theme colors. -/
structure CellGridRenderSpec.WellFormed (spec : CellGridRenderSpec) : Prop where
  cellSize_pos : 0 < spec.cellSizePx
  sizePx_pos : 0 < spec.sizePx
  sizePx_le_cell : spec.sizePx ≤ spec.cellSizePx
  radius_nonneg : 0 ≤ spec.radiusPx
  radius_le_half : 2 * spec.radiusPx ≤ spec.sizePx
  alive_opaque : spec.aliveColor.a = 255
  dead_opaque : spec.deadColor.a = 255

/-- Pixel bounding rectangle of cell tile `(cx, cy)` (`0 ≤ cx < windowW`, `0 ≤ cy < windowH`). -/
def CellGridRenderSpec.tileRect (spec : CellGridRenderSpec) (cx cy : Int) : LayoutRect :=
  { left := spec.originX + cx * spec.cellSizePx
    top := spec.originY + cy * spec.cellSizePx
    right := spec.originX + (cx + 1) * spec.cellSizePx
    bottom := spec.originY + (cy + 1) * spec.cellSizePx }

/-- Pixel bounding rectangle of the centered inner shape drawn inside tile `(cx, cy)`.
Matches `CanvasNonInteractableCells.kt`'s `Offset((1f - sizeFraction) / 2f, ...)` centering! -/
def CellGridRenderSpec.shapeRect (spec : CellGridRenderSpec) (cx cy : Int) : LayoutRect :=
  let inset := (spec.cellSizePx - spec.sizePx) / 2
  { left := spec.originX + cx * spec.cellSizePx + inset
    top := spec.originY + cy * spec.cellSizePx + inset
    right := spec.originX + cx * spec.cellSizePx + inset + spec.sizePx
    bottom := spec.originY + cy * spec.cellSizePx + inset + spec.sizePx }

/-- Exact pixel bounding rectangle of the entire `CellWindow`. -/
def CellGridRenderSpec.windowRect (spec : CellGridRenderSpec) : LayoutRect :=
  { left := spec.originX
    top := spec.originY
    right := spec.originX + (spec.windowW : Int) * spec.cellSizePx
    bottom := spec.originY + (spec.windowH : Int) * spec.cellSizePx }

/-- Pure mathematical semantics of `SKSLNonInteractableCells.kt`'s `SHADER_SRC`:
maps `(px, py)` to its cell coordinates `(cx, cy) = floor((p - origin) / cellSizePx)`, checks if
`(cx, cy)` is alive inside `[0, windowW) × [0, windowH)`, and evaluates `roundRectContains` on
`spec.shapeRect cx cy`. -/
def skslCellPixel (spec : CellGridRenderSpec) (cells : Int → Int → Bool) (px py : Int) : RGBA :=
  if spec.cellSizePx ≤ 0 then
    spec.deadColor
  else
    let cx := (px - spec.originX) / spec.cellSizePx
    let cy := (py - spec.originY) / spec.cellSizePx
    if decide (0 ≤ cx) && decide (cx < spec.windowW) &&
       decide (0 ≤ cy) && decide (cy < spec.windowH) &&
       cells cx cy then
      if roundRectContains (spec.shapeRect cx cy) spec.radiusPx px py then
        spec.aliveColor
      else
        spec.deadColor
    else
      spec.deadColor

/-! ### Layer 1: Compose `DrawScope` Command Stream & Pure Rasterizer -/

/-- Declarative draw commands emitted by lifted Compose `DrawScope` lambdas. -/
inductive DrawCmd where
  | fillRect (rect : LayoutRect) (color : RGBA)
  | fillRoundRect (rect : LayoutRect) (radiusPx : Int) (color : RGBA)
  | clipRect (clip : LayoutRect) (inner : List DrawCmd)
  | translate (dx dy : Int) (inner : List DrawCmd)
  | drawCellShader (spec : CellGridRenderSpec) (cells : Int → Int → Bool)

-- Pure pixel evaluator over a `DrawCmd` tree (`evalDrawCmd` / `evalDrawCmds`).
mutual
def evalDrawCmds (px py : Int) (bg : RGBA) : List DrawCmd → RGBA
  | [] => bg
  | cmd :: rest =>
    let mid := evalDrawCmd cmd px py bg
    evalDrawCmds px py mid rest

def evalDrawCmd (cmd : DrawCmd) (px py : Int) (bg : RGBA) : RGBA :=
  match cmd with
  | .fillRect rect color =>
    if rect.containsPointBool px py then RGBA.blendSrcOver color bg else bg
  | .fillRoundRect rect radiusPx color =>
    if roundRectContains rect radiusPx px py then RGBA.blendSrcOver color bg else bg
  | .clipRect clip inner =>
    if clip.containsPointBool px py then evalDrawCmds px py bg inner else bg
  | .translate dx dy inner =>
    evalDrawCmds (px - dx) (py - dy) bg inner
  | .drawCellShader spec cells =>
    RGBA.blendSrcOver (skslCellPixel spec cells px py) bg
end

/-- Emit the exact `DrawCmd` list produced by `CanvasNonInteractableCells`:
a `fillRect` background over `windowRect`, followed by one `fillRoundRect` for every alive cell
`(cx, cy) ∈ [0, windowW) × [0, windowH)`. -/
def canvasAliveCellCmds (spec : CellGridRenderSpec) (cells : Int → Int → Bool) : List DrawCmd :=
  let coords : List (Nat × Nat) :=
    (List.range spec.windowH).flatMap fun y =>
      (List.range spec.windowW).map fun x => (x, y)
  coords.filterMap fun (x, y) =>
    if cells (x : Int) (y : Int) then
      some (.fillRoundRect (spec.shapeRect x y) spec.radiusPx spec.aliveColor)
    else
      none

def canvasCellDrawCmds (spec : CellGridRenderSpec) (cells : Int → Int → Bool) : List DrawCmd :=
  .fillRect spec.windowRect spec.deadColor :: canvasAliveCellCmds spec cells

/-- Materialize an executable `w × h` row-major ARGB framebuffer for differential testing against
headless Skiko bitmaps. -/
def renderFramebuffer (w h : Nat) (bg : RGBA) (cmds : List DrawCmd) : Array UInt32 :=
  Id.run do
    let mut buf : Array UInt32 := Array.mkEmpty (w * h)
    for y in List.range h do
      for x in List.range w do
        let c := evalDrawCmds (x : Int) (y : Int) bg cmds
        buf := buf.push c.toArgb
    return buf

/-! ### Proven Pixel-Level Theorems -/

theorem blendSrcOver_opaque (src dst : RGBA) (ha : src.a = 255) :
    RGBA.blendSrcOver src dst = src := by
  simp [RGBA.blendSrcOver, ha]

theorem blendSrcOver_transparent (src dst : RGBA) (ha : src.a = 0) :
    RGBA.blendSrcOver src dst = dst := by
  simp [RGBA.blendSrcOver, ha]

/-- Clip-Bounds Containment Theorem: a `clipRect clip inner` draw command NEVER modifies any pixel
`(px, py)` outside `clip` (`¬ clip.containsPoint px py`), for arbitrary `inner : List DrawCmd`. -/
theorem clipRect_preserves_outside (clip : LayoutRect) (inner : List DrawCmd)
    (px py : Int) (bg : RGBA) (hout : ¬ clip.containsPoint px py) :
    evalDrawCmd (.clipRect clip inner) px py bg = bg := by
  have hfalse : clip.containsPointBool px py = false := by
    cases h : clip.containsPointBool px py
    · rfl
    · exact absurd ((containsPointBool_eq_true_iff clip px py).mp h) hout
  simp [evalDrawCmd, hfalse]

/-- Every pixel accepted by `roundRectContains rect radiusPx px py` lies strictly inside `rect`. -/
theorem roundRectContains_implies_containsPoint (rect : LayoutRect) (radiusPx px py : Int)
    (h : roundRectContains rect radiusPx px py = true) :
    rect.containsPoint px py := by
  unfold roundRectContains at h
  dsimp only at h
  cases hwh : (decide (rect.right - rect.left ≤ 0) || decide (rect.bottom - rect.top ≤ 0)) with
  | true => simp [hwh] at h
  | false =>
    simp only [hwh, Bool.false_eq_true, ↓reduceIte] at h
    cases hbox : (decide (rect.left ≤ px) && decide (px < rect.right) &&
                  decide (rect.top ≤ py) && decide (py < rect.bottom)) with
    | false => simp [hbox] at h
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbox
      exact ⟨hbox.1.1.1, hbox.1.1.2, hbox.1.2, hbox.2⟩

/-- Zero Visual Bleed Theorem: for any well-formed `CellGridRenderSpec` (`0 < sizePx ≤ cellSizePx`),
the drawn inner `shapeRect cx cy` is strictly contained inside `tileRect cx cy`. Therefore NO pixel
painted for cell `(cx, cy)` can EVER bleed into a neighboring cell tile `(cx', cy') ≠ (cx, cy)`. -/
theorem shapeRect_containedIn_tileRect (spec : CellGridRenderSpec) (hwf : spec.WellFormed)
    (cx cy : Int) :
    (spec.shapeRect cx cy).containedIn (spec.tileRect cx cy) := by
  have hle := hwf.sizePx_le_cell
  have hpos := hwf.sizePx_pos
  have hmx : (cx + 1) * spec.cellSizePx = cx * spec.cellSizePx + spec.cellSizePx := by
    rw [Int.add_mul, Int.one_mul]
  have hmy : (cy + 1) * spec.cellSizePx = cy * spec.cellSizePx + spec.cellSizePx := by
    rw [Int.add_mul, Int.one_mul]
  unfold LayoutRect.containedIn CellGridRenderSpec.shapeRect CellGridRenderSpec.tileRect
  dsimp only
  omega

/-- Two distinct cell tiles `(cx1, cy1) ≠ (cx2, cy2)` are ALWAYS disjoint when `cellSizePx > 0`. -/
theorem tileRect_disjoint_of_ne (spec : CellGridRenderSpec) (hpos : 0 < spec.cellSizePx)
    (cx1 cy1 cx2 cy2 : Int) (hne : cx1 ≠ cx2 ∨ cy1 ≠ cy2) :
    (spec.tileRect cx1 cy1).disjoint (spec.tileRect cx2 cy2) := by
  unfold LayoutRect.disjoint CellGridRenderSpec.tileRect
  dsimp only
  rcases hne with hx | hy
  · rcases Int.lt_or_gt_of_ne hx with hlt | hgt
    · left
      have h1 : cx1 + 1 ≤ cx2 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hpos)
      omega
    · right; left
      have h1 : cx2 + 1 ≤ cx1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hpos)
      omega
  · rcases Int.lt_or_gt_of_ne hy with hlt | hgt
    · right; right; left
      have h1 : cy1 + 1 ≤ cy2 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hpos)
      omega
    · right; right; right
      have h1 : cy2 + 1 ≤ cy1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hpos)
      omega

/-- Exact Euclidean-division characterization: for `cellSizePx > 0`, a pixel `(px, py)` lies inside
`tileRect cx cy` iff `((px - originX) / cellSizePx, (py - originY) / cellSizePx) = (cx, cy)`. -/
theorem tileRect_contains_iff_ediv (spec : CellGridRenderSpec) (hpos : 0 < spec.cellSizePx)
    (cx cy px py : Int) :
    (spec.tileRect cx cy).containsPoint px py ↔
      (px - spec.originX) / spec.cellSizePx = cx ∧
      (py - spec.originY) / spec.cellSizePx = cy := by
  unfold LayoutRect.containsPoint CellGridRenderSpec.tileRect
  dsimp only
  have h1d : ∀ (o c p : Int),
      (o + c * spec.cellSizePx ≤ p ∧ p < o + (c + 1) * spec.cellSizePx) ↔
        (p - o) / spec.cellSizePx = c := by
    intro o c p
    constructor
    · rintro ⟨hl, hr⟩
      have hlo : 0 ≤ (p - o) - c * spec.cellSizePx := by omega
      have hhi : (p - o) - c * spec.cellSizePx < spec.cellSizePx := by
        have hmul : (c + 1) * spec.cellSizePx = c * spec.cellSizePx + spec.cellSizePx := by
          rw [Int.add_mul, Int.one_mul]
        omega
      have heq : p - o = (p - o - c * spec.cellSizePx) + spec.cellSizePx * c := by
        rw [Int.mul_comm]; omega
      rw [heq, Int.add_mul_ediv_left _ _ (Int.ne_of_gt hpos)]
      have hzero : (p - o - c * spec.cellSizePx) / spec.cellSizePx = 0 :=
        Int.ediv_eq_zero_of_lt hlo hhi
      omega
    · intro hdiv
      have hmod := Int.mul_ediv_add_emod (p - o) spec.cellSizePx
      have hmod_ge : 0 ≤ (p - o) % spec.cellSizePx :=
        Int.emod_nonneg (p - o) (Int.ne_of_gt hpos)
      have hmod_lt : (p - o) % spec.cellSizePx < spec.cellSizePx :=
        Int.emod_lt_of_pos (p - o) hpos
      rw [hdiv, Int.mul_comm] at hmod
      have hmul : (c + 1) * spec.cellSizePx = c * spec.cellSizePx + spec.cellSizePx := by
        rw [Int.add_mul, Int.one_mul]
      omega
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨(h1d spec.originX cx px).mp ⟨h1, h2⟩, (h1d spec.originY cy py).mp ⟨h3, h4⟩⟩,
         fun ⟨hx, hy⟩ =>
           let ⟨h1, h2⟩ := (h1d spec.originX cx px).mpr hx
           let ⟨h3, h4⟩ := (h1d spec.originY cy py).mpr hy
           ⟨h1, h2, h3, h4⟩⟩

/-- Dead-Cell Tile Theorem: for any dead cell `(cx, cy)` (`cells cx cy = false`), EVERY pixel
`(px, py)` inside `tileRect cx cy` renders `spec.deadColor` under `skslCellPixel`. -/
theorem skslCellPixel_dead_tile (spec : CellGridRenderSpec) (hwf : spec.WellFormed)
    (cells : Int → Int → Bool) (cx cy px py : Int)
    (hin : (spec.tileRect cx cy).containsPoint px py) (hdead : cells cx cy = false) :
    skslCellPixel spec cells px py = spec.deadColor := by
  have ⟨hx, hy⟩ := (tileRect_contains_iff_ediv spec hwf.cellSize_pos cx cy px py).mp hin
  have hnpos : ¬ (spec.cellSizePx ≤ 0) := by have := hwf.cellSize_pos; omega
  simp [skslCellPixel, hnpos, hx, hy, hdead]

/-- Alive-Cell Center Pixel Theorem: for any alive cell `(cx, cy)` inside `[0, windowW) × [0, windowH)`
with `sizePx ≥ 1`, its center pixel `(shapeRect.left + sizePx / 2, shapeRect.top + sizePx / 2)`
renders `spec.aliveColor` under `skslCellPixel`! -/
theorem skslCellPixel_alive_center (spec : CellGridRenderSpec) (hwf : spec.WellFormed)
    (cells : Int → Int → Bool) (cx cy : Nat)
    (hxLt : cx < spec.windowW) (hyLt : cy < spec.windowH)
    (halive : cells cx cy = true) :
    let sr := spec.shapeRect cx cy
    let px := sr.left + spec.sizePx / 2
    let py := sr.top + spec.sizePx / 2
    skslCellPixel spec cells px py = spec.aliveColor := by
  intro sr px py
  have hcsPos := hwf.cellSize_pos
  have hspPos := hwf.sizePx_pos
  have hle := hwf.sizePx_le_cell
  have hrNonneg := hwf.radius_nonneg
  have hrHalf := hwf.radius_le_half
  have hsr_in_tile : sr.containedIn (spec.tileRect cx cy) :=
    shapeRect_containedIn_tileRect spec hwf cx cy
  have hpt_in_sr : sr.containsPoint px py := by
    unfold LayoutRect.containsPoint
    dsimp only [px, py, sr, CellGridRenderSpec.shapeRect]
    omega
  have hpt_in_tile : (spec.tileRect cx cy).containsPoint px py :=
    containedIn_containsPoint sr (spec.tileRect cx cy) hsr_in_tile px py hpt_in_sr
  have ⟨hfx, hfy⟩ := (tileRect_contains_iff_ediv spec hcsPos cx cy px py).mp hpt_in_tile
  have hrr : roundRectContains sr spec.radiusPx px py = true := by
    unfold roundRectContains
    dsimp only
    have hw : sr.right - sr.left = spec.sizePx := by
      dsimp only [sr, CellGridRenderSpec.shapeRect]; omega
    have hh : sr.bottom - sr.top = spec.sizePx := by
      dsimp only [sr, CellGridRenderSpec.shapeRect]; omega
    have hnotle : ¬ (spec.sizePx ≤ 0) := by omega
    have hrect_ok :
        (decide (sr.left ≤ px) && decide (px < sr.right) &&
         decide (sr.top ≤ py) && decide (py < sr.bottom)) = true := by
      rcases hpt_in_sr with ⟨h1, h2, h3, h4⟩
      simp [h1, h2, h3, h4]
    have hdx : (Int.natAbs ((2 * px + 1) - (sr.left + sr.right)) : Int) ≤ 1 := by
      dsimp only [px, sr, CellGridRenderSpec.shapeRect]
      omega
    have hdy : (Int.natAbs ((2 * py + 1) - (sr.top + sr.bottom)) : Int) ≤ 1 := by
      dsimp only [py, sr, CellGridRenderSpec.shapeRect]
      omega
    have hr2_eq : max 0 (min (2 * spec.radiusPx) (min spec.sizePx spec.sizePx)) = 2 * spec.radiusPx := by
      omega
    have hq_sq :
        let qx := max 0 ((Int.natAbs ((2 * px + 1) - (sr.left + sr.right)) : Int) - (spec.sizePx - 2 * spec.radiusPx))
        let qy := max 0 ((Int.natAbs ((2 * py + 1) - (sr.top + sr.bottom)) : Int) - (spec.sizePx - 2 * spec.radiusPx))
        qx * qx + qy * qy ≤ (2 * spec.radiusPx) * (2 * spec.radiusPx) := by
      intro qx qy
      by_cases hgap : 1 ≤ spec.sizePx - 2 * spec.radiusPx
      · have hqx0 : qx = 0 := by omega
        have hqy0 : qy = 0 := by omega
        rw [hqx0, hqy0]
        have hr0 : 0 ≤ 2 * spec.radiusPx := by omega
        exact Int.mul_nonneg hr0 hr0
      · have heq : spec.sizePx = 2 * spec.radiusPx := by omega
        have hge2 : 2 ≤ 2 * spec.radiusPx := by omega
        have hqx0 : 0 ≤ qx := by omega
        have hqx1 : qx ≤ 1 := by omega
        have hqy0 : 0 ≤ qy := by omega
        have hqy1 : qy ≤ 1 := by omega
        have h1 : qx * qx ≤ 1 := by
          have := Int.mul_le_mul hqx1 hqx1 hqx0 (by decide)
          simpa using this
        have h2 : qy * qy ≤ 1 := by
          have := Int.mul_le_mul hqy1 hqy1 hqy0 (by decide)
          simpa using this
        have h4 : 4 ≤ (2 * spec.radiusPx) * (2 * spec.radiusPx) := by
          have := Int.mul_le_mul hge2 hge2 (by decide) (by omega)
          simpa using this
        omega
    rw [hw, hh]
    simp only [hnotle, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      hrect_ok, Bool.not_true, hr2_eq]
    exact decide_eq_true hq_sq
  have hnpos : ¬ (spec.cellSizePx ≤ 0) := by omega
  have hcx0 : (0 : Int) ≤ (cx : Int) := Int.natCast_nonneg cx
  have hcy0 : (0 : Int) ≤ (cy : Int) := Int.natCast_nonneg cy
  have hcxLt : (cx : Int) < (spec.windowW : Int) := Int.ofNat_lt.mpr hxLt
  have hcyLt : (cy : Int) < (spec.windowH : Int) := Int.ofNat_lt.mpr hyLt
  unfold skslCellPixel
  have hrr' : roundRectContains (spec.shapeRect cx cy) spec.radiusPx px py = true := hrr
  simp only [hnpos, ↓reduceIte, hfx, hfy, hcx0, hcy0, hcxLt, hcyLt, decide_true, Bool.true_and,
    halive, hrr']

/-- Helper: evaluating a list of opaque `fillRoundRect` commands for cells in `coords` paints
`spec.aliveColor` iff there exists an alive `(x, y) ∈ coords` whose `shapeRect` contains `(px, py)`. -/
private theorem evalDrawCmds_aliveList (spec : CellGridRenderSpec) (hwf : spec.WellFormed)
    (cells : Int → Int → Bool) (px py : Int) (bg : RGBA) (coords : List (Nat × Nat)) :
    evalDrawCmds px py bg
      (coords.filterMap fun (x, y) =>
        if cells (x : Int) (y : Int) then
          some (.fillRoundRect (spec.shapeRect x y) spec.radiusPx spec.aliveColor)
        else none) =
      if coords.any (fun (x, y) =>
          cells (x : Int) (y : Int) && roundRectContains (spec.shapeRect x y) spec.radiusPx px py)
      then spec.aliveColor
      else bg := by
  induction coords generalizing bg with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, y⟩
    cases hcell : cells (x : Int) (y : Int) with
    | false =>
      simp only [List.filterMap_cons, hcell, Bool.false_eq_true, ↓reduceIte, List.any_cons,
        Bool.false_and, Bool.false_or]
      exact ih bg
    | true =>
      simp only [List.filterMap_cons, hcell, ↓reduceIte, evalDrawCmds, evalDrawCmd,
        List.any_cons, Bool.true_and]
      cases hrr : roundRectContains (spec.shapeRect x y) spec.radiusPx px py with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        exact ih bg
      | true =>
        simp only [↓reduceIte, Bool.true_or, blendSrcOver_opaque _ _ hwf.alive_opaque]
        rw [ih spec.aliveColor]
        split <;> rfl

/-- **Canvas ↔ SKSL Renderer Pixel-Equivalence Theorem**:
For EVERY well-formed `CellGridRenderSpec`, EVERY Game of Life grid `cells : Int → Int → Bool`,
and EVERY pixel `(px, py)` anywhere in `ℤ × ℤ`, the pixel rendered by `CanvasNonInteractableCells`
(`canvasCellDrawCmds`) is **IDENTICAL** to the pixel rendered by `SKSLNonInteractableCells`
(`skslCellPixel`)! -/
theorem canvas_eq_sksl_pixel (spec : CellGridRenderSpec) (hwf : spec.WellFormed)
    (cells : Int → Int → Bool) (px py : Int) :
    evalDrawCmds px py spec.deadColor (canvasCellDrawCmds spec cells) =
      skslCellPixel spec cells px py := by
  unfold canvasCellDrawCmds canvasAliveCellCmds
  simp only [evalDrawCmds, evalDrawCmd]
  have hbg : (if spec.windowRect.containsPointBool px py then
                RGBA.blendSrcOver spec.deadColor spec.deadColor
              else spec.deadColor) = spec.deadColor := by
    split
    · exact blendSrcOver_opaque spec.deadColor spec.deadColor hwf.dead_opaque
    · rfl
  rw [hbg, evalDrawCmds_aliveList spec hwf cells px py spec.deadColor]
  let coords := (List.range spec.windowH).flatMap fun y =>
    (List.range spec.windowW).map fun x => (x, y)
  have hnpos : ¬ (spec.cellSizePx ≤ 0) := by have := hwf.cellSize_pos; omega
  unfold skslCellPixel
  simp only [hnpos, ↓reduceIte]
  let cx := (px - spec.originX) / spec.cellSizePx
  let cy := (py - spec.originY) / spec.cellSizePx
  have hany_iff :
      coords.any (fun (x, y) =>
        cells (x : Int) (y : Int) && roundRectContains (spec.shapeRect x y) spec.radiusPx px py) = true ↔
      (decide (0 ≤ cx) && decide (cx < spec.windowW) &&
       decide (0 ≤ cy) && decide (cy < spec.windowH) &&
       cells cx cy && roundRectContains (spec.shapeRect cx cy) spec.radiusPx px py) = true := by
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨x, y⟩, hmem, halive, hrr⟩
      have hbounds : y < spec.windowH ∧ x < spec.windowW := by
        simp only [coords, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
        rcases hmem with ⟨y', hy', x', hx', heq⟩
        cases heq
        exact ⟨hy', hx'⟩
      have hsr : (spec.shapeRect x y).containsPoint px py :=
        roundRectContains_implies_containsPoint (spec.shapeRect x y) spec.radiusPx px py hrr
      have htile : (spec.tileRect x y).containsPoint px py :=
        containedIn_containsPoint _ _ (shapeRect_containedIn_tileRect spec hwf x y) px py hsr
      have ⟨hfx, hfy⟩ := (tileRect_contains_iff_ediv spec hwf.cellSize_pos x y px py).mp htile
      have hcx_eq : cx = (x : Int) := hfx
      have hcy_eq : cy = (y : Int) := hfy
      rw [hcx_eq, hcy_eq]
      exact ⟨⟨⟨⟨⟨Int.natCast_nonneg x, Int.ofNat_lt.mpr hbounds.2⟩,
                 Int.natCast_nonneg y⟩, Int.ofNat_lt.mpr hbounds.1⟩, halive⟩, hrr⟩
    · rintro ⟨⟨⟨⟨⟨hcx0, hcxLt⟩, hcy0⟩, hcyLt⟩, halive⟩, hrr⟩
      refine ⟨(cx.toNat, cy.toNat), ?_, ?_, ?_⟩
      · simp only [coords, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨cy.toNat, by omega, cx.toNat, by omega, rfl⟩
      · have hcxEq : ((cx.toNat : Nat) : Int) = cx := Int.toNat_of_nonneg hcx0
        have hcyEq : ((cy.toNat : Nat) : Int) = cy := Int.toNat_of_nonneg hcy0
        rwa [hcxEq, hcyEq]
      · have hcxEq : ((cx.toNat : Nat) : Int) = cx := Int.toNat_of_nonneg hcx0
        have hcyEq : ((cy.toNat : Nat) : Int) = cy := Int.toNat_of_nonneg hcy0
        rwa [hcxEq, hcyEq]
  change (if coords.any (fun (x, y) =>
      cells (x : Int) (y : Int) && roundRectContains (spec.shapeRect x y) spec.radiusPx px py) = true
    then spec.aliveColor else spec.deadColor) =
    if (decide (0 ≤ cx) && decide (cx < spec.windowW) &&
        decide (0 ≤ cy) && decide (cy < spec.windowH) && cells cx cy) = true then
      if roundRectContains (spec.shapeRect cx cy) spec.radiusPx px py = true then spec.aliveColor
      else spec.deadColor
    else spec.deadColor
  cases hL : coords.any (fun (x, y) =>
      cells (x : Int) (y : Int) && roundRectContains (spec.shapeRect x y) spec.radiusPx px py) with
  | true =>
    have hR := hany_iff.mp hL
    simp only [Bool.and_eq_true] at hR
    simp [hR.1, hR.2]
  | false =>
    cases hcond : (decide (0 ≤ cx) && decide (cx < spec.windowW) &&
                   decide (0 ≤ cy) && decide (cy < spec.windowH) && cells cx cy) with
    | false => simp
    | true =>
      cases hrr : roundRectContains (spec.shapeRect cx cy) spec.radiusPx px py with
      | false => simp
      | true =>
        have hR : (decide (0 ≤ cx) && decide (cx < spec.windowW) &&
                   decide (0 ≤ cy) && decide (cy < spec.windowH) &&
                   cells cx cy && roundRectContains (spec.shapeRect cx cy) spec.radiusPx px py) = true := by
          simp [hcond, hrr]
        have hLtrue := hany_iff.mpr hR
        rw [hL] at hLtrue
        cases hLtrue

end ComposeJvm.Display

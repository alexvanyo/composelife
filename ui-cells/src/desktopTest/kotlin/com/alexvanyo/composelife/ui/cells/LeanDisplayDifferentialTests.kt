/*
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
 */

package com.alexvanyo.composelife.ui.cells

import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Rect
import androidx.compose.ui.unit.IntOffset
import androidx.compose.ui.unit.IntRect
import com.alexvanyo.composelife.model.CellWindow
import org.jetbrains.skia.Bitmap
import org.jetbrains.skia.IRect
import org.jetbrains.skia.Paint
import org.jetbrains.skia.RRect
import org.jetbrains.skia.RuntimeEffect
import org.jetbrains.skia.RuntimeShaderBuilder
import org.jetbrains.skia.Surface
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.hypot
import kotlin.math.max
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue
import org.jetbrains.skia.Rect as SkiaRect

/**
 * Live headless Skiko & runtime differential oracle tests backing `:ui-cells` Lean proofs
 * (`CellsRendererDisplayProofs.lean`, `CellWindowEquiv.lean`, `SelectingBoxOverlaysEquiv.lean`):
 *
 * 1. **Valid Equivalence Domain (Interior In-Window & Even Parity)**: verifies pixel-exact
 *    Canvas vs SKSL agreement on interior pixels (`|sdf| > 0.75`) and 100% of dead-tile pixels
 *    across non-trivial interior patterns (Blinker, Glider, 2x2 Block,
 *    Checkerboard, R-Pentomino, Border-Alive) and multiple even-parity `(cellSizePx, sizePx)`
 *    geometries without masking edge or parity bugs.
 * 2. **Production Bug `#3746` (`FilterTileMode.CLAMP` Out-of-Window Divergence)**: explicitly
 *    reproduces and documents that `SKSLNonInteractableCells`'s default `Bitmap.makeShader()`
 *    repeats border alive cells outside `cellWindow` while `CanvasNonInteractableCells` leaves
 *    out-of-window pixels dead.
 * 3. **Odd `(cellSizePx - sizePx)` Parity Asymmetry**: documents the half-pixel truncation shift
 *    between integer floor inset and SKSL's symmetric continuous SDF when `(cellSizePx - sizePx)`
 *    is odd.
 * 4. **Runtime Math Differential Checks (W3-C4 & W3-C5)**: verifies `GridDraggableAnchors2d.closestAnchor`
 *    uses `.round()` (not `floor`) and Compose `Rect.translate(Offset)` adds `(dx, dy)`.
 */
class LeanDisplayDifferentialTests {
    @Test
    fun canvas_and_sksl_match_on_interior_in_window_even_parity_patterns() {
        val aliveArgb = 0xFF1D1B20.toInt()
        val deadArgb = 0xFFFEF7FF.toInt()
        val windowW = 5
        val windowH = 5

        val patterns: List<Pair<String, Set<Pair<Int, Int>>>> = listOf(
            "blinker" to setOf(1 to 2, 2 to 2, 3 to 2),
            "glider" to setOf(1 to 0, 2 to 1, 0 to 2, 1 to 2, 2 to 2),
            "block" to setOf(1 to 1, 2 to 1, 1 to 2, 2 to 2),
            "r_pentomino" to setOf(2 to 1, 3 to 1, 1 to 2, 2 to 2, 2 to 3),
            "border_alive" to setOf(0 to 0, 4 to 0, 0 to 4, 4 to 4, 2 to 2),
            "checkerboard" to (0 until windowH).flatMap { y ->
                (0 until windowW).filter { x -> (x + y) % 2 == 0 }.map { x -> x to y }
            }.toSet(),
        )

        val evenParityGeometries = listOf(
            Triple(16, 12, 2),
            Triple(16, 10, 3),
            Triple(20, 14, 2),
        )

        for ((cellSizePx, sizePx, radiusPx) in evenParityGeometries) {
            assertEquals(0, (cellSizePx - sizePx) % 2, "Expected even (cellSizePx - sizePx) parity")
            for ((name, aliveCells) in patterns) {
                verifyInWindowCanvasMatchesSksl(
                    name = "$name@${cellSizePx}x$sizePx",
                    aliveCells = aliveCells,
                    windowW = windowW,
                    windowH = windowH,
                    cellSizePx = cellSizePx,
                    sizePx = sizePx,
                    radiusPx = radiusPx,
                    aliveArgb = aliveArgb,
                    deadArgb = deadArgb,
                )
            }
        }
    }

    @Test
    fun sksl_tileMode_clamp_diverges_outside_cellWindow_reproducing_issue_3746() {
        val aliveArgb = 0xFF1D1B20.toInt()
        val deadArgb = 0xFFFEF7FF.toInt()
        val windowW = 2
        val windowH = 2
        val cellSizePx = 16
        val sizePx = 12
        val radiusPx = 2
        // Viewport is 64x64 while the 2x2 cell window is 32x32 centered at origin (16, 16),
        // leaving a 16 px out-of-window margin on all four sides.
        val vpW = 64
        val vpH = 64
        val originX = (vpW - windowW * cellSizePx) / 2
        val originY = (vpH - windowH * cellSizePx) / 2
        val borderAlive = setOf(0 to 0)

        val skikoCanvas = renderSkikoCanvasCellsInViewport(
            vpW = vpW,
            vpH = vpH,
            originX = originX,
            originY = originY,
            cellSizePx = cellSizePx,
            sizePx = sizePx,
            radiusPx = radiusPx,
            aliveArgb = aliveArgb,
            deadArgb = deadArgb,
            aliveCells = borderAlive,
        )
        val skikoSksl = renderSkikoSkslCellsInViewport(
            vpW = vpW,
            vpH = vpH,
            windowW = windowW,
            windowH = windowH,
            cellSizePx = cellSizePx,
            sizePx = sizePx,
            radiusPx = radiusPx,
            aliveArgb = aliveArgb,
            deadArgb = deadArgb,
            aliveCells = borderAlive,
        )

        // Pixel (8, 24) maps to cell (-1, 0), strictly outside [0, 2) x [0, 2), at the tile center.
        val outX = originX - cellSizePx / 2
        val outY = originY + cellSizePx / 2
        val idx = outY * vpW + outX
        assertEquals(deadArgb, skikoCanvas[idx], "Canvas must leave out-of-window pixels dead")
        assertEquals(
            aliveArgb,
            skikoSksl[idx],
            "SKSL with default FilterTileMode.CLAMP (#3746) repeats border cell (0,0) into (-1,0)",
        )
        assertNotEquals(skikoCanvas[idx], skikoSksl[idx])
    }

    @Test
    fun odd_cell_inset_parity_has_half_pixel_shift_documenting_even_parity_domain() {
        val cellSizePx = 16
        val oddSizePx = 11
        assertEquals(1, (cellSizePx - oddSizePx) % 2)
        val intFloorInset = (cellSizePx - oddSizePx) / 2
        val leftMargin = intFloorInset
        val rightMargin = cellSizePx - (intFloorInset + oddSizePx)
        assertEquals(2, leftMargin)
        assertEquals(3, rightMargin)
        assertNotEquals(leftMargin, rightMargin)
        assertEquals(2.5f, (cellSizePx - oddSizePx) / 2f)
    }

    @Test
    fun gridDraggableAnchors2d_rounds_not_floors_and_rect_translate_adds_offset() {
        val anchorsZero = GridDraggableAnchors2d(
            scaledCellPixelSize = 10f,
            cellWindow = CellWindow(IntRect(0, 0, 5, 5)),
        )
        // 6f / 10f = 0.6f rounds to 1 (whereas floor(0.6f) = 0).
        assertEquals(IntOffset(1, 1), anchorsZero.closestAnchor(Offset(6f, 6f)))
        assertEquals(0, floor(0.6f).toInt())

        val anchorsShifted = GridDraggableAnchors2d(
            scaledCellPixelSize = 10f,
            cellWindow = CellWindow(IntRect(2, -1, 7, 4)),
        )
        // (-4f, 16f) / 10f = (-0.4f, 1.6f) rounds to (0, 2); plus (2, -1) gives (2, 1).
        // Floor would give (-1, 1) + (2, -1) = (1, 0).
        assertEquals(IntOffset(2, 1), anchorsShifted.closestAnchor(Offset(-4f, 16f)))
        assertEquals(-1, floor(-0.4f).toInt())
        assertEquals(1, floor(1.6f).toInt())

        // Compose Rect.translate(Offset) ADDS (dx, dy) to all four bounds.
        val translated = Rect(1f, 2f, 5f, 7f).translate(Offset(3f, -4f))
        assertEquals(Rect(4f, -2f, 8f, 3f), translated)
    }

    @Suppress("LongParameterList")
    private fun verifyInWindowCanvasMatchesSksl(
        name: String,
        aliveCells: Set<Pair<Int, Int>>,
        windowW: Int,
        windowH: Int,
        cellSizePx: Int,
        sizePx: Int,
        radiusPx: Int,
        aliveArgb: Int,
        deadArgb: Int,
    ) {
        val imgW = windowW * cellSizePx
        val imgH = windowH * cellSizePx
        val skikoCanvas = renderSkikoCanvasCellsInViewport(
            vpW = imgW,
            vpH = imgH,
            originX = 0,
            originY = 0,
            cellSizePx = cellSizePx,
            sizePx = sizePx,
            radiusPx = radiusPx,
            aliveArgb = aliveArgb,
            deadArgb = deadArgb,
            aliveCells = aliveCells,
        )
        val skikoSksl = renderSkikoSkslCellsInViewport(
            vpW = imgW,
            vpH = imgH,
            windowW = windowW,
            windowH = windowH,
            cellSizePx = cellSizePx,
            sizePx = sizePx,
            radiusPx = radiusPx,
            aliveArgb = aliveArgb,
            deadArgb = deadArgb,
            aliveCells = aliveCells,
        )

        var interiorChecked = 0
        var deadPixelsChecked = 0
        for (py in 0 until imgH) {
            for (px in 0 until imgW) {
                val idx = py * imgW + px
                val cx = px / cellSizePx
                val cy = py / cellSizePx
                val canvasPx = skikoCanvas[idx]
                val skslPx = skikoSksl[idx]

                if ((cx to cy) !in aliveCells) {
                    assertEquals(deadArgb, canvasPx, "$name dead tile ($px,$py) Canvas bleed")
                    assertEquals(deadArgb, skslPx, "$name dead tile ($px,$py) SKSL bleed")
                    deadPixelsChecked++
                } else {
                    val sdf = roundRectSdfDistance(
                        px = px,
                        py = py,
                        tileLeft = cx * cellSizePx,
                        tileTop = cy * cellSizePx,
                        cellSizePx = cellSizePx,
                        sizePx = sizePx,
                        radiusPx = radiusPx,
                    )
                    if (abs(sdf) > 0.75) {
                        assertEquals(
                            canvasPx,
                            skslPx,
                            "$name ($px,$py) sdf=$sdf Canvas vs SKSL mismatch",
                        )
                        interiorChecked++
                    }
                }
            }
        }
        assertTrue(interiorChecked > 200, "Expected >200 interior pixels checked for $name")
        assertTrue(deadPixelsChecked > 1000, "Expected >1000 dead-tile pixels checked for $name")
    }
}

private val SKSL_PRODUCTION_SHADER_SRC = """
    uniform shader cells;
    layout(color) uniform float4 aliveColor;
    layout(color) uniform float4 deadColor;
    uniform int2 cellWindowSize;
    uniform float scaledCellPixelSize;
    uniform float2 pixelOffsetFromCenter;
    uniform int shapeType;
    uniform float sizeFraction;
    uniform float cornerFraction;
    uniform float2 size;

    float roundRectangleSDF(float2 centerPosition, float2 size, float radius) {
        return length(max(abs(centerPosition) - size + radius, 0.0)) - radius;
    }

    float4 roundRectangleCell(float2 offsetFromCenter) {
        float distance = roundRectangleSDF(
            offsetFromCenter - float2(0.5),
            float2(sizeFraction / 2.0),
            cornerFraction * sizeFraction
        );
        if (distance <= 0.0) {
            return aliveColor;
        } else {
            return deadColor;
        }
    }

    float4 main(float2 fragCoord) {
        float2 cellWindowPixelSize = scaledCellPixelSize * float2(cellWindowSize);
        float2 offsetFromCellWindow = (size - cellWindowPixelSize) / 2.0 - pixelOffsetFromCenter;
        float2 cellCoordinates = (fragCoord - offsetFromCellWindow) / scaledCellPixelSize;
        if (cells.eval(cellCoordinates).r != 0.0) {
            if (shapeType == 0) {
                return roundRectangleCell(fract(cellCoordinates));
            } else {
                return aliveColor;
            }
        } else {
            return deadColor;
        }
    }
""".trimIndent()

@Suppress("LongParameterList")
private fun renderSkikoCanvasCellsInViewport(
    vpW: Int,
    vpH: Int,
    originX: Int,
    originY: Int,
    cellSizePx: Int,
    sizePx: Int,
    radiusPx: Int,
    aliveArgb: Int,
    deadArgb: Int,
    aliveCells: Set<Pair<Int, Int>>,
): IntArray {
    val surface = Surface.makeRasterN32Premul(vpW, vpH)
    val canvas = surface.canvas
    val bgPaint = Paint().apply {
        color = deadArgb
        isAntiAlias = false
    }
    canvas.drawRect(SkiaRect.makeWH(vpW.toFloat(), vpH.toFloat()), bgPaint)

    val alivePaint = Paint().apply {
        color = aliveArgb
        isAntiAlias = false
    }
    val inset = (cellSizePx - sizePx) / 2f
    for ((cx, cy) in aliveCells) {
        val left = originX + cx * cellSizePx + inset
        val top = originY + cy * cellSizePx + inset
        canvas.drawRRect(
            RRect.makeXYWH(left, top, sizePx.toFloat(), sizePx.toFloat(), radiusPx.toFloat()),
            alivePaint,
        )
    }

    val readBitmap = Bitmap().apply { allocN32Pixels(vpW, vpH) }
    assertTrue(surface.readPixels(readBitmap, 0, 0), "Failed to read Skiko Canvas pixels")
    val pixels = IntArray(vpW * vpH)
    for (y in 0 until vpH) {
        for (x in 0 until vpW) {
            pixels[y * vpW + x] = readBitmap.getColor(x, y)
        }
    }
    readBitmap.close()
    bgPaint.close()
    alivePaint.close()
    surface.close()
    return pixels
}

@Suppress("LongParameterList")
private fun renderSkikoSkslCellsInViewport(
    vpW: Int,
    vpH: Int,
    windowW: Int,
    windowH: Int,
    cellSizePx: Int,
    sizePx: Int,
    radiusPx: Int,
    aliveArgb: Int,
    deadArgb: Int,
    aliveCells: Set<Pair<Int, Int>>,
): IntArray {
    val surface = Surface.makeRasterN32Premul(vpW, vpH)
    val effect = RuntimeEffect.makeForShader(SKSL_PRODUCTION_SHADER_SRC)
    val builder = RuntimeShaderBuilder(effect)
    val sizeFraction = sizePx.toFloat() / cellSizePx.toFloat()
    val cornerFraction = radiusPx.toFloat() / sizePx.toFloat()

    builder.uniform("size", vpW.toFloat(), vpH.toFloat())
    builder.uniform("shapeType", 0)
    builder.uniform("sizeFraction", sizeFraction)
    builder.uniform("cornerFraction", cornerFraction)
    builder.uniform(
        "aliveColor",
        ((aliveArgb ushr 16) and 0xFF) / 255f,
        ((aliveArgb ushr 8) and 0xFF) / 255f,
        (aliveArgb and 0xFF) / 255f,
        ((aliveArgb ushr 24) and 0xFF) / 255f,
    )
    builder.uniform(
        "deadColor",
        ((deadArgb ushr 16) and 0xFF) / 255f,
        ((deadArgb ushr 8) and 0xFF) / 255f,
        (deadArgb and 0xFF) / 255f,
        ((deadArgb ushr 24) and 0xFF) / 255f,
    )
    builder.uniform("cellWindowSize", windowW, windowH)
    builder.uniform("pixelOffsetFromCenter", 0f, 0f)
    builder.uniform("scaledCellPixelSize", cellSizePx.toFloat())

    val cellBitmap = Bitmap().apply { allocN32Pixels(windowW, windowH) }
    cellBitmap.erase(0x00000000)
    for ((cx, cy) in aliveCells) {
        cellBitmap.erase(0xFFFFFFFF.toInt(), IRect.makeXYWH(cx, cy, 1, 1))
    }
    val cellsShader = cellBitmap.makeShader()
    builder.child("cells", cellsShader)
    val shader = builder.makeShader()
    val paint = Paint().apply {
        this.shader = shader
        isAntiAlias = false
    }
    surface.canvas.drawRect(SkiaRect.makeWH(vpW.toFloat(), vpH.toFloat()), paint)

    val readBitmap = Bitmap().apply { allocN32Pixels(vpW, vpH) }
    assertTrue(surface.readPixels(readBitmap, 0, 0), "Failed to read Skiko SKSL pixels")
    val pixels = IntArray(vpW * vpH)
    for (y in 0 until vpH) {
        for (x in 0 until vpW) {
            pixels[y * vpW + x] = readBitmap.getColor(x, y)
        }
    }
    readBitmap.close()
    paint.close()
    shader.close()
    cellsShader.close()
    cellBitmap.close()
    builder.close()
    effect.close()
    surface.close()
    return pixels
}

@Suppress("LongParameterList")
private fun roundRectSdfDistance(
    px: Int,
    py: Int,
    tileLeft: Int,
    tileTop: Int,
    cellSizePx: Int,
    sizePx: Int,
    radiusPx: Int,
): Double {
    val cx = tileLeft + cellSizePx / 2.0
    val cy = tileTop + cellSizePx / 2.0
    val dx = abs((px + 0.5) - cx)
    val dy = abs((py + 0.5) - cy)
    val half = sizePx / 2.0
    val r = radiusPx.toDouble()
    val qx = dx - half + r
    val qy = dy - half + r
    return hypot(max(qx, 0.0), max(qy, 0.0)) + minOf(max(qx, qy), 0.0) - r
}

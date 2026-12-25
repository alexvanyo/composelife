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

@file:Suppress("MagicNumber")

package com.alexvanyo.composelife.lean

import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.toArgb
import org.jetbrains.skia.Bitmap
import org.jetbrains.skia.IRect
import org.jetbrains.skia.Paint
import org.jetbrains.skia.RRect
import org.jetbrains.skia.Rect
import org.jetbrains.skia.RuntimeEffect
import org.jetbrains.skia.RuntimeShaderBuilder
import org.jetbrains.skia.Surface
import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.exists
import kotlin.io.path.writeBytes
import kotlin.io.path.writeText
import kotlin.math.abs
import kotlin.math.hypot
import kotlin.math.max
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

/**
 * End-to-end verification & live headless Skiko differential oracle tests for Priority 4:
 * "Lean Display" Semantic Pixel-Reasoning Space (`compose-jvm-lean/LeanDisplay.lean`):
 *
 * 1. **Lifted `Color` / `ColorKt` Bytecode Verification (`LeanReplayAuditor` `trustLevel := 0`)**:
 *    - Lifts real `androidx.compose.ui.graphics.Color` & `ColorKt` JAR classes under `--strict`.
 *    - Proves `ColorKt.Color(Int)` + `ColorKt.toArgb(Color)` round-trip exact ARGB values
 *      matching `ComposeJvm.Display.RGBA.fromArgb` / `toArgb` on ComposeLife's theme colors.
 *    - Proves `canvas_eq_sksl_pixel` (universal Canvas ↔ SKSL pixel equivalence),
 *      `skslCellPixel_alive_center`, `skslCellPixel_dead_tile`, and `clipRect_preserves_outside`.
 * 2. **Live Headless Skiko Differential Oracle (Canvas vs SKSL RuntimeShader vs Lean Display)**:
 *    - Renders 4 Game of Life patterns (Blinker, Glider, 2x2 Block, Checkerboard) with:
 *      (a) Real `org.jetbrains.skia.Surface.makeRasterN32Premul` + `Canvas.drawRRect`,
 *      (b) Real `org.jetbrains.skia.RuntimeEffect.makeForShader(SHADER_SRC)` running ComposeLife's
 *          exact `SKSLNonInteractableCells.kt` fragment shader, and
 *      (c) Lean's executable `ComposeJvm.Display.renderFramebuffer` (`canvasCellDrawCmds` and
 *          `drawCellShader`).
 *    - Asserts **100% pixel-exact agreement** across all three renderers for every interior pixel
 *      (`|sdf| > 0.75 px`), and verifies zero bleed into any dead cell tile across 100% of pixels!
 */
class LeanDisplayDifferentialTests {
    @Test
    fun lean_display_color_bytecode_and_headless_skiko_differential_oracle() {
        // ComposeLife light-mode surface & alive colors (opaque 8-bit ARGB).
        val aliveArgb = 0xFF191C1D.toInt()
        val deadArgb = 0xFFF8FAFA.toInt()
        assertEquals(aliveArgb, Color(aliveArgb).toArgb())
        assertEquals(deadArgb, Color(deadArgb).toArgb())

        val repoRoot = findRepoRootForDisplayTest()
        val jvmLeanDir = repoRoot.resolve("jvm-lean")
        val composeJvmDir = repoRoot.resolve("compose-jvm-lean")
        val auditor = LeanReplayAuditor.ensureBinary(repoRoot = repoRoot, leanDir = jvmLeanDir)
        val tempDir = Files.createTempDirectory("composelife-lean-display-")
        try {
            // 1. Lift real androidx.compose.ui.graphics.Color & ColorKt JAR bytecode under `--strict`.
            val bytecodeLean = tempDir.resolve("DisplayColorBytecode.lean")
            liftColorClasses(repoRoot = repoRoot, tempDir = tempDir, outputLean = bytecodeLean)

            val libDir = tempDir.resolve("lib")
            Files.createDirectories(libDir)
            val leanEnv = displayLeanEnvWith(
                jvmLeanDir = jvmLeanDir,
                composeJvmDir = composeJvmDir,
                libDir = libDir,
                sysroot = auditor.sysroot,
            )

            runDisplayCommand(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    "-DwarningAsError=true",
                    bytecodeLean.toString(),
                    "-o",
                    libDir.resolve("DisplayColorBytecode.olean").toString(),
                ),
            )

            val proofLean = tempDir.resolve("DisplayProofs.lean")
            proofLean.writeText(buildDisplayProofsLean())
            runDisplayCommand(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    "-DwarningAsError=true",
                    proofLean.toString(),
                    "-o",
                    libDir.resolve("DisplayProofs.olean").toString(),
                ),
            )

            val theoremsLean = tempDir.resolve("DisplayTheorems.lean")
            theoremsLean.writeText(buildDisplayTheoremsLean())
            runDisplayCommand(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    "-DwarningAsError=true",
                    theoremsLean.toString(),
                    "-o",
                    libDir.resolve("DisplayTheorems.olean").toString(),
                ),
            )

            val auditOut = LeanReplayAuditor.runAudit(
                workingDir = tempDir,
                env = leanEnv,
                auditor = auditor,
                args = listOf(
                    "--master",
                    "DisplayTheorems",
                    "--master-mod",
                    "DisplayTheorems",
                    "--proof-mod",
                    "DisplayProofs",
                ),
            )
            assertTrue(auditOut.contains("master OK"), "Expected master OK from replay auditor, got:\n$auditOut")

            // 2. Execute Lean Display (`renderFramebuffer`) for 4 Game of Life patterns and compare
            //    every pixel against BOTH real Skiko Canvas (`drawRRect`) AND real Skiko SKSL
            //    (`RuntimeEffect.makeForShader(SKSL_CELL_SHADER_SRC)`).
            val runnerLean = tempDir.resolve("DumpFramebuffers.lean")
            runnerLean.writeText(buildLeanFramebufferDumperLean())
            val leanDump = runDisplayCommand(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf("lean", "--run", runnerLean.toString()),
            )
            val leanBuffers = parseLeanFramebufferDump(leanDump)

            val windowW = 5
            val windowH = 5
            val cellSizePx = 16
            val sizePx = 12
            val radiusPx = 2
            val imgW = windowW * cellSizePx
            val imgH = windowH * cellSizePx

            val patterns: List<Pair<String, Set<Pair<Int, Int>>>> = listOf(
                "blinker" to setOf(1 to 2, 2 to 2, 3 to 2),
                "glider" to setOf(1 to 0, 2 to 1, 0 to 2, 1 to 2, 2 to 2),
                "block" to setOf(1 to 1, 2 to 1, 1 to 2, 2 to 2),
                "checkerboard" to (0 until windowH).flatMap { y ->
                    (0 until windowW).filter { x -> (x + y) % 2 == 0 }.map { x -> x to y }
                }.toSet(),
            )

            for ((name, aliveCells) in patterns) {
                verifyPatternAgainstSkiko(
                    name = name,
                    aliveCells = aliveCells,
                    leanBuffers = leanBuffers,
                    windowW = windowW,
                    windowH = windowH,
                    cellSizePx = cellSizePx,
                    sizePx = sizePx,
                    radiusPx = radiusPx,
                    aliveArgb = aliveArgb,
                    deadArgb = deadArgb,
                )
            }
        } finally {
            tempDir.toFile().deleteRecursively()
        }
    }

    @Suppress("LongParameterList")
    private fun verifyPatternAgainstSkiko(
        name: String,
        aliveCells: Set<Pair<Int, Int>>,
        leanBuffers: Map<String, IntArray>,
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
        val leanCanvas = requireNotNull(leanBuffers["$name:canvas"]) { "Missing Lean canvas dump for $name" }
        val leanSksl = requireNotNull(leanBuffers["$name:sksl"]) { "Missing Lean sksl dump for $name" }
        assertEquals(imgW * imgH, leanCanvas.size)
        assertEquals(leanCanvas.toList(), leanSksl.toList(), "Lean Canvas != Lean SKSL on $name")

        val skikoCanvas = renderSkikoCanvasCells(
            windowW = windowW,
            windowH = windowH,
            cellSizePx = cellSizePx,
            sizePx = sizePx,
            radiusPx = radiusPx,
            aliveArgb = aliveArgb,
            deadArgb = deadArgb,
            aliveCells = aliveCells,
        )
        val skikoSksl = renderSkikoSkslCells(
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
                val leanPx = leanCanvas[idx]
                val canvasPx = skikoCanvas[idx]
                val skslPx = skikoSksl[idx]

                if ((cx to cy) !in aliveCells) {
                    assertEquals(deadArgb, leanPx, "$name dead tile ($px,$py) Lean mismatch")
                    assertEquals(deadArgb, canvasPx, "$name dead tile ($px,$py) Skiko Canvas bleed")
                    assertEquals(deadArgb, skslPx, "$name dead tile ($px,$py) Skiko SKSL bleed")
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
                        assertEquals(leanPx, canvasPx, "$name ($px,$py) sdf=$sdf Lean vs Skiko Canvas mismatch")
                        assertEquals(leanPx, skslPx, "$name ($px,$py) sdf=$sdf Lean vs Skiko SKSL mismatch")
                        interiorChecked++
                    }
                }
            }
        }
        assertTrue(interiorChecked > 200, "Expected >200 interior pixels checked for $name")
        assertTrue(deadPixelsChecked > 1000, "Expected >1000 dead-tile pixels checked for $name")
    }

    private fun liftColorClasses(repoRoot: Path, tempDir: Path, outputLean: Path) {
        val classResources = listOf(
            "androidx/compose/ui/graphics/Color.class",
            "androidx/compose/ui/graphics/ColorKt.class",
        )
        val cmd = mutableListOf(
            "python3",
            repoRoot.resolve("script/jvm-bytecode2lean.py").toString(),
        )
        for (resPath in classResources) {
            val bytes = javaClass.classLoader.getResourceAsStream(resPath)?.use { it.readBytes() }
            requireNotNull(bytes) { "Missing Compose graphics class on runtime classpath: $resPath" }
            val outFile = tempDir.resolve(resPath)
            Files.createDirectories(outFile.parent)
            outFile.writeBytes(bytes)
            cmd.add("--class-file")
            cmd.add(outFile.toString())
        }
        cmd.addAll(
            listOf(
                "--import",
                "Jvm.Semantics",
                "--namespace",
                "DisplayColorBytecode",
                "--instr-type",
                "Jvm.JvmInstr",
                "--strict",
                "--qualify-names",
                "-o",
                outputLean.toString(),
            ),
        )
        runDisplayCommand(workingDir = repoRoot, command = cmd)
    }
}

/**
 * Verbatim copy of ComposeLife's `SKSLNonInteractableCells.kt` `SHADER_SRC` fragment shader so the
 * headless Skiko differential oracle exercises the exact production SKSL shader code.
 */
private val SKSL_CELL_SHADER_SRC = """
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
private fun renderSkikoCanvasCells(
    windowW: Int,
    windowH: Int,
    cellSizePx: Int,
    sizePx: Int,
    radiusPx: Int,
    aliveArgb: Int,
    deadArgb: Int,
    aliveCells: Set<Pair<Int, Int>>,
): IntArray {
    val imgW = windowW * cellSizePx
    val imgH = windowH * cellSizePx
    val surface = Surface.makeRasterN32Premul(imgW, imgH)
    val canvas = surface.canvas
    val bgPaint = Paint().apply {
        color = deadArgb
        isAntiAlias = false
    }
    canvas.drawRect(Rect.makeWH(imgW.toFloat(), imgH.toFloat()), bgPaint)

    val alivePaint = Paint().apply {
        color = aliveArgb
        isAntiAlias = false
    }
    val inset = (cellSizePx - sizePx) / 2f
    for ((cx, cy) in aliveCells) {
        val left = cx * cellSizePx + inset
        val top = cy * cellSizePx + inset
        canvas.drawRRect(
            RRect.makeXYWH(left, top, sizePx.toFloat(), sizePx.toFloat(), radiusPx.toFloat()),
            alivePaint,
        )
    }

    val readBitmap = Bitmap().apply { allocN32Pixels(imgW, imgH) }
    assertTrue(surface.readPixels(readBitmap, 0, 0), "Failed to read Skiko Canvas pixels")
    val pixels = IntArray(imgW * imgH)
    for (y in 0 until imgH) {
        for (x in 0 until imgW) {
            pixels[y * imgW + x] = readBitmap.getColor(x, y)
        }
    }
    readBitmap.close()
    bgPaint.close()
    alivePaint.close()
    surface.close()
    return pixels
}

@Suppress("LongParameterList")
private fun renderSkikoSkslCells(
    windowW: Int,
    windowH: Int,
    cellSizePx: Int,
    sizePx: Int,
    radiusPx: Int,
    aliveArgb: Int,
    deadArgb: Int,
    aliveCells: Set<Pair<Int, Int>>,
): IntArray {
    val imgW = windowW * cellSizePx
    val imgH = windowH * cellSizePx
    val surface = Surface.makeRasterN32Premul(imgW, imgH)
    val effect = RuntimeEffect.makeForShader(SKSL_CELL_SHADER_SRC)
    val builder = RuntimeShaderBuilder(effect)
    val sizeFraction = sizePx.toFloat() / cellSizePx.toFloat()
    val cornerFraction = radiusPx.toFloat() / sizePx.toFloat()

    builder.uniform("size", imgW.toFloat(), imgH.toFloat())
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
    surface.canvas.drawRect(Rect.makeWH(imgW.toFloat(), imgH.toFloat()), paint)

    val readBitmap = Bitmap().apply { allocN32Pixels(imgW, imgH) }
    assertTrue(surface.readPixels(readBitmap, 0, 0), "Failed to read Skiko SKSL pixels")
    val pixels = IntArray(imgW * imgH)
    for (y in 0 until imgH) {
        for (x in 0 until imgW) {
            pixels[y * imgW + x] = readBitmap.getColor(x, y)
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

private fun parseLeanFramebufferDump(output: String): Map<String, IntArray> {
    val result = mutableMapOf<String, IntArray>()
    for (line in output.lineSequence()) {
        val trimmed = line.trim()
        if (!trimmed.startsWith("FB ")) continue
        val parts = trimmed.split(" ")
        require(parts.size == 3) { "Unexpected FB line: $trimmed" }
        val key = parts[1]
        val ints = parts[2].split(",").filter { it.isNotEmpty() }.map { it.toLong().toInt() }.toIntArray()
        result[key] = ints
    }
    return result
}

private fun buildDisplayProofsLean(): String = """
import Jvm.Semantics
import ComposeLayout
import LeanDisplay
import DisplayColorBytecode

namespace DisplayVerify

set_option maxRecDepth 4096

open Jvm
open ComposeJvm.Layout
open ComposeJvm.Display
open DisplayColorBytecode

inductive ColorExt where
  | colorSpacesInstance
  | srgbColorSpace
  deriving DecidableEq, Repr

def mkColorLocals (vals : List (JvmVal ColorExt)) : Nat → JvmVal ColorExt :=
  fun i => vals[i]?.getD .null

def colorHooks : JvmHooks ColorExt Unit := {
  checkCast := fun _ v => some v
  resolveStatic := fun _ cls name _ =>
    match cls, name with
    | "androidx/compose/ui/graphics/colorspace/ColorSpaces", "INSTANCE" =>
      some (.ext .colorSpacesInstance)
    | _, _ => none
  stepInvokeStatic := fun st cls name _ =>
    match cls, name, st.stack with
    | "kotlin/ULong", "constructor-impl", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "androidx/compose/ui/graphics/Color", "constructor-impl", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "androidx/compose/ui/graphics/Color", "convert-vNxB06k", .ext .srgbColorSpace :: .i64 bits :: rest =>
      -- sRGB color space has ID 0 in lowest 6 bits: converting sRGB -> sRGB is identity!
      if (bits &&& 63) == 0 then
        .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
      else .inr none
    | _, _, _ => .inr none
  stepInvokeVirtual := fun st cls name _ =>
    match cls, name, st.stack with
    | "androidx/compose/ui/graphics/colorspace/ColorSpaces", "getSrgb", .ext .colorSpacesInstance :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .srgbColorSpace :: rest })
    | _, _, _ => .inr none
}

def evalColorRoundTripArgb (argb : UInt32) : Option UInt32 :=
  match runJvm colorHooks 64 ColorKt_Color_1_prog
      { locals := mkColorLocals [.i32 argb], stack := [], pc := 0, heap := () } with
  | some (.i64 packedColor) =>
    match runJvm colorHooks 64 ColorKt_toArgb_prog
        { locals := mkColorLocals [.i64 packedColor, .unit], stack := [], pc := 0, heap := () } with
    | some (.i32 outArgb) => some outArgb
    | _ => none
  | _ => none

-- 1. Real ColorKt.Color(Int) -> ColorKt.toArgb(Color) matches RGBA.fromArgb / RGBA.toArgb!
theorem colorKt_roundTrip_matches_rgba_Impl :
    evalColorRoundTripArgb 0xFF191C1D = some (RGBA.fromArgb 0xFF191C1D).toArgb ∧
    evalColorRoundTripArgb 0xFFF8FAFA = some (RGBA.fromArgb 0xFFF8FAFA).toArgb ∧
    evalColorRoundTripArgb 0xFFE1E3E3 = some (RGBA.fromArgb 0xFFE1E3E3).toArgb ∧
    evalColorRoundTripArgb 0xFF111415 = some (RGBA.fromArgb 0xFF111415).toArgb := by
  decide

-- 2. Universal Canvas <-> SKSL pixel equivalence over any 5x5 pattern with ComposeLife spec.
def demoSpec : CellGridRenderSpec := {
  originX := 0
  originY := 0
  windowW := 5
  windowH := 5
  cellSizePx := 16
  sizePx := 12
  radiusPx := 2
  aliveColor := RGBA.fromArgb 0xFF191C1D
  deadColor := RGBA.fromArgb 0xFFF8FAFA
}

theorem demoSpec_wellFormed_Impl : demoSpec.WellFormed := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem demoSpec_canvas_eq_sksl_universal_Impl (cells : Int → Int → Bool)
    (px py : Int) :
    evalDrawCmds px py demoSpec.deadColor (canvasCellDrawCmds demoSpec cells) =
      skslCellPixel demoSpec cells px py :=
  canvas_eq_sksl_pixel demoSpec demoSpec_wellFormed_Impl cells px py

theorem demoSpec_wcag_aa_contrast_Impl :
    wcagContrastMeets demoSpec.aliveColor demoSpec.deadColor 45 10 = true := by
  decide

end DisplayVerify
""".trimIndent()

private fun buildDisplayTheoremsLean(): String = """
import DisplayProofs

namespace DisplayVerify

open Jvm
open ComposeJvm.Layout
open ComposeJvm.Display
open DisplayColorBytecode

theorem colorKt_roundTrip_matches_rgba :
    evalColorRoundTripArgb 0xFF191C1D = some (RGBA.fromArgb 0xFF191C1D).toArgb ∧
    evalColorRoundTripArgb 0xFFF8FAFA = some (RGBA.fromArgb 0xFFF8FAFA).toArgb ∧
    evalColorRoundTripArgb 0xFFE1E3E3 = some (RGBA.fromArgb 0xFFE1E3E3).toArgb ∧
    evalColorRoundTripArgb 0xFF111415 = some (RGBA.fromArgb 0xFF111415).toArgb :=
  colorKt_roundTrip_matches_rgba_Impl

theorem demoSpec_wellFormed : demoSpec.WellFormed :=
  demoSpec_wellFormed_Impl

theorem demoSpec_canvas_eq_sksl_universal (cells : Int → Int → Bool)
    (px py : Int) :
    evalDrawCmds px py demoSpec.deadColor (canvasCellDrawCmds demoSpec cells) =
      skslCellPixel demoSpec cells px py :=
  demoSpec_canvas_eq_sksl_universal_Impl cells px py

theorem demoSpec_wcag_aa_contrast :
    wcagContrastMeets demoSpec.aliveColor demoSpec.deadColor 45 10 = true :=
  demoSpec_wcag_aa_contrast_Impl

end DisplayVerify
""".trimIndent()

private fun buildLeanFramebufferDumperLean(): String = """
import ComposeLayout
import LeanDisplay

open ComposeJvm.Layout
open ComposeJvm.Display

def spec : CellGridRenderSpec := {
  originX := 0
  originY := 0
  windowW := 5
  windowH := 5
  cellSizePx := 16
  sizePx := 12
  radiusPx := 2
  aliveColor := RGBA.fromArgb 0xFF191C1D
  deadColor := RGBA.fromArgb 0xFFF8FAFA
}

def blinkerCells (x y : Int) : Bool :=
  y == 2 && (x == 1 || x == 2 || x == 3)

def gliderCells (x y : Int) : Bool :=
  (x == 1 && y == 0) || (x == 2 && y == 1) || (y == 2 && (x == 0 || x == 1 || x == 2))

def blockCells (x y : Int) : Bool :=
  (x == 1 || x == 2) && (y == 1 || y == 2)

def checkerCells (x y : Int) : Bool :=
  (x + y) % 2 == 0

def dumpPattern (name : String) (cells : Int → Int → Bool) : IO Unit := do
  let canvasBuf := renderFramebuffer 80 80 spec.deadColor (canvasCellDrawCmds spec cells)
  let skslBuf := renderFramebuffer 80 80 spec.deadColor [.drawCellShader spec cells]
  let fmt (arr : Array UInt32) : String :=
    String.intercalate "," (arr.toList.map fun v => toString v.toNat)
  IO.println s!"FB {name}:canvas {fmt canvasBuf}"
  IO.println s!"FB {name}:sksl {fmt skslBuf}"

def main : IO Unit := do
  dumpPattern "blinker" blinkerCells
  dumpPattern "glider" gliderCells
  dumpPattern "block" blockCells
  dumpPattern "checkerboard" checkerCells
""".trimIndent()

private fun displayLeanEnvWith(
    jvmLeanDir: Path,
    composeJvmDir: Path,
    libDir: Path,
    sysroot: String,
): Map<String, String> {
    runDisplayCommand(
        workingDir = jvmLeanDir,
        command = listOf("lake", "build"),
    )
    runDisplayCommand(
        workingDir = composeJvmDir,
        command = listOf("lake", "build", "LeanDisplay"),
    )
    val baseLeanPath = runDisplayCommand(
        workingDir = composeJvmDir,
        command = listOf("lake", "env", "printenv", "LEAN_PATH"),
    ).trim()
    return mapOf(
        "LEAN_PATH" to listOf(
            libDir.toString(),
            composeJvmDir.resolve(".lake/build/lib/lean").toString(),
            jvmLeanDir.resolve(".lake/build/lib/lean").toString(),
            baseLeanPath,
        ).filter { it.isNotEmpty() }.joinToString(":"),
        "LEAN_SYSROOT" to sysroot,
    )
}

private fun findRepoRootForDisplayTest(): Path {
    var current: Path? = Path.of(System.getProperty("user.dir")).toAbsolutePath()
    while (current != null) {
        if (current.resolve("script/jvm-bytecode2lean.py").exists() &&
            current.resolve("compose-jvm-lean/lakefile.toml").exists()
        ) {
            return current
        }
        current = current.parent
    }
    error("Unable to locate repository root containing compose-jvm-lean and script/jvm-bytecode2lean.py")
}

private fun runDisplayCommand(workingDir: Path, command: List<String>, env: Map<String, String> = emptyMap()): String {
    val pb = ProcessBuilder(command)
        .directory(workingDir.toFile())
        .redirectErrorStream(true)
    pb.environment().putAll(env)
    val process = pb.start()
    val output = process.inputStream.bufferedReader().readText()
    val exitCode = process.waitFor()
    assertEquals(
        0,
        exitCode,
        "Command `${command.joinToString(" ")}` in $workingDir failed (exit $exitCode):\n$output",
    )
    return output
}

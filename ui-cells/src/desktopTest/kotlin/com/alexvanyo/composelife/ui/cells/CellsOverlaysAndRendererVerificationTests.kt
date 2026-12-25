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

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `@Composable SelectingBox` and `PlatformNonInteractableCells`
 * by lifting their live compiled `.class` bytecode into Lean 4.
 */
class CellsOverlaysAndRendererVerificationTests {
    @Test
    fun selectingBox_ui_draw_and_recompose_bytecode_equiv() {
        selBoxSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_selectingBox_draw_equiv",
            leanBody = """
|theorem real_selectingBox_draw_equiv
|    (useDefaultColor : Bool) (color : UInt64) (changed defMask : UInt32) :
|    let selDefMask : UInt32 := if useDefaultColor then 2 else 0
|    let expectedColor : UInt64 := if useDefaultColor then 0xFF625B7100000000 else color
|    (∃ endSt,
|      Jvm.runJvmRes cellsOverlayBaseHooks 220
|        UiCells.RealJvmBytecode.SelectingBoxKt_SelectingBox_prog
|        (initComposeState
|          [(0, .ext (.modifier [])), (1, .i64 color),
|           (3, .ext .composer), (4, .i32 0), (5, .i32 selDefMask)]) =
|        some (.unit, endSt) ∧
|      endSt.heap.updateScopeLambda.isSome = true ∧
|      hasCapturedLambda endSt.heap selBoxLam00Sig [.i64 expectedColor] = true) ∧
|    (∃ endSt,
|      Jvm.runJvmRes cellsOverlayBaseHooks 80
|        UiCells.RealJvmBytecode.SelectingBoxKt_SelectingBox_iJQMabo_lambda_0_0_prog
|        (initComposeState [(0, .i64 color), (2, .ext .drawScope)]) =
|        some (.ext .unitObj, endSt) ∧
|      endSt.heap.user.rectColor = some color ∧
|      endSt.heap.user.rectAlpha = some (Float32.ofBits 1045220557) ∧
|      endSt.heap.user.dashedColor = some color ∧
|      endSt.heap.user.dashedStrokeWidth = some (Jvm.i32ToFloat32 2) ∧
|      endSt.heap.user.dashedIntervals = some [Jvm.i32ToFloat32 24, Jvm.i32ToFloat32 24] ∧
|      endSt.heap.user.dashedPhase = some (Jvm.i32ToFloat32 12)) ∧
|    (∃ endSt,
|      Jvm.runJvmRes cellsOverlayBaseHooks 30
|        UiCells.RealJvmBytecode.SelectingBoxKt_SelectingBox_iJQMabo_lambda_1_prog
|        (initComposeState
|          [(0, .ext (.modifier [])), (1, .i64 color), (3, .i32 changed), (4, .i32 defMask),
|           (5, .ext .composer)]) =
|        some (.ext .unitObj, endSt) ∧
|      endSt.heap.recomposeCalls = 1 ∧
|      endSt.heap.recomposeArgs =
|        [[.ext (.modifier []), .i64 color, .ext .composer,
|          .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) := by
|  have h0 : UiCells.RealJvmBytecode.SelectingBoxKt_SelectingBox_prog =
|      UiCells.KotlinJvmBytecode.SelectingBoxKt_SelectingBox_prog := rfl
|  have h1 : UiCells.RealJvmBytecode.SelectingBoxKt_SelectingBox_iJQMabo_lambda_0_0_prog =
|      UiCells.KotlinJvmBytecode.SelectingBoxKt_SelectingBox_iJQMabo_lambda_0_0_prog := rfl
|  have h2 : UiCells.RealJvmBytecode.SelectingBoxKt_SelectingBox_iJQMabo_lambda_1_prog =
|      UiCells.KotlinJvmBytecode.SelectingBoxKt_SelectingBox_iJQMabo_lambda_1_prog := rfl
|  rw [h0, h1, h2]
|  have ⟨st0, hr0, _, hu0, hc0⟩ := selectingBox_ui_tree_equiv useDefaultColor color
|  have ⟨hdraw, hrec⟩ := selectingBox_draw_and_recompose_equiv color changed defMask
|  exact ⟨⟨st0, hr0, hu0, hc0⟩, hdraw, hrec⟩
            """.trimMargin(),
        )
    }

    @Test
    fun nonInteractableCells_platform_dispatch_and_helpers_bytecode_equiv() {
        rendererSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_nonInteractable_renderer_dispatch",
            leanBody = """
|theorem real_nonInteractable_renderer_dispatch
|    (disableAGSL isThumbnail inOverlay : Bool)
|    (dpSize : Float32) (pixelOff : UInt64) (changed defMask : UInt32) :
|    let props := [("scaledCellDpSize", toString dpSize.toBits), ("pixelOffset", toString pixelOff)]
|    let expectedNode : UiNode :=
|      match expectedCellsRenderer disableAGSL isThumbnail with
|      | .coil => .custom "CoilNonInteractableCells" props [] []
|      | .sksl => .custom "SKSLNonInteractableCells" props [] []
|      | .canvas => .custom "CanvasNonInteractableCells" props [] []
|    (∃ endSt,
|      Jvm.runJvmRes cellsOverlayPlatformHooks 450
|        UiCells.RealJvmBytecode.NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog
|        (initComposeState
|          [(0, .ext (.user (.imageLoader 0))), (1, .ext (.user (.prefsHolder 0))),
|           (2, .ext (.user (.gameState 0))), (3, .f32 dpSize),
|           (4, .ext (.user (.cellWindow 0 0 0 0))), (5, .i64 pixelOff),
|           (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.modifier [])),
|           (9, .i32 0), (10, .ext .composer), (11, .i32 0), (12, .i32 0)]
|          { user := { disableAGSL := disableAGSL } }) =
|        some (.unit, endSt) ∧
|      endSt.heap.rootNodes = [expectedNode] ∧
|      endSt.heap.updateScopeLambda.isSome = true) ∧
|    Jvm.runJvm cellsOverlayBaseHooks 60
|      UiCells.RealJvmBytecode.NonInteractableCells_skikoKt_computeImplementationType_prog
|      (initComposeState
|        [(0, .ext (.user .prefsObj)), (1, .i32 (if isThumbnail then 1 else 0)),
|         (2, .ext .composer), (3, .i32 0)]
|        { user := { disableAGSL := disableAGSL } }) =
|      some (.ext (.user (.implType (expectedCellsRenderer disableAGSL isThumbnail)))) ∧
|    Jvm.runJvm cellsOverlayBaseHooks 40
|      UiCells.RealJvmBytecode.NonInteractableCells_skikoKt_isSharedElementForCellsSupported_prog
|      (initComposeState
|        [(0, .ext (.user .prefsObj)), (1, .i32 (if isThumbnail then 1 else 0)),
|         (2, .ext .composer), (3, .i32 0)]) =
|      some (.i32 1) ∧
|    (∃ endSt,
|      Jvm.runJvmRes cellsOverlayBaseHooks 40
|        UiCells.RealJvmBytecode.NonInteractableCells_skikoKt_PlatformNonInteractableCells_eFsUips_lambda_0_prog
|        (initComposeState
|          [(0, .ext (.user (.imageLoader 0))), (1, .ext (.user (.prefsHolder 0))),
|           (2, .ext (.user (.gameState 0))), (3, .f32 dpSize),
|           (4, .ext (.user (.cellWindow 0 0 0 0))), (5, .i64 pixelOff),
|           (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.modifier [])),
|           (9, .i32 (if inOverlay then 1 else 0)),
|           (10, .i32 changed), (11, .i32 defMask), (12, .ext .composer)]) =
|        some (.ext .unitObj, endSt) ∧
|      endSt.heap.recomposeCalls = 1 ∧
|      endSt.heap.recomposeArgs =
|        [[.ext (.user (.imageLoader 0)), .ext (.user (.prefsHolder 0)), .ext (.user (.gameState 0)),
|          .f32 dpSize, .ext (.user (.cellWindow 0 0 0 0)), .i64 pixelOff,
|          .i32 (if isThumbnail then 1 else 0), .ext (.modifier []),
|          .i32 (if inOverlay then 1 else 0), .ext .composer,
|          .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) := by
|  have h0 : UiCells.RealJvmBytecode.NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog =
|      UiCells.KotlinJvmBytecode.NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog := rfl
|  have h1 : UiCells.RealJvmBytecode.NonInteractableCells_skikoKt_computeImplementationType_prog =
|      UiCells.KotlinJvmBytecode.NonInteractableCells_skikoKt_computeImplementationType_prog := rfl
|  have h2 : UiCells.RealJvmBytecode.NonInteractableCells_skikoKt_isSharedElementForCellsSupported_prog =
|      UiCells.KotlinJvmBytecode.NonInteractableCells_skikoKt_isSharedElementForCellsSupported_prog := rfl
|  have h3 :
|      UiCells.RealJvmBytecode.NonInteractableCells_skikoKt_PlatformNonInteractableCells_eFsUips_lambda_0_prog =
|      UiCells.KotlinJvmBytecode.NonInteractableCells_skikoKt_PlatformNonInteractableCells_eFsUips_lambda_0_prog :=
|    rfl
|  rw [h0, h1, h2, h3]
|  have ⟨hsh, hrec⟩ :=
|    nonInteractable_sharedElement_and_recompose_equiv isThumbnail dpSize pixelOff inOverlay changed defMask
|  exact ⟨nonInteractable_platform_dispatch_equiv disableAGSL isThumbnail dpSize pixelOff,
|    nonInteractable_computeImplType_equiv disableAGSL isThumbnail, hsh, hrec⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val sharedImports = listOf(
            "Jvm.Semantics",
            "ComposeJvmSemantics",
            "KotlinJvmBytecode",
            "proofs.KotlinJvmEquiv.CellsOverlaysAndRendererUi",
        )
        private val sharedOpens = listOf(
            "ComposeJvm",
            "UiCells.KotlinJvmVerification",
        )

        private val selBoxSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-cells",
            classResourcePath = "com/alexvanyo/composelife/ui/cells/SelectingBoxKt.class",
            realBytecodeNamespace = "UiCells.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "SelectingBoxKt_SelectingBox_prog",
                "SelectingBoxKt_SelectingBox_iJQMabo_lambda_0_0_prog",
                "SelectingBoxKt_SelectingBox_iJQMabo_lambda_1_prog",
            ),
            defaultImports = sharedImports,
            defaultOpens = sharedOpens,
        )

        private val rendererSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-cells",
            classResourcePath = "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt.class",
            realBytecodeNamespace = "UiCells.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog",
                "NonInteractableCells_skikoKt_computeImplementationType_prog",
                "NonInteractableCells_skikoKt_isSharedElementForCellsSupported_prog",
                "NonInteractableCells_skikoKt_PlatformNonInteractableCells_eFsUips_lambda_0_prog",
            ),
            defaultImports = sharedImports,
            defaultOpens = sharedOpens,
        )
    }
}

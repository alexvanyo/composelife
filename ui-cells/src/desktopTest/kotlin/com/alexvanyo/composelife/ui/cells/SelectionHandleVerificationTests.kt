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
 * Standard `@Test` suite verifying `@Composable SelectionHandle` by lifting the live compiled
 * `.class` bytecode into Lean 4 and checking 48dp touch-target sizing, active/inactive expansion,
 * helper delegates, recomposition forwarding, and singleton content lambdas.
 */
class SelectionHandleVerificationTests {
    @Test
    fun selectionHandle_ui_tree_helpers_and_singletons_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_selectionHandle_equiv",
            leanBody = """
|theorem real_selectionHandle_equiv
|    (isActive useDefaultColor : Bool) (customColor : UInt64)
|    (d : Float32) (changed defMask : UInt32) :
|    let selDefMask : UInt32 := if useDefaultColor then 4 else 0
|    let resolvedColor : UInt64 := if useDefaultColor then 0xFF625B7100000000 else customColor
|    (∃ endSt,
|      Jvm.runJvmRes selHandleHooks 460
|        UiCells.RealJvmBytecode.SelectionHandleKt_SelectionHandle_prog
|        (initComposeState
|          [(0, .i32 (if isActive then 1 else 0)), (1, .ext (.modifier [])), (2, .i64 customColor),
|           (4, .ext .composer), (5, .i32 0), (6, .i32 selDefMask)]) =
|        some (.unit, endSt) ∧
|      endSt.heap.rootNodes =
|        [.layout "Box" [.sizeDp (Jvm.i32ToFloat32 48).toBits]
|          [.custom "Surface"
|            [("shape", "CircleShape"),
|             ("color", toString resolvedColor),
|             ("isSecondaryColor", if resolvedColor == 0xFF625B7100000000 then "true" else "false")]
|            [.sizeDp (Jvm.i32ToFloat32 (if isActive then 24 else 16)).toBits,
|             .custom "shadowElevation" [toString (Jvm.i32ToFloat32 (if isActive then 4 else 0)).toBits]] []]]) ∧
|    Jvm.runJvm selHandleHooks 20
|      UiCells.RealJvmBytecode.SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_0_0_prog
|      (initComposeState [(0, .ext (.user (.dpState d)))]) = some (.f32 d) ∧
|    Jvm.runJvm selHandleHooks 20
|      UiCells.RealJvmBytecode.SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_0_1_prog
|      (initComposeState [(0, .ext (.user (.dpState d)))]) = some (.f32 d) ∧
|    (∃ endSt,
|      Jvm.runJvmRes selHandleHooks 30
|        UiCells.RealJvmBytecode.SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_1_prog
|        (initComposeState
|          [(0, .i32 (if isActive then 1 else 0)), (1, .ext (.modifier [])), (2, .i64 customColor),
|           (4, .i32 changed), (5, .i32 defMask), (6, .ext .composer)]) =
|        some (.ext .unitObj, endSt) ∧
|      endSt.heap.recomposeCalls = 1 ∧
|      endSt.heap.recomposeArgs =
|        [[.i32 (if isActive then 1 else 0), .ext (.modifier []), .i64 customColor,
|          .ext .composer, .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) ∧
|    Jvm.runJvm selHandleBaseHooks 10
|      UiCells.RealJvmBytecode.ComposableSingletons_SelectionHandleKt_init_prog
|      (initComposeState [(0, .ext (.user .singletonsObj))]) = some .unit ∧
|    (∃ endSt,
|      Jvm.runJvmRes selHandleBaseHooks 30
|        UiCells.RealJvmBytecode.ComposableSingletons_SelectionHandleKt_clinit_prog
|        (initComposeState []) = some (.unit, endSt) ∧
|      Jvm.runJvm selHandleBaseHooks 10
|        UiCells.RealJvmBytecode.ComposableSingletons_SelectionHandleKt_getLambda__1272467086_ComposeLife_ui_cells_prog
|        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
|        some (.ext (.composableLambda 3022500210 selHandleSingletonLamSig 0))) ∧
|    (∃ endSt,
|      Jvm.runJvmRes selHandleBaseHooks 40
|        UiCells.RealJvmBytecode.ComposableSingletons_SelectionHandleKt__get_lambda__1272467086__lambda_0_prog
|        (initComposeState [(0, .ext .composer), (1, .i32 0)] selHandleLambdaInitHeap) =
|        some (.ext .unitObj, endSt) ∧
|      endSt.heap.rootNodes = []) := by
|  have h0 : UiCells.RealJvmBytecode.SelectionHandleKt_SelectionHandle_prog =
|      UiCells.KotlinJvmBytecode.SelectionHandleKt_SelectionHandle_prog := rfl
|  have h1 : UiCells.RealJvmBytecode.SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_0_0_prog =
|      UiCells.KotlinJvmBytecode.SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_0_0_prog := rfl
|  have h2 : UiCells.RealJvmBytecode.SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_0_1_prog =
|      UiCells.KotlinJvmBytecode.SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_0_1_prog := rfl
|  have h3 : UiCells.RealJvmBytecode.SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_1_prog =
|      UiCells.KotlinJvmBytecode.SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_1_prog := rfl
|  have h4 : UiCells.RealJvmBytecode.ComposableSingletons_SelectionHandleKt_init_prog =
|      UiCells.KotlinJvmBytecode.ComposableSingletons_SelectionHandleKt_init_prog := rfl
|  have h5 : UiCells.RealJvmBytecode.ComposableSingletons_SelectionHandleKt_clinit_prog =
|      UiCells.KotlinJvmBytecode.ComposableSingletons_SelectionHandleKt_clinit_prog := rfl
|  have h6 :
|    UiCells.RealJvmBytecode.ComposableSingletons_SelectionHandleKt_getLambda__1272467086_ComposeLife_ui_cells_prog =
|    UiCells.KotlinJvmBytecode.ComposableSingletons_SelectionHandleKt_getLambda__1272467086_ComposeLife_ui_cells_prog :=
|    rfl
|  have h7 : UiCells.RealJvmBytecode.ComposableSingletons_SelectionHandleKt__get_lambda__1272467086__lambda_0_prog =
|      UiCells.KotlinJvmBytecode.ComposableSingletons_SelectionHandleKt__get_lambda__1272467086__lambda_0_prog := rfl
|  rw [h0, h1, h2, h3, h4, h5, h6, h7]
|  have ⟨endSt, hr, hn, _⟩ := selectionHandle_ui_tree_equiv isActive useDefaultColor customColor
|  have ⟨hd0, hd1, hrec⟩ := selectionHandle_helpers_equiv d isActive customColor changed defMask
|  have ⟨hsInit, hsClinit, hsLam⟩ := selectionHandle_singletons_equiv
|  exact ⟨⟨endSt, hr, hn⟩, hd0, hd1, hrec, hsInit, hsClinit, hsLam⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-cells",
            classResourcePath = "com/alexvanyo/composelife/ui/cells/SelectionHandleKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/ui/cells/ComposableSingletons\$SelectionHandleKt.class",
            ),
            realBytecodeNamespace = "UiCells.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "SelectionHandleKt_SelectionHandle_prog",
                "SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_0_0_prog",
                "SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_0_1_prog",
                "SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_1_prog",
                "ComposableSingletons_SelectionHandleKt_init_prog",
                "ComposableSingletons_SelectionHandleKt_getLambda__1272467086_ComposeLife_ui_cells_prog",
                "ComposableSingletons_SelectionHandleKt__get_lambda__1272467086__lambda_0_prog",
                "ComposableSingletons_SelectionHandleKt_clinit_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.SelectionHandleUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiCells.KotlinJvmVerification",
            ),
        )
    }
}

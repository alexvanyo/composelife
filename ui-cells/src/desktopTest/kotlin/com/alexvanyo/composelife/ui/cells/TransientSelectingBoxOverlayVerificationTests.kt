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
 * Standard `@Test` suite verifying `@Composable TransientSelectingBoxOverlay` by lifting the live
 * compiled `.class` bytecode into Lean 4 and checking that it emits a `SelectingBox` plus 4 keyed
 * `SelectionHandle`s where only handle 2 is active.
 */
class TransientSelectingBoxOverlayVerificationTests {
    @Test
    fun transientSelectingBoxOverlay_ui_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_transientSelectingBoxOverlay_equiv",
            leanBody = """
                |theorem real_transientSelectingBoxOverlay_equiv :
                |    ∃ endSt,
                |      Jvm.runJvmRes transSelHooks 1300
                |        UiCells.RealJvmBytecode.TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_prog
                |        (initComposeState
                |          [ (0, .ext (.user (.selState 0))),
                |            (1, .f32 0),
                |            (2, .ext (.user (.cellWindow 0))),
                |            (3, .ext (.modifier [])),
                |            (4, .ext .composer),
                |            (5, .i32 0),
                |            (6, .i32 0) ]) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [ .layout "Box" []
                |            [ .custom "SelectingBox" [] [.fillMaxSize none, .custom "boxLayoutByHandles" []] [],
                |              .custom "SelectionHandle" [("isActive", "false"), ("key", "0")]
                |                [.custom "offset" [], .custom "graphicsLayer" []] [],
                |              .custom "SelectionHandle" [("isActive", "false"), ("key", "1")]
                |                [.custom "offset" [], .custom "graphicsLayer" []] [],
                |              .custom "SelectionHandle" [("isActive", "true"), ("key", "2")]
                |                [.custom "offset" [], .custom "graphicsLayer" []] [],
                |              .custom "SelectionHandle" [("isActive", "false"), ("key", "3")]
                |                [.custom "offset" [], .custom "graphicsLayer" []] [] ] ] := by
                |  have heq :
                |      UiCells.RealJvmBytecode.TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_prog =
                |      UiCells.KotlinJvmBytecode.TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_prog := rfl
                |  rw [heq]
                |  exact transientSelectingBoxOverlay_ui_equiv
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-cells",
            classResourcePath = "com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt.class",
            realBytecodeNamespace = "UiCells.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.TransientSelectingBoxOverlayUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiCells.KotlinJvmVerification",
            ),
        )
    }
}

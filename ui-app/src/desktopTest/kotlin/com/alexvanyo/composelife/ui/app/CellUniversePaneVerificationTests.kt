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

package com.alexvanyo.composelife.ui.app

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `@Composable CellUniversePane` by lifting the live compiled
 * `.class` bytecode into Lean 4 and checking `LoadingCellState` vs `LoadedCellState` dispatch.
 */
class CellUniversePaneVerificationTests {
    @Test
    fun cellUniversePane_ui_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_cellUniversePane_equiv",
            leanBody = """
                |theorem real_cellUniversePane_equiv
                |    (tId wId sId oId dId : Nat) (mods : List ModAttr) (isLoaded : Bool) :
                |    ∃ endSt,
                |      Jvm.runJvmRes cellUniversePaneHooks 700
                |        UiApp.RealJvmBytecode.CellUniversePaneKt_CellUniversePane_prog
                |        (initComposeState
                |          [ (0, .ext (.user .repo)),
                |            (1, .ext (.user .alg)),
                |            (2, .ext (.user .dispatchers)),
                |            (3, .ext (.user .clock)),
                |            (4, .ext (.user .progressIndicatorCtx)),
                |            (5, .ext (.user .interactiveUniverseCtx)),
                |            (6, .ext (.user (.windowSizeClass wId))),
                |            (7, .ext (.user (.onSeeMore sId))),
                |            (8, .ext (.user (.onOpenInSettings oId))),
                |            (9, .ext (.user (.onViewDeser dId))),
                |            (10, .ext (.modifier mods)),
                |            (11, .null),
                |            (12, .ext .composer),
                |            (13, .i32 0),
                |            (14, .i32 0),
                |            (15, .i32 0) ]
                |          { user := { rememberedState := if isLoaded then .loadedState tId else .loadingState } }) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.user.rememberedStateCalls = 1 ∧
                |      endSt.heap.rootNodes =
                |        (if isLoaded then
                |          [ .layout "Box" mods
                |              [ .custom "InteractiveCellUniverse"
                |                  [ ("temporalId", toString tId),
                |                    ("windowSizeClass", toString wId),
                |                    ("onSeeMore", toString sId),
                |                    ("onOpenInSettings", toString oId),
                |                    ("onViewDeser", toString dId) ] [] [] ] ]
                |        else
                |          [ .layout "Box" mods
                |              [ .layout "Box" [.fillMaxSize none]
                |                  [ .custom "GameOfLifeProgressIndicator" [] [] [] ] ] ]) := by
                |  have heq :
                |      UiApp.RealJvmBytecode.CellUniversePaneKt_CellUniversePane_prog =
                |      UiApp.KotlinJvmBytecode.CellUniversePaneKt_CellUniversePane_prog := rfl
                |  rw [heq]
                |  exact cellUniversePane_null_remembers_state_equiv tId wId sId oId dId mods isLoaded
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-app",
            classResourcePath = "com/alexvanyo/composelife/ui/app/CellUniversePaneKt.class",
            realBytecodeNamespace = "UiApp.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "CellUniversePaneKt_CellUniversePane_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.CellUniversePaneUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiApp.KotlinJvmVerification",
            ),
        )
    }
}

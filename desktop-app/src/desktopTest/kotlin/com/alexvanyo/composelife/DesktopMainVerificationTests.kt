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

package com.alexvanyo.composelife

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.JvmClosedWorldInterfaceAuditor
import com.alexvanyo.composelife.lean.verifyTheorem
import java.io.File
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `:desktop-app`'s `Main.kt` entry point and Layer-5
 * `NavigationEventDispatcher(onBackCompletedFallback = { currentExitApplication() })` closure by
 * lifting live compiled `.class` bytecode into Lean 4 and checking against `RealJvmBytecode`.
 */
class DesktopMainVerificationTests {
    @Test
    fun desktopMain_layer5_exit_fallback_and_entry_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_desktop_main_layer5_exit_equiv",
            leanBody = """
                |theorem real_desktop_main_layer5_exit_equiv (scopeId : Nat) (h : DesktopHostState) :
                |    (let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast
                |        (.instance dmClsExitAppRef [("receiver", .ext (.applicationScope scopeId))])).2
                |      ∃ endSt,
                |        Jvm.runJvmRes dmHooks 20
                |          DesktopApp.RealJvmBytecode.$EXIT_INVOKE_PROG
                |          (dmInit [(0, .heapRef 0)] jh0 { host := h }) =
                |          some (.unit, endSt) ∧
                |        endSt.heap.host = desktopExitApplication h ∧
                |        endSt.heap.host.exited = true) ∧
                |    (let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast
                |        (.instance dmClsExitAppRef [("receiver", .ext (.applicationScope scopeId))])).2
                |      ∃ endSt,
                |        Jvm.runJvmRes dmHooks 20
                |          DesktopApp.RealJvmBytecode.$FALLBACK_LAMBDA_PROG
                |          (dmInit [(0, .ext (.stateOfRef 0))] jh0 { host := h }) =
                |          some (.unit, endSt) ∧
                |        endSt.heap.host = desktopExitApplication h ∧
                |        endSt.heap.host.exited = true) := by
                |  have heqExit :
                |      DesktopApp.RealJvmBytecode.$EXIT_INVOKE_PROG =
                |      DesktopApp.KotlinJvmBytecode.$EXIT_INVOKE_PROG := rfl
                |  have heqFallback :
                |      DesktopApp.RealJvmBytecode.$FALLBACK_LAMBDA_PROG =
                |      DesktopApp.KotlinJvmBytecode.$FALLBACK_LAMBDA_PROG := rfl
                |  have heqMain :
                |      DesktopApp.RealJvmBytecode.MainKt_main_prog =
                |      DesktopApp.KotlinJvmBytecode.MainKt_main_prog := rfl
                |  have _ := heqMain
                |  rw [heqExit, heqFallback]
                |  exact ⟨currentExitApplication_2_1_invoke_equiv scopeId h,
                |    navigationEventDispatcherOwner_1_1_fallback_lambda_equiv scopeId h⟩
            """.trimMargin(),
        )
    }

    @Test
    fun desktopApp_closedWorldInterfaces_matchRuntimeClasspath() {
        val cwd = File(System.getProperty("user.dir"))
        val repoRoot = if (File(cwd, "desktop-app/lean").isDirectory) cwd else cwd.parentFile
        val manifestFile = File(repoRoot, "desktop-app/lean/ComposeLife/DesktopApp/ClosedWorld.lean")
        JvmClosedWorldInterfaceAuditor.auditClosedWorldInterfaces(
            manifestFile = manifestFile,
            repoRoot = repoRoot,
        )
    }

    companion object {
        private const val LAMBDA_PREFIX =
            "ComposableSingletons_MainKt_lambda__1161379260_1"
        private const val EXIT_INVOKE_PROG =
            "${LAMBDA_PREFIX}_currentExitApplication_2_1_invoke_prog"
        private const val FALLBACK_LAMBDA_PROG =
            "${LAMBDA_PREFIX}_3_navigationEventDispatcherOwner_1_1_navigationEventDispatcher_lambda_0_prog"

        private const val CLASS_PREFIX =
            "com/alexvanyo/composelife/ComposableSingletons\$MainKt\$lambda\$-1161379260\$1"

        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "desktop-app",
            classResourcePath = "com/alexvanyo/composelife/MainKt.class",
            extraClassResourcePaths = listOf(
                "$CLASS_PREFIX\$currentExitApplication\$2\$1.class",
                "$CLASS_PREFIX\$3\$navigationEventDispatcherOwner\$1\$1.class",
            ),
            realBytecodeNamespace = "DesktopApp.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "MainKt_main_prog",
                EXIT_INVOKE_PROG,
                FALLBACK_LAMBDA_PROG,
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "KotlinJvmBytecode",
                "ComposeLife.DesktopApp.Model",
                "theorems.DesktopMainModelTheorems",
                "proofs.KotlinJvmEquiv.DesktopMainEquiv",
            ),
            defaultOpens = listOf(
                "ComposeLife.DesktopApp.Model",
                "DesktopApp.KotlinJvmVerification",
            ),
        )
    }
}

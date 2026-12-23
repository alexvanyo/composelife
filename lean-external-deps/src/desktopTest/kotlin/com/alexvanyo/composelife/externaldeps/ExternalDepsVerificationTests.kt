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

package com.alexvanyo.composelife.externaldeps

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Live-classpath verification tests for extra-project third-party dependency JAR classes
 * lifted and proved in `:lean-external-deps`.
 */
class ExternalDepsVerificationTests {
    @Test
    fun composeUnit_intOffset_and_tuplesKt_live_classpath_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_external_deps_intOffset_and_tuples_equiv",
            leanBody = """
                |theorem real_external_deps_intOffset_and_tuples_equiv (a b : UInt64) :
                |    (∃ endSt,
                |      Jvm.runJvmRes cuiHooks 80 ExternalDeps.RealJvmBytecode.IntOffset_plus_prog
                |        (initCuiState [(0, .i64 a), (2, .i64 b)]) =
                |        some (.i64 (packIntOffset
                |          (unpackIntOffsetX a + unpackIntOffsetX b)
                |          (unpackIntOffsetY a + unpackIntOffsetY b)), endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes cgmHooks 15 ExternalDeps.RealJvmBytecode.TuplesKt_to_prog
                |        (initCgmState [(0, .str "k"), (1, .str "v")]) =
                |        some (.pair (.str "k") (.str "v"), endSt)) := by
                |  have heqPlus :
                |      ExternalDeps.RealJvmBytecode.IntOffset_plus_prog =
                |      ExternalDeps.KotlinJvmBytecode.IntOffset_plus_prog := rfl
                |  have heqTo :
                |      ExternalDeps.RealJvmBytecode.TuplesKt_to_prog =
                |      ExternalDeps.KotlinJvmBytecode.TuplesKt_to_prog := rfl
                |  rw [heqPlus, heqTo]
                |  exact ⟨intOffset_plus_equiv a b, tuplesKt_to_equiv (.str "k") (.str "v")⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "lean-external-deps",
            classResourcePath = "androidx/compose/ui/unit/IntOffset.class",
            extraClassResourcePaths = listOf(
                "kotlin/TuplesKt.class",
            ),
            realBytecodeNamespace = "ExternalDeps.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "IntOffset_plus_prog",
                "TuplesKt_to_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "KotlinJvmBytecode",
                "ComposeLife.ExternalDeps.Model",
                "proofs.KotlinJvmEquiv.ComposeUnitIntEquiv",
                "proofs.KotlinJvmEquiv.ComposeGeomAndMathEquiv",
            ),
            defaultOpens = listOf(
                "ExternalDeps.JvmVerification",
                "ExternalDeps.KotlinJvmVerification",
            ),
        )
    }
}

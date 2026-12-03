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

package com.alexvanyo.composelife.algorithm

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `NaiveGameOfLifeAlgorithm` and `GameOfLifeState`
 * against their live compiled JVM bytecode lifted into Lean 4.
 */
class NaiveAlgorithmVerificationTests {
    @Test
    fun naiveAlgorithm_and_gameOfLifeState_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_naiveAlgorithm_bytecode_equiv",
            leanBody = """
                |theorem real_naiveAlgorithm_bytecode_equiv
                |    (n : Nat) (hlt : n < 4294967296) (self : NaiveVal)
                |    (moore : UInt64 → List UInt64) (cells : List UInt64)
                |    (hnd : cells.Nodup) (hlen : cells.length < 4294967296)
                |    (id : Nat) (coord : UInt64) (isAlive : Bool)
                |    (hp : NaiveHeap) (jh : Jvm.JvmHeap NaiveExt) :
                |    Jvm.runJvm naiveBaseHooks (20 * n + 15)
                |      Algorithm.RealJvmBytecode.NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
                |      (initNaiveState
                |        [(0, self), (1, .ext (.cellState cells)), (2, .i32 (UInt32.ofNat n))] hp jh) =
                |      some (.ext (.cellState (naiveStepN hp.nextGenFn n cells))) ∧
                |    (let cands := dedupU64 (dedupU64 (cells.flatMap moore) ++ cells)
                |     Jvm.runJvm naiveLoopHooks (21 * cells.length + 44 * cands.length + 70)
                |       Algorithm.RealJvmBytecode.NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
                |       (initNaiveState [(0, .heapRef 0), (1, .ext (.cellState cells))]
                |         { mooreFn := moore } {}) =
                |       some (.ext (.cellState (naiveNextGenerationModel moore cells)))) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes naiveBaseHooks 20 Algorithm.RealJvmBytecode.GameOfLifeStateKt_setCellState_prog
                |        (initNaiveState
                |          [(0, .ext (.mutGameOfLifeState id)), (1, .i64 coord),
                |           (3, .i32 (if isAlive then 1 else 0))] hp jh) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.mutStateVal = setCellStateModel hp.withCellFn hp.mutStateVal coord isAlive) := by
                |  have h1 : Algorithm.RealJvmBytecode.NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog =
                |      Algorithm.KotlinJvmBytecode.NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog := rfl
                |  have h2 : Algorithm.RealJvmBytecode.NaiveGameOfLifeAlgorithm_computeNextGeneration_prog =
                |      Algorithm.KotlinJvmBytecode.NaiveGameOfLifeAlgorithm_computeNextGeneration_prog := rfl
                |  have h3 : Algorithm.RealJvmBytecode.GameOfLifeStateKt_setCellState_prog =
                |      Algorithm.KotlinJvmBytecode.GameOfLifeStateKt_setCellState_prog := rfl
                |  rw [h1, h2, h3]
                |  exact ⟨naiveAlgo_computeGenerationWithStepImpl_equiv n hlt self cells hp jh,
                |    naiveAlgo_computeNextGeneration_equiv moore cells hnd hlen,
                |    gameOfLifeState_setCellState_equiv id coord isAlive hp jh⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "algorithm",
            classResourcePath = "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/model/GameOfLifeStateKt.class",
                "com/alexvanyo/composelife/model/ImmutableGameOfLifeState.class",
                "com/alexvanyo/composelife/model/MutableGameOfLifeStateImpl.class",
            ),
            realBytecodeNamespace = "Algorithm.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog",
                "NaiveGameOfLifeAlgorithm_computeNextGeneration_prog",
                "GameOfLifeStateKt_setCellState_prog",
            ),
            defaultImports = listOf(
                "models.NaiveAlgorithmModel",
                "theorems.NaiveAlgorithmModelTheorems",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.NaiveAlgorithm",
            ),
            defaultOpens = listOf(
                "Algorithm.KotlinModel",
                "Algorithm.KotlinJvmVerification",
            ),
        )
    }
}

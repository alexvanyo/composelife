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
 * Standard `@Test` suite verifying `MacroCell.jb.kt` and `HashLifeCellState.kt`
 * against their live compiled JVM bytecode lifted into Lean 4.
 */
class HashLifeBridgeVerificationTests {
    @Test
    fun hashLifeCellState_expandCentered_and_offsetBy_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_hashLifeBridge_bytecode_equiv",
            leanBody = """
                |theorem real_hashLifeBridge_bytecode_equiv
                |    (off delta : UInt64) (lv : UInt32) (sz : UInt64) (tag : Nat) (hp : HLBridgeHeap) :
                |    (let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
                |       (.instance "com/alexvanyo/composelife/model/HashLifeCellState"
                |         [("offset", .i64 off), ("macroCell", .ext (.macroCell lv sz tag))])
                |     ∃ newAddr endSt,
                |       Jvm.runJvmRes hlBridgeHooks 80 Algorithm.RealJvmBytecode.HashLifeCellStateKt_expandCentered_prog
                |         (initHLState [(0, .heapRef addr)] hp jh) =
                |         some (.heapRef newAddr, endSt) ∧
                |       (match endSt.jvmHeap.get? newAddr with
                |        | some (.instance _ fs) => (fs.find? (fun (f, _) => f == "offset")).map Prod.snd
                |        | _ => none) = some (.i64 (hashLifeExpandOffset off lv))) ∧
                |    (let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
                |       (.instance "com/alexvanyo/composelife/model/HashLifeCellState"
                |         [("offset", .i64 off), ("macroCell", .ext (.macroCell lv sz tag))])
                |     ∃ newAddr endSt,
                |       Jvm.runJvmRes hlBridgeHooks 20 Algorithm.RealJvmBytecode.HashLifeCellState_offsetBy_prog
                |         (initHLState [(0, .heapRef addr), (1, .i64 delta)] {} jh) =
                |         some (.heapRef newAddr, endSt) ∧
                |       (match endSt.jvmHeap.get? newAddr with
                |        | some (.instance _ fs) => (fs.find? (fun (f, _) => f == "offset")).map Prod.snd
                |        | _ => none) = some (.i64 (hashLifeOffsetBy off delta))) := by
                |  have h1 : Algorithm.RealJvmBytecode.HashLifeCellStateKt_expandCentered_prog =
                |      Algorithm.KotlinJvmBytecode.HashLifeCellStateKt_expandCentered_prog := rfl
                |  have h2 : Algorithm.RealJvmBytecode.HashLifeCellState_offsetBy_prog =
                |      Algorithm.KotlinJvmBytecode.HashLifeCellState_offsetBy_prog := rfl
                |  rw [h1, h2]
                |  refine ⟨?_, ?_⟩
                |  · obtain ⟨a, s, hr, ho, _⟩ := hashLifeCellState_expandCentered_equiv off lv sz tag hp
                |    exact ⟨a, s, hr, ho⟩
                |  · obtain ⟨a, s, hr, ho, _⟩ := hashLifeCellState_offsetBy_equiv off delta lv sz tag
                |    exact ⟨a, s, hr, ho⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "algorithm",
            classResourcePath = "com/alexvanyo/composelife/model/HashLifeCellState.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/model/HashLifeCellStateKt.class",
                "com/alexvanyo/composelife/model/MacroCell_jbKt.class",
            ),
            realBytecodeNamespace = "Algorithm.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "HashLifeCellStateKt_expandCentered_prog",
                "HashLifeCellState_offsetBy_prog",
                "HashLifeCellState_withCell_prog",
                "MacroCell_jbKt_createLeafNode_prog",
            ),
            defaultImports = listOf(
                "models.HashLifeBridgeModel",
                "theorems.HashLifeBridgeModelTheorems",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.HashLifeBridge",
            ),
            defaultOpens = listOf(
                "Algorithm.KotlinModel",
                "Algorithm.KotlinJvmVerification",
            ),
        )
    }
}

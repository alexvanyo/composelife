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
                |    (off delta : UInt64) (lv : UInt32) (sz : UInt64) (tag : Nat)
                |    (isAlive : Bool) (cells : List UInt64) (hp : HLBridgeHeap) :
                |    (let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
                |       (.instance "com/alexvanyo/composelife/model/HashLifeCellState"
                |         [("offset", .i64 off), ("macroCell", .ext (.macroCell lv sz tag))])
                |     ∃ newAddr endSt,
                |       Jvm.runJvmRes hlBridgeHooks 80
                |         Algorithm.RealJvmBytecode.HashLifeCellStateKt_expandCentered_prog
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
                |        | _ => none) = some (.i64 (hashLifeOffsetBy off delta))) ∧
                |    (let off0 := packIntOffset 10 20
                |     let target := packIntOffset 13 25
                |     let (addr, jh) := ({} : Jvm.JvmHeap HLBridgeExt).alloc
                |       (.instance "com/alexvanyo/composelife/model/HashLifeCellState"
                |         [("offset", .i64 off0), ("macroCell", .ext (.macroCell 4 sz tag))])
                |     ∃ newAddr endSt,
                |       Jvm.runJvmRes hlBridgeHooks 120 Algorithm.RealJvmBytecode.HashLifeCellState_withCell_prog
                |         (initHLState
                |           [(0, .heapRef addr), (1, .i64 target), (3, .i32 (if isAlive then 1 else 0))] hp jh) =
                |         some (.heapRef newAddr, endSt) ∧
                |       (match endSt.jvmHeap.get? newAddr with
                |        | some (.instance _ fs) => (fs.find? (fun (f, _) => f == "offset")).map Prod.snd
                |        | _ => none) = some (.i64 off0) ∧
                |       (match endSt.jvmHeap.get? newAddr with
                |        | some (.instance _ fs) => (fs.find? (fun (f, _) => f == "macroCell")).map Prod.snd
                |        | _ => none) =
                |         some (.ext (.macroCell 4 sz (hp.withCellTag tag 3 5 isAlive)))) ∧
                |    Jvm.runJvm hlBridgeHooks (32 * 64 + 10 + 9)
                |      Algorithm.RealJvmBytecode.MacroCell_jbKt_createLeafNode_prog
                |      (initHLState [(0, .ext (.cellState cells)), (1, .i64 off)]) =
                |      some (.i64 (createLeafNodeSpec cells off)) := by
                |  have h1 : Algorithm.RealJvmBytecode.HashLifeCellStateKt_expandCentered_prog =
                |      Algorithm.KotlinJvmBytecode.HashLifeCellStateKt_expandCentered_prog := rfl
                |  have h2 : Algorithm.RealJvmBytecode.HashLifeCellState_offsetBy_prog =
                |      Algorithm.KotlinJvmBytecode.HashLifeCellState_offsetBy_prog := rfl
                |  have h3 : Algorithm.RealJvmBytecode.HashLifeCellState_withCell_prog =
                |      Algorithm.KotlinJvmBytecode.HashLifeCellState_withCell_prog := rfl
                |  have h4 : Algorithm.RealJvmBytecode.MacroCell_jbKt_createLeafNode_prog =
                |      Algorithm.KotlinJvmBytecode.MacroCell_jbKt_createLeafNode_prog := rfl
                |  rw [h1, h2, h3, h4]
                |  refine ⟨?_, ?_, hashLifeCellState_withCell_inBounds_equiv sz tag isAlive hp,
                |    macroCell_createLeafNode_equiv cells off⟩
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

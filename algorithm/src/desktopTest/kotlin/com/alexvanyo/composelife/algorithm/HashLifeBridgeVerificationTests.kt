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
                |    (off delta leaf savedP : UInt64) (lv l t r b idx : UInt32) (hidx : idx.toNat < 64)
                |    (sz : UInt64) (tag sId cId nw ne sw se : Nat)
                |    (isAlive : Bool) (cells prevYielded xs : List UInt64) (hp : HLBridgeHeap)
                |    (hbit : (leaf &&& 1) ≠ 0)
                |    (hxl : ((0 : UInt32).toBitVec.slt l.toBitVec) = false)
                |    (hxr : ((0 : UInt32).toBitVec.slt r.toBitVec) = true)
                |    (hyt : ((0 : UInt32).toBitVec.slt t.toBitVec) = false)
                |    (hyb : ((0 : UInt32).toBitVec.slt b.toBitVec) = true)
                |    (hxsNe : xs ≠ []) (hxsLen : xs.length < 2 ^ 31) (hsz : xs.length ≤ sz.toNat)
                |    (hIn : ∀ p ∈ xs, hlInDim (unpackIntOffsetX p) ((1 : UInt32) <<< lv) = true ∧
                |                     hlInDim (unpackIntOffsetY p) ((1 : UInt32) <<< lv) = true)
                |    (cFn : Nat → List UInt64 → Bool) :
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
                |      some (.i64 (createLeafNodeSpec cells off)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes hlBridgeHooks 160
                |        Algorithm.RealJvmBytecode.MacroCell_jbKt_yieldLeafNode_prog
                |        (initHLState [(0, .ext (.seqScope sId)), (1, .i64 leaf), (3, .i64 off),
                |          (5, .ext (.intRect l t r b)), (6, .ext (.cont cId))]
                |          { suspendOnYield := true }) =
                |        some (.ext .suspended, endSt) ∧
                |      endSt.heap.yielded = [addIntOffset off 0] ∧
                |      hlGetField? endSt.jvmHeap 0 "label" = some (.i32 1)) ∧
                |    (let contFields : List (String × HLVal) := [
                |       ("label", .i32 2147483649), ("result", .ext .unitObj),
                |       ("L$0", .ext (.seqScope sId)), ("L$1", .ext (.intRect l t r b)),
                |       ("J$0", .i64 leaf), ("J$1", .i64 off), ("I$0", .i32 idx), ("J$2", .i64 savedP)]
                |     let jh : Jvm.JvmHeap HLBridgeExt := ⟨#[.instance hlYieldCls contFields], []⟩
                |     ∃ endSt,
                |       Jvm.runJvmRes hlBridgeHooks (95 * (63 - idx.toNat) + 10 + 60)
                |         Algorithm.RealJvmBytecode.MacroCell_jbKt_yieldLeafNode_prog
                |         (initHLState [(6, .heapRef 0)] { yielded := prevYielded } jh) =
                |         some (.ext .unitObj, endSt) ∧
                |       endSt.heap.yielded =
                |         yieldLeafNodeFrom leaf off l t r b prevYielded (63 - idx.toNat)) ∧
                |    (let jh0 : Jvm.JvmHeap HLBridgeExt :=
                |       ⟨#[.instance hlYieldCls [("label", .i32 2147483648), ("result", .ext .resultFailure)]], []⟩
                |     let jh1 : Jvm.JvmHeap HLBridgeExt :=
                |       ⟨#[.instance hlYieldCls [
                |         ("label", .i32 2147483649), ("result", .ext .resultFailure),
                |         ("L$0", .ext (.seqScope sId)), ("L$1", .ext (.intRect l t r b)),
                |         ("J$0", .i64 leaf), ("J$1", .i64 off), ("I$0", .i32 idx), ("J$2", .i64 savedP)]], []⟩
                |     let jhBad : Jvm.JvmHeap HLBridgeExt :=
                |       ⟨#[.instance hlYieldCls [("label", .i32 2147483650), ("result", .ext .unitObj)]], []⟩
                |     Jvm.runJvmRes hlBridgeHooks 60
                |       Algorithm.RealJvmBytecode.MacroCell_jbKt_yieldLeafNode_prog
                |       (initHLState [(6, .heapRef 0)] {} jh0) = none ∧
                |     Jvm.runJvmRes hlBridgeHooks 60
                |       Algorithm.RealJvmBytecode.MacroCell_jbKt_yieldLeafNode_prog
                |       (initHLState [(6, .heapRef 0)] {} jh1) = none ∧
                |     Jvm.runJvmRes hlBridgeHooks 60
                |       Algorithm.RealJvmBytecode.MacroCell_jbKt_yieldLeafNode_prog
                |       (initHLState [(6, .heapRef 0)] {} jhBad) = none) ∧
                |    Jvm.runJvm hlBridgeHooks (150 * xs.length + 300)
                |      Algorithm.RealJvmBytecode.MacroCell_jbKt_containsAll_1_prog
                |      (initHLState [(0, .ext (.cellNode lv sz nw ne sw se)), (1, .ext (.offsetList xs))]
                |        { containsAllFn := cFn }) =
                |      some (.i32 (if cellNodeContainsAllSpec lv nw ne sw se cFn xs then 1 else 0)) := by
                |  have h1 : Algorithm.RealJvmBytecode.HashLifeCellStateKt_expandCentered_prog =
                |      Algorithm.KotlinJvmBytecode.HashLifeCellStateKt_expandCentered_prog := rfl
                |  have h2 : Algorithm.RealJvmBytecode.HashLifeCellState_offsetBy_prog =
                |      Algorithm.KotlinJvmBytecode.HashLifeCellState_offsetBy_prog := rfl
                |  have h3 : Algorithm.RealJvmBytecode.HashLifeCellState_withCell_prog =
                |      Algorithm.KotlinJvmBytecode.HashLifeCellState_withCell_prog := rfl
                |  have h4 : Algorithm.RealJvmBytecode.MacroCell_jbKt_createLeafNode_prog =
                |      Algorithm.KotlinJvmBytecode.MacroCell_jbKt_createLeafNode_prog := rfl
                |  have h5 : Algorithm.RealJvmBytecode.MacroCell_jbKt_yieldLeafNode_prog =
                |      Algorithm.KotlinJvmBytecode.MacroCell_jbKt_yieldLeafNode_prog := rfl
                |  have h6 : Algorithm.RealJvmBytecode.MacroCell_jbKt_containsAll_1_prog =
                |      Algorithm.KotlinJvmBytecode.MacroCell_jbKt_containsAll_1_prog := rfl
                |  rw [h1, h2, h3, h4, h5, h6]
                |  refine ⟨?_, ?_, hashLifeCellState_withCell_inBounds_equiv sz tag isAlive hp,
                |    macroCell_createLeafNode_equiv cells off, ?_,
                |    macroCell_yieldLeafNode_resume_equiv sId leaf off savedP l t r b idx hidx prevYielded,
                |    macroCell_yieldLeafNode_throwOnFailure_and_invalidLabel_equiv sId leaf off savedP l t r b idx,
                |    macroCell_containsAll_cellNode_equiv lv sz nw ne sw se xs hxsNe hxsLen hsz hIn cFn⟩
                |  · obtain ⟨a, s, hr, ho, _⟩ := hashLifeCellState_expandCentered_equiv off lv sz tag hp
                |    exact ⟨a, s, hr, ho⟩
                |  · obtain ⟨a, s, hr, ho, _⟩ := hashLifeCellState_offsetBy_equiv off delta lv sz tag
                |    exact ⟨a, s, hr, ho⟩
                |  · obtain ⟨endSt, hr, hy, hlab, _, _, _, _, _, _⟩ :=
                |      macroCell_yieldLeafNode_suspends_equiv sId cId leaf off l t r b hbit hxl hxr hyt hyb
                |    exact ⟨endSt, hr, hy, hlab⟩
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
                "MacroCell_jbKt_yieldLeafNode_prog",
                "MacroCell_jbKt_containsAll_1_prog",
            ),
            defaultImports = listOf(
                "models.HashLifeBridgeModel",
                "theorems.HashLifeBridgeModelTheorems",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.HashLifeBridge",
                "proofs.KotlinJvmEquiv.HashLifeBridgeInductive",
            ),
            defaultOpens = listOf(
                "Algorithm.KotlinModel",
                "Algorithm.KotlinJvmVerification",
            ),
        )
    }
}

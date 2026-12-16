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
 * Standard `@Test` suite verifying `FlatHashLifeCellState.kt` (`FlatHashLifeCellStateKt`,
 * `FlatHashLifeCellState`, `CellCursorIterator`, `AllCellsIterator`, `WindowCellsIterator`,
 * `IdentityKey`) against its live compiled JVM bytecode lifted into Lean 4.
 */
class FlatHashLifeBridgeVerificationTests {
    @Test
    fun cellKeyOf_keyCell_and_fitsInIntRange_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_flatHashLifeBridge_bytecode_equiv",
            leanBody = """
                |theorem real_flatHashLifeBridge_bytecode_equiv
                |    (arId : Nat) (off key mask x0 y0 cnt : UInt64) (hmask : mask ≠ 0)
                |    (leafFn : UInt64 → UInt64 → UInt32 → UInt64)
                |    (maskFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt32 → UInt64)
                |    (rid nwId neId swId seId l t r b : UInt32)
                |    (rfFn : Nat → UInt32 → UInt32 → UInt32 → Bool)
                |    (curFn : Nat → UInt32 → UInt32 → UInt32 → Bool × Nat)
                |    (pxFn pyFn : Nat → Bool → Nat → Bool)
                |    (steps : List (UInt64 × UInt64 × UInt64 × Bool)) (done useExp : Bool) (sId : Nat)
                |    (cells : List UInt64) (hlen : cells.length < 2147483647)
                |    (cellsFn : Array UInt64 → UInt64 × UInt64 × Nat)
                |    (dagFn : Nat → UInt64 → FlatBridgeExt → Option (UInt64 × UInt32))
                |    (stk : FBVal)
                |    (hstk : match stk with | .ext (.cursorStack _ _) | .heapRef _ | .null => true | _ => false)
                |    (arVal : FBVal) (jhP : Jvm.JvmHeap FlatBridgeExt)
                |    (hstat : jhP.getStatic? "kotlin/Unit" "INSTANCE" = none)
                |    (pAddr : Nat) (frames : List FBPastFrame) (hok : FBPastStackOk jhP pAddr frames) :
                |    Jvm.runJvm fbHooks 30 Algorithm.RealJvmBytecode.FlatHashLifeCellStateKt_cellKeyOf_prog
                |      (initFBState [(0, .i64 off)]) = some (.i64 (cellKeyOfModel off)) ∧
                |    Jvm.runJvm fbHooks 45 Algorithm.RealJvmBytecode.FlatHashLifeCellStateKt_keyCell_prog
                |      (initFBState [(0, .i64 key)]) = some (.i64 (keyCellModel key)) ∧
                |    Jvm.runJvm fbHooks (95 * frames.length + 28)
                |      Algorithm.RealJvmBytecode.FlatHashLifeCellStateKt_emitsAnyCellPastX_prog
                |      (initFBState [(0, arVal), (1, .heapRef pAddr)] { leafRowMaskFn := maskFn } jhP) =
                |      some (.i32 (if emitsPastFramesSpec 2147483648 9223372036854775808 maskFn frames then 1 else 0)) ∧
                |    Jvm.runJvm fbHooks (95 * frames.length + 28)
                |      Algorithm.RealJvmBytecode.FlatHashLifeCellStateKt_emitsAnyCellPastY_prog
                |      (initFBState [(0, arVal), (1, .heapRef pAddr)] { leafRowMaskFn := maskFn } jhP) =
                |      some (.i32 (if emitsPastFramesSpec 9223372036854775808 2147483648 maskFn frames then 1 else 0)) ∧
                |    (let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
                |       (.instance "com/alexvanyo/composelife/model/FlatHashLifeCellState"
                |         [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena arId))])
                |     let ox := unpackIntOffsetX off
                |     let oy := unpackIntOffsetY off
                |     let rf := rfFn arId rid ox oy
                |     let cur := curFn arId rid ox oy
                |     let px := pxFn arId cur.1 cur.2
                |     let py := pyFn arId cur.1 cur.2
                |     Jvm.runJvm fbHooks 60
                |       Algorithm.RealJvmBytecode.FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog
                |       (initFBState [(0, .heapRef addr)]
                |         { rootFitsFn := rfFn, cellCursorStartFn := curFn,
                |           emitsPastXFn := pxFn, emitsPastYFn := pyFn } jh) =
                |       some (.i32 (if fitsInIntRangeModel rf px py then 1 else 0))) ∧
                |    (let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
                |       (.instance "com/alexvanyo/composelife/model/CellCursorIterator"
                |         [("mask", .i64 mask), ("x0", .i64 x0), ("y0", .i64 y0), ("count", .i64 cnt)])
                |     ∃ endSt,
                |       Jvm.runJvmRes fbHooks 60 Algorithm.RealJvmBytecode.CellCursorIterator_next_prog
                |         (initFBState [(0, .heapRef addr)] { leafChunkKeyFn := leafFn } jh) =
                |         some (.i64 (keyCellModel (leafFn x0 y0 (ctz64 mask))), endSt) ∧
                |       (match endSt.jvmHeap.get? addr with
                |        | some (.instance _ fs) => (fs.find? (fun (f, _) => f == "mask")).map Prod.snd
                |        | _ => none) = some (.i64 (clearLowestBit64 mask)) ∧
                |       (match endSt.jvmHeap.get? addr with
                |        | some (.instance _ fs) => (fs.find? (fun (f, _) => f == "count")).map Prod.snd
                |        | _ => none) = some (.i64 (cnt + 1))) ∧
                |    (let expV : FBVal := if useExp then .ext (.boxedULong cnt) else .null
                |     let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
                |       (.instance "com/alexvanyo/composelife/model/CellCursorIterator"
                |         [("stack", .ext (.cursorStack true sId)), ("expectedCount", expV),
                |          ("mask", .i64 0), ("x0", .i64 x0), ("y0", .i64 y0), ("count", .i64 cnt)])
                |     Jvm.runJvmRes fbHooks 20 Algorithm.RealJvmBytecode.CellCursorIterator_next_prog
                |       (initFBState [(0, .heapRef addr)] {} jh) = none) ∧
                |    (let expV : FBVal := if useExp then .ext (.boxedULong cnt) else .null
                |     let jh : Jvm.JvmHeap FlatBridgeExt := { objects := #[
                |       .instance "com/alexvanyo/composelife/model/CellCursorIterator"
                |         [("stack", .ext (.cursorStack done sId)), ("y0", .i64 y0), ("x0", .i64 x0),
                |          ("mask", .i64 mask), ("expectedCount", expV), ("count", .i64 cnt)]] }
                |     let spec := cursorHasNextSpec mask x0 y0 done steps
                |     ∃ endSt,
                |       Jvm.runJvmRes fbHooks (12 * steps.length + 45)
                |         Algorithm.RealJvmBytecode.CellCursorIterator_hasNext_prog
                |         (initFBState [(0, .heapRef 0)] { cursorSteps := steps } jh) =
                |         some (.i32 (if spec.1 then 1 else 0), endSt) ∧
                |       fbGetField? endSt.jvmHeap 0 "mask" = some (.i64 spec.2.1) ∧
                |       fbGetField? endSt.jvmHeap 0 "x0" = some (.i64 spec.2.2.1) ∧
                |       fbGetField? endSt.jvmHeap 0 "y0" = some (.i64 spec.2.2.2)) ∧
                |    (let keys := (cells.map cellKeyOfModel).toArray
                |     let res := cellsFn keys
                |     let cornerOff := packIntOffset (keyCoordinateModel res.1) (keyCoordinateModel res.2.1)
                |     let expectedDag : FBVal :=
                |       match dagFn arId cornerOff (.macroCell res.2.2) with
                |       | some (outOff, ridB) => .ext (.pairVal (.boxedOffset outOff) (.boxedUInt ridB))
                |       | none => .null
                |     ∃ endSt,
                |       Jvm.runJvmRes fbHooks (27 * cells.length + 96)
                |         Algorithm.RealJvmBytecode.FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
                |         (initFBState [(0, .ext (.cellState cells none)), (1, .ext (.arena arId))]
                |           { internDagFn := dagFn, cellsToMacroCellFn := cellsFn }) =
                |         some (expectedDag, endSt) ∧
                |       endSt.jvmHeap.get? 0 = some (.longArray keys)) ∧
                |    (let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance allIterCls [])
                |     ∃ endSt,
                |       Jvm.runJvmRes fbHooks 20 Algorithm.RealJvmBytecode.AllCellsIterator_init_prog
                |         (initFBState [(0, .heapRef addr), (1, .ext (.arena arId)), (2, stk), (3, .i64 cnt)] {} jh) =
                |         some (.unit, endSt) ∧
                |       fbGetField? endSt.jvmHeap addr "arena" = some (.ext (.arena arId)) ∧
                |       fbGetField? endSt.jvmHeap addr "stack" = some stk ∧
                |       fbGetField? endSt.jvmHeap addr "expectedCount" = some (.boxedULong cnt)) ∧
                |    (let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc (.instance winIterCls [])
                |     ∃ endSt,
                |       Jvm.runJvmRes fbHooks 25 Algorithm.RealJvmBytecode.WindowCellsIterator_init_prog
                |         (initFBState
                |           [(0, .heapRef addr), (1, .ext (.arena arId)), (2, stk), (3, .ext (.intRect l t r b))]
                |           {} jh) =
                |         some (.unit, endSt) ∧
                |       fbGetField? endSt.jvmHeap addr "arena" = some (.ext (.arena arId)) ∧
                |       fbGetField? endSt.jvmHeap addr "stack" = some stk ∧
                |       fbGetField? endSt.jvmHeap addr "expectedCount" = some .null ∧
                |       fbGetField? endSt.jvmHeap addr "cellWindow" = some (.ext (.intRect l t r b))) ∧
                |    (let jhNode := fbIterNodeHeap allIterCls [] nwId neId swId seId
                |     ∃ endSt,
                |       Jvm.runJvmRes fbHooks 320 Algorithm.RealJvmBytecode.AllCellsIterator_step_prog
                |         (initFBState [(0, .heapRef 10)] {} jhNode) = some (.unit, endSt) ∧
                |       fbGetField? endSt.jvmHeap 10 "mask" = some (.i64 0) ∧
                |       fbGetField? endSt.jvmHeap 10 "stack" = some (.heapRef 18) ∧
                |       fbGetField? endSt.jvmHeap 11 "id" = some (.i32 nwId) ∧
                |       fbGetField? endSt.jvmHeap 14 "id" = some (.i32 seId)) ∧
                |    (let jhNode := fbIterNodeHeap winIterCls [("cellWindow", .ext (.intRect 0 0 64 64))]
                |       nwId neId swId seId
                |     ∃ endSt,
                |       Jvm.runJvmRes fbHooks 350 Algorithm.RealJvmBytecode.WindowCellsIterator_step_prog
                |         (initFBState [(0, .heapRef 10)] {} jhNode) = some (.unit, endSt) ∧
                |       fbGetField? endSt.jvmHeap 10 "mask" = some (.i64 0) ∧
                |       fbGetField? endSt.jvmHeap 10 "stack" = some (.heapRef 18) ∧
                |       fbGetField? endSt.jvmHeap 11 "id" = some (.i32 nwId) ∧
                |       fbGetField? endSt.jvmHeap 14 "id" = some (.i32 seId)) ∧
                |    (let jhL4A := fbIterL4Heap allIterCls []
                |     let jhL4W := fbIterL4Heap winIterCls [("cellWindow", .ext (.intRect 0 0 64 64))]
                |     (∃ endSt,
                |       Jvm.runJvmRes fbHooks 320 Algorithm.RealJvmBytecode.AllCellsIterator_step_prog
                |         (initFBState [(0, .heapRef 8)] {} jhL4A) = some (.unit, endSt) ∧
                |       fbGetField? endSt.jvmHeap 8 "stack" = some (.heapRef 16)) ∧
                |     (∃ endSt,
                |       Jvm.runJvmRes fbHooks 340 Algorithm.RealJvmBytecode.WindowCellsIterator_step_prog
                |         (initFBState [(0, .heapRef 8)] {} jhL4W) = some (.unit, endSt) ∧
                |       fbGetField? endSt.jvmHeap 8 "stack" = some (.heapRef 16))) := by
                |  have h1 : Algorithm.RealJvmBytecode.FlatHashLifeCellStateKt_cellKeyOf_prog =
                |      Algorithm.KotlinJvmBytecode.FlatHashLifeCellStateKt_cellKeyOf_prog := rfl
                |  have h2 : Algorithm.RealJvmBytecode.FlatHashLifeCellStateKt_keyCell_prog =
                |      Algorithm.KotlinJvmBytecode.FlatHashLifeCellStateKt_keyCell_prog := rfl
                |  have h3 : Algorithm.RealJvmBytecode.FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog =
                |      Algorithm.KotlinJvmBytecode.FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog :=
                |    rfl
                |  have h4 : Algorithm.RealJvmBytecode.CellCursorIterator_next_prog =
                |      Algorithm.KotlinJvmBytecode.CellCursorIterator_next_prog := rfl
                |  have h5 : Algorithm.RealJvmBytecode.FlatHashLifeCellStateKt_emitsAnyCellPastX_prog =
                |      Algorithm.KotlinJvmBytecode.FlatHashLifeCellStateKt_emitsAnyCellPastX_prog := rfl
                |  have h6 : Algorithm.RealJvmBytecode.FlatHashLifeCellStateKt_emitsAnyCellPastY_prog =
                |      Algorithm.KotlinJvmBytecode.FlatHashLifeCellStateKt_emitsAnyCellPastY_prog := rfl
                |  have h7 : Algorithm.RealJvmBytecode.CellCursorIterator_hasNext_prog =
                |      Algorithm.KotlinJvmBytecode.CellCursorIterator_hasNext_prog := rfl
                |  have h8 : Algorithm.RealJvmBytecode.FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog =
                |      Algorithm.KotlinJvmBytecode.FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog := rfl
                |  have h9 : Algorithm.RealJvmBytecode.AllCellsIterator_init_prog =
                |      Algorithm.KotlinJvmBytecode.AllCellsIterator_init_prog := rfl
                |  have h10 : Algorithm.RealJvmBytecode.WindowCellsIterator_init_prog =
                |      Algorithm.KotlinJvmBytecode.WindowCellsIterator_init_prog := rfl
                |  have h11 : Algorithm.RealJvmBytecode.AllCellsIterator_step_prog =
                |      Algorithm.KotlinJvmBytecode.AllCellsIterator_step_prog := rfl
                |  have h12 : Algorithm.RealJvmBytecode.WindowCellsIterator_step_prog =
                |      Algorithm.KotlinJvmBytecode.WindowCellsIterator_step_prog := rfl
                |  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
                |  refine ⟨flat_cellKeyOf_equiv off, flat_keyCell_equiv key,
                |    flat_emitsAnyCellPastX_stack_equiv arVal jhP hstat pAddr frames hok maskFn,
                |    flat_emitsAnyCellPastY_stack_equiv arVal jhP hstat pAddr frames hok maskFn,
                |    flat_state_fitsInIntRange_equiv arId off rid rfFn curFn pxFn pyFn,
                |    flat_cursor_next_clearsLowestBit_equiv mask x0 y0 cnt hmask leafFn,
                |    flat_cursor_next_empty_throws x0 y0 cnt sId useExp, ?_,
                |    flat_buildQuadtreeBottomUp_inductive_equiv arId cells hlen cellsFn dagFn,
                |    (flat_allCellsIterator_init_equiv arId stk cnt hstk).1,
                |    (flat_windowCellsIterator_init_equiv arId stk l t r b hstk).1,
                |    ?_, ?_, ?_⟩
                |  · cases useExp
                |    · exact flat_cursor_hasNext_inductive_equiv steps mask x0 y0 cnt done sId none (Or.inl rfl) 0
                |    · exact flat_cursor_hasNext_inductive_equiv steps mask x0 y0 cnt done sId (some cnt) (Or.inr rfl) 0
                |  · obtain ⟨⟨endSt, hr, hm, hs, _, hnw, _, _, hse⟩, _⟩ :=
                |      flat_allCellsIterator_step_node_equiv nwId neId swId seId
                |    exact ⟨endSt, hr, hm, hs, hnw, hse⟩
                |  · obtain ⟨endSt, hr, hm, hs, _, hnw, hse⟩ :=
                |      flat_windowCellsIterator_step_node_equiv nwId neId swId seId
                |    exact ⟨endSt, hr, hm, hs, hnw, hse⟩
                |  · refine ⟨?_, ?_⟩
                |    · obtain ⟨endSt, hr, _, hs, _, _, _, _⟩ := flat_allCellsIterator_step_l4_equiv
                |      exact ⟨endSt, hr, hs⟩
                |    · obtain ⟨endSt, hr, _, hs, _, _⟩ := flat_windowCellsIterator_step_l4_equiv
                |      exact ⟨endSt, hr, hs⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "algorithm",
            classResourcePath = "com/alexvanyo/composelife/model/FlatHashLifeCellState.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt.class",
                "com/alexvanyo/composelife/model/CellCursorIterator.class",
                "com/alexvanyo/composelife/model/AllCellsIterator.class",
                "com/alexvanyo/composelife/model/WindowCellsIterator.class",
                "com/alexvanyo/composelife/model/IdentityKey.class",
            ),
            realBytecodeNamespace = "Algorithm.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "FlatHashLifeCellStateKt_cellKeyOf_prog",
                "FlatHashLifeCellStateKt_keyCell_prog",
                "FlatHashLifeCellStateKt_emitsAnyCellPastX_prog",
                "FlatHashLifeCellStateKt_emitsAnyCellPastY_prog",
                "FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog",
                "FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog",
                "CellCursorIterator_hasNext_prog",
                "CellCursorIterator_next_prog",
                "AllCellsIterator_init_prog",
                "AllCellsIterator_step_prog",
                "WindowCellsIterator_init_prog",
                "WindowCellsIterator_step_prog",
            ),
            defaultImports = listOf(
                "models.FlatHashLifeBridgeModel",
                "theorems.FlatHashLifeBridgeModelTheorems",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.FlatHashLifeBridge",
                "proofs.KotlinJvmEquiv.FlatHashLifeIterators",
                "proofs.KotlinJvmEquiv.FlatHashLifePastBounds",
            ),
            defaultOpens = listOf(
                "Algorithm.KotlinModel",
                "Algorithm.KotlinJvmVerification",
            ),
        )
    }
}

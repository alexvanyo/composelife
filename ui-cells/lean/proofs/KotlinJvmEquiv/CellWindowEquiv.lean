/-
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
 -/

import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import ComposeJvmSemantics
import LeanDisplay
import ComposeLife.Algorithm.Model
import ComposeLife.UiCells.Contract
import models.ViewportMathModel
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.CellsRendererDisplayProofs

namespace UiCells.KotlinJvmVerification

open UiCells.KotlinJvmBytecode
open ComposeJvm
open ComposeJvm.Layout
open ComposeJvm.Display
open ComposeLife.Algorithm.Model
open ComposeLife.UiCells.Contract

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-!
# Formal JVM Bytecode Verification of `CellWindowKt` & Helpers

Covers all 32 lifted JVM programs across:
- `CellWindow` (6 methods including `<clinit>` and `defaultIsEditable$lambda$0`)
- `CellWindowInteractionStateKt` & `$CellWindowInteractionState$1` (4 methods)
- `CellWindowUiState$ImmutableCellWindowUiState$InteractableState` (4 methods)
- `CellWindowUiState$ImmutableCellWindowUiState$ThumbnailState` (4 methods)
- `CellWindowUiState$MutableState` (7 methods)
- `CellWindowKt` (7 methods: `getSelectedCellState`, `ThumbnailImmutableCellWindow`,
  `ImmutableCellWindow`, `MutableCellWindow`, and their 3 recompose lambdas)

Proves:
1. **Selection Crop Fidelity** over real lifted `CellWindowKt.getSelectedCellState` bytecode across
   all 4 sign quadrants (`width < 0` / `≥ 0`, `height < 0` / `≥ 0`) with exact coordinate preservation.
2. **Touch ↔ Render Coordinate Correspondence** uniting `CellWindowKt.getSelectedCellState`,
   `UiCells.Model.cellTileAtPixel` (floor-division tile hit-test matching `LineSegmentPath` /
   `InteractableCells`), `GridDraggableAnchors2d.closestAnchor` (`.round()` / `gridHandleClosest`
   with concrete distinguishing witness `0.6f → 1 ≠ 0 = floor(0.6f)`), and
   `CellsRendererDisplayProofs` (`LeanDisplay`) over real Canvas & SKSL renderer bytecode.
3. **Contract Discharge** of `ComposeLife.UiCells.Contract.CellWindowGetSelectedCellStateContract`.
-/

/-! ### Part 1: Pure Data Hooks for `CellWindow`, `CellWindowUiState`, `CellWindowInteractionStateKt`, & `getSelectedCellState` -/

private abbrev cwClsCellWindow : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindow"
private abbrev cwClsIntStateImpl : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowInteractionStateKt$CellWindowInteractionState$1"
private abbrev cwClsInteractableState : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowUiState$ImmutableCellWindowUiState$InteractableState"
private abbrev cwClsThumbnailState : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowUiState$ImmutableCellWindowUiState$ThumbnailState"
private abbrev cwClsMutableState : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowUiState$MutableState"
private abbrev cwClsFixedBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox"

inductive CwDataExt where
  | cellState (cells : List Coord)
  | coordList (cells : List Coord)
  | coordSet (cells : List Coord)
  | opaque (kind : String) (id : Nat)
  | uuidCompanion
  | uuid (n : Nat)
  | noSelection
  | lambda (target : String)
  deriving Repr, Inhabited

abbrev CwDataVal := Jvm.JvmVal CwDataExt

structure CwDataHeap where
  nextUuid : Nat := 1
  deriving Inhabited

abbrev CwDataState := Jvm.JvmState CwDataExt CwDataHeap

def initCwDataState (slots : List (Nat × CwDataVal))
    (hp : CwDataHeap := {}) (jh : Jvm.JvmHeap CwDataExt := {}) : CwDataState :=
  Jvm.initJvmState slots (.i32 0) hp jh

/-- Pack two signed 32-bit coordinates `(x, y)` into Compose's packed `IntOffset` `UInt64`. -/
def cwPackIntOffset (x y : Int32) : UInt64 :=
  (x.toUInt32.toUInt64 <<< 32) ||| y.toUInt32.toUInt64

private theorem cwPackIntOffset_hi (x y : Int32) :
    (cwPackIntOffset x y >>> (32 : UInt64)).toUInt32 = x.toUInt32 := by
  unfold cwPackIntOffset
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_ofNat, UInt32.toBitVec_toUInt64,
    BitVec.getLsbD_setWidth]
  have hsh : (32#64 % 64) = 32#64 := by decide
  rw [hsh]
  change (decide (i < 32) &&
      (((x.toUInt32.toBitVec.setWidth 64 <<< (32 : Nat)) |||
        y.toUInt32.toBitVec.setWidth 64) >>> (32 : Nat)).getLsbD i) =
    x.toUInt32.toBitVec.getLsbD i
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  have hi64 : i < 64 := by omega
  have hlt64 : 32 + i < 64 := by omega
  have hge32 : 32 ≤ 32 + i := by omega
  have hsub : 32 + i - 32 = i := by omega
  simp [hi, hi64, hlt64, hge32, hsub]

private theorem cwPackIntOffset_lo (x y : Int32) :
    (cwPackIntOffset x y).toUInt32 = y.toUInt32 := by
  unfold cwPackIntOffset
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_ofNat, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  have hsh : (32#64 % 64) = 32#64 := by decide
  rw [hsh]
  change (decide (i < 32) &&
      ((x.toUInt32.toBitVec.setWidth 64 <<< (32 : Nat)) |||
        y.toUInt32.toBitVec.setWidth 64).getLsbD i) =
    y.toUInt32.toBitVec.getLsbD i
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  have hlt64 : i < 64 := by omega
  simp [hi, hlt64]

private def cwDataIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/ui/cells/CellWindowInteractionStateKt$CellWindowInteractionState$1",
      "com/alexvanyo/composelife/ui/cells/CellWindowInteractionState" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def cwDataCheckCast (cls : String) (v : CwDataVal) : Option CwDataVal :=
  match cls, v with
  | "com/alexvanyo/composelife/model/GameOfLifeState", .ext (.opaque "MutableGameOfLifeState" _)
  | "com/alexvanyo/composelife/model/GameOfLifeState", .ext (.opaque "GameOfLifeState" _)
  | "com/alexvanyo/composelife/ui/cells/CellWindowInteractionState",
      .ext (.opaque "MutableCellWindowInteractionState" _)
  | "com/alexvanyo/composelife/ui/cells/CellWindowInteractionState",
      .ext (.opaque "CellWindowInteractionState" _) => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def cwDataMkHooks
    (runInvokeSpecial : CwDataState → String → String → String →
      Option (Option CwDataState ⊕ Option CwDataVal) := fun _ _ _ _ => none)
    (runInvokeStatic : CwDataState → String → String → String →
      Option (Option CwDataState ⊕ Option CwDataVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : CwDataState → String → String → String →
      Option (Option CwDataState ⊕ Option CwDataVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks CwDataExt CwDataHeap where
  isSubtypeOf := cwDataIsSubtypeOf
  checkCast := cwDataCheckCast
  resolveStatic st cls field _desc :=
    match cls with
    | "kotlin/uuid/Uuid" =>
      match field with
      | "Companion" => some (.ext .uuidCompanion)
      | _ => st.jvmHeap.getStatic? cls field
    | "com/alexvanyo/composelife/ui/cells/SelectionState$NoSelection" =>
      match field with
      | "INSTANCE" => some (.ext .noSelection)
      | _ => st.jvmHeap.getStatic? cls field
    | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Object" =>
        match method, st.stack with
        | "<init>", recv :: rest =>
          if recv.isRef && !recv.isNull then
            .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | _, _ => .inr none
      | "androidx/compose/ui/unit/IntRect" =>
        match method, st.stack with
        | "<init>", .i32 b :: .i32 r :: .i32 t :: .i32 l :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr
            (.instance "androidx/compose/ui/unit/IntRect"
              [("left", .i32 l), ("top", .i32 t), ("right", .i32 r), ("bottom", .i32 b)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
        match method, st.stack with
        | "<init>", valObj :: vId :: sId :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr
            (.instance "com/alexvanyo/composelife/sessionvalue/SessionValue"
              [("sessionId", sId), ("valueId", vId), ("value", valObj)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match runInvokeStatic st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "androidx/compose/ui/unit/Dp" =>
        match method, st.stack with
        | "constructor-impl", .f32 f :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/geometry/Offset" =>
        match method, st.stack with
        | "constructor-impl", .i64 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/unit/IntOffset" =>
        match method, st.stack with
        | "getX-impl", .i64 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (v >>> (32 : UInt64)).toUInt32 :: rest })
        | "getY-impl", .i64 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 v.toUInt32 :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/model/CellWindow" =>
        match method, st.stack with
        | "constructor-impl", rect :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rect :: rest })
        | _, _ => .inr none
      | "kotlin/collections/CollectionsKt" =>
        match method, st.stack with
        | "toSet", .ext (.coordList cs) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.coordSet cs) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/model/CellStateKt" =>
        match method, st.stack with
        | "CellState", .ext (.coordSet cs) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState cs) :: rest })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "kotlin/uuid/Uuid$Companion" =>
        match method, st.stack with
        | "random", .ext .uuidCompanion :: rest =>
          let n := st.heap.nextUuid
          .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid n) :: rest,
                               heap := { st.heap with nextUuid := n + 1 } })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/model/CellState" =>
        match method, st.stack with
        | "getAliveCellsInWindow-buPXSGY", rectRef :: .ext (.cellState board) :: rest =>
          match st.jvmHeap.readField? rectRef "left",
                st.jvmHeap.readField? rectRef "top",
                st.jvmHeap.readField? rectRef "right",
                st.jvmHeap.readField? rectRef "bottom" with
          | some (.i32 l), some (.i32 t), some (.i32 r), some (.i32 b) =>
            let cropped := board.filter fun c =>
              decide (l.toInt32.toInt ≤ c.1 ∧ c.1 < r.toInt32.toInt ∧
                      t.toInt32.toInt ≤ c.2 ∧ c.2 < b.toInt32.toInt)
            .inl (some { st with pc := st.pc + 1, stack := .ext (.coordList cropped) :: rest })
          | _, _, _, _ => .inr none
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeDynamic st bsm name _desc :=
    match bsm with
    | "LambdaMetafactory" =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name) :: st.stack })
    | _ => .inr none

def cwDataBaseHooks : Jvm.JvmHooks CwDataExt CwDataHeap := cwDataMkHooks

/-- Level-1 compositional hooks dispatching `CellWindow.<init>`,
    `CellWindowInteractionState$1.<init>`, `MutableState` getters, and `FixedSelectingBox` getters
    to their real lifted JVM bytecode programs. -/
def cwDataHooks1 : Jvm.JvmHooks CwDataExt CwDataHeap :=
  cwDataMkHooks
    (runInvokeSpecial := fun st cls method _desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellWindow" =>
        match method, st.stack with
        | "<init>", recv :: rest =>
          match Jvm.runJvmResFast cwDataBaseHooks 10 CellWindow_init_prog 0 CellWindow_init_prog
              (initCwDataState [(0, recv)] st.heap st.jvmHeap) with
          | some (.unit, endSt) =>
            some (.inl (some { st with pc := st.pc + 1, stack := rest,
                                       jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
          | _ => some (.inr none)
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellWindowInteractionStateKt$CellWindowInteractionState$1" =>
        match method, st.stack with
        | "<init>", sel :: vp :: recv :: rest =>
          match Jvm.runJvmResFast cwDataBaseHooks 15
              CellWindowInteractionStateKt_CellWindowInteractionState_1_init_prog 0
              CellWindowInteractionStateKt_CellWindowInteractionState_1_init_prog
              (initCwDataState [(0, recv), (1, vp), (2, sel)] st.heap st.jvmHeap) with
          | some (.unit, endSt) =>
            some (.inl (some { st with pc := st.pc + 1, stack := rest,
                                       jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
          | _ => some (.inr none)
        | _, _ => none
      | _ => none)
    (runInvokeVirtual := fun st cls method _desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellWindowUiState$MutableState" =>
        match method, st.stack with
        | "getGameOfLifeState", recv :: rest =>
          match Jvm.runJvmResFast cwDataBaseHooks 10
              CellWindowUiState_MutableState_getGameOfLifeState_prog 0
              CellWindowUiState_MutableState_getGameOfLifeState_prog
              (initCwDataState [(0, recv)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                       jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
          | _ => some (.inr none)
        | "getCellWindowInteractionState", recv :: rest =>
          match Jvm.runJvmResFast cwDataBaseHooks 10
              CellWindowUiState_MutableState_getCellWindowInteractionState_prog 0
              CellWindowUiState_MutableState_getCellWindowInteractionState_prog
              (initCwDataState [(0, recv)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                       jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
          | _ => some (.inr none)
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox" =>
        match method, st.stack with
        | "getWidth", recv :: rest =>
          match Jvm.runJvmResFast cwDataBaseHooks 10
              SelectionState_SelectingBox_FixedSelectingBox_getWidth_prog 0
              SelectionState_SelectingBox_FixedSelectingBox_getWidth_prog
              (initCwDataState [(0, recv)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                       jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
          | _ => some (.inr none)
        | "getHeight", recv :: rest =>
          match Jvm.runJvmResFast cwDataBaseHooks 10
              SelectionState_SelectingBox_FixedSelectingBox_getHeight_prog 0
              SelectionState_SelectingBox_FixedSelectingBox_getHeight_prog
              (initCwDataState [(0, recv)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                       jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
          | _ => some (.inr none)
        | "getTopLeft-nOcc-ac", recv :: rest =>
          match Jvm.runJvmResFast cwDataBaseHooks 10
              SelectionState_SelectingBox_FixedSelectingBox_getTopLeft_prog 0
              SelectionState_SelectingBox_FixedSelectingBox_getTopLeft_prog
              (initCwDataState [(0, recv)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                       jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
          | _ => some (.inr none)
        | _, _ => none
      | _ => none)

/-- Level-2 compositional hooks dispatching `CellWindowInteractionStateKt.CellWindowInteractionState`
    to its real lifted JVM bytecode program. -/
def cwDataHooks2 : Jvm.JvmHooks CwDataExt CwDataHeap :=
  cwDataMkHooks
    (runInvokeStatic := fun st cls method _desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellWindowInteractionStateKt" =>
        match method, st.stack with
        | "CellWindowInteractionState", sel :: vp :: rest =>
          match Jvm.runJvmResFast cwDataHooks1 25
              CellWindowInteractionStateKt_CellWindowInteractionState_prog 0
              CellWindowInteractionStateKt_CellWindowInteractionState_prog
              (initCwDataState [(0, vp), (1, sel)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                       jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
          | _ => some (.inr none)
        | _, _ => none
      | _ => none)

/-! ### Part 2: Bytecode Equivalence for `CellWindow` (6 methods) -/

theorem cellWindow_init_equiv :
    let jh0 : Jvm.JvmHeap CwDataExt := { objects := #[.instance cwClsCellWindow []] }
    ∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 10 CellWindow_init_prog
        (initCwDataState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) := by
  jvm_prove

def cwHalfOffsetPacked : UInt64 :=
  let b := (Float32.ofBits 1056964608).toBits
  (UInt64.ofBitVec (b.toBitVec.signExtend 64) <<< (32 : UInt64)) |||
    (UInt64.ofBitVec (b.toBitVec.signExtend 64) &&& (4294967295 : UInt64))

theorem cellWindow_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cwDataHooks1 60 CellWindow_clinit_prog (initCwDataState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? cwClsCellWindow "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? cwClsCellWindow "defaultIsEditable" =
        some (.ext (.lambda "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CellWindow.defaultIsEditable$lambda$0:(ZF)Z")) ∧
      endSt.jvmHeap.getStatic? cwClsCellWindow "defaultCellDpSize" =
        some (.f32 (Jvm.i32ToFloat32 48)) ∧
      endSt.jvmHeap.getStatic? cwClsCellWindow "defaultCenterOffset" =
        some (.i64 cwHalfOffsetPacked) := by
  jvm_prove

theorem cellWindow_getters_equiv (dp : Float32) (off : UInt64) (fnName : String) :
    let jh0 : Jvm.JvmHeap CwDataExt :=
      { statics := [
          (cwClsCellWindow, "defaultIsEditable", .ext (.lambda fnName)),
          (cwClsCellWindow, "defaultCellDpSize", .f32 dp),
          (cwClsCellWindow, "defaultCenterOffset", .i64 off)] }
    (∃ endSt, Jvm.runJvmRes cwDataBaseHooks 10 CellWindow_getDefaultIsEditable_prog
        (initCwDataState [(0, .heapRef 0)] {} jh0) = some (.ext (.lambda fnName), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes cwDataBaseHooks 10 CellWindow_getDefaultCellDpSize_prog
        (initCwDataState [(0, .heapRef 0)] {} jh0) = some (.f32 dp, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes cwDataBaseHooks 10 CellWindow_getDefaultCenterOffset_prog
        (initCwDataState [(0, .heapRef 0)] {} jh0) = some (.i64 off, endSt)) := by
  jvm_prove

private theorem cw_stepUntil_proj {Ext Heap α : Type}
    (hooks : Jvm.JvmHooks Ext Heap)
    (stopPc fuel : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (instrs : List Jvm.JvmInstr)
    (st : Jvm.JvmState Ext Heap)
    (rem : Nat) (nextStack : List (Jvm.JvmVal Ext))
    (nextJvmHeap : Jvm.JvmHeap Ext) (nextHeap : Heap)
    (proj : (Nat → Jvm.JvmVal Ext) → α) (expected : α)
    (hProj :
      (Jvm.stepFastUntil hooks stopPc fuel prog pc instrs st).map (fun (r, is, s) =>
        (r, is, s.pc, s.stack, s.jvmHeap, s.heap, proj s.locals)) =
      some (rem, prog.drop stopPc, stopPc, nextStack, nextJvmHeap, nextHeap, expected)) :
    ∃ locs',
      Jvm.runJvmResFast hooks fuel prog pc instrs st =
        Jvm.runJvmResFast hooks rem prog stopPc (prog.drop stopPc)
          ⟨stopPc, nextStack, locs', nextJvmHeap, nextHeap⟩ ∧
      proj locs' = expected := by
  cases h : Jvm.stepFastUntil hooks stopPc fuel prog pc instrs st with
  | none => simp [h] at hProj
  | some p =>
    rcases p with ⟨r, is, s⟩
    rcases s with ⟨spc, sstk, slocs, sjh, shp⟩
    simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
    rcases hProj with ⟨hr, his, hpc, hstk, hjh, hhp, hP⟩
    have hrun := Jvm.runJvmResFast_of_stepFastUntil hooks stopPc fuel prog pc instrs st _ _ _ h
    subst hr his hpc hstk hjh hhp
    exact ⟨slocs, hrun, hP⟩

private theorem cw_finish_proj {Ext Heap α : Type}
    (hooks : Jvm.JvmHooks Ext Heap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (instrs : List Jvm.JvmInstr)
    (st : Jvm.JvmState Ext Heap)
    (retVal : Jvm.JvmVal Ext) (proj : Jvm.JvmState Ext Heap → α) (expected : α)
    (hProj :
      (Jvm.runJvmResFast hooks fuel prog pc instrs st).map (fun (v, s) => (v, proj s)) =
      some (retVal, expected)) :
    ∃ endSt,
      Jvm.runJvmResFast hooks fuel prog pc instrs st = some (retVal, endSt) ∧
      proj endSt = expected := by
  cases h : Jvm.runJvmResFast hooks fuel prog pc instrs st with
  | none => simp [h] at hProj
  | some p =>
    rcases p with ⟨v, s⟩
    simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
    rcases hProj with ⟨rfl, hP⟩
    exact ⟨s, rfl, hP⟩

private theorem cw_runJvmResFast_fcmpl {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {f pc : Nat} {prog rest : List Jvm.JvmInstr} {va vb : Float32} {srest : List (Jvm.JvmVal Ext)}
    {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap} {res : UInt32}
    (h : (if vb < va then (1 : UInt32) else if va == vb then 0 else 4294967295) = res) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.fcmpl :: rest) ⟨pc, .f32 vb :: .f32 va :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, .i32 res :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp)
    (by unfold Jvm.stepInstr; simp [Jvm.JvmVal.asF32?, h]) rfl

private theorem cw_runJvmResFast_ifge_branch {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {f1 pc target : Nat} {prog rest : List Jvm.JvmInstr} {x : UInt32} {srest : List (Jvm.JvmVal Ext)}
    {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap}
    (h : (0#32).sle x.toBitVec = true) :
    Jvm.runJvmResFast hooks (f1 + 1) prog pc (.ifge target :: rest) ⟨pc, .i32 x :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons hooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem cw_runJvmResFast_ifge_fallthrough {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {f1 pc target : Nat} {prog rest : List Jvm.JvmInstr} {x : UInt32} {srest : List (Jvm.JvmVal Ext)}
    {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap}
    (h : (0#32).sle x.toBitVec = false) :
    Jvm.runJvmResFast hooks (f1 + 1) prog pc (.ifge target :: rest) ⟨pc, .i32 x :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons hooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

/-- Exact behavioral theorem for `CellWindow.defaultIsEditable`:
    returns `true` (`.i32 1`) iff `!isGesturing ∧ (1.0f < scale ∨ scale == 1.0f)`
    (rejecting NaN and `scale < 1.0f`, matching JVM `fcmpl` + `iflt`). -/
theorem cellWindow_defaultIsEditable_equiv (isGesturing : Bool) (scale : Float32) :
    let gestI32 : UInt32 := if isGesturing then 1 else 0
    let oneF : Float32 := Float32.ofBits 1065353216
    let expected : UInt32 :=
      if !isGesturing && (oneF < scale || scale == oneF) then 1 else 0
    ∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 15 CellWindow_defaultIsEditable_lambda_0_prog
        (initCwDataState [(0, .i32 gestI32), (1, .f32 scale)]) = some (.i32 expected, endSt) := by
  dsimp only
  cases isGesturing
  · have ⟨locs4, hStep4, _⟩ := cw_stepUntil_proj cwDataBaseHooks 4 15
      CellWindow_defaultIsEditable_lambda_0_prog 0 CellWindow_defaultIsEditable_lambda_0_prog
      (initCwDataState [(0, .i32 0), (1, .f32 scale)])
      11 [.f32 (Float32.ofBits 1065353216), .f32 scale] {} {} (fun _ => ()) () (by jvm_rfl)
    by_cases hlt : Float32.ofBits 1065353216 < scale
    · simp only [hlt, decide_true, Bool.not_false, Bool.true_or, Bool.and_true,
        Bool.false_eq_true, ↓reduceIte]
      have hFcmp := cw_runJvmResFast_fcmpl cwDataBaseHooks (f := 10) (pc := 4)
        (prog := CellWindow_defaultIsEditable_lambda_0_prog)
        (rest := CellWindow_defaultIsEditable_lambda_0_prog.drop 5)
        (va := scale) (vb := Float32.ofBits 1065353216) (srest := [])
        (locs := locs4) (jh := {}) (hp := {}) (res := 1) (by simp [hlt])
      have ⟨endSt, hFin, _⟩ := cw_finish_proj cwDataBaseHooks 10
        CellWindow_defaultIsEditable_lambda_0_prog 5
        (CellWindow_defaultIsEditable_lambda_0_prog.drop 5)
        ⟨5, [.i32 1], locs4, {}, {}⟩ (.i32 1) (fun _ => ()) () (by jvm_rfl)
      exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 cwDataBaseHooks 15
        CellWindow_defaultIsEditable_lambda_0_prog _ _ rfl (hStep4.trans (hFcmp.trans hFin))⟩
    · cases heq : (scale == Float32.ofBits 1065353216)
      · simp only [hlt, decide_false, Bool.not_false, Bool.or_self, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        have hFcmp := cw_runJvmResFast_fcmpl cwDataBaseHooks (f := 10) (pc := 4)
          (prog := CellWindow_defaultIsEditable_lambda_0_prog)
          (rest := CellWindow_defaultIsEditable_lambda_0_prog.drop 5)
          (va := scale) (vb := Float32.ofBits 1065353216) (srest := [])
          (locs := locs4) (jh := {}) (hp := {}) (res := 4294967295) (by simp [hlt, heq])
        have ⟨endSt, hFin, _⟩ := cw_finish_proj cwDataBaseHooks 10
          CellWindow_defaultIsEditable_lambda_0_prog 5
          (CellWindow_defaultIsEditable_lambda_0_prog.drop 5)
          ⟨5, [.i32 4294967295], locs4, {}, {}⟩ (.i32 0) (fun _ => ()) () (by jvm_rfl)
        exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 cwDataBaseHooks 15
          CellWindow_defaultIsEditable_lambda_0_prog _ _ rfl (hStep4.trans (hFcmp.trans hFin))⟩
      · simp only [hlt, decide_false, Bool.not_false, Bool.false_or, Bool.and_true,
          Bool.false_eq_true, ↓reduceIte]
        have hFcmp := cw_runJvmResFast_fcmpl cwDataBaseHooks (f := 10) (pc := 4)
          (prog := CellWindow_defaultIsEditable_lambda_0_prog)
          (rest := CellWindow_defaultIsEditable_lambda_0_prog.drop 5)
          (va := scale) (vb := Float32.ofBits 1065353216) (srest := [])
          (locs := locs4) (jh := {}) (hp := {}) (res := 0) (by simp [hlt, heq])
        have ⟨endSt, hFin, _⟩ := cw_finish_proj cwDataBaseHooks 10
          CellWindow_defaultIsEditable_lambda_0_prog 5
          (CellWindow_defaultIsEditable_lambda_0_prog.drop 5)
          ⟨5, [.i32 0], locs4, {}, {}⟩ (.i32 1) (fun _ => ()) () (by jvm_rfl)
        exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 cwDataBaseHooks 15
          CellWindow_defaultIsEditable_lambda_0_prog _ _ rfl (hStep4.trans (hFcmp.trans hFin))⟩
  · jvm_prove

/-! ### Part 3: Bytecode Equivalence for `CellWindowInteractionStateKt` & `CellWindowUiState` (19 methods) -/

theorem cellWindowInteractionState_1_equiv (vpId selId : Nat) :
    let jh0 : Jvm.JvmHeap CwDataExt := { objects := #[.instance cwClsIntStateImpl []] }
    let jh1 : Jvm.JvmHeap CwDataExt :=
      { objects := #[.instance cwClsIntStateImpl
          [("viewportInteractionConfig", .ext (.opaque "ViewportConfig" vpId)),
           ("selectionSessionState", .ext (.opaque "SessionValue" selId))]] }
    (∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 15 CellWindowInteractionStateKt_CellWindowInteractionState_1_init_prog
        (initCwDataState [(0, .heapRef 0),
          (1, .ext (.opaque "ViewportConfig" vpId)),
          (2, .ext (.opaque "SessionValue" selId))] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "viewportInteractionConfig" =
        some (.ext (.opaque "ViewportConfig" vpId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "selectionSessionState" =
        some (.ext (.opaque "SessionValue" selId))) ∧
    (∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 10
        CellWindowInteractionStateKt_CellWindowInteractionState_1_getViewportInteractionConfig_prog
        (initCwDataState [(0, .heapRef 0)] {} jh1) =
        some (.ext (.opaque "ViewportConfig" vpId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 10
        CellWindowInteractionStateKt_CellWindowInteractionState_1_getSelectionSessionState_prog
        (initCwDataState [(0, .heapRef 0)] {} jh1) =
        some (.ext (.opaque "SessionValue" selId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes cwDataHooks1 25 CellWindowInteractionStateKt_CellWindowInteractionState_prog
        (initCwDataState [(0, .ext (.opaque "ViewportConfig" vpId)),
          (1, .ext (.opaque "SessionValue" selId))]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "viewportInteractionConfig" =
        some (.ext (.opaque "ViewportConfig" vpId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "selectionSessionState" =
        some (.ext (.opaque "SessionValue" selId))) := by
  jvm_prove

theorem cellWindowUiState_interactableState_equiv (gsId isId : Nat) :
    let jh0 : Jvm.JvmHeap CwDataExt := { objects := #[.instance cwClsInteractableState []] }
    let jh1 : Jvm.JvmHeap CwDataExt :=
      { objects := #[.instance cwClsInteractableState
          [("gameOfLifeState", .ext (.opaque "GameOfLifeState" gsId)),
           ("cellWindowInteractionState", .ext (.opaque "CellWindowInteractionState" isId))]] }
    (∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 20
        CellWindowUiState_ImmutableCellWindowUiState_InteractableState_init_prog
        (initCwDataState [(0, .heapRef 0),
          (1, .ext (.opaque "GameOfLifeState" gsId)),
          (2, .ext (.opaque "CellWindowInteractionState" isId))] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "gameOfLifeState" =
        some (.ext (.opaque "GameOfLifeState" gsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cellWindowInteractionState" =
        some (.ext (.opaque "CellWindowInteractionState" isId))) ∧
    (∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 10
        CellWindowUiState_ImmutableCellWindowUiState_InteractableState_getGameOfLifeState_prog
        (initCwDataState [(0, .heapRef 0)] {} jh1) =
        some (.ext (.opaque "GameOfLifeState" gsId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 10
        CellWindowUiState_ImmutableCellWindowUiState_InteractableState_getCellWindowInteractionState_prog
        (initCwDataState [(0, .heapRef 0)] {} jh1) =
        some (.ext (.opaque "CellWindowInteractionState" isId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 5
        CellWindowUiState_ImmutableCellWindowUiState_InteractableState_clinit_prog
        (initCwDataState []) = some (.unit, endSt)) := by
  jvm_prove

theorem cellWindowUiState_thumbnailState_equiv (gsId vpId : Nat) :
    let jh0 : Jvm.JvmHeap CwDataExt := { objects := #[.instance cwClsThumbnailState []] }
    let jh1 : Jvm.JvmHeap CwDataExt :=
      { objects := #[.instance cwClsThumbnailState
          [("gameOfLifeState", .ext (.opaque "GameOfLifeState" gsId)),
           ("cellWindowInteractionState", .ext (.opaque "CellWindowInteractionState" vpId))]] }
    (∃ endSt,
      Jvm.runJvmRes cwDataHooks2 40
        CellWindowUiState_ImmutableCellWindowUiState_ThumbnailState_init_prog
        (initCwDataState [(0, .heapRef 0),
          (1, .ext (.opaque "GameOfLifeState" gsId)),
          (2, .ext (.opaque "ViewportConfig" vpId))] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "gameOfLifeState" =
        some (.ext (.opaque "GameOfLifeState" gsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cellWindowInteractionState" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "viewportInteractionConfig" =
        some (.ext (.opaque "ViewportConfig" vpId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "selectionSessionState" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.ext .noSelection)) ∧
    (∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 10
        CellWindowUiState_ImmutableCellWindowUiState_ThumbnailState_getGameOfLifeState_prog
        (initCwDataState [(0, .heapRef 0)] {} jh1) =
        some (.ext (.opaque "GameOfLifeState" gsId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 10
        CellWindowUiState_ImmutableCellWindowUiState_ThumbnailState_getCellWindowInteractionState_prog
        (initCwDataState [(0, .heapRef 0)] {} jh1) =
        some (.ext (.opaque "CellWindowInteractionState" vpId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 5
        CellWindowUiState_ImmutableCellWindowUiState_ThumbnailState_clinit_prog
        (initCwDataState []) = some (.unit, endSt)) := by
  jvm_prove

theorem cellWindowUiState_mutableState_equiv (gsId isId : Nat) (fnName : String) :
    let jh0 : Jvm.JvmHeap CwDataExt := { objects := #[.instance cwClsMutableState []] }
    let jh1 : Jvm.JvmHeap CwDataExt :=
      { objects := #[.instance cwClsMutableState
          [("gameOfLifeState", .ext (.opaque "MutableGameOfLifeState" gsId)),
           ("cellWindowInteractionState", .ext (.opaque "MutableCellWindowInteractionState" isId)),
           ("isEditable", .ext (.lambda fnName))]] }
    (∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 25 CellWindowUiState_MutableState_init_prog
        (initCwDataState [(0, .heapRef 0),
          (1, .ext (.opaque "MutableGameOfLifeState" gsId)),
          (2, .ext (.opaque "MutableCellWindowInteractionState" isId)),
          (3, .ext (.lambda fnName))] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "gameOfLifeState" =
        some (.ext (.opaque "MutableGameOfLifeState" gsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cellWindowInteractionState" =
        some (.ext (.opaque "MutableCellWindowInteractionState" isId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "isEditable" = some (.ext (.lambda fnName))) ∧
    (∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 10 CellWindowUiState_MutableState_getGameOfLifeState_prog
        (initCwDataState [(0, .heapRef 0)] {} jh1) =
        some (.ext (.opaque "MutableGameOfLifeState" gsId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 10 CellWindowUiState_MutableState_getCellWindowInteractionState_prog
        (initCwDataState [(0, .heapRef 0)] {} jh1) =
        some (.ext (.opaque "MutableCellWindowInteractionState" isId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 10 CellWindowUiState_MutableState_isEditable_prog
        (initCwDataState [(0, .heapRef 0)] {} jh1) = some (.ext (.lambda fnName), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes cwDataHooks1 15 CellWindowUiState_MutableState_getGameOfLifeState_1_prog
        (initCwDataState [(0, .heapRef 0)] {} jh1) =
        some (.ext (.opaque "MutableGameOfLifeState" gsId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes cwDataHooks1 15 CellWindowUiState_MutableState_getCellWindowInteractionState_1_prog
        (initCwDataState [(0, .heapRef 0)] {} jh1) =
        some (.ext (.opaque "MutableCellWindowInteractionState" isId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes cwDataBaseHooks 5 CellWindowUiState_MutableState_clinit_prog
        (initCwDataState []) = some (.unit, endSt)) := by
  jvm_prove

/-! ### Part 4: Strong Behavioral Theorem 1 — Selection Crop Fidelity (`CellWindowKt.getSelectedCellState`) -/

private theorem int32_toInt_add_of_bounds (a b : Int32)
    (hLo : (-2147483648 : Int) ≤ a.toInt + b.toInt)
    (hHi : a.toInt + b.toInt ≤ 2147483647) :
    (a.toUInt32 + b.toUInt32).toInt32.toInt = a.toInt + b.toInt := by
  have h1 : (a.toUInt32 + b.toUInt32).toInt32 = a + b := by
    apply Int32.toBitVec_inj.mp
    simp
  rw [h1, Int32.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem int32_toInt_add1_of_bounds (a : Int32)
    (hLo : (-2147483648 : Int) ≤ a.toInt + 1)
    (hHi : a.toInt + 1 ≤ 2147483647) :
    (a.toUInt32 + (1 : UInt32)).toInt32.toInt = a.toInt + 1 := by
  simpa using int32_toInt_add_of_bounds a (1 : Int32) hLo hHi

private theorem int32_toInt_add_add1_of_bounds (a b : Int32)
    (hLo : (-2147483648 : Int) ≤ a.toInt + b.toInt + 1)
    (hHi : a.toInt + b.toInt + 1 ≤ 2147483647) :
    (a.toUInt32 + b.toUInt32 + (1 : UInt32)).toInt32.toInt = a.toInt + b.toInt + 1 := by
  have h1 : (a.toUInt32 + b.toUInt32 + (1 : UInt32)).toInt32 = a + b + (1 : Int32) := by
    apply Int32.toBitVec_inj.mp
    simp
  rw [h1]
  have hbv : (a + b + (1 : Int32)).toBitVec = BitVec.ofInt 32 (a.toInt + b.toInt + 1) := by
    simp only [Int32.toBitVec_add, BitVec.ofInt_add]
    have ha : BitVec.ofInt 32 a.toInt = a.toBitVec := BitVec.ofInt_toInt
    have hb : BitVec.ofInt 32 b.toInt = b.toBitVec := BitVec.ofInt_toInt
    rw [ha, hb]
    rfl
  rw [Int32.toInt, hbv, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem zero_sle_toUInt32_iff (x : Int32) :
    (0#32).sle x.toUInt32.toBitVec = decide (0 ≤ x.toInt) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.sle_iff_toInt_le, decide_eq_true_eq]
  have h0 : (0#32).toInt = 0 := by decide
  rw [h0]
  have hx : x.toUInt32.toBitVec.toInt = x.toInt := rfl
  rw [hx]

private def cwSelLocs12 (board : List Coord) (rest : Nat → CwDataVal) : Nat → CwDataVal
  | 0 => .ext (.cellState board)
  | 1 => .heapRef 0
  | k => rest k

private def cwSelLocs46 (board : List Coord) (l r : UInt32) (rest : Nat → CwDataVal) : Nat → CwDataVal
  | 0 => .ext (.cellState board)
  | 1 => .heapRef 0
  | 2 => .i32 l
  | 3 => .i32 r
  | k => rest k

private theorem cellWindow_getSelectedCellState_core
    (board : List Coord) (topLeft : UInt64) (wU hU : UInt32) (bW bH : Bool)
    (hsleW : (0#32).sle wU.toBitVec = bW) (hsleH : (0#32).sle hU.toBitVec = bH) :
    let tx := (topLeft >>> (32 : UInt64)).toUInt32
    let ty := topLeft.toUInt32
    let l : UInt32 := if !bW then tx + wU + 1 else tx
    let r : UInt32 := if !bW then tx + 1 else tx + wU
    let t : UInt32 := if !bH then ty + hU + 1 else ty
    let b : UInt32 := if !bH then ty + 1 else ty + hU
    let cropped := board.filter fun c =>
      decide (l.toInt32.toInt ≤ c.1 ∧ c.1 < r.toInt32.toInt ∧
              t.toInt32.toInt ≤ c.2 ∧ c.2 < b.toInt32.toInt)
    let jh0 : Jvm.JvmHeap CwDataExt :=
      { objects := #[.instance cwClsFixedBox
          [("topLeft", .i64 topLeft), ("width", .i32 wU), ("height", .i32 hU)]] }
    ∃ endSt,
      Jvm.runJvmRes cwDataHooks1 120 CellWindowKt_getSelectedCellState_prog
        (initCwDataState [(0, .ext (.cellState board)), (1, .heapRef 0)] {} jh0) =
          some (.ext (.cellState cropped), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "left" = some (.i32 l) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "top" = some (.i32 t) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "right" = some (.i32 r) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "bottom" = some (.i32 b) := by
  intro tx ty l r t b cropped jh0
  -- Stage 1: PC 0 → PC 12 (`.ifge 29` on `wU`).
  have ⟨locs12, h0_12, hL12⟩ := cw_stepUntil_proj cwDataHooks1 12 120
    CellWindowKt_getSelectedCellState_prog 0 CellWindowKt_getSelectedCellState_prog
    (initCwDataState [(0, .ext (.cellState board)), (1, .heapRef 0)] {} jh0)
    108 [.i32 wU] jh0 {} (fun lc => (lc 0, lc 1)) (.ext (.cellState board), .heapRef 0) (by jvm_rfl)
  simp only [Prod.mk.injEq] at hL12
  have hLoc12Eq : locs12 = cwSelLocs12 board locs12 := by
    funext k; match k with | 0 => exact hL12.1 | 1 => exact hL12.2 | _ + 2 => rfl
  rw [hLoc12Eq] at h0_12
  -- Stage 2: Branch at PC 12 on `bW`, step to PC 46 (`.ifge 63` on `hU`).
  have h12_46 : ∃ rem46 locs46,
      rem46 ≥ 60 ∧
      Jvm.runJvmResFast cwDataHooks1 108 CellWindowKt_getSelectedCellState_prog 12
        (CellWindowKt_getSelectedCellState_prog.drop 12)
        ⟨12, [.i32 wU], cwSelLocs12 board locs12, jh0, {}⟩ =
      Jvm.runJvmResFast cwDataHooks1 rem46 CellWindowKt_getSelectedCellState_prog 46
        (CellWindowKt_getSelectedCellState_prog.drop 46)
        ⟨46, [.i32 hU], cwSelLocs46 board l r locs46, jh0, {}⟩ := by
    cases bW
    · have hBr := cw_runJvmResFast_ifge_fallthrough cwDataHooks1 (f1 := 107) (pc := 12) (target := 29)
        (prog := CellWindowKt_getSelectedCellState_prog)
        (rest := CellWindowKt_getSelectedCellState_prog.drop 13)
        (x := wU) (srest := []) (locs := cwSelLocs12 board locs12) (jh := jh0) (hp := {}) hsleW
      have ⟨locs46, hStep, hL46⟩ := cw_stepUntil_proj cwDataHooks1 46 107
        CellWindowKt_getSelectedCellState_prog 13 (CellWindowKt_getSelectedCellState_prog.drop 13)
        ⟨13, [], cwSelLocs12 board locs12, jh0, {}⟩
        85 [.i32 hU] jh0 {} (fun lc => (lc 0, lc 1, lc 2, lc 3))
        (.ext (.cellState board), .heapRef 0, .i32 (tx + wU + 1), .i32 (tx + 1)) (by jvm_rfl)
      simp only [Prod.mk.injEq] at hL46
      have hLoc46Eq : locs46 = cwSelLocs46 board (tx + wU + 1) (tx + 1) locs46 := by
        funext k; match k with
        | 0 => exact hL46.1 | 1 => exact hL46.2.1 | 2 => exact hL46.2.2.1
        | 3 => exact hL46.2.2.2 | _ + 4 => rfl
      rw [hLoc46Eq] at hStep
      exact ⟨85, locs46, by omega, hBr.trans hStep⟩
    · have hBr := cw_runJvmResFast_ifge_branch cwDataHooks1 (f1 := 107) (pc := 12) (target := 29)
        (prog := CellWindowKt_getSelectedCellState_prog)
        (rest := CellWindowKt_getSelectedCellState_prog.drop 13)
        (x := wU) (srest := []) (locs := cwSelLocs12 board locs12) (jh := jh0) (hp := {}) hsleW
      have ⟨locs46, hStep, hL46⟩ := cw_stepUntil_proj cwDataHooks1 46 107
        CellWindowKt_getSelectedCellState_prog 29 (CellWindowKt_getSelectedCellState_prog.drop 29)
        ⟨29, [], cwSelLocs12 board locs12, jh0, {}⟩
        90 [.i32 hU] jh0 {} (fun lc => (lc 0, lc 1, lc 2, lc 3))
        (.ext (.cellState board), .heapRef 0, .i32 tx, .i32 (tx + wU)) (by jvm_rfl)
      simp only [Prod.mk.injEq] at hL46
      have hLoc46Eq : locs46 = cwSelLocs46 board tx (tx + wU) locs46 := by
        funext k; match k with
        | 0 => exact hL46.1 | 1 => exact hL46.2.1 | 2 => exact hL46.2.2.1
        | 3 => exact hL46.2.2.2 | _ + 4 => rfl
      rw [hLoc46Eq] at hStep
      exact ⟨90, locs46, by omega, hBr.trans hStep⟩
  rcases h12_46 with ⟨rem46, locs46, hRemGe, hStep46⟩
  -- Stage 3: Branch at PC 46 on `bH` and finish via `cw_finish_proj`.
  obtain ⟨kFuel, rfl⟩ : ∃ k, rem46 = k + 60 := ⟨rem46 - 60, by omega⟩
  have hFinAll : ∃ endSt,
      Jvm.runJvmResFast cwDataHooks1 (kFuel + 60) CellWindowKt_getSelectedCellState_prog 46
        (CellWindowKt_getSelectedCellState_prog.drop 46)
        ⟨46, [.i32 hU], cwSelLocs46 board l r locs46, jh0, {}⟩ =
      some (.ext (.cellState cropped), endSt) ∧
      (endSt.jvmHeap.readField? (.heapRef 1) "left",
       endSt.jvmHeap.readField? (.heapRef 1) "top",
       endSt.jvmHeap.readField? (.heapRef 1) "right",
       endSt.jvmHeap.readField? (.heapRef 1) "bottom") =
      (some (.i32 l), some (.i32 t), some (.i32 r), some (.i32 b)) := by
    let fProj : CwDataState →
        Option CwDataVal × Option CwDataVal × Option CwDataVal × Option CwDataVal :=
      fun s => (s.jvmHeap.readField? (.heapRef 1) "left",
                s.jvmHeap.readField? (.heapRef 1) "top",
                s.jvmHeap.readField? (.heapRef 1) "right",
                s.jvmHeap.readField? (.heapRef 1) "bottom")
    cases bH
    · have hBr := cw_runJvmResFast_ifge_fallthrough cwDataHooks1 (f1 := kFuel + 59) (pc := 46) (target := 63)
        (prog := CellWindowKt_getSelectedCellState_prog)
        (rest := CellWindowKt_getSelectedCellState_prog.drop 47)
        (x := hU) (srest := []) (locs := cwSelLocs46 board l r locs46) (jh := jh0) (hp := {}) hsleH
      have ⟨endSt, hFin, hP⟩ := cw_finish_proj cwDataHooks1 (kFuel + 59)
        CellWindowKt_getSelectedCellState_prog 47 (CellWindowKt_getSelectedCellState_prog.drop 47)
        ⟨47, [], cwSelLocs46 board l r locs46, jh0, {}⟩
        (.ext (.cellState cropped)) fProj
        (some (.i32 l), some (.i32 (ty + hU + 1)), some (.i32 r), some (.i32 (ty + 1))) (by jvm_rfl)
      exact ⟨endSt, hBr.trans hFin, hP⟩
    · have hBr := cw_runJvmResFast_ifge_branch cwDataHooks1 (f1 := kFuel + 59) (pc := 46) (target := 63)
        (prog := CellWindowKt_getSelectedCellState_prog)
        (rest := CellWindowKt_getSelectedCellState_prog.drop 47)
        (x := hU) (srest := []) (locs := cwSelLocs46 board l r locs46) (jh := jh0) (hp := {}) hsleH
      have ⟨endSt, hFin, hP⟩ := cw_finish_proj cwDataHooks1 (kFuel + 59)
        CellWindowKt_getSelectedCellState_prog 63 (CellWindowKt_getSelectedCellState_prog.drop 63)
        ⟨63, [], cwSelLocs46 board l r locs46, jh0, {}⟩
        (.ext (.cellState cropped)) fProj
        (some (.i32 l), some (.i32 ty), some (.i32 r), some (.i32 (ty + hU))) (by jvm_rfl)
      exact ⟨endSt, hBr.trans hFin, hP⟩
  rcases hFinAll with ⟨endSt, hFin, hFlds⟩
  simp only [Prod.mk.injEq] at hFlds
  exact ⟨endSt,
    Jvm.runJvmRes_of_runJvmResFast0 cwDataHooks1 120 CellWindowKt_getSelectedCellState_prog _ _ rfl
      (h0_12.trans (hStep46.trans hFin)),
    hFlds.1, hFlds.2.1, hFlds.2.2.1, hFlds.2.2.2⟩

/-- Exact U32-level bytecode semantics of `CellWindowKt.getSelectedCellState` across all 4 sign
    quadrants (`w < 0` vs `w ≥ 0`, `h < 0` vs `h ≥ 0`): constructs the exact `IntRect(l, t, r, b)`,
    calls `CellState.getAliveCellsInWindow`, converts to `Set`, and wraps in `CellState`. -/
theorem cellWindow_getSelectedCellState_u32_equiv
    (board : List Coord) (tlX tlY w h : Int32) :
    let l : UInt32 := if w.toInt < 0 then tlX.toUInt32 + w.toUInt32 + 1 else tlX.toUInt32
    let r : UInt32 := if w.toInt < 0 then tlX.toUInt32 + 1 else tlX.toUInt32 + w.toUInt32
    let t : UInt32 := if h.toInt < 0 then tlY.toUInt32 + h.toUInt32 + 1 else tlY.toUInt32
    let b : UInt32 := if h.toInt < 0 then tlY.toUInt32 + 1 else tlY.toUInt32 + h.toUInt32
    let cropped := board.filter fun c =>
      decide (l.toInt32.toInt ≤ c.1 ∧ c.1 < r.toInt32.toInt ∧
              t.toInt32.toInt ≤ c.2 ∧ c.2 < b.toInt32.toInt)
    let jh0 : Jvm.JvmHeap CwDataExt :=
      { objects := #[.instance cwClsFixedBox
          [("topLeft", .i64 (cwPackIntOffset tlX tlY)),
           ("width", .i32 w.toUInt32),
           ("height", .i32 h.toUInt32)]] }
    ∃ endSt,
      Jvm.runJvmRes cwDataHooks1 120 CellWindowKt_getSelectedCellState_prog
        (initCwDataState [(0, .ext (.cellState board)), (1, .heapRef 0)] {} jh0) =
          some (.ext (.cellState cropped), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "left" = some (.i32 l) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "top" = some (.i32 t) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "right" = some (.i32 r) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "bottom" = some (.i32 b) := by
  have hiX := cwPackIntOffset_hi tlX tlY
  have hiY := cwPackIntOffset_lo tlX tlY
  by_cases hw : w.toInt < 0 <;> by_cases hh : h.toInt < 0
  · have hsleW : (0#32).sle w.toUInt32.toBitVec = false := by
      rw [zero_sle_toUInt32_iff]; exact decide_eq_false (by omega)
    have hsleH : (0#32).sle h.toUInt32.toBitVec = false := by
      rw [zero_sle_toUInt32_iff]; exact decide_eq_false (by omega)
    have hRes := cellWindow_getSelectedCellState_core board (cwPackIntOffset tlX tlY)
      w.toUInt32 h.toUInt32 false false hsleW hsleH
    dsimp only at hRes
    rw [hiX, hiY] at hRes
    simpa [hw, hh] using hRes
  · have hsleW : (0#32).sle w.toUInt32.toBitVec = false := by
      rw [zero_sle_toUInt32_iff]; exact decide_eq_false (by omega)
    have hsleH : (0#32).sle h.toUInt32.toBitVec = true := by
      rw [zero_sle_toUInt32_iff]; exact decide_eq_true (by omega)
    have hRes := cellWindow_getSelectedCellState_core board (cwPackIntOffset tlX tlY)
      w.toUInt32 h.toUInt32 false true hsleW hsleH
    dsimp only at hRes
    rw [hiX, hiY] at hRes
    simpa [hw, hh] using hRes
  · have hsleW : (0#32).sle w.toUInt32.toBitVec = true := by
      rw [zero_sle_toUInt32_iff]; exact decide_eq_true (by omega)
    have hsleH : (0#32).sle h.toUInt32.toBitVec = false := by
      rw [zero_sle_toUInt32_iff]; exact decide_eq_false (by omega)
    have hRes := cellWindow_getSelectedCellState_core board (cwPackIntOffset tlX tlY)
      w.toUInt32 h.toUInt32 true false hsleW hsleH
    dsimp only at hRes
    rw [hiX, hiY] at hRes
    simpa [hw, hh] using hRes
  · have hsleW : (0#32).sle w.toUInt32.toBitVec = true := by
      rw [zero_sle_toUInt32_iff]; exact decide_eq_true (by omega)
    have hsleH : (0#32).sle h.toUInt32.toBitVec = true := by
      rw [zero_sle_toUInt32_iff]; exact decide_eq_true (by omega)
    have hRes := cellWindow_getSelectedCellState_core board (cwPackIntOffset tlX tlY)
      w.toUInt32 h.toUInt32 true true hsleW hsleH
    dsimp only at hRes
    rw [hiX, hiY] at hRes
    simpa [hw, hh] using hRes

/-- **Selection Crop Fidelity (`cellWindow_getSelectedCellState_crop_fidelity`)**:
    Executing the real lifted `CellWindowKt.getSelectedCellState` JVM bytecode on ANY `board` and
    non-overflowing `FixedSelectingBox(topLeft = (tlX, tlY), width = w, height = h)` returns a
    cropped `CellState` whose characteristic grid `gridOfCells` equals the exact intersection of
    `board` with `inNormalizedFixedBox tlX.toInt tlY.toInt w.toInt h.toInt` (preserving world
    coordinates verbatim without shift). -/
theorem cellWindow_getSelectedCellState_crop_fidelity
    (board : List Coord) (tlX tlY w h : Int32)
    (hx1 : (-2147483648 : Int) ≤ tlX.toInt + w.toInt + 1 ∧ tlX.toInt + w.toInt + 1 ≤ 2147483647)
    (hx2 : (-2147483648 : Int) ≤ tlX.toInt + 1 ∧ tlX.toInt + 1 ≤ 2147483647)
    (hx3 : (-2147483648 : Int) ≤ tlX.toInt + w.toInt ∧ tlX.toInt + w.toInt ≤ 2147483647)
    (hy1 : (-2147483648 : Int) ≤ tlY.toInt + h.toInt + 1 ∧ tlY.toInt + h.toInt + 1 ≤ 2147483647)
    (hy2 : (-2147483648 : Int) ≤ tlY.toInt + 1 ∧ tlY.toInt + 1 ≤ 2147483647)
    (hy3 : (-2147483648 : Int) ≤ tlY.toInt + h.toInt ∧ tlY.toInt + h.toInt ≤ 2147483647) :
    let jh0 : Jvm.JvmHeap CwDataExt :=
      { objects := #[.instance cwClsFixedBox
          [("topLeft", .i64 (cwPackIntOffset tlX tlY)),
           ("width", .i32 w.toUInt32),
           ("height", .i32 h.toUInt32)]] }
    ∃ cropped endSt,
      Jvm.runJvmRes cwDataHooks1 120 CellWindowKt_getSelectedCellState_prog
        (initCwDataState [(0, .ext (.cellState board)), (1, .heapRef 0)] {} jh0) =
          some (.ext (.cellState cropped), endSt) ∧
      ∀ c : Coord,
        gridOfCells cropped c =
          (gridOfCells board c && inNormalizedFixedBox tlX.toInt tlY.toInt w.toInt h.toInt c) := by
  have ⟨endSt, hRun, _, _, _, _⟩ := cellWindow_getSelectedCellState_u32_equiv board tlX tlY w h
  refine ⟨_, endSt, hRun, ?_⟩
  intro c
  unfold gridOfCells inNormalizedFixedBox fixedBoxNormalizedBounds
  have hlEq : (if w.toInt < 0 then tlX.toUInt32 + w.toUInt32 + 1 else tlX.toUInt32).toInt32.toInt =
      if w.toInt < 0 then tlX.toInt + w.toInt + 1 else tlX.toInt := by
    by_cases hw : w.toInt < 0
    · simp only [hw, ↓reduceIte]
      exact int32_toInt_add_add1_of_bounds tlX w hx1.1 hx1.2
    · simp only [hw, ↓reduceIte]
      exact congrArg Int32.toInt (Int32.toInt32_toUInt32 tlX)
  have hrEq : (if w.toInt < 0 then tlX.toUInt32 + 1 else tlX.toUInt32 + w.toUInt32).toInt32.toInt =
      if w.toInt < 0 then tlX.toInt + 1 else tlX.toInt + w.toInt := by
    by_cases hw : w.toInt < 0
    · simp only [hw, ↓reduceIte]
      exact int32_toInt_add1_of_bounds tlX hx2.1 hx2.2
    · simp only [hw, ↓reduceIte]
      exact int32_toInt_add_of_bounds tlX w hx3.1 hx3.2
  have htEq : (if h.toInt < 0 then tlY.toUInt32 + h.toUInt32 + 1 else tlY.toUInt32).toInt32.toInt =
      if h.toInt < 0 then tlY.toInt + h.toInt + 1 else tlY.toInt := by
    by_cases hh : h.toInt < 0
    · simp only [hh, ↓reduceIte]
      exact int32_toInt_add_add1_of_bounds tlY h hy1.1 hy1.2
    · simp only [hh, ↓reduceIte]
      exact congrArg Int32.toInt (Int32.toInt32_toUInt32 tlY)
  have hbEq : (if h.toInt < 0 then tlY.toUInt32 + 1 else tlY.toUInt32 + h.toUInt32).toInt32.toInt =
      if h.toInt < 0 then tlY.toInt + 1 else tlY.toInt + h.toInt := by
    by_cases hh : h.toInt < 0
    · simp only [hh, ↓reduceIte]
      exact int32_toInt_add1_of_bounds tlY hy2.1 hy2.2
    · simp only [hh, ↓reduceIte]
      exact int32_toInt_add_of_bounds tlY h hy3.1 hy3.2
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  rw [hlEq, hrEq, htEq, hbEq]

/-- Discharges `ComposeLife.UiCells.Contract.CellWindowGetSelectedCellStateContract` directly
    against the real lifted `CellWindowKt_getSelectedCellState_prog` JVM bytecode. -/
theorem cellWindowGetSelectedCellState_satisfies_contract :
    CellWindowGetSelectedCellStateContract
      (fun (v : CwDataVal) => match v with | .ext (.cellState cs) => some cs | _ => none)
      (fun board tlX tlY w h =>
        let jh0 : Jvm.JvmHeap CwDataExt :=
          { objects := #[.instance cwClsFixedBox
              [("topLeft", .i64 (cwPackIntOffset tlX tlY)),
               ("width", .i32 w.toUInt32),
               ("height", .i32 h.toUInt32)]] }
        (Jvm.runJvmRes cwDataHooks1 120 CellWindowKt_getSelectedCellState_prog
          (initCwDataState [(0, .ext (.cellState board)), (1, .heapRef 0)] {} jh0)).map Prod.fst) := by
  intro board tlX tlY w h hx1 hx2 hx3 hy1 hy2 hy3
  have ⟨cropped, endSt, hRun, hGrid⟩ :=
    cellWindow_getSelectedCellState_crop_fidelity board tlX tlY w h hx1 hx2 hx3 hy1 hy2 hy3
  exact ⟨.ext (.cellState cropped), cropped, by simp [hRun], rfl, hGrid⟩

/-! ### Part 5: Strong Behavioral Theorem 2 — Touch ↔ Render Coordinate Correspondence -/

/-- Exact integer viewport inverse lemma: for any pixel `(px, py)` inside rendered tile
    `spec.tileRect cx cy` with `spec.cellSizePx > 0`, floor division `(px - originX) / cellSizePx`
    (`UiCells.Model.cellTileAtPixel`, matching `LineSegmentPath.cellIntersections()` /
    `InteractableCells` / `LeanDisplay`) recovers the exact cell `(cx, cy)`.
    Note: `GridDraggableAnchors2d.closestAnchor` uses Kotlin `.round()` (`gridHandleClosest` /
    `offsetRoundToIntOffset?`), NOT floor division — see
    `cellWindow_gridDraggableAnchors2d_closestAnchor_rounds_not_floors` below! -/
theorem touch_pixel_recovers_rendered_cell
    (spec : Display.CellGridRenderSpec) (hPos : 0 < spec.cellSizePx)
    (cx cy px py : Int)
    (hTile : (spec.tileRect cx cy).containsPoint px py) :
    UiCells.Model.cellTileAtPixel 0 spec.cellSizePx (px - spec.originX) = cx ∧
    UiCells.Model.cellTileAtPixel 0 spec.cellSizePx (py - spec.originY) = cy := by
  unfold UiCells.Model.cellTileAtPixel Display.CellGridRenderSpec.tileRect LayoutRect.containsPoint at *
  dsimp only at hTile
  rcases hTile with ⟨hxLo, hxHi, hyLo, hyHi⟩
  have hdxLo : cx * spec.cellSizePx ≤ px - spec.originX := by omega
  have hdxHi : px - spec.originX < (cx + 1) * spec.cellSizePx := by
    have : (cx + 1) * spec.cellSizePx = cx * spec.cellSizePx + spec.cellSizePx := by
      rw [Int.add_mul, Int.one_mul]
    omega
  have hdyLo : cy * spec.cellSizePx ≤ py - spec.originY := by omega
  have hdyHi : py - spec.originY < (cy + 1) * spec.cellSizePx := by
    have : (cy + 1) * spec.cellSizePx = cy * spec.cellSizePx + spec.cellSizePx := by
      rw [Int.add_mul, Int.one_mul]
    omega
  constructor
  · have hq : (px - spec.originX) / spec.cellSizePx = cx := by
      have h1 : cx ≤ (px - spec.originX) / spec.cellSizePx :=
        (Int.le_ediv_iff_mul_le hPos).mpr hdxLo
      have h2 : (px - spec.originX) / spec.cellSizePx < cx + 1 :=
        (Int.ediv_lt_iff_lt_mul hPos).mpr hdxHi
      omega
    omega
  · have hq : (py - spec.originY) / spec.cellSizePx = cy := by
      have h1 : cy ≤ (py - spec.originY) / spec.cellSizePx :=
        (Int.le_ediv_iff_mul_le hPos).mpr hdyLo
      have h2 : (py - spec.originY) / spec.cellSizePx < cy + 1 :=
        (Int.ediv_lt_iff_lt_mul hPos).mpr hdyHi
      omega
    omega

private abbrev cwClsGridAnchors : String :=
  "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d"

private def cwPackFloatOffset (x y : Float32) : UInt64 :=
  (x.toBits.toUInt64 <<< 32) ||| y.toBits.toUInt64

/-- Faithful IEEE-754 rounding hooks for `GridDraggableAnchors2d.closestAnchor` in `CellWindowEquiv`
    (exact `Offset.div-tuRUvjQ`, exact `IntOffsetKt.round-k-4lQ0M` via
    `UiCells.Model.offsetRoundToIntOffset?` failing closed on NaN, and exact `IntOffset.plus-qkQi6aY`). -/
def cwGridAnchorRoundingHooks (winTopLeft : UInt64) : Jvm.JvmHooks CwDataExt CwDataHeap where
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/geometry/Offset", "div-tuRUvjQ", "(JF)J", .f32 s :: .i64 off :: rest =>
      let ox := Float32.ofBits (off >>> 32).toUInt32
      let oy := Float32.ofBits off.toUInt32
      .inl (some { st with pc := st.pc + 1, stack := .i64 (cwPackFloatOffset (ox / s) (oy / s)) :: rest })
    | "androidx/compose/ui/unit/IntOffsetKt", "round-k-4lQ0M", "(J)J", .i64 off :: rest =>
      match UiCells.Model.offsetRoundToIntOffset? off with
      | some rounded => .inl (some { st with pc := st.pc + 1, stack := .i64 rounded :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/CellWindow", "getTopLeft-nOcc-ac",
        "(Landroidx/compose/ui/unit/IntRect;)J", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := .i64 winTopLeft :: rest })
      else .inr none
    | "androidx/compose/ui/unit/IntOffset", "plus-qkQi6aY", "(JJ)J", .i64 b :: .i64 a :: rest =>
      let ax := (a >>> 32).toUInt32.toInt32
      let ay := a.toUInt32.toInt32
      let bx := (b >>> 32).toUInt32.toInt32
      let by_ := b.toUInt32.toInt32
      .inl (some { st with pc := st.pc + 1, stack := .i64 (cwPackIntOffset (ax + bx) (ay + by_)) :: rest })
    | _, _, _, _ => .inr none

/-- **W3-C4 Distinguishing Witness (`cellWindow_gridDraggableAnchors2d_closestAnchor_rounds_not_floors`)**:
    Executes REAL lifted `GridDraggableAnchors2d_closestAnchor_prog` bytecode under faithful
    IEEE-754 rounding (`UiCells.Model.offsetRoundToIntOffset?`, matching Kotlin `.round()` /
    `MathKt.roundToInt`):
    1. `(6.0f, 6.0f) / 10.0f = (0.6f, 0.6f)` with `winTopLeft = (0, 0)` rounds to `IntOffset(1, 1)`
       (`gridHandleClosest 0 10 6 = 1`), whereas floor-division `cellTileAtPixel 0 10 6 = 0`!
    2. `(-4.0f, 16.0f) / 10.0f = (-0.4f, 1.6f)` with `winTopLeft = (2, -1)` rounds to
       `IntOffset(2, 1)` (`(gridHandleClosest 2 10 (-4), gridHandleClosest (-1) 10 16)`),
       whereas floor-division `(cellTileAtPixel 2 10 (-4), cellTileAtPixel (-1) 10 16) = (1, 0)`! -/
theorem cellWindow_gridDraggableAnchors2d_closestAnchor_rounds_not_floors :
    let tenF : Float32 := Float32.ofBits 0x41200000   -- 10.0f
    let jh0 : Jvm.JvmHeap CwDataExt :=
      { objects := #[.instance cwClsGridAnchors
          [("scaledCellPixelSize", .f32 tenF), ("cellWindow", .allocRef "W")]] }
    let pos06 := cwPackFloatOffset (Float32.ofBits 0x40c00000) (Float32.ofBits 0x40c00000)
    let posM04_16 := cwPackFloatOffset (Float32.ofBits 0xc0800000) (Float32.ofBits 0x41800000)
    Jvm.runJvm (cwGridAnchorRoundingHooks (cwPackIntOffset 0 0)) 25 GridDraggableAnchors2d_closestAnchor_prog
      (initCwDataState [(0, .heapRef 0), (1, .i64 pos06)] {} jh0) =
        some (.i64 (cwPackIntOffset 1 1)) ∧
    UiCells.Model.gridHandleClosest 0 10 6 = 1 ∧
    UiCells.Model.cellTileAtPixel 0 10 6 = 0 ∧
    UiCells.Model.gridHandleClosest 0 10 6 ≠ UiCells.Model.cellTileAtPixel 0 10 6 ∧
    Jvm.runJvm (cwGridAnchorRoundingHooks (cwPackIntOffset 2 (-1))) 25 GridDraggableAnchors2d_closestAnchor_prog
      (initCwDataState [(0, .heapRef 0), (1, .i64 posM04_16)] {} jh0) =
        some (.i64 (cwPackIntOffset 2 1)) ∧
    UiCells.Model.gridHandleClosest 2 10 (-4) = 2 ∧
    UiCells.Model.gridHandleClosest (-1) 10 16 = 1 ∧
    UiCells.Model.cellTileAtPixel 2 10 (-4) = 1 ∧
    UiCells.Model.cellTileAtPixel (-1) 10 16 = 0 :=
  ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩

private abbrev cwSkslLam401Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt.SKSLNonInteractableCells_LZQHP4Q$lambda$4$0$1:(Landroidx/compose/ui/graphics/ShaderBrush;Landroidx/compose/ui/graphics/drawscope/ContentDrawScope;)Lkotlin/Unit;"

/-- **Touch ↔ Render Coordinate Correspondence (`touch_crop_matches_rendered_cell`)**:
    Unites ComposeLife's REAL lifted JVM bytecode for:
    - `CellWindowKt.getSelectedCellState` (1×1 `FixedSelectingBox` crop at world cell `(cwL + cx, cwT + cy)`)
    - `CanvasNonInteractableCellsKt` (`Canvas` renderer via `LeanDisplay`)
    - `SKSLNonInteractableCellsKt` (`SKSL` renderer via `LeanDisplay`, over valid even-parity &
      interior in-window domain)
    - `UiCells.Model.cellTileAtPixel` (floor-division tile hit-test matching `LineSegmentPath` /
      `InteractableCells`, distinct from `GridDraggableAnchors2d.closestAnchor` rounding)

    Proves that for ANY well-formed `Display.CellGridRenderSpec` with even `(cellSizePx - sizePx)`
    parity, live cell grid `cells`, and window-relative cell `(cx, cy) ∈ [0, windowW) × [0, windowH)`:
    1. Tapping ANY pixel `(px, py)` inside `spec.tileRect cx cy` maps back to exact cell `(cx, cy)`
       via floor division `cellTileAtPixel`.
    2. Cropping a 1×1 `FixedSelectingBox` at `(cwL + cx, cwT + cy)` via real
       `CellWindowKt.getSelectedCellState` bytecode yields a `CellState` where `(cwL + cx, cwT + cy)`
       is alive iff `cells cx cy = true` (and every other cell is dead).
    3. If `cells cx cy = true`, BOTH real Canvas and SKSL bytecode render `spec.aliveColor` at the
       tile center pixel `(sr.left + spec.sizePx / 2, sr.top + spec.sizePx / 2)`.
    4. If `cells cx cy = false`, BOTH real Canvas and SKSL bytecode render `spec.deadColor` at EVERY
       pixel `(px, py)` inside `spec.tileRect cx cy`. -/
theorem touch_crop_matches_rendered_cell
    (q : CellDispQuantizer) (spec : Display.CellGridRenderSpec)
    (hwf : spec.WellFormed)
    (hEvenParity : (spec.cellSizePx - spec.sizePx) % 2 = 0)
    (cells : Int → Int → Bool)
    (aliveColor deadColor : UInt64) (cwL cwT : UInt32)
    (cellPx sf cf : Float32) (vpSize pixelOff : UInt64)
    (hq : CellDispExactQuantizer q spec aliveColor deadColor cellPx sf cf vpSize pixelOff)
    (hw32 : spec.windowW < 2 ^ 32) (hh32 : spec.windowH < 2 ^ 32)
    (hLen32 : (cellDispAliveCoords spec.windowW spec.windowH cells).length < 2 ^ 32)
    (cx cy : Nat) (hcx : cx < spec.windowW) (hcy : cy < spec.windowH)
    (cellX cellY : Int32)
    (hCellX : cellX.toInt = cwL.toInt32.toInt + (cx : Int))
    (hCellY : cellY.toInt = cwT.toInt32.toInt + (cy : Int))
    (hCellXBounds : (-2147483648 : Int) ≤ cellX.toInt ∧ cellX.toInt + 2 ≤ 2147483647)
    (hCellYBounds : (-2147483648 : Int) ≤ cellY.toInt ∧ cellY.toInt + 2 ≤ 2147483647) :
    let cwR := cwL + UInt32.ofNat spec.windowW
    let cwB := cwT + UInt32.ofNat spec.windowH
    let coords := cellDispAliveCoords spec.windowW spec.windowH cells
    let board : List Coord := coords.map fun (x, y) =>
      (cwL.toInt32.toInt + (x : Int), cwT.toInt32.toInt + (y : Int))
    let maskCoords := coords.map fun (x, y) => (UInt32.ofNat x, UInt32.ofNat y)
    let canvasInitHp : CellDispHeap :=
      { user :=
        { canvasOriginX := spec.originX
          canvasOriginY := spec.originY
          canvasWindowRect := spec.windowRect
          aliveCells := cellDispAliveIntOffsets cwL cwT spec.windowW spec.windowH cells } }
    let skslInitHp : CellDispHeap :=
      { user :=
        { aliveCells := cellDispAliveIntOffsets cwL cwT spec.windowW spec.windowH cells } }
    let cropJh0 : Jvm.JvmHeap CwDataExt :=
      { objects := #[.instance cwClsFixedBox
          [("topLeft", .i64 (cwPackIntOffset cellX cellY)),
           ("width", .i32 1),
           ("height", .i32 1)]] }
    ∃ cropped cropEndSt canvasEndSt skslCacheEndSt skslDrawEndSt,
      Jvm.runJvmRes cwDataHooks1 120 CellWindowKt_getSelectedCellState_prog
        (initCwDataState [(0, .ext (.cellState board)), (1, .heapRef 0)] {} cropJh0) =
          some (.ext (.cellState cropped), cropEndSt) ∧
      Jvm.runJvmRes (cellDispCanvasHooks q) 30
        CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_2_0_prog
        (initComposeState
          [(0, .ext (.user (.handle "GameState" 0))),
           (1, .i64 aliveColor), (3, .i64 deadColor),
           (5, .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))),
           (6, .f32 cellPx),
           (7, .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0))),
           (8, .ext .drawScope)]
          canvasInitHp) = some (.ext .unitObj, canvasEndSt) ∧
      Jvm.runJvmRes (cellDispSkslHooks q) (220 + 50 * coords.length)
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog
        (initComposeState
          [(0, .ext (.user (.handle "RuntimeShaderBuilder" 1))),
           (1, .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0))),
           (2, .i64 aliveColor), (4, .i64 deadColor),
           (6, .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))),
           (7, .i64 pixelOff), (9, .f32 cellPx),
           (10, .ext (.user (.u32Quad "SkiaBitmap" (cwR - cwL) (cwB - cwT) 0 0))),
           (11, .ext (.user (.handle "GameState" 0))),
           (12, .ext (.user (.boxedI64 "CacheDrawScope" vpSize)))]
          skslInitHp) =
        some (.ext (.user (.tagged "DrawResult" cwSkslLam401Sig)), skslCacheEndSt) ∧
      Jvm.runJvmRes (cellDispSkslHooks q) 30
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_1_prog
        (initComposeState
          [(0, .ext (.user (.shaderBrush spec maskCoords))),
           (1, .ext (.user (.sentinel "ContentDrawScope")))]) =
        some (.ext .unitObj, skslDrawEndSt) ∧
      -- (1) Touch-to-cell inverse: every pixel in `tileRect cx cy` maps to `(cx, cy)` via floor division
      (∀ px py : Int, (spec.tileRect cx cy).containsPoint px py →
        UiCells.Model.cellTileAtPixel 0 spec.cellSizePx (px - spec.originX) = cx ∧
        UiCells.Model.cellTileAtPixel 0 spec.cellSizePx (py - spec.originY) = cy) ∧
      -- (2) Crop matches cell liveness at `(cellX, cellY)` and excludes all other coordinates
      gridOfCells cropped (cellX.toInt, cellY.toInt) = cells cx cy ∧
      (∀ c : Coord, c ≠ (cellX.toInt, cellY.toInt) → gridOfCells cropped c = false) ∧
      -- (3) Alive cell center pixel renders `aliveColor` in both Canvas & SKSL iff cropped cell is alive
      (gridOfCells cropped (cellX.toInt, cellY.toInt) = true →
        let sr := spec.shapeRect cx cy
        let px := sr.left + spec.sizePx / 2
        let py := sr.top + spec.sizePx / 2
        Display.evalDrawCmds px py spec.deadColor canvasEndSt.heap.user.displayCmds = spec.aliveColor ∧
        Display.evalDrawCmds px py spec.deadColor skslDrawEndSt.heap.user.displayCmds = spec.aliveColor) ∧
      -- (4) Dead cell renders `deadColor` across its entire tile in both Canvas & SKSL iff cropped cell is dead
      (gridOfCells cropped (cellX.toInt, cellY.toInt) = false →
        ∀ px py : Int, (spec.tileRect cx cy).containsPoint px py →
          Display.evalDrawCmds px py spec.deadColor canvasEndSt.heap.user.displayCmds = spec.deadColor ∧
          Display.evalDrawCmds px py spec.deadColor skslDrawEndSt.heap.user.displayCmds = spec.deadColor) := by
  intro cwR cwB coords board maskCoords canvasInitHp skslInitHp cropJh0
  have hOne : (1 : Int32).toInt = 1 := by decide
  have ⟨cropped, cropEndSt, hCropRun, hCropGrid⟩ :=
    cellWindow_getSelectedCellState_crop_fidelity board cellX cellY (1 : Int32) (1 : Int32)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ⟨canvasEndSt, skslCacheEndSt, skslDrawEndSt,
        hCanvasRun, hSkslCacheRun, hSkslDrawRun, _, hAliveRender, hDeadRender, _⟩ :=
    cellsRenderer_zero_bleed_and_clip_containment q spec hwf hEvenParity cells aliveColor deadColor cwL cwT
      cellPx sf cf vpSize pixelOff hq hw32 hh32 hLen32 spec.windowRect
  have hBoardAt : gridOfCells board (cellX.toInt, cellY.toInt) = cells cx cy := by
    unfold gridOfCells board coords cellDispAliveCoords
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, List.mem_map, List.mem_filter, List.mem_flatMap,
      List.mem_range]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨y', hy', x', hx', hxy⟩, halive⟩, heq⟩
      cases hxy
      have hxEq : x = cx := by
        have := congrArg Prod.fst heq
        dsimp only at this
        omega
      have hyEq : y = cy := by
        have := congrArg Prod.snd heq
        dsimp only at this
        omega
      subst hxEq; subst hyEq
      exact halive
    · intro halive
      refine ⟨(cx, cy), ⟨⟨cy, hcy, cx, hcx, rfl⟩, halive⟩, ?_⟩
      exact Prod.ext hCellX.symm hCellY.symm
  have hInAt : inNormalizedFixedBox cellX.toInt cellY.toInt (1 : Int32).toInt (1 : Int32).toInt
      (cellX.toInt, cellY.toInt) = true := by
    unfold inNormalizedFixedBox fixedBoxNormalizedBounds
    rw [hOne]
    simp only [decide_eq_true_eq]
    omega
  have hCropAt : gridOfCells cropped (cellX.toInt, cellY.toInt) = cells cx cy := by
    rw [hCropGrid, hBoardAt, hInAt, Bool.and_true]
  refine ⟨cropped, cropEndSt, canvasEndSt, skslCacheEndSt, skslDrawEndSt,
          hCropRun, hCanvasRun, hSkslCacheRun, hSkslDrawRun, ?_, hCropAt, ?_, ?_, ?_⟩
  · intro px py hTile
    exact touch_pixel_recovers_rendered_cell spec hwf.cellSize_pos cx cy px py hTile
  · intro c hne
    rw [hCropGrid]
    have hOut : inNormalizedFixedBox cellX.toInt cellY.toInt (1 : Int32).toInt (1 : Int32).toInt c = false := by
      unfold inNormalizedFixedBox fixedBoxNormalizedBounds
      rw [hOne]
      simp only [decide_eq_false_iff_not]
      intro ⟨h1, h2, h3, h4⟩
      apply hne
      exact Prod.ext (by omega) (by omega)
    rw [hOut, Bool.and_false]
  · intro halive
    rw [hCropAt] at halive
    exact hAliveRender cx cy hcx hcy halive
  · intro hdead px py hTile
    rw [hCropAt] at hdead
    exact hDeadRender cx cy px py hcx hcy hTile hdead

/-! ### Part 6: Bytecode Equivalence for `CellWindowKt` Composables & Recompose Lambdas (6 methods) -/

inductive CwUiUserExt where
  | cellWindowImpl (id : Nat)
  | gameState (id : Nat)
  | mutableGameState (id : Nat)
  | viewportConfig (id : Nat)
  | interactionState (id : Nat)
  | mutableInteractionState (id : Nat)
  | isEditableFn (id : Nat)
  | cellWindowObj
  | uiState (kind : String) (gsId : Nat) (auxId : Nat) (fnId : Option Nat)
  deriving DecidableEq, Repr, Inhabited

structure CwUiUserHeap where
  lastCellWindowCall : Option (String × Nat × Nat × Option Nat × Float32 × UInt64 × Bool × List ModAttr) := none
  deriving Inhabited

abbrev CwUiExt := ComposeExt CwUiUserExt
abbrev CwUiHeap := ComposeHeap CwUiUserExt CwUiUserHeap
abbrev CwUiVal := Jvm.JvmVal CwUiExt

private def cwUiRefEq? : CwUiUserExt → CwUiUserExt → Option Bool
  | .cellWindowImpl a, .cellWindowImpl b => some (a == b)
  | .gameState a, .gameState b => some (a == b)
  | .mutableGameState a, .mutableGameState b => some (a == b)
  | .viewportConfig a, .viewportConfig b => some (a == b)
  | .interactionState a, .interactionState b => some (a == b)
  | .mutableInteractionState a, .mutableInteractionState b => some (a == b)
  | .isEditableFn a, .isEditableFn b => some (a == b)
  | .cellWindowObj, .cellWindowObj => some true
  | .uiState k1 g1 a1 f1, .uiState k2 g2 a2 f2 => some (k1 == k2 && g1 == g2 && a1 == a2 && f1 == f2)
  | _, _ => none

def cwUiDefaultDp : Float32 := Float32.ofBits 1111490560
def cwUiDefaultCenterOffset : UInt64 := (1056964608 : UInt64) <<< 32 ||| (1056964608 : UInt64)

private def cwUiDescArity (cls method desc : String) : Option Nat :=
  match method with
  | "CellWindowImpl-EgBSTNo" => some 8
  | "ThumbnailImmutableCellWindow-8d-DW2g" | "ImmutableCellWindow-8d-DW2g" => some 10
  | "MutableCellWindow-_62KBrs" => some 11
  | "getDefaultCellDpSize-D9Ej5fM" | "getDefaultCenterOffset-F1C5BW0" | "getDefaultIsEditable"
  | "endRestartGroup" | "isTraceInProgress" | "skipToGroupEnd" | "traceEventEnd" => some 0
  | "changed" | "changedInstance" | "startRestartGroup" | "updateScope"
  | "updateChangedFlags" => some 1
  | "shouldExecute" | "sourceInformation" | "checkNotNullParameter" => some 2
  | "traceEventStart" => some 4
  | "<init>" =>
    if cls == cwClsMutableState then some 3 else some 2
  | "LambdaMetafactory" =>
    if cls == "<invokedynamic-packed>" then
      some (if desc == "(Lcom/alexvanyo/composelife/ui/cells/CellWindowImpl;Lcom/alexvanyo/composelife/model/MutableGameOfLifeState;Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowInteractionState;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function2;FJZII)Lkotlin/jvm/functions/Function2;"
            then 162 else 146)
    else none
  | _ => none

def cwUiHooks : Jvm.JvmHooks CwUiExt CwUiHeap :=
  mkComposeHooks
    (userEqualsModeled := fun _ => true)
    (userRefEq? := cwUiRefEq?)
    (userCheckCast := fun cls u =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellWindowUiState" =>
        match u with
        | .uiState _ _ _ _ => some (.ext (.user u))
        | _ => none
      | _ => none)
    (descArity := cwUiDescArity)
    (userGetStatic := fun st cls field _desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellWindow" =>
        match field with
        | "INSTANCE" => some (.ext (.user .cellWindowObj))
        | _ => st.jvmHeap.getStatic? cls field
      | "com/alexvanyo/composelife/ui/cells/CellWindowImpl" =>
        match field with
        | "$stable" => some (.i32 0)
        | _ => st.jvmHeap.getStatic? cls field
      | _ => st.jvmHeap.getStatic? cls field)
    (userInvokeSpecial := fun st cls method _desc args =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellWindowUiState$ImmutableCellWindowUiState$ThumbnailState" =>
        match method, args with
        | "<init>", [.heapRef addr, .ext (.user (.gameState gsId)), .ext (.user (.viewportConfig vpId))] =>
          let h' := st.jvmHeap.setFast addr
            (.instance cwClsThumbnailState
              [("uiState", .ext (.user (.uiState "Thumbnail" gsId vpId none)))])
          some (none, h', st.heap)
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellWindowUiState$ImmutableCellWindowUiState$InteractableState" =>
        match method, args with
        | "<init>", [.heapRef addr, .ext (.user (.gameState gsId)), .ext (.user (.interactionState isId))] =>
          let h' := st.jvmHeap.setFast addr
            (.instance cwClsInteractableState
              [("uiState", .ext (.user (.uiState "Interactable" gsId isId none)))])
          some (none, h', st.heap)
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellWindowUiState$MutableState" =>
        match method, args with
        | "<init>", [.heapRef addr, .ext (.user (.mutableGameState gsId)),
            .ext (.user (.mutableInteractionState isId)), .ext (.user (.isEditableFn fnId))] =>
          let h' := st.jvmHeap.setFast addr
            (.instance cwClsMutableState
              [("uiState", .ext (.user (.uiState "Mutable" gsId isId (some fnId))))])
          some (none, h', st.heap)
        | _, _ => none
      | _ => none)
    (userInvokeVirtual := fun st cls method _desc args =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellWindow" =>
        match method, args with
        | "getDefaultCellDpSize-D9Ej5fM", [.ext (.user .cellWindowObj)] =>
          some (some (.f32 cwUiDefaultDp), st.jvmHeap, st.heap)
        | "getDefaultCenterOffset-F1C5BW0", [.ext (.user .cellWindowObj)] =>
          some (some (.i64 cwUiDefaultCenterOffset), st.jvmHeap, st.heap)
        | "getDefaultIsEditable", [.ext (.user .cellWindowObj)] =>
          some (some (.ext (.user (.isEditableFn 0))), st.jvmHeap, st.heap)
        | _, _ => none
      | _ => none)
    (userInvokeStatic := fun st cls method _desc args =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/__GENERATED__CALLABLES__Kt" =>
        match method, args with
        | "CellWindowImpl-EgBSTNo",
            [.ext (.user (.cellWindowImpl _)), uiStateRef, .f32 dp, .i64 centerOff,
             .i32 inOv, modVal, .ext .composer, .i32 _] =>
          match st.jvmHeap.readField? uiStateRef "uiState", extractMods? modVal with
          | some (.ext (.user (.uiState kind gsId auxId fnId))), some mods =>
            let hp' := { st.heap with user :=
              { lastCellWindowCall := some (kind, gsId, auxId, fnId, dp, centerOff, inOv != 0, mods) } }
            some (none, st.jvmHeap, emitNode hp' (.custom "CellWindowImpl" [("kind", kind)] mods []))
          | _, _ => none
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellWindowKt" =>
        match method with
        | "ThumbnailImmutableCellWindow-8d-DW2g"
        | "ImmutableCellWindow-8d-DW2g"
        | "MutableCellWindow-_62KBrs" =>
          some (none, st.jvmHeap, recordRecompose st.heap args)
        | _ => none
      | _ => none)

def cwUiFullHooks : Jvm.JvmHooks CwUiExt CwUiHeap :=
  { cwUiHooks with
    stepNewClass := fun st cls =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    isSubtypeOf := fun subCls supCls =>
      match supCls with
      | "com/alexvanyo/composelife/ui/cells/CellWindowUiState" =>
        subCls == cwClsThumbnailState || subCls == cwClsInteractableState || subCls == cwClsMutableState
      | _ => cwUiHooks.isSubtypeOf subCls supCls }

theorem cellWindowKt_thumbnailImmutableCellWindow_active_equiv (gsId vpId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes cwUiFullHooks 320 CellWindowKt_ThumbnailImmutableCellWindow_prog
        (initComposeState
          [(0, .ext (.user (.cellWindowImpl 1))),
           (1, .ext (.user (.gameState gsId))),
           (2, .ext (.user (.viewportConfig vpId))),
           (3, .null),
           (4, .f32 (Float32.ofBits 0)),
           (5, .i64 0),
           (7, .i32 1),
           (8, .ext .composer),
           (9, .i32 0),
           (10, .i32 60)]) = some (.unit, endSt) ∧
      endSt.heap.user.lastCellWindowCall =
        some ("Thumbnail", gsId, vpId, none, cwUiDefaultDp, cwUiDefaultCenterOffset, false, []) := by
  jvm_prove

theorem cellWindowKt_immutableCellWindow_active_equiv (gsId isId : Nat) (dp : Float32) (off : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cwUiFullHooks 320 CellWindowKt_ImmutableCellWindow_prog
        (initComposeState
          [(0, .ext (.user (.cellWindowImpl 1))),
           (1, .ext (.user (.gameState gsId))),
           (2, .ext (.user (.interactionState isId))),
           (3, .ext (.modifier [])),
           (4, .f32 dp),
           (5, .i64 off),
           (7, .i32 1),
           (8, .ext .composer),
           (9, .i32 0),
           (10, .i32 0)]) = some (.unit, endSt) ∧
      endSt.heap.user.lastCellWindowCall =
        some ("Interactable", gsId, isId, none, dp, off, true, []) := by
  jvm_prove

theorem cellWindowKt_mutableCellWindow_active_equiv (gsId isId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes cwUiFullHooks 360 CellWindowKt_MutableCellWindow_prog
        (initComposeState
          [(0, .ext (.user (.cellWindowImpl 1))),
           (1, .ext (.user (.mutableGameState gsId))),
           (2, .ext (.user (.mutableInteractionState isId))),
           (3, .null),
           (4, .null),
           (5, .f32 (Float32.ofBits 0)),
           (6, .i64 0),
           (8, .i32 1),
           (9, .ext .composer),
           (10, .i32 0),
           (11, .i32 124)]) = some (.unit, endSt) ∧
      endSt.heap.user.lastCellWindowCall =
        some ("Mutable", gsId, isId, some 0, cwUiDefaultDp, cwUiDefaultCenterOffset, false, []) := by
  jvm_prove

theorem cellWindowKt_recompose_lambdas_equiv (gsId auxId : Nat) (dp : Float32) (off : UInt64) :
    (∃ endSt,
      Jvm.runJvmRes cwUiFullHooks 30 CellWindowKt_ThumbnailImmutableCellWindow_8d_DW2g_lambda_0_prog
        (initComposeState
          [(0, .ext (.user (.cellWindowImpl 1))),
           (1, .ext (.user (.gameState gsId))),
           (2, .ext (.user (.viewportConfig auxId))),
           (3, .ext (.modifier [])),
           (4, .f32 dp), (5, .i64 off), (7, .i32 0),
           (8, .i32 6), (9, .i32 0), (10, .ext .composer), (11, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) ∧
    (∃ endSt,
      Jvm.runJvmRes cwUiFullHooks 30 CellWindowKt_ImmutableCellWindow_8d_DW2g_lambda_0_prog
        (initComposeState
          [(0, .ext (.user (.cellWindowImpl 1))),
           (1, .ext (.user (.gameState gsId))),
           (2, .ext (.user (.interactionState auxId))),
           (3, .ext (.modifier [])),
           (4, .f32 dp), (5, .i64 off), (7, .i32 0),
           (8, .i32 6), (9, .i32 0), (10, .ext .composer), (11, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) ∧
    (∃ endSt,
      Jvm.runJvmRes cwUiFullHooks 30 CellWindowKt_MutableCellWindow__62KBrs_lambda_0_prog
        (initComposeState
          [(0, .ext (.user (.cellWindowImpl 1))),
           (1, .ext (.user (.mutableGameState gsId))),
           (2, .ext (.user (.mutableInteractionState auxId))),
           (3, .ext (.modifier [])),
           (4, .ext (.user (.isEditableFn 0))),
           (5, .f32 dp), (6, .i64 off), (8, .i32 0),
           (9, .i32 6), (10, .i32 0), (11, .ext .composer), (12, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1) := by
  jvm_prove

end UiCells.KotlinJvmVerification

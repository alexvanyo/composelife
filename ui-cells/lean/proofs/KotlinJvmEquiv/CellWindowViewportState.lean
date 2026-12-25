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
import JvmSemantics
import KotlinJvmBytecode

namespace UiCells.KotlinJvmVerification

open UiCells.JvmVerification
open UiCells.KotlinJvmBytecode

set_option maxRecDepth 8000

/-! ### Self-Contained Semantics & Hooks for `CellWindowViewportStateKt` (6 programs) -/

private abbrev cwvsClsViewport : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowViewport"
private abbrev cwvsClsViewportState : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowViewportState"
private abbrev cwvsClsViewportStateKt : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowViewportStateKt"
private abbrev cwvsClsViewportStateImpl : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowViewportStateKt$CellWindowViewportState$1"

/-- Minimal domain extension for `CellWindowViewportStateKt`. -/
inductive CwvsExt where
  | opaqueViewportState (offset : UInt64) (scale : Float32)
  deriving Repr, Inhabited

abbrev CwvsVal := Jvm.JvmVal CwvsExt

/-- Domain heap for `CellWindowViewportStateKt` proofs. -/
structure CwvsHeap where
  deriving Inhabited

abbrev CwvsState := Jvm.JvmState CwvsExt CwvsHeap

def initCwvsState (slots : List (Nat × CwvsVal))
    (hp : CwvsHeap := {}) (jh : Jvm.JvmHeap CwvsExt := {}) : CwvsState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def cwvsIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/ui/cells/CellWindowViewportStateKt$CellWindowViewportState$1",
      "com/alexvanyo/composelife/ui/cells/CellWindowViewportState" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def cwvsMkHooks
    (runInvokeSpecial : CwvsState → String → String → String →
      Option (Option CwvsState ⊕ Option CwvsVal) := fun _ _ _ _ => none)
    (runInvokeStatic : CwvsState → String → String → String →
      Option (Option CwvsState ⊕ Option CwvsVal) := fun _ _ _ _ => none)
    (runInvokeInterface : CwvsState → String → String → String →
      Option (Option CwvsState ⊕ Option CwvsVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks CwvsExt CwvsHeap where
  isSubtypeOf := cwvsIsSubtypeOf
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls, method, desc, st.stack with
      | "java/lang/Object", "<init>", "()V", recv :: rest =>
        if recv.isRef && !recv.isNull then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | "com/alexvanyo/composelife/ui/cells/CellWindowViewport",
          "<init>", "(JFLkotlin/jvm/internal/DefaultConstructorMarker;)V",
          _marker :: .f32 scale :: .i64 offset :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.setFast addr
          (.instance cwvsClsViewport [("offset", .i64 offset), ("scale", .f32 scale)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match runInvokeStatic st cls method desc with
    | some r => r
    | none => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/ui/cells/CellWindowViewport", "getOffset-F1C5BW0", "()J",
        recv :: rest =>
      match st.jvmHeap.readField? recv "offset" with
      | some (.i64 off) => .inl (some { st with pc := st.pc + 1, stack := .i64 off :: rest })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/CellWindowViewport", "getScale", "()F",
        recv :: rest =>
      match st.jvmHeap.readField? recv "scale" with
      | some (.f32 sc) => .inl (some { st with pc := st.pc + 1, stack := .f32 sc :: rest })
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match runInvokeInterface st cls method desc with
    | some r => r
    | none =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CellWindowViewportState",
          "getCellWindowViewport",
          "()Lcom/alexvanyo/composelife/ui/cells/CellWindowViewport;",
          .ext (.opaqueViewportState off sc) :: rest =>
        let (addr, h') := st.jvmHeap.allocFast
          (.instance cwvsClsViewport [("offset", .i64 off), ("scale", .f32 sc)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _, _, _ => .inr none

/-- Base hooks for leaf `CellWindowViewportStateKt` programs. -/
def cwvsBaseHooks : Jvm.JvmHooks CwvsExt CwvsHeap := cwvsMkHooks

/-- Level-1 compositional hooks dispatching `$CellWindowViewportState$1.<init>` and
    `getCellWindowViewport` to their lifted JVM bytecode programs. -/
def cwvsHooks1 : Jvm.JvmHooks CwvsExt CwvsHeap :=
  cwvsMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CellWindowViewportStateKt$CellWindowViewportState$1",
          "<init>", "(Lcom/alexvanyo/composelife/ui/cells/CellWindowViewport;)V",
          vp :: recv :: rest =>
        let subSt := initCwvsState [(0, recv), (1, vp)] st.heap st.jvmHeap
        match Jvm.runJvmResFast cwvsBaseHooks 15
            CellWindowViewportStateKt_CellWindowViewportState_1_init_prog 0
            CellWindowViewportStateKt_CellWindowViewportState_1_init_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _, _ => none)
    (runInvokeInterface := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CellWindowViewportState",
          "getCellWindowViewport",
          "()Lcom/alexvanyo/composelife/ui/cells/CellWindowViewport;",
          .heapRef addr :: rest =>
        let subSt := initCwvsState [(0, .heapRef addr)] st.heap st.jvmHeap
        match Jvm.runJvmResFast cwvsBaseHooks 10
            CellWindowViewportStateKt_CellWindowViewportState_1_getCellWindowViewport_prog 0
            CellWindowViewportStateKt_CellWindowViewportState_1_getCellWindowViewport_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _, _ => none)

/-- Level-2 compositional hooks dispatching `CellWindowViewportState(CellWindowViewport)` to
    its lifted JVM bytecode program. -/
def cwvsHooks2 : Jvm.JvmHooks CwvsExt CwvsHeap :=
  cwvsMkHooks
    (runInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CellWindowViewportStateKt",
          "CellWindowViewportState",
          "(Lcom/alexvanyo/composelife/ui/cells/CellWindowViewport;)Lcom/alexvanyo/composelife/ui/cells/CellWindowViewportState;",
          vp :: rest =>
        let subSt := initCwvsState [(0, vp)] st.heap st.jvmHeap
        match Jvm.runJvmResFast cwvsHooks1 20
            CellWindowViewportStateKt_CellWindowViewportState_1_prog 0
            CellWindowViewportStateKt_CellWindowViewportState_1_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _, _ => none)

/-! ### Proofs for All 6 `CellWindowViewportStateKt` Programs -/

theorem cellWindowViewportState_1_init_equiv (off : UInt64) (sc : Float32) :
    let jh0 : Jvm.JvmHeap CwvsExt :=
      { objects := #[
          .instance cwvsClsViewportStateImpl [],
          .instance cwvsClsViewport [("offset", .i64 off), ("scale", .f32 sc)]] }
    ∃ endSt,
      Jvm.runJvmRes cwvsBaseHooks 15 CellWindowViewportStateKt_CellWindowViewportState_1_init_prog
        (initCwvsState [(0, .heapRef 0), (1, .heapRef 1)] {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cellWindowViewport" = some (.heapRef 1) := by
  jvm_prove

theorem cellWindowViewportState_1_getCellWindowViewport_equiv (off : UInt64) (sc : Float32) :
    let jh0 : Jvm.JvmHeap CwvsExt :=
      { objects := #[
          .instance cwvsClsViewportStateImpl [("cellWindowViewport", .heapRef 1)],
          .instance cwvsClsViewport [("offset", .i64 off), ("scale", .f32 sc)]] }
    ∃ endSt,
      Jvm.runJvmRes cwvsBaseHooks 10 CellWindowViewportStateKt_CellWindowViewportState_1_getCellWindowViewport_prog
        (initCwvsState [(0, .heapRef 0)] {} jh0) = some (.heapRef 1, endSt) := by
  jvm_prove

theorem cellWindowViewportState_1_factory_equiv (off : UInt64) (sc : Float32) :
    let jh0 : Jvm.JvmHeap CwvsExt :=
      { objects := #[.instance cwvsClsViewport [("offset", .i64 off), ("scale", .f32 sc)]] }
    ∃ endSt,
      Jvm.runJvmRes cwvsHooks1 20 CellWindowViewportStateKt_CellWindowViewportState_1_prog
        (initCwvsState [(0, .heapRef 0)] {} jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "cellWindowViewport" = some (.heapRef 0) := by
  jvm_prove

theorem cellWindowViewportState_factory_equiv (off : UInt64) (sc : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cwvsHooks2 20 CellWindowViewportStateKt_CellWindowViewportState_prog
        (initCwvsState [(0, .i64 off), (2, .f32 sc)] {} {}) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "cellWindowViewport" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "offset" = some (.i64 off) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "scale" = some (.f32 sc) := by
  jvm_prove

theorem cellWindowViewportState_getOffset_equiv (off : UInt64) (sc : Float32) :
    let jh0 : Jvm.JvmHeap CwvsExt :=
      { objects := #[
          .instance cwvsClsViewportStateImpl [("cellWindowViewport", .heapRef 1)],
          .instance cwvsClsViewport [("offset", .i64 off), ("scale", .f32 sc)]] }
    ∃ endSt,
      Jvm.runJvmRes cwvsHooks1 20 CellWindowViewportStateKt_getOffset_prog
        (initCwvsState [(0, .heapRef 0)] {} jh0) = some (.i64 off, endSt) := by
  jvm_prove

theorem cellWindowViewportState_getScale_equiv (off : UInt64) (sc : Float32) :
    let jh0 : Jvm.JvmHeap CwvsExt :=
      { objects := #[
          .instance cwvsClsViewportStateImpl [("cellWindowViewport", .heapRef 1)],
          .instance cwvsClsViewport [("offset", .i64 off), ("scale", .f32 sc)]] }
    ∃ endSt,
      Jvm.runJvmRes cwvsHooks1 20 CellWindowViewportStateKt_getScale_prog
        (initCwvsState [(0, .heapRef 0)] {} jh0) = some (.f32 sc, endSt) := by
  jvm_prove

end UiCells.KotlinJvmVerification

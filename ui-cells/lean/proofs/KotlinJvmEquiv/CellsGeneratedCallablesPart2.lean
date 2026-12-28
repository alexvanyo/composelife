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
import KotlinJvmBytecode

namespace UiCells.KotlinJvmVerification

open UiCells.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-!
# Formal JVM Bytecode Verification of `:ui-cells` `__GENERATED__CALLABLES__Kt` (Part 2)

Covers the remaining 88 lifted JVM programs in `com.alexvanyo.composelife.ui.cells.__GENERATED__CALLABLES__Kt`:
- All 32 default-parameter overloads + 32 recompose lambdas for `MutableCellWindow`
- All 2+2 overloads/lambdas for `CellWindowImpl`
- All 2+2 overloads/lambdas for `InteractableCells`
- All 4+4 overloads/lambdas for `NonInteractableCells`
- All 2+2 overloads/lambdas for `SelectionBoxOverlay`
- All 2+2 overloads/lambdas for `SelectionOverlay`

Proves for every overload both active forwarding (exact wrapper target + exact default bitmask +
`ScopeUpdateScope.updateScope`) and skip-branch behavior, and for every recompose lambda exact
callback dispatch to its parent overload.
-/

/-- Compact domain extension for `__GENERATED__CALLABLES__Kt` proofs (no `DecidableEq`). -/
inductive Cgc2Ext where
  | composer (shouldExec : Bool)
  | scopeUpdateScope
  | recomposeLambda
  | arg (id : Nat)
  | unitObj
  deriving Repr, Inhabited

abbrev Cgc2Val := Jvm.JvmVal Cgc2Ext

structure Cgc2Heap where
  lastTarget : Option String := none
  lastDefaultMask : Option UInt32 := none
  skipped : Bool := false
  updateScopeCalls : Nat := 0
  lastRecomposeMethod : Option String := none
  deriving Inhabited

abbrev Cgc2State := Jvm.JvmState Cgc2Ext Cgc2Heap

def initCgc2State (slots : List (Nat × Cgc2Val)) (hp : Cgc2Heap := {}) : Cgc2State :=
  Jvm.initJvmState slots (.i32 0) hp {}

def cgc2Hooks : Jvm.JvmHooks Cgc2Ext Cgc2Heap where
  resolveStatic _st cls field _desc :=
    if field == "$stable" then some (.i32 8)
    else
      match cls with
      | "kotlin/Unit" =>
        match field with | "INSTANCE" => some (.ext .unitObj) | _ => none
      | _ => none
  stepInvokeDynamic st bsm _name _desc :=
    match bsm with
    | "LambdaMetafactory" =>
      Jvm.stepInvokeDynamicPopN st (st.stack.length - 1) (fun _ => .ext .recomposeLambda)
    | _ => .inr none
  stepInvokeStatic st cls method _desc :=
    if method == "checkNotNullParameter" then
      match st.stack with
      | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else
      match Jvm.composeStdStaticStep st method with
      | some r => r
      | none =>
        match cls with
        | "com/alexvanyo/composelife/ui/cells/__GENERATED__CALLABLES__Kt" =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := []
            heap := { st.heap with lastRecomposeMethod := some method }
          })
        | _ => .inr none
  stepInvokeVirtual st cls method _desc :=
    match cls with
      | "com/alexvanyo/composelife/ui/cells/CellWindowImpl" =>
        match method, st.stack with
        | "invoke-11ERtr8", .i32 mask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with lastTarget := some "CellWindowImpl.invoke-11ERtr8", lastDefaultMask := some mask }
          })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/InteractableCells" =>
        match method, st.stack with
        | "invoke-2cjvF6s", .i32 mask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with lastTarget := some "InteractableCells.invoke-2cjvF6s", lastDefaultMask := some mask }
          })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindow" =>
        match method, st.stack with
        | "invoke-8d-DW2g", .i32 mask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with lastTarget := some "MutableCellWindow.invoke-8d-DW2g", lastDefaultMask := some mask }
          })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCells" =>
        match method, st.stack with
        | "invoke-3tIQ_74", .i32 mask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with lastTarget := some "NonInteractableCells.invoke-3tIQ_74", lastDefaultMask := some mask }
          })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay" =>
        match method, st.stack with
        | "invoke-L6O1Gz0", .i32 mask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with lastTarget := some "SelectionBoxOverlay.invoke-L6O1Gz0", lastDefaultMask := some mask }
          })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionOverlay" =>
        match method, st.stack with
        | "invoke-hqcRQO0", .i32 mask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with lastTarget := some "SelectionOverlay.invoke-hqcRQO0", lastDefaultMask := some mask }
          })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, desc, st.stack with
      | "startRestartGroup", "(I)Landroidx/compose/runtime/Composer;", _ :: c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := c :: rest })
      | "changed", _, _ :: .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "changedInstance", _, _ :: .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "shouldExecute", "(ZI)Z", _ :: _ :: .ext (.composer exec) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
      | "skipToGroupEnd", "()V", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with skipped := true } })
      | "endRestartGroup", "()Landroidx/compose/runtime/ScopeUpdateScope;", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .scopeUpdateScope :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/ScopeUpdateScope" =>
      match method, desc, st.stack with
      | "updateScope", "(Lkotlin/jvm/functions/Function2;)V", _ :: .ext .scopeUpdateScope :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with updateScopeCalls := st.heap.updateScopeCalls + 1 }
        })
      | _, _, _ => .inr none
    | _ => .inr none


theorem cgc2_overloads_batch_1_equiv (dp : Float32) (off : UInt64) :
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.arg 4)), (5, .f32 dp), (6, .i64 off), (8, .i32 0), (9, .ext (.composer true)), (10, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 0 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.arg 4)), (5, .f32 dp), (6, .i64 off), (8, .i32 0), (9, .ext (.composer false)), (10, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.composer true)), (4, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 124 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.composer false)), (4, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_2_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.composer true)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 120 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_2_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.composer false)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_3_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.composer true)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 116 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_3_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.composer false)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_4_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.arg 4)), (5, .ext (.composer true)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 112 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_4_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.arg 4)), (5, .ext (.composer false)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_5_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .ext (.composer true)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 108 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_5_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .ext (.composer false)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_6_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .ext (.composer true)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 104 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_6_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .ext (.composer false)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_7_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .ext (.composer true)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 100 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_7_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .ext (.composer false)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove


theorem cgc2_overloads_batch_2_equiv (dp : Float32) (off : UInt64) :
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_8_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.arg 4)), (5, .f32 dp), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 96 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_8_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.arg 4)), (5, .f32 dp), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_9_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i64 off), (5, .ext (.composer true)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 92 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_9_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i64 off), (5, .ext (.composer false)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_10_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i64 off), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 88 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_10_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i64 off), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_11_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i64 off), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 84 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_11_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i64 off), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_12_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.arg 4)), (5, .i64 off), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 80 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_12_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.arg 4)), (5, .i64 off), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_13_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i64 off), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 76 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_13_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i64 off), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_14_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i64 off), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 72 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_14_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i64 off), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_15_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i64 off), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 68 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_15_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i64 off), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove


theorem cgc2_overloads_batch_3_equiv (dp : Float32) (off : UInt64) :
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_16_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.arg 4)), (5, .f32 dp), (6, .i64 off), (8, .ext (.composer true)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 64 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_16_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.arg 4)), (5, .f32 dp), (6, .i64 off), (8, .ext (.composer false)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_17_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i32 0), (4, .ext (.composer true)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 60 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_17_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i32 0), (4, .ext (.composer false)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_18_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i32 0), (5, .ext (.composer true)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 56 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_18_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i32 0), (5, .ext (.composer false)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_19_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i32 0), (5, .ext (.composer true)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 52 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_19_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i32 0), (5, .ext (.composer false)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_20_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.arg 4)), (5, .i32 0), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 48 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_20_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.arg 4)), (5, .i32 0), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_21_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i32 0), (5, .ext (.composer true)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 44 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_21_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i32 0), (5, .ext (.composer false)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_22_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i32 0), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 40 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_22_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i32 0), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_23_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i32 0), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 36 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_23_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i32 0), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove


theorem cgc2_overloads_batch_4_equiv (dp : Float32) (off : UInt64) :
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_24_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.arg 4)), (5, .f32 dp), (6, .i32 0), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 32 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_24_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.arg 4)), (5, .f32 dp), (6, .i32 0), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_25_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i64 off), (5, .i32 0), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 28 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_25_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i64 off), (5, .i32 0), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_26_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i64 off), (6, .i32 0), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 24 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_26_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i64 off), (6, .i32 0), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_27_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i64 off), (6, .i32 0), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 20 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_27_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i64 off), (6, .i32 0), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_28_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.arg 4)), (5, .i64 off), (7, .i32 0), (8, .ext (.composer true)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 16 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_28_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.arg 4)), (5, .i64 off), (7, .i32 0), (8, .ext (.composer false)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_29_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i64 off), (6, .i32 0), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 12 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_29_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i64 off), (6, .i32 0), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_30_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .ext (.composer true)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 8 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_30_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .ext (.composer false)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_MutableCellWindow_31_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .ext (.composer true)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow.invoke-8d-DW2g" ∧
      s.heap.lastDefaultMask = some 4 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_MutableCellWindow_31_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .ext (.composer false)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove


theorem cgc2_overloads_batch_5_equiv (dp : Float32) (off : UInt64) :
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_CellWindowImpl_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .f32 dp), (3, .i64 off), (5, .i32 0), (6, .ext (.arg 6)), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "CellWindowImpl.invoke-11ERtr8" ∧
      s.heap.lastDefaultMask = some 0 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_CellWindowImpl_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .f32 dp), (3, .i64 off), (5, .i32 0), (6, .ext (.arg 6)), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_CellWindowImpl_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .f32 dp), (3, .i64 off), (5, .i32 0), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "CellWindowImpl.invoke-11ERtr8" ∧
      s.heap.lastDefaultMask = some 16 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_CellWindowImpl_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .f32 dp), (3, .i64 off), (5, .i32 0), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_InteractableCells_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .ext (.arg 4)), (5, .i64 off), (7, .ext (.arg 7)), (8, .ext (.composer true)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "InteractableCells.invoke-2cjvF6s" ∧
      s.heap.lastDefaultMask = some 0 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_InteractableCells_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .ext (.arg 4)), (5, .i64 off), (7, .ext (.arg 7)), (8, .ext (.composer false)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_InteractableCells_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .ext (.arg 4)), (5, .i64 off), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "InteractableCells.invoke-2cjvF6s" ∧
      s.heap.lastDefaultMask = some 32 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_InteractableCells_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .ext (.arg 4)), (5, .i64 off), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_NonInteractableCells_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .f32 dp), (3, .ext (.arg 3)), (4, .i64 off), (6, .i32 0), (7, .ext (.arg 7)), (8, .i32 0), (9, .ext (.composer true)), (10, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "NonInteractableCells.invoke-3tIQ_74" ∧
      s.heap.lastDefaultMask = some 0 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_NonInteractableCells_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .f32 dp), (3, .ext (.arg 3)), (4, .i64 off), (6, .i32 0), (7, .ext (.arg 7)), (8, .i32 0), (9, .ext (.composer false)), (10, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_NonInteractableCells_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .f32 dp), (3, .ext (.arg 3)), (4, .i64 off), (6, .i32 0), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "NonInteractableCells.invoke-3tIQ_74" ∧
      s.heap.lastDefaultMask = some 96 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_NonInteractableCells_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .f32 dp), (3, .ext (.arg 3)), (4, .i64 off), (6, .i32 0), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_NonInteractableCells_2_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .f32 dp), (3, .ext (.arg 3)), (4, .i64 off), (6, .i32 0), (7, .ext (.arg 7)), (8, .ext (.composer true)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "NonInteractableCells.invoke-3tIQ_74" ∧
      s.heap.lastDefaultMask = some 64 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_NonInteractableCells_2_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .f32 dp), (3, .ext (.arg 3)), (4, .i64 off), (6, .i32 0), (7, .ext (.arg 7)), (8, .ext (.composer false)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_NonInteractableCells_3_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .f32 dp), (3, .ext (.arg 3)), (4, .i64 off), (6, .i32 0), (7, .i32 0), (8, .ext (.composer true)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "NonInteractableCells.invoke-3tIQ_74" ∧
      s.heap.lastDefaultMask = some 32 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_NonInteractableCells_3_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .f32 dp), (3, .ext (.arg 3)), (4, .i64 off), (6, .i32 0), (7, .i32 0), (8, .ext (.composer false)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove


theorem cgc2_overloads_batch_6_equiv (dp : Float32) (off : UInt64) :
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_SelectionBoxOverlay_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .ext (.arg 5)), (6, .ext (.arg 6)), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "SelectionBoxOverlay.invoke-L6O1Gz0" ∧
      s.heap.lastDefaultMask = some 0 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_SelectionBoxOverlay_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .ext (.arg 5)), (6, .ext (.arg 6)), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_SelectionBoxOverlay_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .ext (.arg 5)), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "SelectionBoxOverlay.invoke-L6O1Gz0" ∧
      s.heap.lastDefaultMask = some 32 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_SelectionBoxOverlay_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .ext (.arg 5)), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_SelectionOverlay_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .ext (.arg 5)), (6, .i64 off), (8, .ext (.arg 8)), (9, .ext (.composer true)), (10, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "SelectionOverlay.invoke-hqcRQO0" ∧
      s.heap.lastDefaultMask = some 0 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_SelectionOverlay_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .ext (.arg 5)), (6, .i64 off), (8, .ext (.arg 8)), (9, .ext (.composer false)), (10, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 300 __GENERATED__CALLABLES__Kt_SelectionOverlay_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .ext (.arg 5)), (6, .i64 off), (8, .ext (.composer true)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "SelectionOverlay.invoke-hqcRQO0" ∧
      s.heap.lastDefaultMask = some 64 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 260 __GENERATED__CALLABLES__Kt_SelectionOverlay_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .ext (.arg 5)), (6, .i64 off), (8, .ext (.composer false)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove


theorem cgc2_lambdas_batch_1_equiv (dp : Float32) (off : UInt64) :
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_td80c8Q_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .ext (.arg 0)), (5, .f32 dp), (6, .i64 off), (8, .i32 0), (9, .i32 0), (10, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-td80c8Q") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .i32 0), (4, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_lambda_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .i32 0), (5, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_lambda_2_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .i32 0), (5, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_lambda_3_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .ext (.arg 0)), (5, .i32 0), (6, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_gwO9Abs_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .f32 dp), (4, .i32 0), (5, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-gwO9Abs") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_3xixttE_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .i32 0), (6, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-3xixttE") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_3xixttE_lambda_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .i32 0), (6, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-3xixttE") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_aoAMqTM_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .ext (.arg 0)), (5, .f32 dp), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-aoAMqTM") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_F0iM_J4_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .i64 off), (5, .i32 0), (6, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-F0iM_J4") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_gt0_h6U_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .i64 off), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-gt0-h6U") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_gt0_h6U_lambda_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .i64 off), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-gt0-h6U") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_XfzWyG8_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .ext (.arg 0)), (5, .i64 off), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-XfzWyG8") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_gQJnF1U_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .f32 dp), (4, .i64 off), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-gQJnF1U") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow__y0XBLs_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-_y0XBLs") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow__y0XBLs_lambda_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-_y0XBLs") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove


theorem cgc2_lambdas_batch_2_equiv (dp : Float32) (off : UInt64) :
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_jLDSSoc_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .ext (.arg 0)), (5, .f32 dp), (6, .i64 off), (8, .i32 0), (9, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-jLDSSoc") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_lambda_4_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .i32 0), (4, .i32 0), (5, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_lambda_5_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .i32 0), (5, .i32 0), (6, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_lambda_6_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .i32 0), (5, .i32 0), (6, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_lambda_7_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .ext (.arg 0)), (5, .i32 0), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow__jt2gSs_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .f32 dp), (4, .i32 0), (5, .i32 0), (6, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow--jt2gSs") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_FJfuzF0_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .i32 0), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-FJfuzF0") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_FJfuzF0_lambda_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .i32 0), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-FJfuzF0") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_HYR8e34_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .ext (.arg 0)), (5, .f32 dp), (6, .i32 0), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-HYR8e34") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_712uMfE_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .i64 off), (5, .i32 0), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-712uMfE") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_BCl8Tx0_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .i64 off), (6, .i32 0), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-BCl8Tx0") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_BCl8Tx0_lambda_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .i64 off), (6, .i32 0), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-BCl8Tx0") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_6kEt_FE_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .ext (.arg 0)), (5, .i64 off), (7, .i32 0), (8, .i32 0), (9, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-6kEt_FE") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_eEVBI_c_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .f32 dp), (4, .i64 off), (6, .i32 0), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-eEVBI-c") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_hO97v9o_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .i32 0), (9, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-hO97v9o") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_MutableCellWindow_hO97v9o_lambda_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .i32 0), (9, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "MutableCellWindow-hO97v9o") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove


theorem cgc2_lambdas_batch_3_equiv (dp : Float32) (off : UInt64) :
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_CellWindowImpl_EgBSTNo_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .f32 dp), (3, .i64 off), (5, .i32 0), (6, .ext (.arg 0)), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "CellWindowImpl-EgBSTNo") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_CellWindowImpl_SqZm_ok_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .f32 dp), (3, .i64 off), (5, .i32 0), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "CellWindowImpl-SqZm_ok") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_InteractableCells_D__jtKM_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .f32 dp), (4, .ext (.arg 0)), (5, .i64 off), (7, .ext (.arg 0)), (8, .i32 0), (9, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "InteractableCells-D__jtKM") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_InteractableCells__pZOy9I_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .f32 dp), (4, .ext (.arg 0)), (5, .i64 off), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "InteractableCells--pZOy9I") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_NonInteractableCells_obcjm7k_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .f32 dp), (3, .ext (.arg 0)), (4, .i64 off), (6, .i32 0), (7, .ext (.arg 0)), (8, .i32 0), (9, .i32 0), (10, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "NonInteractableCells-obcjm7k") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_NonInteractableCells_wFZsl7A_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .f32 dp), (3, .ext (.arg 0)), (4, .i64 off), (6, .i32 0), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "NonInteractableCells-wFZsl7A") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_NonInteractableCells_2cjvF6s_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .f32 dp), (3, .ext (.arg 0)), (4, .i64 off), (6, .i32 0), (7, .ext (.arg 0)), (8, .i32 0), (9, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "NonInteractableCells-2cjvF6s") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_NonInteractableCells_2cjvF6s_lambda_1_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .f32 dp), (3, .ext (.arg 0)), (4, .i64 off), (6, .i32 0), (7, .i32 0), (8, .i32 0), (9, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "NonInteractableCells-2cjvF6s") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_SelectionBoxOverlay_eOIv308_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .ext (.arg 0)), (6, .ext (.arg 0)), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "SelectionBoxOverlay-eOIv308") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_SelectionBoxOverlay_SZpDuLs_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .ext (.arg 0)), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "SelectionBoxOverlay-SZpDuLs") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_SelectionOverlay_x1MSvX4_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .ext (.arg 0)), (6, .i64 off), (8, .ext (.arg 0)), (9, .i32 0), (10, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "SelectionOverlay-x1MSvX4") ∧
    (∃ s, Jvm.runJvmRes cgc2Hooks 25 __GENERATED__CALLABLES__Kt_SelectionOverlay_Dwb_CSg_lambda_0_prog
      (initCgc2State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .ext (.arg 0)), (6, .i64 off), (8, .i32 0), (9, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "SelectionOverlay-Dwb_CSg") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove


end UiCells.KotlinJvmVerification

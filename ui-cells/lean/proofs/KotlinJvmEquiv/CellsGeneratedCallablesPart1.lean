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
# Formal JVM Bytecode Verification of `:ui-cells` `__GENERATED__CALLABLES__Kt` (Part 1)

Covers 64 lifted JVM programs in `com.alexvanyo.composelife.ui.cells.__GENERATED__CALLABLES__Kt`:
- All 16 default-parameter overloads + 16 recompose lambdas for `ThumbnailImmutableCellWindow`
- All 16 default-parameter overloads + 16 recompose lambdas for `ImmutableCellWindow`

Proves for every overload both active forwarding (exact wrapper target + exact default bitmask +
`ScopeUpdateScope.updateScope`) and skip-branch behavior, and for every recompose lambda exact
callback dispatch to its parent overload.
-/

/-- Compact domain extension for `__GENERATED__CALLABLES__Kt` proofs (no `DecidableEq`). -/
inductive Cgc1Ext where
  | composer (shouldExec : Bool)
  | scopeUpdateScope
  | recomposeLambda
  | arg (id : Nat)
  | unitObj
  deriving Repr, Inhabited

abbrev Cgc1Val := Jvm.JvmVal Cgc1Ext

structure Cgc1Heap where
  lastTarget : Option String := none
  lastDefaultMask : Option UInt32 := none
  skipped : Bool := false
  updateScopeCalls : Nat := 0
  lastRecomposeMethod : Option String := none
  deriving Inhabited

abbrev Cgc1State := Jvm.JvmState Cgc1Ext Cgc1Heap

def initCgc1State (slots : List (Nat × Cgc1Val)) (hp : Cgc1Heap := {}) : Cgc1State :=
  Jvm.initJvmState slots (.i32 0) hp {}

def cgc1Hooks : Jvm.JvmHooks Cgc1Ext Cgc1Heap where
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
      | "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow" =>
        match method, st.stack with
        | "invoke-tzPXyUU", .i32 mask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with lastTarget := some "ImmutableCellWindow.invoke-tzPXyUU", lastDefaultMask := some mask }
          })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow" =>
        match method, st.stack with
        | "invoke-tzPXyUU", .i32 mask :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with lastTarget := some "ThumbnailImmutableCellWindow.invoke-tzPXyUU", lastDefaultMask := some mask }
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


theorem cgc1_overloads_batch_1_equiv (dp : Float32) (off : UInt64) :
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .ext (.composer true)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 0 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .ext (.composer false)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_1_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.composer true)), (4, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 60 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_1_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.composer false)), (4, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_2_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.composer true)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 56 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_2_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.composer false)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_3_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .ext (.composer true)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 52 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_3_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .ext (.composer false)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_4_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .ext (.composer true)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 48 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_4_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .ext (.composer false)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_5_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i64 off), (5, .ext (.composer true)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 44 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_5_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i64 off), (5, .ext (.composer false)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_6_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i64 off), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 40 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_6_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i64 off), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_7_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i64 off), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 36 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_7_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i64 off), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove


theorem cgc1_overloads_batch_2_equiv (dp : Float32) (off : UInt64) :
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_8_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i64 off), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 32 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_8_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i64 off), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_9_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i32 0), (4, .ext (.composer true)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 28 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_9_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i32 0), (4, .ext (.composer false)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_10_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i32 0), (5, .ext (.composer true)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 24 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_10_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i32 0), (5, .ext (.composer false)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_11_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i32 0), (5, .ext (.composer true)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 20 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_11_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i32 0), (5, .ext (.composer false)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_12_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i32 0), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 16 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_12_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i32 0), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_13_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i64 off), (5, .i32 0), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 12 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_13_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i64 off), (5, .i32 0), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_14_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i64 off), (6, .i32 0), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 8 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_14_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i64 off), (6, .i32 0), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_15_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i64 off), (6, .i32 0), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 4 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_15_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i64 off), (6, .i32 0), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove


theorem cgc1_overloads_batch_3_equiv (dp : Float32) (off : UInt64) :
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .ext (.composer true)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 0 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .ext (.composer false)), (9, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_1_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.composer true)), (4, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 60 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_1_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.composer false)), (4, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_2_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.composer true)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 56 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_2_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .ext (.composer false)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_3_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .ext (.composer true)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 52 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_3_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .ext (.composer false)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_4_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .ext (.composer true)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 48 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_4_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .ext (.composer false)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_5_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i64 off), (5, .ext (.composer true)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 44 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_5_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i64 off), (5, .ext (.composer false)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_6_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i64 off), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 40 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_6_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i64 off), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_7_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i64 off), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 36 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_7_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i64 off), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove


theorem cgc1_overloads_batch_4_equiv (dp : Float32) (off : UInt64) :
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_8_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i64 off), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 32 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_8_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i64 off), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_9_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i32 0), (4, .ext (.composer true)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 28 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_9_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i32 0), (4, .ext (.composer false)), (5, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_10_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i32 0), (5, .ext (.composer true)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 24 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_10_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i32 0), (5, .ext (.composer false)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_11_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i32 0), (5, .ext (.composer true)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 20 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_11_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i32 0), (5, .ext (.composer false)), (6, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_12_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i32 0), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 16 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_12_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .f32 dp), (5, .i32 0), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_13_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i64 off), (5, .i32 0), (6, .ext (.composer true)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 12 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_13_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .i64 off), (5, .i32 0), (6, .ext (.composer false)), (7, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_14_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i64 off), (6, .i32 0), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 8 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_14_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)), (4, .i64 off), (6, .i32 0), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 300 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_15_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i64 off), (6, .i32 0), (7, .ext (.composer true)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow.invoke-tzPXyUU" ∧
      s.heap.lastDefaultMask = some 4 ∧
      s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 260 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_15_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp), (4, .i64 off), (6, .i32 0), (7, .ext (.composer false)), (8, .i32 0)]) = some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove


theorem cgc1_lambdas_batch_1_equiv (dp : Float32) (off : UInt64) :
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_hO97v9o_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .i32 0), (9, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ThumbnailImmutableCellWindow-hO97v9o") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .i32 0), (4, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ThumbnailImmutableCellWindow") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_lambda_1_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .i32 0), (5, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ThumbnailImmutableCellWindow") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_gwO9Abs_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .f32 dp), (4, .i32 0), (5, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ThumbnailImmutableCellWindow-gwO9Abs") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_3xixttE_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .i32 0), (6, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ThumbnailImmutableCellWindow-3xixttE") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_F0iM_J4_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .i64 off), (5, .i32 0), (6, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ThumbnailImmutableCellWindow-F0iM_J4") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_gt0_h6U_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .i64 off), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ThumbnailImmutableCellWindow-gt0-h6U") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_gQJnF1U_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .f32 dp), (4, .i64 off), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ThumbnailImmutableCellWindow-gQJnF1U") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow__y0XBLs_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ThumbnailImmutableCellWindow-_y0XBLs") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_lambda_2_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .i32 0), (4, .i32 0), (5, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ThumbnailImmutableCellWindow") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_lambda_3_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .i32 0), (5, .i32 0), (6, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ThumbnailImmutableCellWindow") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow__jt2gSs_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .f32 dp), (4, .i32 0), (5, .i32 0), (6, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ThumbnailImmutableCellWindow--jt2gSs") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_FJfuzF0_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .i32 0), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ThumbnailImmutableCellWindow-FJfuzF0") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_712uMfE_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .i64 off), (5, .i32 0), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ThumbnailImmutableCellWindow-712uMfE") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_BCl8Tx0_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .i64 off), (6, .i32 0), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ThumbnailImmutableCellWindow-BCl8Tx0") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ThumbnailImmutableCellWindow_eEVBI_c_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .f32 dp), (4, .i64 off), (6, .i32 0), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ThumbnailImmutableCellWindow-eEVBI-c") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove


theorem cgc1_lambdas_batch_2_equiv (dp : Float32) (off : UInt64) :
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_hO97v9o_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .i32 0), (9, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ImmutableCellWindow-hO97v9o") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .i32 0), (4, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ImmutableCellWindow") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_lambda_1_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .i32 0), (5, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ImmutableCellWindow") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_gwO9Abs_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .f32 dp), (4, .i32 0), (5, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ImmutableCellWindow-gwO9Abs") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_3xixttE_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .i32 0), (6, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ImmutableCellWindow-3xixttE") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_F0iM_J4_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .i64 off), (5, .i32 0), (6, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ImmutableCellWindow-F0iM_J4") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_gt0_h6U_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .i64 off), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ImmutableCellWindow-gt0-h6U") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_gQJnF1U_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .f32 dp), (4, .i64 off), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ImmutableCellWindow-gQJnF1U") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ImmutableCellWindow__y0XBLs_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ImmutableCellWindow-_y0XBLs") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_lambda_2_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .i32 0), (4, .i32 0), (5, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ImmutableCellWindow") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_lambda_3_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .i32 0), (5, .i32 0), (6, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ImmutableCellWindow") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ImmutableCellWindow__jt2gSs_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .f32 dp), (4, .i32 0), (5, .i32 0), (6, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ImmutableCellWindow--jt2gSs") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_FJfuzF0_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .f32 dp), (5, .i32 0), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ImmutableCellWindow-FJfuzF0") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_712uMfE_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .i64 off), (5, .i32 0), (6, .i32 0), (7, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ImmutableCellWindow-712uMfE") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_BCl8Tx0_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .ext (.arg 0)), (4, .i64 off), (6, .i32 0), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ImmutableCellWindow-BCl8Tx0") ∧
    (∃ s, Jvm.runJvmRes cgc1Hooks 25 __GENERATED__CALLABLES__Kt_ImmutableCellWindow_eEVBI_c_lambda_0_prog
      (initCgc1State [(0, .ext (.arg 0)), (1, .ext (.arg 0)), (2, .ext (.arg 0)), (3, .f32 dp), (4, .i64 off), (6, .i32 0), (7, .i32 0), (8, .ext (.arg 0))]) = some (.ext .unitObj, s) ∧
      s.heap.lastRecomposeMethod = some "ImmutableCellWindow-eEVBI-c") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove


end UiCells.KotlinJvmVerification

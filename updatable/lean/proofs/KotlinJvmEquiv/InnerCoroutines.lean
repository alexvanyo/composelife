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

namespace Updatable.KotlinJvmVerification
open Updatable.JvmVerification
open Updatable.KotlinJvmBytecode

set_option maxRecDepth 4000

/-- 2-level intra-module `invokevirtual` dispatcher delegating `create`, `invoke`, `invokeSuspend`,
`press`, and `update` to the real lifted `*_prog` bytecode programs. -/
def updatableDispatchStepInvokeVirtual (st : UpdatableState) (cls method desc : String) :
    Sum (Option UpdatableState) (Option UpdatableVal) :=
  match cls with
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$1$2" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: recv :: self :: rest =>
      match Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_1_2_create_prog
          (initUpdatableJvmState [(0, self), (1, recv), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: self :: rest =>
      match Jvm.runJvmRes updatableBaseHooks 35 PowerableUpdatable_update_2_1_1_2_invokeSuspend_prog
          (initUpdatableJvmState [(0, self), (1, arg)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: self :: rest =>
      match Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_1_2_create_prog
          (initUpdatableJvmState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
      | some (created, midSt) =>
        match Jvm.runJvmRes updatableBaseHooks 35 PowerableUpdatable_update_2_1_1_2_invokeSuspend_prog
            (initUpdatableJvmState [(0, created), (1, .ext .unit)] midSt.heap midSt.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$1" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: recv :: self :: rest =>
      match Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_2_1_create_prog
          (initUpdatableJvmState [(0, self), (1, recv), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: self :: rest =>
      match Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_2_1_invokeSuspend_prog
          (initUpdatableJvmState [(0, self), (1, arg)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invoke", "(Lkotlin/Unit;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: u :: self :: rest =>
      match Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_2_1_create_prog
          (initUpdatableJvmState [(0, self), (1, u), (2, cont)] st.heap st.jvmHeap) with
      | some (created, midSt) =>
        match Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_2_1_invokeSuspend_prog
            (initUpdatableJvmState [(0, created), (1, .ext .unit)] midSt.heap midSt.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$2$1" =>
    match method, desc, st.stack with
    | "create", "(Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: self :: rest =>
      match Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_2_2_1_create_prog
          (initUpdatableJvmState [(0, self), (1, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: self :: rest =>
      match Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_2_2_1_invokeSuspend_prog
          (initUpdatableJvmState [(0, self), (1, arg)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invoke", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: self :: rest =>
      match Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_2_2_1_create_prog
          (initUpdatableJvmState [(0, self), (1, cont)] st.heap st.jvmHeap) with
      | some (created, midSt) =>
        match Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_2_2_1_invokeSuspend_prog
            (initUpdatableJvmState [(0, created), (1, .ext .unit)] midSt.heap midSt.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: recv :: self :: rest =>
      match Jvm.runJvmRes updatableBaseHooks 25 PowerableUpdatable_update_2_1_create_prog
          (initUpdatableJvmState [(0, self), (1, recv), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: self :: rest =>
      match Jvm.runJvmRes updatableBaseHooks 260 PowerableUpdatable_update_2_1_invokeSuspend_prog
          (initUpdatableJvmState [(0, self), (1, arg)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: self :: rest =>
      match Jvm.runJvmRes updatableBaseHooks 25 PowerableUpdatable_update_2_1_create_prog
          (initUpdatableJvmState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
      | some (created, midSt) =>
        match Jvm.runJvmRes updatableBaseHooks 260 PowerableUpdatable_update_2_1_invokeSuspend_prog
            (initUpdatableJvmState [(0, created), (1, .ext .unit)] midSt.heap midSt.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable" =>
    match method, desc, st.stack with
    | "press", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;", cont :: self :: rest =>
      match Jvm.runJvmRes updatableBaseHooks 200 PowerableUpdatable_press_prog
          (initUpdatableJvmState [(0, self), (1, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "update", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;", cont :: self :: rest =>
      match Jvm.runJvmRes updatableBaseHooks 150 PowerableUpdatable_update_prog
          (initUpdatableJvmState [(0, self), (1, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => updatableBaseHooks.stepInvokeVirtual st cls method desc

/-- Hooks extending `updatableBaseHooks` with intra-module coroutine virtual dispatch. -/
def updatableDispatchHooks : Jvm.JvmHooks UpdatableExt UpdatableHeap :=
  { updatableBaseHooks with stepInvokeVirtual := updatableDispatchStepInvokeVirtual }

local instance : Jvm.HasDefaultIsZero updatableBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero updatableDispatchHooks := ⟨rfl⟩

/-! ### `PowerableUpdatable$update$2$1$2$1` (`onReceive {}` clause, 5 methods) -/

theorem update_2_1_2_1_init_equiv (contId : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsUpdateOnReceive [])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 15 PowerableUpdatable_update_2_1_2_1_init_prog
        (initUpdatableJvmState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp jh0) =
        some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step

theorem update_2_1_2_1_invokeSuspend_equiv (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast
      (.instance clsUpdateOnReceive [("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 0), (1, .ext .unit)] hp jh0) =
        some (.ext .unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step

theorem update_2_1_2_1_create_equiv (contId : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsUpdateOnReceive [])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_2_1_create_prog
        (initUpdatableJvmState [(0, .heapRef 0), (1, .ext .unit), (2, .ext (.continuation contId))] hp jh0) =
        some (.heapRef 1, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step

theorem update_2_1_2_1_invoke_equiv (contId : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsUpdateOnReceive [])).2
    ∃ endSt,
      Jvm.runJvmRes updatableDispatchHooks 20 PowerableUpdatable_update_2_1_2_1_invoke_prog
        (initUpdatableJvmState [(0, .heapRef 0), (1, .ext .unit), (2, .ext (.continuation contId))] hp jh0) =
        some (.ext .unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step

theorem update_2_1_2_1_invoke_1_equiv (contId : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsUpdateOnReceive [])).2
    ∃ endSt,
      Jvm.runJvmRes updatableDispatchHooks 20 PowerableUpdatable_update_2_1_2_1_invoke_1_prog
        (initUpdatableJvmState [(0, .heapRef 0), (1, .ext .unit), (2, .ext (.continuation contId))] hp jh0) =
        some (.ext .unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step

/-! ### `PowerableUpdatable$update$2$1$2$2$1` (`onJoin {}` clause, 5 methods) -/

theorem update_2_1_2_2_1_init_equiv (contId : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsUpdateOnJoin [])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 15 PowerableUpdatable_update_2_1_2_2_1_init_prog
        (initUpdatableJvmState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp jh0) =
        some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step

theorem update_2_1_2_2_1_invokeSuspend_equiv (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast
      (.instance clsUpdateOnJoin [("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_2_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 0), (1, .ext .unit)] hp jh0) =
        some (.ext .unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step

theorem update_2_1_2_2_1_create_equiv (contId : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsUpdateOnJoin [])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_2_2_1_create_prog
        (initUpdatableJvmState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp jh0) =
        some (.heapRef 1, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step

theorem update_2_1_2_2_1_invoke_equiv (contId : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsUpdateOnJoin [])).2
    ∃ endSt,
      Jvm.runJvmRes updatableDispatchHooks 20 PowerableUpdatable_update_2_1_2_2_1_invoke_prog
        (initUpdatableJvmState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp jh0) =
        some (.ext .unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step

theorem update_2_1_2_2_1_invoke_1_equiv (contId : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsUpdateOnJoin [])).2
    ∃ endSt,
      Jvm.runJvmRes updatableDispatchHooks 20 PowerableUpdatable_update_2_1_2_2_1_invoke_1_prog
        (initUpdatableJvmState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp jh0) =
        some (.ext .unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step

/-! ### `PowerableUpdatable$update$2$1$1$2` (`launch { block() }`, 5 methods) -/

theorem update_2_1_1_2_init_equiv (contId : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsPowerableUpdatable [])).2
    let jh1 := (jh0.allocFast (.instance clsUpdateLaunchBlock [])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_1_2_init_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.continuation contId))] hp jh1) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "this$0" = some (.heapRef 0) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `launch { block() }` invokes `this$0.block(this)`, transitions `label` `0 → 1`, increments
`blockInvokedCount`, and suspends with `COROUTINE_SUSPENDED`. -/
theorem update_2_1_1_2_invokeSuspend_suspends (blockId : Nat) (hp : UpdatableHeap)
    (hsusp : hp.blockSuspends = true) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast
      (.instance clsPowerableUpdatable [("block", .ext (.blockFn blockId))])).2
    let jh1 := (jh0.allocFast
      (.instance clsUpdateLaunchBlock [("this$0", .heapRef 0), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 35 PowerableUpdatable_update_2_1_1_2_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      endSt.heap.blockInvokedCount = hp.blockInvokedCount + 1 := by
  rcases hp with ⟨nm, lm, mu, mls, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
    cs, cajs, ss, sc, lsr, lsj, ni, it, llb, lcs⟩
  dsimp only at hsusp; subst hsusp
  dsimp only
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem update_2_1_1_2_create_equiv (scopeId contId : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsPowerableUpdatable [])).2
    let jh1 := (jh0.allocFast (.instance clsUpdateLaunchBlock [("this$0", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_1_2_create_prog
        (initUpdatableJvmState
          [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] hp jh1) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "this$0" = some (.heapRef 0) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem update_2_1_1_2_invoke_equiv (blockId scopeId contId : Nat) (hp : UpdatableHeap)
    (hsusp : hp.blockSuspends = true) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast
      (.instance clsPowerableUpdatable [("block", .ext (.blockFn blockId))])).2
    let jh1 := (jh0.allocFast (.instance clsUpdateLaunchBlock [("this$0", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes updatableDispatchHooks 20 PowerableUpdatable_update_2_1_1_2_invoke_prog
        (initUpdatableJvmState
          [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] hp jh1) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.blockInvokedCount = hp.blockInvokedCount + 1 := by
  rcases hp with ⟨nm, lm, mu, mls, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
    cs, cajs, ss, sc, lsr, lsj, ni, it, llb, lcs⟩
  dsimp only at hsusp; subst hsusp
  dsimp only
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem update_2_1_1_2_invoke_1_equiv (blockId scopeId contId : Nat) (hp : UpdatableHeap)
    (hsusp : hp.blockSuspends = true) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast
      (.instance clsPowerableUpdatable [("block", .ext (.blockFn blockId))])).2
    let jh1 := (jh0.allocFast (.instance clsUpdateLaunchBlock [("this$0", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes updatableDispatchHooks 20 PowerableUpdatable_update_2_1_1_2_invoke_1_prog
        (initUpdatableJvmState
          [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] hp jh1) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.blockInvokedCount = hp.blockInvokedCount + 1 := by
  rcases hp with ⟨nm, lm, mu, mls, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
    cs, cajs, ss, sc, lsr, lsj, ni, it, llb, lcs⟩
  dsimp only at hsusp; subst hsusp
  dsimp only
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### `PowerableUpdatable$press$1` & `PowerableUpdatable$update$1` (4 methods) -/

theorem press_1_init_equiv (contId : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsPowerableUpdatable [])).2
    let jh1 := (jh0.allocFast (.instance clsPressCont [])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 15 PowerableUpdatable_press_1_init_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.continuation contId))] hp jh1) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "this$0" = some (.heapRef 0) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `PowerableUpdatable$press$1.invokeSuspend` resumes `press()` from label 1 (`activePushesMutex.lock`
completed), sends the tick, appends the push, unlocks `activePushesMutex`, and suspends at
`awaitCancellation()` with `label = 3`. -/
theorem press_1_invokeSuspend_equiv :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsArrayList [("listId", .i32 0)])).2
    let jh1 := (jh0.allocFast (.instance clsPowerableUpdatable
      [("mutex", .ext (.mutex 0)),
       ("activePushesMutex", .ext (.mutex 1)),
       ("activePushes", .heapRef 0),
       ("newActivePushesTick", .ext (.channel 0))])).2
    let jh2 := (jh1.allocFast (.instance clsPressCont
      [("this$0", .heapRef 1), ("label", .i32 1), ("result", .ext .unit),
       ("L$0", .ext (.deferred 0)), ("L$1", .ext (.mutex 1))])).2
    let hp0 : UpdatableHeap := {
      nextMutexId := 2
      lockedMutexes := [1]
      nextChannelId := 1
      nextPushId := 1
      nextListId := 1
      pushLists := [(0, [])]
    }
    ∃ endSt,
      Jvm.runJvmRes updatableDispatchHooks 30 PowerableUpdatable_press_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 2), (1, .ext .unit)] hp0 jh2) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "label" = some (.i32 3) ∧
      endSt.heap.getPushList 0 = [0] ∧
      endSt.heap.tickPending = true ∧
      endSt.heap.isMutexLocked 1 = false := by
  dsimp only
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem update_1_init_equiv (contId : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsPowerableUpdatable [])).2
    let jh1 := (jh0.allocFast (.instance clsUpdateCont [])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 15 PowerableUpdatable_update_1_init_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.continuation contId))] hp jh1) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "this$0" = some (.heapRef 0) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `PowerableUpdatable$update$1.invokeSuspend` resumes `update()` from label 1 (`mutex.lock`
completed), enters `coroutineScope { ... }`, and suspends with `label = 2`. -/
theorem update_1_invokeSuspend_equiv :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsPowerableUpdatable
      [("mutex", .ext (.mutex 0))])).2
    let jh1 := (jh0.allocFast (.instance clsUpdateCont
      [("this$0", .heapRef 0), ("label", .i32 1), ("result", .ext .unit),
       ("L$0", .ext (.mutex 0))])).2
    let hp0 : UpdatableHeap := { nextMutexId := 1, lockedMutexes := [0], coroutineScopeSuspends := true }
    ∃ endSt,
      Jvm.runJvmRes updatableDispatchHooks 30 PowerableUpdatable_update_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .ext .unit)] hp0 jh1) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 2) ∧
      endSt.heap.isMutexLocked 0 = true := by
  dsimp only
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

end Updatable.KotlinJvmVerification

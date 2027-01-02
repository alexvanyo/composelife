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
import Jvm.Coroutines
import JvmSemantics
import ComposeLife.Updatable.Contract
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.BindingsAndHelpers
import proofs.KotlinJvmEquiv.InnerCoroutines

namespace Updatable.KotlinJvmVerification
open Updatable.JvmVerification
open Updatable.KotlinJvmBytecode
open Jvm.Coroutines

set_option maxRecDepth 8000

local instance : Jvm.HasDefaultIsZero updatableBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero updatableDispatchHooks := ⟨rfl⟩

/-- `ResultKt.throwOnFailure` throw hook for `PowerableUpdatable` exception-handler proofs. -/
def updatableThrowHook : Jvm.JvmThrowHook UpdatableExt UpdatableHeap :=
  coroThrowOnFailureHook updatableExtractFailure?

/-- Canonical heap layout containing an `ArrayList` at addr 0 (`listId = 0`) and an initialized
`PowerableUpdatable` at addr 1 (`mutex = 0`, `activePushesMutex = 1`, `activePushes = addr 0`,
`newActivePushesTick = channel 0`, `block = blockFn blockId`). -/
def mkPowerableHeap (blockId : Nat) : Jvm.JvmHeap UpdatableExt :=
  let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsArrayList [("listId", .i32 0)])).2
  (jh0.allocFast (.instance clsPowerableUpdatable
    [("block", .ext (.blockFn blockId)),
     ("mutex", .ext (.mutex 0)),
     ("activePushesMutex", .ext (.mutex 1)),
     ("activePushes", .heapRef 0),
     ("newActivePushesTick", .ext (.channel 0))])).2

/-! ### `PowerableUpdatable.update` (1 method + cancellation handler) -/

/-- Calling `PowerableUpdatable.update(cont)` acquires `mutex` (id 0), allocates the
`$update$2$1` coroutine loop body, invokes `coroutineScope`, and suspends with
`COROUTINE_SUSPENDED` (`label = 2`), leaving `mutex` held. -/
theorem powerableUpdatable_update_acquires_mutex_and_suspends (blockId contId : Nat)
    (hp : UpdatableHeap)
    (hmuxNoSusp : hp.mutexLockSuspends = false)
    (hscopeSusp : hp.coroutineScopeSuspends = true)
    (hmuxFree : hp.isMutexLocked 0 = false) :
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 120 PowerableUpdatable_update_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .ext (.continuation contId))] hp
          (mkPowerableHeap blockId)) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "label" = some (.i32 2) ∧
      endSt.heap.isMutexLocked 0 = true ∧
      endSt.heap.lastCoroutineScopeFnAddr = some 3 := by
  rcases hp with ⟨nm, lm, mu, mls, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
    cs, cajs, ss, sc, lsr, lsj, ni, it, llb, lcs⟩
  dsimp only [UpdatableHeap.isMutexLocked] at hmuxNoSusp hscopeSusp hmuxFree
  subst hmuxNoSusp hscopeSusp
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]
    jvm_auto_step 50; dsimp only
    simp only [UpdatableHeap.lockMutex, hmuxFree, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
  · refine ⟨rfl, ?_, rfl⟩
    simp [UpdatableHeap.isMutexLocked]

/-- Cancelling `PowerableUpdatable.update()` while suspended inside `coroutineScope` (`label = 2`)
delivers `CancellationException` into `PowerableUpdatable_update_handlers`, unlocking `mutex`
before rethrowing `CancellationException`. -/
theorem powerableUpdatable_update_cancellation_unlocks_mutex (blockId : Nat) :
    let jh0 := mkPowerableHeap blockId
    let jh1 := (jh0.allocFast (.instance clsUpdateCont
      [("this$0", .heapRef 1), ("label", .i32 (2 ||| 2147483648)),
       ("result", .ext (.resultFailure .cancelEx)),
       ("L$0", .ext (.mutex 0))])).2
    let hp0 : UpdatableHeap := { nextMutexId := 2, lockedMutexes := [0], nextChannelId := 1, nextListId := 1 }
    ∃ endSt,
      Jvm.runJvmResWithHandlers updatableBaseHooks PowerableUpdatable_update_handlers
        updatableThrowHook 120 PowerableUpdatable_update_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .heapRef 2)] hp0 jh1) =
        some (.thrown (.ext .cancelEx), endSt) ∧
      endSt.heap.isMutexLocked 0 = false ∧
      endSt.heap.mutexUnlockCount = 1 := by
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-! ### `PowerableUpdatable.press` (1 method + nested `finally` cancellation handlers) -/

/-- Calling `PowerableUpdatable.press(cont)` creates a fresh `CompletableDeferred` push token `pid`,
locks `activePushesMutex`, sends a tick on `newActivePushesTick`, prunes completed pushes, appends
`pid` to `activePushes`, unlocks `activePushesMutex`, and suspends at `awaitCancellation()`
(`label = 3`, `L$0 = .ext (.deferred pid)`). -/
theorem powerableUpdatable_press_registers_push_and_suspends (blockId contId : Nat)
    (existingPushes : List Nat) (pid : Nat) :
    let hp0 : UpdatableHeap := {
      nextMutexId := 2
      lockedMutexes := []
      nextChannelId := 1
      nextPushId := pid
      nextListId := 1
      pushLists := [(0, existingPushes)]
      completedPushes := []
    }
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 180 PowerableUpdatable_press_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .ext (.continuation contId))] hp0
          (mkPowerableHeap blockId)) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "label" = some (.i32 3) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "L$0" = some (.ext (.deferred pid)) ∧
      endSt.heap.tickPending = true ∧
      endSt.heap.isMutexLocked 1 = false ∧
      endSt.heap.getPushList 0 = existingPushes ++ [pid] ∧
      endSt.heap.livePushCount 0 = existingPushes.length + 1 := by
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [UpdatableHeap.getPushList, UpdatableHeap.setPushList, UpdatableHeap.lockMutex,
        UpdatableHeap.unlockMutex]
      simp
    · simp only [UpdatableHeap.livePushCount, UpdatableHeap.getPushList, UpdatableHeap.setPushList,
        UpdatableHeap.lockMutex, UpdatableHeap.unlockMutex]
      simp

/-- Cancelling `PowerableUpdatable.press()` while suspended at `awaitCancellation()` (`label = 3`)
runs the lifted outer `finally` handler in `PowerableUpdatable_press_handlers`, cancelling `push`
(`Job.cancel$default(push, null, 1, null)`) so `pid ∈ completedPushes` and `pushCancelCount`
increments before rethrowing `CancellationException`. -/
theorem powerableUpdatable_press_cancellation_cancels_push (blockId pid : Nat) :
    let jh0 := mkPowerableHeap blockId
    let jh1 := (jh0.allocFast (.instance clsPressCont
      [("this$0", .heapRef 1), ("label", .i32 (3 ||| 2147483648)),
       ("result", .ext (.resultFailure .cancelEx)),
       ("L$0", .ext (.deferred pid)), ("L$1", .null)])).2
    let hp0 : UpdatableHeap := {
      nextMutexId := 2
      nextChannelId := 1
      nextPushId := pid + 1
      nextListId := 1
      pushLists := [(0, [pid])]
      completedPushes := []
    }
    ∃ endSt,
      Jvm.runJvmResWithHandlers updatableBaseHooks PowerableUpdatable_press_handlers
        updatableThrowHook 120 PowerableUpdatable_press_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .heapRef 2)] hp0 jh1) =
        some (.thrown (.ext .cancelEx), endSt) ∧
      endSt.heap.completedPushes = [pid] ∧
      endSt.heap.pushCancelCount = 1 ∧
      endSt.heap.livePushCount 0 = 0 := by
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · refine ⟨rfl, rfl, ?_⟩
    simp [UpdatableHeap.livePushCount, UpdatableHeap.getPushList, UpdatableHeap.cancelPush]

/-- Cancelling `PowerableUpdatable.press()` while suspended at `newActivePushesTick.send(Unit)`
(`label = 2`, inside `activePushesMutex.withLock`) unwinds BOTH nested `finally` blocks in
`PowerableUpdatable_press_handlers`: unlocks `activePushesMutex` AND cancels `push`. -/
theorem powerableUpdatable_press_send_cancellation_unlocks_and_cancels_push (blockId pid : Nat) :
    let jh0 := mkPowerableHeap blockId
    let jh1 := (jh0.allocFast (.instance clsPressCont
      [("this$0", .heapRef 1), ("label", .i32 (2 ||| 2147483648)),
       ("result", .ext (.resultFailure .cancelEx)),
       ("L$0", .ext (.deferred pid)), ("L$1", .ext (.mutex 1))])).2
    let hp0 : UpdatableHeap := {
      nextMutexId := 2
      lockedMutexes := [1]
      nextChannelId := 1
      nextPushId := pid + 1
      nextListId := 1
      pushLists := [(0, [])]
      completedPushes := []
    }
    ∃ endSt,
      Jvm.runJvmResWithHandlers updatableBaseHooks PowerableUpdatable_press_handlers
        updatableThrowHook 140 PowerableUpdatable_press_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .heapRef 2)] hp0 jh1) =
        some (.thrown (.ext .cancelEx), endSt) ∧
      endSt.heap.isMutexLocked 1 = false ∧
      endSt.heap.mutexUnlockCount = 1 ∧
      endSt.heap.completedPushes = [pid] ∧
      endSt.heap.pushCancelCount = 1 := by
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### `PowerableUpdatable$update$2$1` (5 methods + loop behavioral proofs) -/

theorem update_2_1_init_equiv (contId : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsPowerableUpdatable [])).2
    let jh1 := (jh0.allocFast (.instance clsUpdateLoop [])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 20 PowerableUpdatable_update_2_1_init_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.continuation contId))] hp jh1) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "this$0" = some (.heapRef 0) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem update_2_1_create_equiv (scopeId contId : Nat) (hp : UpdatableHeap) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsPowerableUpdatable [])).2
    let jh1 := (jh0.allocFast (.instance clsUpdateLoop [("this$0", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 25 PowerableUpdatable_update_2_1_create_prog
        (initUpdatableJvmState
          [(0, .heapRef 1), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] hp jh1) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "this$0" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "L$0" = some (.ext (.coroutineScope scopeId)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-- Entering `PowerableUpdatable$update$2$1.invokeSuspend` at `label = 0` when unpressed
(`activePushes = []`): acquires and releases `activePushesMutex`, leaves `jobRef.element = null`,
performs ZERO `block()` launches, registers `newActivePushesTick.onReceive` on `SelectImplementation`,
and suspends at `doSelect` (`label = 3`, `COROUTINE_SUSPENDED`). -/
theorem update_2_1_unpressed_suspends_without_launching (blockId scopeId : Nat) :
    let jh0 := mkPowerableHeap blockId
    let jh1 := (jh0.allocFast (.instance clsUpdateLoop
      [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)), ("label", .i32 0)])).2
    let hp0 : UpdatableHeap := {
      nextMutexId := 2
      nextChannelId := 1
      nextListId := 1
      pushLists := [(0, [])]
      selectSuspends := true
    }
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 260 PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 2), (1, .ext .unit)] hp0 jh1) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "label" = some (.i32 3) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "element" = some .null ∧
      endSt.heap.blockLaunchCount = 0 ∧
      endSt.heap.blockCancelCount = 0 ∧
      endSt.heap.isMutexLocked 1 = false ∧
      endSt.heap.lastSelectOnReceive = true ∧
      endSt.heap.lastSelectOnJoinPushes = [] := by
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem update_2_1_invoke_equiv (blockId scopeId contId : Nat) :
    let jh0 := mkPowerableHeap blockId
    let jh1 := (jh0.allocFast (.instance clsUpdateLoop [("this$0", .heapRef 1)])).2
    let hp0 : UpdatableHeap := {
      nextMutexId := 2
      nextChannelId := 1
      nextListId := 1
      pushLists := [(0, [])]
      selectSuspends := true
    }
    ∃ endSt,
      Jvm.runJvmRes updatableDispatchHooks 30 PowerableUpdatable_update_2_1_invoke_prog
        (initUpdatableJvmState
          [(0, .heapRef 2), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp0 jh1) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.blockLaunchCount = 0 := by
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem update_2_1_invoke_1_equiv (blockId scopeId contId : Nat) :
    let jh0 := mkPowerableHeap blockId
    let jh1 := (jh0.allocFast (.instance clsUpdateLoop [("this$0", .heapRef 1)])).2
    let hp0 : UpdatableHeap := {
      nextMutexId := 2
      nextChannelId := 1
      nextListId := 1
      pushLists := [(0, [])]
      selectSuspends := true
    }
    ∃ endSt,
      Jvm.runJvmRes updatableDispatchHooks 30 PowerableUpdatable_update_2_1_invoke_1_prog
        (initUpdatableJvmState
          [(0, .heapRef 2), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp0 jh1) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.blockLaunchCount = 0 := by
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- Resuming the `update$2$1` loop from `label = 3` when pressed by caller `pid` and no job is
running (`jobRef.element = null`): launches `block()` ONCE (`blockLaunchCount + 1`), stores
`.ext (.job jid)` in `jobRef.element`, unlocks `activePushesMutex`, registers both `onReceive`
and `onJoin(pid)` on `SelectImplementation`, and suspends at `doSelect`. -/
theorem update_2_1_pressed_launches_block_once (blockId scopeId pid jid nextPush : Nat) :
    let jh0 := mkPowerableHeap blockId
    let jh1 := (jh0.allocFast (.instance clsRefObjectRef [("element", .null)])).2
    let jh2 := (jh1.allocFast (.instance clsUpdateLoop
      [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
       ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
       ("label", .i32 3)])).2
    let hp0 : UpdatableHeap := {
      nextMutexId := 2
      nextChannelId := 1
      tickPending := true
      nextPushId := nextPush
      nextListId := 1
      pushLists := [(0, [pid])]
      completedPushes := []
      nextJobId := jid
      selectSuspends := true
    }
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 300 PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)] hp0 jh2) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "element" = some (.ext (.job jid)) ∧
      endSt.heap.blockLaunchCount = 1 ∧
      endSt.heap.blockCancelCount = 0 ∧
      endSt.heap.isMutexLocked 1 = false ∧
      endSt.heap.lastSelectOnReceive = true ∧
      endSt.heap.lastSelectOnJoinPushes = [pid] := by
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]
    jvm_auto_step
    jvm_step_n 1
    jvm_auto_step
    jvm_step_n 1
    jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Concurrent `press()` callers share the powered job: when a second caller `p2` joins an
already-active caller `p1` while `jobRef.element = .ext (.job jid)`, resuming `update$2$1`
keeps `jobRef.element = .ext (.job jid)` WITHOUT launching a second job (`blockLaunchCount` and
`blockCancelCount` unchanged) and registers `onJoin` for BOTH `[p1, p2]`. -/
theorem update_2_1_concurrent_press_shares_job (blockId scopeId p1 p2 jid nextPush launches : Nat) :
    let jh0 := mkPowerableHeap blockId
    let jh1 := (jh0.allocFast (.instance clsRefObjectRef [("element", .ext (.job jid))])).2
    let jh2 := (jh1.allocFast (.instance clsUpdateLoop
      [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
       ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
       ("label", .i32 3)])).2
    let hp0 : UpdatableHeap := {
      nextMutexId := 2
      nextChannelId := 1
      tickPending := true
      nextPushId := nextPush
      nextListId := 1
      pushLists := [(0, [p1, p2])]
      completedPushes := []
      nextJobId := jid + 1
      blockLaunchCount := launches
      selectSuspends := true
    }
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 320 PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)] hp0 jh2) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "element" = some (.ext (.job jid)) ∧
      endSt.heap.blockLaunchCount = launches ∧
      endSt.heap.blockCancelCount = 0 ∧
      endSt.heap.isMutexLocked 1 = false ∧
      endSt.heap.lastSelectOnJoinPushes = [p1, p2] := by
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]
    jvm_auto_step
    jvm_step_n 1
    jvm_auto_step
    jvm_step_n 1
    jvm_auto_step
    jvm_step_n 1
    jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Partial release: cancelling only the first concurrent press (`p1 ∈ completedPushes`, `p2 ≠ p1`)
prunes `p1` from `activePushes` (leaving `[p2]`) while keeping the shared `job jid` running with
zero cancellations and zero relaunches. -/
theorem update_2_1_partial_release_keeps_shared_job (blockId scopeId p1 p2 jid nextPush launches : Nat)
    (hne : p2 ≠ p1) :
    let jh0 := mkPowerableHeap blockId
    let jh1 := (jh0.allocFast (.instance clsRefObjectRef [("element", .ext (.job jid))])).2
    let jh2 := (jh1.allocFast (.instance clsUpdateLoop
      [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
       ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
       ("label", .i32 3)])).2
    let hp0 : UpdatableHeap := {
      nextMutexId := 2
      nextChannelId := 1
      nextPushId := nextPush
      nextListId := 1
      pushLists := [(0, [p1, p2])]
      completedPushes := [p1]
      nextJobId := jid + 1
      blockLaunchCount := launches
      selectSuspends := true
    }
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 320 PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)] hp0 jh2) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "element" = some (.ext (.job jid)) ∧
      endSt.heap.getPushList 0 = [p2] ∧
      endSt.heap.livePushCount 0 = 1 ∧
      endSt.heap.blockLaunchCount = launches ∧
      endSt.heap.blockCancelCount = 0 ∧
      endSt.heap.lastSelectOnJoinPushes = [p2] := by
  have hbeqFalse : (p2 == p1) = false := beq_false_of_ne hne
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]
    jvm_auto_step
    jvm_step_n 1
    jvm_auto_step
    simp only [UpdatableHeap.getPushList, UpdatableHeap.setPushList, UpdatableHeap.lockMutex,
      Bool.false_eq_true, ↓reduceIte, List.contains_cons, List.contains_nil,
      List.filter, List.find?, List.isEmpty, beq_self_eq_true, hbeqFalse,
      Bool.or_false, Bool.not_true, Bool.not_false, UInt32.toNat_zero]
    jvm_auto_step
    jvm_step_n 1
    jvm_auto_step
  · refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
    simp [UpdatableHeap.livePushCount, UpdatableHeap.getPushList,
      UpdatableHeap.unlockMutex, UpdatableHeap.setIter, hne]

/-- Final release: cancelling the last active push (`p2 ∈ completedPushes`) causes `update$2$1` to
prune `activePushes` to `[]`, invoke `JobKt.cancelAndJoin(job)` (`blockCancelCount + 1`), clear
`jobRef.element = null`, unlock `activePushesMutex`, and suspend waiting for the next press. -/
theorem update_2_1_final_release_cancels_and_clears_job (blockId scopeId p2 jid nextPush launches cancels : Nat) :
    let jh0 := mkPowerableHeap blockId
    let jh1 := (jh0.allocFast (.instance clsRefObjectRef [("element", .ext (.job jid))])).2
    let jh2 := (jh1.allocFast (.instance clsUpdateLoop
      [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
       ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
       ("label", .i32 3)])).2
    let hp0 : UpdatableHeap := {
      nextMutexId := 2
      nextChannelId := 1
      nextPushId := nextPush
      nextListId := 1
      pushLists := [(0, [p2])]
      completedPushes := [p2]
      nextJobId := jid + 1
      blockLaunchCount := launches
      blockCancelCount := cancels
      cancelAndJoinSuspends := false
      selectSuspends := true
    }
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 300 PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)] hp0 jh2) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "element" = some .null ∧
      endSt.heap.getPushList 0 = [] ∧
      endSt.heap.livePushCount 0 = 0 ∧
      endSt.heap.blockLaunchCount = launches ∧
      endSt.heap.blockCancelCount = cancels + 1 ∧
      endSt.heap.isMutexLocked 1 = false ∧
      endSt.heap.lastSelectOnJoinPushes = [] := by
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]
    jvm_auto_step
    jvm_step_n 1
    jvm_auto_step
    simp only [UpdatableHeap.getPushList, UpdatableHeap.setPushList, UpdatableHeap.lockMutex,
      Bool.false_eq_true, ↓reduceIte, List.contains_cons, List.contains_nil,
      List.filter, List.find?, List.isEmpty, beq_self_eq_true,
      Bool.or_false, Bool.not_true, UInt32.toNat_zero]
    jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cancellation during `job.cancelAndJoin()` inside `update$2$1` (`label = 2`) runs the lifted
exception handler (`PowerableUpdatable_update_2_1_invokeSuspend_handlers`), unlocking
`activePushesMutex` before rethrowing `CancellationException`. -/
theorem update_2_1_cancelAndJoin_failure_unlocks_mutex (blockId scopeId : Nat) :
    let jh0 := mkPowerableHeap blockId
    let jh1 := (jh0.allocFast (.instance clsRefObjectRef [("element", .ext (.job 0))])).2
    let jh2 := (jh1.allocFast (.instance clsRefObjectRef [("element", .heapRef 0)])).2
    let jh3 := (jh2.allocFast (.instance clsUpdateLoop
      [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
       ("L$1", .heapRef 2), ("L$2", .heapRef 3), ("L$3", .ext (.mutex 1)),
       ("L$4", .null), ("label", .i32 2)])).2
    let hp0 : UpdatableHeap := {
      nextMutexId := 2
      lockedMutexes := [1]
      nextChannelId := 1
      nextListId := 1
    }
    ∃ endSt,
      Jvm.runJvmResWithHandlers updatableBaseHooks PowerableUpdatable_update_2_1_invokeSuspend_handlers
        updatableThrowHook 120 PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 4), (1, .ext (.resultFailure .cancelEx))] hp0 jh3) =
        some (.thrown (.ext .cancelEx), endSt) ∧
      endSt.heap.isMutexLocked 1 = false ∧
      endSt.heap.mutexUnlockCount = 1 := by
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-! ### Master End-to-End Behavioral Composition & Exported Callee Contract -/

/-- Master end-to-end bytecode behavioral theorem for `PowerableUpdatable`:
composes the real lifted JVM bytecode of `PowerableUpdatable.press()`,
`PowerableUpdatable$update$2$1.invokeSuspend`, and cancellation across the full lifecycle:
1. Powered without press: 0 `block()` launches.
2. First `press()` registers push `0` -> loop launches `block()` once (`job 0`).
3. Second concurrent `press()` registers push `1` -> loop shares `job 0` without relaunching.
4. Partial release (push `0` cancelled) -> loop prunes push `0` and keeps `job 0` running.
5. Final release (push `1` cancelled) -> loop cancels and clears `job 0` (`1` launch, `1` cancel). -/
theorem powerableUpdatable_full_bytecode_lifecycle (blockId scopeId : Nat) :
    -- 1. Powered without press: 0 launches
    (∃ st0,
      Jvm.runJvmRes updatableBaseHooks 260 PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 2), (1, .ext .unit)]
          { nextMutexId := 2, nextChannelId := 1, nextListId := 1,
            pushLists := [(0, [])], selectSuspends := true }
          ((mkPowerableHeap blockId).allocFast (.instance clsUpdateLoop
            [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)), ("label", .i32 0)])).2) =
        some (.ext .coroutineSuspended, st0) ∧
      st0.heap.blockLaunchCount = 0) ∧
    -- 2. First press registers push 0 -> loop launches job 0 once
    (∃ stP1 stL1,
      Jvm.runJvmRes updatableBaseHooks 180 PowerableUpdatable_press_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .ext (.continuation 1))]
          { nextMutexId := 2, lockedMutexes := [], nextChannelId := 1, nextPushId := 0,
            nextListId := 1, pushLists := [(0, [])], completedPushes := [] }
          (mkPowerableHeap blockId)) =
        some (.ext .coroutineSuspended, stP1) ∧
      stP1.heap.getPushList 0 = [0] ∧
      Jvm.runJvmRes updatableBaseHooks 300 PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)]
          { nextMutexId := 2, nextChannelId := 1, tickPending := true,
            nextPushId := 1, nextListId := 1, pushLists := [(0, [0])],
            completedPushes := [], nextJobId := 0, selectSuspends := true }
          ((((mkPowerableHeap blockId).allocFast (.instance clsRefObjectRef [("element", .null)])).2).allocFast
            (.instance clsUpdateLoop
              [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
               ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
               ("label", .i32 3)])).2) =
        some (.ext .coroutineSuspended, stL1) ∧
      stL1.jvmHeap.readField? (.heapRef 2) "element" = some (.ext (.job 0)) ∧
      stL1.heap.blockLaunchCount = 1) ∧
    -- 3. Second concurrent press registers push 1 -> loop shares job 0 (still 1 launch)
    (∃ stP2 stL2,
      Jvm.runJvmRes updatableBaseHooks 180 PowerableUpdatable_press_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .ext (.continuation 2))]
          { nextMutexId := 2, lockedMutexes := [], nextChannelId := 1, nextPushId := 1,
            nextListId := 1, pushLists := [(0, [0])], completedPushes := [] }
          (mkPowerableHeap blockId)) =
        some (.ext .coroutineSuspended, stP2) ∧
      stP2.heap.getPushList 0 = [0, 1] ∧
      Jvm.runJvmRes updatableBaseHooks 320 PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)]
          { nextMutexId := 2, nextChannelId := 1, tickPending := true,
            nextPushId := 2, nextListId := 1, pushLists := [(0, [0, 1])],
            completedPushes := [], nextJobId := 1, blockLaunchCount := 1, selectSuspends := true }
          ((((mkPowerableHeap blockId).allocFast (.instance clsRefObjectRef [("element", .ext (.job 0))])).2).allocFast
            (.instance clsUpdateLoop
              [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
               ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
               ("label", .i32 3)])).2) =
        some (.ext .coroutineSuspended, stL2) ∧
      stL2.jvmHeap.readField? (.heapRef 2) "element" = some (.ext (.job 0)) ∧
      stL2.heap.blockLaunchCount = 1 ∧
      stL2.heap.blockCancelCount = 0) ∧
    -- 4. Partial release (cancel push 0) -> loop prunes push 0 and keeps job 0
    (∃ stL3,
      Jvm.runJvmRes updatableBaseHooks 320 PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)]
          { nextMutexId := 2, nextChannelId := 1,
            nextPushId := 2, nextListId := 1, pushLists := [(0, [0, 1])],
            completedPushes := [0], nextJobId := 1, blockLaunchCount := 1, selectSuspends := true }
          ((((mkPowerableHeap blockId).allocFast (.instance clsRefObjectRef [("element", .ext (.job 0))])).2).allocFast
            (.instance clsUpdateLoop
              [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
               ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
               ("label", .i32 3)])).2) =
        some (.ext .coroutineSuspended, stL3) ∧
      stL3.jvmHeap.readField? (.heapRef 2) "element" = some (.ext (.job 0)) ∧
      stL3.heap.getPushList 0 = [1] ∧
      stL3.heap.blockCancelCount = 0) ∧
    -- 5. Final release (cancel push 1) -> loop cancels and clears job 0
    (∃ stL4,
      Jvm.runJvmRes updatableBaseHooks 300 PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)]
          { nextMutexId := 2, nextChannelId := 1,
            nextPushId := 2, nextListId := 1, pushLists := [(0, [1])],
            completedPushes := [1], nextJobId := 1, blockLaunchCount := 1,
            blockCancelCount := 0, cancelAndJoinSuspends := false, selectSuspends := true }
          ((((mkPowerableHeap blockId).allocFast (.instance clsRefObjectRef [("element", .ext (.job 0))])).2).allocFast
            (.instance clsUpdateLoop
              [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
               ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
               ("label", .i32 3)])).2) =
        some (.ext .coroutineSuspended, stL4) ∧
      stL4.jvmHeap.readField? (.heapRef 2) "element" = some .null ∧
      stL4.heap.getPushList 0 = [] ∧
      stL4.heap.blockLaunchCount = 1 ∧
      stL4.heap.blockCancelCount = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨st0, hrun, _, _, hbl, _, _, _, _⟩ :=
      update_2_1_unpressed_suspends_without_launching blockId scopeId
    exact ⟨st0, hrun, hbl⟩
  · obtain ⟨stP1, hP1, _, _, _, _, hList1, _⟩ :=
      powerableUpdatable_press_registers_push_and_suspends blockId 1 [] 0
    obtain ⟨stL1, hL1, hJob1, hBl1, _, _, _, _⟩ :=
      update_2_1_pressed_launches_block_once blockId scopeId 0 0 1
    exact ⟨stP1, stL1, hP1, hList1, hL1, hJob1, hBl1⟩
  · obtain ⟨stP2, hP2, _, _, _, _, hList2, _⟩ :=
      powerableUpdatable_press_registers_push_and_suspends blockId 2 [0] 1
    obtain ⟨stL2, hL2, hJob2, hBl2, hBc2, _, _⟩ :=
      update_2_1_concurrent_press_shares_job blockId scopeId 0 1 0 2 1
    exact ⟨stP2, stL2, hP2, hList2, hL2, hJob2, hBl2, hBc2⟩
  · obtain ⟨stL3, hL3, hJob3, hList3, _, _, hBc3, _⟩ :=
      update_2_1_partial_release_keeps_shared_job blockId scopeId 0 1 0 2 1 (by decide)
    exact ⟨stL3, hL3, hJob3, hList3, hBc3⟩
  · obtain ⟨stL4, hL4, hJob4, hList4, _, hBl4, hBc4, _, _⟩ :=
      update_2_1_final_release_cancels_and_clears_job blockId scopeId 1 0 2 1 0
    exact ⟨stL4, hL4, hJob4, hList4, hBl4, hBc4⟩

/-! ### Reachable Heap Invariant & Genuine Bytecode Discharge of `UpdatableCalleeContract` -/

/-- Reachable heap invariant for `PowerableUpdatable`:
- Non-blocking fast-path suspension flags (`mutexLockSuspends = false`,
  `channelSendSuspends = false`, `cancelAndJoinSuspends = false`) and steady-state suspension
  points (`coroutineScopeSuspends = true`, `selectSuspends = true`).
- Uniqueness and freshness of push tokens: `activePushes` (list 0) has no duplicates, and every
  push token in `activePushes` or `completedPushes` is strictly less than `nextPushId`. -/
def isWellFormedUpdatableHeap (hp : UpdatableHeap) : Prop :=
  hp.mutexLockSuspends = false ∧
  hp.coroutineScopeSuspends = true ∧
  hp.channelSendSuspends = false ∧
  hp.cancelAndJoinSuspends = false ∧
  hp.selectSuspends = true ∧
  (hp.getPushList 0).Nodup ∧
  (∀ p ∈ hp.getPushList 0, p < hp.nextPushId) ∧
  (∀ p ∈ hp.completedPushes, p < hp.nextPushId)

instance (hp : UpdatableHeap) : Decidable (isWellFormedUpdatableHeap hp) := by
  unfold isWellFormedUpdatableHeap
  infer_instance

/-- Subtype of reachable, well-formed `UpdatableHeap` states for `UpdatableCalleeContract`. -/
abbrev UpdatableWellFormedHeap := { hp : UpdatableHeap // isWellFormedUpdatableHeap hp }

private def pbToWellFormed? (hp : UpdatableHeap) : Option UpdatableWellFormedHeap :=
  if h : isWellFormedUpdatableHeap hp then some ⟨hp, h⟩ else none

/-- Concrete non-vacuity witness: running the real lifted `PowerableUpdatable_init_prog`
constructor produces a heap satisfying `isWellFormedUpdatableHeap` with `mutex` unlocked and
`livePushCount 0 = 0`. -/
theorem powerableUpdatable_init_wellFormed_witness (blockId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsPowerableUpdatable [])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 60 PowerableUpdatable_init_prog
        (initUpdatableJvmState [(0, .heapRef 0), (1, .ext (.blockFn blockId))] {} jh0) =
        some (.unit, endSt) ∧
      isWellFormedUpdatableHeap endSt.heap ∧
      endSt.heap.isMutexLocked 0 = false ∧
      endSt.heap.livePushCount 0 = 0 := by
  dsimp only
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · refine ⟨?_, rfl, rfl⟩
    unfold isWellFormedUpdatableHeap UpdatableHeap.getPushList UpdatableHeap.setPushList
    simp

private theorem pb_getPushList_setPushList_self (hp : UpdatableHeap) (lid : Nat) (ps : List Nat) :
    (hp.setPushList lid ps).getPushList lid = ps := by
  simp [UpdatableHeap.getPushList, UpdatableHeap.setPushList]

private theorem pb_getIter_setIter_self (hp : UpdatableHeap) (iid : Nat) (ps : List Nat) :
    (hp.setIter iid ps).getIter iid = ps := by
  simp [UpdatableHeap.getIter, UpdatableHeap.setIter]

private theorem pb_filter_idempotent_append {α : Type} (p : α → Bool) (xs : List α) (x : α)
    (hx : p x = true) :
    ((xs.filter p ++ [x]).filter p).length = (xs.filter p).length + 1 := by
  rw [List.filter_append, List.filter_cons, hx]
  simp [List.filter_filter]

private theorem pb_filter_cancel_length (l cp : List Nat) (pid : Nat)
    (hnodup : l.Nodup) (hmem : pid ∈ l) (hnot : cp.contains pid = false) :
    (l.filter (fun p => !(pid :: cp).contains p)).length + 1 =
      (l.filter (fun p => !cp.contains p)).length := by
  induction l with
  | nil => cases hmem
  | cons a tl ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨haNotIn, htlNodup⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmemTl
    · have hEq : tl.filter (fun p => !(pid :: cp).contains p) =
          tl.filter (fun p => !cp.contains p) := by
        apply List.filter_congr
        intro x hx
        have hne : (x == pid) = false := beq_false_of_ne (fun h => haNotIn (h ▸ hx))
        simp only [List.contains_cons, hne, Bool.false_or]
      rw [List.filter_cons, List.filter_cons, hEq]
      have hHead : (pid :: cp).contains pid = true := by simp
      simp only [hHead, hnot, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
    · have hne : (a == pid) = false := beq_false_of_ne (fun h => haNotIn (h ▸ hmemTl))
      have hih := ih htlNodup hmemTl
      have hHead : (pid :: cp).contains a = cp.contains a := by
        simp only [List.contains_cons, hne, Bool.false_or]
      rw [List.filter_cons, List.filter_cons, hHead]
      cases cp.contains a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons] <;> omega

private theorem pb_find?_some_of_filter_pos {α : Type} (p : α → Bool) (l : List α)
    (h : (l.filter p).length > 0) :
    ∃ x, l.find? p = some x ∧ x ∈ l ∧ p x = true := by
  induction l with
  | nil => simp at h
  | cons a tl ih =>
    cases hpa : p a with
    | true => exact ⟨a, by simp [List.find?, hpa], List.mem_cons_self, hpa⟩
    | false =>
      simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨x, hf, hmem, hpx⟩ := ih h
      exact ⟨x, by simp [List.find?, hpa, hf], List.mem_cons_of_mem a hmem, hpx⟩

private theorem pb_update_enter_general (blockId contId : Nat) (hp : UpdatableHeap)
    (hmuxNoSusp : hp.mutexLockSuspends = false)
    (hscopeSusp : hp.coroutineScopeSuspends = true)
    (hmuxFree : hp.isMutexLocked 0 = false) :
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 120 PowerableUpdatable_update_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .ext (.continuation contId))] hp
          (mkPowerableHeap blockId)) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap = { hp.lockMutex 0 with lastCoroutineScopeFnAddr := some 3 } := by
  rcases hp with ⟨nm, lm, mu, mls, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
    cs, cajs, ss, sc, lsr, lsj, ni, it, llb, lcs⟩
  dsimp only [UpdatableHeap.isMutexLocked] at hmuxNoSusp hscopeSusp hmuxFree
  subst hmuxNoSusp hscopeSusp
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]
    jvm_auto_step 50; dsimp only
    simp only [UpdatableHeap.lockMutex, hmuxFree, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
  · dsimp only [UpdatableHeap.lockMutex]
    rw [hmuxFree]; rfl

private theorem pb_press_enter_general (blockId contId : Nat) (hp : UpdatableHeap)
    (hmuxNoSusp : hp.mutexLockSuspends = false)
    (hsendNoSusp : hp.channelSendSuspends = false) :
    let kept := (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p)
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks 180 PowerableUpdatable_press_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .ext (.continuation contId))] hp
          (mkPowerableHeap blockId)) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.mutexLockSuspends = false ∧
      endSt.heap.coroutineScopeSuspends = hp.coroutineScopeSuspends ∧
      endSt.heap.channelSendSuspends = false ∧
      endSt.heap.cancelAndJoinSuspends = hp.cancelAndJoinSuspends ∧
      endSt.heap.selectSuspends = hp.selectSuspends ∧
      endSt.heap.nextPushId = hp.nextPushId + 1 ∧
      endSt.heap.getPushList 0 = kept ++ [hp.nextPushId] ∧
      endSt.heap.completedPushes = hp.completedPushes := by
  rcases hp with ⟨nm, lm, mu, mls, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
    cs, cajs, ss, sc, lsr, lsj, ni, it, llb, lcs⟩
  dsimp only at hmuxNoSusp hsendNoSusp ⊢
  subst hmuxNoSusp hsendNoSusp
  cases hLock1 : lm.contains 1 with
  | false =>
    dsimp only [mkPowerableHeap]
    jvm_to_fast
    · dsimp only [initUpdatableJvmState, Jvm.initJvmState]
      jvm_auto_step 50; dsimp only
      simp only [UpdatableHeap.lockMutex, hLock1, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
      simp [UpdatableHeap.getPushList, UpdatableHeap.setPushList, UpdatableHeap.unlockMutex]
  | true =>
    dsimp only [mkPowerableHeap]
    jvm_to_fast
    · dsimp only [initUpdatableJvmState, Jvm.initJvmState]
      jvm_auto_step 50; dsimp only
      simp only [UpdatableHeap.lockMutex, hLock1, ↓reduceIte]
      jvm_auto_step
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
      simp [UpdatableHeap.getPushList, UpdatableHeap.setPushList, UpdatableHeap.unlockMutex]

private theorem pb_press_cancel_general (blockId pid : Nat) (hp : UpdatableHeap) :
    let jh0 := mkPowerableHeap blockId
    let jh1 := (jh0.allocFast (.instance clsPressCont
      [("this$0", .heapRef 1), ("label", .i32 (3 ||| 2147483648)),
       ("result", .ext (.resultFailure .cancelEx)),
       ("L$0", .ext (.deferred pid)), ("L$1", .null)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers updatableBaseHooks PowerableUpdatable_press_handlers
        updatableThrowHook 120 PowerableUpdatable_press_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .heapRef 2)] hp jh1) =
        some (.thrown (.ext .cancelEx), endSt) ∧
      endSt.heap = hp.cancelPush pid := by
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

private theorem pb_get?_allocFast_old (jh : Jvm.JvmHeap UpdatableExt) (obj : Jvm.HeapObj UpdatableExt)
    (addr : Nat) (o : Jvm.HeapObj UpdatableExt) (hget : jh.get? addr = some o) :
    (jh.allocFast obj).2.get? addr = some o := by
  have hlt : addr < jh.objects.size := Jvm.jvmHeap_get?_some_lt hget
  simp only [Jvm.JvmHeap.allocFast, Jvm.JvmHeap.get?, ← Array.getElem?_toList] at hget ⊢
  rw [List.getElem?_append_left (by simpa using hlt)]
  exact hget

private theorem pb_get?_allocFast_self (jh : Jvm.JvmHeap UpdatableExt) (obj : Jvm.HeapObj UpdatableExt) :
    (jh.allocFast obj).2.get? jh.objects.toList.length = some obj := by
  simp only [Jvm.JvmHeap.allocFast, Jvm.JvmHeap.get?, ← Array.getElem?_toList]
  simp

private theorem pb_readField_allocFast_old (jh : Jvm.JvmHeap UpdatableExt) (obj : Jvm.HeapObj UpdatableExt)
    (addr : Nat) (field : String) (v : UpdatableVal)
    (hget : jh.readField? (.heapRef addr) field = some v) :
    (jh.allocFast obj).2.readField? (.heapRef addr) field = some v := by
  simp only [Jvm.JvmHeap.readField?, Jvm.JvmHeap.allocFast] at hget ⊢
  cases h : jh.objects.toList[addr]? with
  | none => simp [h] at hget
  | some o =>
    have hlt : addr < jh.objects.toList.length := (List.getElem?_eq_some_iff.mp h).1
    rw [List.getElem?_append_left hlt, h]
    simpa [h] using hget

private theorem pb_get?_setFast_ne (jh : Jvm.JvmHeap UpdatableExt) (a b : Nat)
    (v : Jvm.HeapObj UpdatableExt) (hne : b ≠ a) :
    (jh.setFast a v).get? b = jh.get? b := by
  simp only [Jvm.JvmHeap.setFast, Jvm.JvmHeap.get?, ← Array.getElem?_toList]
  exact List.getElem?_set_ne (Ne.symm hne)

private theorem pb_get?_setFast_self (jh : Jvm.JvmHeap UpdatableExt) (a : Nat)
    (v : Jvm.HeapObj UpdatableExt) (hlt : a < jh.objects.size) :
    (jh.setFast a v).get? a = some v := by
  simp only [Jvm.JvmHeap.setFast, Jvm.JvmHeap.get?, ← Array.getElem?_toList]
  exact List.getElem?_set_self (by simpa using hlt)

private theorem pb_readField_setFast_ne (jh : Jvm.JvmHeap UpdatableExt) (a b : Nat)
    (v : Jvm.HeapObj UpdatableExt) (field : String) (hne : b ≠ a) :
    (jh.setFast a v).readField? (.heapRef b) field = jh.readField? (.heapRef b) field := by
  simp only [Jvm.JvmHeap.readField?, Jvm.JvmHeap.setFast]
  rw [List.getElem?_set_ne (Ne.symm hne)]

private theorem pb_readField_writeField_ne (jh : Jvm.JvmHeap UpdatableExt) (a b : Nat)
    (f1 f2 : String) (v : UpdatableVal) (hne : b ≠ a) :
    (jh.writeField a f1 v).readField? (.heapRef b) f2 = jh.readField? (.heapRef b) f2 := by
  unfold Jvm.JvmHeap.writeField
  cases jh.objects.toList[a]? with
  | none => rfl
  | some o =>
    cases o <;> try rfl
    exact pb_readField_setFast_ne jh a b _ f2 hne

private theorem pb_putfield_step_updateLoop
    (prog : List Jvm.JvmInstr) (fuel' pc' : Nat) (tail' : List Jvm.JvmInstr)
    (fname desc : String) (val : UpdatableVal) (stkRest : List UpdatableVal)
    (locs : Nat → UpdatableVal) (jhIn : Jvm.JvmHeap UpdatableExt)
    (fs : List (String × UpdatableVal)) (hpIn : UpdatableHeap)
    (hG : jhIn.get? 3 = some (.instance clsUpdateLoop fs))
    (hNar : Jvm.narrowForFieldDesc desc val = val) :
    Jvm.runJvmResFast updatableBaseHooks fuel'.succ prog pc'
      ((.putfield "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1" fname desc) :: tail')
      ⟨pc', val :: .heapRef 3 :: stkRest, locs, jhIn, hpIn⟩ =
    Jvm.runJvmResFast updatableBaseHooks fuel' prog (pc' + 1) tail'
      ⟨pc' + 1, stkRest, locs, jhIn.writeField 3 fname val, hpIn⟩ := by
  have hStep := Jvm.stepInstr_putfield_instance updatableBaseHooks (pc := pc') (addr := 3)
    (cls := "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1")
    (field := fname) (desc := desc) (objCls := clsUpdateLoop) (v := val)
    (rest := stkRest) (locs := locs) (jh := jhIn) (hp := hpIn) (fields := fs)
    hG (by simp [clsUpdateLoop]) hNar
  rw [Jvm.runJvmResFast_step_nonbranch _ _ _ _ _ _ _ rfl (by simp)]
  dsimp only
  rw [hStep]
  simp only [↓reduceIte]
  congr 1
  rcases jhIn with ⟨⟨objs⟩, statics⟩
  have hLt : 3 < objs.length := by
    simpa using Jvm.jvmHeap_get?_some_lt hG
  have hGL : objs[3]? = some (.instance clsUpdateLoop fs) := by
    simpa [Jvm.JvmHeap.get?, ← Array.getElem?_toList] using hG
  unfold Jvm.JvmHeap.set Jvm.JvmHeap.writeField Jvm.JvmHeap.setFast
  rw [hGL]
  simp [hLt, Array.set]

private theorem pb_invokespecial_step_updateOnJoin
    (prog : List Jvm.JvmInstr) (fuel' : Nat) (tail' : List Jvm.JvmInstr)
    (newAddr pid selectAddr : Nat) (locs : Nat → UpdatableVal)
    (jhAlloc : Jvm.JvmHeap UpdatableExt) (hp : UpdatableHeap)
    (hAllocGet : jhAlloc.get? newAddr = some (.instance clsUpdateOnJoin [])) :
    Jvm.runJvmResFast updatableBaseHooks fuel'.succ prog 244
      ((.invokespecial "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$2$1"
        "<init>" "(Lkotlin/coroutines/Continuation;)V") :: tail')
      ⟨244, [.null, .heapRef newAddr, .heapRef newAddr, .ext (.selectClause0 pid), .heapRef selectAddr],
        locs, jhAlloc, hp⟩ =
    Jvm.runJvmResFast updatableBaseHooks fuel' prog 245 tail'
      ⟨245, [.heapRef newAddr, .ext (.selectClause0 pid), .heapRef selectAddr],
        locs, jhAlloc.setFast newAddr (.instance clsUpdateOnJoin [("label", .i32 0)]), hp⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch _ _ _ _ _ _ _ rfl (by simp)]
  have hStep :
      Jvm.stepInstr updatableBaseHooks
        (.invokespecial "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$2$1"
          "<init>" "(Lkotlin/coroutines/Continuation;)V")
        ⟨244, [.null, .heapRef newAddr, .heapRef newAddr, .ext (.selectClause0 pid), .heapRef selectAddr],
          locs, jhAlloc, hp⟩ =
      .inl (some ⟨245, [.heapRef newAddr, .ext (.selectClause0 pid), .heapRef selectAddr],
        locs, jhAlloc.setFast newAddr (.instance clsUpdateOnJoin [("label", .i32 0)]), hp⟩) := by
    have hEq :
        Jvm.stepInstr updatableBaseHooks
          (.invokespecial "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$2$1"
            "<init>" "(Lkotlin/coroutines/Continuation;)V")
          ⟨244, [.null, .heapRef newAddr, .heapRef newAddr, .ext (.selectClause0 pid), .heapRef selectAddr],
            locs, jhAlloc, hp⟩ =
        (match jhAlloc.get? newAddr with
         | some (.instance "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$2$1" _) =>
           .inl (some ⟨245, [.heapRef newAddr, .ext (.selectClause0 pid), .heapRef selectAddr],
             locs, jhAlloc.setFast newAddr (.instance clsUpdateOnJoin [("label", .i32 0)]), hp⟩)
         | _ => .inr none) := by jvm_rfl
    rw [hEq, hAllocGet]
    rfl
  dsimp only
  rw [hStep]
  simp

private theorem pb_iter_next_step
    (prog : List Jvm.JvmInstr) (fuel' : Nat) (tail' : List Jvm.JvmInstr)
    (iid pid : Nat) (rest : List Nat) (locs : Nat → UpdatableVal)
    (jh : Jvm.JvmHeap UpdatableExt) (hp : UpdatableHeap)
    (hIter : hp.getIter iid = pid :: rest) :
    Jvm.runJvmResFast updatableBaseHooks fuel'.succ prog 231
      ((.invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;") :: tail')
      ⟨231, [.ext (.iter iid)], locs, jh, hp⟩ =
    Jvm.runJvmResFast updatableBaseHooks fuel' prog 232 tail'
      ⟨232, [.ext (.deferred pid)], locs, jh, hp.setIter iid rest⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch _ _ _ _ _ _ _ rfl (by simp)]
  have hStep :
      Jvm.stepInstr updatableBaseHooks
        (.invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;")
        ⟨231, [.ext (.iter iid)], locs, jh, hp⟩ =
      .inl (some ⟨232, [.ext (.deferred pid)], locs, jh, hp.setIter iid rest⟩) := by
    have hEq :
        Jvm.stepInstr updatableBaseHooks
          (.invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;")
          ⟨231, [.ext (.iter iid)], locs, jh, hp⟩ =
        (match hp.getIter iid with
         | pid' :: tl => .inl (some ⟨232, [.ext (.deferred pid')], locs, jh, hp.setIter iid tl⟩)
         | [] => .inr none) := by jvm_rfl
    rw [hEq, hIter]
  dsimp only
  rw [hStep]
  simp

private theorem pb_get?_writeField_instance_self
    (jh : Jvm.JvmHeap UpdatableExt) (addr : Nat) (cls fname : String) (v : UpdatableVal)
    (h : ∃ fs, jh.get? addr = some (.instance cls fs)) :
    ∃ fs', (jh.writeField addr fname v).get? addr = some (.instance cls fs') := by
  obtain ⟨fs, hG⟩ := h
  have hL : jh.objects.toList[addr]? = some (.instance cls fs) := by
    simpa [Jvm.JvmHeap.get?, ← Array.getElem?_toList] using hG
  refine ⟨(fname, v) :: fs.filter (fun p => p.1 != fname), ?_⟩
  simp only [Jvm.JvmHeap.writeField, hL]
  exact pb_get?_setFast_self jh addr _ (Jvm.jvmHeap_get?_some_lt hG)

private theorem pb_update_2_1_tail227_nil
    (extra : Nat) (locs : Nat → UpdatableVal) (jh : Jvm.JvmHeap UpdatableExt) (hp : UpdatableHeap)
    (iid selectAddr : Nat) (jobVal : UpdatableVal)
    (hloc0 : locs 0 = .heapRef 3)
    (hloc8 : locs 8 = .heapRef selectAddr)
    (hloc14 : locs 14 = .ext (.iter iid))
    (hloc18 : locs 18 = .ext .coroutineSuspended)
    (hJob : jh.readField? (.heapRef 2) "element" = some jobVal)
    (hThis : ∃ fs, jh.get? 3 = some (.instance clsUpdateLoop fs))
    (hIter : hp.getIter iid = [])
    (hSelSusp : hp.selectSuspends = true) :
    ∃ endSt,
      Jvm.runJvmResFast updatableBaseHooks (extra + 25 * ([] : List Nat).length + 40)
        PowerableUpdatable_update_2_1_invokeSuspend_prog 227
        (PowerableUpdatable_update_2_1_invokeSuspend_prog.drop 227) ⟨227, [], locs, jh, hp⟩ =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "element" = some jobVal ∧
      endSt.heap.mutexLockSuspends = hp.mutexLockSuspends ∧
      endSt.heap.coroutineScopeSuspends = hp.coroutineScopeSuspends ∧
      endSt.heap.channelSendSuspends = hp.channelSendSuspends ∧
      endSt.heap.cancelAndJoinSuspends = hp.cancelAndJoinSuspends ∧
      endSt.heap.selectSuspends = true ∧
      endSt.heap.nextPushId = hp.nextPushId ∧
      endSt.heap.pushLists = hp.pushLists ∧
      endSt.heap.completedPushes = hp.completedPushes ∧
      endSt.heap.blockLaunchCount = hp.blockLaunchCount ∧
      endSt.heap.blockCancelCount = hp.blockCancelCount := by
  rcases hp with ⟨nm, lm, mu, mls, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
    cs, cajs, ss, sc, lsr, lsj, ni, it, llb, lcs⟩
  dsimp only at hIter hSelSusp ⊢
  subst hSelSusp
  have hFuelEq : extra + 25 * ([] : List Nat).length + 40 = (extra + 7) + 33 := by simp
  have hExit :
      Jvm.runJvmResFast updatableBaseHooks ((extra + 7) + 33)
        PowerableUpdatable_update_2_1_invokeSuspend_prog 227
        (PowerableUpdatable_update_2_1_invokeSuspend_prog.drop 227)
        ⟨227, [], locs, jh, ⟨nm, lm, mu, mls, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc,
          pcc, bic, bs, cs, cajs, true, sc, lsr, lsj, ni, it, llb, lcs⟩⟩ =
      Jvm.runJvmResFast updatableBaseHooks ((extra + 7) + 30)
        PowerableUpdatable_update_2_1_invokeSuspend_prog 248
        (PowerableUpdatable_update_2_1_invokeSuspend_prog.drop 248)
        ⟨248, [], locs, jh, ⟨nm, lm, mu, mls, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc,
          pcc, bic, bs, cs, cajs, true, sc, lsr, lsj, ni, it, llb, lcs⟩⟩ := by
    jvm_step_n 1
    simp only [hloc14]
    jvm_step_n 1
    simp only [hIter, List.isEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    jvm_step_n 1
    rfl
  let jh1 := jh.writeField 3 "L$0" (locs 2)
  let jh2 := jh1.writeField 3 "L$1" (locs 3)
  let jh3 := jh2.writeField 3 "L$2" .null
  let jh4 := jh3.writeField 3 "L$3" .null
  let jh5 := jh4.writeField 3 "L$4" .null
  let jh6 := jh5.writeField 3 "label" (.i32 3)
  obtain ⟨fs0, hGet0⟩ := hThis
  obtain ⟨fs1, hGet1⟩ := pb_get?_writeField_instance_self jh 3 clsUpdateLoop "L$0" (locs 2) ⟨fs0, hGet0⟩
  obtain ⟨fs2, hGet2⟩ := pb_get?_writeField_instance_self jh1 3 clsUpdateLoop "L$1" (locs 3) ⟨fs1, hGet1⟩
  obtain ⟨fs3, hGet3⟩ := pb_get?_writeField_instance_self jh2 3 clsUpdateLoop "L$2" .null ⟨fs2, hGet2⟩
  obtain ⟨fs4, hGet4⟩ := pb_get?_writeField_instance_self jh3 3 clsUpdateLoop "L$3" .null ⟨fs3, hGet3⟩
  obtain ⟨fs5, hGet5⟩ := pb_get?_writeField_instance_self jh4 3 clsUpdateLoop "L$4" .null ⟨fs4, hGet4⟩
  have hEpi :
      Jvm.runJvmResFast updatableBaseHooks ((extra + 7) + 30)
        PowerableUpdatable_update_2_1_invokeSuspend_prog 248
        (PowerableUpdatable_update_2_1_invokeSuspend_prog.drop 248)
        ⟨248, [], locs, jh, ⟨nm, lm, mu, mls, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc,
          pcc, bic, bs, cs, cajs, true, sc, lsr, lsj, ni, it, llb, lcs⟩⟩ =
        some (.ext .coroutineSuspended,
          ⟨277, [.ext .coroutineSuspended, .ext .coroutineSuspended], locs, jh6,
            ⟨nm, lm, mu, mls, nc, cc, false, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
              cs, cajs, true, sc + 1, lsr, lsj, ni, it, llb, lcs⟩⟩) := by
    jvm_step_n 6
    simp only [hloc0, hloc8]
    rw [pb_putfield_step_updateLoop _ _ 254 _ "L$0" "Ljava/lang/Object;" (locs 2) _ locs jh fs0 _ hGet0 rfl]
    change Jvm.runJvmResFast _ _ _ _ _ ⟨_, _, _, jh1, _⟩ = _
    jvm_step_n 2
    simp only [hloc0]
    rw [pb_putfield_step_updateLoop _ _ 257 _ "L$1" "Ljava/lang/Object;" (locs 3) _ locs jh1 fs1 _ hGet1 rfl]
    change Jvm.runJvmResFast _ _ _ _ _ ⟨_, _, _, jh2, _⟩ = _
    jvm_step_n 3
    simp only [hloc0]
    rw [pb_putfield_step_updateLoop _ _ 261 _ "L$2" "Ljava/lang/Object;" .null _ locs jh2 fs2 _ hGet2 rfl]
    change Jvm.runJvmResFast _ _ _ _ _ ⟨_, _, _, jh3, _⟩ = _
    jvm_step_n 3
    simp only [hloc0]
    rw [pb_putfield_step_updateLoop _ _ 265 _ "L$3" "Ljava/lang/Object;" .null _ locs jh3 fs3 _ hGet3 rfl]
    change Jvm.runJvmResFast _ _ _ _ _ ⟨_, _, _, jh4, _⟩ = _
    jvm_step_n 2
    simp only [hloc0]
    rw [pb_putfield_step_updateLoop _ _ 268 _ "L$4" "Ljava/lang/Object;" .null _ locs jh4 fs4 _ hGet4 rfl]
    change Jvm.runJvmResFast _ _ _ _ _ ⟨_, _, _, jh5, _⟩ = _
    jvm_step_n 2
    simp only [hloc0]
    rw [pb_putfield_step_updateLoop _ _ 271 _ "label" "I" (.i32 3) _ locs jh5 fs5 _ hGet5 rfl]
    change Jvm.runJvmResFast _ _ _ _ _ ⟨_, _, _, jh6, _⟩ = _
    jvm_step_n 3
    simp only [hloc18]
    jvm_step_n 2
    simp only [hloc18]
    jvm_auto_step
  have hJobFinal : jh6.readField? (.heapRef 2) "element" = some jobVal := by
    simp only [jh6, jh5, jh4, jh3, jh2, jh1,
      pb_readField_writeField_ne _ 3 2 _ _ _ (by decide), hJob]
  refine ⟨⟨277, [.ext .coroutineSuspended, .ext .coroutineSuspended], locs, jh6,
    ⟨nm, lm, mu, mls, nc, cc, false, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
      cs, cajs, true, sc + 1, lsr, lsj, ni, it, llb, lcs⟩⟩, ?_,
    hJobFinal, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hFuelEq, hExit, hEpi]

private theorem pb_checkcast_step_updateOnJoin
    (prog : List Jvm.JvmInstr) (fuel' : Nat) (tail' : List Jvm.JvmInstr)
    (newAddr pid selectAddr : Nat) (locs : Nat → UpdatableVal)
    (jhNext : Jvm.JvmHeap UpdatableExt) (hp : UpdatableHeap)
    (hGet : jhNext.get? newAddr = some (.instance clsUpdateOnJoin [("label", .i32 0)])) :
    Jvm.runJvmResFast updatableBaseHooks fuel'.succ prog 245
      ((.checkcast "kotlin/jvm/functions/Function1") :: tail')
      ⟨245, [.heapRef newAddr, .ext (.selectClause0 pid), .heapRef selectAddr],
        locs, jhNext, hp⟩ =
    Jvm.runJvmResFast updatableBaseHooks fuel' prog 246 tail'
      ⟨246, [.heapRef newAddr, .ext (.selectClause0 pid), .heapRef selectAddr],
        locs, jhNext, hp⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch _ _ _ _ _ _ _ rfl (by simp)]
  have hStep :
      Jvm.stepInstr updatableBaseHooks (.checkcast "kotlin/jvm/functions/Function1")
        ⟨245, [.heapRef newAddr, .ext (.selectClause0 pid), .heapRef selectAddr],
          locs, jhNext, hp⟩ =
      .inl (some ⟨246, [.heapRef newAddr, .ext (.selectClause0 pid), .heapRef selectAddr],
        locs, jhNext, hp⟩) := by
    have hEq :
        Jvm.stepInstr updatableBaseHooks (.checkcast "kotlin/jvm/functions/Function1")
          ⟨245, [.heapRef newAddr, .ext (.selectClause0 pid), .heapRef selectAddr],
            locs, jhNext, hp⟩ =
        (match (if jhNext.checkInstanceOf "kotlin/jvm/functions/Function1" newAddr updatableIsSubtypeOf
                then some (.heapRef newAddr) else none) with
         | some v' => .inl (some ⟨246, v' :: [.ext (.selectClause0 pid), .heapRef selectAddr],
             locs, jhNext, hp⟩)
         | none => .inr none) := by jvm_rfl
    have hInst : jhNext.checkInstanceOf "kotlin/jvm/functions/Function1" newAddr updatableIsSubtypeOf = true := by
      simp only [Jvm.JvmHeap.checkInstanceOf, hGet]
      rfl
    rw [hEq, hInst]
    rfl
  dsimp only
  rw [hStep]
  simp

private theorem pb_update_2_1_tail227_step
    (pid : Nat) (rest : List Nat) (extra : Nat)
    (locs : Nat → UpdatableVal) (jh : Jvm.JvmHeap UpdatableExt) (hp : UpdatableHeap)
    (iid selectAddr : Nat)
    (hloc10 : locs 10 = .heapRef selectAddr)
    (hloc14 : locs 14 = .ext (.iter iid))
    (hIter : hp.getIter iid = pid :: rest) :
    let newAddr := jh.objects.toList.length
    let jhAlloc := (jh.allocFast (.instance clsUpdateOnJoin [])).2
    let jhNext := jhAlloc.setFast newAddr (.instance clsUpdateOnJoin [("label", .i32 0)])
    let locsNext := setLocal (setLocal (setLocal locs 15 (.ext (.deferred pid))) 16 (.ext (.deferred pid))) 17 (.i32 0)
    let hpNext := { hp.setIter iid rest with lastSelectOnJoinPushes := hp.lastSelectOnJoinPushes ++ [pid] }
    Jvm.runJvmResFast updatableBaseHooks (((extra + 4) + 25 * rest.length + 40) + 21)
      PowerableUpdatable_update_2_1_invokeSuspend_prog 227
      (PowerableUpdatable_update_2_1_invokeSuspend_prog.drop 227)
      ⟨227, [], locs, jh, hp⟩ =
    Jvm.runJvmResFast updatableBaseHooks ((extra + 4) + 25 * rest.length + 40)
      PowerableUpdatable_update_2_1_invokeSuspend_prog 227
      (PowerableUpdatable_update_2_1_invokeSuspend_prog.drop 227)
      ⟨227, [], locsNext, jhNext, hpNext⟩ := by
  intro newAddr jhAlloc jhNext locsNext hpNext
  have hAllocGet : jhAlloc.get? newAddr = some (.instance clsUpdateOnJoin []) :=
    pb_get?_allocFast_self jh (.instance clsUpdateOnJoin [])
  jvm_step_n 1
  simp only [hloc14]
  jvm_step_n 1
  simp only [hIter, List.isEmpty, Bool.not_false, ↓reduceIte]
  jvm_step_n 2
  simp only [hloc14]
  rw [pb_iter_next_step _ _ _ iid pid rest locs jh hp hIter]
  jvm_step_n 12
  have hL10 : locsNext 10 = .heapRef selectAddr := by
    simp [locsNext, setLocal, Jvm.setLocal, hloc10]
  change Jvm.runJvmResFast updatableBaseHooks _ PowerableUpdatable_update_2_1_invokeSuspend_prog 244 _
    ⟨244, [.null, .heapRef newAddr, .heapRef newAddr, .ext (.selectClause0 pid), locsNext 10],
      locsNext, jhAlloc, hp.setIter iid rest⟩ = _
  rw [hL10]
  rw [pb_invokespecial_step_updateOnJoin _ _ _ newAddr pid selectAddr locsNext jhAlloc _ hAllocGet]
  have hNextGet : jhNext.get? newAddr = some (.instance clsUpdateOnJoin [("label", .i32 0)]) :=
    pb_get?_setFast_self jhAlloc newAddr _ (Jvm.jvmHeap_get?_some_lt hAllocGet)
  rw [pb_checkcast_step_updateOnJoin _ _ _ newAddr pid selectAddr locsNext jhNext _ hNextGet]
  jvm_step_n 2
  rfl

private theorem pb_update_2_1_tail227_loop
    (rem : List Nat) (fuel extra : Nat)
    (hfuel : fuel = extra + 25 * rem.length + 40)
    (st : UpdatableState) (iid selectAddr : Nat) (jobVal : UpdatableVal)
    (hpc : st.pc = 227)
    (hstk : st.stack = [])
    (hloc0 : st.locals 0 = .heapRef 3)
    (hloc8 : st.locals 8 = .heapRef selectAddr)
    (hloc10 : st.locals 10 = .heapRef selectAddr)
    (hloc14 : st.locals 14 = .ext (.iter iid))
    (hloc18 : st.locals 18 = .ext .coroutineSuspended)
    (hJob : st.jvmHeap.readField? (.heapRef 2) "element" = some jobVal)
    (hThis : ∃ fs, st.jvmHeap.get? 3 = some (.instance clsUpdateLoop fs))
    (hIter : st.heap.getIter iid = rem)
    (hSelSusp : st.heap.selectSuspends = true) :
    ∃ endSt,
      Jvm.runJvmResFast updatableBaseHooks fuel PowerableUpdatable_update_2_1_invokeSuspend_prog
        227 (PowerableUpdatable_update_2_1_invokeSuspend_prog.drop 227) st =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "element" = some jobVal ∧
      endSt.heap.mutexLockSuspends = st.heap.mutexLockSuspends ∧
      endSt.heap.coroutineScopeSuspends = st.heap.coroutineScopeSuspends ∧
      endSt.heap.channelSendSuspends = st.heap.channelSendSuspends ∧
      endSt.heap.cancelAndJoinSuspends = st.heap.cancelAndJoinSuspends ∧
      endSt.heap.selectSuspends = true ∧
      endSt.heap.nextPushId = st.heap.nextPushId ∧
      endSt.heap.pushLists = st.heap.pushLists ∧
      endSt.heap.completedPushes = st.heap.completedPushes ∧
      endSt.heap.blockLaunchCount = st.heap.blockLaunchCount ∧
      endSt.heap.blockCancelCount = st.heap.blockCancelCount := by
  induction rem generalizing fuel extra st with
  | nil =>
    subst hfuel
    rcases st with ⟨pc, stk, locs, jh, hp⟩
    dsimp only at hpc hstk hloc0 hloc8 hloc14 hloc18 hJob hThis hIter hSelSusp ⊢
    subst hpc hstk
    exact pb_update_2_1_tail227_nil extra locs jh hp iid selectAddr jobVal
      hloc0 hloc8 hloc14 hloc18 hJob hThis hIter hSelSusp
  | cons pid rest ih =>
    subst hfuel
    rcases st with ⟨pc, stk, locs, jh, hp⟩
    dsimp only at hpc hstk hloc0 hloc8 hloc10 hloc14 hloc18 hJob hThis hIter hSelSusp ⊢
    subst hpc hstk
    have hFuelEq : extra + 25 * (pid :: rest).length + 40 =
        ((extra + 4) + 25 * rest.length + 40) + 21 := by simp; omega
    let newAddr := jh.objects.toList.length
    let jhAlloc := (jh.allocFast (.instance clsUpdateOnJoin [])).2
    let jhNext := jhAlloc.setFast newAddr (.instance clsUpdateOnJoin [("label", .i32 0)])
    let locsNext := setLocal (setLocal (setLocal locs 15 (.ext (.deferred pid))) 16 (.ext (.deferred pid))) 17 (.i32 0)
    let hpNext := { hp.setIter iid rest with lastSelectOnJoinPushes := hp.lastSelectOnJoinPushes ++ [pid] }
    have hStepOne := pb_update_2_1_tail227_step pid rest extra locs jh hp iid selectAddr
      hloc10 hloc14 hIter
    have hJob2 : jhNext.readField? (.heapRef 2) "element" = some jobVal := by
      have h2lt : 2 < newAddr := by
        simp only [Jvm.JvmHeap.readField?] at hJob
        cases h2 : jh.objects.toList[2]? with
        | none => simp [h2] at hJob
        | some o => exact (List.getElem?_eq_some_iff.mp h2).1
      rw [pb_readField_setFast_ne jhAlloc newAddr 2 _ "element" (Nat.ne_of_lt h2lt)]
      exact pb_readField_allocFast_old jh _ 2 "element" jobVal hJob
    have hThis2 : ∃ fs, jhNext.get? 3 = some (.instance clsUpdateLoop fs) := by
      obtain ⟨fs, h3⟩ := hThis
      have h3lt : 3 < newAddr := by simpa [newAddr] using Jvm.jvmHeap_get?_some_lt h3
      refine ⟨fs, ?_⟩
      rw [pb_get?_setFast_ne jhAlloc newAddr 3 _ (Nat.ne_of_lt h3lt)]
      exact pb_get?_allocFast_old jh _ 3 _ h3
    obtain ⟨endSt, hRun, hRest⟩ := ih ((extra + 4) + 25 * rest.length + 40) (extra + 4) rfl
      ⟨227, [], locsNext, jhNext, hpNext⟩
      rfl rfl
      (by simp [locsNext, setLocal, Jvm.setLocal, hloc0])
      (by simp [locsNext, setLocal, Jvm.setLocal, hloc8])
      (by simp [locsNext, setLocal, Jvm.setLocal, hloc10])
      (by simp [locsNext, setLocal, Jvm.setLocal, hloc14])
      (by simp [locsNext, setLocal, Jvm.setLocal, hloc18])
      hJob2 hThis2
      (by simp [hpNext, UpdatableHeap.getIter, UpdatableHeap.setIter])
      hSelSusp
    refine ⟨endSt, ?_, hRest⟩
    rw [hFuelEq, hStepOne]
    exact hRun

private theorem pb_lockMutex_eq (h : UpdatableHeap) (mid : Nat) :
    h.lockMutex mid =
      { h with lockedMutexes := if h.lockedMutexes.contains mid then h.lockedMutexes else mid :: h.lockedMutexes } := by
  unfold UpdatableHeap.lockMutex
  split <;> rfl

private theorem pb_reconcile_noJob_empty (blockId scopeId : Nat) (hp : UpdatableHeap)
    (hmuxNoSusp : hp.mutexLockSuspends = false)
    (hcancelNoSusp : hp.cancelAndJoinSuspends = false)
    (hselectSusp : hp.selectSuspends = true)
    (hKept : (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p) = []) :
    let jh1 := ((mkPowerableHeap blockId).allocFast (.instance clsRefObjectRef [("element", .null)])).2
    let jh2 := (jh1.allocFast (.instance clsUpdateLoop
      [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
       ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
       ("label", .i32 3)])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks (300 + 25 * hp.livePushCount 0)
        PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)] hp jh2) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "element" = some .null ∧
      endSt.heap.mutexLockSuspends = false ∧
      endSt.heap.coroutineScopeSuspends = hp.coroutineScopeSuspends ∧
      endSt.heap.channelSendSuspends = hp.channelSendSuspends ∧
      endSt.heap.cancelAndJoinSuspends = false ∧
      endSt.heap.selectSuspends = true ∧
      endSt.heap.nextPushId = hp.nextPushId ∧
      endSt.heap.getPushList 0 = [] ∧
      endSt.heap.completedPushes = hp.completedPushes ∧
      endSt.heap.blockLaunchCount = hp.blockLaunchCount ∧
      endSt.heap.blockCancelCount = hp.blockCancelCount := by
  dsimp only [mkPowerableHeap]
  rcases hp with ⟨nm, lm, mu, mls, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
    cs, cajs, ss, sc, lsr, lsj, ni, it, llb, lcs⟩
  dsimp only at hmuxNoSusp hcancelNoSusp hselectSusp hKept ⊢
  subst hmuxNoSusp hcancelNoSusp hselectSusp
  have hFuel : 300 + 25 * UpdatableHeap.livePushCount
      ⟨nm, lm, mu, false, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
        cs, false, true, sc, lsr, lsj, ni, it, llb, lcs⟩ 0 = 300 := by
    unfold UpdatableHeap.livePushCount; rw [hKept]; rfl
  rw [hFuel]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]
    jvm_auto_step
    jvm_step_n 1
    jvm_auto_step
    simp only [pb_lockMutex_eq, UpdatableHeap.getPushList, UpdatableHeap.setPushList,
      List.find?, List.isEmpty, beq_self_eq_true, show UInt32.toNat 0 = 0 from rfl] at hKept ⊢
    rw [hKept]
    jvm_auto_step
    simp only [UpdatableHeap.getIter, UpdatableHeap.setIter, UpdatableHeap.unlockMutex,
      UpdatableHeap.getPushList, List.find?, beq_self_eq_true,
      show UInt32.toNat 0 = 0 from rfl]
    jvm_auto_step
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
    simp [UpdatableHeap.getPushList]

private theorem pb_reconcile_noJob_nonempty (blockId scopeId p : Nat) (ps : List Nat) (hp : UpdatableHeap)
    (hmuxNoSusp : hp.mutexLockSuspends = false)
    (hcancelNoSusp : hp.cancelAndJoinSuspends = false)
    (hselectSusp : hp.selectSuspends = true)
    (hKept : (hp.getPushList 0).filter (fun q => !hp.completedPushes.contains q) = p :: ps) :
    let jh1 := ((mkPowerableHeap blockId).allocFast (.instance clsRefObjectRef [("element", .null)])).2
    let jh2 := (jh1.allocFast (.instance clsUpdateLoop
      [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
       ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
       ("label", .i32 3)])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks (300 + 25 * hp.livePushCount 0)
        PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)] hp jh2) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "element" = some (.ext (.job hp.nextJobId)) ∧
      endSt.heap.mutexLockSuspends = false ∧
      endSt.heap.coroutineScopeSuspends = hp.coroutineScopeSuspends ∧
      endSt.heap.channelSendSuspends = hp.channelSendSuspends ∧
      endSt.heap.cancelAndJoinSuspends = false ∧
      endSt.heap.selectSuspends = true ∧
      endSt.heap.nextPushId = hp.nextPushId ∧
      endSt.heap.getPushList 0 = p :: ps ∧
      endSt.heap.completedPushes = hp.completedPushes ∧
      endSt.heap.blockLaunchCount = hp.blockLaunchCount + 1 ∧
      endSt.heap.blockCancelCount = hp.blockCancelCount := by
  dsimp only [mkPowerableHeap]
  rcases hp with ⟨nm, lm, mu, mls, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
    cs, cajs, ss, sc, lsr, lsj, ni, it, llb, lcs⟩
  dsimp only at hmuxNoSusp hcancelNoSusp hselectSusp hKept ⊢
  subst hmuxNoSusp hcancelNoSusp hselectSusp
  let hp0 : UpdatableHeap :=
    ⟨nm, lm, mu, false, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
      cs, false, true, sc, lsr, lsj, ni, it, llb, lcs⟩
  let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsArrayList [("listId", .i32 0)])).2
  let jhP := (jh0.allocFast (.instance clsPowerableUpdatable
    [("block", .ext (.blockFn blockId)),
     ("mutex", .ext (.mutex 0)),
     ("activePushesMutex", .ext (.mutex 1)),
     ("activePushes", .heapRef 0),
     ("newActivePushesTick", .ext (.channel 0))])).2
  let jh1 := (jhP.allocFast (.instance clsRefObjectRef [("element", .null)])).2
  let jh2 := (jh1.allocFast (.instance clsUpdateLoop
    [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
     ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
     ("label", .i32 3)])).2
  have hFuelEq : 300 + 25 * hp0.livePushCount 0 = (80 + 25 * (p :: ps).length + 40) + 180 := by
    unfold UpdatableHeap.livePushCount; dsimp only [hp0]; rw [hKept]; omega
  suffices hFast :
      ∃ endSt,
        Jvm.runJvmResFast updatableBaseHooks ((80 + 25 * (p :: ps).length + 40) + 180)
          PowerableUpdatable_update_2_1_invokeSuspend_prog 0
          PowerableUpdatable_update_2_1_invokeSuspend_prog
          (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)] hp0 jh2) =
          some (.ext .coroutineSuspended, endSt) ∧
        endSt.jvmHeap.readField? (.heapRef 2) "element" = some (.ext (.job nj)) ∧
        endSt.heap.mutexLockSuspends = false ∧
        endSt.heap.coroutineScopeSuspends = cs ∧
        endSt.heap.channelSendSuspends = css ∧
        endSt.heap.cancelAndJoinSuspends = false ∧
        endSt.heap.selectSuspends = true ∧
        endSt.heap.nextPushId = np ∧
        endSt.heap.getPushList 0 = p :: ps ∧
        endSt.heap.completedPushes = cp ∧
        endSt.heap.blockLaunchCount = blc + 1 ∧
        endSt.heap.blockCancelCount = bcc by
    obtain ⟨endSt, hF, hRest⟩ := hFast
    refine ⟨endSt, ?_, hRest⟩
    rw [show 300 + 25 * hp0.livePushCount 0 = (80 + 25 * (p :: ps).length + 40) + 180 from hFuelEq]
    exact Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hF
  have hPrefix :
      ∃ midSt,
        Jvm.runJvmResFast updatableBaseHooks ((80 + 25 * (p :: ps).length + 40) + 180)
          PowerableUpdatable_update_2_1_invokeSuspend_prog 0
          PowerableUpdatable_update_2_1_invokeSuspend_prog
          (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)] hp0 jh2) =
        Jvm.runJvmResFast updatableBaseHooks ((80 + 25 * (p :: ps).length + 40) + 25)
          PowerableUpdatable_update_2_1_invokeSuspend_prog 227
          (PowerableUpdatable_update_2_1_invokeSuspend_prog.drop 227) midSt ∧
        midSt.pc = 227 ∧ midSt.stack = [] ∧
        midSt.locals 0 = .heapRef 3 ∧
        midSt.locals 8 = .heapRef 6 ∧
        midSt.locals 10 = .heapRef 6 ∧
        midSt.locals 14 = .ext (.iter ni) ∧
        midSt.locals 18 = .ext .coroutineSuspended ∧
        midSt.jvmHeap.readField? (.heapRef 2) "element" = some (.ext (.job nj)) ∧
        (∃ fs, midSt.jvmHeap.get? 3 = some (.instance clsUpdateLoop fs)) ∧
        midSt.heap.getIter ni = p :: ps ∧
        midSt.heap.mutexLockSuspends = false ∧
        midSt.heap.coroutineScopeSuspends = cs ∧
        midSt.heap.channelSendSuspends = css ∧
        midSt.heap.cancelAndJoinSuspends = false ∧
        midSt.heap.selectSuspends = true ∧
        midSt.heap.nextPushId = np ∧
        midSt.heap.getPushList 0 = p :: ps ∧
        midSt.heap.completedPushes = cp ∧
        midSt.heap.blockLaunchCount = blc + 1 ∧
        midSt.heap.blockCancelCount = bcc := by
    refine ⟨?_, ?_, ?_⟩
    rotate_left 1
    · dsimp only [initUpdatableJvmState, Jvm.initJvmState, jh2, jh1, jhP, jh0, hp0]
      jvm_auto_step
      jvm_step_n 1
      jvm_auto_step
      simp only [pb_lockMutex_eq, UpdatableHeap.getPushList, UpdatableHeap.setPushList,
        List.find?, List.isEmpty, beq_self_eq_true, show UInt32.toNat 0 = 0 from rfl] at hKept ⊢
      rw [hKept]
      jvm_step_n 63
      rfl
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ⟨_, rfl⟩, ?_,
        rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
      · simp only [UpdatableHeap.unlockMutex]; rfl
      · simp [UpdatableHeap.getIter, UpdatableHeap.setIter, UpdatableHeap.getPushList,
          UpdatableHeap.unlockMutex, show UInt32.toNat 0 = 0 from rfl]
      · simp [UpdatableHeap.getPushList, UpdatableHeap.unlockMutex, UpdatableHeap.setIter]
  obtain ⟨midSt, hPre, hpc, hstk, hl0, hl8, hl10, hl14, hl18, hJobM, hThisM, hIterM,
    h1, h2, h3, h4, h5, hNp, hPl, hCp, hBl, hBc⟩ := hPrefix
  obtain ⟨endSt, hTail, hJobE, e1, e2, e3, e4, e5, eNp, ePl, eCp, eBl, eBc⟩ :=
    pb_update_2_1_tail227_loop (p :: ps) ((80 + 25 * (p :: ps).length + 40) + 25) (80 + 25)
      (by omega) midSt ni 6 (.ext (.job nj))
      hpc hstk hl0 hl8 hl10 hl14 hl18 hJobM hThisM hIterM h5
  refine ⟨endSt, ?_, hJobE, e1.trans h1, e2.trans h2, e3.trans h3, e4.trans h4, e5,
    eNp.trans hNp, ?_, eCp.trans hCp, eBl.trans hBl, eBc.trans hBc⟩
  · rw [hPre]; exact hTail
  · unfold UpdatableHeap.getPushList; rw [ePl]; exact hPl

private theorem pb_reconcile_hasJob_empty (blockId scopeId : Nat) (hp : UpdatableHeap)
    (hmuxNoSusp : hp.mutexLockSuspends = false)
    (hcancelNoSusp : hp.cancelAndJoinSuspends = false)
    (hselectSusp : hp.selectSuspends = true)
    (hKept : (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p) = []) :
    let jh1 := ((mkPowerableHeap blockId).allocFast (.instance clsRefObjectRef [("element", .ext (.job 0))])).2
    let jh2 := (jh1.allocFast (.instance clsUpdateLoop
      [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
       ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
       ("label", .i32 3)])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks (300 + 25 * hp.livePushCount 0)
        PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)] hp jh2) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "element" = some .null ∧
      endSt.heap.mutexLockSuspends = false ∧
      endSt.heap.coroutineScopeSuspends = hp.coroutineScopeSuspends ∧
      endSt.heap.channelSendSuspends = hp.channelSendSuspends ∧
      endSt.heap.cancelAndJoinSuspends = false ∧
      endSt.heap.selectSuspends = true ∧
      endSt.heap.nextPushId = hp.nextPushId ∧
      endSt.heap.getPushList 0 = [] ∧
      endSt.heap.completedPushes = hp.completedPushes ∧
      endSt.heap.blockLaunchCount = hp.blockLaunchCount ∧
      endSt.heap.blockCancelCount = hp.blockCancelCount + 1 := by
  dsimp only [mkPowerableHeap]
  rcases hp with ⟨nm, lm, mu, mls, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
    cs, cajs, ss, sc, lsr, lsj, ni, it, llb, lcs⟩
  dsimp only at hmuxNoSusp hcancelNoSusp hselectSusp hKept ⊢
  subst hmuxNoSusp hcancelNoSusp hselectSusp
  have hFuel : 300 + 25 * UpdatableHeap.livePushCount
      ⟨nm, lm, mu, false, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
        cs, false, true, sc, lsr, lsj, ni, it, llb, lcs⟩ 0 = 300 := by
    unfold UpdatableHeap.livePushCount; rw [hKept]; rfl
  rw [hFuel]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]
    jvm_auto_step
    jvm_step_n 1
    jvm_auto_step
    simp only [pb_lockMutex_eq, UpdatableHeap.getPushList, UpdatableHeap.setPushList,
      List.find?, List.isEmpty, beq_self_eq_true, show UInt32.toNat 0 = 0 from rfl] at hKept ⊢
    rw [hKept]
    jvm_auto_step
    simp only [UpdatableHeap.getIter, UpdatableHeap.setIter, UpdatableHeap.unlockMutex,
      UpdatableHeap.getPushList, List.find?, beq_self_eq_true,
      show UInt32.toNat 0 = 0 from rfl]
    jvm_auto_step
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
    simp [UpdatableHeap.getPushList]

private theorem pb_reconcile_hasJob_nonempty (blockId scopeId p : Nat) (ps : List Nat) (hp : UpdatableHeap)
    (hmuxNoSusp : hp.mutexLockSuspends = false)
    (hcancelNoSusp : hp.cancelAndJoinSuspends = false)
    (hselectSusp : hp.selectSuspends = true)
    (hKept : (hp.getPushList 0).filter (fun q => !hp.completedPushes.contains q) = p :: ps) :
    let jh1 := ((mkPowerableHeap blockId).allocFast (.instance clsRefObjectRef [("element", .ext (.job 0))])).2
    let jh2 := (jh1.allocFast (.instance clsUpdateLoop
      [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
       ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
       ("label", .i32 3)])).2
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks (300 + 25 * hp.livePushCount 0)
        PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)] hp jh2) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "element" = some (.ext (.job 0)) ∧
      endSt.heap.mutexLockSuspends = false ∧
      endSt.heap.coroutineScopeSuspends = hp.coroutineScopeSuspends ∧
      endSt.heap.channelSendSuspends = hp.channelSendSuspends ∧
      endSt.heap.cancelAndJoinSuspends = false ∧
      endSt.heap.selectSuspends = true ∧
      endSt.heap.nextPushId = hp.nextPushId ∧
      endSt.heap.getPushList 0 = p :: ps ∧
      endSt.heap.completedPushes = hp.completedPushes ∧
      endSt.heap.blockLaunchCount = hp.blockLaunchCount ∧
      endSt.heap.blockCancelCount = hp.blockCancelCount := by
  dsimp only [mkPowerableHeap]
  rcases hp with ⟨nm, lm, mu, mls, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
    cs, cajs, ss, sc, lsr, lsj, ni, it, llb, lcs⟩
  dsimp only at hmuxNoSusp hcancelNoSusp hselectSusp hKept ⊢
  subst hmuxNoSusp hcancelNoSusp hselectSusp
  let hp0 : UpdatableHeap :=
    ⟨nm, lm, mu, false, nc, cc, tp, css, np, nl, pl, cp, nj, blc, bcc, pcc, bic, bs,
      cs, false, true, sc, lsr, lsj, ni, it, llb, lcs⟩
  let jh0 := (({} : Jvm.JvmHeap UpdatableExt).allocFast (.instance clsArrayList [("listId", .i32 0)])).2
  let jhP := (jh0.allocFast (.instance clsPowerableUpdatable
    [("block", .ext (.blockFn blockId)),
     ("mutex", .ext (.mutex 0)),
     ("activePushesMutex", .ext (.mutex 1)),
     ("activePushes", .heapRef 0),
     ("newActivePushesTick", .ext (.channel 0))])).2
  let jh1 := (jhP.allocFast (.instance clsRefObjectRef [("element", .ext (.job 0))])).2
  let jh2 := (jh1.allocFast (.instance clsUpdateLoop
    [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
     ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
     ("label", .i32 3)])).2
  have hFuelEq : 300 + 25 * hp0.livePushCount 0 = (80 + 25 * (p :: ps).length + 40) + 180 := by
    unfold UpdatableHeap.livePushCount; dsimp only [hp0]; rw [hKept]; omega
  suffices hFast :
      ∃ endSt,
        Jvm.runJvmResFast updatableBaseHooks ((80 + 25 * (p :: ps).length + 40) + 180)
          PowerableUpdatable_update_2_1_invokeSuspend_prog 0
          PowerableUpdatable_update_2_1_invokeSuspend_prog
          (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)] hp0 jh2) =
          some (.ext .coroutineSuspended, endSt) ∧
        endSt.jvmHeap.readField? (.heapRef 2) "element" = some (.ext (.job 0)) ∧
        endSt.heap.mutexLockSuspends = false ∧
        endSt.heap.coroutineScopeSuspends = cs ∧
        endSt.heap.channelSendSuspends = css ∧
        endSt.heap.cancelAndJoinSuspends = false ∧
        endSt.heap.selectSuspends = true ∧
        endSt.heap.nextPushId = np ∧
        endSt.heap.getPushList 0 = p :: ps ∧
        endSt.heap.completedPushes = cp ∧
        endSt.heap.blockLaunchCount = blc ∧
        endSt.heap.blockCancelCount = bcc by
    obtain ⟨endSt, hF, hRest⟩ := hFast
    refine ⟨endSt, ?_, hRest⟩
    rw [show 300 + 25 * hp0.livePushCount 0 = (80 + 25 * (p :: ps).length + 40) + 180 from hFuelEq]
    exact Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hF
  have hPrefix :
      ∃ midSt,
        Jvm.runJvmResFast updatableBaseHooks ((80 + 25 * (p :: ps).length + 40) + 180)
          PowerableUpdatable_update_2_1_invokeSuspend_prog 0
          PowerableUpdatable_update_2_1_invokeSuspend_prog
          (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)] hp0 jh2) =
        Jvm.runJvmResFast updatableBaseHooks ((80 + 25 * (p :: ps).length + 40) + 39)
          PowerableUpdatable_update_2_1_invokeSuspend_prog 227
          (PowerableUpdatable_update_2_1_invokeSuspend_prog.drop 227) midSt ∧
        midSt.pc = 227 ∧ midSt.stack = [] ∧
        midSt.locals 0 = .heapRef 3 ∧
        midSt.locals 8 = .heapRef 5 ∧
        midSt.locals 10 = .heapRef 5 ∧
        midSt.locals 14 = .ext (.iter ni) ∧
        midSt.locals 18 = .ext .coroutineSuspended ∧
        midSt.jvmHeap.readField? (.heapRef 2) "element" = some (.ext (.job 0)) ∧
        (∃ fs, midSt.jvmHeap.get? 3 = some (.instance clsUpdateLoop fs)) ∧
        midSt.heap.getIter ni = p :: ps ∧
        midSt.heap.mutexLockSuspends = false ∧
        midSt.heap.coroutineScopeSuspends = cs ∧
        midSt.heap.channelSendSuspends = css ∧
        midSt.heap.cancelAndJoinSuspends = false ∧
        midSt.heap.selectSuspends = true ∧
        midSt.heap.nextPushId = np ∧
        midSt.heap.getPushList 0 = p :: ps ∧
        midSt.heap.completedPushes = cp ∧
        midSt.heap.blockLaunchCount = blc ∧
        midSt.heap.blockCancelCount = bcc := by
    refine ⟨?_, ?_, ?_⟩
    rotate_left 1
    · dsimp only [initUpdatableJvmState, Jvm.initJvmState, jh2, jh1, jhP, jh0, hp0]
      jvm_auto_step
      jvm_step_n 1
      jvm_auto_step
      simp only [pb_lockMutex_eq, UpdatableHeap.getPushList, UpdatableHeap.setPushList,
        List.find?, List.isEmpty, beq_self_eq_true, show UInt32.toNat 0 = 0 from rfl] at hKept ⊢
      rw [hKept]
      jvm_step_n 49
      rfl
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ⟨_, rfl⟩, ?_,
        rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
      · simp only [UpdatableHeap.unlockMutex]; rfl
      · simp [UpdatableHeap.getIter, UpdatableHeap.setIter, UpdatableHeap.getPushList,
          UpdatableHeap.unlockMutex, show UInt32.toNat 0 = 0 from rfl]
      · simp [UpdatableHeap.getPushList, UpdatableHeap.unlockMutex, UpdatableHeap.setIter]
  obtain ⟨midSt, hPre, hpc, hstk, hl0, hl8, hl10, hl14, hl18, hJobM, hThisM, hIterM,
    h1, h2, h3, h4, h5, hNp, hPl, hCp, hBl, hBc⟩ := hPrefix
  obtain ⟨endSt, hTail, hJobE, e1, e2, e3, e4, e5, eNp, ePl, eCp, eBl, eBc⟩ :=
    pb_update_2_1_tail227_loop (p :: ps) ((80 + 25 * (p :: ps).length + 40) + 39) (80 + 39)
      (by omega) midSt ni 5 (.ext (.job 0))
      hpc hstk hl0 hl8 hl10 hl14 hl18 hJobM hThisM hIterM h5
  refine ⟨endSt, ?_, hJobE, e1.trans h1, e2.trans h2, e3.trans h3, e4.trans h4, e5,
    eNp.trans hNp, ?_, eCp.trans hCp, eBl.trans hBl, eBc.trans hBc⟩
  · rw [hPre]; exact hTail
  · unfold UpdatableHeap.getPushList; rw [ePl]; exact hPl

private theorem pb_update_2_1_reconcile_general (blockId scopeId : Nat) (hasJob : Bool)
    (hp : UpdatableHeap)
    (hmuxNoSusp : hp.mutexLockSuspends = false)
    (hcancelNoSusp : hp.cancelAndJoinSuspends = false)
    (hselectSusp : hp.selectSuspends = true) :
    let jobVal : UpdatableVal := if hasJob then .ext (.job 0) else .null
    let jh1 := ((mkPowerableHeap blockId).allocFast (.instance clsRefObjectRef [("element", jobVal)])).2
    let jh2 := (jh1.allocFast (.instance clsUpdateLoop
      [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
       ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
       ("label", .i32 3)])).2
    let kept := (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p)
    let fuel := 300 + 25 * hp.livePushCount 0
    ∃ endSt,
      Jvm.runJvmRes updatableBaseHooks fuel PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)] hp jh2) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "element" =
        some (if kept.isEmpty then .null
              else if hasJob then .ext (.job 0) else .ext (.job hp.nextJobId)) ∧
      endSt.heap.mutexLockSuspends = false ∧
      endSt.heap.coroutineScopeSuspends = hp.coroutineScopeSuspends ∧
      endSt.heap.channelSendSuspends = hp.channelSendSuspends ∧
      endSt.heap.cancelAndJoinSuspends = false ∧
      endSt.heap.selectSuspends = true ∧
      endSt.heap.nextPushId = hp.nextPushId ∧
      endSt.heap.getPushList 0 = kept ∧
      endSt.heap.completedPushes = hp.completedPushes ∧
      endSt.heap.blockLaunchCount =
        (if !kept.isEmpty && !hasJob then hp.blockLaunchCount + 1 else hp.blockLaunchCount) ∧
      endSt.heap.blockCancelCount =
        (if kept.isEmpty && hasJob then hp.blockCancelCount + 1 else hp.blockCancelCount) := by
  cases hasJob with
  | false =>
    cases hKept : (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p) with
    | nil =>
      simpa [hKept] using pb_reconcile_noJob_empty blockId scopeId hp hmuxNoSusp hcancelNoSusp hselectSusp hKept
    | cons p ps =>
      simpa [hKept] using pb_reconcile_noJob_nonempty blockId scopeId p ps hp hmuxNoSusp hcancelNoSusp hselectSusp hKept
  | true =>
    cases hKept : (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p) with
    | nil =>
      simpa [hKept] using pb_reconcile_hasJob_empty blockId scopeId hp hmuxNoSusp hcancelNoSusp hselectSusp hKept
    | cons p ps =>
      simpa [hKept] using pb_reconcile_hasJob_nonempty blockId scopeId p ps hp hmuxNoSusp hcancelNoSusp hselectSusp hKept

private def contractInvokeUpdateEnter (blockId : Nat) (wf : UpdatableWellFormedHeap) :
    Option (UpdatableVal × UpdatableWellFormedHeap) :=
  match Jvm.runJvmRes updatableBaseHooks 120 PowerableUpdatable_update_prog
      (initUpdatableJvmState [(0, .heapRef 1), (1, .ext (.continuation 0))]
        wf.val (mkPowerableHeap blockId)) with
  | some (v, endSt) => (pbToWellFormed? endSt.heap).map (fun wf' => (v, wf'))
  | none => none

private def contractInvokePressEnter (blockId : Nat) (wf : UpdatableWellFormedHeap) :
    Option (UpdatableVal × UpdatableWellFormedHeap) :=
  match Jvm.runJvmRes updatableBaseHooks 180 PowerableUpdatable_press_prog
      (initUpdatableJvmState [(0, .heapRef 1), (1, .ext (.continuation 0))]
        wf.val (mkPowerableHeap blockId)) with
  | some (v, endSt) => (pbToWellFormed? endSt.heap).map (fun wf' => (v, wf'))
  | none => none

private def contractInvokePressCancel (blockId : Nat) (wf : UpdatableWellFormedHeap) :
    Option UpdatableWellFormedHeap :=
  match (wf.val.getPushList 0).find? (fun p => !wf.val.completedPushes.contains p) with
  | some pid =>
    let jh1 := ((mkPowerableHeap blockId).allocFast (.instance clsPressCont
      [("this$0", .heapRef 1), ("label", .i32 (3 ||| 2147483648)),
       ("result", .ext (.resultFailure .cancelEx)),
       ("L$0", .ext (.deferred pid)), ("L$1", .null)])).2
    match Jvm.runJvmResWithHandlers updatableBaseHooks PowerableUpdatable_press_handlers
        updatableThrowHook 120 PowerableUpdatable_press_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .heapRef 2)] wf.val jh1) with
    | some (.thrown (.ext .cancelEx), endSt) => pbToWellFormed? endSt.heap
    | _ => none
  | none => none

private def contractInvokeLoopReconcile (blockId scopeId : Nat) (hasJob : Bool)
    (wf : UpdatableWellFormedHeap) : Option (Bool × UpdatableWellFormedHeap) :=
  let jobVal : UpdatableVal := if hasJob then .ext (.job 0) else .null
  let jh1 := ((mkPowerableHeap blockId).allocFast (.instance clsRefObjectRef [("element", jobVal)])).2
  let jh2 := (jh1.allocFast (.instance clsUpdateLoop
    [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
     ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
     ("label", .i32 3)])).2
  let fuel := 300 + 25 * wf.val.livePushCount 0
  match Jvm.runJvmRes updatableBaseHooks fuel PowerableUpdatable_update_2_1_invokeSuspend_prog
      (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)] wf.val jh2) with
  | some (.ext .coroutineSuspended, endSt) =>
    match endSt.jvmHeap.readField? (.heapRef 2) "element" with
    | some (.ext (.job _)) => (pbToWellFormed? endSt.heap).map (fun wf' => (true, wf'))
    | some .null => (pbToWellFormed? endSt.heap).map (fun wf' => (false, wf'))
    | _ => none
  | _ => none

/-- Discharges the exported `ComposeLife.Updatable.Contract.UpdatableCalleeContract` directly from
the real lifted JVM bytecode of `PowerableUpdatable.update`, `PowerableUpdatable.press`, and
`PowerableUpdatable$update$2$1.invokeSuspend` running on the caller's unmodified `UpdatableHeap`. -/
theorem powerableUpdatable_callee_contract_discharge (blockId scopeId : Nat) :
    ComposeLife.Updatable.Contract.UpdatableCalleeContract
      (Ext := UpdatableExt)
      (Heap := UpdatableWellFormedHeap)
      (activePushCountOf := fun wf => wf.val.livePushCount 0)
      (blockLaunchCountOf := fun wf => wf.val.blockLaunchCount)
      (blockCancelCountOf := fun wf => wf.val.blockCancelCount)
      (mutexLockedOf := fun wf => wf.val.isMutexLocked 0)
      (invokeUpdateEnter := contractInvokeUpdateEnter blockId)
      (invokePressEnter := contractInvokePressEnter blockId)
      (invokePressCancel := contractInvokePressCancel blockId)
      (invokeLoopReconcile := contractInvokeLoopReconcile blockId scopeId)
      (suspendedVal := .ext .coroutineSuspended) := by
  refine
    { updateSuspendsUntilPowered := ?_
      pressRegistersPushAndSuspends := ?_
      pressCancellationCancelsPush := ?_
      reconcileLaunchesWhenPressed := ?_
      reconcileSharesExistingJob := ?_
      reconcileCancelsWhenEmpty := ?_ }
  · intro wf hFree
    rcases wf with ⟨hp, hMls, hCs, hCss, hCajs, hSs, hNodup, hPlF, hCpF⟩
    dsimp only [UpdatableHeap.isMutexLocked] at hFree
    obtain ⟨endSt, hrun, hHeapEq⟩ :=
      pb_update_enter_general blockId 0 hp hMls hCs hFree
    have hWf' : isWellFormedUpdatableHeap endSt.heap := by
      unfold isWellFormedUpdatableHeap
      rw [hHeapEq]
      simp only [UpdatableHeap.lockMutex, hFree, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hMls, hCs, hCss, hCajs, hSs, hNodup, hPlF, hCpF⟩
    refine ⟨⟨endSt.heap, hWf'⟩, ?_, ?_⟩
    · simp only [contractInvokeUpdateEnter, hrun, pbToWellFormed?, hWf', ↓reduceDIte,
        Option.map_some]
    · dsimp only
      simp only [hHeapEq, UpdatableHeap.isMutexLocked, UpdatableHeap.lockMutex, hFree,
        Bool.false_eq_true, ↓reduceIte]
      simp
  · intro wf
    rcases wf with ⟨hp, hMls, hCs, hCss, hCajs, hSs, hNodup, hPlF, hCpF⟩
    obtain ⟨endSt, hrun, h1, h2, h3, h4, h5, hNext, hList, hCp⟩ :=
      pb_press_enter_general blockId 0 hp hMls hCss
    have hNotComp : hp.completedPushes.contains hp.nextPushId = false := by
      cases hc : hp.completedPushes.contains hp.nextPushId with
      | false => rfl
      | true =>
        have hmem : hp.nextPushId ∈ hp.completedPushes := List.contains_iff_mem.mp hc
        exact absurd (hCpF hp.nextPushId hmem) (Nat.lt_irrefl _)
    have hWf' : isWellFormedUpdatableHeap endSt.heap := by
      refine ⟨h1, h2.trans hCs, h3, h4.trans hCajs, h5.trans hSs, ?_, ?_, ?_⟩
      · rw [hList, List.nodup_append]
        refine ⟨hNodup.filter _, by simp [List.Nodup], ?_⟩
        intro a ha b hb heq
        simp only [List.mem_singleton] at hb
        subst hb
        subst heq
        exact absurd (hPlF hp.nextPushId (List.mem_filter.mp ha).1) (Nat.lt_irrefl _)
      · intro p hpMem
        rw [hList, List.mem_append, List.mem_singleton] at hpMem
        rw [hNext]
        rcases hpMem with hInF | rfl
        · exact Nat.lt_succ_of_lt (hPlF p (List.mem_filter.mp hInF).1)
        · exact Nat.lt_succ_self _
      · intro p hpMem
        rw [hCp] at hpMem
        rw [hNext]
        exact Nat.lt_succ_of_lt (hCpF p hpMem)
    refine ⟨⟨endSt.heap, hWf'⟩, ?_, ?_⟩
    · simp only [contractInvokePressEnter, hrun, pbToWellFormed?, hWf', ↓reduceDIte,
        Option.map_some]
    · dsimp only
      unfold UpdatableHeap.livePushCount
      rw [hList, hCp]
      exact pb_filter_idempotent_append (fun p => !hp.completedPushes.contains p)
        (hp.getPushList 0) hp.nextPushId (by simp only [hNotComp, Bool.not_false])
  · intro wf hPos
    rcases wf with ⟨hp, hMls, hCs, hCss, hCajs, hSs, hNodup, hPlF, hCpF⟩
    obtain ⟨pid, hFind, hMem, hLive⟩ :=
      pb_find?_some_of_filter_pos (fun p => !hp.completedPushes.contains p) (hp.getPushList 0) hPos
    have hNotComp : hp.completedPushes.contains pid = false := by
      simpa using hLive
    obtain ⟨endSt, hrun, hHeapEq⟩ := pb_press_cancel_general blockId pid hp
    have hWf' : isWellFormedUpdatableHeap endSt.heap := by
      rw [hHeapEq]
      refine ⟨hMls, hCs, hCss, hCajs, hSs, hNodup, hPlF, ?_⟩
      intro p hpMem
      simp only [UpdatableHeap.cancelPush, hNotComp, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons] at hpMem
      rcases hpMem with rfl | hOld
      · exact hPlF p hMem
      · exact hCpF p hOld
    refine ⟨⟨endSt.heap, hWf'⟩, ?_, ?_⟩
    · simp only [contractInvokePressCancel, hFind, hrun, pbToWellFormed?, hWf', ↓reduceDIte]
    · dsimp only
      unfold UpdatableHeap.livePushCount
      rw [hHeapEq]
      simp only [UpdatableHeap.cancelPush, hNotComp, Bool.false_eq_true, ↓reduceIte]
      exact pb_filter_cancel_length (hp.getPushList 0) hp.completedPushes pid hNodup hMem hNotComp
  · intro wf hPos
    rcases wf with ⟨hp, hMls, hCs, hCss, hCajs, hSs, hNodup, hPlF, hCpF⟩
    obtain ⟨endSt, hrun, hJob, h1, h2, h3, h4, h5, hNext, hList, hCp, hBl, _⟩ :=
      pb_update_2_1_reconcile_general blockId scopeId false hp hMls hCajs hSs
    have hNonEmpty : ((hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p)).isEmpty = false := by
      cases hF : (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p) with
      | nil => unfold UpdatableHeap.livePushCount at hPos; rw [hF] at hPos; simp at hPos
      | cons _ _ => rfl
    have hWf' : isWellFormedUpdatableHeap endSt.heap := by
      refine ⟨h1, h2.trans hCs, h3.trans hCss, h4, h5, ?_, ?_, ?_⟩
      · rw [hList]; exact hNodup.filter _
      · intro p hpMem; rw [hList] at hpMem; rw [hNext]; exact hPlF p (List.mem_filter.mp hpMem).1
      · intro p hpMem; rw [hCp] at hpMem; rw [hNext]; exact hCpF p hpMem
    refine ⟨⟨endSt.heap, hWf'⟩, ?_, ?_⟩
    · dsimp only [contractInvokeLoopReconcile]
      rw [hrun]; dsimp only; rw [hJob]
      simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, pbToWellFormed?, hWf', ↓reduceDIte,
        Option.map_some]
    · simp only [hBl, hNonEmpty, Bool.not_false, Bool.and_self, ↓reduceIte]
  · intro wf hPos
    rcases wf with ⟨hp, hMls, hCs, hCss, hCajs, hSs, hNodup, hPlF, hCpF⟩
    obtain ⟨endSt, hrun, hJob, h1, h2, h3, h4, h5, hNext, hList, hCp, hBl, hBc⟩ :=
      pb_update_2_1_reconcile_general blockId scopeId true hp hMls hCajs hSs
    have hNonEmpty : ((hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p)).isEmpty = false := by
      cases hF : (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p) with
      | nil => unfold UpdatableHeap.livePushCount at hPos; rw [hF] at hPos; simp at hPos
      | cons _ _ => rfl
    have hWf' : isWellFormedUpdatableHeap endSt.heap := by
      refine ⟨h1, h2.trans hCs, h3.trans hCss, h4, h5, ?_, ?_, ?_⟩
      · rw [hList]; exact hNodup.filter _
      · intro p hpMem; rw [hList] at hpMem; rw [hNext]; exact hPlF p (List.mem_filter.mp hpMem).1
      · intro p hpMem; rw [hCp] at hpMem; rw [hNext]; exact hCpF p hpMem
    refine ⟨⟨endSt.heap, hWf'⟩, ?_, ?_, ?_⟩
    · dsimp only [contractInvokeLoopReconcile]
      rw [hrun]; dsimp only; rw [hJob]
      simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, pbToWellFormed?, hWf', ↓reduceDIte,
        Option.map_some]
    · simp only [hBl, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [hBc, hNonEmpty, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · intro wf hZero
    rcases wf with ⟨hp, hMls, hCs, hCss, hCajs, hSs, hNodup, hPlF, hCpF⟩
    obtain ⟨endSt, hrun, hJob, h1, h2, h3, h4, h5, hNext, hList, hCp, _, hBc⟩ :=
      pb_update_2_1_reconcile_general blockId scopeId true hp hMls hCajs hSs
    have hEmpty : ((hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p)).isEmpty = true := by
      unfold UpdatableHeap.livePushCount at hZero
      have hNil : (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p) = [] :=
        List.eq_nil_of_length_eq_zero hZero
      rw [hNil]; rfl
    have hWf' : isWellFormedUpdatableHeap endSt.heap := by
      refine ⟨h1, h2.trans hCs, h3.trans hCss, h4, h5, ?_, ?_, ?_⟩
      · rw [hList]; exact hNodup.filter _
      · intro p hpMem; rw [hList] at hpMem; rw [hNext]; exact hPlF p (List.mem_filter.mp hpMem).1
      · intro p hpMem; rw [hCp] at hpMem; rw [hNext]; exact hCpF p hpMem
    refine ⟨⟨endSt.heap, hWf'⟩, ?_, ?_⟩
    · dsimp only [contractInvokeLoopReconcile]
      rw [hrun]; dsimp only; rw [hJob]
      simp only [hEmpty, ↓reduceIte, pbToWellFormed?, hWf', ↓reduceDIte, Option.map_some]
    · simp only [hBc, hEmpty, Bool.and_self, ↓reduceIte]

/-! ### Exception-Table-Aware Normal Suspension Proofs (`runJvmResWithHandlers`) -/

/-- `PowerableUpdatable.update` verified under its lifted exception table
(`PowerableUpdatable_update_handlers`): acquires `mutex` and returns `.returned COROUTINE_SUSPENDED`. -/
theorem powerableUpdatable_update_withHandlers_suspends (blockId contId : Nat) :
    let hp0 : UpdatableHeap := { nextMutexId := 2, lockedMutexes := [], nextChannelId := 1, nextListId := 1 }
    ∃ endSt,
      Jvm.runJvmResWithHandlers updatableBaseHooks PowerableUpdatable_update_handlers
        updatableThrowHook 120 PowerableUpdatable_update_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .ext (.continuation contId))] hp0
          (mkPowerableHeap blockId)) =
        some (.returned (.ext .coroutineSuspended), endSt) ∧
      endSt.heap.isMutexLocked 0 = true := by
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `PowerableUpdatable.press` verified under its lifted exception table
(`PowerableUpdatable_press_handlers`): sends tick, appends push, unlocks `activePushesMutex`,
and returns `.returned COROUTINE_SUSPENDED`. -/
theorem powerableUpdatable_press_withHandlers_suspends (blockId contId pid : Nat) :
    let hp0 : UpdatableHeap := {
      nextMutexId := 2
      lockedMutexes := []
      nextChannelId := 1
      nextPushId := pid
      nextListId := 1
      pushLists := [(0, [])]
      completedPushes := []
    }
    ∃ endSt,
      Jvm.runJvmResWithHandlers updatableBaseHooks PowerableUpdatable_press_handlers
        updatableThrowHook 180 PowerableUpdatable_press_prog
        (initUpdatableJvmState [(0, .heapRef 1), (1, .ext (.continuation contId))] hp0
          (mkPowerableHeap blockId)) =
        some (.returned (.ext .coroutineSuspended), endSt) ∧
      endSt.heap.getPushList 0 = [pid] ∧
      endSt.heap.isMutexLocked 1 = false := by
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-- `PowerableUpdatable$update$2$1.invokeSuspend` verified under its lifted exception table
(`PowerableUpdatable_update_2_1_invokeSuspend_handlers`): unpressed loop iteration leaves
`blockLaunchCount = 0`, unlocks `activePushesMutex`, and returns `.returned COROUTINE_SUSPENDED`. -/
theorem update_2_1_withHandlers_suspends (blockId scopeId : Nat) :
    let jh0 := mkPowerableHeap blockId
    let jh1 := (jh0.allocFast (.instance clsUpdateLoop
      [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)), ("label", .i32 0)])).2
    let hp0 : UpdatableHeap := {
      nextMutexId := 2
      nextChannelId := 1
      nextListId := 1
      pushLists := [(0, [])]
      selectSuspends := true
    }
    ∃ endSt,
      Jvm.runJvmResWithHandlers updatableBaseHooks PowerableUpdatable_update_2_1_invokeSuspend_handlers
        updatableThrowHook 260 PowerableUpdatable_update_2_1_invokeSuspend_prog
        (initUpdatableJvmState [(0, .heapRef 2), (1, .ext .unit)] hp0 jh1) =
        some (.returned (.ext .coroutineSuspended), endSt) ∧
      endSt.heap.blockLaunchCount = 0 ∧
      endSt.heap.isMutexLocked 1 = false := by
  dsimp only [mkPowerableHeap]
  jvm_to_fast
  · dsimp only [initUpdatableJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

end Updatable.KotlinJvmVerification

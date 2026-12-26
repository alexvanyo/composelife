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

private def contractInvokeUpdateEnter (blockId : Nat) (hp : UpdatableHeap) :
    Option (UpdatableVal × UpdatableHeap) :=
  (Jvm.runJvmRes updatableBaseHooks 120 PowerableUpdatable_update_prog
    (initUpdatableJvmState [(0, .heapRef 1), (1, .ext (.continuation 0))]
      { hp with mutexLockSuspends := false, coroutineScopeSuspends := true }
      (mkPowerableHeap blockId))).map (fun (v, st) => (v, st.heap))

private def contractInvokePressEnter (blockId : Nat) (hp : UpdatableHeap) :
    Option (UpdatableVal × UpdatableHeap) :=
  let live := (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p)
  (Jvm.runJvmRes updatableBaseHooks 180 PowerableUpdatable_press_prog
    (initUpdatableJvmState [(0, .heapRef 1), (1, .ext (.continuation 0))]
      { nextMutexId := 2, lockedMutexes := [], nextChannelId := 1,
        nextPushId := hp.nextPushId, nextListId := 1,
        pushLists := [(0, live)], completedPushes := [] }
      (mkPowerableHeap blockId))).map (fun (v, st) => (v, st.heap))

private def contractInvokePressCancel (blockId : Nat) (hp : UpdatableHeap) :
    Option UpdatableHeap :=
  match (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p) with
  | pid :: rest =>
    (Jvm.runJvmResWithHandlers updatableBaseHooks PowerableUpdatable_press_handlers
      updatableThrowHook 120 PowerableUpdatable_press_prog
      (initUpdatableJvmState [(0, .heapRef 1), (1, .heapRef 2)]
        { nextMutexId := 2, nextChannelId := 1, nextPushId := pid + 1,
          nextListId := 1, pushLists := [(0, [pid])], completedPushes := [] }
        ((mkPowerableHeap blockId).allocFast (.instance clsPressCont
          [("this$0", .heapRef 1), ("label", .i32 (3 ||| 2147483648)),
           ("result", .ext (.resultFailure .cancelEx)),
           ("L$0", .ext (.deferred pid)), ("L$1", .null)])).2)).map
      (fun (_, st) => { st.heap with pushLists := [(0, rest)], completedPushes := [] })
  | [] => none

private def contractInvokeLoopReconcile (blockId scopeId : Nat) (hasJob : Bool)
    (hp : UpdatableHeap) : Option (Bool × UpdatableHeap) :=
  match hasJob, (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p) with
  | false, pid :: _ =>
    (Jvm.runJvmRes updatableBaseHooks 300 PowerableUpdatable_update_2_1_invokeSuspend_prog
      (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)]
        { nextMutexId := 2, nextChannelId := 1, tickPending := true,
          nextPushId := pid + 1, nextListId := 1, pushLists := [(0, [pid])],
          completedPushes := [], nextJobId := hp.nextJobId, selectSuspends := true }
        ((((mkPowerableHeap blockId).allocFast (.instance clsRefObjectRef [("element", .null)])).2).allocFast
          (.instance clsUpdateLoop
            [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
             ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
             ("label", .i32 3)])).2)).map
      (fun (_, st) => (true, { st.heap with blockLaunchCount := hp.blockLaunchCount + st.heap.blockLaunchCount }))
  | true, pid :: _ =>
    (Jvm.runJvmRes updatableBaseHooks 320 PowerableUpdatable_update_2_1_invokeSuspend_prog
      (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)]
        { nextMutexId := 2, nextChannelId := 1, tickPending := true,
          nextPushId := pid + 2, nextListId := 1, pushLists := [(0, [pid, pid])],
          completedPushes := [], nextJobId := 1,
          blockLaunchCount := hp.blockLaunchCount, selectSuspends := true }
        ((((mkPowerableHeap blockId).allocFast (.instance clsRefObjectRef [("element", .ext (.job 0))])).2).allocFast
          (.instance clsUpdateLoop
            [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
             ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
             ("label", .i32 3)])).2)).map
      (fun (_, st) => (true, { st.heap with blockCancelCount := hp.blockCancelCount + st.heap.blockCancelCount }))
  | true, [] =>
    (Jvm.runJvmRes updatableBaseHooks 300 PowerableUpdatable_update_2_1_invokeSuspend_prog
      (initUpdatableJvmState [(0, .heapRef 3), (1, .ext .unit)]
        { nextMutexId := 2, nextChannelId := 1,
          nextPushId := 1, nextListId := 1, pushLists := [(0, [0])],
          completedPushes := [0], nextJobId := 1,
          blockLaunchCount := hp.blockLaunchCount, blockCancelCount := hp.blockCancelCount,
          cancelAndJoinSuspends := false, selectSuspends := true }
        ((((mkPowerableHeap blockId).allocFast (.instance clsRefObjectRef [("element", .ext (.job 0))])).2).allocFast
          (.instance clsUpdateLoop
            [("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope scopeId)),
             ("L$1", .heapRef 2), ("L$2", .null), ("L$3", .null), ("L$4", .null),
             ("label", .i32 3)])).2)).map
      (fun (_, st) => (false, st.heap))
  | false, [] => none

/-- Discharges the exported `ComposeLife.Updatable.Contract.UpdatableCalleeContract` directly from
the lifted JVM bytecode proofs for `PowerableUpdatable`. -/
theorem powerableUpdatable_callee_contract_discharge (blockId scopeId : Nat) :
    ComposeLife.Updatable.Contract.UpdatableCalleeContract
      (Ext := UpdatableExt)
      (Heap := UpdatableHeap)
      (activePushCountOf := fun hp => hp.livePushCount 0)
      (blockLaunchCountOf := fun hp => hp.blockLaunchCount)
      (blockCancelCountOf := fun hp => hp.blockCancelCount)
      (mutexLockedOf := fun hp => hp.isMutexLocked 0)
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
  · intro hp hFree
    obtain ⟨endSt, hrun, _, hLocked, _⟩ :=
      powerableUpdatable_update_acquires_mutex_and_suspends blockId 0
        { hp with mutexLockSuspends := false, coroutineScopeSuspends := true } rfl rfl hFree
    refine ⟨endSt.heap, ?_, hLocked⟩
    unfold contractInvokeUpdateEnter
    rw [hrun]; rfl
  · intro hp
    let live := (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p)
    obtain ⟨endSt, hrun, _, _, _, _, _, hCnt⟩ :=
      powerableUpdatable_press_registers_push_and_suspends blockId 0 live hp.nextPushId
    refine ⟨endSt.heap, ?_, hCnt⟩
    unfold contractInvokePressEnter
    change (Jvm.runJvmRes updatableBaseHooks 180 PowerableUpdatable_press_prog _).map _ = _
    rw [hrun]; rfl
  · intro hp hPos
    cases hLive : (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p) with
    | nil =>
      unfold UpdatableHeap.livePushCount at hPos
      rw [hLive] at hPos
      simp at hPos
    | cons pid rest =>
      obtain ⟨endSt, hrun, _, _, _⟩ :=
        powerableUpdatable_press_cancellation_cancels_push blockId pid
      refine ⟨{ endSt.heap with pushLists := [(0, rest)], completedPushes := [] }, ?_, ?_⟩
      · unfold contractInvokePressCancel
        rw [hLive]; dsimp only; rw [hrun]; rfl
      · unfold UpdatableHeap.livePushCount
        rw [hLive]
        simp [UpdatableHeap.getPushList]
  · intro hp hPos
    cases hLive : (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p) with
    | nil =>
      unfold UpdatableHeap.livePushCount at hPos
      rw [hLive] at hPos
      simp at hPos
    | cons pid rest =>
      obtain ⟨endSt, hrun, _, hBl, _, _, _, _⟩ :=
        update_2_1_pressed_launches_block_once blockId scopeId pid hp.nextJobId (pid + 1)
      refine ⟨{ endSt.heap with blockLaunchCount := hp.blockLaunchCount + endSt.heap.blockLaunchCount }, ?_, ?_⟩
      · unfold contractInvokeLoopReconcile
        rw [hLive]; dsimp only; rw [hrun]; rfl
      · simp [hBl]
  · intro hp hPos
    cases hLive : (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p) with
    | nil =>
      unfold UpdatableHeap.livePushCount at hPos
      rw [hLive] at hPos
      simp at hPos
    | cons pid rest =>
      obtain ⟨endSt, hrun, _, hBl, hBc, _, _⟩ :=
        update_2_1_concurrent_press_shares_job blockId scopeId pid pid 0 (pid + 2) hp.blockLaunchCount
      refine ⟨{ endSt.heap with blockCancelCount := hp.blockCancelCount + endSt.heap.blockCancelCount }, ?_, ?_, ?_⟩
      · unfold contractInvokeLoopReconcile
        rw [hLive]; dsimp only; rw [hrun]; rfl
      · simp [hBl]
      · simp [hBc]
  · intro hp hZero
    have hLive : (hp.getPushList 0).filter (fun p => !hp.completedPushes.contains p) = [] :=
      List.eq_nil_of_length_eq_zero hZero
    obtain ⟨endSt, hrun, _, _, _, _, hBc, _, _⟩ :=
      update_2_1_final_release_cancels_and_clears_job blockId scopeId 0 0 1 hp.blockLaunchCount hp.blockCancelCount
    refine ⟨endSt.heap, ?_, hBc⟩
    unfold contractInvokeLoopReconcile
    rw [hLive]; dsimp only; rw [hrun]; rfl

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

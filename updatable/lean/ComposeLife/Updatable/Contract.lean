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

import Jvm.Semantics
import ComposeLife.Updatable.Model

namespace ComposeLife.Updatable.Contract

open Updatable.Model

/-- Exact JVM class, method, and descriptor strings for `:updatable`. -/
def updatableClass : String := "com/alexvanyo/composelife/updatable/Updatable"
def powerableUpdatableClass : String := "com/alexvanyo/composelife/updatable/PowerableUpdatable"
def updateMethod : String := "update"
def updateDesc : String := "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
def pressMethod : String := "press"
def pressDesc : String := "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
def appUpdatableBindingsClass : String :=
  "com/alexvanyo/composelife/updatable/di/AppUpdatableBindings"
def uiUpdatableBindingsClass : String :=
  "com/alexvanyo/composelife/updatable/di/UiUpdatableBindings"

/-- Cross-module assume-guarantee contract for `PowerableUpdatable` exported to downstream modules
(`:data`, `:desktop-app`, etc.):
- `updateSuspendsUntilPowered`: calling `update()` acquires the exclusive `mutex` and suspends
  inside `coroutineScope { ... }` without returning normally.
- `pressRegistersPushAndSuspends`: calling `press()` sends the conflated tick, prunes completed
  pushes, appends a fresh live push token, releases `activePushesMutex`, and suspends at
  `awaitCancellation()`.
- `pressCancellationCancelsPush`: cancelling `press()` while suspended runs `finally { push.cancel() }`
  so the push token becomes completed (`isCompleted = true`).
- `reconcileLaunchesOnceAndSharesJob`: when powered with at least one active push and no running
  job, the loop launches `block()` once; a second concurrent press keeps the existing job without
  relaunching; releasing all pushes cancels and clears the job.

Discharged against compiled `:updatable` JVM bytecode in
`updatable/lean/proofs/KotlinJvmEquiv/PowerableBehavior.lean`. -/
structure UpdatableCalleeContract {Ext Heap : Type}
    (activePushCountOf : Heap → Nat)
    (blockLaunchCountOf : Heap → Nat)
    (blockCancelCountOf : Heap → Nat)
    (mutexLockedOf : Heap → Bool)
    (invokeUpdateEnter : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokePressEnter : Heap → Option (Jvm.JvmVal Ext × Heap))
    (invokePressCancel : Heap → Option Heap)
    (invokeLoopReconcile : Bool → Heap → Option (Bool × Heap))
    (suspendedVal : Jvm.JvmVal Ext) : Prop where
  updateSuspendsUntilPowered :
    ∀ hp,
      mutexLockedOf hp = false →
      ∃ hp',
        invokeUpdateEnter hp = some (suspendedVal, hp') ∧
        mutexLockedOf hp' = true
  pressRegistersPushAndSuspends :
    ∀ hp,
      ∃ hp',
        invokePressEnter hp = some (suspendedVal, hp') ∧
        activePushCountOf hp' = activePushCountOf hp + 1
  pressCancellationCancelsPush :
    ∀ hp,
      activePushCountOf hp > 0 →
      ∃ hp',
        invokePressCancel hp = some hp' ∧
        activePushCountOf hp' + 1 = activePushCountOf hp
  reconcileLaunchesWhenPressed :
    ∀ hp,
      activePushCountOf hp > 0 →
      ∃ hp',
        invokeLoopReconcile false hp = some (true, hp') ∧
        blockLaunchCountOf hp' = blockLaunchCountOf hp + 1
  reconcileSharesExistingJob :
    ∀ hp,
      activePushCountOf hp > 0 →
      ∃ hp',
        invokeLoopReconcile true hp = some (true, hp') ∧
        blockLaunchCountOf hp' = blockLaunchCountOf hp ∧
        blockCancelCountOf hp' = blockCancelCountOf hp
  reconcileCancelsWhenEmpty :
    ∀ hp,
      activePushCountOf hp = 0 →
      ∃ hp',
        invokeLoopReconcile true hp = some (false, hp') ∧
        blockCancelCountOf hp' = blockCancelCountOf hp + 1

end ComposeLife.Updatable.Contract

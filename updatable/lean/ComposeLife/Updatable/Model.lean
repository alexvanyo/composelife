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

namespace Updatable.Model

/-- A single `CompletableDeferred<Nothing>` token registered by an active `PowerableUpdatable.press()` call. -/
structure PushEntry where
  id : Nat
  isCompleted : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Abstract state-machine model of `PowerableUpdatable`.

Models:
- `powered`: whether an active `update()` coroutine holds `mutex` and is executing its `coroutineScope` loop.
- `activePushes`: the list of `Deferred<Nothing>` push tokens currently tracked by `PowerableUpdatable`.
- `tickPending`: whether the conflated `newActivePushesTick` channel has a pending notification.
- `runningJobId`: the `Job` currently executing `block()`, if any.
- `nextPushId`, `nextJobId`: monotonic identifiers for pushes and launched block jobs.
- `totalBlockLaunches`, `totalBlockCancels`: cumulative launch and cancellation counters for `block()`.
-/
structure PowerableState where
  powered : Bool := false
  activePushes : List PushEntry := []
  tickPending : Bool := false
  runningJobId : Option Nat := none
  nextPushId : Nat := 0
  nextJobId : Nat := 0
  totalBlockLaunches : Nat := 0
  totalBlockCancels : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Prune completed (cancelled) push tokens, mirroring `activePushes.removeAll { it.isCompleted }`. -/
def pruneCompleted (pushes : List PushEntry) : List PushEntry :=
  pushes.filter (fun p => !p.isCompleted)

/-- Number of currently live (non-completed) `press()` callers. -/
def activePushCount (s : PowerableState) : Nat :=
  (pruneCompleted s.activePushes).length

/-- Whether at least one `press()` caller is currently active. -/
def isPressed (s : PowerableState) : Bool :=
  activePushCount s > 0

/-- One reconciliation step inside `PowerableUpdatable.update()`'s `activePushesMutex.withLock` block:
1. Prunes completed pushes.
2. If no active pushes remain, cancels and clears any running `job`.
3. Otherwise, if `job == null`, launches a fresh `job` running `block()`; if `job != null`, keeps
   sharing the existing `job` without relaunching.
4. Clears the conflated tick flag once observed. -/
def reconcile (s : PowerableState) : PowerableState :=
  let pruned := pruneCompleted s.activePushes
  if pruned.isEmpty then
    match s.runningJobId with
    | some _ =>
      { s with
        activePushes := pruned
        tickPending := false
        runningJobId := none
        totalBlockCancels := s.totalBlockCancels + 1 }
    | none =>
      { s with
        activePushes := pruned
        tickPending := false
        runningJobId := none }
  else
    match s.runningJobId with
    | none =>
      { s with
        activePushes := pruned
        tickPending := false
        runningJobId := some s.nextJobId
        nextJobId := s.nextJobId + 1
        totalBlockLaunches := s.totalBlockLaunches + 1 }
    | some jid =>
      { s with
        activePushes := pruned
        tickPending := false
        runningJobId := some jid }

/-- Model of `PowerableUpdatable.press()` entering `activePushesMutex.withLock`:
sends a conflated tick, prunes completed pushes, and appends a fresh active push token. -/
def pressBegin (s : PowerableState) : Nat × PowerableState :=
  let pid := s.nextPushId
  let pruned := pruneCompleted s.activePushes
  (pid, { s with
    activePushes := pruned ++ [{ id := pid, isCompleted := false }]
    tickPending := true
    nextPushId := pid + 1 })

/-- Model of `PowerableUpdatable.press()`'s `finally { push.cancel() }` block:
marks push `pushId` as completed so the next prune/reconcile removes it. -/
def pressCancel (s : PowerableState) (pushId : Nat) : PowerableState :=
  { s with
    activePushes := s.activePushes.map fun p =>
      if p.id == pushId then { p with isCompleted := true } else p }

/-- Model of `PowerableUpdatable.update()` acquiring `mutex` and running its first reconciliation pass. -/
def powerOn (s : PowerableState) : PowerableState :=
  reconcile { s with powered := true }

/-- Model of cancelling `PowerableUpdatable.update()`: structured concurrency cancels any child `job`
and releases `mutex`. -/
def powerOff (s : PowerableState) : PowerableState :=
  match s.runningJobId with
  | some _ =>
    { s with
      powered := false
      runningJobId := none
      totalBlockCancels := s.totalBlockCancels + 1 }
  | none =>
    { s with
      powered := false
      runningJobId := none }

/-- Model of one wake-up iteration of `update()`'s `while (true)` loop when powered. -/
def updateStep (s : PowerableState) : PowerableState :=
  if s.powered then reconcile s else s

/-- Core safety and job-accounting invariant of `PowerableUpdatable`:
1. `block()` is never running while unpowered.
2. Every launched `block()` job is accounted for as either currently running (`+1`) or cancelled. -/
def PowerableInvariant (s : PowerableState) : Prop :=
  (s.powered = false → s.runningJobId = none) ∧
  s.totalBlockLaunches = s.totalBlockCancels + (if s.runningJobId.isSome then 1 else 0)

end Updatable.Model

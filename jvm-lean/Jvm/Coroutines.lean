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

namespace Jvm.Coroutines

/-!
# Cooperative Coroutine Scheduler over Lifted JVM State-Machine Bytecode

Kotlin compiles every `suspend` function or lambda into a JVM class extending
`kotlin.coroutines.jvm.internal.ContinuationImpl` or `SuspendLambda` whose `invokeSuspend(Object)`
method is a `label`-indexed state machine:

1. On initial entry (`label = 0`), `invokeSuspend` receives `Result.success(Unit)` (or the
   continuation resumes from an earlier suspension point with `Result.success(v)` or
   `Result.failure(ex)`).
2. `ResultKt.throwOnFailure(result)` checks whether `result` is a `kotlin.Result$Failure` wrapper
   and, if so, throws the wrapped `Throwable` directly into the method's JVM exception table
   (`Code_attribute.exception_table`, modeled by `Jvm.runJvmResWithHandlers`).
3. Before returning `IntrinsicsKt.getCOROUTINE_SUSPENDED()`, the compiled bytecode stores the next
   `label` and all live spilled local variables into instance fields of the continuation object on
   `JvmHeap`.
4. Returning any non-sentinel value completes the coroutine normally; an uncaught `.thrown ex`
   completes it exceptionally after all active `try`/`finally` handlers have unwound.

This module models a **cooperative single-threaded coroutine scheduler** directly over lifted
`Jvm.JvmInstr` programs and `JvmExceptionHandler` tables:
- Multiple coroutines share a single mutable `Jvm.JvmHeap Ext` (plus optional auxiliary `Heap`).
- A structured `Job` tree (`parent? : Option CoroutineId`) models parent-to-child cancellation
  propagation (`ScheduleAction.cancelTree`).
- An explicit adversarial schedule (`List (ScheduleAction Ext)`) can interleave ready coroutines,
  deliver normal or failure resumes at suspension points, and inject `CancellationException` at
  any suspension point to prove `try`/`finally` resource-cleanup invariants across all interleavings.
-/

/-- Unique identifier for a scheduled coroutine task / `Job`. -/
abbrev CoroutineId := Nat

/-- Value or exception delivered to a coroutine's `invokeSuspend(result)` call. -/
inductive ResumePayload (Ext : Type) where
  | ok (val : Jvm.JvmVal Ext)
  | failure (ex : Jvm.JvmVal Ext)

/-- Lifecycle status of a cooperatively scheduled coroutine. -/
inductive CoroutineStatus (Ext : Type) where
  | ready
  | suspended
  | completed (val : Jvm.JvmVal Ext)
  | failed (ex : Jvm.JvmVal Ext)

/-- Lifted JVM bytecode + exception handler table for a single `invokeSuspend` state machine. -/
structure CoroutineProgram where
  prog : List Jvm.JvmInstr
  handlers : List Jvm.JvmExceptionHandler
  fuel : Nat
  deriving Repr, Inhabited

/-- A single scheduled coroutine instance backed by a continuation object on `JvmHeap`. -/
structure CoroutineTask (Ext : Type) where
  id : CoroutineId
  parent? : Option CoroutineId := none
  /-- Heap address of the `ContinuationImpl` / `SuspendLambda` instance on `JvmHeap`. -/
  contRef : Nat
  /-- Program table key identifying the lifted `invokeSuspend` bytecode. -/
  programKey : String
  /-- Current lifecycle state. -/
  status : CoroutineStatus Ext := .ready
  /-- Payload queued for the next `invokeSuspend(result)` invocation. -/
  pendingResume : ResumePayload Ext := .ok .unit
  /-- Structured concurrency cancellation flag (sticky once set). -/
  cancelRequested : Bool := false

/-- Explicit adversarial scheduler actions driving cooperative coroutine interleavings. -/
inductive ScheduleAction (Ext : Type) where
  /-- Execute one `invokeSuspend` turn of ready coroutine `id` on the shared `JvmHeap`. -/
  | stepTask (id : CoroutineId)
  /-- Wake a suspended coroutine `id` with a normal value or exception payload. -/
  | deliverResume (id : CoroutineId) (payload : ResumePayload Ext)
  /-- Cancel coroutine `rootId` and all transitive children in the structured `Job` tree. -/
  | cancelTree (rootId : CoroutineId)

/-- Global state of the cooperative coroutine scheduler sharing a single `JvmHeap`. -/
structure SchedulerState (Ext Heap : Type) where
  tasks : List (CoroutineTask Ext)
  jvmHeap : Jvm.JvmHeap Ext
  heap : Heap
  /-- Representation of `IntrinsicsKt.getCOROUTINE_SUSPENDED()`. -/
  suspendedSentinel : Jvm.JvmVal Ext
  /-- `CancellationException` value injected when a cancelled coroutine resumes. -/
  cancelExVal : Jvm.JvmVal Ext

/-- Look up a coroutine task by `id`. -/
def SchedulerState.findTask? {Ext Heap : Type} (s : SchedulerState Ext Heap) (id : CoroutineId) :
    Option (CoroutineTask Ext) :=
  s.tasks.find? (fun t => t.id == id)

/-- Replace task `id` in the task list. -/
def updateTask {Ext : Type} (tasks : List (CoroutineTask Ext)) (id : CoroutineId)
    (f : CoroutineTask Ext → CoroutineTask Ext) : List (CoroutineTask Ext) :=
  tasks.map (fun t => if t.id == id then f t else t)

/-- Bounded parent-chain reachability: true iff `target` is `ancestor` or a transitive child of
`ancestor` within `depth` parent hops (bounded by `tasks.length`, avoiding cyclic non-termination). -/
def isInJobSubtree {Ext : Type} (tasks : List (CoroutineTask Ext)) (ancestor : CoroutineId) :
    Nat → CoroutineId → Bool
  | 0, cur => cur == ancestor
  | depth + 1, cur =>
    if cur == ancestor then
      true
    else
      match tasks.find? (fun t => t.id == cur) with
      | some t =>
        match t.parent? with
        | some p => isInJobSubtree tasks ancestor depth p
        | none => false
      | none => false

/-- Predicate checking whether a task is currently terminal (`completed` or `failed`). -/
def CoroutineStatus.isTerminal {Ext : Type} : CoroutineStatus Ext → Bool
  | .completed _ | .failed _ => true
  | .ready | .suspended => false

/-- Cancel `rootId` and every transitive child in the structured `Job` tree.
Non-terminal tasks in the subtree have `cancelRequested := true`; suspended tasks are moved to
`.ready` with `pendingResume := .failure cancelExVal` so their next scheduler turn injects
`CancellationException` into their `invokeSuspend` exception handlers (`finally` cleanup). -/
def cancelJobTree {Ext Heap : Type} (s : SchedulerState Ext Heap) (rootId : CoroutineId) :
    SchedulerState Ext Heap :=
  let depth := s.tasks.length
  let tasks' := s.tasks.map fun t =>
    if isInJobSubtree s.tasks rootId depth t.id then
      if t.status.isTerminal then
        { t with cancelRequested := true }
      else
        match t.status with
        | .suspended =>
          { t with
            cancelRequested := true
            status := .ready
            pendingResume := .failure s.cancelExVal }
        | .ready =>
          { t with
            cancelRequested := true
            pendingResume := .failure s.cancelExVal }
        | _ => { t with cancelRequested := true }
    else
      t
  { s with tasks := tasks' }

/-- Standard `JvmThrowHook` that models `kotlin.ResultKt.throwOnFailure(Object)` by inspecting the
top operand stack value via `extractFailure?`:
- When `extractFailure? top = some exVal`, `throwOnFailure` throws `exVal` into the method's lifted
  JVM exception table (`Jvm.runJvmResWithHandlers`).
- Otherwise returns `none`, falling through to normal `Jvm.kotlinCoroStdStaticStep` pop behavior. -/
def coroThrowOnFailureHook {Ext Heap : Type}
    (extractFailure? : Jvm.JvmVal Ext → Option (Jvm.JvmVal Ext))
    (baseThrowHook : Jvm.JvmThrowHook Ext Heap := fun _ _ => none) :
    Jvm.JvmThrowHook Ext Heap := fun st instr =>
  match instr, st.stack with
  | .invokestatic "kotlin/ResultKt" "throwOnFailure" _, top :: _ =>
    match extractFailure? top with
    | some exVal => some (exVal, st.jvmHeap, st.heap)
    | none => baseThrowHook st instr
  | _, _ => baseThrowHook st instr

/-- Configuration tying the cooperative scheduler to a module's lifted JVM programs and hooks. -/
structure SchedulerConfig (Ext Heap : Type) where
  hooks : Jvm.JvmHooks Ext Heap
  /-- Maps `programKey` to the lifted `invokeSuspend` program + exception handler table. -/
  lookupProgram : String → Option CoroutineProgram
  /-- Wraps a `ResumePayload` into the `Object` argument passed in local slot 1 of `invokeSuspend`. -/
  encodePayload : ResumePayload Ext → Jvm.JvmVal Ext
  /-- Decodes `kotlin.Result$Failure` back into its thrown `Throwable` for `ResultKt.throwOnFailure`. -/
  extractFailure? : Jvm.JvmVal Ext → Option (Jvm.JvmVal Ext)
  /-- Decidable check for whether a returned value equals `IntrinsicsKt.getCOROUTINE_SUSPENDED()`. -/
  isSuspendedVal : Jvm.JvmVal Ext → Jvm.JvmVal Ext → Bool
  /-- Optional base throw hook for non-`throwOnFailure` throwing callees. -/
  baseThrowHook : Jvm.JvmThrowHook Ext Heap := fun _ _ => none

/-- Execute a single cooperative scheduler action.
Returns `none` (fails closed) if a referenced task/program is missing, if `stepTask` is invoked on
a non-ready task, if `deliverResume` is invoked on a non-suspended task, or if the underlying
lifted JVM bytecode traps or runs out of fuel. -/
def stepScheduler {Ext Heap : Type} (cfg : SchedulerConfig Ext Heap)
    (s : SchedulerState Ext Heap) (action : ScheduleAction Ext) :
    Option (SchedulerState Ext Heap) :=
  match action with
  | .cancelTree rootId =>
    some (cancelJobTree s rootId)
  | .deliverResume id payload =>
    match s.findTask? id with
    | some t =>
      match t.status with
      | .suspended =>
        let effPayload :=
          if t.cancelRequested then .failure s.cancelExVal else payload
        let tasks' := updateTask s.tasks id fun cur =>
          { cur with status := .ready, pendingResume := effPayload }
        some { s with tasks := tasks' }
      | _ => none
    | none => none
  | .stepTask id =>
    match s.findTask? id with
    | some t =>
      match t.status with
      | .ready =>
        match cfg.lookupProgram t.programKey with
        | some cp =>
          let effPayload :=
            if t.cancelRequested then .failure s.cancelExVal else t.pendingResume
          let argVal := cfg.encodePayload effPayload
          let st0 : Jvm.JvmState Ext Heap :=
            Jvm.initJvmState
              [(0, .heapRef t.contRef), (1, argVal)]
              (heap := s.heap)
              (jvmHeap := s.jvmHeap)
          let thHook := coroThrowOnFailureHook cfg.extractFailure? cfg.baseThrowHook
          match Jvm.runJvmResWithHandlers cfg.hooks cp.handlers thHook cp.fuel cp.prog st0 with
          | some (.returned retVal, endSt) =>
            let nextStatus :=
              if cfg.isSuspendedVal retVal s.suspendedSentinel then
                CoroutineStatus.suspended
              else
                CoroutineStatus.completed retVal
            let tasks' := updateTask s.tasks id fun cur =>
              { cur with status := nextStatus }
            some { s with tasks := tasks', jvmHeap := endSt.jvmHeap, heap := endSt.heap }
          | some (.thrown exVal, endSt) =>
            let tasks' := updateTask s.tasks id fun cur =>
              { cur with status := .failed exVal }
            some { s with tasks := tasks', jvmHeap := endSt.jvmHeap, heap := endSt.heap }
          | none => none
        | none => none
      | _ => none
    | none => none

/-- Run a sequence of cooperative scheduler actions from an initial `SchedulerState`. -/
def runSchedule {Ext Heap : Type} (cfg : SchedulerConfig Ext Heap) :
    List (ScheduleAction Ext) → SchedulerState Ext Heap → Option (SchedulerState Ext Heap)
  | [], s => some s
  | a :: rest, s =>
    match stepScheduler cfg s a with
    | some s' => runSchedule cfg rest s'
    | none => none

/-! ### General Meta-Theorems about Cooperative Scheduling & Structured Cancellation -/

theorem isInJobSubtree_self {Ext : Type} (tasks : List (CoroutineTask Ext))
    (id : CoroutineId) (d : Nat) :
    isInJobSubtree tasks id d id = true := by
  cases d with
  | zero => simp [isInJobSubtree]
  | succ d' => simp [isInJobSubtree]

theorem isInJobSubtree_direct_child {Ext : Type} (tasks : List (CoroutineTask Ext))
    (parentId childId : CoroutineId) (child : CoroutineTask Ext) (d : Nat)
    (hfind : tasks.find? (fun t => t.id == childId) = some child)
    (hparent : child.parent? = some parentId) :
    isInJobSubtree tasks parentId (d + 1) childId = true := by
  unfold isInJobSubtree
  by_cases hEq : (childId == parentId) = true
  · simp [hEq]
  · simp [hEq, hfind, hparent, isInJobSubtree_self]

theorem cancelJobTree_preserves_jvmHeap {Ext Heap : Type}
    (s : SchedulerState Ext Heap) (rootId : CoroutineId) :
    (cancelJobTree s rootId).jvmHeap = s.jvmHeap := rfl

theorem cancelJobTree_preserves_heap {Ext Heap : Type}
    (s : SchedulerState Ext Heap) (rootId : CoroutineId) :
    (cancelJobTree s rootId).heap = s.heap := rfl

theorem cancelJobTree_marks_root {Ext Heap : Type}
    (s : SchedulerState Ext Heap) (rootId : CoroutineId) (t : CoroutineTask Ext)
    (hmem : t ∈ s.tasks) (hid : t.id = rootId) :
    ∃ t' ∈ (cancelJobTree s rootId).tasks, t'.id = rootId ∧ t'.cancelRequested = true := by
  refine ⟨_, List.mem_map.mpr ⟨t, hmem, rfl⟩, ?_, ?_⟩
  · subst hid
    simp only [isInJobSubtree_self, ↓reduceIte]
    cases hterm : t.status.isTerminal
    · cases t.status <;> simp
    · simp
  · subst hid
    simp only [isInJobSubtree_self, ↓reduceIte]
    cases hterm : t.status.isTerminal
    · cases t.status <;> simp
    · simp

theorem cancelJobTree_wakes_suspended_child {Ext Heap : Type}
    (s : SchedulerState Ext Heap) (parentId childId : CoroutineId) (child : CoroutineTask Ext)
    (hmem : child ∈ s.tasks)
    (hfind : s.tasks.find? (fun t => t.id == childId) = some child)
    (hid : child.id = childId)
    (hparent : child.parent? = some parentId)
    (hsusp : child.status = .suspended) :
    ∃ child' ∈ (cancelJobTree s parentId).tasks,
      child'.id = childId ∧
      child'.cancelRequested = true ∧
      child'.status = .ready ∧
      child'.pendingResume = .failure s.cancelExVal := by
  have hlen : ∃ d, s.tasks.length = d + 1 := by
    cases h : s.tasks with
    | nil => rw [h] at hmem; cases hmem
    | cons _ tl => exact ⟨tl.length, rfl⟩
  rcases hlen with ⟨d, hd⟩
  have hsub : isInJobSubtree s.tasks parentId s.tasks.length child.id = true := by
    rw [hd, hid]
    exact isInJobSubtree_direct_child s.tasks parentId childId child d hfind hparent
  rw [hid] at hsub
  refine ⟨_, List.mem_map.mpr ⟨child, hmem, rfl⟩, ?_⟩
  simp [hid, hsub, hsusp, CoroutineStatus.isTerminal]

theorem runSchedule_nil {Ext Heap : Type} (cfg : SchedulerConfig Ext Heap)
    (s : SchedulerState Ext Heap) :
    runSchedule cfg [] s = some s := rfl

theorem runSchedule_cons {Ext Heap : Type} (cfg : SchedulerConfig Ext Heap)
    (a : ScheduleAction Ext) (rest : List (ScheduleAction Ext))
    (s : SchedulerState Ext Heap) :
    runSchedule cfg (a :: rest) s = (stepScheduler cfg s a).bind (runSchedule cfg rest) := by
  cases h : stepScheduler cfg s a <;> simp [runSchedule, h]

theorem runSchedule_append {Ext Heap : Type} (cfg : SchedulerConfig Ext Heap)
    (xs ys : List (ScheduleAction Ext)) (s : SchedulerState Ext Heap) :
    runSchedule cfg (xs ++ ys) s = (runSchedule cfg xs s).bind (runSchedule cfg ys) := by
  induction xs generalizing s with
  | nil => simp [runSchedule]
  | cons a rest ih =>
    simp only [List.cons_append, runSchedule_cons]
    cases h : stepScheduler cfg s a with
    | none => rfl
    | some s' => exact ih s'

/-- Inductive invariant preservation over any arbitrary cooperative scheduler trace. -/
theorem runSchedule_preserves_invariant {Ext Heap : Type}
    (cfg : SchedulerConfig Ext Heap)
    (Inv : SchedulerState Ext Heap → Prop)
    (hstep : ∀ s a s', Inv s → stepScheduler cfg s a = some s' → Inv s') :
    ∀ sched s s', Inv s → runSchedule cfg sched s = some s' → Inv s' := by
  intro sched
  induction sched with
  | nil =>
    intro s s' hInv hrun
    simp only [runSchedule] at hrun
    injection hrun with hEq
    exact hEq ▸ hInv
  | cons a rest ih =>
    intro s s' hInv hrun
    rw [runSchedule_cons] at hrun
    cases h : stepScheduler cfg s a with
    | none => simp [h] at hrun
    | some sMid =>
      simp only [h, Option.bind_some] at hrun
      exact ih sMid s' (hstep s a sMid hInv h) hrun

end Jvm.Coroutines

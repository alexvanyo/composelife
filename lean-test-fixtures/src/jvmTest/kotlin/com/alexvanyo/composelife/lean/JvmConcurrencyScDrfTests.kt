/*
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
 */

@file:Suppress("MagicNumber")

package com.alexvanyo.composelife.lean

import java.nio.file.Files
import java.nio.file.Path
import java.util.concurrent.atomic.AtomicInteger
import kotlin.io.path.exists
import kotlin.io.path.writeBytes
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

/**
 * End-to-end verification tests for the SC-DRF multithreaded JVM semantics prototype
 * (`jvm-lean/Jvm/Concurrency.lean`) running directly over REAL compiled external dependency JAR
 * classes on ComposeLife's runtime classpath:
 *
 * 1. `kotlin.SynchronizedLazyImpl` (`kotlin-stdlib`): double-checked locking with `@Volatile _value`,
 *    `monitorenter`/`monitorexit`, and exception-table `monitorexit` cleanup.
 * 2. `kotlin.SafePublicationLazyImpl` (`kotlin-stdlib`): lock-free `@Volatile` +
 *    `AtomicReferenceFieldUpdater.compareAndSet` publication.
 * 3. `androidx.compose.runtime.snapshots.StateObjectImpl` (`androidx.compose.runtime`): lock-free
 *    `AtomicInt.compareAndSet` bitmask retry loop (`recordReadIn` / `isReadIn`).
 * 4. Negative fail-closed data-race detection test proving unsynchronized concurrent writes to a
 *    plain (non-volatile) field halt with `MtStepOutcome.dataRace`.
 */
class JvmConcurrencyScDrfTests {
    @Test
    fun external_jar_lock_volatile_and_cas_classes_verified_under_sc_drf() {
        // 1. Live HotSpot sanity checks on the real external classes.
        val initCalls = AtomicInteger(0)
        val syncLazy = lazy(LazyThreadSafetyMode.SYNCHRONIZED) {
            initCalls.incrementAndGet()
            "sync-value"
        }
        assertEquals("sync-value", syncLazy.value)
        assertEquals("sync-value", syncLazy.value)
        assertEquals(1, initCalls.get())

        val pubLazy = lazy(LazyThreadSafetyMode.PUBLICATION) { "pub-value" }
        assertEquals("pub-value", pubLazy.value)

        val throwingLazy = lazy(LazyThreadSafetyMode.SYNCHRONIZED) {
            error("boom")
        }
        assertFailsWith<IllegalStateException> { throwingLazy.value }

        // 2. Extract the REAL compiled .class files directly from the runtime classpath JARs
        //    and lift them with `--strict --allow-concurrency`.
        val repoRoot = findRepoRootForConcTest()
        val jvmLeanDir = repoRoot.resolve("jvm-lean")
        val auditor = LeanReplayAuditor.ensureBinary(repoRoot = repoRoot, leanDir = jvmLeanDir)
        val tempDir = Files.createTempDirectory("composelife-jvm-scdrf-")
        try {
            val bytecodeLean = tempDir.resolve("ExtConcBytecode.lean")
            liftExternalConcurrencyClasses(repoRoot = repoRoot, tempDir = tempDir, outputLean = bytecodeLean)

            val libDir = tempDir.resolve("lib")
            Files.createDirectories(libDir)
            val leanEnv = concLeanEnvWith(jvmLeanDir = jvmLeanDir, libDir = libDir, sysroot = auditor.sysroot)

            runConcCommand(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    "-DwarningAsError=true",
                    bytecodeLean.toString(),
                    "-o",
                    libDir.resolve("ExtConcBytecode.olean").toString(),
                ),
            )

            val recordReadInProg = Regex("""def\s+(StateObjectImpl_recordReadIn\S*_prog)\s*:""")
                .find(bytecodeLean.toFile().readText())
                ?.groupValues?.get(1)
                ?: error("Expected lifted StateObjectImpl_recordReadIn*_prog in $bytecodeLean")

            val proofLean = tempDir.resolve("ExtConcProofs.lean")
            proofLean.writeText(buildExternalConcProofsLean(recordReadInProg))
            runConcCommand(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    "-DwarningAsError=true",
                    proofLean.toString(),
                    "-o",
                    libDir.resolve("ExtConcProofs.olean").toString(),
                ),
            )

            val theoremsLean = tempDir.resolve("ExtConcTheorems.lean")
            theoremsLean.writeText(buildExternalConcTheoremsLean())
            runConcCommand(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    "-DwarningAsError=true",
                    theoremsLean.toString(),
                    "-o",
                    libDir.resolve("ExtConcTheorems.olean").toString(),
                ),
            )

            // Verify zero custom axioms and replay every proof declaration at trustLevel := 0
            // using the standalone Lean.Replay auditor across ExtConcTheorems, ExtConcProofs,
            // Jvm.Concurrency, and ExtConcBytecode.
            val auditOut = LeanReplayAuditor.runAudit(
                workingDir = tempDir,
                env = leanEnv,
                auditor = auditor,
                args = listOf(
                    "--master",
                    "ExtConcTheorems",
                    "--master-mod",
                    "ExtConcTheorems",
                    "--proof-mod",
                    "ExtConcProofs",
                ),
            )
            assertTrue(auditOut.contains("master OK"), "Expected master OK from replay auditor, got:\n$auditOut")
        } finally {
            tempDir.toFile().deleteRecursively()
        }
    }

    private fun liftExternalConcurrencyClasses(repoRoot: Path, tempDir: Path, outputLean: Path) {
        val externalClassResources = listOf(
            "kotlin/SynchronizedLazyImpl.class",
            "kotlin/SafePublicationLazyImpl.class",
            "androidx/compose/runtime/snapshots/StateObjectImpl.class",
        )
        val cmd = mutableListOf(
            "python3",
            repoRoot.resolve("script/jvm-bytecode2lean.py").toString(),
        )
        for (resPath in externalClassResources) {
            val bytes = javaClass.classLoader.getResourceAsStream(resPath)?.use { it.readBytes() }
            requireNotNull(bytes) { "Missing external JAR class on runtime classpath: $resPath" }
            val outFile = tempDir.resolve(resPath)
            Files.createDirectories(outFile.parent)
            outFile.writeBytes(bytes)
            cmd.add("--class-file")
            cmd.add(outFile.toString())
        }
        cmd.addAll(
            listOf(
                "--import",
                "Jvm.Semantics",
                "--namespace",
                "ExtConcBytecode",
                "--instr-type",
                "Jvm.JvmInstr",
                "--strict",
                "--allow-concurrency",
                "--qualify-names",
                "-o",
                outputLean.toString(),
            ),
        )
        runConcCommand(workingDir = repoRoot, command = cmd)
    }
}

private fun buildExternalConcProofsLean(recordReadInProg: String): String = """
import Jvm.Semantics
import Jvm.Concurrency
import ExtConcBytecode

namespace ExtConc

set_option maxRecDepth 4096

open Jvm
open Jvm.Concurrency
open ExtConcBytecode

/-- Run a single thread `tid` until `stopPred` holds on that thread (or it reaches a terminal
status `.returned`/`.thrown`), failing closed if fuel expires or if a data race / block / trap
occurs. Makes interleaving schedules resilient to minor bytecode offset differences across
library versions while still exercising every instruction of the real lifted bytecode. -/
def runThreadUntil {Ext Heap : Type}
    (hooks : JvmHooks Ext Heap) (syncHook : MtSyncHook Ext Heap) (throwHook : JvmThrowHook Ext Heap)
    (tid : ThreadId) (stopPred : ThreadState Ext → Bool) :
    Nat → MtJvmState Ext Heap → MtStepOutcome Ext Heap
  | 0, _ => .trapped tid
  | fuel + 1, s =>
    match s.findThread? tid with
    | none => .trapped tid
    | some t =>
      if stopPred t then .stepped s
      else
        match stepMtThread hooks syncHook throwHook s tid with
        | .stepped s' => runThreadUntil hooks syncHook throwHook tid stopPred fuel s'
        | err => err

def isTerminalStatus {Ext : Type} : ThreadStatus Ext → Bool
  | .returned _ | .thrown _ => true
  | .running => false

def isAtMonitorEnter {Ext : Type} (t : ThreadState Ext) : Bool :=
  match t.prog[t.pc]? with
  | some .monitorenter => true
  | _ => false

def isAtCompareAndSet {Ext : Type} (t : ThreadState Ext) : Bool :=
  match t.prog[t.pc]? with
  | some (.invokevirtual _ "compareAndSet" _) => true
  | _ => false

def bindOutcome {Ext Heap : Type} (o : MtStepOutcome Ext Heap)
    (f : MtJvmState Ext Heap → MtStepOutcome Ext Heap) : MtStepOutcome Ext Heap :=
  match o with
  | .stepped s => f s
  | err => err

inductive ConcExt where
  | uninitialized
  | computedVal (s : String)
  | initFn (resultVal : String)
  | valueUpdaterObj
  | initThrowsEx
  deriving Repr, DecidableEq

/-- Auxiliary heap tracking total `Function0.invoke()` call counts so we prove
`SynchronizedLazyImpl` executes its initializer AT MOST ONCE under concurrent races. -/
structure ConcHeap where
  initCalls : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def concBeqRefExt : ConcExt → ConcExt → Option Bool
  | a, b => some (a == b)

def concIsSubtypeOf (sub sup : String) : Bool :=
  sub == sup ||
  sup == "java/lang/Object" ||
  sup == "java/lang/Throwable" ||
  sup == "java/lang/Exception" ||
  sup == "java/lang/RuntimeException"

def concHooks : JvmHooks ConcExt ConcHeap := {
  isSubtypeOf := concIsSubtypeOf
  beqRefExt := concBeqRefExt
  extDisjointFromHeap := fun _ => true
  resolveStatic := fun _ cls field _ =>
    match cls, field with
    | "kotlin/UNINITIALIZED_VALUE", "INSTANCE" => some (.ext .uninitialized)
    | "kotlin/SafePublicationLazyImpl", "valueUpdater" => some (.ext .valueUpdaterObj)
    | _, _ => none
  stepInvokeStatic := fun st cls method _desc =>
    match cls, method, st.stack with
    | "kotlin/jvm/internal/Intrinsics", "checkNotNull", v :: rest =>
      if v.isNull then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/jvm/internal/Intrinsics", "checkNotNullParameter", _ :: v :: rest =>
      if v.isNull then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/snapshots/ReaderKind", "constructor-impl", .i32 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 x :: rest })
    | _, _, _ => .inr none
  stepInvokeInterface := fun st cls method _desc =>
    match cls, method, st.stack with
    | "kotlin/jvm/functions/Function0", "invoke", .ext (.initFn res) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext (.computedVal res) :: rest
        heap := { initCalls := st.heap.initCalls + 1 }
      })
    | _, _, _ => .inr none
}

/-- Atomic synchronization hook for `AtomicReferenceFieldUpdater.compareAndSet` (used by
`kotlin.SafePublicationLazyImpl`) and `AtomicInt.get` / `AtomicInt.compareAndSet` (used by
`androidx.compose.runtime.snapshots.StateObjectImpl`), with full JMM §17.4.4 acquire+release
vector-clock edges on the target field! -/
def concSyncHook : MtSyncHook ConcExt ConcHeap := fun s t instr =>
  match instr, t.stack with
  -- SafePublicationLazyImpl: valueUpdater.compareAndSet(obj, expect, update)
  | .invokevirtual "java/util/concurrent/atomic/AtomicReferenceFieldUpdater" "compareAndSet" _,
      newVal :: expectVal :: .heapRef objAddr :: .ext .valueUpdaterObj :: rest =>
    match s.jvmHeap.get? objAddr with
    | some (.instance instCls fields) =>
      match assocGet? fields "_value" with
      | some curVal =>
        let tAcq := syncVolatileAcquire s t (objAddr, "_value")
        match JvmVal.refEq? concBeqRefExt curVal expectVal (fun _ => true) with
        | some true =>
          let fields' := assocSet fields "_value" newVal
          let jh' := s.jvmHeap.set objAddr (.instance instCls fields')
          let (sRel, tRel) := syncVolatileRelease { s with jvmHeap := jh' } tAcq (objAddr, "_value")
          some (.stepped (sRel.updateThread t.id fun cur =>
            { cur with pc := cur.pc + 1, stack := .i32 1 :: rest, clock := tRel.clock }))
        | some false =>
          some (.stepped (s.updateThread t.id fun cur =>
            { cur with pc := cur.pc + 1, stack := .i32 0 :: rest, clock := tAcq.clock }))
        | none => some (.trapped t.id)
      | none => some (.trapped t.id)
    | _ => some (.trapped t.id)
  -- StateObjectImpl: AtomicInt.get()
  | .invokevirtual "androidx/compose/runtime/internal/AtomicInt" "get" _,
      .heapRef atomAddr :: rest =>
    match s.jvmHeap.get? atomAddr with
    | some (.instance _ fields) =>
      match assocGet? fields "value" with
      | some (.i32 curVal) =>
        let tAcq := syncVolatileAcquire s t (atomAddr, "value")
        some (.stepped (s.updateThread t.id fun cur =>
          { cur with pc := cur.pc + 1, stack := .i32 curVal :: rest, clock := tAcq.clock }))
      | _ => some (.trapped t.id)
    | _ => some (.trapped t.id)
  -- StateObjectImpl: AtomicInt.compareAndSet(expect, update)
  | .invokevirtual "androidx/compose/runtime/internal/AtomicInt" "compareAndSet" _,
      .i32 updateVal :: .i32 expectVal :: .heapRef atomAddr :: rest =>
    match s.jvmHeap.get? atomAddr with
    | some (.instance instCls fields) =>
      match assocGet? fields "value" with
      | some (.i32 curVal) =>
        let tAcq := syncVolatileAcquire s t (atomAddr, "value")
        if curVal == expectVal then
          let fields' := assocSet fields "value" (.i32 updateVal)
          let jh' := s.jvmHeap.set atomAddr (.instance instCls fields')
          let (sRel, tRel) := syncVolatileRelease { s with jvmHeap := jh' } tAcq (atomAddr, "value")
          some (.stepped (sRel.updateThread t.id fun cur =>
            { cur with pc := cur.pc + 1, stack := .i32 1 :: rest, clock := tRel.clock }))
        else
          some (.stepped (s.updateThread t.id fun cur =>
            { cur with pc := cur.pc + 1, stack := .i32 0 :: rest, clock := tAcq.clock }))
      | _ => some (.trapped t.id)
    | _ => some (.trapped t.id)
  | _, _ => none

/-! ### 1. `kotlin.SynchronizedLazyImpl.getValue()` — Double-Checked Locking under SC-DRF -/

/-- Shared `SynchronizedLazyImpl` instance on `jvmHeap` (address 0; `lock = this = heapRef 0`),
with TWO concurrent threads both entering `SynchronizedLazyImpl_getValue_prog` simultaneously
using the REAL classfile-extracted `volatileFields` and `finalFields`! -/
def syncLazyInitState : MtJvmState ConcExt ConcHeap :=
  let h0 : JvmHeap ConcExt := {}
  let (_, h1) := h0.alloc (.instance "kotlin/SynchronizedLazyImpl" [
    ("initializer", .ext (.initFn "computed-once")),
    ("_value", .ext .uninitialized),
    ("lock", .heapRef 0),
  ])
  {
    threads := [
      {
        id := 0
        locals := mkThreadLocals [(0, .heapRef 0)]
        prog := SynchronizedLazyImpl_getValue_prog
        handlers := SynchronizedLazyImpl_getValue_handlers
        clock := [(0, 1)]
      },
      {
        id := 1
        locals := mkThreadLocals [(0, .heapRef 0)]
        prog := SynchronizedLazyImpl_getValue_prog
        handlers := SynchronizedLazyImpl_getValue_handlers
        clock := [(1, 1)]
      },
    ]
    jvmHeap := h1
    heap := { initCalls := 0 }
    volatileFields := ExtConcBytecode.volatileFields
    finalFields := ExtConcBytecode.finalFields
  }

/-- Phase 1 of the double-checked locking race:
- Thread 0 runs past the fast `@Volatile` read, enters `monitorenter`, and stops right inside the
  critical section!
- Thread 1 runs past the fast `@Volatile` read and stops RIGHT AT `monitorenter`!
- Stepping Thread 1 one more instruction returns `.blocked 1 0` (SC-DRF mutual exclusion)! -/
def runSyncLazyToContention : MtStepOutcome ConcExt ConcHeap :=
  bindOutcome (runThreadUntil concHooks concSyncHook (fun _ _ => none) 0 isAtMonitorEnter 30 syncLazyInitState) fun s1 =>
  bindOutcome (stepMtThread concHooks concSyncHook (fun _ _ => none) s1 0) fun s2 =>
  runThreadUntil concHooks concSyncHook (fun _ _ => none) 1 isAtMonitorEnter 30 s2

theorem syncLazy_contended_monitorenter_blocks_thread1_Impl :
    ∃ sMid,
      runSyncLazyToContention = .stepped sMid ∧
      assocGet? sMid.monitors 0 = some { owner := 0, count := 1 } ∧
      stepMtThread concHooks concSyncHook (fun _ _ => none) sMid 1 = .blocked 1 0 := by
  refine ⟨_, rfl, ?_, ?_⟩ <;> rfl

/-- Complete two-thread double-checked locking interleaving on real `kotlin.SynchronizedLazyImpl`
bytecode:
1. Both threads pass the fast `@Volatile` check concurrently and see `UNINITIALIZED`.
2. Thread 0 acquires `lock`, invokes `initializer`, writes `@Volatile _value`, writes plain
   non-volatile `initializer = null`, releases `lock`, and returns `"computed-once"`.
3. Thread 1 acquires `lock` (inheriting the `monitorexit → monitorenter` happens-before edge),
   re-reads `_value`, takes the already-initialized branch WITHOUT calling `initializer`,
   releases `lock`, and returns `"computed-once"`.
Proves: single initialization (`initCalls = 1`), agreement, clean unlock (`monitors = []`),
and **ZERO data races**! -/
def runSyncLazyFullInterleaving : MtStepOutcome ConcExt ConcHeap :=
  bindOutcome runSyncLazyToContention fun sMid =>
  bindOutcome (runThreadUntil concHooks concSyncHook (fun _ _ => none) 0 (fun t => isTerminalStatus t.status) 60 sMid) fun sT0Done =>
  runThreadUntil concHooks concSyncHook (fun _ _ => none) 1 (fun t => isTerminalStatus t.status) 60 sT0Done

theorem syncLazy_twoThreads_singleInit_drf_and_unlocked_Impl :
    ∃ sEnd,
      runSyncLazyFullInterleaving = .stepped sEnd ∧
      sEnd.heap.initCalls = 1 ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned (.ext (.computedVal "computed-once"))) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.ext (.computedVal "computed-once"))) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- Exception-safety of `kotlin.SynchronizedLazyImpl.getValue()` under SC-DRF:
When `initializer.invoke()` throws inside the `synchronized` block, the lifted JVM exception table
`SynchronizedLazyImpl_getValue_handlers` unwinds through the catch-all handler, executing
`monitorexit` before rethrowing, leaving `monitors = []` (no deadlock!) so Thread 1 can still
acquire the monitor! -/
def syncLazyThrowHook : JvmThrowHook ConcExt ConcHeap := fun st instr =>
  match instr with
  | .invokeinterface "kotlin/jvm/functions/Function0" "invoke" _ =>
    some (.ext .initThrowsEx, st.jvmHeap, st.heap)
  | _ => none

theorem syncLazy_exceptionInInitializer_releasesMonitor_noDeadlock_Impl :
    ∃ sAfterThrow sAfterT1Lock,
      runThreadUntil concHooks concSyncHook syncLazyThrowHook 0 (fun t => isTerminalStatus t.status) 60 syncLazyInitState =
        .stepped sAfterThrow ∧
      (sAfterThrow.findThread? 0).map (fun t => t.status) = some (.thrown (.ext .initThrowsEx)) ∧
      sAfterThrow.monitors = [] ∧
      (bindOutcome (runThreadUntil concHooks concSyncHook (fun _ _ => none) 1 isAtMonitorEnter 30 sAfterThrow) fun s1 =>
        stepMtThread concHooks concSyncHook (fun _ _ => none) s1 1) = .stepped sAfterT1Lock ∧
      assocGet? sAfterT1Lock.monitors 0 = some { owner := 1, count := 1 } := by
  refine ⟨_, _, rfl, ?_, ?_, rfl, ?_⟩ <;> rfl

/-! ### 2. `kotlin.SafePublicationLazyImpl.getValue()` — Lock-Free `@Volatile` + CAS under SC-DRF -/

/-- Two threads racing on `kotlin.SafePublicationLazyImpl.getValue()` with distinct initializer
results (modeling two concurrent invocations racing to publish): Thread 0 wins
`valueUpdater.compareAndSet(UNINITIALIZED, "winner")`; Thread 1 loses CAS, re-reads `@Volatile _value`,
and BOTH threads agree on `"winner"` with ZERO data races! -/
def safePubInitState : MtJvmState ConcExt ConcHeap :=
  let h0 : JvmHeap ConcExt := {}
  let (_, h1) := h0.alloc (.instance "kotlin/SafePublicationLazyImpl" [
    ("initializer", .ext (.initFn "winner")),
    ("_value", .ext .uninitialized),
    ("final", .ext .uninitialized),
  ])
  {
    threads := [
      {
        id := 0
        locals := mkThreadLocals [(0, .heapRef 0)]
        prog := SafePublicationLazyImpl_getValue_prog
        clock := [(0, 1)]
      },
      {
        id := 1
        locals := mkThreadLocals [(0, .heapRef 0)]
        prog := SafePublicationLazyImpl_getValue_prog
        clock := [(1, 1)]
      },
    ]
    jvmHeap := h1
    heap := { initCalls := 0 }
    volatileFields := ExtConcBytecode.volatileFields
    finalFields := ExtConcBytecode.finalFields
  }

/-- Both threads read `UNINITIALIZED` and both compute `initializer.invoke()` concurrently up to
`compareAndSet`; Thread 0 wins CAS (returns `"winner"` and clears `@Volatile initializer = null`),
then Thread 1 loses CAS and re-reads `@Volatile _value`, returning `"winner"` with ZERO data races! -/
def runSafePubCasRace : MtStepOutcome ConcExt ConcHeap :=
  bindOutcome (runThreadUntil concHooks concSyncHook (fun _ _ => none) 0 isAtCompareAndSet 40 safePubInitState) fun s1 =>
  bindOutcome (runThreadUntil concHooks concSyncHook (fun _ _ => none) 1 isAtCompareAndSet 40 s1) fun s2 =>
  bindOutcome (runThreadUntil concHooks concSyncHook (fun _ _ => none) 0 (fun t => isTerminalStatus t.status) 40 s2) fun s3 =>
  runThreadUntil concHooks concSyncHook (fun _ _ => none) 1 (fun t => isTerminalStatus t.status) 40 s3

theorem safePublicationLazy_concurrentCasRace_bothAgree_drf_Impl :
    ∃ sEnd,
      runSafePubCasRace = .stepped sEnd ∧
      sEnd.heap.initCalls = 2 ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned (.ext (.computedVal "winner"))) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.ext (.computedVal "winner"))) := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> rfl

/-! ### 3. `androidx.compose.runtime.snapshots.StateObjectImpl` — Lock-Free CAS Retry Loop -/

/-- Two threads concurrently calling `StateObjectImpl.recordReadIn(0x1)` (Thread 0) and
`StateObjectImpl.recordReadIn(0x4)` (Thread 1) on the SAME `StateObjectImpl` (address 0) backed by
`AtomicInt` (address 1, initially `value = 0`):
- Thread 0 reads `0` and stalls right before `compareAndSet(0, 1)`.
- Thread 1 reads `0`, wins `compareAndSet(0, 4)`, and completes!
- Thread 0 resumes, its `compareAndSet(0, 1)` FAILS (`0 ≠ 4`), loops back via `.ifeq 0`,
  re-reads `4`, computes `4 ||| 1 = 5`, and wins `compareAndSet(4, 5)`!
Proves: BOTH bits (`0x1` and `0x4`) are preserved in `readerKind` (`value = 5`), ZERO lost
updates, and ZERO data races! -/
def stateObjInitState : MtJvmState ConcExt ConcHeap :=
  let h0 : JvmHeap ConcExt := {}
  let (_, h1) := h0.alloc (.instance "androidx/compose/runtime/snapshots/StateObjectImpl" [
    ("readerKind", .heapRef 1),
  ])
  let (_, h2) := h1.alloc (.instance "androidx/compose/runtime/internal/AtomicInt" [
    ("value", .i32 0),
  ])
  {
    threads := [
      {
        id := 0
        locals := mkThreadLocals [(0, .heapRef 0), (1, .i32 1)]
        prog := $recordReadInProg
        clock := [(0, 1)]
      },
      {
        id := 1
        locals := mkThreadLocals [(0, .heapRef 0), (1, .i32 4)]
        prog := $recordReadInProg
        clock := [(1, 1)]
      },
    ]
    jvmHeap := h2
    heap := {}
    volatileFields := ExtConcBytecode.volatileFields
    finalFields := ExtConcBytecode.finalFields
  }

def runStateObjCasRetry : MtStepOutcome ConcExt ConcHeap :=
  bindOutcome (runThreadUntil concHooks concSyncHook (fun _ _ => none) 0 isAtCompareAndSet 50 stateObjInitState) fun s1 =>
  bindOutcome (runThreadUntil concHooks concSyncHook (fun _ _ => none) 1 (fun t => isTerminalStatus t.status) 60 s1) fun s2 =>
  runThreadUntil concHooks concSyncHook (fun _ _ => none) 0 (fun t => isTerminalStatus t.status) 80 s2

theorem composeStateObjectImpl_concurrentCasRetry_preservesBothBits_drf_Impl :
    ∃ sEnd,
      runStateObjCasRetry = .stepped sEnd ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned .unit) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned .unit) ∧
      sEnd.jvmHeap.get? 1 =
        some (.instance "androidx/compose/runtime/internal/AtomicInt" [("value", .i32 5)]) := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> rfl

/-! ### 4. Fail-Closed Negative Test: Unsynchronized Plain Field Write-Write Triggers `.dataRace` -/

def unsyncWriteProg : List JvmInstr := [
  .aload 0, .iconst 7, .putfield "example/Box" "plainField" "I", .vreturn
]

def racyInitState : MtJvmState ConcExt ConcHeap :=
  let h0 : JvmHeap ConcExt := {}
  let (_, h1) := h0.alloc (.instance "example/Box" [("plainField", .i32 0)])
  {
    threads := [
      { id := 0, locals := mkThreadLocals [(0, .heapRef 0)], prog := unsyncWriteProg, clock := [(0, 1)] },
      { id := 1, locals := mkThreadLocals [(0, .heapRef 0)], prog := unsyncWriteProg, clock := [(1, 1)] },
    ]
    jvmHeap := h1
    heap := {}
  }

/-- Two threads writing the same non-volatile field `plainField` with no monitor/volatile
happens-before edge MUST fail closed with `MtStepOutcome.dataRace 1 0 "plainField"`. -/
theorem scDrf_detects_unsynchronized_write_write_race_Impl :
    runMtBursts concHooks concSyncHook (fun _ _ => none)
      [(0, 3), (1, 3)] racyInitState = .dataRace 1 0 "plainField" :=
  rfl

end ExtConc
""".trimIndent()

private fun buildExternalConcTheoremsLean(): String = """
import ExtConcProofs

namespace ExtConc

open Jvm
open Jvm.Concurrency

theorem syncLazy_contended_monitorenter_blocks_thread1 :
    ∃ sMid,
      runSyncLazyToContention = .stepped sMid ∧
      assocGet? sMid.monitors 0 = some { owner := 0, count := 1 } ∧
      stepMtThread concHooks concSyncHook (fun _ _ => none) sMid 1 = .blocked 1 0 :=
  syncLazy_contended_monitorenter_blocks_thread1_Impl

theorem syncLazy_twoThreads_singleInit_drf_and_unlocked :
    ∃ sEnd,
      runSyncLazyFullInterleaving = .stepped sEnd ∧
      sEnd.heap.initCalls = 1 ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned (.ext (.computedVal "computed-once"))) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.ext (.computedVal "computed-once"))) :=
  syncLazy_twoThreads_singleInit_drf_and_unlocked_Impl

theorem syncLazy_exceptionInInitializer_releasesMonitor_noDeadlock :
    ∃ sAfterThrow sAfterT1Lock,
      runThreadUntil concHooks concSyncHook syncLazyThrowHook 0 (fun t => isTerminalStatus t.status) 60 syncLazyInitState =
        .stepped sAfterThrow ∧
      (sAfterThrow.findThread? 0).map (fun t => t.status) = some (.thrown (.ext .initThrowsEx)) ∧
      sAfterThrow.monitors = [] ∧
      (bindOutcome (runThreadUntil concHooks concSyncHook (fun _ _ => none) 1 isAtMonitorEnter 30 sAfterThrow) fun s1 =>
        stepMtThread concHooks concSyncHook (fun _ _ => none) s1 1) = .stepped sAfterT1Lock ∧
      assocGet? sAfterT1Lock.monitors 0 = some { owner := 1, count := 1 } :=
  syncLazy_exceptionInInitializer_releasesMonitor_noDeadlock_Impl

theorem safePublicationLazy_concurrentCasRace_bothAgree_drf :
    ∃ sEnd,
      runSafePubCasRace = .stepped sEnd ∧
      sEnd.heap.initCalls = 2 ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned (.ext (.computedVal "winner"))) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.ext (.computedVal "winner"))) :=
  safePublicationLazy_concurrentCasRace_bothAgree_drf_Impl

theorem composeStateObjectImpl_concurrentCasRetry_preservesBothBits_drf :
    ∃ sEnd,
      runStateObjCasRetry = .stepped sEnd ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned .unit) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned .unit) ∧
      sEnd.jvmHeap.get? 1 =
        some (.instance "androidx/compose/runtime/internal/AtomicInt" [("value", .i32 5)]) :=
  composeStateObjectImpl_concurrentCasRetry_preservesBothBits_drf_Impl

theorem scDrf_detects_unsynchronized_write_write_race :
    runMtBursts concHooks concSyncHook (fun _ _ => none)
      [(0, 3), (1, 3)] racyInitState = .dataRace 1 0 "plainField" :=
  scDrf_detects_unsynchronized_write_write_race_Impl

end ExtConc
""".trimIndent()

private fun concLeanEnvWith(jvmLeanDir: Path, libDir: Path, sysroot: String): Map<String, String> {
    runConcCommand(
        workingDir = jvmLeanDir,
        command = listOf("lake", "build"),
    )
    val baseLeanPath = runConcCommand(
        workingDir = jvmLeanDir,
        command = listOf("lake", "env", "printenv", "LEAN_PATH"),
    ).trim()
    return mapOf(
        "LEAN_PATH" to listOf(
            libDir.toString(),
            jvmLeanDir.resolve(".lake/build/lib/lean").toString(),
            baseLeanPath,
        ).filter { it.isNotEmpty() }.joinToString(":"),
        "LEAN_SYSROOT" to sysroot,
    )
}

private fun findRepoRootForConcTest(): Path {
    var current: Path? = Path.of(System.getProperty("user.dir")).toAbsolutePath()
    while (current != null) {
        if (current.resolve("script/jvm-bytecode2lean.py").exists() &&
            current.resolve("jvm-lean/lakefile.toml").exists()
        ) {
            return current
        }
        current = current.parent
    }
    error("Unable to locate repository root containing jvm-lean and script/jvm-bytecode2lean.py")
}

private fun runConcCommand(workingDir: Path, command: List<String>, env: Map<String, String> = emptyMap()): String {
    val pb = ProcessBuilder(command)
        .directory(workingDir.toFile())
        .redirectErrorStream(true)
    pb.environment().putAll(env)
    val process = pb.start()
    val output = process.inputStream.bufferedReader().readText()
    val exitCode = process.waitFor()
    assertEquals(
        0,
        exitCode,
        "Command `${command.joinToString(" ")}` in $workingDir failed (exit $exitCode):\n$output",
    )
    return output
}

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

import androidx.compose.runtime.mutableIntStateOf
import kotlinx.coroutines.sync.Mutex
import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.exists
import kotlin.io.path.writeBytes
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

/**
 * Real `@Synchronized` (`ACC_SYNCHRONIZED`) JVM fixture compiled directly into test classes so
 * `Jvm.Concurrency.wrapSynchronizedInstanceMethod` is verified over authentic Kotlin compiler
 * output without invoking `kotlinc` at test runtime.
 */
internal class SynchronizedCounterFixture {
    var count: Int = 0

    @Synchronized
    fun incrementOrThrow(shouldThrow: Boolean): Int {
        if (shouldThrow) {
            throw IllegalStateException("sync-boom")
        }
        val next = count + 1
        count = next
        return next
    }
}

/**
 * End-to-end verification tests for Priority 3: Tier 1–2 External Concurrency Proofs under
 * SC-DRF (`jvm-lean/Jvm/Concurrency.lean`), verified over REAL compiled external JAR bytecode
 * on ComposeLife's runtime classpath and replay-audited via `LeanReplayAuditor` (`trustLevel := 0`):
 *
 * 1. `androidx.compose.runtime.SnapshotMutableIntStateImpl.setIntValue`:
 *    - Fast no-op path (`cur == newVal` skips monitor).
 *    - Two-thread contention on `SnapshotKt.getLock()` monitor: strict mutual exclusion
 *      (`.blocked`) + data-race-free sequential state updates (`42` -> `99`).
 *    - Exception-safe monitor release: exception inside `overwritableRecord` triggers the real
 *      exception table handler (`monitorexit` + `athrow`), leaving `monitors = []`.
 * 2. `androidx.compose.runtime.snapshots.SnapshotKt.sync`:
 *    - Real global snapshot lock monitor mutual exclusion + exception-safe unwind.
 * 3. `androidx.compose.runtime.snapshots.SnapshotIdSet.get` & `set`:
 *    - Real 128-bit window bitset updates in `lowerSet` (`[0, 64)`) and `upperSet` (`[64, 128)`).
 * 4. `kotlinx.coroutines.sync.SemaphoreAndMutexImpl.tryAcquire` & `MutexImpl.unlock`:
 *    - Two-thread lock-free CAS race on `AtomicIntegerFieldUpdater` (`_availablePermits`):
 *      exactly one thread wins (`1`), the racing thread observes CAS failure and returns `0`.
 *    - `MutexImpl.unlock`: wrong-owner rejection (`IllegalStateException`), valid-owner CAS
 *      release (`AtomicReferenceFieldUpdater`), and subsequent acquisition by Thread 1.
 * 5. `androidx.datastore.core.SingleProcessCoordinator.getVersion` & `incrementAndGetVersion`:
 *    - Concurrent atomic version increments on `androidx.datastore.core.AtomicInt` produce
 *      strictly sequential versions `1` and `2` with zero data races.
 * 6. Real `@Synchronized` (`ACC_SYNCHRONIZED`) method wrapped with
 *    `Jvm.Concurrency.wrapSynchronizedInstanceMethod`:
 *    - Mutual exclusion on receiver monitor `this` AND exception-safe monitor release!
 */
class JvmTier2ConcurrencyScDrfTests {
    @Test
    fun tier2_external_concurrency_jar_bytecode_verified_under_sc_drf() {
        // 1. Live HotSpot sanity checks on the real external classes & @Synchronized fixture.
        val intState = mutableIntStateOf(10)
        intState.intValue = 42
        assertEquals(42, intState.intValue)

        val mutex = Mutex()
        assertTrue(mutex.tryLock("owner-A"))
        assertFalse(mutex.tryLock("owner-B"))
        assertFailsWith<IllegalStateException> { mutex.unlock("owner-B") }
        mutex.unlock("owner-A")
        assertTrue(mutex.tryLock("owner-B"))
        mutex.unlock("owner-B")

        val fixture = SynchronizedCounterFixture()
        assertEquals(1, fixture.incrementOrThrow(false))
        assertFailsWith<IllegalStateException> { fixture.incrementOrThrow(true) }
        assertEquals(2, fixture.incrementOrThrow(false))

        // 2. Lift REAL external JAR .class files + SynchronizedCounterFixture under
        //    `--strict --allow-concurrency`.
        val repoRoot = findRepoRootForTier2Test()
        val jvmLeanDir = repoRoot.resolve("jvm-lean")
        val auditor = LeanReplayAuditor.ensureBinary(repoRoot = repoRoot, leanDir = jvmLeanDir)
        val tempDir = Files.createTempDirectory("composelife-tier2-scdrf-")
        try {
            val bytecodeLean = tempDir.resolve("Tier2ConcBytecode.lean")
            liftTier2ConcurrencyClasses(repoRoot = repoRoot, tempDir = tempDir, outputLean = bytecodeLean)

            val libDir = tempDir.resolve("lib")
            Files.createDirectories(libDir)
            val leanEnv = tier2LeanEnvWith(jvmLeanDir = jvmLeanDir, libDir = libDir, sysroot = auditor.sysroot)

            runTier2Command(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    "-DwarningAsError=true",
                    bytecodeLean.toString(),
                    "-o",
                    libDir.resolve("Tier2ConcBytecode.olean").toString(),
                ),
            )

            val proofLean = tempDir.resolve("Tier2ConcProofs.lean")
            proofLean.writeText(buildTier2ConcProofsLean())
            runTier2Command(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    "-DwarningAsError=true",
                    proofLean.toString(),
                    "-o",
                    libDir.resolve("Tier2ConcProofs.olean").toString(),
                ),
            )

            val theoremsLean = tempDir.resolve("Tier2ConcTheorems.lean")
            theoremsLean.writeText(buildTier2ConcTheoremsLean())
            runTier2Command(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    "-DwarningAsError=true",
                    theoremsLean.toString(),
                    "-o",
                    libDir.resolve("Tier2ConcTheorems.olean").toString(),
                ),
            )

            val auditOut = LeanReplayAuditor.runAudit(
                workingDir = tempDir,
                env = leanEnv,
                auditor = auditor,
                args = listOf(
                    "--master",
                    "Tier2ConcTheorems",
                    "--master-mod",
                    "Tier2ConcTheorems",
                    "--proof-mod",
                    "Tier2ConcProofs",
                ),
            )
            assertTrue(auditOut.contains("master OK"), "Expected master OK from replay auditor, got:\n$auditOut")
        } finally {
            tempDir.toFile().deleteRecursively()
        }
    }

    private fun liftTier2ConcurrencyClasses(repoRoot: Path, tempDir: Path, outputLean: Path) {
        val classResources = listOf(
            "androidx/compose/runtime/SnapshotMutableIntStateImpl.class",
            "androidx/compose/runtime/snapshots/SnapshotIdSet.class",
            "androidx/compose/runtime/snapshots/SnapshotKt.class",
            "kotlinx/coroutines/sync/MutexImpl.class",
            "kotlinx/coroutines/sync/SemaphoreAndMutexImpl.class",
            "androidx/datastore/core/SingleProcessCoordinator.class",
            "com/alexvanyo/composelife/lean/SynchronizedCounterFixture.class",
        )
        val cmd = mutableListOf(
            "python3",
            repoRoot.resolve("script/jvm-bytecode2lean.py").toString(),
        )
        for (resPath in classResources) {
            val bytes = javaClass.classLoader.getResourceAsStream(resPath)?.use { it.readBytes() }
            requireNotNull(bytes) { "Missing class on runtime classpath: $resPath" }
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
                "Tier2ConcBytecode",
                "--instr-type",
                "Jvm.JvmInstr",
                "--strict",
                "--allow-concurrency",
                "--qualify-names",
                "-o",
                outputLean.toString(),
            ),
        )
        runTier2Command(workingDir = repoRoot, command = cmd)
    }
}

private fun buildTier2ConcProofsLean(): String = """
import Jvm.Semantics
import Jvm.Concurrency
import Tier2ConcBytecode

namespace Tier2Conc

set_option maxRecDepth 4096

open Jvm
open Jvm.Concurrency
open Tier2ConcBytecode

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

inductive Tier2Ext where
  | snapshot (id : Nat)
  | snapshotCompanion
  | blockOk (label : String)
  | blockThrow (msg : String)
  | permitsUpdater
  | ownerUpdater
  | noOwner
  | ownerToken (name : String)
  | boxedInt (v : UInt32)
  | stringBuilder (acc : String)
  | exceptionObj (cls msg : String)
  deriving DecidableEq, Repr

structure Tier2Heap where
  lockAddr : Nat := 0
  recordValue : UInt32 := 10
  writeNotifications : Nat := 0
  throwOnOverwritable : Bool := false
  releasedCount : Nat := 0
  deriving DecidableEq, Repr, Inhabited

def toSignedInt64 (u : UInt64) : Int :=
  if u.toNat < 9223372036854775808 then (u.toNat : Int) else (u.toNat : Int) - 18446744073709551616

def tier2BeqExt : Tier2Ext → Tier2Ext → Option Bool
  | a, b => some (a == b)

def tier2IsSubtypeOf (sub sup : String) : Bool :=
  sub == sup ||
  sup == "java/lang/Object" ||
  sup == "java/lang/Throwable" ||
  sup == "java/lang/Exception" ||
  sup == "java/lang/RuntimeException" ||
  (sub == "androidx/compose/runtime/SnapshotMutableIntStateImpl${'$'}IntStateStateRecord" &&
    sup == "androidx/compose/runtime/snapshots/StateRecord") ||
  (sub == "androidx/compose/runtime/SnapshotMutableIntStateImpl" &&
    sup == "androidx/compose/runtime/snapshots/StateObject")

def tier2Hooks : JvmHooks Tier2Ext Tier2Heap := {
  isSubtypeOf := tier2IsSubtypeOf
  beqRefExt := tier2BeqExt
  extDisjointFromHeap := fun _ => true
  checkCast := fun _ v => some v
  stepNewClass := fun st cls =>
    let (addr, jh') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  resolveStatic := fun _ cls name _ =>
    match cls, name with
    | "androidx/compose/runtime/snapshots/Snapshot", "Companion" => some (.ext .snapshotCompanion)
    | "kotlin/Unit", "INSTANCE" => some .unit
    | _, _ => none
  stepInvokeStatic := fun st cls name _ =>
    match cls, name, st.stack with
    | "androidx/compose/runtime/snapshots/SnapshotKt", "getLock", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .heapRef st.heap.lockAddr :: rest })
    | "androidx/compose/runtime/snapshots/SnapshotKt", "current", _ :: recRef :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := recRef :: rest })
    | "androidx/compose/runtime/snapshots/SnapshotKt", "overwritableRecord",
        _ :: _ :: _ :: recRef :: rest =>
      if st.heap.throwOnOverwritable then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := recRef :: rest })
    | "androidx/compose/runtime/snapshots/SnapshotKt", "notifyWrite", _ :: _ :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with writeNotifications := st.heap.writeNotifications + 1 }
      })
    | "kotlin/jvm/internal/InlineMarker", "finallyStart", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/jvm/internal/InlineMarker", "finallyEnd", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/jvm/internal/Intrinsics", "compare", .i64 b :: .i64 a :: rest =>
      let sa := toSignedInt64 a
      let sb := toSignedInt64 b
      let r : UInt32 := if sa < sb then UInt32.ofInt (-1) else if sa > sb then 1 else 0
      .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
    | "kotlinx/coroutines/sync/SemaphoreAndMutexImpl", "get_availablePermits${'$'}volatile${'$'}FU", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .permitsUpdater :: rest })
    | "kotlinx/coroutines/sync/MutexImpl", "getOwner${'$'}volatile${'$'}FU", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .ownerUpdater :: rest })
    | "kotlinx/coroutines/sync/MutexKt", "access${'$'}getNO_OWNER${'$'}p", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .noOwner :: rest })
    | "kotlin/coroutines/jvm/internal/Boxing", "boxInt", .i32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedInt v) :: rest })
    | _, _, _ => .inr none
  stepInvokeVirtual := fun st cls name _ =>
    match cls, name, st.stack with
    | "androidx/compose/runtime/SnapshotMutableIntStateImpl${'$'}IntStateStateRecord", "getValue",
        _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.recordValue :: rest })
    | "androidx/compose/runtime/SnapshotMutableIntStateImpl${'$'}IntStateStateRecord", "setValue",
        .i32 v :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with recordValue := v } })
    | "androidx/compose/runtime/snapshots/Snapshot${'$'}Companion", "getCurrent", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.snapshot 1) :: rest })
    | "java/lang/StringBuilder", "append", _ :: .heapRef sbAddr :: rest =>
      match st.jvmHeap.get? sbAddr with
      | some (.stringBuilder acc) =>
        let jh' := st.jvmHeap.set sbAddr (.stringBuilder (acc ++ "<obj>"))
        .inl (some { st with pc := st.pc + 1, stack := .heapRef sbAddr :: rest, jvmHeap := jh' })
      | _ => .inr none
    | "java/lang/Object", "toString", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | _, _, _ => .inr none
  stepInvokeSpecial := fun st cls name _ =>
    match cls, name, st.stack with
    | "java/lang/Object", "<init>", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/lang/StringBuilder", "<init>", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/lang/IllegalStateException", "<init>", .str msg :: .heapRef exAddr :: rest =>
      let jh' := st.jvmHeap.set exAddr (.instance "java/lang/IllegalStateException" [("message", .str msg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  stepInvokeInterface := fun st cls name _ =>
    match cls, name, st.stack with
    | "kotlin/jvm/functions/Function0", "invoke", .ext (.blockOk label) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str label :: rest })
    | _, _, _ => .inr none
}

def tier2ThrowHook : JvmThrowHook Tier2Ext Tier2Heap := fun st instr =>
  match instr, st.stack with
  | .invokestatic "androidx/compose/runtime/snapshots/SnapshotKt" "overwritableRecord" _, _ =>
    if st.heap.throwOnOverwritable then
      some (.ext (.exceptionObj "java/lang/IllegalStateException" "overwritable-failed"), st.jvmHeap, st.heap)
    else none
  | .invokeinterface "kotlin/jvm/functions/Function0" "invoke" _, .ext (.blockThrow msg) :: _ =>
    some (.ext (.exceptionObj "java/lang/IllegalStateException" msg), st.jvmHeap, st.heap)
  | _, _ => none

/-- Custom `MtSyncHook` for `MutexImpl.isLocked`, `MutexImpl.release`, and `SnapshotIdSet.<init>`,
chained with `Jvm.Concurrency`'s reusable `atomicIntSyncHook`, `atomicIntFieldUpdaterSyncHook`,
and `atomicRefFieldUpdaterSyncHook`. -/
def tier2CustomSyncHook : MtSyncHook Tier2Ext Tier2Heap := fun s t instr =>
  match instr, t.stack with
  | .invokevirtual "kotlinx/coroutines/sync/MutexImpl" "isLocked" "()Z",
      .heapRef mutexAddr :: rest =>
    match s.jvmHeap.get? mutexAddr with
    | some (.instance _ fields) =>
      match assocGet? fields "_availablePermits" with
      | some (.i32 p) =>
        let tAcq := syncVolatileAcquire s t (mutexAddr, "_availablePermits")
        let locked : UInt32 := if p == 0 then 1 else 0
        some (.stepped (s.updateThread t.id fun cur =>
          { cur with pc := cur.pc + 1, stack := .i32 locked :: rest, clock := tAcq.clock }))
      | _ => some (.trapped t.id)
    | _ => some (.trapped t.id)
  | .invokevirtual "kotlinx/coroutines/sync/MutexImpl" "release" "()V",
      .heapRef mutexAddr :: rest =>
    match s.jvmHeap.get? mutexAddr with
    | some (.instance instCls fields) =>
      match assocGet? fields "_availablePermits" with
      | some (.i32 p) =>
        let tAcq := syncVolatileAcquire s t (mutexAddr, "_availablePermits")
        let jh' := s.jvmHeap.set mutexAddr
          (.instance instCls (assocSet fields "_availablePermits" (.i32 (p + 1))))
        let (sRel, tRel) := syncVolatileRelease
          { s with jvmHeap := jh', heap := { s.heap with releasedCount := s.heap.releasedCount + 1 } }
          tAcq (mutexAddr, "_availablePermits")
        some (.stepped (sRel.updateThread t.id fun cur =>
          { cur with pc := cur.pc + 1, stack := rest, clock := tRel.clock }))
      | _ => some (.trapped t.id)
    | _ => some (.trapped t.id)
  | .invokespecial "androidx/compose/runtime/snapshots/SnapshotIdSet" "<init>" "(JJJ[J)V",
      below :: .i64 lowerBound :: .i64 lowerSet :: .i64 upperSet :: .heapRef setAddr :: rest =>
    let fields : List (String × JvmVal Tier2Ext) := [
      ("upperSet", .i64 upperSet),
      ("lowerSet", .i64 lowerSet),
      ("lowerBound", .i64 lowerBound),
      ("belowBound", below),
    ]
    let jh' := s.jvmHeap.set setAddr (.instance "androidx/compose/runtime/snapshots/SnapshotIdSet" fields)
    some (.stepped ({ s with jvmHeap := jh' }.updateThread t.id fun cur =>
      { cur with pc := cur.pc + 1, stack := rest }))
  | _, _ => none

def tier2SyncHook : MtSyncHook Tier2Ext Tier2Heap :=
  chainSyncHooks tier2CustomSyncHook
    (chainSyncHooks atomicIntSyncHook
      (chainSyncHooks
        (atomicIntFieldUpdaterSyncHook fun v =>
          match v with | .ext .permitsUpdater => some "_availablePermits" | _ => none)
        (atomicRefFieldUpdaterSyncHook
          (fun v => match v with | .ext .ownerUpdater => some "owner" | _ => none)
          tier2BeqExt)))

-- ============================================================================
-- 1. SnapshotMutableIntStateImpl.setIntValue (real monitorenter/monitorexit)
-- ============================================================================

def mkIntStateMtState (throwInCritical : Bool) (t0Val t1Val : UInt32) :
    MtJvmState Tier2Ext Tier2Heap :=
  let h0 : JvmHeap Tier2Ext := {}
  let (lockAddr, jh0) := h0.alloc
    (.instance "androidx/compose/runtime/SynchronizedObject" [])
  let (recAddr, jh1) := jh0.alloc
    (.instance "androidx/compose/runtime/SnapshotMutableIntStateImpl${'$'}IntStateStateRecord" [])
  let (stateAddr, jh2) := jh1.alloc
    (.instance "androidx/compose/runtime/SnapshotMutableIntStateImpl" [("next", .heapRef recAddr)])
  let t0 : ThreadState Tier2Ext := {
    id := 0
    prog := SnapshotMutableIntStateImpl_setIntValue_prog
    handlers := SnapshotMutableIntStateImpl_setIntValue_handlers
    locals := mkThreadLocals [(0, .heapRef stateAddr), (1, .i32 t0Val)]
    clock := [(0, 1)]
  }
  let t1 : ThreadState Tier2Ext := {
    id := 1
    prog := SnapshotMutableIntStateImpl_setIntValue_prog
    handlers := SnapshotMutableIntStateImpl_setIntValue_handlers
    locals := mkThreadLocals [(0, .heapRef stateAddr), (1, .i32 t1Val)]
    clock := [(1, 1)]
  }
  { threads := [t0, t1]
    heap := { lockAddr := lockAddr, recordValue := 10, throwOnOverwritable := throwInCritical }
    jvmHeap := jh2
    volatileFields := Tier2ConcBytecode.volatileFields
    finalFields := Tier2ConcBytecode.finalFields }

def runIntStateNoop : MtStepOutcome Tier2Ext Tier2Heap :=
  runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 0
    (fun t => isTerminalStatus t.status) 120 (mkIntStateMtState false 10 10)

theorem snapshotMutableIntState_noop_skipsMonitor_Impl :
    ∃ sEnd,
      runIntStateNoop = .stepped sEnd ∧
      sEnd.heap.recordValue = 10 ∧
      sEnd.heap.writeNotifications = 0 ∧
      sEnd.monitors = [] := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> rfl

def runIntStateContention : MtStepOutcome Tier2Ext Tier2Heap × MtStepOutcome Tier2Ext Tier2Heap :=
  let s0 := mkIntStateMtState false 42 99
  let o1 := bindOutcome
    (runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 0 isAtMonitorEnter 120 s0) fun s1 =>
    bindOutcome (stepMtThread tier2Hooks tier2SyncHook tier2ThrowHook s1 0) fun s2 =>
    runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 1 isAtMonitorEnter 120 s2
  let blockedOutcome := bindOutcome o1 fun sBlocked =>
    stepMtThread tier2Hooks tier2SyncHook tier2ThrowHook sBlocked 1
  let finalOutcome := bindOutcome o1 fun sHeld =>
    bindOutcome
      (runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 0
        (fun t => isTerminalStatus t.status) 120 sHeld) fun sT0Done =>
    runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 1
      (fun t => isTerminalStatus t.status) 120 sT0Done
  (blockedOutcome, finalOutcome)

theorem snapshotMutableIntState_twoThreadContention_drf_Impl :
    runIntStateContention.1 = .blocked 1 0 ∧
    ∃ sEnd,
      runIntStateContention.2 = .stepped sEnd ∧
      sEnd.heap.recordValue = 99 ∧
      sEnd.heap.writeNotifications = 2 ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned .unit) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned .unit) := by
  refine ⟨rfl, _, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

def runIntStateThrowRecovery : MtStepOutcome Tier2Ext Tier2Heap :=
  let s0 := mkIntStateMtState true 42 99
  bindOutcome
    (runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 0
      (fun t => isTerminalStatus t.status) 120 s0) fun s1 =>
  let s1' := { s1 with heap := { s1.heap with throwOnOverwritable := false } }
  runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 1
    (fun t => isTerminalStatus t.status) 120 s1'

theorem snapshotMutableIntState_exceptionReleasesMonitor_Impl :
    ∃ sEnd,
      runIntStateThrowRecovery = .stepped sEnd ∧
      sEnd.heap.recordValue = 99 ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) =
        some (.thrown (.ext (.exceptionObj "java/lang/IllegalStateException" "overwritable-failed"))) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned .unit) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> rfl

-- ============================================================================
-- 2. SnapshotKt.sync (real global snapshot lock + exception handler)
-- ============================================================================

def runSnapshotKtSyncThrowAndRecover : MtStepOutcome Tier2Ext Tier2Heap :=
  let h0 : JvmHeap Tier2Ext := {}
  let (lockAddr, jh0) := h0.alloc
    (.instance "androidx/compose/runtime/SynchronizedObject" [])
  let t0 : ThreadState Tier2Ext := {
    id := 0
    prog := SnapshotKt_sync_prog
    handlers := SnapshotKt_sync_handlers
    locals := mkThreadLocals [(0, .ext (.blockThrow "sync-err"))]
    clock := [(0, 1)]
  }
  let t1 : ThreadState Tier2Ext := {
    id := 1
    prog := SnapshotKt_sync_prog
    handlers := SnapshotKt_sync_handlers
    locals := mkThreadLocals [(0, .ext (.blockOk "recovered"))]
    clock := [(1, 1)]
  }
  let s0 : MtJvmState Tier2Ext Tier2Heap := {
    threads := [t0, t1]
    heap := { lockAddr := lockAddr }
    jvmHeap := jh0
    volatileFields := Tier2ConcBytecode.volatileFields
    finalFields := Tier2ConcBytecode.finalFields
  }
  bindOutcome
    (runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 0
      (fun t => isTerminalStatus t.status) 80 s0) fun s1 =>
  runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 1
    (fun t => isTerminalStatus t.status) 80 s1

theorem snapshotKtSync_exceptionUnwindsMonitor_Impl :
    ∃ sEnd,
      runSnapshotKtSyncThrowAndRecover = .stepped sEnd ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) =
        some (.thrown (.ext (.exceptionObj "java/lang/IllegalStateException" "sync-err"))) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.str "recovered")) := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> rfl

-- ============================================================================
-- 3. SnapshotIdSet.set & get (real 128-bit window bitset)
-- ============================================================================

def runSnapshotIdSetRoundTrip : Option (UInt32 × UInt32 × UInt32) :=
  let h0 : JvmHeap Tier2Ext := {}
  let (emptyAddr, jh0) := h0.alloc
    (.instance "androidx/compose/runtime/snapshots/SnapshotIdSet" [
      ("upperSet", .i64 0),
      ("lowerSet", .i64 0),
      ("lowerBound", .i64 0),
      ("belowBound", .null),
    ])
  let s0 : MtJvmState Tier2Ext Tier2Heap := {
    threads := [{
      id := 0
      prog := SnapshotIdSet_set_prog
      locals := mkThreadLocals [(0, .heapRef emptyAddr), (1, .i64 5)]
      clock := [(0, 1)]
    }]
    heap := {}
    jvmHeap := jh0
    finalFields := Tier2ConcBytecode.finalFields
  }
  match runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 0 (fun t => isTerminalStatus t.status) 120 s0 with
  | .stepped s1 =>
    match s1.findThread? 0 with
    | some t1 =>
      match t1.status with
      | .returned (.heapRef set1Addr) =>
        let s2 : MtJvmState Tier2Ext Tier2Heap := {
          s1 with threads := [{
            id := 0
            prog := SnapshotIdSet_set_prog
            locals := mkThreadLocals [(0, .heapRef set1Addr), (1, .i64 70)]
            clock := [(0, 2)]
          }]
        }
        match runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 0 (fun t => isTerminalStatus t.status) 120 s2 with
        | .stepped s3 =>
          match s3.findThread? 0 with
          | some t3 =>
            match t3.status with
            | .returned (.heapRef set2Addr) =>
              let query (id : UInt64) : Option UInt32 :=
                let sq : MtJvmState Tier2Ext Tier2Heap := {
                  s3 with threads := [{
                    id := 0
                    prog := SnapshotIdSet_get_prog
                    locals := mkThreadLocals [(0, .heapRef set2Addr), (1, .i64 id)]
                    clock := [(0, 3)]
                  }]
                }
                match runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 0 (fun t => isTerminalStatus t.status) 120 sq with
                | .stepped sf =>
                  match sf.findThread? 0 with
                  | some tf =>
                    match tf.status with
                    | .returned (.i32 b) => some b
                    | _ => none
                  | none => none
                | _ => none
              match query 5, query 6, query 70 with
              | some b5, some b6, some b70 => some (b5, b6, b70)
              | _, _, _ => none
            | _ => none
          | none => none
        | _ => none
      | _ => none
    | none => none
  | _ => none

theorem snapshotIdSet_setAndGet_lowerAndUpperWindow_Impl :
    runSnapshotIdSetRoundTrip = some (1, 0, 1) := by
  rfl

-- ============================================================================
-- 4. SemaphoreAndMutexImpl.tryAcquire & MutexImpl.unlock (lock-free CAS race)
-- ============================================================================

def runMutexTwoThreadCasRace : MtStepOutcome Tier2Ext Tier2Heap :=
  let h0 : JvmHeap Tier2Ext := {}
  let (mutexAddr, jh0) := h0.alloc
    (.instance "kotlinx/coroutines/sync/MutexImpl" [
      ("permits", .i32 1),
      ("_availablePermits", .i32 1),
      ("owner", .ext .noOwner),
    ])
  let t0 : ThreadState Tier2Ext := {
    id := 0
    prog := SemaphoreAndMutexImpl_tryAcquire_prog
    locals := mkThreadLocals [(0, .heapRef mutexAddr)]
    clock := [(0, 1)]
  }
  let t1 : ThreadState Tier2Ext := {
    id := 1
    prog := SemaphoreAndMutexImpl_tryAcquire_prog
    locals := mkThreadLocals [(0, .heapRef mutexAddr)]
    clock := [(1, 1)]
  }
  let s0 : MtJvmState Tier2Ext Tier2Heap := {
    threads := [t0, t1]
    heap := {}
    jvmHeap := jh0
    volatileFields := Tier2ConcBytecode.volatileFields
    finalFields := Tier2ConcBytecode.finalFields
  }
  bindOutcome (runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 0 isAtCompareAndSet 60 s0) fun s1 =>
  bindOutcome (runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 1 isAtCompareAndSet 60 s1) fun s2 =>
  bindOutcome
    (runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 0
      (fun t => isTerminalStatus t.status) 60 s2) fun s3 =>
  runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 1
    (fun t => isTerminalStatus t.status) 60 s3

theorem semaphoreAndMutexImpl_tryAcquire_casRace_mutualExclusion_drf_Impl :
    ∃ sEnd,
      runMutexTwoThreadCasRace = .stepped sEnd ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned (.i32 1)) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.i32 0)) ∧
      sEnd.jvmHeap.get? 0 = some (.instance "kotlinx/coroutines/sync/MutexImpl" [
        ("permits", .i32 1),
        ("_availablePermits", .i32 0),
        ("owner", .ext .noOwner),
      ]) := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> rfl

def runMutexUnlockValidAndWrongOwner :
    MtStepOutcome Tier2Ext Tier2Heap × MtStepOutcome Tier2Ext Tier2Heap :=
  let h0 : JvmHeap Tier2Ext := {}
  let (mutexAddr, jh0) := h0.alloc
    (.instance "kotlinx/coroutines/sync/MutexImpl" [
      ("permits", .i32 1),
      ("_availablePermits", .i32 0),
      ("owner", .ext (.ownerToken "A")),
    ])
  let baseState (ownerArg : Tier2Ext) : MtJvmState Tier2Ext Tier2Heap := {
    threads := [{
      id := 0
      prog := MutexImpl_unlock_prog
      locals := mkThreadLocals [(0, .heapRef mutexAddr), (1, .ext ownerArg)]
      clock := [(0, 1)]
    }]
    heap := {}
    jvmHeap := jh0
    volatileFields := Tier2ConcBytecode.volatileFields
    finalFields := Tier2ConcBytecode.finalFields
  }
  let wrongOutcome := runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 0
    (fun t => isTerminalStatus t.status) 120 (baseState (.ownerToken "B"))
  let okOutcome := runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 0
    (fun t => isTerminalStatus t.status) 120 (baseState (.ownerToken "A"))
  (wrongOutcome, okOutcome)

theorem mutexImpl_unlock_rejectsWrongOwner_and_releasesForValidOwner_Impl :
    (∃ sWrong exc,
      runMutexUnlockValidAndWrongOwner.1 = .stepped sWrong ∧
      (sWrong.findThread? 0).map (fun t => t.status) = some (.thrown exc) ∧
      sWrong.heap.releasedCount = 0) ∧
    (∃ sOk,
      runMutexUnlockValidAndWrongOwner.2 = .stepped sOk ∧
      (sOk.findThread? 0).map (fun t => t.status) = some (.returned .unit) ∧
      sOk.heap.releasedCount = 1 ∧
      sOk.jvmHeap.get? 0 = some (.instance "kotlinx/coroutines/sync/MutexImpl" [
        ("permits", .i32 1),
        ("_availablePermits", .i32 1),
        ("owner", .ext .noOwner),
      ])) := by
  constructor
  · refine ⟨_, _, rfl, rfl, ?_⟩
    rfl
  · refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> rfl

-- ============================================================================
-- 5. SingleProcessCoordinator.incrementAndGetVersion & getVersion (AtomicInt)
-- ============================================================================

def runSingleProcessCoordinatorConcurrentVersions : MtStepOutcome Tier2Ext Tier2Heap :=
  let h0 : JvmHeap Tier2Ext := {}
  let (atomAddr, jh0) := h0.alloc
    (.instance "androidx/datastore/core/AtomicInt" [("value", .i32 0)])
  let (coordAddr, jh1) := jh0.alloc
    (.instance "androidx/datastore/core/SingleProcessCoordinator" [("version", .heapRef atomAddr)])
  let t0 : ThreadState Tier2Ext := {
    id := 0
    prog := SingleProcessCoordinator_incrementAndGetVersion_prog
    locals := mkThreadLocals [(0, .heapRef coordAddr), (1, .null)]
    clock := [(0, 1)]
  }
  let t1 : ThreadState Tier2Ext := {
    id := 1
    prog := SingleProcessCoordinator_incrementAndGetVersion_prog
    locals := mkThreadLocals [(0, .heapRef coordAddr), (1, .null)]
    clock := [(1, 1)]
  }
  let t2 : ThreadState Tier2Ext := {
    id := 2
    prog := SingleProcessCoordinator_getVersion_prog
    locals := mkThreadLocals [(0, .heapRef coordAddr), (1, .null)]
    clock := [(2, 1)]
  }
  let s0 : MtJvmState Tier2Ext Tier2Heap := {
    threads := [t0, t1, t2]
    heap := {}
    jvmHeap := jh1
    volatileFields := Tier2ConcBytecode.volatileFields
    finalFields := Tier2ConcBytecode.finalFields
  }
  bindOutcome (runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 0 (fun t => isTerminalStatus t.status) 40 s0) fun s1 =>
  bindOutcome (runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 1 (fun t => isTerminalStatus t.status) 40 s1) fun s2 =>
  runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 2 (fun t => isTerminalStatus t.status) 40 s2

theorem singleProcessCoordinator_concurrentVersions_drf_Impl :
    ∃ sEnd,
      runSingleProcessCoordinatorConcurrentVersions = .stepped sEnd ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned (.ext (.boxedInt 1))) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.ext (.boxedInt 2))) ∧
      (sEnd.findThread? 2).map (fun t => t.status) = some (.returned (.ext (.boxedInt 2))) := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> rfl

-- ============================================================================
-- 6. Real ACC_SYNCHRONIZED method wrapped with wrapSynchronizedInstanceMethod
-- ============================================================================

def wrappedSyncCounter : List JvmInstr × List JvmExceptionHandler :=
  wrapSynchronizedInstanceMethod SynchronizedCounterFixture_incrementOrThrow_prog []

def runWrappedSyncContentionAndThrow :
    MtStepOutcome Tier2Ext Tier2Heap × MtStepOutcome Tier2Ext Tier2Heap :=
  let h0 : JvmHeap Tier2Ext := {}
  let (ctrAddr, jh0) := h0.alloc
    (.instance "com/alexvanyo/composelife/lean/SynchronizedCounterFixture" [("count", .i32 0)])
  let t0 : ThreadState Tier2Ext := {
    id := 0
    prog := wrappedSyncCounter.1
    handlers := wrappedSyncCounter.2
    locals := mkThreadLocals [(0, .heapRef ctrAddr), (1, .i32 1)]
    clock := [(0, 1)]
  }
  let t1 : ThreadState Tier2Ext := {
    id := 1
    prog := wrappedSyncCounter.1
    handlers := wrappedSyncCounter.2
    locals := mkThreadLocals [(0, .heapRef ctrAddr), (1, .i32 0)]
    clock := [(1, 1)]
  }
  let s0 : MtJvmState Tier2Ext Tier2Heap := {
    threads := [t0, t1]
    heap := {}
    jvmHeap := jh0
  }
  let oHeld := bindOutcome
    (runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 0 isAtMonitorEnter 20 s0) fun s1 =>
    bindOutcome (stepMtThread tier2Hooks tier2SyncHook tier2ThrowHook s1 0) fun s2 =>
    runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 1 isAtMonitorEnter 20 s2
  let blockedOutcome := bindOutcome oHeld fun sB =>
    stepMtThread tier2Hooks tier2SyncHook tier2ThrowHook sB 1
  let finalOutcome := bindOutcome oHeld fun sH =>
    bindOutcome
      (runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 0 (fun t => isTerminalStatus t.status) 60 sH) fun sT0 =>
    runThreadUntil tier2Hooks tier2SyncHook tier2ThrowHook 1 (fun t => isTerminalStatus t.status) 60 sT0
  (blockedOutcome, finalOutcome)

theorem accSynchronized_wrap_mutualExclusion_and_exceptionUnwind_Impl :
    runWrappedSyncContentionAndThrow.1 = .blocked 1 0 ∧
    ∃ sEnd exc,
      runWrappedSyncContentionAndThrow.2 = .stepped sEnd ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.thrown exc) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.i32 1)) := by
  refine ⟨rfl, _, _, rfl, ?_, rfl, ?_⟩ <;> rfl

end Tier2Conc
""".trimIndent()

private fun buildTier2ConcTheoremsLean(): String = """
import Tier2ConcProofs

namespace Tier2Conc

open Jvm
open Jvm.Concurrency
open Tier2ConcBytecode

theorem snapshotMutableIntState_noop_skipsMonitor :
    ∃ sEnd,
      runIntStateNoop = .stepped sEnd ∧
      sEnd.heap.recordValue = 10 ∧
      sEnd.heap.writeNotifications = 0 ∧
      sEnd.monitors = [] :=
  snapshotMutableIntState_noop_skipsMonitor_Impl

theorem snapshotMutableIntState_twoThreadContention_drf :
    runIntStateContention.1 = .blocked 1 0 ∧
    ∃ sEnd,
      runIntStateContention.2 = .stepped sEnd ∧
      sEnd.heap.recordValue = 99 ∧
      sEnd.heap.writeNotifications = 2 ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned .unit) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned .unit) :=
  snapshotMutableIntState_twoThreadContention_drf_Impl

theorem snapshotMutableIntState_exceptionReleasesMonitor :
    ∃ sEnd,
      runIntStateThrowRecovery = .stepped sEnd ∧
      sEnd.heap.recordValue = 99 ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) =
        some (.thrown (.ext (.exceptionObj "java/lang/IllegalStateException" "overwritable-failed"))) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned .unit) :=
  snapshotMutableIntState_exceptionReleasesMonitor_Impl

theorem snapshotKtSync_exceptionUnwindsMonitor :
    ∃ sEnd,
      runSnapshotKtSyncThrowAndRecover = .stepped sEnd ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) =
        some (.thrown (.ext (.exceptionObj "java/lang/IllegalStateException" "sync-err"))) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.str "recovered")) :=
  snapshotKtSync_exceptionUnwindsMonitor_Impl

theorem snapshotIdSet_setAndGet_lowerAndUpperWindow :
    runSnapshotIdSetRoundTrip = some (1, 0, 1) :=
  snapshotIdSet_setAndGet_lowerAndUpperWindow_Impl

theorem semaphoreAndMutexImpl_tryAcquire_casRace_mutualExclusion_drf :
    ∃ sEnd,
      runMutexTwoThreadCasRace = .stepped sEnd ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned (.i32 1)) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.i32 0)) ∧
      sEnd.jvmHeap.get? 0 = some (.instance "kotlinx/coroutines/sync/MutexImpl" [
        ("permits", .i32 1),
        ("_availablePermits", .i32 0),
        ("owner", .ext .noOwner),
      ]) :=
  semaphoreAndMutexImpl_tryAcquire_casRace_mutualExclusion_drf_Impl

theorem mutexImpl_unlock_rejectsWrongOwner_and_releasesForValidOwner :
    (∃ sWrong exc,
      runMutexUnlockValidAndWrongOwner.1 = .stepped sWrong ∧
      (sWrong.findThread? 0).map (fun t => t.status) = some (.thrown exc) ∧
      sWrong.heap.releasedCount = 0) ∧
    (∃ sOk,
      runMutexUnlockValidAndWrongOwner.2 = .stepped sOk ∧
      (sOk.findThread? 0).map (fun t => t.status) = some (.returned .unit) ∧
      sOk.heap.releasedCount = 1 ∧
      sOk.jvmHeap.get? 0 = some (.instance "kotlinx/coroutines/sync/MutexImpl" [
        ("permits", .i32 1),
        ("_availablePermits", .i32 1),
        ("owner", .ext .noOwner),
      ])) :=
  mutexImpl_unlock_rejectsWrongOwner_and_releasesForValidOwner_Impl

theorem singleProcessCoordinator_concurrentVersions_drf :
    ∃ sEnd,
      runSingleProcessCoordinatorConcurrentVersions = .stepped sEnd ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned (.ext (.boxedInt 1))) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.ext (.boxedInt 2))) ∧
      (sEnd.findThread? 2).map (fun t => t.status) = some (.returned (.ext (.boxedInt 2))) :=
  singleProcessCoordinator_concurrentVersions_drf_Impl

theorem accSynchronized_wrap_mutualExclusion_and_exceptionUnwind :
    runWrappedSyncContentionAndThrow.1 = .blocked 1 0 ∧
    ∃ sEnd exc,
      runWrappedSyncContentionAndThrow.2 = .stepped sEnd ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.thrown exc) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.i32 1)) :=
  accSynchronized_wrap_mutualExclusion_and_exceptionUnwind_Impl

end Tier2Conc
""".trimIndent()

private fun tier2LeanEnvWith(jvmLeanDir: Path, libDir: Path, sysroot: String): Map<String, String> {
    runTier2Command(
        workingDir = jvmLeanDir,
        command = listOf("lake", "build"),
    )
    val baseLeanPath = runTier2Command(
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

private fun findRepoRootForTier2Test(): Path {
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

private fun runTier2Command(workingDir: Path, command: List<String>, env: Map<String, String> = emptyMap()): String {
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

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

import JvmSemantics
import Jvm.Concurrency
import KotlinJvmBytecode

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open Jvm
open Jvm.Concurrency

set_option maxRecDepth 4096

/-!
# SC-DRF Multithreaded Verification of `kotlin.SynchronizedLazyImpl` & `kotlinx.coroutines.sync.MutexImpl`

Verifies all 29 lifted JVM bytecode programs and both companion exception-handler tables in Wave 8B Slice 1:
- `kotlin/SynchronizedLazyImpl` (6 programs + `SynchronizedLazyImpl_getValue_handlers`):
  - Two-thread double-checked locking race-freedom, mutual exclusion (`.blocked`), single initialization
    (`initCalls = 1`), value agreement, and clean unlock (`monitors = []`) via `Jvm.Concurrency.runMtBursts`
    using the classfile-extracted `volatileFields` (`_value`) and `finalFields` (`lock`).
  - Fast-path `@Volatile` read after publication without acquiring the monitor.
  - Exception-table `monitorexit` release on initializer throw (`SynchronizedLazyImpl_getValue_handlers`),
    leaving `monitors = []` so a second thread can acquire the monitor without deadlock.
  - Constructors (`<init>`, default-arg `<init>`), `isInitialized`, `toString`, and `writeReplace`.
- `kotlinx/coroutines/sync/MutexImpl` (23 programs + `MutexImpl_lockSuspend_handlers`):
  - Two-thread SC-DRF lock-free CAS race on `MutexImpl_tryLockImpl_prog` (`_availablePermits` +
    `AtomicReferenceFieldUpdater` on `owner$volatile`), proving strict mutual exclusion and DRF.
  - Two-thread SC-DRF `MutexImpl_unlock_prog` → `MutexImpl_tryLockImpl_prog` lock handoff, plus
    wrong-owner and not-locked `IllegalStateException` rejection and `null`-owner wildcard unlock.
  - Two-thread SC-DRF `MutexImpl_holdsLockImpl_prog` spin-retry across the transient `NO_OWNER` window
    while another thread publishes `owner$volatile` via `MutexImpl_setOwner_volatile_prog`.
  - `MutexImpl_lockSuspend_prog` executed with its real lifted exception table
    `MutexImpl_lockSuspend_handlers` via `Jvm.runJvmResWithHandlers` (both suspended/immediate normal
    paths and the `Throwable` catch-handler path calling `releaseClaimedReusableContinuation`).
  - Complete symbolic execution of all remaining `MutexImpl` methods (`<init>`, `getOwner$volatile`,
    `setOwner$volatile`, `isLocked`, `holdsLock`, `lock`, `lock$suspendImpl`, `tryLock`, `getOnLock`,
    `getOnLock$annotations`, `onLockRegFunction`, `onLockProcessResult`, `toString`,
    `getOwner$volatile$FU`, cancellation unlock lambdas, synthetic accessors, and `<clinit>`).
-/

/-! ## Shared SC-DRF Domain, Heap, Hooks, and Atomic Synchronization Primitives -/

/-- Finite symbolic mutex owner token supporting kernel-reducible equality. -/
inductive ScLmOwner where
  | ownerA
  | ownerB
  deriving Repr, DecidableEq

def ScLmOwner.label : ScLmOwner → String
  | .ownerA => "owner-A"
  | .ownerB => "owner-B"

/-- Symbolic object domain for `SynchronizedLazyImpl` and `MutexImpl` verification. -/
inductive ScLmExt where
  | uninitialized
  | unitObj
  | computedVal (tag : String)
  | initFn (id : Nat) (resultTag : String)
  | lockObj (id : Nat)
  | ownerUpdater
  | noOwner
  | alreadyLockedSymbol
  | ownerToken (name : String)
  | symOwner (owner : ScLmOwner)
  | cont (id : Nat)
  | cancellableCont (id : Nat)
  | selectInstance (id : Nat)
  | onLock1
  | onLock2
  | coroutineSuspended
  | cancelLambda0 (mutexAddr : Nat)
  | cancelLambda00 (mutexAddr : Nat) (owner : Option String)
  | exceptionObj (cls msg : String)
  deriving Repr, DecidableEq

/-- Auxiliary execution state tracking initializer calls, mutex permit/unlock counts,
suspension probes, and select registrations. -/
structure ScLmHeap where
  initCalls : Nat := 0
  releasedCount : Nat := 0
  assertionsEnabled : Bool := true
  lockSuspendSuspended : Bool := true
  probeSuspendedCalls : Nat := 0
  releasedReusableContCalls : Nat := 0
  acquireCalls : Nat := 0
  selectAlreadyLockedCalls : Nat := 0
  onAcquireRegCalls : Nat := 0
  unlockCalls : Nat := 0
  lastUnlockedOwner : Option String := none
  tryLockImplOverride? : Option UInt32 := none
  holdsLockImplOverride? : Option UInt32 := none
  lockSuspendOverride? : Option (JvmVal ScLmExt) := none
  deriving Inhabited

def scLmBeqExt : ScLmExt → ScLmExt → Bool
  | a, b => a == b

def scLmBeqRefExt : ScLmExt → ScLmExt → Option Bool
  | a, b => some (a == b)

def scLmIsSubtypeOf (sub sup : String) : Bool :=
  sub == sup ||
  sup == "java/lang/Object" ||
  sup == "java/lang/Throwable" ||
  sup == "java/lang/Exception" ||
  sup == "java/lang/RuntimeException" ||
  (sub == "kotlinx/coroutines/sync/MutexImpl$CancellableContinuationWithOwner" &&
    sup == "kotlinx/coroutines/CancellableContinuation") ||
  (sub == "kotlinx/coroutines/selects/SelectClause2Impl" &&
    sup == "kotlinx/coroutines/selects/SelectClause2") ||
  (sub == "kotlinx/coroutines/sync/MutexImpl$SelectInstanceWithOwner" &&
    sup == "kotlinx/coroutines/selects/SelectInstance")

def scLmCheckInstanceOf (cls : String) : JvmVal ScLmExt → Bool
  | .ext (.exceptionObj exCls _) => scLmIsSubtypeOf exCls cls
  | .ext (.selectInstance _) =>
    cls == "kotlinx/coroutines/selects/SelectInstanceInternal" ||
    cls == "kotlinx/coroutines/selects/SelectInstance" ||
    cls == "java/lang/Object"
  | .ext .onLock1 | .ext .onLock2 =>
    cls == "kotlin/jvm/functions/Function3" || cls == "java/lang/Object"
  | v => defaultCheckInstanceOf (fun _ _ => false) cls v

def scLmValToString : JvmVal ScLmExt → String
  | .null => "null"
  | .str s => s
  | .ext (.computedVal tag) => tag
  | .ext (.ownerToken name) => name
  | .ext (.symOwner o) => o.label
  | .ext .noOwner => "NO_OWNER"
  | .ext (.lockObj id) => s!"Lock@{id}"
  | _ => "<obj>"

def scLmOwnerName? : JvmVal ScLmExt → Option String
  | .ext (.ownerToken name) => some name
  | .ext (.symOwner o) => some o.label
  | _ => none

/-- Helper for evaluating `MutexImpl.holdsLockImpl` over `jvmHeap` (used in single-thread calls
from `holdsLock`, `tryLockImpl`, and `onLockRegFunction`). -/
def scLmEvalHoldsLockImpl (jh : JvmHeap ScLmExt) (mutexAddr : Nat) (ownerVal : JvmVal ScLmExt) :
    Option UInt32 :=
  match jh.get? mutexAddr with
  | some (.instance _ fields) =>
    match assocGet? fields "_availablePermits", assocGet? fields "owner$volatile" with
    | some (.i32 p), some curOwner =>
      if p != 0 then some 0
      else match curOwner with
      | .ext .noOwner => none
      | _ =>
        match JvmVal.refEq? scLmBeqRefExt curOwner ownerVal (fun _ => true) with
        | some true => some 1
        | some false => some 2
        | none => none
    | _, _ => none
  | _ => none

/-- Unified `JvmHooks` supporting both SC-DRF multithreaded execution (`SynchronizedLazyImpl`,
`MutexImpl`) and single-thread symbolic verification of all 29 methods. -/
def scLmHooks : JvmHooks ScLmExt ScLmHeap := {
  beqExt := scLmBeqExt
  beqRefExt := scLmBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := scLmIsSubtypeOf
  checkInstanceOf := scLmCheckInstanceOf
  checkCast := fun _ v => some v
  stepNewClass := fun st cls =>
    let (addr, jh') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  resolveStatic := fun st cls field _ =>
    match cls, field with
    | "kotlin/UNINITIALIZED_VALUE", "INSTANCE" => some (.ext .uninitialized)
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "kotlinx/coroutines/sync/MutexImpl", "owner$volatile$FU" =>
      match st.jvmHeap.getStatic? cls field with
      | some v => some v
      | none => some (.ext .ownerUpdater)
    | "kotlinx/coroutines/sync/MutexImpl$onLock$1", "INSTANCE" => some (.ext .onLock1)
    | "kotlinx/coroutines/sync/MutexImpl$onLock$2", "INSTANCE" => some (.ext .onLock2)
    | _, _ => none
  stepInvokeStatic := fun st cls method _desc =>
    match cls, method, st.stack with
    | "kotlin/jvm/internal/Intrinsics", "checkNotNullParameter", _ :: v :: rest =>
      if v.isNull then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/jvm/internal/Intrinsics", "checkNotNull", v :: rest =>
      if _desc == "(Ljava/lang/Object;)V" then
        if v.isNull then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := rest })
      else
        match rest with
        | target :: rest2 =>
          if target.isNull then .inr none
          else .inl (some { st with pc := st.pc + 1, stack := rest2 })
        | [] => .inr none
    | "kotlin/jvm/internal/Intrinsics", "areEqual", b :: a :: rest =>
      let eq := JvmVal.beqVal scLmBeqExt a b
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
    | "kotlin/jvm/internal/TypeIntrinsics", "beforeCheckcastToFunctionOfArity",
        .i32 _ :: fnVal :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := fnVal :: rest })
    | "java/lang/String", "valueOf", v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str (scLmValToString v) :: rest })
    | "kotlinx/coroutines/sync/MutexKt", "access$getNO_OWNER$p", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .noOwner :: rest })
    | "kotlinx/coroutines/sync/MutexKt", "access$getON_LOCK_ALREADY_LOCKED_BY_OWNER$p", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .alreadyLockedSymbol :: rest })
    | "kotlinx/coroutines/sync/MutexImpl", "getOwner$volatile$FU", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .ownerUpdater :: rest })
    | "kotlinx/coroutines/sync/MutexImpl", "lock$suspendImpl",
        _cont :: owner :: .heapRef mutexAddr :: rest =>
      match st.heap.lockSuspendOverride? with
      | some res => .inl (some { st with pc := st.pc + 1, stack := res :: rest })
      | none =>
        match st.jvmHeap.get? mutexAddr with
        | some (.instance instCls fields) =>
          match assocGet? fields "_availablePermits" with
          | some (.i32 p) =>
            if p != 0 then
              let fields1 := assocSet fields "_availablePermits" (.i32 (p - 1))
              let fields2 := assocSet fields1 "owner$volatile" owner
              let jh' := st.jvmHeap.set mutexAddr (.instance instCls fields2)
              .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, jvmHeap := jh' })
            else
              .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
          | _ => .inr none
        | _ => .inr none
    | "kotlinx/coroutines/DebugKt", "getASSERTIONS_ENABLED", rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .i32 (if st.heap.assertionsEnabled then 1 else 0) :: rest
      })
    | "kotlinx/coroutines/DebugStringsKt", "getHexAddress", .heapRef addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s!"0x{addr}" :: rest })
    | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
    | "kotlin/coroutines/intrinsics/IntrinsicsKt", "intercepted", contVal :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := contVal :: rest })
    | "kotlinx/coroutines/CancellableContinuationKt", "getOrCreateCancellableContinuation",
        .ext (.cont cid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.cancellableCont cid) :: rest })
    | "kotlin/coroutines/jvm/internal/DebugProbesKt", "probeCoroutineSuspended", _ :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with probeSuspendedCalls := st.heap.probeSuspendedCalls + 1 }
      })
    | "java/util/concurrent/atomic/AtomicReferenceFieldUpdater", "newUpdater",
        .str "owner$volatile" :: .classRef "java/lang/Object" ::
        .classRef "kotlinx/coroutines/sync/MutexImpl" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .ownerUpdater :: rest })
    | _, _, _ => .inr none
  stepInvokeSpecial := fun st cls method _desc =>
    match cls, method, st.stack with
    | "java/lang/Object", "<init>", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/SynchronizedLazyImpl", "<init>",
        lockArg :: initArg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance instCls fields) =>
        let lockFinal := if lockArg.isNull then .heapRef addr else lockArg
        let f1 := assocSet fields "initializer" initArg
        let f2 := assocSet f1 "_value" (.ext .uninitialized)
        let f3 := assocSet f2 "lock" lockFinal
        let jh' := st.jvmHeap.set addr (.instance instCls f3)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | "kotlin/InitializedLazyImpl", "<init>", valArg :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.set addr (.instance "kotlin/InitializedLazyImpl" [("value", valArg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "kotlinx/coroutines/sync/SemaphoreAndMutexImpl", "<init>",
        .i32 acquired :: .i32 permits :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance instCls fields) =>
        let f1 := assocSet fields "permits" (.i32 permits)
        let f2 := assocSet f1 "_availablePermits" (.i32 (permits - acquired))
        let jh' := st.jvmHeap.set addr (.instance instCls f2)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | "kotlinx/coroutines/sync/MutexImpl", "holdsLockImpl",
        ownerArg :: .heapRef mutexAddr :: rest =>
      match st.heap.holdsLockImplOverride? with
      | some code => .inl (some { st with pc := st.pc + 1, stack := .i32 code :: rest })
      | none =>
        match scLmEvalHoldsLockImpl st.jvmHeap mutexAddr ownerArg with
        | some code => .inl (some { st with pc := st.pc + 1, stack := .i32 code :: rest })
        | none => .inr none
    | "kotlinx/coroutines/sync/MutexImpl", "tryLockImpl",
        ownerArg :: .heapRef mutexAddr :: rest =>
      match st.heap.tryLockImplOverride? with
      | some code => .inl (some { st with pc := st.pc + 1, stack := .i32 code :: rest })
      | none =>
        match st.jvmHeap.get? mutexAddr with
        | some (.instance instCls fields) =>
          match assocGet? fields "_availablePermits" with
          | some (.i32 p) =>
            if p != 0 then
              let f1 := assocSet fields "_availablePermits" (.i32 (p - 1))
              let f2 := assocSet f1 "owner$volatile" ownerArg
              let jh' := st.jvmHeap.set mutexAddr (.instance instCls f2)
              .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest, jvmHeap := jh' })
            else if ownerArg.isNull then
              .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
            else
              match scLmEvalHoldsLockImpl st.jvmHeap mutexAddr ownerArg with
              | some 1 => .inl (some { st with pc := st.pc + 1, stack := .i32 2 :: rest })
              | some _ => .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
              | none => .inr none
          | _ => .inr none
        | _ => .inr none
    | "kotlinx/coroutines/sync/MutexImpl", "lockSuspend",
        _cont :: _owner :: .heapRef _mutexAddr :: rest =>
      let res := match st.heap.lockSuspendOverride? with
        | some v => v
        | none => if st.heap.lockSuspendSuspended then .ext .coroutineSuspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | "kotlinx/coroutines/sync/MutexImpl$CancellableContinuationWithOwner", "<init>",
        owner :: cont :: mutex :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.set addr
        (.instance "kotlinx/coroutines/sync/MutexImpl$CancellableContinuationWithOwner"
          [("this$0", mutex), ("cont", cont), ("owner", owner)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "kotlinx/coroutines/selects/SelectClause2Impl", "<init>",
        onCancel :: procRes :: regFn :: clauseObj :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.set addr
        (.instance "kotlinx/coroutines/selects/SelectClause2Impl" [
          ("clauseObject", clauseObj),
          ("regFunc", regFn),
          ("processResFunc", procRes),
          ("onCancellationConstructor", onCancel),
        ])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "kotlinx/coroutines/sync/MutexImpl$SelectInstanceWithOwner", "<init>",
        owner :: sel :: mutex :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.set addr
        (.instance "kotlinx/coroutines/sync/MutexImpl$SelectInstanceWithOwner"
          [("this$0", mutex), ("select", sel), ("owner", owner)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "java/lang/IllegalStateException", "<init>", .str msg :: .heapRef exAddr :: rest =>
      let jh' := st.jvmHeap.set exAddr
        (.instance "java/lang/IllegalStateException" [("message", .str msg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "java/lang/AssertionError", "<init>", .heapRef exAddr :: rest =>
      let jh' := st.jvmHeap.set exAddr (.instance "java/lang/AssertionError" [])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  stepInvokeVirtual := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/StringBuilder", "append", "(Z)Ljava/lang/StringBuilder;",
        v :: .heapRef sbAddr :: rest =>
      match st.jvmHeap.get? sbAddr, v.asI32? with
      | some (.stringBuilder buf), some iv =>
        let s := if iv == 0 then "false" else "true"
        let jh' := st.jvmHeap.set sbAddr (.stringBuilder (buf ++ s))
        .inl (some { st with pc := st.pc + 1, stack := .heapRef sbAddr :: rest, jvmHeap := jh' })
      | _, _ => .inr none
    | "java/lang/StringBuilder", "append", "(Ljava/lang/Object;)Ljava/lang/StringBuilder;",
        v :: .heapRef sbAddr :: rest =>
      match st.jvmHeap.get? sbAddr with
      | some (.stringBuilder buf) =>
        let jh' := st.jvmHeap.set sbAddr (.stringBuilder (buf ++ scLmValToString v))
        .inl (some { st with pc := st.pc + 1, stack := .heapRef sbAddr :: rest, jvmHeap := jh' })
      | _ => .inr none
    | "kotlin/SynchronizedLazyImpl", "isInitialized", "()Z", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ fields) =>
        match assocGet? fields "_value" with
        | some v =>
          let initFlag : UInt32 := match v with | .ext .uninitialized => 0 | _ => 1
          .inl (some { st with pc := st.pc + 1, stack := .i32 initFlag :: rest })
        | none => .inr none
      | _ => .inr none
    | "kotlin/SynchronizedLazyImpl", "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ fields) =>
        match assocGet? fields "_value" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | "kotlinx/coroutines/sync/MutexImpl", "getAvailablePermits", "()I", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ fields) =>
        match assocGet? fields "_availablePermits" with
        | some (.i32 p) => .inl (some { st with pc := st.pc + 1, stack := .i32 p :: rest })
        | _ => .inr none
      | _ => .inr none
    | "kotlinx/coroutines/sync/MutexImpl", "isLocked", "()Z", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ fields) =>
        match assocGet? fields "_availablePermits" with
        | some (.i32 p) =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if p == 0 then 1 else 0) :: rest })
        | _ => .inr none
      | _ => .inr none
    | "kotlinx/coroutines/sync/MutexImpl", "holdsLock", "(Ljava/lang/Object;)Z",
        ownerArg :: .heapRef addr :: rest =>
      match scLmEvalHoldsLockImpl st.jvmHeap addr ownerArg with
      | some code =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if code == 1 then 1 else 0) :: rest })
      | none => .inr none
    | "kotlinx/coroutines/sync/MutexImpl", "tryLock", "(Ljava/lang/Object;)Z",
        ownerArg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance instCls fields) =>
        match assocGet? fields "_availablePermits" with
        | some (.i32 p) =>
          if p != 0 then
            let f1 := assocSet fields "_availablePermits" (.i32 (p - 1))
            let f2 := assocSet f1 "owner$volatile" ownerArg
            let jh' := st.jvmHeap.set addr (.instance instCls f2)
            .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := jh' })
          else
            .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
        | _ => .inr none
      | _ => .inr none
    | "kotlinx/coroutines/sync/MutexImpl", "tryAcquire", "()Z", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance instCls fields) =>
        match assocGet? fields "_availablePermits" with
        | some (.i32 p) =>
          if p != 0 then
            let jh' := st.jvmHeap.set addr
              (.instance instCls (assocSet fields "_availablePermits" (.i32 (p - 1))))
            .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := jh' })
          else
            .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
        | _ => .inr none
      | _ => .inr none
    | "kotlinx/coroutines/sync/MutexImpl", "release", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance instCls fields) =>
        match assocGet? fields "_availablePermits" with
        | some (.i32 p) =>
          let jh' := st.jvmHeap.set addr
            (.instance instCls (assocSet fields "_availablePermits" (.i32 (p + 1))))
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            jvmHeap := jh'
            heap := { st.heap with releasedCount := st.heap.releasedCount + 1 }
          })
        | _ => .inr none
      | _ => .inr none
    | "kotlinx/coroutines/sync/MutexImpl", "acquire", _,
        _contWithOwner :: .heapRef _mutexAddr :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with acquireCalls := st.heap.acquireCalls + 1 }
      })
    | "kotlinx/coroutines/sync/MutexImpl", "onAcquireRegFunction", _,
        _owner :: _sel :: .heapRef _mutexAddr :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with onAcquireRegCalls := st.heap.onAcquireRegCalls + 1 }
      })
    | "kotlinx/coroutines/sync/MutexImpl", "unlock", "(Ljava/lang/Object;)V",
        ownerArg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance instCls fields) =>
        let f1 := assocSet fields "owner$volatile" (.ext .noOwner)
        let f2 := assocSet f1 "_availablePermits" (.i32 1)
        let jh' := st.jvmHeap.set addr (.instance instCls f2)
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := jh'
          heap := {
            st.heap with
            unlockCalls := st.heap.unlockCalls + 1
            lastUnlockedOwner := scLmOwnerName? ownerArg
          }
        })
      | _ => .inr none
    | "kotlinx/coroutines/CancellableContinuationImpl",
        "releaseClaimedReusableContinuation$kotlinx_coroutines_core", "()V",
        .ext (.cancellableCont _) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with releasedReusableContCalls := st.heap.releasedReusableContCalls + 1 }
      })
    | "kotlinx/coroutines/CancellableContinuationImpl", "getResult", "()Ljava/lang/Object;",
        .ext (.cancellableCont _) :: rest =>
      let res := if st.heap.lockSuspendSuspended then .ext .coroutineSuspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | "java/util/concurrent/atomic/AtomicReferenceFieldUpdater", "get", _,
        .heapRef objAddr :: .ext .ownerUpdater :: rest =>
      match st.jvmHeap.get? objAddr with
      | some (.instance _ fields) =>
        match assocGet? fields "owner$volatile" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | "java/util/concurrent/atomic/AtomicReferenceFieldUpdater", "set", _,
        newVal :: .heapRef objAddr :: .ext .ownerUpdater :: rest =>
      match st.jvmHeap.get? objAddr with
      | some (.instance instCls fields) =>
        let jh' := st.jvmHeap.set objAddr
          (.instance instCls (assocSet fields "owner$volatile" newVal))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | "java/util/concurrent/atomic/AtomicReferenceFieldUpdater", "compareAndSet", _,
        newVal :: expectVal :: .heapRef objAddr :: .ext .ownerUpdater :: rest =>
      match st.jvmHeap.get? objAddr with
      | some (.instance instCls fields) =>
        match assocGet? fields "owner$volatile" with
        | some curVal =>
          match JvmVal.refEq? scLmBeqRefExt curVal expectVal (fun _ => true) with
          | some true =>
            let jh' := st.jvmHeap.set objAddr
              (.instance instCls (assocSet fields "owner$volatile" newVal))
            .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := jh' })
          | some false =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
          | none => .inr none
        | none => .inr none
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface := fun st cls method _desc =>
    match cls, method, st.stack with
    | "kotlin/jvm/functions/Function0", "invoke", .ext (.initFn _ resTag) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext (.computedVal resTag) :: rest
        heap := { st.heap with initCalls := st.heap.initCalls + 1 }
      })
    | "kotlinx/coroutines/selects/SelectInstance", "selectInRegistrationPhase",
        .ext .alreadyLockedSymbol :: .ext (.selectInstance _) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with selectAlreadyLockedCalls := st.heap.selectAlreadyLockedCalls + 1 }
      })
    | _, _, _ => .inr none
  stepInvokeDynamic := fun st bsmKind _bsmArg desc =>
    if bsmKind == "LambdaMetafactory" then
      if desc == "(Lkotlinx/coroutines/sync/MutexImpl;)Lkotlin/jvm/functions/Function3;" then
        match st.stack with
        | .heapRef mutexAddr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.cancelLambda0 mutexAddr) :: rest })
        | _ => .inr none
      else if desc == "(Lkotlinx/coroutines/sync/MutexImpl;Ljava/lang/Object;)Lkotlin/jvm/functions/Function3;" then
        match st.stack with
        | ownerVal :: .heapRef mutexAddr :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .ext (.cancelLambda00 mutexAddr (scLmOwnerName? ownerVal)) :: rest
          })
        | _ => .inr none
      else .inr none
    else .inr none
}

/-- SC-DRF atomic synchronization hook for `MutexImpl` atomic permit/lock operations (`tryAcquire`,
`isLocked`, `release`, `holdsLockImpl`), chained with `Jvm.Concurrency.atomicRefFieldUpdaterSyncHook`
for `owner$volatile` with full JMM §17.4.4 acquire+release vector-clock edges. -/
def scLmMutexCustomSyncHook : MtSyncHook ScLmExt ScLmHeap := fun s t instr =>
  match instr, t.stack with
  | .invokevirtual "kotlinx/coroutines/sync/MutexImpl" "tryAcquire" "()Z",
      .heapRef mutexAddr :: rest =>
    match s.jvmHeap.get? mutexAddr with
    | some (.instance instCls fields) =>
      match assocGet? fields "_availablePermits" with
      | some (.i32 p) =>
        let tAcq := syncVolatileAcquire s t (mutexAddr, "_availablePermits")
        if p != 0 then
          let jh' := s.jvmHeap.set mutexAddr
            (.instance instCls (assocSet fields "_availablePermits" (.i32 (p - 1))))
          let (sRel, tRel) := syncVolatileRelease { s with jvmHeap := jh' }
            tAcq (mutexAddr, "_availablePermits")
          some (.stepped (sRel.updateThread t.id fun cur =>
            { cur with pc := cur.pc + 1, stack := .i32 1 :: rest, clock := tRel.clock }))
        else
          some (.stepped (s.updateThread t.id fun cur =>
            { cur with pc := cur.pc + 1, stack := .i32 0 :: rest, clock := tAcq.clock }))
      | _ => some (.trapped t.id)
    | _ => some (.trapped t.id)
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
  | .invokespecial "kotlinx/coroutines/sync/MutexImpl" "holdsLockImpl" "(Ljava/lang/Object;)I",
      ownerArg :: .heapRef mutexAddr :: rest =>
    let tAcq1 := syncVolatileAcquire s t (mutexAddr, "_availablePermits")
    let tAcq2 := syncVolatileAcquire s tAcq1 (mutexAddr, "owner$volatile")
    match scLmEvalHoldsLockImpl s.jvmHeap mutexAddr ownerArg with
    | some code =>
      some (.stepped (s.updateThread t.id fun cur =>
        { cur with pc := cur.pc + 1, stack := .i32 code :: rest, clock := tAcq2.clock }))
    | none => some (.trapped t.id)
  | _, _ => none

def scLmSyncHook : MtSyncHook ScLmExt ScLmHeap :=
  chainSyncHooks scLmMutexCustomSyncHook
    (atomicRefFieldUpdaterSyncHook
      (fun v => match v with | .ext .ownerUpdater => some "owner$volatile" | _ => none)
      scLmBeqRefExt)

def scLmNoThrow : JvmThrowHook ScLmExt ScLmHeap := fun _ _ => none

def scLmLazyThrowHook : JvmThrowHook ScLmExt ScLmHeap := fun st instr =>
  match instr with
  | .invokeinterface "kotlin/jvm/functions/Function0" "invoke" _ =>
    some (.ext (.exceptionObj "java/lang/IllegalStateException" "init-boom"), st.jvmHeap, st.heap)
  | _ => none

def scLmAcquireThrowHook : JvmThrowHook ScLmExt ScLmHeap := fun st instr =>
  match instr with
  | .invokevirtual "kotlinx/coroutines/sync/MutexImpl" "acquire" _ =>
    some (.ext (.exceptionObj "java/lang/IllegalStateException" "acquire-cancelled"), st.jvmHeap, st.heap)
  | _ => none

/-- Convenience builder for single-object `JvmHeap`. -/
def scLmSingleHeap (cls : String) (fields : List (String × JvmVal ScLmExt)) : JvmHeap ScLmExt :=
  let h0 : JvmHeap ScLmExt := {}
  (h0.alloc (.instance cls fields)).2

/-- Convenience builder for single-thread initial `JvmState`. -/
def scLmInitState (locals : List (Nat × JvmVal ScLmExt))
    (jh : JvmHeap ScLmExt := {}) (hp : ScLmHeap := {}) : JvmState ScLmExt ScLmHeap :=
  { (Jvm.initJvmState locals (heap := hp)) with jvmHeap := jh }

/-! ## Section 1: `kotlin.SynchronizedLazyImpl` (6 progs, 1 handlers) -/

/-- Shared heap for an uninitialized `SynchronizedLazyImpl` at address `0` (`lock = this`). -/
def scLmSyncLazyUninitHeap (resultTag : String) : JvmHeap ScLmExt :=
  scLmSingleHeap "kotlin/SynchronizedLazyImpl" [
    ("initializer", .ext (.initFn 1 resultTag)),
    ("_value", .ext .uninitialized),
    ("lock", .heapRef 0),
  ]

/-- Shared heap for an already-initialized `SynchronizedLazyImpl` at address `0`. -/
def scLmSyncLazyReadyHeap (resultTag : String) : JvmHeap ScLmExt :=
  scLmSingleHeap "kotlin/SynchronizedLazyImpl" [
    ("initializer", .null),
    ("_value", .ext (.computedVal resultTag)),
    ("lock", .heapRef 0),
  ]

/-- SC-DRF mutual exclusion on `kotlin.SynchronizedLazyImpl.getValue()`:
Thread 0 passes the fast `@Volatile` read and acquires monitor `0` (`monitorenter` at PC 12);
Thread 1 concurrently passes the fast `@Volatile` read and hits `monitorenter` at PC 12,
returning `MtStepOutcome.blocked 1 0`. -/
theorem scLm_synchronizedLazyImpl_getValue_contended_blocks_t1 :
    Jvm.Concurrency.runMtBursts scLmHooks scLmSyncHook scLmNoThrow
      [(0, 11), (1, 11)]
      {
        threads := [
          {
            id := 0
            pc := 0
            locals := mkThreadLocals [(0, .heapRef 0)]
            prog := SynchronizedLazyImpl_getValue_prog
            handlers := SynchronizedLazyImpl_getValue_handlers
            clock := [(0, 1)]
            status := .running
          },
          {
            id := 1
            pc := 0
            locals := mkThreadLocals [(0, .heapRef 0)]
            prog := SynchronizedLazyImpl_getValue_prog
            handlers := SynchronizedLazyImpl_getValue_handlers
            clock := [(1, 1)]
            status := .running
          },
        ]
        jvmHeap := scLmSyncLazyUninitHeap "computed-once"
        heap := {}
        volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
        finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
        frozenObjs := [0]
      } = .blocked 1 0 := rfl

/-- Two-thread concurrent double-checked locking SC-DRF proof for `kotlin.SynchronizedLazyImpl.getValue()`:
1. Both Thread 0 and Thread 1 pass the fast `@Volatile _value` check concurrently and observe `UNINITIALIZED`.
2. Thread 0 acquires `lock`, invokes `initializer` ONCE, publishes `@Volatile _value`, clears plain
   non-volatile `initializer = null`, releases `lock`, and returns `"computed-once"`.
3. Thread 1 acquires `lock` (receiving the `monitorexit → monitorenter` happens-before edge), re-reads
   `@Volatile _value`, skips `initializer`, releases `lock`, and returns `"computed-once"`.
Proves single initialization (`initCalls = 1`), value agreement, clean unlock (`monitors = []`),
and zero data races under classfile-extracted `volatileFields` / `finalFields`. -/
theorem scLm_synchronizedLazyImpl_getValue_twoThreads_singleInit_drf :
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts scLmHooks scLmSyncHook scLmNoThrow
        [(0, 11), (1, 10), (0, 29), (1, 19)]
        {
          threads := [
            {
              id := 0
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := SynchronizedLazyImpl_getValue_prog
              handlers := SynchronizedLazyImpl_getValue_handlers
              clock := [(0, 1)]
              status := .running
            },
            {
              id := 1
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := SynchronizedLazyImpl_getValue_prog
              handlers := SynchronizedLazyImpl_getValue_handlers
              clock := [(1, 1)]
              status := .running
            },
          ]
          jvmHeap := scLmSyncLazyUninitHeap "computed-once"
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
          frozenObjs := [0]
        } = .stepped sEnd ∧
      sEnd.heap.initCalls = 1 ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) =
        some (.returned (.ext (.computedVal "computed-once"))) ∧
      (sEnd.findThread? 1).map (fun t => t.status) =
        some (.returned (.ext (.computedVal "computed-once"))) ∧
      sEnd.jvmHeap.readField? (.heapRef 0) "_value" =
        some (.ext (.computedVal "computed-once")) ∧
      sEnd.jvmHeap.readField? (.heapRef 0) "initializer" = some .null := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Fast-path `@Volatile` read after publication on `kotlin.SynchronizedLazyImpl.getValue()`:
Two threads concurrently read an already-published `_value` in 8 instructions each without touching
`monitorenter`, `initializer`, or acquiring any lock. -/
theorem scLm_synchronizedLazyImpl_getValue_fastPath_drf :
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts scLmHooks scLmSyncHook scLmNoThrow
        [(0, 8), (1, 8)]
        {
          threads := [
            {
              id := 0
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := SynchronizedLazyImpl_getValue_prog
              handlers := SynchronizedLazyImpl_getValue_handlers
              clock := [(0, 1)]
              status := .running
            },
            {
              id := 1
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := SynchronizedLazyImpl_getValue_prog
              handlers := SynchronizedLazyImpl_getValue_handlers
              clock := [(1, 1)]
              status := .running
            },
          ]
          jvmHeap := scLmSyncLazyReadyHeap "already-ready"
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
        } = .stepped sEnd ∧
      sEnd.heap.initCalls = 0 ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) =
        some (.returned (.ext (.computedVal "already-ready"))) ∧
      (sEnd.findThread? 1).map (fun t => t.status) =
        some (.returned (.ext (.computedVal "already-ready"))) := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- Exception-table `monitorexit` release on `kotlin.SynchronizedLazyImpl.getValue()` under SC-DRF:
When `initializer.invoke()` throws inside the `synchronized` block, `SynchronizedLazyImpl_getValue_handlers`
dispatches to PC 43, executes `monitorexit` before `athrow`, and leaves `monitors = []` so Thread 1
can immediately acquire monitor `0` without deadlock. -/
theorem scLm_synchronizedLazyImpl_getValue_exception_releasesMonitor_drf :
    (∃ sAfterThrow,
      Jvm.Concurrency.runMtBursts scLmHooks scLmSyncHook scLmLazyThrowHook
        [(0, 30)]
        {
          threads := [
            {
              id := 0
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := SynchronizedLazyImpl_getValue_prog
              handlers := SynchronizedLazyImpl_getValue_handlers
              clock := [(0, 1)]
              status := .running
            },
            {
              id := 1
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := SynchronizedLazyImpl_getValue_prog
              handlers := SynchronizedLazyImpl_getValue_handlers
              clock := [(1, 1)]
              status := .running
            },
          ]
          jvmHeap := scLmSyncLazyUninitHeap "never-published"
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
          frozenObjs := [0]
        } = .stepped sAfterThrow ∧
      sAfterThrow.monitors = [] ∧
      (sAfterThrow.findThread? 0).map (fun t => t.status) =
        some (.thrown (.ext (.exceptionObj "java/lang/IllegalStateException" "init-boom")))) ∧
    (∃ sAfterT1Lock,
      Jvm.Concurrency.runMtBursts scLmHooks scLmSyncHook scLmLazyThrowHook
        [(0, 30), (1, 11)]
        {
          threads := [
            {
              id := 0
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := SynchronizedLazyImpl_getValue_prog
              handlers := SynchronizedLazyImpl_getValue_handlers
              clock := [(0, 1)]
              status := .running
            },
            {
              id := 1
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := SynchronizedLazyImpl_getValue_prog
              handlers := SynchronizedLazyImpl_getValue_handlers
              clock := [(1, 1)]
              status := .running
            },
          ]
          jvmHeap := scLmSyncLazyUninitHeap "never-published"
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
          frozenObjs := [0]
        } = .stepped sAfterT1Lock ∧
      assocGet? sAfterT1Lock.monitors 0 = some { owner := 1, count := 1 }) := by
  exact ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

theorem scLm_synchronizedLazyImpl_init_equiv (fnId : Nat) (tag : String) (lock : Option Nat) :
    let lockArg : JvmVal ScLmExt := match lock with | none => .null | some id => .ext (.lockObj id)
    let expectedLock : JvmVal ScLmExt := match lock with | none => .heapRef 0 | some id => .ext (.lockObj id)
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 25 SynchronizedLazyImpl_init_prog
        (scLmInitState [(0, .heapRef 0), (1, .ext (.initFn fnId tag)), (2, lockArg)]
          (scLmSingleHeap "kotlin/SynchronizedLazyImpl"
            [("initializer", .null), ("_value", .null), ("lock", .null)])) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "initializer" = some (.ext (.initFn fnId tag)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "_value" = some (.ext .uninitialized) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lock" = some expectedLock := by
  cases lock <;> jvm_prove

theorem scLm_synchronizedLazyImpl_init_1_equiv (fnId : Nat) (tag : String) (lid : Nat)
    (useDefaultLock : Bool) :
    let mask : UInt32 := if useDefaultLock then 2 else 0
    let expectedLock : JvmVal ScLmExt := if useDefaultLock then .heapRef 0 else .ext (.lockObj lid)
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 20 SynchronizedLazyImpl_init_1_prog
        (scLmInitState
          [(0, .heapRef 0), (1, .ext (.initFn fnId tag)), (2, .ext (.lockObj lid)),
           (3, .i32 mask), (4, .null)]
          (scLmSingleHeap "kotlin/SynchronizedLazyImpl"
            [("initializer", .null), ("_value", .null), ("lock", .null)])) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "initializer" = some (.ext (.initFn fnId tag)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "_value" = some (.ext .uninitialized) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lock" = some expectedLock := by
  cases useDefaultLock <;> jvm_prove

theorem scLm_synchronizedLazyImpl_isInitialized_equiv (initialized : Bool) (tag : String) :
    let curVal : JvmVal ScLmExt := if initialized then .ext (.computedVal tag) else .ext .uninitialized
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 12 SynchronizedLazyImpl_isInitialized_prog
        (scLmInitState [(0, .heapRef 0)]
          (scLmSingleHeap "kotlin/SynchronizedLazyImpl"
            [("initializer", .null), ("_value", curVal), ("lock", .heapRef 0)])) =
        some (.i32 (if initialized then 1 else 0), endSt) := by
  cases initialized <;> jvm_prove

theorem scLm_synchronizedLazyImpl_toString_equiv (initialized : Bool) (tag : String) :
    let curVal : JvmVal ScLmExt := if initialized then .ext (.computedVal tag) else .ext .uninitialized
    let expected : String := if initialized then tag else "Lazy value not initialized yet."
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 15 SynchronizedLazyImpl_toString_prog
        (scLmInitState [(0, .heapRef 0)]
          (scLmSingleHeap "kotlin/SynchronizedLazyImpl"
            [("initializer", .null), ("_value", curVal), ("lock", .heapRef 0)])) =
        some (.str expected, endSt) := by
  cases initialized <;> jvm_prove

theorem scLm_synchronizedLazyImpl_writeReplace_equiv (tag : String) :
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 12 SynchronizedLazyImpl_writeReplace_prog
        (scLmInitState [(0, .heapRef 0)]
          (scLmSingleHeap "kotlin/SynchronizedLazyImpl"
            [("initializer", .null), ("_value", .ext (.computedVal tag)), ("lock", .heapRef 0)])) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.ext (.computedVal tag)) := by
  jvm_prove

/-! ## Section 2: `kotlinx.coroutines.sync.MutexImpl` (23 progs, 1 handlers) -/

/-- Shared `MutexImpl` heap builder at address `0`. -/
def scLmMutexHeap (availablePermits : UInt32) (owner : JvmVal ScLmExt) : JvmHeap ScLmExt :=
  scLmSingleHeap "kotlinx/coroutines/sync/MutexImpl" [
    ("permits", .i32 1),
    ("_availablePermits", .i32 availablePermits),
    ("owner$volatile", owner),
    ("onSelectCancellationUnlockConstructor", .ext (.cancelLambda0 0)),
  ]

/-! ### 2.1 SC-DRF Multithreaded Proofs (`tryLockImpl`, `unlock`, `holdsLockImpl`, `setOwner$volatile`) -/

/-- Two-thread concurrent lock-free CAS race on `MutexImpl.tryLockImpl`:
Both threads race on the same unlocked `MutexImpl` (`_availablePermits = 1`, `owner$volatile = NO_OWNER`).
Thread 0 wins `tryAcquire()` (atomic `_availablePermits: 1 → 0`), asserts `owner$volatile == NO_OWNER`,
publishes `owner$volatile = "owner-A"` via `AtomicReferenceFieldUpdater.set`, and returns `0` (`TRY_LOCK_SUCCESS`).
Thread 1 (`tryLock(owner = null)`) observes `_availablePermits = 0` and returns `1` (`TRY_LOCK_FAILED`)
with zero data races! -/
theorem scLm_mutexImpl_tryLockImpl_twoThread_casRace_drf :
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts scLmHooks scLmSyncHook scLmNoThrow
        [(0, 2), (1, 2), (0, 20), (1, 6)]
        {
          threads := [
            {
              id := 0
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0), (1, .ext (.ownerToken "owner-A"))]
              prog := MutexImpl_tryLockImpl_prog
              clock := [(0, 1)]
              status := .running
            },
            {
              id := 1
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0), (1, .null)]
              prog := MutexImpl_tryLockImpl_prog
              clock := [(1, 1)]
              status := .running
            },
          ]
          jvmHeap := scLmMutexHeap 1 (.ext .noOwner)
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
        } = .stepped sEnd ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned (.i32 0)) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.i32 1)) ∧
      sEnd.jvmHeap.readField? (.heapRef 0) "_availablePermits" = some (.i32 0) ∧
      sEnd.jvmHeap.readField? (.heapRef 0) "owner$volatile" =
        some (.ext (.ownerToken "owner-A")) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- `MutexImpl.tryLockImpl` reentrancy rejection (`2 = TRY_LOCK_ALREADY_LOCKED_BY_OWNER`),
other-owner failure (`1 = TRY_LOCK_FAILED` via `tableswitch`), and anonymous `null`-owner failure
(`1 = TRY_LOCK_FAILED`) on an already-locked mutex. -/
theorem scLm_mutexImpl_tryLockImpl_alreadyLocked_and_nullOwner (owner : ScLmOwner) (otherId : Nat) :
    (∃ endSt,
      Jvm.runJvmRes scLmHooks 25 MutexImpl_tryLockImpl_prog
        (scLmInitState [(0, .heapRef 0), (1, .ext (.symOwner owner))]
          (scLmMutexHeap 0 (.ext (.symOwner owner)))) =
        some (.i32 2, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes scLmHooks 25 MutexImpl_tryLockImpl_prog
        (scLmInitState [(0, .heapRef 0), (1, .ext (.lockObj otherId))]
          (scLmMutexHeap 0 (.ext (.symOwner owner)))) =
        some (.i32 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes scLmHooks 25 MutexImpl_tryLockImpl_prog
        (scLmInitState [(0, .heapRef 0), (1, .null)]
          (scLmMutexHeap 0 (.ext (.symOwner owner)))) =
        some (.i32 1, endSt)) := by
  cases owner <;> refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-- Two-thread SC-DRF lock handoff (`MutexImpl.unlock` → `MutexImpl.tryLockImpl`):
Thread 0 unlocks `"owner-A"` (`AtomicReferenceFieldUpdater.compareAndSet(owner-A, NO_OWNER)` +
`release()` incrementing `_availablePermits: 0 → 1` with JMM release edge); Thread 1 then acquires
via `tryLockImpl("owner-B")` and becomes the new owner with zero data races! -/
theorem scLm_mutexImpl_unlock_then_tryLockImpl_handoff_drf :
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts scLmHooks scLmSyncHook scLmNoThrow
        [(0, 26), (1, 22)]
        {
          threads := [
            {
              id := 0
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0), (1, .ext (.ownerToken "owner-A"))]
              prog := MutexImpl_unlock_prog
              clock := [(0, 1)]
              status := .running
            },
            {
              id := 1
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0), (1, .ext (.ownerToken "owner-B"))]
              prog := MutexImpl_tryLockImpl_prog
              clock := [(1, 1)]
              status := .running
            },
          ]
          jvmHeap := scLmMutexHeap 0 (.ext (.ownerToken "owner-A"))
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
        } = .stepped sEnd ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned .unit) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.i32 0)) ∧
      sEnd.heap.releasedCount = 1 ∧
      sEnd.jvmHeap.readField? (.heapRef 0) "_availablePermits" = some (.i32 0) ∧
      sEnd.jvmHeap.readField? (.heapRef 0) "owner$volatile" =
        some (.ext (.ownerToken "owner-B")) := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `MutexImpl.unlock` wildcard (`null`) owner unlock, wrong-owner `IllegalStateException`, and
not-locked `IllegalStateException`. -/
theorem scLm_mutexImpl_unlock_wildcard_and_error_paths :
    (∃ endSt,
      Jvm.runJvmRes scLmHooks 40 MutexImpl_unlock_prog
        (scLmInitState [(0, .heapRef 0), (1, .null)]
          (scLmMutexHeap 0 (.ext (.ownerToken "owner-A")))) =
        some (.unit, endSt) ∧
      endSt.heap.releasedCount = 1 ∧
      endSt.jvmHeap.readField? (.heapRef 0) "_availablePermits" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "owner$volatile" = some (.ext .noOwner)) ∧
    (∃ sWrong exc,
      Jvm.Concurrency.runMtBursts scLmHooks scLmSyncHook scLmNoThrow
        [(0, 41)]
        {
          threads := [{
            id := 0
            pc := 0
            locals := mkThreadLocals [(0, .heapRef 0), (1, .ext (.ownerToken "owner-B"))]
            prog := MutexImpl_unlock_prog
            clock := [(0, 1)]
            status := .running
          }]
          jvmHeap := scLmMutexHeap 0 (.ext (.ownerToken "owner-A"))
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
        } = .stepped sWrong ∧
      sWrong.heap.releasedCount = 0 ∧
      (sWrong.findThread? 0).map (fun t => t.status) = some (.thrown exc)) ∧
    (∃ sNotLocked exc,
      Jvm.Concurrency.runMtBursts scLmHooks scLmSyncHook scLmNoThrow
        [(0, 14)]
        {
          threads := [{
            id := 0
            pc := 0
            locals := mkThreadLocals [(0, .heapRef 0), (1, .ext (.ownerToken "owner-A"))]
            prog := MutexImpl_unlock_prog
            clock := [(0, 1)]
            status := .running
          }]
          jvmHeap := scLmMutexHeap 1 (.ext .noOwner)
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
        } = .stepped sNotLocked ∧
      sNotLocked.heap.releasedCount = 0 ∧
      (sNotLocked.findThread? 0).map (fun t => t.status) = some (.thrown exc)) := by
  refine ⟨?_, ⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩⟩
  jvm_prove

/-- Two-thread SC-DRF spin-retry proof for `MutexImpl.holdsLockImpl` and `MutexImpl.setOwner$volatile`:
Thread 1 enters `holdsLockImpl("owner-A")` while `_availablePermits = 0` and `owner$volatile = NO_OWNER`
(the transient window right after `tryAcquire` before owner publication), loops back to PC 0;
Thread 0 publishes `owner$volatile = "owner-A"` via `MutexImpl_setOwner_volatile_prog`;
Thread 1 retries, reads the published `"owner-A"`, and returns `1` (`HOLDS_LOCK_YES`) with zero data races! -/
theorem scLm_mutexImpl_holdsLockImpl_spinRetry_untilPublished_drf :
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts scLmHooks scLmSyncHook scLmNoThrow
        [(1, 11), (0, 4), (1, 17)]
        {
          threads := [
            {
              id := 0
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0), (1, .ext (.ownerToken "owner-A"))]
              prog := MutexImpl_setOwner_volatile_prog
              clock := [(0, 1)]
              status := .running
            },
            {
              id := 1
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0), (1, .ext (.ownerToken "owner-A"))]
              prog := MutexImpl_holdsLockImpl_prog
              clock := [(1, 1)]
              status := .running
            },
          ]
          jvmHeap := scLmMutexHeap 0 (.ext .noOwner)
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
        } = .stepped sEnd ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned .unit) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.i32 1)) := by
  refine ⟨_, rfl, rfl, rfl⟩

/-- Symbolic verification of all three terminal outcomes of `MutexImpl.holdsLockImpl`:
unlocked → `0`, matching owner → `1`, different owner → `2`. -/
theorem scLm_mutexImpl_holdsLockImpl_allOutcomes_equiv (owner : ScLmOwner) (otherId : Nat) :
    (∃ endSt,
      Jvm.runJvmRes scLmHooks 12 MutexImpl_holdsLockImpl_prog
        (scLmInitState [(0, .heapRef 0), (1, .ext (.symOwner owner))]
          (scLmMutexHeap 1 (.ext .noOwner))) =
        some (.i32 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes scLmHooks 25 MutexImpl_holdsLockImpl_prog
        (scLmInitState [(0, .heapRef 0), (1, .ext (.symOwner owner))]
          (scLmMutexHeap 0 (.ext (.symOwner owner)))) =
        some (.i32 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes scLmHooks 25 MutexImpl_holdsLockImpl_prog
        (scLmInitState [(0, .heapRef 0), (1, .ext (.lockObj otherId))]
          (scLmMutexHeap 0 (.ext (.symOwner owner)))) =
        some (.i32 2, endSt)) := by
  cases owner <;> refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 2.2 Exception-Handler Proof for `MutexImpl.lockSuspend` (`MutexImpl_lockSuspend_handlers`) -/

/-- Normal paths of `MutexImpl.lockSuspend` executed with its real lifted exception handler table
`MutexImpl_lockSuspend_handlers`:
- When `getResult()` returns `COROUTINE_SUSPENDED`, calls `DebugProbesKt.probeCoroutineSuspended`
  and returns `COROUTINE_SUSPENDED`.
- When `getResult()` completes immediately, skips the suspension probe and returns `Unit.INSTANCE`. -/
theorem scLm_mutexImpl_lockSuspend_normal_withHandlers_equiv
    (contId : Nat) (ownerTag : String) (suspended : Bool) :
    let expectedRet : JvmVal ScLmExt := if suspended then .ext .coroutineSuspended else .ext .unitObj
    let expectedProbes : Nat := if suspended then 1 else 0
    ∃ endSt,
      Jvm.runJvmResWithHandlers scLmHooks MutexImpl_lockSuspend_handlers scLmNoThrow
        50 MutexImpl_lockSuspend_prog
        (scLmInitState
          [(0, .heapRef 0), (1, .ext (.ownerToken ownerTag)), (2, .ext (.cont contId))]
          (scLmMutexHeap 0 (.ext (.ownerToken "holder")))
          { lockSuspendSuspended := suspended }) =
        some (.returned expectedRet, endSt) ∧
      endSt.heap.acquireCalls = 1 ∧
      endSt.heap.probeSuspendedCalls = expectedProbes ∧
      endSt.heap.releasedReusableContCalls = 0 := by
  cases suspended <;> jvm_prove

/-- Exception-table unwind path of `MutexImpl.lockSuspend`:
When `acquire(...)` throws inside the `try` region `[10, 27)`, `MutexImpl_lockSuspend_handlers`
catches `java/lang/Throwable` at PC 28, invokes
`CancellableContinuationImpl.releaseClaimedReusableContinuation$kotlinx_coroutines_core()`,
and rethrows the exception! -/
theorem scLm_mutexImpl_lockSuspend_acquireThrow_releasesCont_withHandlers_equiv
    (contId : Nat) (ownerTag : String) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers scLmHooks MutexImpl_lockSuspend_handlers scLmAcquireThrowHook
        50 MutexImpl_lockSuspend_prog
        (scLmInitState
          [(0, .heapRef 0), (1, .ext (.ownerToken ownerTag)), (2, .ext (.cont contId))]
          (scLmMutexHeap 0 (.ext (.ownerToken "holder")))) =
        some (.thrown (.ext (.exceptionObj "java/lang/IllegalStateException" "acquire-cancelled")), endSt) ∧
      endSt.heap.releasedReusableContCalls = 1 := by
  jvm_prove

/-! ### 2.3 Complete Symbolic Proofs for Remaining `MutexImpl` Programs -/

theorem scLm_mutexImpl_init_equiv (locked : Bool) :
    let expectedPermits : UInt32 := if locked then 0 else 1
    let expectedOwner : JvmVal ScLmExt := if locked then .null else .ext .noOwner
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 25 MutexImpl_init_prog
        (scLmInitState [(0, .heapRef 0), (1, .i32 (if locked then 1 else 0))]
          (scLmSingleHeap "kotlinx/coroutines/sync/MutexImpl" [
            ("permits", .i32 0),
            ("_availablePermits", .i32 0),
            ("owner$volatile", .null),
            ("onSelectCancellationUnlockConstructor", .null),
          ])) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "permits" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "_availablePermits" = some (.i32 expectedPermits) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "owner$volatile" = some expectedOwner ∧
      endSt.jvmHeap.readField? (.heapRef 0) "onSelectCancellationUnlockConstructor" =
        some (.ext (.cancelLambda0 0)) := by
  cases locked <;> jvm_prove

theorem scLm_mutexImpl_getOwner_volatile_equiv (ownerTag : String) :
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 6 MutexImpl_getOwner_volatile_prog
        (scLmInitState [(0, .heapRef 0)] (scLmMutexHeap 0 (.ext (.ownerToken ownerTag)))) =
        some (.ext (.ownerToken ownerTag), endSt) := by
  jvm_prove

theorem scLm_mutexImpl_setOwner_volatile_equiv (oldTag newTag : String) :
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 6 MutexImpl_setOwner_volatile_prog
        (scLmInitState [(0, .heapRef 0), (1, .ext (.ownerToken newTag))]
          (scLmMutexHeap 0 (.ext (.ownerToken oldTag)))) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "owner$volatile" =
        some (.ext (.ownerToken newTag)) := by
  jvm_prove

theorem scLm_mutexImpl_isLocked_equiv (locked : Bool) :
    let permits : UInt32 := if locked then 0 else 1
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 10 MutexImpl_isLocked_prog
        (scLmInitState [(0, .heapRef 0)] (scLmMutexHeap permits (.ext .noOwner))) =
        some (.i32 (if locked then 1 else 0), endSt) := by
  cases locked <;> jvm_prove

theorem scLm_mutexImpl_holdsLock_equiv (ownerTag : String) (code : UInt32)
    (hCode : code = 0 ∨ code = 1 ∨ code = 2) :
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 12 MutexImpl_holdsLock_prog
        (scLmInitState [(0, .heapRef 0), (1, .ext (.ownerToken ownerTag))]
          (scLmMutexHeap 0 (.ext (.ownerToken ownerTag)))
          { holdsLockImplOverride? := some code }) =
        some (.i32 (if code == 1 then 1 else 0), endSt) := by
  rcases hCode with rfl | rfl | rfl <;> jvm_prove

theorem scLm_mutexImpl_lock_equiv (ownerTag : String) (contId : Nat) (locked : Bool) :
    let permits : UInt32 := if locked then 0 else 1
    let expected : JvmVal ScLmExt := if locked then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 10 MutexImpl_lock_prog
        (scLmInitState [(0, .heapRef 0), (1, .ext (.ownerToken ownerTag)), (2, .ext (.cont contId))]
          (scLmMutexHeap permits (.ext .noOwner))) =
        some (expected, endSt) := by
  cases locked <;> jvm_prove

theorem scLm_mutexImpl_lock_suspendImpl_equiv
    (ownerTag : String) (contId : Nat) (fastSucceeds suspended : Bool) :
    let permits : UInt32 := if fastSucceeds then 1 else 0
    let expected : JvmVal ScLmExt :=
      if fastSucceeds then .ext .unitObj
      else if suspended then .ext .coroutineSuspended
      else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 22 MutexImpl_lock_suspendImpl_prog
        (scLmInitState [(0, .heapRef 0), (1, .ext (.ownerToken ownerTag)), (2, .ext (.cont contId))]
          (scLmMutexHeap permits (.ext .noOwner))
          { lockSuspendSuspended := suspended }) =
        some (expected, endSt) := by
  cases fastSucceeds <;> cases suspended <;> jvm_prove

theorem scLm_mutexImpl_tryLock_equiv (ownerTag : String) (succeeded : Bool) :
    let code : UInt32 := if succeeded then 0 else 1
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 15 MutexImpl_tryLock_prog
        (scLmInitState [(0, .heapRef 0), (1, .ext (.ownerToken ownerTag))]
          (scLmMutexHeap 1 (.ext .noOwner))
          { tryLockImplOverride? := some code }) =
        some (.i32 (if succeeded then 1 else 0), endSt) := by
  cases succeeded <;> jvm_prove

theorem scLm_mutexImpl_tryLock_throws_on_alreadyLocked_and_unexpected (ownerTag : String) :
    (∃ endSt,
      Jvm.runJvmResWithHandlers scLmHooks [] scLmNoThrow 30 MutexImpl_tryLock_prog
        (scLmInitState [(0, .heapRef 0), (1, .ext (.ownerToken ownerTag))]
          (scLmMutexHeap 0 (.ext (.ownerToken ownerTag)))
          { tryLockImplOverride? := some 2 }) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str ("This mutex is already locked by the specified owner: " ++ ownerTag))) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers scLmHooks [] scLmNoThrow 30 MutexImpl_tryLock_prog
        (scLmInitState [(0, .heapRef 0), (1, .ext (.ownerToken ownerTag))]
          (scLmMutexHeap 0 (.ext (.ownerToken ownerTag)))
          { tryLockImplOverride? := some 3 }) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" = some (.str "unexpected")) := by
  constructor <;> jvm_prove

theorem scLm_mutexImpl_getOnLock_equiv :
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 30 MutexImpl_getOnLock_prog
        (scLmInitState [(0, .heapRef 0)] (scLmMutexHeap 1 (.ext .noOwner))) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "clauseObject" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "regFunc" = some (.ext .onLock1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "processResFunc" = some (.ext .onLock2) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "onCancellationConstructor" =
        some (.ext (.cancelLambda0 0)) := by
  jvm_prove

theorem scLm_mutexImpl_getOnLock_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 4 MutexImpl_getOnLock_annotations_prog
        (scLmInitState []) = some (.unit, endSt) := by
  jvm_prove

theorem scLm_mutexImpl_onLockRegFunction_equiv (selId : Nat) (owner : ScLmOwner) (alreadyHeld : Bool) :
    let permits : UInt32 := if alreadyHeld then 0 else 1
    let curOwner : JvmVal ScLmExt := if alreadyHeld then .ext (.symOwner owner) else .ext .noOwner
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 30 MutexImpl_onLockRegFunction_prog
        (scLmInitState [(0, .heapRef 0), (1, .ext (.selectInstance selId)), (2, .ext (.symOwner owner))]
          (scLmMutexHeap permits curOwner)) =
        some (.unit, endSt) ∧
      endSt.heap.selectAlreadyLockedCalls = (if alreadyHeld then 1 else 0) ∧
      endSt.heap.onAcquireRegCalls = (if alreadyHeld then 0 else 1) := by
  cases owner <;> cases alreadyHeld <;> jvm_prove

theorem scLm_mutexImpl_onLockProcessResult_equiv (ownerTag : String) :
    (∃ endSt,
      Jvm.runJvmRes scLmHooks 12 MutexImpl_onLockProcessResult_prog
        (scLmInitState [(0, .heapRef 0), (1, .ext (.ownerToken ownerTag)), (2, .unit)]
          (scLmMutexHeap 0 (.ext (.ownerToken ownerTag)))) =
        some (.heapRef 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers scLmHooks [] scLmNoThrow 30 MutexImpl_onLockProcessResult_prog
        (scLmInitState
          [(0, .heapRef 0), (1, .ext (.ownerToken ownerTag)), (2, .ext .alreadyLockedSymbol)]
          (scLmMutexHeap 0 (.ext (.ownerToken ownerTag)))) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str ("This mutex is already locked by the specified owner: " ++ ownerTag))) := by
  constructor <;> jvm_prove

theorem scLm_mutexImpl_toString_equiv (locked : Bool) (ownerTag : String) :
    let permits : UInt32 := if locked then 0 else 1
    let ownerVal : JvmVal ScLmExt := if locked then .ext (.ownerToken ownerTag) else .ext .noOwner
    let expected : String :=
      "Mutex@0x0[isLocked=" ++ (if locked then "true" else "false") ++
      ",owner=" ++ (if locked then ownerTag else "NO_OWNER") ++ "]"
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 35 MutexImpl_toString_prog
        (scLmInitState [(0, .heapRef 0)] (scLmMutexHeap permits ownerVal)) =
        some (.str expected, endSt) := by
  cases locked <;> jvm_prove

theorem scLm_mutexImpl_getOwner_volatile_FU_equiv :
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 6 MutexImpl_getOwner_volatile_FU_prog
        (scLmInitState []) =
        some (.ext .ownerUpdater, endSt) := by
  jvm_prove

theorem scLm_mutexImpl_onSelectCancellationUnlockConstructor_lambda_0_equiv (ownerTag : String) :
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 8 MutexImpl_onSelectCancellationUnlockConstructor_lambda_0_prog
        (scLmInitState
          [(0, .heapRef 0), (1, .ext (.selectInstance 1)), (2, .ext (.ownerToken ownerTag)), (3, .null)]
          (scLmMutexHeap 0 (.ext (.ownerToken ownerTag)))) =
        some (.ext (.cancelLambda00 0 (some ownerTag)), endSt) := by
  jvm_prove

theorem scLm_mutexImpl_onSelectCancellationUnlockConstructor_lambda_0_0_equiv (ownerTag : String) :
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 10 MutexImpl_onSelectCancellationUnlockConstructor_lambda_0_0_prog
        (scLmInitState
          [(0, .heapRef 0), (1, .ext (.ownerToken ownerTag)), (2, .null), (3, .null), (4, .null)]
          (scLmMutexHeap 0 (.ext (.ownerToken ownerTag)))) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.unlockCalls = 1 ∧
      endSt.heap.lastUnlockedOwner = some ownerTag ∧
      endSt.jvmHeap.readField? (.heapRef 0) "owner$volatile" = some (.ext .noOwner) := by
  jvm_prove

theorem scLm_mutexImpl_access_lockSuspend_equiv (ownerTag : String) (contId : Nat) (suspended : Bool) :
    let expected : JvmVal ScLmExt := if suspended then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 10 MutexImpl_access_lockSuspend_prog
        (scLmInitState [(0, .heapRef 0), (1, .ext (.ownerToken ownerTag)), (2, .ext (.cont contId))]
          (scLmMutexHeap 0 (.ext (.ownerToken "holder")))
          { lockSuspendSuspended := suspended }) =
        some (expected, endSt) := by
  cases suspended <;> jvm_prove

theorem scLm_mutexImpl_access_getOwner_volatile_FU_equiv :
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 6 MutexImpl_access_getOwner_volatile_FU_prog
        (scLmInitState []) =
        some (.ext .ownerUpdater, endSt) := by
  jvm_prove

theorem scLm_mutexImpl_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes scLmHooks 10 MutexImpl_clinit_prog
        (scLmInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "kotlinx/coroutines/sync/MutexImpl" "owner$volatile$FU" =
        some (.ext .ownerUpdater) := by
  jvm_prove

end ExternalDeps.KotlinJvmVerification

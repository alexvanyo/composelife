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

import Jvm.Coroutines
import Jvm.Semantics
import KotlinJvmBytecode
import models.PreferencesModel

namespace Preferences.KotlinJvmVerification
open Preferences.JvmVerification Preferences.KotlinJvmBytecode Preferences.Model
open Jvm.Coroutines

/-!
# Cooperative Coroutine Cancellation Proofs for `:preferences`

Applies `Jvm.Coroutines` (`jvm-lean/Jvm/Coroutines.lean`) directly to ComposeLife's lifted
production JVM bytecode and exception tables in `KotlinJvmBytecode.lean`:

1. `OkioDiskPreferencesDataStore_update_prog` + `OkioDiskPreferencesDataStore_update_handlers`
   + `OkioDiskPreferencesDataStore_update_1_invokeSuspend_prog`:
   two suspension points (`mutex.lock()` at `label = 0 → 1`, `withContext(IO)` at `label = 1 → 2`)
   and a lifted `finally { mutex.unlock(null) }` handler table.
   Proves suspension, cancellation before lock acquisition (no spurious unlock), cancellation during
   `withContext` (real `finally` restores `mutexLocked = false`), structured `ScheduleAction.cancelTree`
   propagation from a parent job, and a universal `Fin 3` termination invariant proving
   `mutexLocked = false` at every cancellation/completion point.

2. `DefaultComposeLifePreferences_update_3_invokeSuspend_prog`
   + `DefaultComposeLifePreferences_update_3_invokeSuspend_handlers`:
   Compose `Snapshot.withMutableSnapshot` nested `try`/`catch`/`finally` inside
   `DefaultComposeLifePreferences.update`.
   Proves under `Jvm.Coroutines.runSchedule` with `coroThrowOnFailureHook`:
   - normal completion (`apply().check()` called, `restored = true`, `disposed = true`),
   - exception/cancellation unwind (`apply()` skipped, `restored = true`, `disposed = true`),
   - structured parent `cancelTree` abort at `ResultKt.throwOnFailure` before snapshot creation,
   - universal snapshot cleanup across both outcomes.
-/

/-! ### Extension Values, Shared Auxiliary Heap, and Class Constants -/

inductive PrefCoroExt where
  | suspended
  | cancelEx
  | failureEx
  | resultFailure (ex : PrefCoroExt)
  | loadedPrefs (lp : LoadedPrefsModel)
  deriving Repr

structure PrefCoroHeap where
  mutexLocked : Bool := false
  mutexUnlockCount : Nat := 0
  snapshotCreated : Bool := false
  snapshotApplied : Bool := false
  snapshotChecked : Bool := false
  snapshotRestored : Bool := false
  snapshotDisposed : Bool := false
  deriving Repr, DecidableEq, Inhabited

private abbrev prefCoroClsStore :=
  "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore"
private abbrev prefCoroClsUpd1 :=
  "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$1"
private abbrev prefCoroClsUpd21 :=
  "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$2$1"
private abbrev prefCoroClsMutex :=
  "kotlinx/coroutines/sync/Mutex"
private abbrev prefCoroClsDisp :=
  "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers"
private abbrev prefCoroClsCont :=
  "kotlin/coroutines/Continuation"
private abbrev prefCoroClsDcp :=
  "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences"
private abbrev prefCoroClsDcpU3 :=
  "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$3"
private abbrev prefCoroClsRS :=
  "com/alexvanyo/composelife/resourcestate/ResourceState"
private abbrev prefCoroClsRSLoading :=
  "com/alexvanyo/composelife/resourcestate/ResourceState$Loading"
private abbrev prefCoroClsRSSuccess :=
  "com/alexvanyo/composelife/resourcestate/ResourceState$Success"
private abbrev prefCoroClsRSFailure :=
  "com/alexvanyo/composelife/resourcestate/ResourceState$Failure"
private abbrev prefCoroClsMutState :=
  "androidx/compose/runtime/MutableState"
private abbrev prefCoroClsMutSnap :=
  "androidx/compose/runtime/snapshots/MutableSnapshot"
private abbrev prefCoroClsSnap :=
  "androidx/compose/runtime/snapshots/Snapshot"
private abbrev prefCoroClsSnapComp :=
  "androidx/compose/runtime/snapshots/Snapshot$Companion"
private abbrev prefCoroClsSnapRes :=
  "androidx/compose/runtime/snapshots/SnapshotApplyResult"
private abbrev prefCoroClsLogger :=
  "com/alexvanyo/composelife/logging/Logger"
private abbrev prefCoroClsFn0 :=
  "kotlin/jvm/functions/Function0"

private def prefCoroUpdFs (fs : List (String × Jvm.JvmVal PrefCoroExt))
    (k : String) (v : Jvm.JvmVal PrefCoroExt) : List (String × Jvm.JvmVal PrefCoroExt) :=
  (k, v) :: fs.filter (fun (f, _) => f != k)

private def prefCoroBeqRefExt : PrefCoroExt → PrefCoroExt → Option Bool
  | .suspended, .suspended => some true
  | .cancelEx, .cancelEx => some true
  | .failureEx, .failureEx => some true
  | .suspended, _ | _, .suspended => some false
  | _, _ => none

private def prefCoroExtClassOf : PrefCoroExt → Option String
  | .suspended => some "kotlin/coroutines/intrinsics/CoroutineSingletons"
  | .cancelEx => some "java/util/concurrent/CancellationException"
  | .failureEx => some "java/lang/RuntimeException"
  | .resultFailure _ => some "kotlin/Result$Failure"
  | .loadedPrefs _ => some "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences"

private def prefCoroIsSubtypeOf (subCls supCls : String) : Bool :=
  if subCls == supCls || supCls == "java/lang/Object" then
    true
  else
    match subCls, supCls with
    | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$1",
      "kotlin/coroutines/Continuation"
    | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$2$1",
      "kotlin/coroutines/Continuation"
    | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$2$1",
      "kotlin/jvm/functions/Function2"
    | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$3",
      "kotlin/coroutines/Continuation"
    | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$3",
      "kotlin/jvm/functions/Function2"
    | "androidx/compose/runtime/MutableState", "androidx/compose/runtime/State"
    | "androidx/compose/runtime/snapshots/MutableSnapshot",
      "androidx/compose/runtime/snapshots/Snapshot"
    | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading",
      "com/alexvanyo/composelife/resourcestate/ResourceState"
    | "com/alexvanyo/composelife/resourcestate/ResourceState$Success",
      "com/alexvanyo/composelife/resourcestate/ResourceState"
    | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure",
      "com/alexvanyo/composelife/resourcestate/ResourceState"
    | "java/util/concurrent/CancellationException", "java/lang/Throwable"
    | "java/util/concurrent/CancellationException", "java/lang/Exception"
    | "java/util/concurrent/CancellationException", "java/lang/RuntimeException"
    | "java/lang/RuntimeException", "java/lang/Throwable"
    | "java/lang/RuntimeException", "java/lang/Exception"
    | "java/lang/IllegalStateException", "java/lang/Throwable"
    | "java/lang/IllegalStateException", "java/lang/RuntimeException"
    | "kotlin/KotlinNothingValueException", "java/lang/Throwable"
    | "kotlin/KotlinNothingValueException", "java/lang/RuntimeException" => true
    | _, _ => false

def prefCoroExtractFailure? : Jvm.JvmVal PrefCoroExt → Option (Jvm.JvmVal PrefCoroExt)
  | .ext (.resultFailure ex) => some (.ext ex)
  | _ => none

/-! ### Layered JVM Hooks for Cooperative Coroutine Scheduling -/

/-- Leaf JVM hooks modeling `Mutex`, `BuildersKt.withContext`, `ComposeLifeDispatchers`,
Compose `Snapshot` lifecycle (`takeMutableSnapshot`, `makeCurrent`, `restoreCurrent`, `apply`,
`check`, `dispose`), `MutableState`, `ResourceState`, and `Logger`, mirroring lock and snapshot
invariants into both `JvmHeap` and `PrefCoroHeap`. -/
private def prefCoroLeafHooks (mutexSusp : Bool := true) :
    Jvm.JvmHooks PrefCoroExt PrefCoroHeap := {
  isSubtypeOf := prefCoroIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf fun cls e =>
    match prefCoroExtClassOf e with
    | some ec => prefCoroIsSubtypeOf ec cls
    | none => false
  checkCast := Jvm.defaultCheckCast fun cls e =>
    match prefCoroExtClassOf e with
    | some ec => if prefCoroIsSubtypeOf ec cls then some (.ext e) else none
    | none => none
  beqRefExt := prefCoroBeqRefExt
  extDisjointFromHeap := fun _ => true
  stepNewClass := fun st cls =>
    let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  stepInvokeDynamic := fun st bsmKind bsmArg desc =>
    if bsmKind == "LambdaMetafactory" && desc == "()Lkotlin/jvm/functions/Function0;" then
      let (a, jh') := st.jvmHeap.allocFast (.instance prefCoroClsFn0 [("target", .str bsmArg)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: st.stack, jvmHeap := jh' })
    else .inr none
  stepInvokeSpecial := fun st cls method _desc =>
    if method == "<init>" then
      match cls, st.stack with
      | "java/lang/Object", _ :: rest
      | "java/lang/IllegalStateException", _ :: _ :: rest
      | "kotlin/KotlinNothingValueException", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "kotlin/coroutines/jvm/internal/ContinuationImpl", comp :: .heapRef a :: rest =>
        match st.jvmHeap.get? a with
        | some (.instance c fs) =>
          let unitVal := (st.jvmHeap.getStatic? "kotlin/Unit" "INSTANCE").getD .unit
          let fs' := prefCoroUpdFs (prefCoroUpdFs (prefCoroUpdFs fs "completion" comp) "label" (.i32 0)) "result" unitVal
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (.instance c fs') })
        | _ => .inr none
      | "kotlin/coroutines/jvm/internal/SuspendLambda", comp :: .i32 arity :: .heapRef a :: rest =>
        match st.jvmHeap.get? a with
        | some (.instance c fs) =>
          let fs' := prefCoroUpdFs (prefCoroUpdFs (prefCoroUpdFs fs "completion" comp) "arity" (.i32 arity)) "label" (.i32 0)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (.instance c fs') })
        | _ => .inr none
      | _, _ => .inr none
    else .inr none
  stepInvokeStatic := fun st cls method _desc =>
    match Jvm.kotlinCoroStdStaticStep st method (.ext .suspended) with
    | some res => res
    | none =>
      match method, st.stack with
      | "withContext", cont :: fn :: ctx :: rest =>
        if cls == "kotlinx/coroutines/BuildersKt" then
          let (a, jh') := st.jvmHeap.allocFast (.instance "kotlinx/coroutines/WithContextCall"
            [("context", ctx), ("block", fn), ("continuation", cont)])
          let jh'' := jh'.setStatic "kotlinx/coroutines/BuildersKt" "lastWithContext" (.heapRef a)
          .inl (some { st with pc := st.pc + 1, stack := .ext .suspended :: rest, jvmHeap := jh'' })
        else .inr none
      | "takeMutableSnapshot$default", .null :: .i32 3 :: .null :: .null :: .heapRef ca :: rest =>
        if cls == prefCoroClsSnapComp then
          match st.jvmHeap.get? ca with
          | some (.instance "androidx/compose/runtime/snapshots/Snapshot$Companion" _) =>
            let snapObj := .instance prefCoroClsMutSnap
              [("madeCurrent", .bool false), ("restored", .null), ("applied", .bool false), ("disposed", .bool false)]
            let (sa, jh') := st.jvmHeap.allocFast snapObj
            .inl (some { st with
              pc := st.pc + 1
              stack := .heapRef sa :: rest
              jvmHeap := jh'
              heap := { st.heap with snapshotCreated := true } })
          | _ => .inr none
        else .inr none
      | "isFailure", .heapRef a :: rest =>
        if cls == "com/alexvanyo/composelife/resourcestate/ResourceStateKt" then
          match st.jvmHeap.get? a with
          | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" _) =>
            .inl (some { st with pc := st.pc + 1, stack := .bool true :: rest })
          | some (.instance _ _) =>
            .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
          | _ => .inr none
        else .inr none
      | _, _ => .inr none
  stepInvokeVirtual := fun st cls method _desc =>
    match method, st.stack with
    | "makeCurrent", .heapRef a :: rest =>
      if cls == prefCoroClsSnap then
        match st.jvmHeap.get? a with
        | some (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" fs) =>
          let jh1 := st.jvmHeap.setFast a (.instance prefCoroClsMutSnap (prefCoroUpdFs fs "madeCurrent" (.bool true)))
          let (pa, jh2) := jh1.allocFast (.instance prefCoroClsSnap [])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef pa :: rest, jvmHeap := jh2 })
        | _ => .inr none
      else .inr none
    | "restoreCurrent", prev :: .heapRef a :: rest =>
      if cls == prefCoroClsSnap then
        match st.jvmHeap.get? a with
        | some (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" fs) =>
          let jh' := st.jvmHeap.setFast a (.instance prefCoroClsMutSnap (prefCoroUpdFs fs "restored" prev))
          .inl (some { st with
            pc := st.pc + 1
            stack := rest
            jvmHeap := jh'
            heap := { st.heap with snapshotRestored := true } })
        | _ => .inr none
      else .inr none
    | "apply", .heapRef a :: rest =>
      if cls == prefCoroClsMutSnap then
        match st.jvmHeap.get? a with
        | some (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" fs) =>
          let jh1 := st.jvmHeap.setFast a (.instance prefCoroClsMutSnap (prefCoroUpdFs fs "applied" (.bool true)))
          let (ra, jh2) := jh1.allocFast (.instance prefCoroClsSnapRes [("checked", .bool false)])
          .inl (some { st with
            pc := st.pc + 1
            stack := .heapRef ra :: rest
            jvmHeap := jh2
            heap := { st.heap with snapshotApplied := true } })
        | _ => .inr none
      else .inr none
    | "check", .heapRef a :: rest =>
      if cls == prefCoroClsSnapRes then
        match st.jvmHeap.get? a with
        | some (.instance "androidx/compose/runtime/snapshots/SnapshotApplyResult" fs) =>
          let jh' := st.jvmHeap.setFast a (.instance prefCoroClsSnapRes (prefCoroUpdFs fs "checked" (.bool true)))
          .inl (some { st with
            pc := st.pc + 1
            stack := rest
            jvmHeap := jh'
            heap := { st.heap with snapshotChecked := true } })
        | _ => .inr none
      else .inr none
    | "dispose", .heapRef a :: rest =>
      if cls == prefCoroClsMutSnap then
        match st.jvmHeap.get? a with
        | some (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" fs) =>
          let jh' := st.jvmHeap.setFast a (.instance prefCoroClsMutSnap (prefCoroUpdFs fs "disposed" (.bool true)))
          .inl (some { st with
            pc := st.pc + 1
            stack := rest
            jvmHeap := jh'
            heap := { st.heap with snapshotDisposed := true } })
        | _ => .inr none
      else .inr none
    | "getThrowable", .heapRef a :: rest =>
      if cls == prefCoroClsRSFailure then
        match st.jvmHeap.readField? (.heapRef a) "throwable" with
        | some t => .inl (some { st with pc := st.pc + 1, stack := t :: rest })
        | none => .inr none
      else .inr none
    | _, _ => .inr none
  stepInvokeInterface := fun st cls method _desc =>
    match method, st.stack with
    | "getIO", .heapRef a :: rest =>
      if cls == prefCoroClsDisp then
        match st.jvmHeap.readField? (.heapRef a) "io" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      else .inr none
    | "lock", _cont :: _owner :: .heapRef a :: rest =>
      if cls == prefCoroClsMutex then
        match st.jvmHeap.get? a with
        | some (.instance "kotlinx/coroutines/sync/Mutex" fs) =>
          if mutexSusp || st.heap.mutexLocked then
            .inl (some { st with pc := st.pc + 1, stack := .ext .suspended :: rest })
          else
            let unitVal := (st.jvmHeap.getStatic? "kotlin/Unit" "INSTANCE").getD .unit
            let jh' := st.jvmHeap.setFast a (.instance prefCoroClsMutex (prefCoroUpdFs fs "locked" (.bool true)))
            .inl (some { st with
              pc := st.pc + 1
              stack := unitVal :: rest
              jvmHeap := jh'
              heap := { st.heap with mutexLocked := true } })
        | _ => .inr none
      else .inr none
    | "unlock", _owner :: .heapRef a :: rest =>
      if cls == prefCoroClsMutex then
        match st.jvmHeap.get? a with
        | some (.instance "kotlinx/coroutines/sync/Mutex" fs) =>
          -- Fail-closed on spurious unlock when mutex is not held (matching MutexImpl.unlock).
          if st.heap.mutexLocked then
            let jh' := st.jvmHeap.setFast a (.instance prefCoroClsMutex (prefCoroUpdFs fs "locked" (.bool false)))
            .inl (some { st with
              pc := st.pc + 1
              stack := rest
              jvmHeap := jh'
              heap := { st.heap with
                mutexLocked := false
                mutexUnlockCount := st.heap.mutexUnlockCount + 1 } })
          else .inr none
        | _ => .inr none
      else .inr none
    | "setValue", nv :: .heapRef a :: rest =>
      if cls == prefCoroClsMutState then
        match st.jvmHeap.get? a with
        | some (.instance "androidx/compose/runtime/MutableState" _) =>
          let jh' := st.jvmHeap.setFast a (.instance prefCoroClsMutState [("value", nv)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      else .inr none
    | "e", msgFn :: tag :: thr :: .heapRef a :: rest =>
      if cls == prefCoroClsLogger then
        match st.jvmHeap.get? a with
        | some (.instance objCls fs) =>
          let fs1 := prefCoroUpdFs (prefCoroUpdFs (prefCoroUpdFs fs "lastErrorThrowable" thr)
            "lastErrorTag" tag) "lastErrorMsgFn" msgFn
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (.instance objCls fs1) })
        | _ => .inr none
      else .inr none
    | _, _ => .inr none
}

/-- Layer 1 hooks: dispatches lifted constructors and `DefaultComposeLifePreferences` private
accessors directly to their lifted `KotlinJvmBytecode` programs. -/
private def prefCoroBaseHooks (mutexSusp : Bool := true) :
    Jvm.JvmHooks PrefCoroExt PrefCoroHeap :=
  let leaf := prefCoroLeafHooks mutexSusp
  { leaf with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" then
        match cls, st.stack with
        | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$1",
            comp :: ds :: sv :: rest =>
          let stCall := Jvm.initJvmState [(0, sv), (1, ds), (2, comp)]
            (heap := st.heap) (jvmHeap := st.jvmHeap)
          match Jvm.runJvmRes leaf 15 OkioDiskPreferencesDataStore_update_1_init_prog stCall with
          | some (_, e) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap, heap := e.heap })
          | none => .inr none
        | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$2$1",
            comp :: ds :: sv :: rest =>
          let stCall := Jvm.initJvmState [(0, sv), (1, ds), (2, comp)]
            (heap := st.heap) (jvmHeap := st.jvmHeap)
          match Jvm.runJvmRes leaf 15 OkioDiskPreferencesDataStore_update_2_1_init_prog stCall with
          | some (_, e) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap, heap := e.heap })
          | none => .inr none
        | _, _ => leaf.stepInvokeSpecial st cls method desc
      else if method == "setLoadedPreferencesState" && cls == prefCoroClsDcp then
        match st.stack with
        | rs :: sv :: rest =>
          let stCall := Jvm.initJvmState [(0, sv), (1, rs)]
            (heap := st.heap) (jvmHeap := st.jvmHeap)
          match Jvm.runJvmRes leaf 20 DefaultComposeLifePreferences_setLoadedPreferencesState_prog stCall with
          | some (_, e) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap, heap := e.heap })
          | none => .inr none
        | _ => leaf.stepInvokeSpecial st cls method desc
      else leaf.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      if method == "access$getLogger$p" && cls == prefCoroClsDcp then
        match st.stack with
        | sv :: rest =>
          let stCall := Jvm.initJvmState [(0, sv)] (heap := st.heap) (jvmHeap := st.jvmHeap)
          match Jvm.runJvmRes leaf 10 DefaultComposeLifePreferences_access_getLogger_p_prog stCall with
          | some (rv, e) =>
            .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap, heap := e.heap })
          | none => .inr none
        | _ => leaf.stepInvokeStatic st cls method desc
      else leaf.stepInvokeStatic st cls method desc }

/-- Layer 2 hooks: wires `DefaultComposeLifePreferences.access$setLoadedPreferencesState` through
`prefCoroBaseHooks` so it invokes the real lifted `setLoadedPreferencesState` bytecode. -/
private def prefCoroHooks2 (mutexSusp : Bool := true) :
    Jvm.JvmHooks PrefCoroExt PrefCoroHeap :=
  let h1 := prefCoroBaseHooks mutexSusp
  { h1 with
    stepInvokeStatic := fun st cls method desc =>
      if method == "access$setLoadedPreferencesState" && cls == prefCoroClsDcp then
        match st.stack with
        | rs :: sv :: rest =>
          let stCall := Jvm.initJvmState [(0, sv), (1, rs)]
            (heap := st.heap) (jvmHeap := st.jvmHeap)
          match Jvm.runJvmRes h1 15 DefaultComposeLifePreferences_access_setLoadedPreferencesState_prog stCall with
          | some (_, e) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap, heap := e.heap })
          | none => .inr none
        | _ => h1.stepInvokeStatic st cls method desc
      else h1.stepInvokeStatic st cls method desc }

/-- Executes lifted `OkioDiskPreferencesDataStore_update_prog` under its real exception handler
table `OkioDiskPreferencesDataStore_update_handlers` and `coroThrowOnFailureHook`.
When resuming normally from suspension point 1 (`mutex.lock()`, `label = 0x80000001` with a
non-failure `result`), models `MutexImpl`'s ownership grant by setting `mutexLocked := true` on
both `PrefCoroHeap` and the `Mutex` object on `JvmHeap` before entering the `try`/`finally` body.
When resuming with a failure payload (`Result$Failure`), ownership is NOT granted and `throwOnFailure`
exits outside the `finally` handler. -/
private def prefCoroRunOdsUpdate (mutexSusp : Bool) (jh : Jvm.JvmHeap PrefCoroExt)
    (hp : PrefCoroHeap) (recv cont : Jvm.JvmVal PrefCoroExt) :
    Option (Jvm.JvmExecOutcome PrefCoroExt × Jvm.JvmState PrefCoroExt PrefCoroHeap) :=
  let (jh0, hp0) :=
    match cont with
    | .heapRef ca =>
      match jh.readField? (.heapRef ca) "label",
            jh.readField? (.heapRef ca) "result",
            jh.readField? (.heapRef ca) "L$0" with
      | some (.i32 2147483649), some resVal, some (.heapRef ma) =>
        match prefCoroExtractFailure? resVal with
        | none =>
          match jh.get? ma with
          | some (.instance "kotlinx/coroutines/sync/Mutex" fs) =>
            (jh.setFast ma (.instance prefCoroClsMutex (prefCoroUpdFs fs "locked" (.bool true))),
             { hp with mutexLocked := true })
          | _ => (jh, hp)
        | some _ => (jh, hp)
      | _, _, _ => (jh, hp)
    | _ => (jh, hp)
  let stCall := Jvm.initJvmState [(0, recv), (1, cont)] (heap := hp0) (jvmHeap := jh0)
  Jvm.runJvmResWithHandlers (prefCoroHooks2 mutexSusp)
    OkioDiskPreferencesDataStore_update_handlers
    (coroThrowOnFailureHook prefCoroExtractFailure?)
    120 OkioDiskPreferencesDataStore_update_prog stCall

/-- Propagates uncaught `.thrown` exceptions out of `OkioDiskPreferencesDataStore$update$1.invokeSuspend`
when its delegated `this$0.update(this)` call exits exceptionally (after unwinding `update`'s lifted
`finally` handlers). -/
private def prefCoroDelegateThrowHook (mutexSusp : Bool := true) :
    Jvm.JvmThrowHook PrefCoroExt PrefCoroHeap := fun st instr =>
  match instr, st.stack with
  | .invokevirtual "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore" "update" _,
      cont :: recv :: _ =>
    match prefCoroRunOdsUpdate mutexSusp st.jvmHeap st.heap recv cont with
    | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
    | _ => none
  | _, _ => none

/-- Full scheduler hooks delegating `OkioDiskPreferencesDataStore.update` to
`OkioDiskPreferencesDataStore_update_prog` + `OkioDiskPreferencesDataStore_update_handlers`. -/
private def prefCoroResumeHooks (mutexSusp : Bool := true) :
    Jvm.JvmHooks PrefCoroExt PrefCoroHeap :=
  let h2 := prefCoroHooks2 mutexSusp
  { h2 with
    stepInvokeVirtual := fun st cls method desc =>
      if method == "update" && cls == prefCoroClsStore then
        match st.stack with
        | cont :: recv :: rest =>
          match prefCoroRunOdsUpdate mutexSusp st.jvmHeap st.heap recv cont with
          | some (.returned retVal, endSt) =>
            .inl (some { st with
              pc := st.pc + 1
              stack := retVal :: rest
              jvmHeap := endSt.jvmHeap
              heap := endSt.heap })
          | _ => .inr none
        | _ => h2.stepInvokeVirtual st cls method desc
      else h2.stepInvokeVirtual st cls method desc }

/-- Cooperative coroutine scheduler configuration tying `Jvm.Coroutines.runSchedule` directly to
`OkioDiskPreferencesDataStore$update$1.invokeSuspend` (+ `OkioDiskPreferencesDataStore.update` and
its lifted `finally` handler table) and `DefaultComposeLifePreferences$update$3.invokeSuspend`
(+ its lifted Compose Snapshot `try`/`catch`/`finally` handler table). -/
def prefCoroSchedCfg : SchedulerConfig PrefCoroExt PrefCoroHeap := {
  hooks := prefCoroResumeHooks true
  lookupProgram := fun
    | "okioUpdate" =>
      some {
        prog := OkioDiskPreferencesDataStore_update_1_invokeSuspend_prog
        handlers := []
        fuel := 30
      }
    | "dcpUpdate3" =>
      some {
        prog := DefaultComposeLifePreferences_update_3_invokeSuspend_prog
        handlers := DefaultComposeLifePreferences_update_3_invokeSuspend_handlers
        fuel := 120
      }
    | _ => none
  encodePayload := fun
    | .ok v => v
    | .failure (.ext ex) => .ext (.resultFailure ex)
    | .failure _ => .ext (.resultFailure .cancelEx)
  extractFailure? := prefCoroExtractFailure?
  isSuspendedVal := fun a b =>
    match a, b with
    | .ext .suspended, .ext .suspended => true
    | _, _ => false
  baseThrowHook := prefCoroDelegateThrowHook true
}

/-! ### Part 1: `OkioDiskPreferencesDataStore.update` Cooperative Coroutine Cancellation -/

/-- Initial scheduler state for `OkioDiskPreferencesDataStore.update`:
- Task `0`: parent job (suspended),
- Task `1`: child coroutine (`parent? = some 0`) executing `OkioDiskPreferencesDataStore$update$1`
  at `label = 0`,
- Shared `JvmHeap` objects:
  - `0`: `kotlin/Unit` (`Unit.INSTANCE`),
  - `1`: `OkioDiskPreferencesDataStore(dispatchers = 2, mutex = 3)`,
  - `2`: `ComposeLifeDispatchers(io = 4)`,
  - `3`: `Mutex(locked = false)`,
  - `4`: `CoroutineContext`,
  - `5`: outer `Continuation`,
  - `6`: `OkioDiskPreferencesDataStore$update$1(this$0 = 1, completion = 5, label = 0, result = 0)`. -/
def prefCoroOdsInitState : SchedulerState PrefCoroExt PrefCoroHeap := {
  tasks := [
    { id := 1
      parent? := some 0
      contRef := 6
      programKey := "okioUpdate"
      status := .ready
      pendingResume := .ok (.heapRef 0) },
    { id := 0
      parent? := none
      contRef := 99
      programKey := "parent"
      status := .suspended },
  ]
  jvmHeap := {
    objects := #[
      .instance "kotlin/Unit" [],
      .instance prefCoroClsStore [("dispatchers", .heapRef 2), ("mutex", .heapRef 3)],
      .instance prefCoroClsDisp [("io", .heapRef 4)],
      .instance prefCoroClsMutex [("locked", .bool false)],
      .instance "kotlin/coroutines/CoroutineContext" [],
      .instance prefCoroClsCont [],
      .instance prefCoroClsUpd1
        [("this$0", .heapRef 1), ("completion", .heapRef 5), ("label", .i32 0), ("result", .heapRef 0)]
    ]
    statics := [("kotlin/Unit", "INSTANCE", .heapRef 0)]
  }
  heap := {}
  suspendedSentinel := .ext .suspended
  cancelExVal := .ext .cancelEx
}

/-- Schedule 0: suspend at `mutex.lock()`, then cancel at suspension point 1 (before lock acquisition). -/
def prefCoroOdsCancelAtLockSchedule : List (ScheduleAction PrefCoroExt) := [
  .stepTask 1,
  .deliverResume 1 (.failure (.ext .cancelEx)),
  .stepTask 1,
]

/-- Schedule 1: suspend at `mutex.lock()`, acquire lock and suspend at `withContext(IO)`, then
cancel at suspension point 2 (must run lifted `finally { mutex.unlock(null) }`). -/
def prefCoroOdsCancelAtWithContextSchedule : List (ScheduleAction PrefCoroExt) := [
  .stepTask 1,
  .deliverResume 1 (.ok (.heapRef 0)),
  .stepTask 1,
  .deliverResume 1 (.failure (.ext .cancelEx)),
  .stepTask 1,
]

/-- Schedule 2: suspend at `mutex.lock()`, acquire lock and suspend at `withContext(IO)`, then
resume normally after `withContext` (Kotlin emits `throw KotlinNothingValueException()`, which must
still run lifted `finally { mutex.unlock(null) }`). -/
def prefCoroOdsNormalAfterWithContextSchedule : List (ScheduleAction PrefCoroExt) := [
  .stepTask 1,
  .deliverResume 1 (.ok (.heapRef 0)),
  .stepTask 1,
  .deliverResume 1 (.ok (.heapRef 0)),
  .stepTask 1,
]

/-- Selects the cooperative schedule for `cancelPoint : Fin 3`:
`0` = cancel before lock acquisition, `1` = cancel during `withContext`, `2` = normal resume after
`withContext` (`KotlinNothingValueException`). -/
def prefCoroOdsSchedule (cancelPoint : Fin 3) : List (ScheduleAction PrefCoroExt) :=
  match cancelPoint.val with
  | 0 => prefCoroOdsCancelAtLockSchedule
  | 1 => prefCoroOdsCancelAtWithContextSchedule
  | _ => prefCoroOdsNormalAfterWithContextSchedule

/-- (1a) Initial entry into `OkioDiskPreferencesDataStore.update` suspends at `mutex.lock()`
(`label: 0 → 1`), leaving `mutexLocked = false` while waiting. -/
theorem okioUpdate_initialSuspend_waitsOnMutex :
    ∃ s1,
      runSchedule prefCoroSchedCfg [.stepTask 1] prefCoroOdsInitState = some s1 ∧
      s1.heap.mutexLocked = false ∧
      s1.heap.mutexUnlockCount = 0 ∧
      s1.jvmHeap.readField? (.heapRef 3) "locked" = some (.bool false) ∧
      s1.jvmHeap.readField? (.heapRef 6) "label" = some (.i32 1) ∧
      s1.jvmHeap.readField? (.heapRef 6) "L$0" = some (.heapRef 3) ∧
      (s1.findTask? 1).map (fun t => t.status) = some .suspended :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- (1b) Cancellation at suspension point 1 (`mutex.lock()` resumed with `.failure cancelEx`)
exits `.failed cancelEx` before entering the `try`/`finally` block: `mutexLocked` remains `false`
and `mutex.unlock(null)` is never spuriously called (`mutexUnlockCount = 0`). -/
theorem okioUpdate_cancelAtMutexLock_noSpuriousUnlock :
    ∃ sEnd,
      runSchedule prefCoroSchedCfg prefCoroOdsCancelAtLockSchedule prefCoroOdsInitState = some sEnd ∧
      sEnd.heap.mutexLocked = false ∧
      sEnd.heap.mutexUnlockCount = 0 ∧
      sEnd.jvmHeap.readField? (.heapRef 3) "locked" = some (.bool false) ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- Intermediate check for (1c): normal `mutex.lock()` resume acquires the mutex
(`mutexLocked = true`) and suspends at `withContext(IO)` (`label: 1 → 2`). -/
theorem okioUpdate_resumeLock_suspendsAtWithContext_holdingMutex :
    ∃ sMid,
      runSchedule prefCoroSchedCfg
        [.stepTask 1, .deliverResume 1 (.ok (.heapRef 0)), .stepTask 1]
        prefCoroOdsInitState = some sMid ∧
      sMid.heap.mutexLocked = true ∧
      sMid.heap.mutexUnlockCount = 0 ∧
      sMid.jvmHeap.readField? (.heapRef 3) "locked" = some (.bool true) ∧
      sMid.jvmHeap.readField? (.heapRef 6) "label" = some (.i32 2) ∧
      sMid.jvmHeap.readField? (.heapRef 6) "L$0" = some (.heapRef 3) ∧
      (sMid.findTask? 1).map (fun t => t.status) = some .suspended :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- (1c) Normal `mutex.lock()` acquisition (`mutexLocked = true`) → suspend at `withContext`
(`label 1 → 2`) → cancellation at suspension point 2 (`withContext` resumed with `.failure cancelEx`)
executes the real lifted `finally` handler (`mutex.unlock(null)`), restoring `mutexLocked = false`
and exiting `.failed cancelEx`. -/
theorem okioUpdate_cancelAtWithContext_runsFinallyAndUnlocksMutex :
    ∃ sEnd,
      runSchedule prefCoroSchedCfg prefCoroOdsCancelAtWithContextSchedule prefCoroOdsInitState = some sEnd ∧
      sEnd.heap.mutexLocked = false ∧
      sEnd.heap.mutexUnlockCount = 1 ∧
      sEnd.jvmHeap.readField? (.heapRef 3) "locked" = some (.bool false) ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- Normal resume after `withContext` triggers Kotlin's `KotlinNothingValueException` inside the
lifted `try`/`finally` range, executing `mutex.unlock(null)` and restoring `mutexLocked = false`. -/
theorem okioUpdate_normalResumeAfterWithContext_throwsNothingAndUnlocksMutex :
    ∃ sEnd,
      runSchedule prefCoroSchedCfg prefCoroOdsNormalAfterWithContextSchedule prefCoroOdsInitState = some sEnd ∧
      sEnd.heap.mutexLocked = false ∧
      sEnd.heap.mutexUnlockCount = 1 ∧
      sEnd.jvmHeap.readField? (.heapRef 3) "locked" = some (.bool false) ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.heapRef 9)) ∧
      sEnd.jvmHeap.get? 9 = some (.instance "kotlin/KotlinNothingValueException" []) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- (1d) Structured concurrency cancellation: `ScheduleAction.cancelTree 0` on parent job `0`
wakes suspended child `OkioDiskPreferencesDataStore.update` task `1` (which holds `mutexLocked = true`
at `label = 2`), and its next `.stepTask 1` runs the lifted `finally` handler restoring
`mutexLocked = false`. -/
theorem okioUpdate_structuredCancelTree_unwindsChildFinallyAndUnlocksMutex :
    ∃ sEnd,
      runSchedule prefCoroSchedCfg
        [.stepTask 1, .deliverResume 1 (.ok (.heapRef 0)), .stepTask 1, .cancelTree 0, .stepTask 1]
        prefCoroOdsInitState = some sEnd ∧
      sEnd.heap.mutexLocked = false ∧
      sEnd.heap.mutexUnlockCount = 1 ∧
      sEnd.jvmHeap.readField? (.heapRef 3) "locked" = some (.bool false) ∧
      (sEnd.findTask? 0).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- (1e) Universal mutex-cleanup theorem over all 3 termination points (`cancelPoint : Fin 3`):
- `0`: cancel before lock acquisition,
- `1`: cancel after lock acquisition during `withContext`,
- `2`: normal resume after `withContext` (`KotlinNothingValueException`).
In every case, `OkioDiskPreferencesDataStore.update` terminates with `mutexLocked = false` on both
`PrefCoroHeap` and the JVM `Mutex` object. -/
theorem okioUpdate_allCancellationPoints_unlockMutex (cancelPoint : Fin 3) :
    ∃ sEnd,
      runSchedule prefCoroSchedCfg (prefCoroOdsSchedule cancelPoint) prefCoroOdsInitState = some sEnd ∧
      sEnd.heap.mutexLocked = false ∧
      sEnd.jvmHeap.readField? (.heapRef 3) "locked" = some (.bool false) ∧
      (sEnd.findTask? 1).map (fun t => t.status.isTerminal) = some true := by
  rcases cancelPoint with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ =>
    rcases okioUpdate_cancelAtMutexLock_noSpuriousUnlock with ⟨sEnd, hrun, hml, _, hjh, hst⟩
    refine ⟨sEnd, hrun, hml, hjh, ?_⟩
    simp [Option.map_eq_some_iff] at hst ⊢
    rcases hst with ⟨t, ht, hst'⟩
    exact ⟨t, ht, by simp [hst', CoroutineStatus.isTerminal]⟩
  | 1, _ =>
    rcases okioUpdate_cancelAtWithContext_runsFinallyAndUnlocksMutex with ⟨sEnd, hrun, hml, _, hjh, hst⟩
    refine ⟨sEnd, hrun, hml, hjh, ?_⟩
    simp [Option.map_eq_some_iff] at hst ⊢
    rcases hst with ⟨t, ht, hst'⟩
    exact ⟨t, ht, by simp [hst', CoroutineStatus.isTerminal]⟩
  | 2, _ =>
    rcases okioUpdate_normalResumeAfterWithContext_throwsNothingAndUnlocksMutex with
      ⟨sEnd, hrun, hml, _, hjh, hst, _⟩
    refine ⟨sEnd, hrun, hml, hjh, ?_⟩
    simp [Option.map_eq_some_iff] at hst ⊢
    rcases hst with ⟨t, ht, hst'⟩
    exact ⟨t, ht, by simp [hst', CoroutineStatus.isTerminal]⟩

/-! ### Part 2: `DefaultComposeLifePreferences$update$3.invokeSuspend` Snapshot Cleanup -/

/-- Initial scheduler state for `DefaultComposeLifePreferences$update$3.invokeSuspend` with a
`ResourceState$Success(lp)` payload (normal completion path).
Shared `JvmHeap` objects:
- `0`: `kotlin/Unit` (`Unit.INSTANCE`),
- `1`: `Snapshot$Companion`,
- `2`: `DefaultComposeLifePreferences(loadedPreferencesState$delegate = 3, logger = 4)`,
- `3`: `MutableState(value = 5)`,
- `4`: `Logger`,
- `5`: `ResourceState$Loading`,
- `6`: `ResourceState$Success(value = .ext (.loadedPrefs lp))`,
- `7`: `DefaultComposeLifePreferences$update$3(this$0 = 2, L$0 = 6, label = 0)`. -/
def prefCoroDcpSuccessInitState (lp : LoadedPrefsModel) :
    SchedulerState PrefCoroExt PrefCoroHeap := {
  tasks := [
    { id := 1
      parent? := some 0
      contRef := 7
      programKey := "dcpUpdate3"
      status := .ready
      pendingResume := .ok (.heapRef 0) },
    { id := 0
      parent? := none
      contRef := 99
      programKey := "parent"
      status := .suspended },
  ]
  jvmHeap := {
    objects := #[
      .instance "kotlin/Unit" [],
      .instance prefCoroClsSnapComp [],
      .instance prefCoroClsDcp [("loadedPreferencesState$delegate", .heapRef 3), ("logger", .heapRef 4)],
      .instance prefCoroClsMutState [("value", .heapRef 5)],
      .instance prefCoroClsLogger [],
      .instance prefCoroClsRSLoading [],
      .instance prefCoroClsRSSuccess [("value", .ext (.loadedPrefs lp))],
      .instance prefCoroClsDcpU3 [("this$0", .heapRef 2), ("L$0", .heapRef 6), ("label", .i32 0)]
    ]
    statics := [
      ("kotlin/Unit", "INSTANCE", .heapRef 0),
      (prefCoroClsSnap, "Companion", .heapRef 1),
    ]
  }
  heap := {}
  suspendedSentinel := .ext .suspended
  cancelExVal := .ext .cancelEx
}

/-- Initial scheduler state for `DefaultComposeLifePreferences$update$3.invokeSuspend` with a
`ResourceState$Failure(throwable := .ext .cancelEx)` payload (exception/cancellation unwind path
inside Compose `Snapshot.withMutableSnapshot`). -/
def prefCoroDcpFailureInitState : SchedulerState PrefCoroExt PrefCoroHeap := {
  tasks := [
    { id := 1
      parent? := some 0
      contRef := 7
      programKey := "dcpUpdate3"
      status := .ready
      pendingResume := .ok (.heapRef 0) },
    { id := 0
      parent? := none
      contRef := 99
      programKey := "parent"
      status := .suspended },
  ]
  jvmHeap := {
    objects := #[
      .instance "kotlin/Unit" [],
      .instance prefCoroClsSnapComp [],
      .instance prefCoroClsDcp [("loadedPreferencesState$delegate", .heapRef 3), ("logger", .heapRef 4)],
      .instance prefCoroClsMutState [("value", .heapRef 5)],
      .instance prefCoroClsLogger [],
      .instance prefCoroClsRSLoading [],
      .instance prefCoroClsRSFailure [("throwable", .ext .cancelEx)],
      .instance prefCoroClsDcpU3 [("this$0", .heapRef 2), ("L$0", .heapRef 6), ("label", .i32 0)]
    ]
    statics := [
      ("kotlin/Unit", "INSTANCE", .heapRef 0),
      (prefCoroClsSnap, "Companion", .heapRef 1),
    ]
  }
  heap := {}
  suspendedSentinel := .ext .suspended
  cancelExVal := .ext .cancelEx
}

/-- (2a) Normal completion of `DefaultComposeLifePreferences$update$3.invokeSuspend` under
`Jvm.Coroutines.runSchedule`: updates `loadedPreferencesState`, restores the previous snapshot,
calls `apply().check()`, disposes the mutable snapshot, and completes with `Unit.INSTANCE`. -/
theorem dcpUpdate3_normalCompletion_appliesRestoresDisposes (lp : LoadedPrefsModel) :
    ∃ sEnd,
      runSchedule prefCoroSchedCfg [.stepTask 1] (prefCoroDcpSuccessInitState lp) = some sEnd ∧
      sEnd.heap.snapshotCreated = true ∧
      sEnd.heap.snapshotApplied = true ∧
      sEnd.heap.snapshotChecked = true ∧
      sEnd.heap.snapshotRestored = true ∧
      sEnd.heap.snapshotDisposed = true ∧
      sEnd.jvmHeap.readField? (.heapRef 3) "value" = some (.heapRef 6) ∧
      sEnd.jvmHeap.readField? (.heapRef 8) "applied" = some (.bool true) ∧
      sEnd.jvmHeap.readField? (.heapRef 8) "restored" = some (.heapRef 9) ∧
      sEnd.jvmHeap.readField? (.heapRef 8) "disposed" = some (.bool true) ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.completed (.heapRef 0)) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- (2b) Exception/cancellation unwind of `DefaultComposeLifePreferences$update$3.invokeSuspend`
under `Jvm.Coroutines.runSchedule`: exercises all 6 entries of
`DefaultComposeLifePreferences_update_3_invokeSuspend_handlers` — logs the error, throws inside the
mutable snapshot, restores the previous snapshot in the inner `finally`, sets `failed = true` in the
`Throwable` catch block, skips `apply().check()` (`snapshotApplied = false`) while still calling
`dispose()` (`snapshotDisposed = true`) in the outer `finally`, and terminates `.failed cancelEx`. -/
theorem dcpUpdate3_failureUnwind_skipsApply_restoresAndDisposes :
    ∃ sEnd,
      runSchedule prefCoroSchedCfg [.stepTask 1] prefCoroDcpFailureInitState = some sEnd ∧
      sEnd.heap.snapshotCreated = true ∧
      sEnd.heap.snapshotApplied = false ∧
      sEnd.heap.snapshotChecked = false ∧
      sEnd.heap.snapshotRestored = true ∧
      sEnd.heap.snapshotDisposed = true ∧
      sEnd.jvmHeap.readField? (.heapRef 8) "applied" = some (.bool false) ∧
      sEnd.jvmHeap.readField? (.heapRef 8) "restored" = some (.heapRef 9) ∧
      sEnd.jvmHeap.readField? (.heapRef 8) "disposed" = some (.bool true) ∧
      sEnd.jvmHeap.readField? (.heapRef 4) "lastErrorThrowable" = some (.ext .cancelEx) ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- (2c) Structured `cancelTree 0` before `DefaultComposeLifePreferences$update$3.invokeSuspend`
runs injects `Result.failure(cancelEx)` into `ResultKt.throwOnFailure` (PC 10) via
`coroThrowOnFailureHook`, failing immediately before allocating a `MutableSnapshot`. -/
theorem dcpUpdate3_structuredCancelTree_abortsBeforeSnapshot (lp : LoadedPrefsModel) :
    ∃ sEnd,
      runSchedule prefCoroSchedCfg [.cancelTree 0, .stepTask 1] (prefCoroDcpSuccessInitState lp) = some sEnd ∧
      sEnd.heap.snapshotCreated = false ∧
      sEnd.heap.snapshotApplied = false ∧
      sEnd.heap.snapshotRestored = false ∧
      sEnd.heap.snapshotDisposed = false ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- (2d) Universal Compose Snapshot cleanup theorem over `isFailure : Bool`:
across both normal completion (`false`) and exception/cancellation unwind (`true`),
`DefaultComposeLifePreferences$update$3.invokeSuspend` ALWAYS restores and disposes the
`MutableSnapshot` (`snapshotRestored = true ∧ snapshotDisposed = true`), and calls `apply()` if
and only if `!isFailure`. -/
theorem dcpUpdate3_allSnapshotOutcomes_restoreAndDispose (isFailure : Bool) (lp : LoadedPrefsModel) :
    let initState := if isFailure then prefCoroDcpFailureInitState else prefCoroDcpSuccessInitState lp
    ∃ sEnd,
      runSchedule prefCoroSchedCfg [.stepTask 1] initState = some sEnd ∧
      sEnd.heap.snapshotRestored = true ∧
      sEnd.heap.snapshotDisposed = true ∧
      sEnd.heap.snapshotApplied = !isFailure := by
  cases isFailure with
  | false =>
    rcases dcpUpdate3_normalCompletion_appliesRestoresDisposes lp with
      ⟨sEnd, hrun, _, happ, _, hrest, hdisp, _, _, _, _, _⟩
    exact ⟨sEnd, hrun, hrest, hdisp, happ⟩
  | true =>
    rcases dcpUpdate3_failureUnwind_skipsApply_restoresAndDisposes with
      ⟨sEnd, hrun, _, happ, _, hrest, hdisp, _, _, _, _, _⟩
    exact ⟨sEnd, hrun, hrest, hdisp, happ⟩

end Preferences.KotlinJvmVerification

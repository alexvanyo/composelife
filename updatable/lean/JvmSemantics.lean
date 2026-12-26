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

import Jvm
import models.UpdatableModel

namespace Updatable.JvmVerification

export Jvm (JvmInstr setLocal)

/-- Domain-specific JVM extension values for `:updatable`. -/
inductive UpdatableExt where
  | unit
  | coroutineSuspended
  | coroutineContext
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | blockFn (id : Nat)
  | mutex (id : Nat)
  | channel (id : Nat)
  | deferred (id : Nat)
  | job (id : Nat)
  | selectClause1 (channelId : Nat)
  | selectClause0 (deferredId : Nat)
  | isCompletedLambda
  | iter (id : Nat)
  | cancelEx
  | resultFailure (ex : UpdatableExt)
  | anyRef (tag : Nat)
  deriving Repr, Inhabited

/-- Auxiliary heap capturing coroutine mutexes, conflated tick channel, active push list,
launched block jobs, iterators, and `SelectImplementation` registrations. -/
structure UpdatableHeap where
  nextMutexId : Nat := 0
  lockedMutexes : List Nat := []
  mutexUnlockCount : Nat := 0
  mutexLockSuspends : Bool := false
  nextChannelId : Nat := 0
  channelCapacities : List (Nat × UInt32) := []
  tickPending : Bool := false
  channelSendSuspends : Bool := false
  nextPushId : Nat := 0
  nextListId : Nat := 0
  pushLists : List (Nat × List Nat) := []
  completedPushes : List Nat := []
  nextJobId : Nat := 0
  blockLaunchCount : Nat := 0
  blockCancelCount : Nat := 0
  pushCancelCount : Nat := 0
  blockInvokedCount : Nat := 0
  blockSuspends : Bool := true
  coroutineScopeSuspends : Bool := true
  cancelAndJoinSuspends : Bool := false
  selectSuspends : Bool := true
  selectCount : Nat := 0
  lastSelectOnReceive : Bool := false
  lastSelectOnJoinPushes : List Nat := []
  nextIterId : Nat := 0
  iters : List (Nat × List Nat) := []
  lastLaunchedBlockAddr : Option Nat := none
  lastCoroutineScopeFnAddr : Option Nat := none
  deriving Repr, Inhabited

abbrev UpdatableVal := Jvm.JvmVal UpdatableExt
abbrev UpdatableState := Jvm.JvmState UpdatableExt UpdatableHeap

def clsUpdatable : String := "com/alexvanyo/composelife/updatable/Updatable"
def clsPowerableUpdatable : String := "com/alexvanyo/composelife/updatable/PowerableUpdatable"
def clsPressCont : String := "com/alexvanyo/composelife/updatable/PowerableUpdatable$press$1"
def clsUpdateCont : String := "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$1"
def clsUpdateLoop : String := "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1"
def clsUpdateLaunchBlock : String :=
  "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$1$2"
def clsUpdateOnReceive : String :=
  "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$1"
def clsUpdateOnJoin : String :=
  "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$2$1"
def clsAppUpdatableBindings : String :=
  "com/alexvanyo/composelife/updatable/di/AppUpdatableBindings"
def clsUiUpdatableBindings : String :=
  "com/alexvanyo/composelife/updatable/di/UiUpdatableBindings"
def clsRefObjectRef : String := "kotlin/jvm/internal/Ref$ObjectRef"
def clsArrayList : String := "java/util/ArrayList"
def clsSelectImpl : String := "kotlinx/coroutines/selects/SelectImplementation"

def initUpdatableJvmState (slots : List (Nat × UpdatableVal))
    (hp : UpdatableHeap := {}) (jh : Jvm.JvmHeap UpdatableExt := {}) : UpdatableState :=
  Jvm.initJvmState slots (.i32 0) hp jh

/-- Helper: look up the push-id list for `ArrayList` id `lid`. -/
def UpdatableHeap.getPushList (hp : UpdatableHeap) (lid : Nat) : List Nat :=
  match hp.pushLists.find? (fun p => p.1 == lid) with
  | some (_, ps) => ps
  | none => []

/-- Helper: update the push-id list for `ArrayList` id `lid`. -/
def UpdatableHeap.setPushList (hp : UpdatableHeap) (lid : Nat) (ps : List Nat) : UpdatableHeap :=
  { hp with pushLists := (lid, ps) :: hp.pushLists.filter (fun p => p.1 != lid) }

/-- Helper: count non-completed pushes currently in list `lid`. -/
def UpdatableHeap.livePushCount (hp : UpdatableHeap) (lid : Nat) : Nat :=
  ((hp.getPushList lid).filter (fun pid => !hp.completedPushes.contains pid)).length

/-- Helper: check whether mutex `mid` is currently locked. -/
def UpdatableHeap.isMutexLocked (hp : UpdatableHeap) (mid : Nat) : Bool :=
  hp.lockedMutexes.contains mid

/-- Helper: mark mutex `mid` locked. -/
def UpdatableHeap.lockMutex (hp : UpdatableHeap) (mid : Nat) : UpdatableHeap :=
  if hp.lockedMutexes.contains mid then hp
  else { hp with lockedMutexes := mid :: hp.lockedMutexes }

/-- Helper: mark mutex `mid` unlocked and increment `mutexUnlockCount`. -/
def UpdatableHeap.unlockMutex (hp : UpdatableHeap) (mid : Nat) : UpdatableHeap :=
  { hp with
    lockedMutexes := hp.lockedMutexes.filter (fun m => m != mid)
    mutexUnlockCount := hp.mutexUnlockCount + 1 }

/-- Helper: mark push `pid` completed (cancelled) and increment `pushCancelCount`. -/
def UpdatableHeap.cancelPush (hp : UpdatableHeap) (pid : Nat) : UpdatableHeap :=
  { hp with
    completedPushes :=
      if hp.completedPushes.contains pid then hp.completedPushes else pid :: hp.completedPushes
    pushCancelCount := hp.pushCancelCount + 1 }

/-- Helper: look up iterator `iid` remaining push ids. -/
def UpdatableHeap.getIter (hp : UpdatableHeap) (iid : Nat) : List Nat :=
  match hp.iters.find? (fun p => p.1 == iid) with
  | some (_, ps) => ps
  | none => []

/-- Helper: update iterator `iid` remaining push ids. -/
def UpdatableHeap.setIter (hp : UpdatableHeap) (iid : Nat) (ps : List Nat) : UpdatableHeap :=
  { hp with iters := (iid, ps) :: hp.iters.filter (fun p => p.1 != iid) }

/-- Extract the integer `listId` from an `ArrayList` heap reference. -/
def getArrayListId? (jh : Jvm.JvmHeap UpdatableExt) (v : UpdatableVal) : Option Nat :=
  match jh.readField? v "listId" with
  | some (.i32 lid) => some lid.toNat
  | _ => none

def updatableIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable",
      "com/alexvanyo/composelife/updatable/Updatable"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$press$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$press$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$1$2",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$1$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$1$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$1",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$2$1",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$2$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$2$1",
      "kotlin/jvm/functions/Function1"
  | "java/util/ArrayList", "java/util/List"
  | "java/util/ArrayList", "java/util/Collection"
  | "java/util/ArrayList", "java/lang/Iterable"
  | "kotlinx/coroutines/selects/SelectImplementation", "kotlinx/coroutines/selects/SelectBuilder"
  | "java/util/concurrent/CancellationException", "java/lang/IllegalStateException"
  | "java/util/concurrent/CancellationException", "java/lang/RuntimeException"
  | "java/util/concurrent/CancellationException", "java/lang/Exception"
  | "java/util/concurrent/CancellationException", "java/lang/Throwable"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "kotlin/KotlinNothingValueException", "java/lang/RuntimeException"
  | "kotlin/KotlinNothingValueException", "java/lang/Exception"
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

def updatableCheckInstanceOf (cls : String) (v : UpdatableVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c ext =>
    match c, ext with
    | "kotlin/Unit", .unit => true
    | "kotlin/coroutines/CoroutineContext", .coroutineContext => true
    | "kotlinx/coroutines/CoroutineScope", .coroutineScope _ => true
    | "kotlin/coroutines/Continuation", .continuation _ => true
    | "kotlin/jvm/functions/Function1", .blockFn _ => true
    | "kotlin/jvm/functions/Function1", .isCompletedLambda => true
    | "kotlinx/coroutines/sync/Mutex", .mutex _ => true
    | "kotlinx/coroutines/channels/Channel", .channel _ => true
    | "kotlinx/coroutines/CompletableDeferred", .deferred _ => true
    | "kotlinx/coroutines/Deferred", .deferred _ => true
    | "kotlinx/coroutines/Job", .deferred _ => true
    | "kotlinx/coroutines/Job", .job _ => true
    | "kotlinx/coroutines/selects/SelectClause1", .selectClause1 _ => true
    | "kotlinx/coroutines/selects/SelectClause0", .selectClause0 _ => true
    | "java/util/Iterator", .iter _ => true
    | "java/util/concurrent/CancellationException", .cancelEx => true
    | "java/lang/Throwable", .cancelEx => true
    | "java/lang/Object", _ => true
    | _, _ => false) cls v

def updatableCheckCast (cls : String) (v : UpdatableVal) : Option UpdatableVal :=
  Jvm.defaultCheckCast (fun c ext =>
    match c, ext with
    | "kotlin/Unit", .unit => some (.ext ext)
    | "kotlin/coroutines/CoroutineContext", .coroutineContext => some (.ext ext)
    | "kotlinx/coroutines/CoroutineScope", .coroutineScope _ => some (.ext ext)
    | "kotlin/coroutines/Continuation", .continuation _ => some (.ext ext)
    | "kotlin/jvm/functions/Function1", .blockFn _ => some (.ext ext)
    | "kotlin/jvm/functions/Function1", .isCompletedLambda => some (.ext ext)
    | "kotlinx/coroutines/sync/Mutex", .mutex _ => some (.ext ext)
    | "kotlinx/coroutines/channels/Channel", .channel _ => some (.ext ext)
    | "kotlinx/coroutines/CompletableDeferred", .deferred _ => some (.ext ext)
    | "kotlinx/coroutines/Deferred", .deferred _ => some (.ext ext)
    | "kotlinx/coroutines/Job", .deferred _ => some (.ext ext)
    | "kotlinx/coroutines/Job", .job _ => some (.ext ext)
    | "kotlinx/coroutines/selects/SelectClause1", .selectClause1 _ => some (.ext ext)
    | "kotlinx/coroutines/selects/SelectClause0", .selectClause0 _ => some (.ext ext)
    | "java/util/Iterator", .iter _ => some (.ext ext)
    | "java/util/concurrent/CancellationException", .cancelEx => some (.ext ext)
    | "java/lang/Throwable", .cancelEx => some (.ext ext)
    | "java/lang/Object", _ => some (.ext ext)
    | _, _ => none) cls v

/-- Tiny sentinel-only reference equality on `UpdatableExt` (avoids large `DecidableEq` blowup). -/
def beqRefUpdatableExt : UpdatableExt → UpdatableExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, .unit | .unit, .coroutineSuspended => some false
  | .coroutineSuspended, .deferred _ | .deferred _, .coroutineSuspended => some false
  | .coroutineSuspended, .job _ | .job _, .coroutineSuspended => some false
  | .coroutineSuspended, .mutex _ | .mutex _, .coroutineSuspended => some false
  | .coroutineSuspended, .channel _ | .channel _, .coroutineSuspended => some false
  | .coroutineSuspended, .resultFailure _ | .resultFailure _, .coroutineSuspended => some false
  | .unit, .unit => some true
  | .deferred a, .deferred b => some (a == b)
  | .job a, .job b => some (a == b)
  | .mutex a, .mutex b => some (a == b)
  | .channel a, .channel b => some (a == b)
  | _, _ => none

def updatableExtDisjointFromHeap : UpdatableExt → Bool
  | .coroutineSuspended => true
  | _ => false

/-- Failure extractor for `Jvm.Coroutines.coroThrowOnFailureHook`. -/
def updatableExtractFailure? : UpdatableVal → Option UpdatableVal
  | .ext (.resultFailure ex) => some (.ext ex)
  | _ => none

/-- 2-level `invokespecial` dispatcher for `:updatable` base hooks. -/
def updatableStepInvokeSpecial (st : UpdatableState) (cls method desc : String) :
    Sum (Option UpdatableState) (Option UpdatableVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/lang/IllegalStateException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalStateException" _) =>
        let jh' := st.jvmHeap.writeField addr "message" (.str msg)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/KotlinNothingValueException" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlin/KotlinNothingValueException" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/ContinuationImpl" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/coroutines/Continuation;)V", _cont :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if updatableIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/ContinuationImpl" then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
    match method, desc, st.stack with
    | "<init>", "(ILkotlin/coroutines/Continuation;)V", _cont :: _arity :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if updatableIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/SuspendLambda" then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/jvm/internal/Ref$ObjectRef" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlin/jvm/internal/Ref$ObjectRef" _) =>
        let jh' := st.jvmHeap.writeField addr "element" .null
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/util/ArrayList" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/util/ArrayList" _) =>
        let lid := st.heap.nextListId
        let hp' := { st.heap.setPushList lid [] with nextListId := lid + 1 }
        let jh' := st.jvmHeap.writeField addr "listId" (.i32 lid.toUInt32)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlinx/coroutines/selects/SelectImplementation" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/coroutines/CoroutineContext;)V", _ctx :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlinx/coroutines/selects/SelectImplementation" _) =>
        let hp' := { st.heap with lastSelectOnReceive := false, lastSelectOnJoinPushes := [] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$press$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/updatable/PowerableUpdatable;Lkotlin/coroutines/Continuation;)V",
        _cont :: this0 :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/updatable/PowerableUpdatable$press$1" _) =>
        let jh' := st.jvmHeap.setFast addr (.instance clsPressCont
          [("this$0", this0), ("label", .i32 0), ("result", .ext .unit)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/updatable/PowerableUpdatable;Lkotlin/coroutines/Continuation;)V",
        _cont :: this0 :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$1" _) =>
        let jh' := st.jvmHeap.setFast addr (.instance clsUpdateCont
          [("this$0", this0), ("label", .i32 0), ("result", .ext .unit)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/updatable/PowerableUpdatable;Lkotlin/coroutines/Continuation;)V",
        _cont :: this0 :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1" _) =>
        let jh' := st.jvmHeap.setFast addr (.instance clsUpdateLoop
          [("this$0", this0), ("label", .i32 0)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$1$2" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/updatable/PowerableUpdatable;Lkotlin/coroutines/Continuation;)V",
        _cont :: this0 :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$1$2" _) =>
        let jh' := st.jvmHeap.setFast addr (.instance clsUpdateLaunchBlock
          [("this$0", this0), ("label", .i32 0)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/coroutines/Continuation;)V", _cont :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$1" _) =>
        let jh' := st.jvmHeap.setFast addr (.instance clsUpdateOnReceive [("label", .i32 0)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$2$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/coroutines/Continuation;)V", _cont :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/updatable/PowerableUpdatable$update$2$1$2$2$1" _) =>
        let jh' := st.jvmHeap.setFast addr (.instance clsUpdateOnJoin [("label", .i32 0)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokestatic` dispatcher for `:updatable` base hooks (short-circuiting hot coroutine
helpers via `Jvm.kotlinCoroStdStaticStep`). -/
def updatableStepInvokeStatic (st : UpdatableState) (cls method desc : String) :
    Sum (Option UpdatableState) (Option UpdatableVal) :=
  match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
  | some res => res
  | none =>
    match cls with
    | "kotlinx/coroutines/sync/MutexKt" =>
      match method, desc, st.stack with
      | "Mutex$default", "(ZILjava/lang/Object;)Lkotlinx/coroutines/sync/Mutex;",
          _marker :: _mask :: _locked :: rest =>
        let mid := st.heap.nextMutexId
        let hp' := { st.heap with nextMutexId := mid + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.mutex mid) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/channels/ChannelKt" =>
      match method, desc, st.stack with
      | "Channel$default",
          "(ILkotlinx/coroutines/channels/BufferOverflow;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Lkotlinx/coroutines/channels/Channel;",
          _marker :: _mask :: _onUndeliv :: _onOverflow :: .i32 cap :: rest =>
        let cid := st.heap.nextChannelId
        let hp' := { st.heap with
          nextChannelId := cid + 1
          channelCapacities := (cid, cap) :: st.heap.channelCapacities }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.channel cid) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/CompletableDeferredKt" =>
      match method, desc, st.stack with
      | "CompletableDeferred$default",
          "(Lkotlinx/coroutines/Job;ILjava/lang/Object;)Lkotlinx/coroutines/CompletableDeferred;",
          _marker :: _mask :: _parent :: rest =>
        let pid := st.heap.nextPushId
        let hp' := { st.heap with nextPushId := pid + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.deferred pid) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/CoroutineScopeKt" =>
      match method, desc, st.stack with
      | "coroutineScope", "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: fnVal :: rest =>
        let fnAddr? := match fnVal with | .heapRef a => some a | _ => none
        let ret : UpdatableVal :=
          if st.heap.coroutineScopeSuspends then .ext .coroutineSuspended else .ext .unit
        let hp' := { st.heap with lastCoroutineScopeFnAddr := fnAddr? }
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/DelayKt" =>
      match method, desc, st.stack with
      | "awaitCancellation", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;", _cont :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/Job" =>
      match method, desc, st.stack with
      | "cancel$default", "(Lkotlinx/coroutines/Job;Ljava/util/concurrent/CancellationException;ILjava/lang/Object;)V",
          _marker :: _mask :: _cause :: jobVal :: rest =>
        match jobVal with
        | .ext (.deferred pid) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := st.heap.cancelPush pid })
        | .ext (.job _) =>
          let hp' := { st.heap with blockCancelCount := st.heap.blockCancelCount + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _ => .inr none
      | _, _, _ => .inr none
    | "kotlinx/coroutines/JobKt" =>
      match method, desc, st.stack with
      | "cancelAndJoin", "(Lkotlinx/coroutines/Job;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: .ext (.job _) :: rest =>
        let hp' := { st.heap with blockCancelCount := st.heap.blockCancelCount + 1 }
        let ret : UpdatableVal :=
          if st.heap.cancelAndJoinSuspends then .ext .coroutineSuspended else .ext .unit
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/BuildersKt" =>
      match method, desc, st.stack with
      | "launch$default",
          "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/CoroutineContext;Lkotlinx/coroutines/CoroutineStart;Lkotlin/jvm/functions/Function2;ILjava/lang/Object;)Lkotlinx/coroutines/Job;",
          _marker :: _mask :: blockFn :: _start :: _ctx :: .ext (.coroutineScope _) :: rest =>
        let jid := st.heap.nextJobId
        let fnAddr? := match blockFn with | .heapRef a => some a | _ => none
        let hp' := { st.heap with
          nextJobId := jid + 1
          blockLaunchCount := st.heap.blockLaunchCount + 1
          lastLaunchedBlockAddr := fnAddr? }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.job jid) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "kotlin/collections/CollectionsKt" =>
      match method, desc, st.stack with
      | "removeAll", "(Ljava/util/List;Lkotlin/jvm/functions/Function1;)Z",
          .ext .isCompletedLambda :: listVal :: rest =>
        match getArrayListId? st.jvmHeap listVal with
        | some lid =>
          let cur := st.heap.getPushList lid
          let kept := cur.filter (fun pid => !st.heap.completedPushes.contains pid)
          let removed := kept.length != cur.length
          let hp' := st.heap.setPushList lid kept
          .inl (some { st with
            pc := st.pc + 1
            stack := .i32 (if removed then 1 else 0) :: rest
            heap := hp' })
        | none => .inr none
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/updatable/PowerableUpdatable" =>
      match method, desc, st.stack with
      | "access$getActivePushesMutex$p",
          "(Lcom/alexvanyo/composelife/updatable/PowerableUpdatable;)Lkotlinx/coroutines/sync/Mutex;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "activePushesMutex" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "access$getActivePushes$p",
          "(Lcom/alexvanyo/composelife/updatable/PowerableUpdatable;)Ljava/util/List;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "activePushes" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "access$getBlock$p",
          "(Lcom/alexvanyo/composelife/updatable/PowerableUpdatable;)Lkotlin/jvm/functions/Function1;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "block" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "access$getNewActivePushesTick$p",
          "(Lcom/alexvanyo/composelife/updatable/PowerableUpdatable;)Lkotlinx/coroutines/channels/Channel;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "newActivePushesTick" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | _ => .inr none

/-- 2-level `invokeinterface` dispatcher for `:updatable` base hooks. -/
def updatableStepInvokeInterface (st : UpdatableState) (cls method desc : String) :
    Sum (Option UpdatableState) (Option UpdatableVal) :=
  match cls with
  | "kotlinx/coroutines/sync/Mutex" =>
    match method, desc, st.stack with
    | "lock", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _owner :: .ext (.mutex mid) :: rest =>
      if st.heap.mutexLockSuspends then
        .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
      else
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext .unit :: rest
          heap := st.heap.lockMutex mid })
    | "unlock", "(Ljava/lang/Object;)V", _owner :: .ext (.mutex mid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := st.heap.unlockMutex mid })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/channels/Channel" =>
    match method, desc, st.stack with
    | "send", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _elem :: .ext (.channel _) :: rest =>
      let hp' := { st.heap with tickPending := true }
      let ret : UpdatableVal :=
        if st.heap.channelSendSuspends then .ext .coroutineSuspended else .ext .unit
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | "getOnReceive", "()Lkotlinx/coroutines/selects/SelectClause1;", .ext (.channel cid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.selectClause1 cid) :: rest })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/Deferred" =>
    match method, desc, st.stack with
    | "isCompleted", "()Z", .ext (.deferred pid) :: rest =>
      let done := st.heap.completedPushes.contains pid
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if done then 1 else 0) :: rest })
    | "getOnJoin", "()Lkotlinx/coroutines/selects/SelectClause0;", .ext (.deferred pid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.selectClause0 pid) :: rest })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/selects/SelectBuilder" =>
    match method, desc, st.stack with
    | "invoke", "(Lkotlinx/coroutines/selects/SelectClause1;Lkotlin/jvm/functions/Function2;)V",
        _block :: .ext (.selectClause1 _) :: .heapRef _ :: rest =>
      let hp' := { st.heap with lastSelectOnReceive := true }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "invoke", "(Lkotlinx/coroutines/selects/SelectClause0;Lkotlin/jvm/functions/Function1;)V",
        _block :: .ext (.selectClause0 pid) :: .heapRef _ :: rest =>
      let hp' := { st.heap with lastSelectOnJoinPushes := st.heap.lastSelectOnJoinPushes ++ [pid] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "kotlin/coroutines/Continuation" =>
    match method, desc, st.stack with
    | "getContext", "()Lkotlin/coroutines/CoroutineContext;", _cont :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineContext :: rest })
    | _, _, _ => .inr none
  | "kotlin/jvm/functions/Function1" =>
    match method, desc, st.stack with
    | "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;", _arg :: .ext (.blockFn _) :: rest =>
      let hp' := { st.heap with blockInvokedCount := st.heap.blockInvokedCount + 1 }
      let ret : UpdatableVal :=
        if st.heap.blockSuspends then .ext .coroutineSuspended else .ext .unit
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "java/util/List" =>
    match method, desc, st.stack with
    | "isEmpty", "()Z", listVal :: rest =>
      match getArrayListId? st.jvmHeap listVal with
      | some lid =>
        let empty := (st.heap.getPushList lid).isEmpty
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if empty then 1 else 0) :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "java/util/Collection" =>
    match method, desc, st.stack with
    | "add", "(Ljava/lang/Object;)Z", .ext (.deferred pid) :: listVal :: rest =>
      match getArrayListId? st.jvmHeap listVal with
      | some lid =>
        let cur := st.heap.getPushList lid
        let hp' := st.heap.setPushList lid (cur ++ [pid])
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := hp' })
      | none => .inr none
    | _, _, _ => .inr none
  | "java/lang/Iterable" =>
    match method, desc, st.stack with
    | "iterator", "()Ljava/util/Iterator;", listVal :: rest =>
      match getArrayListId? st.jvmHeap listVal with
      | some lid =>
        let iid := st.heap.nextIterId
        let elems := st.heap.getPushList lid
        let hp' := { st.heap.setIter iid elems with nextIterId := iid + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.iter iid) :: rest, heap := hp' })
      | none => .inr none
    | _, _, _ => .inr none
  | "java/util/Iterator" =>
    match method, desc, st.stack with
    | "hasNext", "()Z", .ext (.iter iid) :: rest =>
      let has := !(st.heap.getIter iid).isEmpty
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if has then 1 else 0) :: rest })
    | "next", "()Ljava/lang/Object;", .ext (.iter iid) :: rest =>
      match st.heap.getIter iid with
      | pid :: tl =>
        let hp' := st.heap.setIter iid tl
        .inl (some { st with pc := st.pc + 1, stack := .ext (.deferred pid) :: rest, heap := hp' })
      | [] => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokevirtual` dispatcher for `:updatable` base hooks. -/
def updatableStepInvokeVirtual (st : UpdatableState) (cls method desc : String) :
    Sum (Option UpdatableState) (Option UpdatableVal) :=
  match cls with
  | "kotlinx/coroutines/selects/SelectImplementation" =>
    match method, desc, st.stack with
    | "doSelect", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .heapRef _ :: rest =>
      let hp' := { st.heap with selectCount := st.heap.selectCount + 1, tickPending := false }
      let ret : UpdatableVal :=
        if st.heap.selectSuspends then .ext .coroutineSuspended else .ext .unit
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Non-recursive base hooks for `:updatable` leaf operations. -/
def updatableBaseHooks : Jvm.JvmHooks UpdatableExt UpdatableHeap where
  isSubtypeOf := updatableIsSubtypeOf
  checkInstanceOf := updatableCheckInstanceOf
  checkCast := updatableCheckCast
  beqRefExt := beqRefUpdatableExt
  extDisjointFromHeap := updatableExtDisjointFromHeap
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unit)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := updatableStepInvokeSpecial
  stepInvokeStatic := updatableStepInvokeStatic
  stepInvokeInterface := updatableStepInvokeInterface
  stepInvokeVirtual := updatableStepInvokeVirtual
  stepInvokeDynamic st _bsm _name _desc :=
    Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext .isCompletedLambda)

end Updatable.JvmVerification

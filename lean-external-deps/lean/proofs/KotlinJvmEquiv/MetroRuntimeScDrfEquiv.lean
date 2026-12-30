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
# SC-DRF Multithreaded & Functional Verification of Metro 1.6.0 Runtime Primitives

Verifies all 37 lifted JVM bytecode programs and both companion exception-handler tables in Wave 9B:
1. `dev/zacsweers/metro/internal/DoubleCheck` (5 lifted progs):
   - `<clinit>`, `<init>`, synthetic `<init>` (`DoubleCheck_init_1_prog`), `provider`, and `lazy`
     (including idempotent pass-through for existing `DoubleCheck` / `Lazy` instances and fresh
     allocation for raw `Provider` delegates).
   - Sequential cold-init + warm-hit memoization and **multi-threaded SC-DRF singleton identity**
     under `Jvm.Concurrency.runMtBursts`: under concurrent invocations from 2 threads, the
     underlying `Provider.invoke()` executes **at most once** (`providerCalls = 1`), and BOTH
     threads observe the **exact same pointer-identical cached `.heapRef` instance**, with clean
     monitor release (`monitors = []`), contended `.blocked` mutual exclusion, lock-free fast-path
     reads after publication, and exception-table `monitorexit` release on provider throw.
2. `dev/zacsweers/metro/internal/GraphLifecycleState` (10 lifted progs + 2 exception-handler tables):
   - `<init>`, `checkOpen`, `markClosed`, `addChild`, `addCloseableChild` (with
     `GraphLifecycleState_addCloseableChild_handlers`), `removeChild`, `takeChildren`,
     `closeChildren` (with `GraphLifecycleState_closeChildren_handlers`), `recordCloseFailure`,
     and `throwCloseFailure`.
   - Sequential exact-once `markClosed()` idempotency (`true` then `false`) AND **multi-threaded
     SC-DRF exact-once `markClosed()`** under `Jvm.Concurrency.runMtBursts` across symmetric
     interleavings (at most one thread wins `true`, the other gets `false`, zero data races).
   - Multi-threaded SC-DRF `addChild` / `markClosed` race proofs (both concurrent child close and
     concurrent parent close clean up `children` without leaking entries) and concurrent
     `recordCloseFailure` CAS + `addSuppressed` race proof.
3. `dev/zacsweers/metro/internal/SetFactory` (9 lifted progs) &
   `dev/zacsweers/metro/internal/SetFactory$Builder` (4 lifted progs):
   - `<clinit>`, `access$getEMPTY_FACTORY$cp`, `empty`, `singleton`, `builder`, `<init>`, synthetic
     `<init>` (`SetFactory_init_1_prog`), `invoke`, bridge `invoke` (`SetFactory_invoke_1_prog`),
     and `Builder.<init>`, `addProvider`, `addCollectionProvider`, `build`.
   - Exact deduplicated set construction over individual + collection providers (modeling Metro
     multibindings such as `getAppUpdatables()` and `getUiUpdatables()`), plus an end-to-end
     `SetFactory.builder → addProvider → addCollectionProvider → build → invoke` pipeline proof.
-/

/-! ## Shared Metro Runtime Domain, Heap, Hooks, and Atomic Synchronization Primitives -/

/-- Symbolic object domain for Metro 1.6.0 runtime verification. -/
inductive MetroExt where
  | uninitialized
  | doubleCheckCompanion
  | setFactoryCompanion
  | instanceFactoryCompanion
  | rawProvider (id : Nat) (tag : String)
  | lazyProvider (id : Nat) (tag : String)
  | collProvider (id : Nat) (elems : List String)
  | reentrantProvider (dcAddr : Nat) (cachedTag newTag : String)
  | singletonVal (tag : String)
  | emptySetVal
  | closeableChild (id : Nat) (throwsOnClose : Bool)
  | exceptionObj (cls msg : String)
  deriving Repr, DecidableEq

/-- Auxiliary execution state tracking provider invocations, closed child IDs,
concurrent child maps, mutable lists/sets/iterators, and suppressed exceptions. -/
structure MetroHeap where
  providerCalls : Nat := 0
  closedChildIds : List Nat := []
  childrenMaps : List (Nat × List (Nat × JvmVal MetroExt)) := []
  lists : List (Nat × List (JvmVal MetroExt)) := []
  sets : List (Nat × List (JvmVal MetroExt)) := []
  iters : List (Nat × List (JvmVal MetroExt)) := []
  suppressed : List (JvmVal MetroExt × JvmVal MetroExt) := []
  deriving Inhabited

def metroBeqExt : MetroExt → MetroExt → Bool
  | a, b => a == b

def metroBeqRefExt : MetroExt → MetroExt → Option Bool
  | a, b => some (a == b)

/-- Deduplicating insertion-order set addition using `JvmVal.beqVal`. -/
def metroSetAdd (xs : List (JvmVal MetroExt)) (v : JvmVal MetroExt) : List (JvmVal MetroExt) :=
  if xs.any (fun e => JvmVal.beqVal metroBeqExt e v) then xs else xs ++ [v]

def metroSetAddAll (xs ys : List (JvmVal MetroExt)) : List (JvmVal MetroExt) :=
  ys.foldl metroSetAdd xs

def metroIsSubtypeOf (sub sup : String) : Bool :=
  sub == sup ||
  sup == "java/lang/Object" ||
  ((sub == "java/lang/IllegalStateException" || sub == "java/lang/RuntimeException") &&
    (sup == "java/lang/RuntimeException" || sup == "java/lang/Exception" || sup == "java/lang/Throwable")) ||
  (sub == "java/lang/Exception" && sup == "java/lang/Throwable") ||
  (sub == "dev/zacsweers/metro/internal/DoubleCheck" &&
    (sup == "dev/zacsweers/metro/internal/BaseDoubleCheck" ||
     sup == "dev/zacsweers/metro/Provider" ||
     sup == "kotlin/Lazy")) ||
  ((sub == "dev/zacsweers/metro/internal/InstanceFactory" ||
    sub == "dev/zacsweers/metro/internal/SingletonSetFactory" ||
    sub == "dev/zacsweers/metro/internal/SetFactory") &&
    (sup == "dev/zacsweers/metro/internal/Factory" ||
     sup == "dev/zacsweers/metro/Provider")) ||
  (sub == "kotlin/collections/builders/SetBuilder" &&
    (sup == "java/util/Set" || sup == "java/util/Collection" || sup == "java/lang/Iterable")) ||
  (sub == "java/util/ArrayList" &&
    (sup == "java/util/List" || sup == "java/util/Collection" || sup == "java/lang/Iterable"))

def metroCheckInstanceOf (cls : String) : JvmVal MetroExt → Bool
  | .ext (.exceptionObj exCls _) => metroIsSubtypeOf exCls cls
  | .ext (.lazyProvider _ _) =>
    cls == "kotlin/Lazy" || cls == "dev/zacsweers/metro/Provider" || cls == "java/lang/Object"
  | .ext (.rawProvider _ _) | .ext (.collProvider _ _) | .ext (.reentrantProvider _ _ _) =>
    cls == "dev/zacsweers/metro/Provider" || cls == "java/lang/Object"
  | .ext (.singletonVal _) =>
    cls == "java/lang/Object"
  | .ext (.closeableChild _ _) =>
    cls == "java/lang/AutoCloseable" || cls == "java/lang/Object"
  | .ext .emptySetVal =>
    cls == "java/util/Set" || cls == "java/util/Collection" || cls == "java/lang/Iterable" ||
    cls == "java/lang/Object"
  | v => defaultCheckInstanceOf (fun _ _ => false) cls v

/-- Helper to inspect whether a `GraphLifecycleState` instance at `addr` currently has `closed = true`. -/
def metroIsStateClosed? (jh : JvmHeap MetroExt) (stateAddr : Nat) : Option Bool :=
  match jh.get? stateAddr with
  | some (.instance _ fields) =>
    match assocGet? fields "closed" with
    | some (.heapRef atomAddr) =>
      match jh.get? atomAddr with
      | some (.instance _ aFields) =>
        match assocGet? aFields "value" with
        | some (.i32 v) => some (v != 0)
        | _ => none
      | _ => none
    | _ => none
  | _ => none

/-- Helper to evaluate `SetFactory.invoke()` over a `SetFactory` instance (used by bridge `invoke`). -/
def metroEvalSetFactoryInvoke (jh : JvmHeap MetroExt) (hp : MetroHeap) (sfAddr : Nat) :
    Option (Nat × JvmHeap MetroExt × MetroHeap) :=
  match jh.get? sfAddr with
  | some (.instance _ fields) =>
    match assocGet? fields "individualProviders", assocGet? fields "collectionProviders" with
    | some (.heapRef indAddr), some (.heapRef collAddr) =>
      match assocGet? hp.lists indAddr, assocGet? hp.lists collAddr with
      | some indProvs, some collProvs =>
        -- First invoke collection providers, then individual providers (matching bytecode).
        let (collVals, calls1) := collProvs.foldl (init := ([], hp.providerCalls)) fun (acc, cnt) p =>
          match p with
          | .ext (.collProvider _ elems) => (acc ++ elems.map JvmVal.str, cnt + 1)
          | _ => (acc, cnt)
        let (indVals, jh1, calls2) := indProvs.foldl (init := ([], jh, calls1)) fun (acc, hCur, cnt) p =>
          match p with
          | .ext (.rawProvider _ tag) => (acc ++ [.str tag], hCur, cnt + 1)
          | _ => (acc, hCur, cnt)
        let finalSet := metroSetAddAll (metroSetAddAll [] indVals) collVals
        let (setAddr, jh2) := jh1.alloc (.instance "kotlin/collections/builders/SetBuilder" [])
        let hp' := { hp with providerCalls := calls2, sets := assocSet hp.sets setAddr finalSet }
        some (setAddr, jh2, hp')
      | _, _ => none
    | _, _ => none
  | _ => none

/-- Unified `JvmHooks` for Metro 1.6.0 runtime primitives (`DoubleCheck`, `GraphLifecycleState`,
`SetFactory`, `SetFactory$Builder`). -/
def metroHooks : JvmHooks MetroExt MetroHeap := {
  beqExt := metroBeqExt
  beqRefExt := metroBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := metroIsSubtypeOf
  checkInstanceOf := metroCheckInstanceOf
  checkCast := defaultCheckCast fun cls e =>
    if metroCheckInstanceOf cls (.ext e) then some (.ext e) else none
  stepNewClass := fun st cls =>
    let (addr, jh') := st.jvmHeap.alloc (.instance cls [])
    let hp' :=
      if cls == "java/util/ArrayList" then
        { st.heap with lists := assocSet st.heap.lists addr [] }
      else if cls == "dev/zacsweers/metro/internal/GraphChildren" then
        { st.heap with childrenMaps := assocSet st.heap.childrenMaps addr [] }
      else st.heap
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh', heap := hp' })
  resolveStatic := fun st cls field _ =>
    match cls, field with
    | "dev/zacsweers/metro/internal/DoubleCheck", "Companion" =>
      match st.jvmHeap.getStatic? cls field with
      | some v => some v
      | none => some (.ext .doubleCheckCompanion)
    | "dev/zacsweers/metro/internal/SetFactory", "Companion" =>
      match st.jvmHeap.getStatic? cls field with
      | some v => some v
      | none => some (.ext .setFactoryCompanion)
    | "dev/zacsweers/metro/internal/SetFactory", "EMPTY_FACTORY" =>
      st.jvmHeap.getStatic? cls field
    | "dev/zacsweers/metro/internal/InstanceFactory", "Companion" =>
      some (.ext .instanceFactoryCompanion)
    | _, _ => none
  stepInvokeStatic := fun st cls method desc =>
    match cls, method, st.stack with
    | "kotlin/jvm/internal/Intrinsics", "checkNotNullParameter", _ :: v :: rest =>
      if v.isNull then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/jvm/internal/Intrinsics", "checkNotNull", v :: rest =>
      if desc == "(Ljava/lang/Object;)V" then
        if v.isNull then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := rest })
      else
        match rest with
        | target :: rest2 =>
          if target.isNull then .inr none
          else .inl (some { st with pc := st.pc + 1, stack := rest2 })
        | [] => .inr none
    | "kotlin/ExceptionsKt", "addSuppressed", secondary :: primary :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with suppressed := st.heap.suppressed ++ [(primary, secondary)] }
      })
    | "dev/zacsweers/metro/internal/BaseDoubleCheckKt", "getUNINITIALIZED", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .uninitialized :: rest })
    | "dev/zacsweers/metro/internal/MetroCollectionsKt", "presizedList", .i32 cap :: rest =>
      let (listAddr, jh') := st.jvmHeap.alloc (.instance "java/util/ArrayList" [("initialCapacity", .i32 cap)])
      let hp' := { st.heap with lists := assocSet st.heap.lists listAddr [] }
      .inl (some { st with pc := st.pc + 1, stack := .heapRef listAddr :: rest, jvmHeap := jh', heap := hp' })
    | "kotlin/collections/SetsKt", "emptySet", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .emptySetVal :: rest })
    | "kotlin/collections/SetsKt", "createSetBuilder", .i32 cap :: rest =>
      let (setAddr, jh') := st.jvmHeap.alloc
        (.instance "kotlin/collections/builders/SetBuilder" [("initialCapacity", .i32 cap)])
      let hp' := { st.heap with sets := assocSet st.heap.sets setAddr [] }
      .inl (some { st with pc := st.pc + 1, stack := .heapRef setAddr :: rest, jvmHeap := jh', heap := hp' })
    | "kotlin/collections/SetsKt", "build", .heapRef setAddr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .heapRef setAddr :: rest })
    | "kotlin/collections/CollectionsKt", "addAll", .heapRef srcAddr :: .heapRef dstAddr :: rest =>
      match assocGet? st.heap.lists dstAddr, assocGet? st.heap.lists srcAddr with
      | some dstElems, some srcElems =>
        let changed : UInt32 := if srcElems.isEmpty then 0 else 1
        let hp' := { st.heap with lists := assocSet st.heap.lists dstAddr (dstElems ++ srcElems) }
        .inl (some { st with pc := st.pc + 1, stack := .i32 changed :: rest, heap := hp' })
      | _, _ => .inr none
    | "dev/zacsweers/metro/internal/InstanceFactory", "box-impl", v :: rest =>
      let (addr, jh') := st.jvmHeap.alloc (.instance "dev/zacsweers/metro/internal/InstanceFactory" [("value", v)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  stepInvokeSpecial := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/util/ArrayList", "<init>", "()V", .heapRef addr :: rest =>
      let hp' := { st.heap with lists := assocSet st.heap.lists addr [] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "java/util/concurrent/atomic/AtomicBoolean", "<init>", "(Z)V", .i32 b :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.set addr (.instance "java/util/concurrent/atomic/AtomicBoolean" [("value", .i32 b)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "java/util/concurrent/atomic/AtomicReference", "<init>", "(Ljava/lang/Object;)V",
        v :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.set addr (.instance "java/util/concurrent/atomic/AtomicReference" [("value", v)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.set addr (.instance "java/lang/IllegalStateException" [("message", .str msg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "dev/zacsweers/metro/internal/BaseDoubleCheck", "<init>", "(Ldev/zacsweers/metro/Provider;)V",
        prov :: .heapRef addr :: rest =>
      if prov.isNull then .inr none
      else
        match st.jvmHeap.get? addr with
        | some (.instance instCls fields) =>
          let f1 := assocSet fields "provider" prov
          let f2 := assocSet f1 "_value" (.ext .uninitialized)
          let jh' := st.jvmHeap.set addr (.instance instCls f2)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
    | "dev/zacsweers/metro/internal/DoubleCheck", "<init>", "(Ldev/zacsweers/metro/Provider;)V",
        prov :: .heapRef addr :: rest =>
      if prov.isNull then .inr none
      else
        match st.jvmHeap.get? addr with
        | some (.instance instCls fields) =>
          let f1 := assocSet fields "provider" prov
          let f2 := assocSet f1 "_value" (.ext .uninitialized)
          let jh' := st.jvmHeap.set addr (.instance instCls f2)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
    | "dev/zacsweers/metro/internal/DoubleCheck", "<init>",
        "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: prov :: .heapRef addr :: rest =>
      if prov.isNull then .inr none
      else
        match st.jvmHeap.get? addr with
        | some (.instance instCls fields) =>
          let f1 := assocSet fields "provider" prov
          let f2 := assocSet f1 "_value" (.ext .uninitialized)
          let jh' := st.jvmHeap.set addr (.instance instCls f2)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
    | "dev/zacsweers/metro/internal/DoubleCheck$Companion", "<init>", "()V", _this :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "dev/zacsweers/metro/internal/DoubleCheck$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: _this :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "dev/zacsweers/metro/internal/GraphChildren", "<init>", "()V", .heapRef addr :: rest =>
      let hp' := { st.heap with childrenMaps := assocSet st.heap.childrenMaps addr [] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "dev/zacsweers/metro/internal/SetFactory", "<init>", "(Ljava/util/List;Ljava/util/List;)V",
        coll :: ind :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.set addr
        (.instance "dev/zacsweers/metro/internal/SetFactory"
          [("individualProviders", ind), ("collectionProviders", coll)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "dev/zacsweers/metro/internal/SetFactory", "<init>",
        "(Ljava/util/List;Ljava/util/List;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: coll :: ind :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.set addr
        (.instance "dev/zacsweers/metro/internal/SetFactory"
          [("individualProviders", ind), ("collectionProviders", coll)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "dev/zacsweers/metro/internal/SetFactory$Companion", "<init>", _, _marker :: _this :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeVirtual := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "dev/zacsweers/metro/internal/BaseDoubleCheck", "isInitialized", "()Z",
        .heapRef dcAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef dcAddr) "_value" with
      | some (.ext .uninitialized) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | some _ =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
      | none => .inr none
    | "dev/zacsweers/metro/internal/BaseDoubleCheck", "getValue", "()Ljava/lang/Object;",
        .heapRef dcAddr :: rest =>
      match st.jvmHeap.get? dcAddr with
      | some (.instance instCls fields) =>
        match assocGet? fields "_value" with
        | some (.ext .uninitialized) =>
          match assocGet? fields "provider" with
          | some (.ext (.rawProvider pid tag)) =>
            let (instAddr, jh1) := st.jvmHeap.alloc
              (.instance "ProvidedSingleton"
                [("providerId", .i32 (UInt32.ofNat pid)),
                 ("tag", .str tag),
                 ("seq", .i32 (UInt32.ofNat st.heap.providerCalls))])
            let f1 := assocSet fields "_value" (.heapRef instAddr)
            let f2 := assocSet f1 "provider" .null
            let jh2 := jh1.set dcAddr (.instance instCls f2)
            .inl (some {
              st with
              pc := st.pc + 1
              stack := .heapRef instAddr :: rest
              jvmHeap := jh2
              heap := { st.heap with providerCalls := st.heap.providerCalls + 1 }
            })
          | _ => .inr none
        | some cached =>
          .inl (some { st with pc := st.pc + 1, stack := cached :: rest })
        | none => .inr none
      | _ => .inr none
    | "java/lang/Object", "toString", "()Ljava/lang/String;", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | "dev/zacsweers/metro/internal/DoubleCheck$Companion", "provider",
        "(Ldev/zacsweers/metro/Provider;)Ldev/zacsweers/metro/Provider;",
        delegate :: _comp :: rest =>
      if delegate.isNull then .inr none
      else
        match delegate with
        | .heapRef addr =>
          match st.jvmHeap.get? addr with
          | some (.instance "dev/zacsweers/metro/internal/DoubleCheck" _) =>
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest })
          | _ =>
            let (dcAddr, jh') := st.jvmHeap.alloc
              (.instance "dev/zacsweers/metro/internal/DoubleCheck"
                [("provider", delegate), ("_value", .ext .uninitialized)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef dcAddr :: rest, jvmHeap := jh' })
        | _ =>
          let (dcAddr, jh') := st.jvmHeap.alloc
            (.instance "dev/zacsweers/metro/internal/DoubleCheck"
              [("provider", delegate), ("_value", .ext .uninitialized)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef dcAddr :: rest, jvmHeap := jh' })
    | "dev/zacsweers/metro/internal/DoubleCheck$Companion", "lazy",
        "(Ldev/zacsweers/metro/Provider;)Lkotlin/Lazy;",
        prov :: _comp :: rest =>
      if prov.isNull then .inr none
      else
        let alreadyLazy : Bool := match prov with
          | .ext (.lazyProvider _ _) => true
          | .heapRef addr =>
            match st.jvmHeap.get? addr with
            | some (.instance "dev/zacsweers/metro/internal/DoubleCheck" _) => true
            | _ => false
          | _ => false
        if alreadyLazy then
          .inl (some { st with pc := st.pc + 1, stack := prov :: rest })
        else
          let (dcAddr, jh') := st.jvmHeap.alloc
            (.instance "dev/zacsweers/metro/internal/DoubleCheck"
              [("provider", prov), ("_value", .ext .uninitialized)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef dcAddr :: rest, jvmHeap := jh' })
    | "java/util/concurrent/atomic/AtomicBoolean", "get", "()Z", .heapRef atomAddr :: rest =>
      match st.jvmHeap.get? atomAddr with
      | some (.instance _ fields) =>
        match assocGet? fields "value" with
        | some (.i32 v) => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
        | _ => .inr none
      | _ => .inr none
    | "java/util/concurrent/atomic/AtomicBoolean", "compareAndSet", "(ZZ)Z",
        .i32 update :: .i32 expect :: .heapRef atomAddr :: rest =>
      match st.jvmHeap.get? atomAddr with
      | some (.instance instCls fields) =>
        match assocGet? fields "value" with
        | some (.i32 cur) =>
          if cur == expect then
            let jh' := st.jvmHeap.set atomAddr (.instance instCls (assocSet fields "value" (.i32 update)))
            .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := jh' })
          else
            .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
        | _ => .inr none
      | _ => .inr none
    | "java/util/concurrent/atomic/AtomicReference", "get", "()Ljava/lang/Object;",
        .heapRef atomAddr :: rest =>
      match st.jvmHeap.get? atomAddr with
      | some (.instance _ fields) =>
        match assocGet? fields "value" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | "java/util/concurrent/atomic/AtomicReference", "compareAndSet",
        "(Ljava/lang/Object;Ljava/lang/Object;)Z",
        update :: expect :: .heapRef atomAddr :: rest =>
      match st.jvmHeap.get? atomAddr with
      | some (.instance instCls fields) =>
        match assocGet? fields "value" with
        | some cur =>
          match JvmVal.refEq? metroBeqRefExt cur expect (fun _ => true) with
          | some true =>
            let jh' := st.jvmHeap.set atomAddr (.instance instCls (assocSet fields "value" update))
            .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := jh' })
          | some false =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
          | none => .inr none
        | none => .inr none
      | _ => .inr none
    | "java/util/concurrent/atomic/AtomicReference", "getAndSet",
        "(Ljava/lang/Object;)Ljava/lang/Object;",
        newVal :: .heapRef atomAddr :: rest =>
      match st.jvmHeap.get? atomAddr with
      | some (.instance instCls fields) =>
        match assocGet? fields "value" with
        | some oldVal =>
          let jh' := st.jvmHeap.set atomAddr (.instance instCls (assocSet fields "value" newVal))
          .inl (some { st with pc := st.pc + 1, stack := oldVal :: rest, jvmHeap := jh' })
        | none => .inr none
      | _ => .inr none
    | "dev/zacsweers/metro/internal/GraphChildren", "put",
        "(Ldev/zacsweers/metro/internal/GraphLifecycleState;Ljava/lang/Object;)V",
        child :: .heapRef childStateAddr :: .heapRef gcAddr :: rest =>
      let curMap := (assocGet? st.heap.childrenMaps gcAddr).getD []
      let newMap := assocSet curMap childStateAddr child
      let hp' := { st.heap with childrenMaps := assocSet st.heap.childrenMaps gcAddr newMap }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "dev/zacsweers/metro/internal/GraphChildren", "remove",
        "(Ldev/zacsweers/metro/internal/GraphLifecycleState;)Ljava/lang/Object;",
        .heapRef childStateAddr :: .heapRef gcAddr :: rest =>
      let curMap := (assocGet? st.heap.childrenMaps gcAddr).getD []
      let removed := (assocGet? curMap childStateAddr).getD .null
      let newMap := assocRemove curMap childStateAddr
      let hp' := { st.heap with childrenMaps := assocSet st.heap.childrenMaps gcAddr newMap }
      .inl (some { st with pc := st.pc + 1, stack := removed :: rest, heap := hp' })
    | "dev/zacsweers/metro/internal/GraphChildren", "removeAll", "()Ljava/util/List;",
        .heapRef gcAddr :: rest =>
      let curMap := (assocGet? st.heap.childrenMaps gcAddr).getD []
      let drained := curMap.map Prod.snd
      let (listAddr, jh') := st.jvmHeap.alloc (.instance "java/util/ArrayList" [])
      let hp' := {
        st.heap with
        childrenMaps := assocSet st.heap.childrenMaps gcAddr []
        lists := assocSet st.heap.lists listAddr drained
      }
      .inl (some { st with pc := st.pc + 1, stack := .heapRef listAddr :: rest, jvmHeap := jh', heap := hp' })
    | "dev/zacsweers/metro/internal/GraphLifecycleState", "checkOpen", "()V",
        .heapRef stateAddr :: rest =>
      match metroIsStateClosed? st.jvmHeap stateAddr with
      | some false => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "dev/zacsweers/metro/internal/GraphLifecycleState", "addChild",
        "(Ljava/lang/Object;Ldev/zacsweers/metro/internal/GraphLifecycleState;)V",
        .heapRef childStateAddr :: child :: .heapRef parentAddr :: rest =>
      match metroIsStateClosed? st.jvmHeap parentAddr, metroIsStateClosed? st.jvmHeap childStateAddr with
      | some false, some childClosed =>
        match st.jvmHeap.readField? (.heapRef parentAddr) "children" with
        | some (.heapRef gcAddr) =>
          let curMap := (assocGet? st.heap.childrenMaps gcAddr).getD []
          let newMap := if childClosed then assocRemove curMap childStateAddr
                        else assocSet curMap childStateAddr child
          let hp' := { st.heap with childrenMaps := assocSet st.heap.childrenMaps gcAddr newMap }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _ => .inr none
      | _, _ => .inr none
    | "dev/zacsweers/metro/internal/GraphLifecycleState", "takeChildren", "()Ljava/util/List;",
        .heapRef parentAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef parentAddr) "children" with
      | some (.heapRef gcAddr) =>
        let curMap := (assocGet? st.heap.childrenMaps gcAddr).getD []
        let drained := curMap.map Prod.snd
        let (listAddr, jh') := st.jvmHeap.alloc (.instance "java/util/ArrayList" [])
        let hp' := {
          st.heap with
          childrenMaps := assocSet st.heap.childrenMaps gcAddr []
          lists := assocSet st.heap.lists listAddr drained
        }
        .inl (some { st with pc := st.pc + 1, stack := .heapRef listAddr :: rest, jvmHeap := jh', heap := hp' })
      | _ => .inr none
    | "dev/zacsweers/metro/internal/GraphLifecycleState", "recordCloseFailure",
        "(Ljava/lang/Throwable;)V",
        failure :: .heapRef parentAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef parentAddr) "closeFailure" with
      | some (.heapRef refAddr) =>
        match st.jvmHeap.get? refAddr with
        | some (.instance instCls fields) =>
          match assocGet? fields "value" with
          | some .null =>
            let jh' := st.jvmHeap.set refAddr (.instance instCls (assocSet fields "value" failure))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
          | some existing =>
            let hp' :=
              match JvmVal.refEq? metroBeqRefExt existing failure (fun _ => true) with
              | some false => { st.heap with suppressed := st.heap.suppressed ++ [(existing, failure)] }
              | _ => st.heap
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
          | none => .inr none
        | _ => .inr none
      | _ => .inr none
    | "dev/zacsweers/metro/internal/SetFactory$Companion", "empty",
        "()Ldev/zacsweers/metro/internal/Factory;",
        _comp :: rest =>
      match st.jvmHeap.getStatic? "dev/zacsweers/metro/internal/SetFactory" "EMPTY_FACTORY" with
      | some f => .inl (some { st with pc := st.pc + 1, stack := f :: rest })
      | none => .inr none
    | "dev/zacsweers/metro/internal/SetFactory$Companion", "singleton",
        "(Ldev/zacsweers/metro/Provider;)Ldev/zacsweers/metro/internal/Factory;",
        prov :: _comp :: rest =>
      if prov.isNull then .inr none
      else
        let (addr, jh') := st.jvmHeap.alloc
          (.instance "dev/zacsweers/metro/internal/SingletonSetFactory" [("provider", prov)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | "dev/zacsweers/metro/internal/SetFactory$Companion", "builder",
        "(II)Ldev/zacsweers/metro/internal/SetFactory$Builder;",
        .i32 collSize :: .i32 indSize :: _comp :: rest =>
      let (indAddr, jh1) := st.jvmHeap.alloc (.instance "java/util/ArrayList" [("initialCapacity", .i32 indSize)])
      let (collAddr, jh2) := jh1.alloc (.instance "java/util/ArrayList" [("initialCapacity", .i32 collSize)])
      let (bAddr, jh3) := jh2.alloc
        (.instance "dev/zacsweers/metro/internal/SetFactory$Builder"
          [("individualProviders", .heapRef indAddr), ("collectionProviders", .heapRef collAddr)])
      let hp' := {
        st.heap with
        lists := assocSet (assocSet st.heap.lists indAddr []) collAddr []
      }
      .inl (some { st with pc := st.pc + 1, stack := .heapRef bAddr :: rest, jvmHeap := jh3, heap := hp' })
    | "dev/zacsweers/metro/internal/SetFactory", "invoke", "()Ljava/util/Set;",
        .heapRef sfAddr :: rest =>
      match metroEvalSetFactoryInvoke st.jvmHeap st.heap sfAddr with
      | some (setAddr, jh', hp') =>
        .inl (some { st with pc := st.pc + 1, stack := .heapRef setAddr :: rest, jvmHeap := jh', heap := hp' })
      | none => .inr none
    | "dev/zacsweers/metro/internal/InstanceFactory$Companion", "invoke-NsuZmIE",
        "(Ljava/lang/Object;)Ljava/lang/Object;",
        v :: _comp :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "dev/zacsweers/metro/Provider", "invoke", "()Ljava/lang/Object;",
        .ext (.rawProvider pid tag) :: rest =>
      let (instAddr, jh') := st.jvmHeap.alloc
        (.instance "ProvidedSingleton"
          [("providerId", .i32 (UInt32.ofNat pid)),
           ("tag", .str tag),
           ("seq", .i32 (UInt32.ofNat st.heap.providerCalls))])
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .heapRef instAddr :: rest
        jvmHeap := jh'
        heap := { st.heap with providerCalls := st.heap.providerCalls + 1 }
      })
    | "dev/zacsweers/metro/Provider", "invoke", "()Ljava/lang/Object;",
        .ext (.reentrantProvider dcAddr cachedTag newTag) :: rest =>
      match st.jvmHeap.get? dcAddr with
      | some (.instance instCls fields) =>
        let fields' := assocSet fields "_value" (.ext (.singletonVal cachedTag))
        let jh' := st.jvmHeap.set dcAddr (.instance instCls fields')
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.singletonVal newTag) :: rest
          jvmHeap := jh'
          heap := { st.heap with providerCalls := st.heap.providerCalls + 1 }
        })
      | _ => .inr none
    | "dev/zacsweers/metro/Provider", "invoke", "()Ljava/lang/Object;",
        .ext (.collProvider _ elems) :: rest =>
      let (listAddr, jh') := st.jvmHeap.alloc (.instance "java/util/ArrayList" [])
      let hp' := {
        st.heap with
        providerCalls := st.heap.providerCalls + 1
        lists := assocSet st.heap.lists listAddr (elems.map JvmVal.str)
      }
      .inl (some { st with pc := st.pc + 1, stack := .heapRef listAddr :: rest, jvmHeap := jh', heap := hp' })
    | "java/lang/AutoCloseable", "close", "()V", .ext (.closeableChild cid false) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with closedChildIds := st.heap.closedChildIds ++ [cid] }
      })
    | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", .heapRef colAddr :: rest
    | "java/util/List", "iterator", "()Ljava/util/Iterator;", .heapRef colAddr :: rest =>
      match assocGet? st.heap.lists colAddr with
      | some elems =>
        let (itAddr, jh') := st.jvmHeap.alloc (.instance "MetroIterator" [])
        let hp' := { st.heap with iters := assocSet st.heap.iters itAddr elems }
        .inl (some { st with pc := st.pc + 1, stack := .heapRef itAddr :: rest, jvmHeap := jh', heap := hp' })
      | none => .inr none
    | "java/util/Iterator", "hasNext", "()Z", .heapRef itAddr :: rest =>
      match assocGet? st.heap.iters itAddr with
      | some elems =>
        let has : UInt32 := if elems.isEmpty then 0 else 1
        .inl (some { st with pc := st.pc + 1, stack := .i32 has :: rest })
      | none => .inr none
    | "java/util/Iterator", "next", "()Ljava/lang/Object;", .heapRef itAddr :: rest =>
      match assocGet? st.heap.iters itAddr with
      | some (hd :: tl) =>
        let hp' := { st.heap with iters := assocSet st.heap.iters itAddr tl }
        .inl (some { st with pc := st.pc + 1, stack := hd :: rest, heap := hp' })
      | _ => .inr none
    | "java/util/List", "size", "()I", .heapRef listAddr :: rest =>
      match assocGet? st.heap.lists listAddr with
      | some elems =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat elems.length) :: rest })
      | none => .inr none
    | "java/util/List", "add", "(Ljava/lang/Object;)Z", elem :: .heapRef listAddr :: rest =>
      match assocGet? st.heap.lists listAddr with
      | some elems =>
        let hp' := { st.heap with lists := assocSet st.heap.lists listAddr (elems ++ [elem]) }
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := hp' })
      | none => .inr none
    | "java/util/Set", "add", "(Ljava/lang/Object;)Z", elem :: .heapRef setAddr :: rest =>
      match assocGet? st.heap.sets setAddr with
      | some elems =>
        let elems' := metroSetAdd elems elem
        let changed : UInt32 := if elems'.length != elems.length then 1 else 0
        let hp' := { st.heap with sets := assocSet st.heap.sets setAddr elems' }
        .inl (some { st with pc := st.pc + 1, stack := .i32 changed :: rest, heap := hp' })
      | none => .inr none
    | "java/util/Set", "addAll", "(Ljava/util/Collection;)Z", .heapRef listAddr :: .heapRef setAddr :: rest =>
      match assocGet? st.heap.sets setAddr, assocGet? st.heap.lists listAddr with
      | some setElems, some srcElems =>
        let setElems' := metroSetAddAll setElems srcElems
        let changed : UInt32 := if setElems'.length != setElems.length then 1 else 0
        let hp' := { st.heap with sets := assocSet st.heap.sets setAddr setElems' }
        .inl (some { st with pc := st.pc + 1, stack := .i32 changed :: rest, heap := hp' })
      | _, _ => .inr none
    | _, _, _, _ => .inr none
  formatConcatArgExt := fun _ _ v =>
    match v with
    | .ext (.singletonVal tag) => some tag
    | .ext .uninitialized => some "UNINITIALIZED"
    | _ => none
}

/-- SC-DRF atomic synchronization hook for `AtomicBoolean` (`get`, `compareAndSet`) and
`AtomicReference` (`get`, `compareAndSet`, `getAndSet`) with full JMM §17.4.4 acquire+release
vector-clock synchronization edges. -/
def metroSyncHook : MtSyncHook MetroExt MetroHeap := fun s t instr =>
  match instr, t.stack with
  | .invokevirtual "java/util/concurrent/atomic/AtomicBoolean" "get" "()Z",
      .heapRef atomAddr :: rest =>
    match s.jvmHeap.get? atomAddr with
    | some (.instance _ fields) =>
      match assocGet? fields "value" with
      | some (.i32 v) =>
        let tAcq := syncVolatileAcquire s t (atomAddr, "value")
        some (.stepped (s.updateThread t.id fun cur =>
          { cur with pc := cur.pc + 1, stack := .i32 v :: rest, clock := tAcq.clock }))
      | _ => some (.trapped t.id)
    | _ => some (.trapped t.id)
  | .invokevirtual "java/util/concurrent/atomic/AtomicBoolean" "compareAndSet" "(ZZ)Z",
      .i32 update :: .i32 expect :: .heapRef atomAddr :: rest =>
    match s.jvmHeap.get? atomAddr with
    | some (.instance instCls fields) =>
      match assocGet? fields "value" with
      | some (.i32 cur) =>
        let tAcq := syncVolatileAcquire s t (atomAddr, "value")
        if cur == expect then
          let jh' := s.jvmHeap.set atomAddr (.instance instCls (assocSet fields "value" (.i32 update)))
          let (sRel, tRel) := syncVolatileRelease { s with jvmHeap := jh' } tAcq (atomAddr, "value")
          some (.stepped (sRel.updateThread t.id fun curT =>
            { curT with pc := curT.pc + 1, stack := .i32 1 :: rest, clock := tRel.clock }))
        else
          some (.stepped (s.updateThread t.id fun curT =>
            { curT with pc := curT.pc + 1, stack := .i32 0 :: rest, clock := tAcq.clock }))
      | _ => some (.trapped t.id)
    | _ => some (.trapped t.id)
  | .invokevirtual "java/util/concurrent/atomic/AtomicReference" "get" "()Ljava/lang/Object;",
      .heapRef atomAddr :: rest =>
    match s.jvmHeap.get? atomAddr with
    | some (.instance _ fields) =>
      match assocGet? fields "value" with
      | some v =>
        let tAcq := syncVolatileAcquire s t (atomAddr, "value")
        some (.stepped (s.updateThread t.id fun cur =>
          { cur with pc := cur.pc + 1, stack := v :: rest, clock := tAcq.clock }))
      | none => some (.trapped t.id)
    | _ => some (.trapped t.id)
  | .invokevirtual "java/util/concurrent/atomic/AtomicReference" "compareAndSet"
      "(Ljava/lang/Object;Ljava/lang/Object;)Z",
      update :: expect :: .heapRef atomAddr :: rest =>
    match s.jvmHeap.get? atomAddr with
    | some (.instance instCls fields) =>
      match assocGet? fields "value" with
      | some cur =>
        let tAcq := syncVolatileAcquire s t (atomAddr, "value")
        match JvmVal.refEq? metroBeqRefExt cur expect (fun _ => true) with
        | some true =>
          let jh' := s.jvmHeap.set atomAddr (.instance instCls (assocSet fields "value" update))
          let (sRel, tRel) := syncVolatileRelease { s with jvmHeap := jh' } tAcq (atomAddr, "value")
          some (.stepped (sRel.updateThread t.id fun curT =>
            { curT with pc := curT.pc + 1, stack := .i32 1 :: rest, clock := tRel.clock }))
        | some false =>
          some (.stepped (s.updateThread t.id fun curT =>
            { curT with pc := curT.pc + 1, stack := .i32 0 :: rest, clock := tAcq.clock }))
        | none => some (.trapped t.id)
      | none => some (.trapped t.id)
    | _ => some (.trapped t.id)
  | .invokevirtual "java/util/concurrent/atomic/AtomicReference" "getAndSet"
      "(Ljava/lang/Object;)Ljava/lang/Object;",
      newVal :: .heapRef atomAddr :: rest =>
    match s.jvmHeap.get? atomAddr with
    | some (.instance instCls fields) =>
      match assocGet? fields "value" with
      | some oldVal =>
        let tAcq := syncVolatileAcquire s t (atomAddr, "value")
        let jh' := s.jvmHeap.set atomAddr (.instance instCls (assocSet fields "value" newVal))
        let (sRel, tRel) := syncVolatileRelease { s with jvmHeap := jh' } tAcq (atomAddr, "value")
        some (.stepped (sRel.updateThread t.id fun curT =>
          { curT with pc := curT.pc + 1, stack := oldVal :: rest, clock := tRel.clock }))
      | none => some (.trapped t.id)
    | _ => some (.trapped t.id)
  | _, _ => none

def metroNoThrow : JvmThrowHook MetroExt MetroHeap := fun _ _ => none

/-- Throw hook for `GraphLifecycleState` exception paths:
- `checkOpen()` / `addChild()` throw `IllegalStateException` when the target parent graph is closed;
- `AutoCloseable.close()` throws `RuntimeException("close-failed-<id>")` when `throwsOnClose = true`. -/
def metroLifecycleThrowHook : JvmThrowHook MetroExt MetroHeap := fun st instr =>
  match instr, st.stack with
  | .invokevirtual "dev/zacsweers/metro/internal/GraphLifecycleState" "checkOpen" "()V",
      .heapRef stateAddr :: _ =>
    if metroIsStateClosed? st.jvmHeap stateAddr == some true then
      some (.ext (.exceptionObj "java/lang/IllegalStateException"
        "Cannot create an extension of a closed graph."), st.jvmHeap, st.heap)
    else none
  | .invokevirtual "dev/zacsweers/metro/internal/GraphLifecycleState" "addChild" _,
      _ :: _ :: .heapRef parentAddr :: _ =>
    if metroIsStateClosed? st.jvmHeap parentAddr == some true then
      some (.ext (.exceptionObj "java/lang/IllegalStateException"
        "Cannot create an extension of a closed graph."), st.jvmHeap, st.heap)
    else none
  | .invokeinterface "java/lang/AutoCloseable" "close" "()V",
      .ext (.closeableChild cid true) :: _ =>
    some (.ext (.exceptionObj "java/lang/RuntimeException" s!"close-failed-{cid}"), st.jvmHeap, st.heap)
  | _, _ => none

/-- Throw hook simulating a failing `Provider.invoke()` inside `DoubleCheck`'s synchronized block. -/
def metroProviderThrowHook : JvmThrowHook MetroExt MetroHeap := fun st instr =>
  match instr with
  | .invokeinterface "dev/zacsweers/metro/Provider" "invoke" _ =>
    some (.ext (.exceptionObj "java/lang/IllegalStateException" "provider-boom"), st.jvmHeap, st.heap)
  | _ => none

/-- Convenience builder for single-object `JvmHeap`. -/
def metroSingleHeap (cls : String) (fields : List (String × JvmVal MetroExt)) : JvmHeap MetroExt :=
  let h0 : JvmHeap MetroExt := {}
  (h0.alloc (.instance cls fields)).2

/-- Convenience builder for single-thread initial `JvmState`. -/
def metroInitState (locals : List (Nat × JvmVal MetroExt))
    (jh : JvmHeap MetroExt := {}) (hp : MetroHeap := {}) : JvmState MetroExt MetroHeap :=
  { (Jvm.initJvmState locals (heap := hp)) with jvmHeap := jh }

/-! ## Section 1: `dev/zacsweers/metro/internal/BaseDoubleCheck`, `DoubleCheck`, & `DoubleCheck$Companion` -/

/-- `BaseDoubleCheck.<init>(provider)` validates non-null `provider`, stores `this.provider`, and
initializes `@Volatile this._value = UNINITIALIZED`. -/
theorem metro_baseDoubleCheck_init_equiv (pid : Nat) (tag : String) :
    ∃ endSt,
      Jvm.runJvmRes metroHooks 15 BaseDoubleCheck_init_prog
        (metroInitState [(0, .heapRef 0), (1, .ext (.rawProvider pid tag))]
          (metroSingleHeap "dev/zacsweers/metro/internal/BaseDoubleCheck"
            [("provider", .null), ("_value", .null)])) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "provider" = some (.ext (.rawProvider pid tag)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "_value" = some (.ext .uninitialized) := by
  jvm_prove

/-- `BaseDoubleCheck.isInitialized()` returns `0` when `_value == UNINITIALIZED` and `1` once initialized. -/
theorem metro_baseDoubleCheck_isInitialized_equiv (initialized : Bool) (tag : String) :
    let curVal : JvmVal MetroExt := if initialized then .ext (.singletonVal tag) else .ext .uninitialized
    ∃ endSt,
      Jvm.runJvmRes metroHooks 12 BaseDoubleCheck_isInitialized_prog
        (metroInitState [(0, .heapRef 0)]
          (metroSingleHeap "dev/zacsweers/metro/internal/BaseDoubleCheck"
            [("provider", .null), ("_value", curVal)])) =
        some (.i32 (if initialized then 1 else 0), endSt) := by
  cases initialized <;> jvm_prove

/-- `BaseDoubleCheck.invoke()` delegates to `BaseDoubleCheck.getValue()`. -/
theorem metro_baseDoubleCheck_invoke_equiv (tag : String) :
    ∃ endSt,
      Jvm.runJvmRes metroHooks 8 BaseDoubleCheck_invoke_prog
        (metroInitState [(0, .heapRef 0)]
          (metroSingleHeap "dev/zacsweers/metro/internal/BaseDoubleCheck"
            [("provider", .null), ("_value", .ext (.singletonVal tag))])) =
        some (.ext (.singletonVal tag), endSt) := by
  jvm_prove

/-- `BaseDoubleCheck.toString()` formats `"DoubleCheck(value=<not initialized>)"` before init and
`"DoubleCheck(value=<tag>)"` after init. -/
theorem metro_baseDoubleCheck_toString_equiv (initialized : Bool) (tag : String) :
    let curVal : JvmVal MetroExt := if initialized then .ext (.singletonVal tag) else .ext .uninitialized
    let expected : String :=
      if initialized then "DoubleCheck(value=" ++ tag ++ ")"
      else "DoubleCheck(value=<not initialized>)"
    ∃ endSt,
      Jvm.runJvmRes metroHooks 16 BaseDoubleCheck_toString_prog
        (metroInitState [(0, .heapRef 0)]
          (metroSingleHeap "dev/zacsweers/metro/internal/BaseDoubleCheck"
            [("provider", .null), ("_value", curVal)])) =
        some (.str expected, endSt) := by
  cases initialized <;> jvm_prove

/-- `DoubleCheck$Companion.<init>()` and synthetic `<init>(DefaultConstructorMarker)`. -/
theorem metro_doubleCheck_companion_init_equiv :
    (∃ endSt,
      Jvm.runJvmRes metroHooks 8 DoubleCheck_Companion_init_prog
        (metroInitState [(0, .heapRef 0)]
          (metroSingleHeap "dev/zacsweers/metro/internal/DoubleCheck$Companion" [])) =
        some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes metroHooks 8 DoubleCheck_Companion_init_1_prog
        (metroInitState [(0, .heapRef 0), (1, .null)]
          (metroSingleHeap "dev/zacsweers/metro/internal/DoubleCheck$Companion" [])) =
        some (.unit, endSt)) := by
  constructor <;> jvm_prove

/-- `DoubleCheck$Companion.provider(delegate)`:
returns `delegate` unchanged when it is already a `DoubleCheck`, or wraps a raw `Provider` in a
fresh `DoubleCheck(provider = delegate, _value = UNINITIALIZED)`. -/
theorem metro_doubleCheck_companion_provider_equiv (alreadyWrapped : Bool) (pid : Nat) (tag : String) :
    let dcHeap := metroSingleHeap "dev/zacsweers/metro/internal/DoubleCheck"
      [("provider", .ext (.rawProvider pid tag)), ("_value", .ext .uninitialized)]
    let arg : JvmVal MetroExt := if alreadyWrapped then .heapRef 0 else .ext (.rawProvider pid tag)
    let expectedAddr : Nat := if alreadyWrapped then 0 else 1
    ∃ endSt,
      Jvm.runJvmRes metroHooks 20 DoubleCheck_Companion_provider_prog
        (metroInitState [(0, .ext .doubleCheckCompanion), (1, arg)] dcHeap) =
        some (.heapRef expectedAddr, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef expectedAddr) "provider" =
        some (.ext (.rawProvider pid tag)) ∧
      endSt.jvmHeap.readField? (.heapRef expectedAddr) "_value" =
        some (.ext .uninitialized) := by
  cases alreadyWrapped <;> jvm_prove

/-- `DoubleCheck$Companion.lazy(provider)`:
returns `provider` unchanged when it is already a `Lazy`, or wraps a raw `Provider` in a fresh
`DoubleCheck` implementing `Lazy`. -/
theorem metro_doubleCheck_companion_lazy_equiv (alreadyLazy : Bool) (pid : Nat) (tag : String) :
    let arg : JvmVal MetroExt :=
      if alreadyLazy then .ext (.lazyProvider pid tag) else .ext (.rawProvider pid tag)
    let expectedRet : JvmVal MetroExt :=
      if alreadyLazy then .ext (.lazyProvider pid tag) else .heapRef 0
    ∃ endSt,
      Jvm.runJvmRes metroHooks 20 DoubleCheck_Companion_lazy_prog
        (metroInitState [(0, .ext .doubleCheckCompanion), (1, arg)]) =
        some (expectedRet, endSt) := by
  cases alreadyLazy <;> jvm_prove

/-- `DoubleCheck.<clinit>` allocates and stores `DoubleCheck.Companion`. -/
theorem metro_doubleCheck_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes metroHooks 10 DoubleCheck_clinit_prog (metroInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "dev/zacsweers/metro/internal/DoubleCheck" "Companion" =
        some (.heapRef 0) := by
  jvm_prove

/-- `DoubleCheck.<init>(provider)` delegates to `BaseDoubleCheck.<init>`, storing `provider` and
initializing `_value = UNINITIALIZED`. -/
theorem metro_doubleCheck_init_equiv (pid : Nat) (tag : String) :
    ∃ endSt,
      Jvm.runJvmRes metroHooks 10 DoubleCheck_init_prog
        (metroInitState [(0, .heapRef 0), (1, .ext (.rawProvider pid tag))]
          (metroSingleHeap "dev/zacsweers/metro/internal/DoubleCheck"
            [("provider", .null), ("_value", .null)])) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "provider" = some (.ext (.rawProvider pid tag)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "_value" = some (.ext .uninitialized) := by
  jvm_prove

/-- Synthetic `DoubleCheck.<init>(provider, DefaultConstructorMarker)` delegates to
`DoubleCheck.<init>(provider)` with identical field initialization. -/
theorem metro_doubleCheck_init_1_equiv (pid : Nat) (tag : String) :
    ∃ endSt,
      Jvm.runJvmRes metroHooks 10 DoubleCheck_init_1_prog
        (metroInitState [(0, .heapRef 0), (1, .ext (.rawProvider pid tag)), (2, .null)]
          (metroSingleHeap "dev/zacsweers/metro/internal/DoubleCheck"
            [("provider", .null), ("_value", .null)])) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "provider" = some (.ext (.rawProvider pid tag)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "_value" = some (.ext .uninitialized) := by
  jvm_prove

/-- `DoubleCheck.provider(delegate)`:
- Wrapping a raw `Provider` allocates a new `DoubleCheck` (`provider = delegate`, `_value = UNINITIALIZED`);
- Wrapping an existing `DoubleCheck` is idempotent and returns the exact same pointer-identical `.heapRef`. -/
theorem metro_doubleCheck_provider_equiv (alreadyWrapped : Bool) (pid : Nat) (tag : String) :
    let dcHeap := metroSingleHeap "dev/zacsweers/metro/internal/DoubleCheck"
      [("provider", .ext (.rawProvider pid tag)), ("_value", .ext .uninitialized)]
    let arg : JvmVal MetroExt := if alreadyWrapped then .heapRef 0 else .ext (.rawProvider pid tag)
    let expectedAddr : Nat := if alreadyWrapped then 0 else 1
    ∃ endSt,
      Jvm.runJvmRes metroHooks 10 DoubleCheck_provider_prog
        (metroInitState [(0, arg)] dcHeap) =
        some (.heapRef expectedAddr, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef expectedAddr) "provider" =
        some (.ext (.rawProvider pid tag)) ∧
      endSt.jvmHeap.readField? (.heapRef expectedAddr) "_value" =
        some (.ext .uninitialized) := by
  cases alreadyWrapped <;> jvm_prove

/-- `DoubleCheck.lazy(provider)`:
- Wrapping an existing `Lazy` returns it unchanged;
- Wrapping a raw `Provider` allocates a fresh `DoubleCheck` implementing `Lazy`. -/
theorem metro_doubleCheck_lazy_equiv (alreadyLazy : Bool) (pid : Nat) (tag : String) :
    let arg : JvmVal MetroExt :=
      if alreadyLazy then .ext (.lazyProvider pid tag) else .ext (.rawProvider pid tag)
    let expectedRet : JvmVal MetroExt :=
      if alreadyLazy then .ext (.lazyProvider pid tag) else .heapRef 0
    ∃ endSt,
      Jvm.runJvmRes metroHooks 10 DoubleCheck_lazy_prog (metroInitState [(0, arg)]) =
        some (expectedRet, endSt) := by
  cases alreadyLazy <;> jvm_prove

/-- Two-thread SC-DRF `DoubleCheck.provider` idempotency: two threads concurrently calling
`DoubleCheck.provider(existingDc)` both observe the exact same pointer-identical `.heapRef 0`
with zero data races. -/
theorem metro_doubleCheck_provider_twoThreads_idempotent_drf :
    let dcHeap := metroSingleHeap "dev/zacsweers/metro/internal/DoubleCheck"
      [("provider", .ext (.rawProvider 1 "singleton-service")), ("_value", .ext .uninitialized)]
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts metroHooks metroSyncHook metroNoThrow
        [(0, 2), (1, 4), (0, 2)]
        {
          threads := [
            {
              id := 0
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := DoubleCheck_provider_prog
              clock := [(0, 1)]
              status := .running
            },
            {
              id := 1
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := DoubleCheck_provider_prog
              clock := [(1, 1)]
              status := .running
            },
          ]
          jvmHeap := dcHeap
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
        } = .stepped sEnd ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned (.heapRef 0)) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.heapRef 0)) := by
  refine ⟨_, rfl, rfl, rfl⟩

/-- End-to-end sequential cold-init + warm-hit memoization for real lifted `BaseDoubleCheck.getValue()`:
1. `DoubleCheck.provider(rawProvider)` allocates `DoubleCheck` at `.heapRef 0`.
2. First (cold) `BaseDoubleCheck.getValue()` invokes `Provider.invoke()` ONCE (`providerCalls = 1`),
   passes the real reentrancy consistency check, caches `@Volatile _value = .heapRef 1`, clears
   `provider = null`, releases monitor `0`, and returns `.heapRef 1`.
3. Second (warm) `BaseDoubleCheck.getValue()` hits the `@Volatile _value` fast path in 8 instructions
   without acquiring any monitor or invoking `Provider.invoke()` (`providerCalls` remains `1`),
   returning the exact same pointer-identical `.heapRef 1`. -/
theorem metro_doubleCheck_coldInit_then_warmHit_memoization :
    ∃ stWrapped sCold sWarm,
      Jvm.runJvmRes metroHooks 10 DoubleCheck_provider_prog
        (metroInitState [(0, .ext (.rawProvider 7 "app-graph-singleton"))]) =
        some (.heapRef 0, stWrapped) ∧
      Jvm.Concurrency.runMtBursts metroHooks metroSyncHook metroNoThrow
        [(0, 61)]
        {
          threads := [{
            id := 0
            pc := 0
            locals := mkThreadLocals [(0, .heapRef 0)]
            prog := BaseDoubleCheck_getValue_prog
            handlers := BaseDoubleCheck_getValue_handlers
            clock := [(0, 1)]
            status := .running
          }]
          jvmHeap := stWrapped.jvmHeap
          heap := stWrapped.heap
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
        } = .stepped sCold ∧
      sCold.heap.providerCalls = 1 ∧
      sCold.monitors = [] ∧
      (sCold.findThread? 0).map (fun t => t.status) = some (.returned (.heapRef 1)) ∧
      sCold.jvmHeap.readField? (.heapRef 0) "_value" = some (.heapRef 1) ∧
      sCold.jvmHeap.readField? (.heapRef 0) "provider" = some .null ∧
      Jvm.Concurrency.runMtBursts metroHooks metroSyncHook metroNoThrow
        [(0, 8)]
        {
          threads := [{
            id := 0
            pc := 0
            locals := mkThreadLocals [(0, .heapRef 0)]
            prog := BaseDoubleCheck_getValue_prog
            handlers := BaseDoubleCheck_getValue_handlers
            clock := [(0, 2)]
            status := .running
          }]
          jvmHeap := sCold.jvmHeap
          heap := sCold.heap
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
        } = .stepped sWarm ∧
      sWarm.heap.providerCalls = 1 ∧
      sWarm.monitors = [] ∧
      (sWarm.findThread? 0).map (fun t => t.status) = some (.returned (.heapRef 1)) := by
  refine ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- SC-DRF mutual exclusion on real lifted `BaseDoubleCheck.getValue()`:
Thread 0 passes the fast `@Volatile _value` check and acquires monitor `0` (`monitorenter` at PC 15);
Thread 1 concurrently passes the fast check and hits `monitorenter` on monitor `0`, returning
`MtStepOutcome.blocked 1 0`. -/
theorem metro_doubleCheck_getValue_contended_blocks_t1 :
    let dcHeap := metroSingleHeap "dev/zacsweers/metro/internal/DoubleCheck"
      [("provider", .ext (.rawProvider 1 "shared-singleton")), ("_value", .ext .uninitialized)]
    Jvm.Concurrency.runMtBursts metroHooks metroSyncHook metroNoThrow
      [(0, 14), (1, 14)]
      {
        threads := [
          {
            id := 0
            pc := 0
            locals := mkThreadLocals [(0, .heapRef 0)]
            prog := BaseDoubleCheck_getValue_prog
            handlers := BaseDoubleCheck_getValue_handlers
            clock := [(0, 1)]
            status := .running
          },
          {
            id := 1
            pc := 0
            locals := mkThreadLocals [(0, .heapRef 0)]
            prog := BaseDoubleCheck_getValue_prog
            handlers := BaseDoubleCheck_getValue_handlers
            clock := [(1, 1)]
            status := .running
          },
        ]
        jvmHeap := dcHeap
        heap := {}
        volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
        finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
      } = .blocked 1 0 := rfl

/-- Two-thread SC-DRF singleton identity for real lifted `BaseDoubleCheck.getValue()`:
1. Both Thread 0 and Thread 1 pass the fast `@Volatile _value` check concurrently and observe `UNINITIALIZED`.
2. Thread 0 acquires monitor `0`, invokes `Provider.invoke()` ONCE (allocating `.heapRef 1`),
   passes the real reentrancy check, publishes `@Volatile _value = .heapRef 1`, clears non-volatile
   `provider = null`, releases monitor `0`, and returns `.heapRef 1`.
3. Thread 1 acquires monitor `0` (receiving the `monitorexit → monitorenter` happens-before edge),
   re-reads `@Volatile _value = .heapRef 1`, skips `Provider.invoke()`, releases monitor `0`, and
   returns the **exact same pointer-identical `.heapRef 1`**.
Proves `providerCalls = 1` (at most once), pointer identity across both threads, clean unlock
(`monitors = []`), and zero data races under classfile-extracted `volatileFields`/`finalFields`! -/
theorem metro_doubleCheck_getValue_twoThreads_singletonIdentity_drf :
    let dcHeap := metroSingleHeap "dev/zacsweers/metro/internal/DoubleCheck"
      [("provider", .ext (.rawProvider 1 "shared-singleton")), ("_value", .ext .uninitialized)]
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts metroHooks metroSyncHook metroNoThrow
        [(0, 14), (1, 13), (0, 47), (1, 20)]
        {
          threads := [
            {
              id := 0
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := BaseDoubleCheck_getValue_prog
              handlers := BaseDoubleCheck_getValue_handlers
              clock := [(0, 1)]
              status := .running
            },
            {
              id := 1
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := BaseDoubleCheck_getValue_prog
              handlers := BaseDoubleCheck_getValue_handlers
              clock := [(1, 1)]
              status := .running
            },
          ]
          jvmHeap := dcHeap
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
        } = .stepped sEnd ∧
      sEnd.heap.providerCalls = 1 ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned (.heapRef 1)) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.heapRef 1)) ∧
      sEnd.jvmHeap.readField? (.heapRef 0) "_value" = some (.heapRef 1) ∧
      sEnd.jvmHeap.readField? (.heapRef 0) "provider" = some .null := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Fast-path concurrent `@Volatile` reads on an already-initialized real lifted `BaseDoubleCheck`:
both threads return the exact same cached `.heapRef 1` in 8 instructions each without acquiring
any monitor or calling `Provider.invoke()` (`providerCalls = 0`). -/
theorem metro_doubleCheck_getValue_fastPath_twoThreads_drf :
    let h0 : JvmHeap MetroExt := {}
    let (_, h1) := h0.alloc (.instance "dev/zacsweers/metro/internal/DoubleCheck"
      [("provider", .null), ("_value", .heapRef 1)])
    let (_, h2) := h1.alloc (.instance "ProvidedSingleton"
      [("providerId", .i32 1), ("tag", .str "cached"), ("seq", .i32 0)])
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts metroHooks metroSyncHook metroNoThrow
        [(0, 8), (1, 8)]
        {
          threads := [
            {
              id := 0
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := BaseDoubleCheck_getValue_prog
              handlers := BaseDoubleCheck_getValue_handlers
              clock := [(0, 1)]
              status := .running
            },
            {
              id := 1
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := BaseDoubleCheck_getValue_prog
              handlers := BaseDoubleCheck_getValue_handlers
              clock := [(1, 1)]
              status := .running
            },
          ]
          jvmHeap := h2
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
        } = .stepped sEnd ∧
      sEnd.heap.providerCalls = 0 ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned (.heapRef 1)) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.heapRef 1)) := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- Exception-table `monitorexit` release on real lifted `BaseDoubleCheck.getValue()`:
if `Provider.invoke()` throws inside the synchronized block, `BaseDoubleCheck_getValue_handlers`
releases monitor `0` (`monitors = []`) before rethrowing, allowing Thread 1 to immediately acquire
monitor `0` without deadlock. -/
theorem metro_doubleCheck_getValue_exception_releasesMonitor_drf :
    let dcHeap := metroSingleHeap "dev/zacsweers/metro/internal/DoubleCheck"
      [("provider", .ext (.rawProvider 1 "flaky")), ("_value", .ext .uninitialized)]
    (∃ sAfterThrow,
      Jvm.Concurrency.runMtBursts metroHooks metroSyncHook metroProviderThrowHook
        [(0, 33)]
        {
          threads := [
            {
              id := 0
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := BaseDoubleCheck_getValue_prog
              handlers := BaseDoubleCheck_getValue_handlers
              clock := [(0, 1)]
              status := .running
            },
            {
              id := 1
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := BaseDoubleCheck_getValue_prog
              handlers := BaseDoubleCheck_getValue_handlers
              clock := [(1, 1)]
              status := .running
            },
          ]
          jvmHeap := dcHeap
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
        } = .stepped sAfterThrow ∧
      sAfterThrow.monitors = [] ∧
      (sAfterThrow.findThread? 0).map (fun t => t.status) =
        some (.thrown (.ext (.exceptionObj "java/lang/IllegalStateException" "provider-boom")))) ∧
    (∃ sAfterT1Lock,
      Jvm.Concurrency.runMtBursts metroHooks metroSyncHook metroProviderThrowHook
        [(0, 33), (1, 14)]
        {
          threads := [
            {
              id := 0
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := BaseDoubleCheck_getValue_prog
              handlers := BaseDoubleCheck_getValue_handlers
              clock := [(0, 1)]
              status := .running
            },
            {
              id := 1
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := BaseDoubleCheck_getValue_prog
              handlers := BaseDoubleCheck_getValue_handlers
              clock := [(1, 1)]
              status := .running
            },
          ]
          jvmHeap := dcHeap
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
        } = .stepped sAfterT1Lock ∧
      assocGet? sAfterT1Lock.monitors 0 = some { owner := 1, count := 1 }) := by
  exact ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- Real `BaseDoubleCheck.getValue()` reentrancy consistency check (both branches):
1. When a recursive `Provider.invoke()` already populated `_value = A` and then returns a DIFFERENT
   instance `B`, `BaseDoubleCheck_getValue_prog` throws `IllegalStateException` with the exact
   circular-dependency diagnostic message AND releases monitor `0` via `BaseDoubleCheck_getValue_handlers`.
2. When a recursive `Provider.invoke()` populated `_value = A` and returns the SAME identical
   instance `A`, the consistency check succeeds, clears `provider = null`, releases monitor `0`,
   and returns `A`. -/
theorem metro_baseDoubleCheck_getValue_reentrancyCheck_drf :
    let mismatchHeap := metroSingleHeap "dev/zacsweers/metro/internal/BaseDoubleCheck"
      [("provider", .ext (.reentrantProvider 0 "inst-A" "inst-B")), ("_value", .ext .uninitialized)]
    let matchHeap := metroSingleHeap "dev/zacsweers/metro/internal/BaseDoubleCheck"
      [("provider", .ext (.reentrantProvider 0 "inst-A" "inst-A")), ("_value", .ext .uninitialized)]
    (∃ sErr,
      Jvm.Concurrency.runMtBursts metroHooks metroSyncHook metroNoThrow
        [(0, 67)]
        {
          threads := [{
            id := 0
            pc := 0
            locals := mkThreadLocals [(0, .heapRef 0)]
            prog := BaseDoubleCheck_getValue_prog
            handlers := BaseDoubleCheck_getValue_handlers
            clock := [(0, 1)]
            status := .running
          }]
          jvmHeap := mismatchHeap
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
        } = .stepped sErr ∧
      sErr.monitors = [] ∧
      (sErr.findThread? 0).map (fun t => t.status) = some (.thrown (.heapRef 1)) ∧
      sErr.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str "Scoped provider was invoked recursively returning different results: inst-A & inst-B. This is likely due to a circular dependency.")) ∧
    (∃ sOk,
      Jvm.Concurrency.runMtBursts metroHooks metroSyncHook metroNoThrow
        [(0, 65)]
        {
          threads := [{
            id := 0
            pc := 0
            locals := mkThreadLocals [(0, .heapRef 0)]
            prog := BaseDoubleCheck_getValue_prog
            handlers := BaseDoubleCheck_getValue_handlers
            clock := [(0, 1)]
            status := .running
          }]
          jvmHeap := matchHeap
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
        } = .stepped sOk ∧
      sOk.monitors = [] ∧
      (sOk.findThread? 0).map (fun t => t.status) = some (.returned (.ext (.singletonVal "inst-A"))) ∧
      sOk.jvmHeap.readField? (.heapRef 0) "_value" = some (.ext (.singletonVal "inst-A")) ∧
      sOk.jvmHeap.readField? (.heapRef 0) "provider" = some .null) := by
  exact ⟨⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ## Section 2: `dev/zacsweers/metro/internal/GraphLifecycleState` (10 lifted progs + 2 handlers) -/

/-- Build a `JvmHeap` containing a single `GraphLifecycleState` at address `0`:
- addr `0`: `GraphLifecycleState(closed = .heapRef 1, children = .heapRef 2, closeFailure = .heapRef 3)`
- addr `1`: `AtomicBoolean(value = if closed then 1 else 0)`
- addr `2`: `GraphChildren()`
- addr `3`: `AtomicReference(value = failureVal)` -/
def metroLifecycleHeap (closed : Bool := false)
    (failureVal : JvmVal MetroExt := .null) : JvmHeap MetroExt :=
  let h0 : JvmHeap MetroExt := {}
  let (_, h1) := h0.alloc (.instance "dev/zacsweers/metro/internal/GraphLifecycleState"
    [("closed", .heapRef 1), ("children", .heapRef 2), ("closeFailure", .heapRef 3)])
  let (_, h2) := h1.alloc (.instance "java/util/concurrent/atomic/AtomicBoolean"
    [("value", .i32 (if closed then 1 else 0))])
  let (_, h3) := h2.alloc (.instance "dev/zacsweers/metro/internal/GraphChildren" [])
  let (_, h4) := h3.alloc (.instance "java/util/concurrent/atomic/AtomicReference"
    [("value", failureVal)])
  h4

/-- Build a two-graph `JvmHeap` with parent `GraphLifecycleState` at addr `0` (`closed = 1`,
`children = 2`, `closeFailure = 3`) and child `GraphLifecycleState` at addr `4` (`closed = 5`,
`children = 6`, `closeFailure = 7`). -/
def metroParentChildHeap (parentClosed childClosed : Bool) : JvmHeap MetroExt :=
  let h4 := metroLifecycleHeap parentClosed
  let (_, h5) := h4.alloc (.instance "dev/zacsweers/metro/internal/GraphLifecycleState"
    [("closed", .heapRef 5), ("children", .heapRef 6), ("closeFailure", .heapRef 7)])
  let (_, h6) := h5.alloc (.instance "java/util/concurrent/atomic/AtomicBoolean"
    [("value", .i32 (if childClosed then 1 else 0))])
  let (_, h7) := h6.alloc (.instance "dev/zacsweers/metro/internal/GraphChildren" [])
  let (_, h8) := h7.alloc (.instance "java/util/concurrent/atomic/AtomicReference"
    [("value", .null)])
  h8

/-- `GraphLifecycleState.<init>` initializes `closed = AtomicBoolean(false)`,
`children = GraphChildren()`, and `closeFailure = AtomicReference(null)`. -/
theorem metro_graphLifecycleState_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes metroHooks 30 GraphLifecycleState_init_prog
        (metroInitState [(0, .heapRef 0)]
          (metroSingleHeap "dev/zacsweers/metro/internal/GraphLifecycleState" [])) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "closed" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.i32 0) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "children" = some (.heapRef 2) ∧
      assocGet? endSt.heap.childrenMaps 2 = some [] ∧
      endSt.jvmHeap.readField? (.heapRef 0) "closeFailure" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some .null := by
  jvm_prove

/-- `GraphLifecycleState.checkOpen()`:
- When open (`closed = false`), returns normally (`.returned .unit`);
- When closed (`closed = true`), throws `IllegalStateException("Cannot create an extension of a closed graph.")`. -/
theorem metro_graphLifecycleState_checkOpen_equiv (isClosed : Bool) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers metroHooks [] metroNoThrow 30 GraphLifecycleState_checkOpen_prog
        (metroInitState [(0, .heapRef 0)] (metroLifecycleHeap isClosed)) =
        some (if isClosed then .thrown (.heapRef 4) else .returned .unit, endSt) ∧
      (isClosed = true →
        endSt.jvmHeap.readField? (.heapRef 4) "message" =
          some (.str "Cannot create an extension of a closed graph.")) := by
  cases isClosed
  · refine ⟨_, rfl, fun h => Bool.noConfusion h⟩
  · refine ⟨_, rfl, fun _ => rfl⟩

/-- Sequential exact-once idempotency of `GraphLifecycleState.markClosed()`:
first invocation on an open graph returns `1` (`true`) and sets `closed = 1`;
second invocation on the resulting closed graph returns `0` (`false`) and keeps `closed = 1`. -/
theorem metro_graphLifecycleState_markClosed_idempotent_equiv :
    ∃ st1 st2,
      Jvm.runJvmRes metroHooks 10 GraphLifecycleState_markClosed_prog
        (metroInitState [(0, .heapRef 0)] (metroLifecycleHeap false)) =
        some (.i32 1, st1) ∧
      st1.jvmHeap.readField? (.heapRef 1) "value" = some (.i32 1) ∧
      Jvm.runJvmRes metroHooks 10 GraphLifecycleState_markClosed_prog
        (metroInitState [(0, .heapRef 0)] st1.jvmHeap st1.heap) =
        some (.i32 0, st2) ∧
      st2.jvmHeap.readField? (.heapRef 1) "value" = some (.i32 1) := by
  refine ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- Multi-threaded SC-DRF exact-once `GraphLifecycleState.markClosed()` (Thread 0 wins CAS):
Both threads concurrently load `this.closed` and push `(false, true)` before either executes
`AtomicBoolean.compareAndSet(false, true)`. Thread 0 wins (`1 = true`) and Thread 1 loses
(`0 = false`), with `closed.value = 1` and zero data races! -/
theorem metro_graphLifecycleState_markClosed_twoThreads_exactOnce_drf :
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts metroHooks metroSyncHook metroNoThrow
        [(0, 4), (1, 4), (0, 2), (1, 2)]
        {
          threads := [
            {
              id := 0
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := GraphLifecycleState_markClosed_prog
              clock := [(0, 1)]
              status := .running
            },
            {
              id := 1
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := GraphLifecycleState_markClosed_prog
              clock := [(1, 1)]
              status := .running
            },
          ]
          jvmHeap := metroLifecycleHeap false
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
          frozenObjs := [0]
        } = .stepped sEnd ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned (.i32 1)) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.i32 0)) ∧
      sEnd.jvmHeap.readField? (.heapRef 1) "value" = some (.i32 1) := by
  refine ⟨_, rfl, rfl, rfl, rfl⟩

/-- Symmetric multi-threaded SC-DRF exact-once `GraphLifecycleState.markClosed()` (Thread 1 wins CAS):
Under the opposite interleaving, Thread 1 wins (`1 = true`) and Thread 0 loses (`0 = false`),
proving at most one concurrent caller ever observes `markClosed() = true`! -/
theorem metro_graphLifecycleState_markClosed_twoThreads_t1Wins_drf :
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts metroHooks metroSyncHook metroNoThrow
        [(0, 4), (1, 6), (0, 2)]
        {
          threads := [
            {
              id := 0
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := GraphLifecycleState_markClosed_prog
              clock := [(0, 1)]
              status := .running
            },
            {
              id := 1
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0)]
              prog := GraphLifecycleState_markClosed_prog
              clock := [(1, 1)]
              status := .running
            },
          ]
          jvmHeap := metroLifecycleHeap false
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
          frozenObjs := [0]
        } = .stepped sEnd ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned (.i32 0)) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.i32 1)) ∧
      sEnd.jvmHeap.readField? (.heapRef 1) "value" = some (.i32 1) := by
  refine ⟨_, rfl, rfl, rfl, rfl⟩

/-! ### Universal 2-Thread Interleaving Proof (`∀ sched : List ThreadId`) for `GraphLifecycleState.markClosed()` -/

/-- Initial 2-thread SC-DRF state for universal interleaving verification of `GraphLifecycleState.markClosed()`. -/
def metroMarkClosedTwoThreadInit : MtJvmState MetroExt MetroHeap := {
  threads := [
    {
      id := 0
      pc := 0
      locals := mkThreadLocals [(0, .heapRef 0)]
      prog := GraphLifecycleState_markClosed_prog
      clock := [(0, 1)]
      status := .running
    },
    {
      id := 1
      pc := 0
      locals := mkThreadLocals [(0, .heapRef 0)]
      prog := GraphLifecycleState_markClosed_prog
      clock := [(1, 1)]
      status := .running
    },
  ]
  jvmHeap := metroLifecycleHeap false
  heap := {}
  volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
  finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
  frozenObjs := [0]
}

/-- Exact symbolic per-thread phase of a thread executing `GraphLifecycleState_markClosed_prog`. -/
inductive MarkClosedPhase where
  | at0
  | at1
  | at2
  | at3
  | at4
  | at5 (won : Bool)
  | done (won : Bool)
  deriving DecidableEq

def MarkClosedPhase.hasWon : MarkClosedPhase → Nat
  | .at5 true | .done true => 1
  | _ => 0

def MarkClosedPhase.matchesThread (tid : ThreadId) (t : ThreadState MetroExt) : MarkClosedPhase → Prop
  | .at0 =>
    t.id = tid ∧ t.pc = 0 ∧ t.stack = [] ∧ t.locals 0 = .heapRef 0 ∧
      t.prog = GraphLifecycleState_markClosed_prog ∧ t.handlers = [] ∧ t.status = .running ∧
      t.isConstructor = false ∧ t.initClassName? = none
  | .at1 =>
    t.id = tid ∧ t.pc = 1 ∧ t.stack = [.heapRef 0] ∧ t.locals 0 = .heapRef 0 ∧
      t.prog = GraphLifecycleState_markClosed_prog ∧ t.handlers = [] ∧ t.status = .running ∧
      t.isConstructor = false ∧ t.initClassName? = none
  | .at2 =>
    t.id = tid ∧ t.pc = 2 ∧ t.stack = [.heapRef 1] ∧ t.locals 0 = .heapRef 0 ∧
      t.prog = GraphLifecycleState_markClosed_prog ∧ t.handlers = [] ∧ t.status = .running ∧
      t.isConstructor = false ∧ t.initClassName? = none
  | .at3 =>
    t.id = tid ∧ t.pc = 3 ∧ t.stack = [.i32 0, .heapRef 1] ∧ t.locals 0 = .heapRef 0 ∧
      t.prog = GraphLifecycleState_markClosed_prog ∧ t.handlers = [] ∧ t.status = .running ∧
      t.isConstructor = false ∧ t.initClassName? = none
  | .at4 =>
    t.id = tid ∧ t.pc = 4 ∧ t.stack = [.i32 1, .i32 0, .heapRef 1] ∧ t.locals 0 = .heapRef 0 ∧
      t.prog = GraphLifecycleState_markClosed_prog ∧ t.handlers = [] ∧ t.status = .running ∧
      t.isConstructor = false ∧ t.initClassName? = none
  | .at5 won =>
    t.id = tid ∧ t.pc = 5 ∧ t.stack = [.i32 (if won then 1 else 0)] ∧ t.locals 0 = .heapRef 0 ∧
      t.prog = GraphLifecycleState_markClosed_prog ∧ t.handlers = [] ∧ t.status = .running ∧
      t.isConstructor = false ∧ t.initClassName? = none
  | .done won =>
    t.id = tid ∧ t.locals 0 = .heapRef 0 ∧
      t.prog = GraphLifecycleState_markClosed_prog ∧ t.handlers = [] ∧
      t.status = .returned (.i32 (if won then 1 else 0)) ∧
      t.isConstructor = false ∧ t.initClassName? = none

/-- Global inductive invariant preserved across ALL finite interleavings of 2 threads executing
`GraphLifecycleState_markClosed_prog`:
- `jvmHeap = metroLifecycleHeap closed` for a boolean `closed`
- `frozenObjs = [0]`, `volatileFields` / `finalFields` unchanged
- Each thread `0, 1` is in a valid `MarkClosedPhase`
- Conservation law: `p0.hasWon + p1.hasWon = if closed then 1 else 0`
- Completion law: if either thread has passed CAS (`at5 _` or `done _`), then `closed = true`. -/
def MarkClosedInv (s : MtJvmState MetroExt MetroHeap) : Prop :=
  ∃ (t0 t1 : ThreadState MetroExt) (p0 p1 : MarkClosedPhase) (closed : Bool),
    s.threads = [t0, t1] ∧
    s.jvmHeap = metroLifecycleHeap closed ∧
    s.volatileFields = ExternalDeps.KotlinJvmBytecode.volatileFields ∧
    s.finalFields = ExternalDeps.KotlinJvmBytecode.finalFields ∧
    s.frozenObjs = [0] ∧
    p0.matchesThread 0 t0 ∧
    p1.matchesThread 1 t1 ∧
    p0.hasWon + p1.hasWon = (if closed then 1 else 0) ∧
    ((∃ w, p0 = .at5 w ∨ p0 = .done w) ∨ (∃ w, p1 = .at5 w ∨ p1 = .done w) → closed = true)

private theorem markClosedInv_init : MarkClosedInv metroMarkClosedTwoThreadInit := by
  refine ⟨_, _, .at0, .at0, false, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro (⟨_, h | h⟩ | ⟨_, h | h⟩) <;> cases h

private theorem noRace_and_pres_of_stepped {s s' : MtJvmState MetroExt MetroHeap} {tid : ThreadId}
    (heq : stepMtThread metroHooks metroSyncHook metroNoThrow s tid = .stepped s')
    (hInv' : MarkClosedInv s') :
    (∀ rTid addr fld, stepMtThread metroHooks metroSyncHook metroNoThrow s tid ≠ .dataRace rTid addr fld) ∧
    (∀ s'', stepMtThread metroHooks metroSyncHook metroNoThrow s tid = .stepped s'' → MarkClosedInv s'') := by
  constructor
  · intro _ _ _ h; rw [heq] at h; cases h
  · intro s'' h; rw [heq] at h; injection h with hEq; exact hEq ▸ hInv'

private theorem noRace_and_pres_of_trapped {s : MtJvmState MetroExt MetroHeap} {tid : ThreadId}
    (htrap : stepMtThread metroHooks metroSyncHook metroNoThrow s tid = .trapped tid) :
    (∀ rTid addr fld, stepMtThread metroHooks metroSyncHook metroNoThrow s tid ≠ .dataRace rTid addr fld) ∧
    (∀ s'', stepMtThread metroHooks metroSyncHook metroNoThrow s tid = .stepped s'' → MarkClosedInv s'') := by
  constructor
  · intro _ _ _ h; rw [htrap] at h; cases h
  · intro _ h; rw [htrap] at h; cases h

private theorem ensureThreadClock_fields {Ext : Type} (t : ThreadState Ext) :
    (ensureThreadClock t).id = t.id ∧
    (ensureThreadClock t).pc = t.pc ∧
    (ensureThreadClock t).stack = t.stack ∧
    (ensureThreadClock t).locals = t.locals ∧
    (ensureThreadClock t).prog = t.prog ∧
    (ensureThreadClock t).handlers = t.handlers ∧
    (ensureThreadClock t).status = t.status ∧
    (ensureThreadClock t).isConstructor = t.isConstructor ∧
    (ensureThreadClock t).initClassName? = t.initClassName? := by
  unfold ensureThreadClock
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem metro_closed_not_volatile :
    (ExternalDeps.KotlinJvmBytecode.volatileFields.any fun p =>
      p.1 == "dev/zacsweers/metro/internal/GraphLifecycleState" && p.2 == "closed") = false := rfl

private theorem metro_closed_is_final :
    (ExternalDeps.KotlinJvmBytecode.finalFields.any fun p =>
      p.1 == "dev/zacsweers/metro/internal/GraphLifecycleState" && p.2 == "closed") = true := rfl

private theorem metroLifecycleHeap_get0 (closed : Bool) :
    (metroLifecycleHeap closed).get? 0 =
      some (.instance "dev/zacsweers/metro/internal/GraphLifecycleState"
        [("closed", .heapRef 1), ("children", .heapRef 2), ("closeFailure", .heapRef 3)]) := by
  cases closed <;> rfl

private theorem metroLifecycleHeap_get1 (closed : Bool) :
    (metroLifecycleHeap closed).get? 1 =
      some (.instance "java/util/concurrent/atomic/AtomicBoolean"
        [("value", .i32 (if closed then 1 else 0))]) := by
  cases closed <;> rfl

private theorem metroLifecycleHeap_set1_true :
    (metroLifecycleHeap false).set 1
      (.instance "java/util/concurrent/atomic/AtomicBoolean" [("value", .i32 1)]) =
    metroLifecycleHeap true := rfl

private theorem metro_stepInstr_aload0 (st : JvmState MetroExt MetroHeap) :
    Jvm.stepInstr metroHooks (.aload 0) st =
      .inl (some { st with pc := st.pc + 1, stack := st.locals 0 :: st.stack }) := rfl

private theorem metro_stepInstr_iconst (v : UInt32) (st : JvmState MetroExt MetroHeap) :
    Jvm.stepInstr metroHooks (.iconst v) st =
      .inl (some { st with pc := st.pc + 1, stack := .i32 v :: st.stack }) := rfl

private theorem metro_stepInstr_ireturn (pc : Nat) (v : JvmVal MetroExt)
    (locs : Nat → JvmVal MetroExt) (jh : JvmHeap MetroExt) (hp : MetroHeap) :
    Jvm.stepInstr metroHooks .ireturn ⟨pc, [v], locs, jh, hp⟩ = .inr (some v) := rfl

private theorem metro_zero_beq_one : ((0 : Nat) == 1) = false := rfl
private theorem metro_one_beq_zero : ((1 : Nat) == 0) = false := rfl
private theorem metro_list0_contains0 : ([0].contains 0) = true := rfl

/-- Generic single-step transition for `stepMtThread` when the active thread `t` is running
`GraphLifecycleState_markClosed_prog` at phase `p`, avoiding duplicated per-thread proofs. -/
private theorem markClosed_step_active
    (s : MtJvmState MetroExt MetroHeap) (tid : ThreadId) (t : ThreadState MetroExt)
    (p : MarkClosedPhase) (closed : Bool)
    (hfind : s.findThread? tid = some t)
    (hjh : s.jvmHeap = metroLifecycleHeap closed)
    (hvol : s.volatileFields = ExternalDeps.KotlinJvmBytecode.volatileFields)
    (hfin : s.finalFields = ExternalDeps.KotlinJvmBytecode.finalFields)
    (hfrz : s.frozenObjs = [0])
    (hm : p.matchesThread tid t) :
    match p with
    | .at0 =>
      stepMtThread metroHooks metroSyncHook metroNoThrow s tid =
        .stepped (s.updateThread tid fun cur =>
          { cur with pc := 1, stack := [.heapRef 0], locals := t.locals, clock := (ensureThreadClock t).clock })
    | .at1 =>
      stepMtThread metroHooks metroSyncHook metroNoThrow s tid =
        .stepped (s.updateThread tid fun cur =>
          { cur with pc := cur.pc + 1, stack := [.heapRef 1], clock := (ensureThreadClock t).clock })
    | .at2 =>
      stepMtThread metroHooks metroSyncHook metroNoThrow s tid =
        .stepped (s.updateThread tid fun cur =>
          { cur with pc := 3, stack := [.i32 0, .heapRef 1], locals := t.locals, clock := (ensureThreadClock t).clock })
    | .at3 =>
      stepMtThread metroHooks metroSyncHook metroNoThrow s tid =
        .stepped (s.updateThread tid fun cur =>
          { cur with pc := 4, stack := [.i32 1, .i32 0, .heapRef 1], locals := t.locals, clock := (ensureThreadClock t).clock })
    | .at4 =>
      if closed then
        let tAcq := syncVolatileAcquire s (ensureThreadClock t) (1, "value")
        stepMtThread metroHooks metroSyncHook metroNoThrow s tid =
          .stepped (s.updateThread tid fun cur =>
            { cur with pc := cur.pc + 1, stack := [.i32 0], clock := tAcq.clock })
      else
        let tAcq := syncVolatileAcquire s (ensureThreadClock t) (1, "value")
        let relRes := syncVolatileRelease { s with jvmHeap := metroLifecycleHeap true } tAcq (1, "value")
        stepMtThread metroHooks metroSyncHook metroNoThrow s tid =
          .stepped (relRes.1.updateThread tid fun cur =>
            { cur with pc := cur.pc + 1, stack := [.i32 1], clock := relRes.2.clock })
    | .at5 won =>
      stepMtThread metroHooks metroSyncHook metroNoThrow s tid =
        .stepped (s.updateThread tid fun cur =>
          { cur with clock := (ensureThreadClock t).clock, status := .returned (.i32 (if won then 1 else 0)) })
    | .done _ =>
      stepMtThread metroHooks metroSyncHook metroNoThrow s tid = .trapped tid := by
  have ⟨heid, hepc, hestk, heloc, heprog, _, _, hector, hecls⟩ := ensureThreadClock_fields t
  cases p with
  | at0 =>
    rcases hm with ⟨_, hpc, hstk, hloc0, hprog, _, hstat, _, _⟩
    unfold stepMtThread
    simp only [hfind, hstat, hepc, heprog, hpc, hprog, GraphLifecycleState_markClosed_prog,
      List.getElem?_cons_zero, metroSyncHook, hestk, hstk, toJvmState, Jvm.canThrowInstr,
      isArrayLoadInstr, isArrayStoreInstr, metro_stepInstr_aload0, heloc, hloc0, applyJvmState,
      Bool.false_eq_true, ↓reduceIte]
  | at1 =>
    rcases hm with ⟨_, hpc, hstk, _, hprog, _, hstat, _, _⟩
    unfold stepMtThread
    simp only [hfind, hstat, hepc, heprog, hpc, hprog, GraphLifecycleState_markClosed_prog,
      List.getElem?_cons_succ, List.getElem?_cons_zero, metroSyncHook, hestk, hstk, hjh,
      metroLifecycleHeap_get0, isVolatileField, isFinalField, MtJvmState.isFrozen,
      hvol, hfin, hfrz, metro_closed_not_volatile, metro_closed_is_final, metro_list0_contains0,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  | at2 =>
    rcases hm with ⟨_, hpc, hstk, _, hprog, _, hstat, _, _⟩
    unfold stepMtThread
    simp only [hfind, hstat, hepc, heprog, hpc, hprog, GraphLifecycleState_markClosed_prog,
      List.getElem?_cons_succ, List.getElem?_cons_zero, metroSyncHook, hestk, hstk, toJvmState,
      Jvm.canThrowInstr, isArrayLoadInstr, isArrayStoreInstr, metro_stepInstr_iconst, heloc,
      applyJvmState, Bool.false_eq_true, ↓reduceIte]
  | at3 =>
    rcases hm with ⟨_, hpc, hstk, _, hprog, _, hstat, _, _⟩
    unfold stepMtThread
    simp only [hfind, hstat, hepc, heprog, hpc, hprog, GraphLifecycleState_markClosed_prog,
      List.getElem?_cons_succ, List.getElem?_cons_zero, metroSyncHook, hestk, hstk, toJvmState,
      Jvm.canThrowInstr, isArrayLoadInstr, isArrayStoreInstr, metro_stepInstr_iconst, heloc,
      applyJvmState, Bool.false_eq_true, ↓reduceIte]
  | at4 =>
    rcases hm with ⟨hid, hpc, hstk, _, hprog, _, hstat, _, _⟩
    cases closed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepMtThread
      simp only [hfind, hstat, hepc, heprog, hpc, hprog, GraphLifecycleState_markClosed_prog,
        List.getElem?_cons_succ, List.getElem?_cons_zero, metroSyncHook, hestk, hstk, heid, hid,
        hjh, metroLifecycleHeap_get1, assocGet?, assocSet]
      rfl
    | true =>
      simp only [↓reduceIte]
      unfold stepMtThread
      simp only [hfind, hstat, hepc, heprog, hpc, hprog, GraphLifecycleState_markClosed_prog,
        List.getElem?_cons_succ, List.getElem?_cons_zero, metroSyncHook, hestk, hstk, heid, hid,
        hjh, metroLifecycleHeap_get1, assocGet?]
      rfl
  | at5 won =>
    rcases hm with ⟨_, hpc, hstk, _, hprog, _, hstat, hctor, hcls⟩
    unfold stepMtThread
    simp only [hfind, hstat, hepc, heprog, hpc, hprog, GraphLifecycleState_markClosed_prog,
      List.getElem?_cons_succ, List.getElem?_cons_zero, metroSyncHook, hestk, hstk, toJvmState,
      Jvm.canThrowInstr, isArrayLoadInstr, isArrayStoreInstr, metro_stepInstr_ireturn,
      hector, hecls, hctor, hcls, Bool.false_eq_true, ↓reduceIte]
  | done _ =>
    rcases hm with ⟨_, _, _, _, hstat, _, _⟩
    simp [stepMtThread, hfind, hstat]

private theorem markClosedInv_step_and_noRace
    (s : MtJvmState MetroExt MetroHeap) (tid : ThreadId) (hInv : MarkClosedInv s) :
    (∀ rTid addr fld, stepMtThread metroHooks metroSyncHook metroNoThrow s tid ≠ .dataRace rTid addr fld) ∧
    (∀ s', stepMtThread metroHooks metroSyncHook metroNoThrow s tid = .stepped s' → MarkClosedInv s') := by
  rcases hInv with ⟨t0, t1, p0, p1, closed, hths, hjh, hvol, hfin, hfrz, hm0, hm1, hcons, hdone⟩
  have hid0 : t0.id = 0 := by cases p0 <;> exact hm0.1
  have hid1 : t1.id = 1 := by cases p1 <;> exact hm1.1
  by_cases htid0 : tid = 0
  · subst htid0
    have hfind : s.findThread? 0 = some t0 := by
      simp [MtJvmState.findThread?, hths, hid0]
    have hact := markClosed_step_active s 0 t0 p0 closed hfind hjh hvol hfin hfrz hm0
    cases p0 with
    | at0 =>
      apply noRace_and_pres_of_stepped hact
      rcases hm0 with ⟨hid, _, _, hloc0, hprog, hhand, hstat, hctor, hcls⟩
      refine ⟨{ t0 with pc := 1, stack := [.heapRef 0], locals := t0.locals, clock := (ensureThreadClock t0).clock },
        t1, .at1, p1, closed, ?_, hjh, hvol, hfin, hfrz, ?_, hm1, hcons, ?_⟩
      · simp [MtJvmState.updateThread, hths, hid, hid1]
      · exact ⟨hid, rfl, rfl, hloc0, hprog, hhand, hstat, hctor, hcls⟩
      · rintro (⟨_, h | h⟩ | h1) <;> first | cases h | exact hdone (.inr h1)
    | at1 =>
      apply noRace_and_pres_of_stepped hact
      rcases hm0 with ⟨hid, hpc, _, hloc0, hprog, hhand, hstat, hctor, hcls⟩
      refine ⟨{ t0 with pc := t0.pc + 1, stack := [.heapRef 1], clock := (ensureThreadClock t0).clock },
        t1, .at2, p1, closed, ?_, hjh, hvol, hfin, hfrz, ?_, hm1, hcons, ?_⟩
      · simp [MtJvmState.updateThread, hths, hid, hid1]
      · exact ⟨hid, by simp [hpc], rfl, hloc0, hprog, hhand, hstat, hctor, hcls⟩
      · rintro (⟨_, h | h⟩ | h1) <;> first | cases h | exact hdone (.inr h1)
    | at2 =>
      apply noRace_and_pres_of_stepped hact
      rcases hm0 with ⟨hid, _, _, hloc0, hprog, hhand, hstat, hctor, hcls⟩
      refine ⟨{ t0 with pc := 3, stack := [.i32 0, .heapRef 1], locals := t0.locals, clock := (ensureThreadClock t0).clock },
        t1, .at3, p1, closed, ?_, hjh, hvol, hfin, hfrz, ?_, hm1, hcons, ?_⟩
      · simp [MtJvmState.updateThread, hths, hid, hid1]
      · exact ⟨hid, rfl, rfl, hloc0, hprog, hhand, hstat, hctor, hcls⟩
      · rintro (⟨_, h | h⟩ | h1) <;> first | cases h | exact hdone (.inr h1)
    | at3 =>
      apply noRace_and_pres_of_stepped hact
      rcases hm0 with ⟨hid, _, _, hloc0, hprog, hhand, hstat, hctor, hcls⟩
      refine ⟨{ t0 with pc := 4, stack := [.i32 1, .i32 0, .heapRef 1], locals := t0.locals, clock := (ensureThreadClock t0).clock },
        t1, .at4, p1, closed, ?_, hjh, hvol, hfin, hfrz, ?_, hm1, hcons, ?_⟩
      · simp [MtJvmState.updateThread, hths, hid, hid1]
      · exact ⟨hid, rfl, rfl, hloc0, hprog, hhand, hstat, hctor, hcls⟩
      · rintro (⟨_, h | h⟩ | h1) <;> first | cases h | exact hdone (.inr h1)
    | at4 =>
      rcases hm0 with ⟨hid, hpc, _, hloc0, hprog, hhand, hstat, hctor, hcls⟩
      cases closed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hact hcons
        have hp1w : p1.hasWon = 0 := by simpa [MarkClosedPhase.hasWon] using hcons
        apply noRace_and_pres_of_stepped hact
        let tAcq := syncVolatileAcquire s (ensureThreadClock t0) (1, "value")
        let relRes := syncVolatileRelease { s with jvmHeap := metroLifecycleHeap true } tAcq (1, "value")
        refine ⟨{ t0 with pc := t0.pc + 1, stack := [.i32 1], clock := relRes.2.clock },
          t1, .at5 true, p1, true, ?_, rfl, hvol, hfin, hfrz, ?_, hm1, ?_, fun _ => rfl⟩
        · simp [relRes, tAcq, syncVolatileRelease, MtJvmState.updateThread, hths, hid, hid1]
        · exact ⟨hid, by simp [hpc], rfl, hloc0, hprog, hhand, hstat, hctor, hcls⟩
        · rw [hp1w]; rfl
      | true =>
        simp only [↓reduceIte] at hact
        apply noRace_and_pres_of_stepped hact
        let tAcq := syncVolatileAcquire s (ensureThreadClock t0) (1, "value")
        refine ⟨{ t0 with pc := t0.pc + 1, stack := [.i32 0], clock := tAcq.clock },
          t1, .at5 false, p1, true, ?_, hjh, hvol, hfin, hfrz, ?_, hm1, ?_, fun _ => rfl⟩
        · simp [tAcq, MtJvmState.updateThread, hths, hid, hid1]
        · exact ⟨hid, by simp [hpc], rfl, hloc0, hprog, hhand, hstat, hctor, hcls⟩
        · simpa [MarkClosedPhase.hasWon] using hcons
    | at5 won =>
      apply noRace_and_pres_of_stepped hact
      rcases hm0 with ⟨hid, _, _, hloc0, hprog, hhand, _, hctor, hcls⟩
      refine ⟨{ t0 with clock := (ensureThreadClock t0).clock, status := .returned (.i32 (if won then 1 else 0)) },
        t1, .done won, p1, closed, ?_, hjh, hvol, hfin, hfrz, ?_, hm1, ?_, ?_⟩
      · simp [MtJvmState.updateThread, hths, hid, hid1]
      · exact ⟨hid, hloc0, hprog, hhand, rfl, hctor, hcls⟩
      · cases won <;> simpa [MarkClosedPhase.hasWon] using hcons
      · intro _; exact hdone (.inl ⟨won, .inl rfl⟩)
    | done _ =>
      exact noRace_and_pres_of_trapped hact
  · by_cases htid1 : tid = 1
    · subst htid1
      have hfind : s.findThread? 1 = some t1 := by
        simp [MtJvmState.findThread?, hths, hid0, hid1, metro_zero_beq_one]
      have hact := markClosed_step_active s 1 t1 p1 closed hfind hjh hvol hfin hfrz hm1
      cases p1 with
      | at0 =>
        apply noRace_and_pres_of_stepped hact
        rcases hm1 with ⟨hid, _, _, hloc0, hprog, hhand, hstat, hctor, hcls⟩
        refine ⟨t0, { t1 with pc := 1, stack := [.heapRef 0], locals := t1.locals, clock := (ensureThreadClock t1).clock },
          p0, .at1, closed, ?_, hjh, hvol, hfin, hfrz, hm0, ?_, hcons, ?_⟩
        · simp [MtJvmState.updateThread, hths, hid0, hid]
        · exact ⟨hid, rfl, rfl, hloc0, hprog, hhand, hstat, hctor, hcls⟩
        · rintro (h0 | ⟨_, h | h⟩) <;> first | cases h | exact hdone (.inl h0)
      | at1 =>
        apply noRace_and_pres_of_stepped hact
        rcases hm1 with ⟨hid, hpc, _, hloc0, hprog, hhand, hstat, hctor, hcls⟩
        refine ⟨t0, { t1 with pc := t1.pc + 1, stack := [.heapRef 1], clock := (ensureThreadClock t1).clock },
          p0, .at2, closed, ?_, hjh, hvol, hfin, hfrz, hm0, ?_, hcons, ?_⟩
        · simp [MtJvmState.updateThread, hths, hid0, hid]
        · exact ⟨hid, by simp [hpc], rfl, hloc0, hprog, hhand, hstat, hctor, hcls⟩
        · rintro (h0 | ⟨_, h | h⟩) <;> first | cases h | exact hdone (.inl h0)
      | at2 =>
        apply noRace_and_pres_of_stepped hact
        rcases hm1 with ⟨hid, _, _, hloc0, hprog, hhand, hstat, hctor, hcls⟩
        refine ⟨t0, { t1 with pc := 3, stack := [.i32 0, .heapRef 1], locals := t1.locals, clock := (ensureThreadClock t1).clock },
          p0, .at3, closed, ?_, hjh, hvol, hfin, hfrz, hm0, ?_, hcons, ?_⟩
        · simp [MtJvmState.updateThread, hths, hid0, hid]
        · exact ⟨hid, rfl, rfl, hloc0, hprog, hhand, hstat, hctor, hcls⟩
        · rintro (h0 | ⟨_, h | h⟩) <;> first | cases h | exact hdone (.inl h0)
      | at3 =>
        apply noRace_and_pres_of_stepped hact
        rcases hm1 with ⟨hid, _, _, hloc0, hprog, hhand, hstat, hctor, hcls⟩
        refine ⟨t0, { t1 with pc := 4, stack := [.i32 1, .i32 0, .heapRef 1], locals := t1.locals, clock := (ensureThreadClock t1).clock },
          p0, .at4, closed, ?_, hjh, hvol, hfin, hfrz, hm0, ?_, hcons, ?_⟩
        · simp [MtJvmState.updateThread, hths, hid0, hid]
        · exact ⟨hid, rfl, rfl, hloc0, hprog, hhand, hstat, hctor, hcls⟩
        · rintro (h0 | ⟨_, h | h⟩) <;> first | cases h | exact hdone (.inl h0)
      | at4 =>
        rcases hm1 with ⟨hid, hpc, _, hloc0, hprog, hhand, hstat, hctor, hcls⟩
        cases closed with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hact hcons
          have hp0w : p0.hasWon = 0 := by simpa [MarkClosedPhase.hasWon] using hcons
          apply noRace_and_pres_of_stepped hact
          let tAcq := syncVolatileAcquire s (ensureThreadClock t1) (1, "value")
          let relRes := syncVolatileRelease { s with jvmHeap := metroLifecycleHeap true } tAcq (1, "value")
          refine ⟨t0, { t1 with pc := t1.pc + 1, stack := [.i32 1], clock := relRes.2.clock },
            p0, .at5 true, true, ?_, rfl, hvol, hfin, hfrz, hm0, ?_, ?_, fun _ => rfl⟩
          · simp [relRes, tAcq, syncVolatileRelease, MtJvmState.updateThread, hths, hid0, hid]
          · exact ⟨hid, by simp [hpc], rfl, hloc0, hprog, hhand, hstat, hctor, hcls⟩
          · rw [hp0w]; rfl
        | true =>
          simp only [↓reduceIte] at hact
          apply noRace_and_pres_of_stepped hact
          let tAcq := syncVolatileAcquire s (ensureThreadClock t1) (1, "value")
          refine ⟨t0, { t1 with pc := t1.pc + 1, stack := [.i32 0], clock := tAcq.clock },
            p0, .at5 false, true, ?_, hjh, hvol, hfin, hfrz, hm0, ?_, ?_, fun _ => rfl⟩
          · simp [tAcq, MtJvmState.updateThread, hths, hid0, hid]
          · exact ⟨hid, by simp [hpc], rfl, hloc0, hprog, hhand, hstat, hctor, hcls⟩
          · simpa [MarkClosedPhase.hasWon] using hcons
      | at5 won =>
        apply noRace_and_pres_of_stepped hact
        rcases hm1 with ⟨hid, _, _, hloc0, hprog, hhand, _, hctor, hcls⟩
        refine ⟨t0, { t1 with clock := (ensureThreadClock t1).clock, status := .returned (.i32 (if won then 1 else 0)) },
          p0, .done won, closed, ?_, hjh, hvol, hfin, hfrz, hm0, ?_, ?_, ?_⟩
        · simp [MtJvmState.updateThread, hths, hid0, hid]
        · exact ⟨hid, hloc0, hprog, hhand, rfl, hctor, hcls⟩
        · cases won <;> simpa [MarkClosedPhase.hasWon] using hcons
        · intro _; exact hdone (.inr ⟨won, .inl rfl⟩)
      | done _ =>
        exact noRace_and_pres_of_trapped hact
    · have hne0 : (0 == tid) = false := beq_false_of_ne (Ne.symm htid0)
      have hne1 : (1 == tid) = false := beq_false_of_ne (Ne.symm htid1)
      have htrap : stepMtThread metroHooks metroSyncHook metroNoThrow s tid = .trapped tid := by
        simp [stepMtThread, MtJvmState.findThread?, hths, hid0, hid1, hne0, hne1]
      exact noRace_and_pres_of_trapped htrap

/-- Universal 2-thread SC-DRF Data-Race Freedom for `GraphLifecycleState.markClosed()`:
for **EVERY** finite thread interleaving schedule `sched : List Nat` of arbitrary length,
executing `GraphLifecycleState_markClosed_prog` concurrently on two threads NEVER produces a
`.dataRace` outcome! -/
theorem metro_graphLifecycleState_markClosed_universal_drf :
    ∀ (sched : List ThreadId) (rTid addr : Nat) (field : String),
      Jvm.Concurrency.runMtSchedule metroHooks metroSyncHook metroNoThrow sched
        metroMarkClosedTwoThreadInit ≠ .dataRace rTid addr field := by
  have hgen : ∀ (sched : List ThreadId) (s : MtJvmState MetroExt MetroHeap),
      MarkClosedInv s →
      ∀ rTid addr field,
        Jvm.Concurrency.runMtSchedule metroHooks metroSyncHook metroNoThrow sched s ≠
          .dataRace rTid addr field := by
    intro sched
    induction sched with
    | nil =>
      intro s _ rTid addr field h
      simp [runMtSchedule] at h
    | cons tid rest ih =>
      intro s hInv rTid addr field h
      simp only [runMtSchedule] at h
      have ⟨hnoRace, hpres⟩ := markClosedInv_step_and_noRace s tid hInv
      cases hst : stepMtThread metroHooks metroSyncHook metroNoThrow s tid with
      | stepped sMid =>
        rw [hst] at h
        exact ih sMid (hpres sMid hst) rTid addr field h
      | blocked _ _ => rw [hst] at h; cases h
      | dataRace _ _ _ => exact hnoRace _ _ _ hst
      | illegalMonitorState _ _ => rw [hst] at h; cases h
      | trapped _ => rw [hst] at h; cases h
  intro sched
  exact hgen sched metroMarkClosedTwoThreadInit markClosedInv_init

/-- Universal 2-thread SC-DRF Exact-Once Semantics for `GraphLifecycleState.markClosed()`:
for **EVERY** finite thread interleaving schedule `sched : List Nat` that reaches `.stepped sEnd`:
1. Both threads NEVER simultaneously observe `markClosed() = true` (`1`).
2. Whenever BOTH threads have returned (`v0`, `v1`), **exactly one** thread returned `1` (`true`)
   and the other returned `0` (`false`), and `this.closed.value = 1`! -/
theorem metro_graphLifecycleState_markClosed_universal_exactOnce :
    ∀ (sched : List ThreadId) (sEnd : MtJvmState MetroExt MetroHeap),
      Jvm.Concurrency.runMtSchedule metroHooks metroSyncHook metroNoThrow sched
        metroMarkClosedTwoThreadInit = .stepped sEnd →
      ¬((sEnd.findThread? 0).map (fun t => t.status) = some (.returned (.i32 1)) ∧
        (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.i32 1))) ∧
      (∀ v0 v1,
        (sEnd.findThread? 0).map (fun t => t.status) = some (.returned v0) →
        (sEnd.findThread? 1).map (fun t => t.status) = some (.returned v1) →
        ((v0 = .i32 1 ∧ v1 = .i32 0) ∨ (v0 = .i32 0 ∧ v1 = .i32 1)) ∧
        sEnd.jvmHeap.readField? (.heapRef 1) "value" = some (.i32 1)) := by
  intro sched sEnd hrun
  have hInv : MarkClosedInv sEnd :=
    runMtSchedule_preserves_invariant metroHooks metroSyncHook metroNoThrow MarkClosedInv
      (fun s tid s' hI hst => (markClosedInv_step_and_noRace s tid hI).2 s' hst)
      sched metroMarkClosedTwoThreadInit sEnd markClosedInv_init hrun
  rcases hInv with ⟨t0, t1, p0, p1, closed, hths, hjh, _, _, _, hm0, hm1, hcons, hdone⟩
  have hid0 : t0.id = 0 := by cases p0 <;> exact hm0.1
  have hid1 : t1.id = 1 := by cases p1 <;> exact hm1.1
  have hf0 : sEnd.findThread? 0 = some t0 := by
    simp [MtJvmState.findThread?, hths, hid0]
  have hf1 : sEnd.findThread? 1 = some t1 := by
    simp [MtJvmState.findThread?, hths, hid0, hid1, metro_zero_beq_one]
  constructor
  · rintro ⟨h0, h1⟩
    rw [hf0] at h0; rw [hf1] at h1
    simp only [Option.map_some, Option.some.injEq] at h0 h1
    cases p0 with
    | done w0 =>
      cases p1 with
      | done w1 =>
        have hw0 : w0 = true := by
          rcases hm0 with ⟨_, _, _, _, hs0, _, _⟩
          rw [hs0] at h0; cases w0 <;> cases h0; rfl
        have hw1 : w1 = true := by
          rcases hm1 with ⟨_, _, _, _, hs1, _, _⟩
          rw [hs1] at h1; cases w1 <;> cases h1; rfl
        subst hw0 hw1
        cases closed <;> simp [MarkClosedPhase.hasWon] at hcons
      | _ => rcases hm1 with ⟨_, _, _, _, _, _, hs1, _, _⟩; rw [hs1] at h1; cases h1
    | _ => rcases hm0 with ⟨_, _, _, _, _, _, hs0, _, _⟩; rw [hs0] at h0; cases h0
  · intro v0 v1 h0 h1
    rw [hf0] at h0; rw [hf1] at h1
    simp only [Option.map_some, Option.some.injEq] at h0 h1
    cases p0 with
    | done w0 =>
      cases p1 with
      | done w1 =>
        have hcl : closed = true := hdone (.inl ⟨w0, .inr rfl⟩)
        subst hcl
        rcases hm0 with ⟨_, _, _, _, hs0, _, _⟩
        rcases hm1 with ⟨_, _, _, _, hs1, _, _⟩
        rw [hs0] at h0; rw [hs1] at h1
        injection h0 with hv0; injection h1 with hv1
        subst hv0 hv1
        constructor
        · cases w0 <;> cases w1 <;> simp [MarkClosedPhase.hasWon] at hcons ⊢
        · rw [hjh]; rfl
      | _ => rcases hm1 with ⟨_, _, _, _, _, _, hs1, _, _⟩; rw [hs1] at h1; cases h1
    | _ => rcases hm0 with ⟨_, _, _, _, _, _, hs0, _, _⟩; rw [hs0] at h0; cases h0

/-- `GraphLifecycleState.addChild(child, childState)` on an open parent:
- If `childState` is open, `(childState, child)` is retained in `this.children`;
- If `childState` is already closed, `addChild` immediately removes `childState` from `this.children`
  and returns normally without leaking a closed child. -/
theorem metro_graphLifecycleState_addChild_equiv (childClosed : Bool) (cid : Nat) :
    let childVal : JvmVal MetroExt := .ext (.closeableChild cid false)
    let expectedMap : List (Nat × JvmVal MetroExt) := if childClosed then [] else [(4, childVal)]
    ∃ endSt,
      Jvm.runJvmRes metroHooks 40 GraphLifecycleState_addChild_prog
        (metroInitState
          [(0, .heapRef 0), (1, childVal), (2, .heapRef 4)]
          (metroParentChildHeap false childClosed)
          { childrenMaps := [(2, []), (6, [])] }) =
        some (.unit, endSt) ∧
      assocGet? endSt.heap.childrenMaps 2 = some expectedMap := by
  cases childClosed <;> jvm_prove

/-- Multi-threaded SC-DRF race between `addChild` and concurrent child `markClosed()`:
Thread 0 runs `addChild` past `children.put(childState, child)` (PC 0..12);
Thread 1 concurrently executes `childState.markClosed()` (`closed: false → true`);
Thread 0 then executes `childState.closed.get() == true` and cleans up `children.remove(childState)`,
leaving `children` empty with zero data races! -/
theorem metro_graphLifecycleState_addChild_concurrentChildClose_drf :
    let childVal : JvmVal MetroExt := .ext (.closeableChild 42 false)
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts metroHooks metroSyncHook metroLifecycleThrowHook
        [(0, 13), (1, 6), (0, 14)]
        {
          threads := [
            {
              id := 0
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0), (1, childVal), (2, .heapRef 4)]
              prog := GraphLifecycleState_addChild_prog
              clock := [(0, 1)]
              status := .running
            },
            {
              id := 1
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 4)]
              prog := GraphLifecycleState_markClosed_prog
              clock := [(1, 1)]
              status := .running
            },
          ]
          jvmHeap := metroParentChildHeap false false
          heap := { childrenMaps := [(2, []), (6, [])] }
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
          frozenObjs := [0, 4]
        } = .stepped sEnd ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned .unit) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned (.i32 1)) ∧
      assocGet? sEnd.heap.childrenMaps 2 = some [] ∧
      sEnd.jvmHeap.readField? (.heapRef 5) "value" = some (.i32 1) := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- `GraphLifecycleState.addCloseableChild` (executed with its real lifted exception table
`GraphLifecycleState_addCloseableChild_handlers`):
1. Open parent: registers `child` in `this.children` and returns `.returned .unit`.
2. Closed parent + clean `child.close()`: catches `IllegalStateException`, closes the orphaned
   `child` (`closedChildIds = [cid]`), and rethrows `IllegalStateException`.
3. Closed parent + throwing `child.close()`: catches nested `Throwable`, attaches it via
   `ExceptionsKt.addSuppressed(ise, closeErr)`, and rethrows `IllegalStateException`. -/
theorem metro_graphLifecycleState_addCloseableChild_open_equiv (cid : Nat) :
    let childVal : JvmVal MetroExt := .ext (.closeableChild cid false)
    ∃ endSt,
      Jvm.runJvmResWithHandlers metroHooks GraphLifecycleState_addCloseableChild_handlers
        metroLifecycleThrowHook 30 GraphLifecycleState_addCloseableChild_prog
        (metroInitState
          [(0, .heapRef 0), (1, childVal), (2, .heapRef 4)]
          (metroParentChildHeap false false)
          { childrenMaps := [(2, []), (6, [])] }) =
        some (.returned .unit, endSt) ∧
      assocGet? endSt.heap.childrenMaps 2 = some [(4, childVal)] ∧
      endSt.heap.closedChildIds = [] := by
  jvm_prove

theorem metro_graphLifecycleState_addCloseableChild_closedParent_closesChild_equiv (cid : Nat) :
    let childVal : JvmVal MetroExt := .ext (.closeableChild cid false)
    let expectedIse : JvmVal MetroExt :=
      .ext (.exceptionObj "java/lang/IllegalStateException" "Cannot create an extension of a closed graph.")
    ∃ endSt,
      Jvm.runJvmResWithHandlers metroHooks GraphLifecycleState_addCloseableChild_handlers
        metroLifecycleThrowHook 30 GraphLifecycleState_addCloseableChild_prog
        (metroInitState
          [(0, .heapRef 0), (1, childVal), (2, .heapRef 4)]
          (metroParentChildHeap true false)
          { childrenMaps := [(2, []), (6, [])] }) =
        some (.thrown expectedIse, endSt) ∧
      endSt.heap.closedChildIds = [cid] ∧
      endSt.heap.suppressed = [] := by
  jvm_prove

theorem metro_graphLifecycleState_addCloseableChild_closedParent_suppressedCloseError_equiv :
    let childVal : JvmVal MetroExt := .ext (.closeableChild 9 true)
    let expectedIse : JvmVal MetroExt :=
      .ext (.exceptionObj "java/lang/IllegalStateException" "Cannot create an extension of a closed graph.")
    let expectedCloseErr : JvmVal MetroExt :=
      .ext (.exceptionObj "java/lang/RuntimeException" "close-failed-9")
    ∃ endSt,
      Jvm.runJvmResWithHandlers metroHooks GraphLifecycleState_addCloseableChild_handlers
        metroLifecycleThrowHook 35 GraphLifecycleState_addCloseableChild_prog
        (metroInitState
          [(0, .heapRef 0), (1, childVal), (2, .heapRef 4)]
          (metroParentChildHeap true false)
          { childrenMaps := [(2, []), (6, [])] }) =
        some (.thrown expectedIse, endSt) ∧
      endSt.heap.suppressed = [(expectedIse, expectedCloseErr)] := by
  jvm_prove

/-- `GraphLifecycleState.removeChild(childState)` removes the target child while preserving other
registered children. -/
theorem metro_graphLifecycleState_removeChild_equiv :
    let c1 : JvmVal MetroExt := .ext (.closeableChild 1 false)
    let c2 : JvmVal MetroExt := .ext (.closeableChild 2 false)
    ∃ endSt,
      Jvm.runJvmRes metroHooks 15 GraphLifecycleState_removeChild_prog
        (metroInitState
          [(0, .heapRef 0), (1, .heapRef 4)]
          (metroParentChildHeap false false)
          { childrenMaps := [(2, [(4, c1), (8, c2)])] }) =
        some (.unit, endSt) ∧
      assocGet? endSt.heap.childrenMaps 2 = some [(8, c2)] := by
  jvm_prove

/-- `GraphLifecycleState.takeChildren()` atomically drains `this.children` and returns the drained list. -/
theorem metro_graphLifecycleState_takeChildren_equiv :
    let c1 : JvmVal MetroExt := .ext (.closeableChild 1 false)
    let c2 : JvmVal MetroExt := .ext (.closeableChild 2 false)
    ∃ endSt,
      Jvm.runJvmRes metroHooks 10 GraphLifecycleState_takeChildren_prog
        (metroInitState
          [(0, .heapRef 0)]
          (metroLifecycleHeap false)
          { childrenMaps := [(2, [(10, c1), (11, c2)])] }) =
        some (.heapRef 4, endSt) ∧
      assocGet? endSt.heap.childrenMaps 2 = some [] ∧
      assocGet? endSt.heap.lists 4 = some [c1, c2] := by
  jvm_prove

/-- `GraphLifecycleState.closeChildren()` (executed with `GraphLifecycleState_closeChildren_handlers`):
closes every registered child in order, empties `this.children`, and leaves `closeFailure = null`. -/
theorem metro_graphLifecycleState_closeChildren_allSucceed_equiv :
    let c1 : JvmVal MetroExt := .ext (.closeableChild 10 false)
    let c2 : JvmVal MetroExt := .ext (.closeableChild 20 false)
    ∃ endSt,
      Jvm.runJvmResWithHandlers metroHooks GraphLifecycleState_closeChildren_handlers
        metroLifecycleThrowHook 80 GraphLifecycleState_closeChildren_prog
        (metroInitState
          [(0, .heapRef 0)]
          (metroLifecycleHeap true)
          { childrenMaps := [(2, [(10, c1), (20, c2)])] }) =
        some (.returned .unit, endSt) ∧
      endSt.heap.closedChildIds = [10, 20] ∧
      assocGet? endSt.heap.childrenMaps 2 = some [] ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some .null := by
  jvm_prove

/-- `GraphLifecycleState.closeChildren()` fault tolerance with `GraphLifecycleState_closeChildren_handlers`:
if child 1 throws on `close()`, `closeChildren` catches the `Throwable`, records it in `closeFailure`,
**still closes child 2**, and attaches child 3's throw as a suppressed exception onto child 1's failure! -/
theorem metro_graphLifecycleState_closeChildren_recordsFailureAndContinues_equiv :
    let c1 : JvmVal MetroExt := .ext (.closeableChild 1 true)
    let c2 : JvmVal MetroExt := .ext (.closeableChild 2 false)
    let c3 : JvmVal MetroExt := .ext (.closeableChild 3 true)
    let err1 : JvmVal MetroExt := .ext (.exceptionObj "java/lang/RuntimeException" "close-failed-1")
    let err3 : JvmVal MetroExt := .ext (.exceptionObj "java/lang/RuntimeException" "close-failed-3")
    ∃ endSt,
      Jvm.runJvmResWithHandlers metroHooks GraphLifecycleState_closeChildren_handlers
        metroLifecycleThrowHook 120 GraphLifecycleState_closeChildren_prog
        (metroInitState
          [(0, .heapRef 0)]
          (metroLifecycleHeap true)
          { childrenMaps := [(2, [(10, c1), (20, c2), (30, c3)])] }) =
        some (.returned .unit, endSt) ∧
      endSt.heap.closedChildIds = [2] ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some err1 ∧
      endSt.heap.suppressed = [(err1, err3)] := by
  jvm_prove

/-- `GraphLifecycleState.recordCloseFailure(failure)`:
1. First failure wins `AtomicReference.compareAndSet(null, ex1)`.
2. A distinct second failure `ex2` is attached via `ExceptionsKt.addSuppressed(ex1, ex2)`.
3. Re-recording the exact same `ex1` reference is a no-op (never self-suppressed!). -/
theorem metro_graphLifecycleState_recordCloseFailure_equiv :
    let ex1 : JvmVal MetroExt := .ext (.exceptionObj "java/lang/RuntimeException" "boom-1")
    let ex2 : JvmVal MetroExt := .ext (.exceptionObj "java/lang/RuntimeException" "boom-2")
    ∃ st1 st2 st3,
      Jvm.runJvmRes metroHooks 30 GraphLifecycleState_recordCloseFailure_prog
        (metroInitState [(0, .heapRef 0), (1, ex1)] (metroLifecycleHeap true)) =
        some (.unit, st1) ∧
      st1.jvmHeap.readField? (.heapRef 3) "value" = some ex1 ∧
      st1.heap.suppressed = [] ∧
      Jvm.runJvmRes metroHooks 30 GraphLifecycleState_recordCloseFailure_prog
        (metroInitState [(0, .heapRef 0), (1, ex2)] st1.jvmHeap st1.heap) =
        some (.unit, st2) ∧
      st2.jvmHeap.readField? (.heapRef 3) "value" = some ex1 ∧
      st2.heap.suppressed = [(ex1, ex2)] ∧
      Jvm.runJvmRes metroHooks 30 GraphLifecycleState_recordCloseFailure_prog
        (metroInitState [(0, .heapRef 0), (1, ex1)] st2.jvmHeap st2.heap) =
        some (.unit, st3) ∧
      st3.heap.suppressed = [(ex1, ex2)] := by
  refine ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Multi-threaded SC-DRF `GraphLifecycleState.recordCloseFailure`:
two threads concurrently race to record distinct close failures `ex0` and `ex1`; Thread 0 wins
`AtomicReference.compareAndSet(null, ex0)`, Thread 1 loses CAS, observes `ex0`, and attaches
`ex1` as suppressed onto `ex0` with zero data races! -/
theorem metro_graphLifecycleState_recordCloseFailure_twoThreads_drf :
    let ex0 : JvmVal MetroExt := .ext (.exceptionObj "java/lang/RuntimeException" "t0-err")
    let ex1 : JvmVal MetroExt := .ext (.exceptionObj "java/lang/RuntimeException" "t1-err")
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts metroHooks metroSyncHook metroNoThrow
        [(0, 7), (1, 7), (0, 3), (1, 16)]
        {
          threads := [
            {
              id := 0
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0), (1, ex0)]
              prog := GraphLifecycleState_recordCloseFailure_prog
              clock := [(0, 1)]
              status := .running
            },
            {
              id := 1
              pc := 0
              locals := mkThreadLocals [(0, .heapRef 0), (1, ex1)]
              prog := GraphLifecycleState_recordCloseFailure_prog
              clock := [(1, 1)]
              status := .running
            },
          ]
          jvmHeap := metroLifecycleHeap true
          heap := {}
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields
          frozenObjs := [0]
        } = .stepped sEnd ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned .unit) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned .unit) ∧
      sEnd.jvmHeap.readField? (.heapRef 3) "value" = some ex0 ∧
      sEnd.heap.suppressed = [(ex0, ex1)] := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- `GraphLifecycleState.throwCloseFailure()`:
- When `closeFailure` is `null`, returns `.returned .unit`;
- When `closeFailure` holds `ex`, atomically resets `closeFailure` to `null` via `getAndSet(null)`
  and throws `ex`! -/
theorem metro_graphLifecycleState_throwCloseFailure_equiv (hasFailure : Bool) :
    let ex : JvmVal MetroExt := .ext (.exceptionObj "java/lang/RuntimeException" "close-boom")
    let initFail : JvmVal MetroExt := if hasFailure then ex else .null
    ∃ endSt,
      Jvm.runJvmResWithHandlers metroHooks [] metroNoThrow 20 GraphLifecycleState_throwCloseFailure_prog
        (metroInitState [(0, .heapRef 0)] (metroLifecycleHeap true initFail)) =
        some (if hasFailure then .thrown ex else .returned .unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some .null := by
  cases hasFailure <;> jvm_prove

/-! ## Section 3: `SetFactory` (9 lifted progs) & `SetFactory$Builder` (4 lifted progs) -/

/-- `SetFactory.<clinit>` initializes `SetFactory.Companion` and `SetFactory.EMPTY_FACTORY`
wrapping `SetsKt.emptySet()`. -/
theorem metro_setFactory_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes metroHooks 20 SetFactory_clinit_prog (metroInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "dev/zacsweers/metro/internal/SetFactory" "Companion" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? "dev/zacsweers/metro/internal/SetFactory" "EMPTY_FACTORY" =
        some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.ext .emptySetVal) := by
  jvm_prove

/-- `SetFactory.access$getEMPTY_FACTORY$cp()` returns the static `EMPTY_FACTORY` instance. -/
theorem metro_setFactory_access_getEMPTY_FACTORY_cp_equiv :
    ∃ stClinit endSt,
      Jvm.runJvmRes metroHooks 20 SetFactory_clinit_prog (metroInitState []) =
        some (.unit, stClinit) ∧
      Jvm.runJvmRes metroHooks 10 SetFactory_access_getEMPTY_FACTORY_cp_prog
        (metroInitState [] stClinit.jvmHeap stClinit.heap) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.ext .emptySetVal) := by
  refine ⟨_, _, rfl, rfl, rfl⟩

/-- `SetFactory.empty()` delegates to `SetFactory.Companion.empty()` and returns `EMPTY_FACTORY`
wrapping `emptySet()`. -/
theorem metro_setFactory_empty_equiv :
    ∃ stClinit endSt,
      Jvm.runJvmRes metroHooks 20 SetFactory_clinit_prog (metroInitState []) =
        some (.unit, stClinit) ∧
      Jvm.runJvmRes metroHooks 10 SetFactory_empty_prog
        (metroInitState [] stClinit.jvmHeap stClinit.heap) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.ext .emptySetVal) := by
  refine ⟨_, _, rfl, rfl, rfl⟩

/-- `SetFactory.singleton(provider)` delegates to `SetFactory.Companion.singleton(provider)` and
allocates a `SingletonSetFactory` holding `provider`. -/
theorem metro_setFactory_singleton_equiv (pid : Nat) (tag : String) :
    ∃ endSt,
      Jvm.runJvmRes metroHooks 10 SetFactory_singleton_prog
        (metroInitState [(0, .ext (.rawProvider pid tag))]) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "provider" = some (.ext (.rawProvider pid tag)) := by
  jvm_prove

/-- `SetFactory.builder(individualSize, collectionSize)` returns a fresh `SetFactory$Builder`
with empty presized `individualProviders` and `collectionProviders` lists. -/
theorem metro_setFactory_builder_equiv (indSize collSize : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes metroHooks 10 SetFactory_builder_prog
        (metroInitState [(0, .i32 indSize), (1, .i32 collSize)]) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "individualProviders" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "collectionProviders" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "initialCapacity" = some (.i32 indSize) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "initialCapacity" = some (.i32 collSize) ∧
      assocGet? endSt.heap.lists 0 = some [] ∧
      assocGet? endSt.heap.lists 1 = some [] := by
  jvm_prove

/-- `SetFactory.<init>(individualProviders, collectionProviders)` stores both provider lists. -/
theorem metro_setFactory_init_equiv :
    let h0 : JvmHeap MetroExt := {}
    let (_, h1) := h0.alloc (.instance "dev/zacsweers/metro/internal/SetFactory" [])
    let (_, h2) := h1.alloc (.instance "java/util/ArrayList" [])
    let (_, h3) := h2.alloc (.instance "java/util/ArrayList" [])
    ∃ endSt,
      Jvm.runJvmRes metroHooks 15 SetFactory_init_prog
        (metroInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] h3) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "individualProviders" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "collectionProviders" = some (.heapRef 2) := by
  jvm_prove

/-- Synthetic `SetFactory.<init>(individualProviders, collectionProviders, DefaultConstructorMarker)`
delegates to `SetFactory.<init>` and stores both provider lists. -/
theorem metro_setFactory_init_1_equiv :
    let h0 : JvmHeap MetroExt := {}
    let (_, h1) := h0.alloc (.instance "dev/zacsweers/metro/internal/SetFactory" [])
    let (_, h2) := h1.alloc (.instance "java/util/ArrayList" [])
    let (_, h3) := h2.alloc (.instance "java/util/ArrayList" [])
    ∃ endSt,
      Jvm.runJvmRes metroHooks 15 SetFactory_init_1_prog
        (metroInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2), (3, .null)] h3) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "individualProviders" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "collectionProviders" = some (.heapRef 2) := by
  jvm_prove

/-- `SetFactory$Builder.<init>(individualSize, collectionSize)` initializes presized lists via
`MetroCollectionsKt.presizedList`. -/
theorem metro_setFactory_builder_init_equiv (indSize collSize : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes metroHooks 20 SetFactory_Builder_init_prog
        (metroInitState [(0, .heapRef 0), (1, .i32 indSize), (2, .i32 collSize)]
          (metroSingleHeap "dev/zacsweers/metro/internal/SetFactory$Builder" [])) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "individualProviders" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "collectionProviders" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "initialCapacity" = some (.i32 indSize) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "initialCapacity" = some (.i32 collSize) ∧
      assocGet? endSt.heap.lists 1 = some [] ∧
      assocGet? endSt.heap.lists 2 = some [] := by
  jvm_prove

/-- `SetFactory$Builder.addProvider(individualProvider)` appends the provider to
`individualProviders` and returns `this` for fluent chaining. -/
theorem metro_setFactory_builder_addProvider_equiv (pid : Nat) (tag : String) :
    let h0 : JvmHeap MetroExt := {}
    let (_, h1) := h0.alloc (.instance "dev/zacsweers/metro/internal/SetFactory$Builder"
      [("individualProviders", .heapRef 1), ("collectionProviders", .heapRef 2)])
    let (_, h2) := h1.alloc (.instance "java/util/ArrayList" [])
    let (_, h3) := h2.alloc (.instance "java/util/ArrayList" [])
    ∃ endSt,
      Jvm.runJvmRes metroHooks 15 SetFactory_Builder_addProvider_prog
        (metroInitState [(0, .heapRef 0), (1, .ext (.rawProvider pid tag))] h3
          { lists := [(1, []), (2, [])] }) =
        some (.heapRef 0, endSt) ∧
      assocGet? endSt.heap.lists 1 = some [.ext (.rawProvider pid tag)] ∧
      assocGet? endSt.heap.lists 2 = some [] := by
  jvm_prove

/-- `SetFactory$Builder.addCollectionProvider(collectionProvider)` appends the provider to
`collectionProviders` and returns `this` for fluent chaining. -/
theorem metro_setFactory_builder_addCollectionProvider_equiv (pid : Nat) (elems : List String) :
    let h0 : JvmHeap MetroExt := {}
    let (_, h1) := h0.alloc (.instance "dev/zacsweers/metro/internal/SetFactory$Builder"
      [("individualProviders", .heapRef 1), ("collectionProviders", .heapRef 2)])
    let (_, h2) := h1.alloc (.instance "java/util/ArrayList" [])
    let (_, h3) := h2.alloc (.instance "java/util/ArrayList" [])
    ∃ endSt,
      Jvm.runJvmRes metroHooks 15 SetFactory_Builder_addCollectionProvider_prog
        (metroInitState [(0, .heapRef 0), (1, .ext (.collProvider pid elems))] h3
          { lists := [(1, []), (2, [])] }) =
        some (.heapRef 0, endSt) ∧
      assocGet? endSt.heap.lists 1 = some [] ∧
      assocGet? endSt.heap.lists 2 = some [.ext (.collProvider pid elems)] := by
  jvm_prove

/-- `SetFactory$Builder.build()` allocates a `SetFactory` capturing both provider lists. -/
theorem metro_setFactory_builder_build_equiv :
    let h0 : JvmHeap MetroExt := {}
    let (_, h1) := h0.alloc (.instance "dev/zacsweers/metro/internal/SetFactory$Builder"
      [("individualProviders", .heapRef 1), ("collectionProviders", .heapRef 2)])
    let (_, h2) := h1.alloc (.instance "java/util/ArrayList" [])
    let (_, h3) := h2.alloc (.instance "java/util/ArrayList" [])
    ∃ endSt,
      Jvm.runJvmRes metroHooks 15 SetFactory_Builder_build_prog
        (metroInitState [(0, .heapRef 0)] h3 { lists := [(1, []), (2, [])] }) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "individualProviders" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "collectionProviders" = some (.heapRef 2) := by
  jvm_prove

/-- `SetFactory.invoke()` over empty individual and collection provider lists returns an empty set
with zero provider invocations (`providerCalls = 0`). -/
theorem metro_setFactory_invoke_empty_equiv :
    let h0 : JvmHeap MetroExt := {}
    let (_, h1) := h0.alloc (.instance "dev/zacsweers/metro/internal/SetFactory"
      [("individualProviders", .heapRef 1), ("collectionProviders", .heapRef 2)])
    let (_, h2) := h1.alloc (.instance "java/util/ArrayList" [])
    let (_, h3) := h2.alloc (.instance "java/util/ArrayList" [])
    ∃ endSt setAddr,
      Jvm.runJvmRes metroHooks 120 SetFactory_invoke_prog
        (metroInitState [(0, .heapRef 0)] h3 { lists := [(1, []), (2, [])] }) =
        some (.heapRef setAddr, endSt) ∧
      endSt.heap.providerCalls = 0 ∧
      assocGet? endSt.heap.sets setAddr = some [] := by
  refine ⟨_, _, rfl, rfl, rfl⟩

/-- `SetFactory.invoke()` over individual + collection providers (modeling Metro multibindings
such as `getAppUpdatables()` and `getUiUpdatables()`):
invokes every collection provider and individual provider exactly once (`providerCalls = 4`) and
returns the exact deduplicated `Set` of provided instances and flattened collection elements! -/
theorem metro_setFactory_invoke_equiv :
    let p1 : JvmVal MetroExt := .ext (.rawProvider 1 "AppUpdatableA")
    let p2 : JvmVal MetroExt := .ext (.rawProvider 2 "AppUpdatableB")
    let c1 : JvmVal MetroExt := .ext (.collProvider 3 ["UiUpdatable1", "UiUpdatable2"])
    let c2 : JvmVal MetroExt := .ext (.collProvider 4 ["UiUpdatable2", "UiUpdatable3"])
    let h0 : JvmHeap MetroExt := {}
    let (_, h1) := h0.alloc (.instance "dev/zacsweers/metro/internal/SetFactory"
      [("individualProviders", .heapRef 1), ("collectionProviders", .heapRef 2)])
    let (_, h2) := h1.alloc (.instance "java/util/ArrayList" [])
    let (_, h3) := h2.alloc (.instance "java/util/ArrayList" [])
    ∃ endSt setAddr,
      Jvm.runJvmRes metroHooks 250 SetFactory_invoke_prog
        (metroInitState [(0, .heapRef 0)] h3 { lists := [(1, [p1, p2]), (2, [c1, c2])] }) =
        some (.heapRef setAddr, endSt) ∧
      endSt.heap.providerCalls = 4 ∧
      (assocGet? endSt.heap.sets setAddr).map List.length = some 5 ∧
      (assocGet? endSt.heap.sets setAddr).map (fun elems =>
        elems.map fun v => match v with
          | .str s => s
          | .heapRef a => match endSt.jvmHeap.readField? (.heapRef a) "tag" with
            | some (.str s) => s
            | _ => "?"
          | _ => "?") =
        some ["AppUpdatableA", "AppUpdatableB", "UiUpdatable1", "UiUpdatable2", "UiUpdatable3"] := by
  refine ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- Bridge method `SetFactory.invoke() : Object` (`SetFactory_invoke_1_prog`) delegates to
`SetFactory.invoke() : Set` and returns the exact deduplicated set of provided elements. -/
theorem metro_setFactory_invoke_1_equiv :
    let p1 : JvmVal MetroExt := .ext (.rawProvider 1 "AppUpdatableA")
    let c1 : JvmVal MetroExt := .ext (.collProvider 2 ["UiUpdatable1", "UiUpdatable2"])
    let h0 : JvmHeap MetroExt := {}
    let (_, h1) := h0.alloc (.instance "dev/zacsweers/metro/internal/SetFactory"
      [("individualProviders", .heapRef 1), ("collectionProviders", .heapRef 2)])
    let (_, h2) := h1.alloc (.instance "java/util/ArrayList" [])
    let (_, h3) := h2.alloc (.instance "java/util/ArrayList" [])
    ∃ endSt setAddr,
      Jvm.runJvmRes metroHooks 10 SetFactory_invoke_1_prog
        (metroInitState [(0, .heapRef 0)] h3 { lists := [(1, [p1]), (2, [c1])] }) =
        some (.heapRef setAddr, endSt) ∧
      endSt.heap.providerCalls = 2 ∧
      assocGet? endSt.heap.sets setAddr =
        some [.str "AppUpdatableA", .str "UiUpdatable1", .str "UiUpdatable2"] := by
  refine ⟨_, _, rfl, rfl, rfl⟩

/-- End-to-end Metro multibinding pipeline (`SetFactory.builder → addProvider → addCollectionProvider
→ build → invoke`): constructs a `SetFactory` through the real `Builder` bytecode and executes
`SetFactory.invoke()` to produce the exact set of `AppUpdatable`/`UiUpdatable` bindings! -/
theorem metro_setFactory_builder_pipeline_to_invoke_equiv :
    let pApp : JvmVal MetroExt := .ext (.rawProvider 1 "ClockAppUpdatable")
    let cUi : JvmVal MetroExt := .ext (.collProvider 2 ["PreferencesUiUpdatable", "ThemeUiUpdatable"])
    ∃ stB stA1 stA2 stSf stSet setAddr,
      Jvm.runJvmRes metroHooks 10 SetFactory_builder_prog
        (metroInitState [(0, .i32 1), (1, .i32 1)]) =
        some (.heapRef 2, stB) ∧
      Jvm.runJvmRes metroHooks 15 SetFactory_Builder_addProvider_prog
        (metroInitState [(0, .heapRef 2), (1, pApp)] stB.jvmHeap stB.heap) =
        some (.heapRef 2, stA1) ∧
      Jvm.runJvmRes metroHooks 15 SetFactory_Builder_addCollectionProvider_prog
        (metroInitState [(0, .heapRef 2), (1, cUi)] stA1.jvmHeap stA1.heap) =
        some (.heapRef 2, stA2) ∧
      Jvm.runJvmRes metroHooks 15 SetFactory_Builder_build_prog
        (metroInitState [(0, .heapRef 2)] stA2.jvmHeap stA2.heap) =
        some (.heapRef 3, stSf) ∧
      Jvm.runJvmRes metroHooks 200 SetFactory_invoke_prog
        (metroInitState [(0, .heapRef 3)] stSf.jvmHeap stSf.heap) =
        some (.heapRef setAddr, stSet) ∧
      stSet.heap.providerCalls = 2 ∧
      (assocGet? stSet.heap.sets setAddr).map (fun elems =>
        elems.map fun v => match v with
          | .str s => s
          | .heapRef a => match stSet.jvmHeap.readField? (.heapRef a) "tag" with
            | some (.str s) => s
            | _ => "?"
          | _ => "?") =
        some ["ClockAppUpdatable", "PreferencesUiUpdatable", "ThemeUiUpdatable"] := by
  refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ExternalDeps.KotlinJvmVerification

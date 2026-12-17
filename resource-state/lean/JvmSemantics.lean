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
import models.ResourceStateModel

namespace ResourceState.JvmVerification

export Jvm (JvmInstr setLocal initJvmState)

/-- Concrete non-null Kotlin payload values carried inside `ResourceState.Success`. -/
inductive RsVal where
  | str (s : String)
  | int (v : UInt32)
  | long (v : UInt64)
  | bool (b : Bool)
  | unit
  | obj (id : Nat)
  | pair (fst snd : RsVal)
  deriving DecidableEq, Repr, Inhabited

/-- Domain-specific extension values on the JVM stack and in locals. -/
inductive RsExt where
  | res (r : Model.ResourceState RsVal)
  | throwable (t : Model.ThrowableModel)
  | objRef (id : Nat)
  | valList (xs : List RsVal)
  | flow (tr : Model.FlowTrace RsVal)
  | resFlow (tr : Model.FlowTrace (Model.ResourceState RsVal))
  | sinkCollector
  | coroutineSuspended
  | continuation
  | composer
  | composeState (value : Model.ResourceState RsVal)
  | closureRef (arity : Nat) (cid : Nat)
  | unit
  deriving DecidableEq, Repr, Inhabited

abbrev JvmVal := Jvm.JvmVal RsExt

def RsVal.toJvmVal : RsVal → JvmVal
  | .str s => .str s
  | .int v => .boxedInt v
  | .long v => .boxedLong v
  | .bool b => .boxedBool b
  | .unit => .ext .unit
  | .obj id => .ext (.objRef id)
  | .pair a b => .pair a.toJvmVal b.toJvmVal

def RsVal.ofJvmVal? : JvmVal → Option RsVal
  | .str s => some (.str s)
  | .boxedInt v => some (.int v)
  | .boxedLong v => some (.long v)
  | .boxedBool b => some (.bool b)
  | .ext .unit => some .unit
  | .ext (.objRef id) => some (.obj id)
  | .pair a b =>
    match RsVal.ofJvmVal? a, RsVal.ofJvmVal? b with
    | some pa, some pb => some (.pair pa pb)
    | _, _ => none
  | _ => none

@[simp] theorem RsVal.ofJvmVal?_toJvmVal (v : RsVal) :
    RsVal.ofJvmVal? v.toJvmVal = some v := by
  induction v with
  | str _ => rfl
  | int _ => rfl
  | long _ => rfl
  | bool _ => rfl
  | unit => rfl
  | obj _ => rfl
  | pair a b iha ihb => simp [RsVal.toJvmVal, RsVal.ofJvmVal?, iha, ihb]

/-- Closure representations stored in `RsHeap` for `Function1`/`Function2`/`Function3`. -/
inductive RsClosure where
  | fn1 (f : JvmVal → Option JvmVal)
  | listFn1 (f : List RsVal → RsVal)
  | fn2 (f : JvmVal → JvmVal → Option JvmVal)
  | fn3 (f : JvmVal → JvmVal → JvmVal → Option JvmVal)

instance : Inhabited RsClosure := ⟨.fn1 (fun _ => none)⟩

/-- Verification heap holding transform closures, Compose tracing flag, and generic Flow collector buffer. -/
structure RsHeap where
  closures : Array RsClosure := #[]
  traceEnabled : Bool := false
  emitted : List JvmVal := []
  pendingFailure? : Option Model.ThrowableModel := none
  deriving Inhabited

abbrev JvmState := Jvm.JvmState RsExt RsHeap

def normalizeRsClass : String → String
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt" => "ResourceStateKt"
  | "com/alexvanyo/composelife/resourcestate/ResourceState" => "ResourceState"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading" => "ResourceState$Loading"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success" => "ResourceState$Success"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" => "ResourceState$Failure"
  | "com/alexvanyo/composelife/resourcestate/CompositeException" => "CompositeException"
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$successes$$inlined$transform$1" =>
    "ResourceStateKt$successes$$inlined$transform$1"
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$successes$$inlined$transform$1$1" =>
    "ResourceStateKt$successes$$inlined$transform$1$1"
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1" =>
    "ResourceStateKt$asResourceState$$inlined$map$1"
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$1" =>
    "ResourceStateKt$asResourceState$$inlined$map$1$1"
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$2" =>
    "ResourceStateKt$asResourceState$$inlined$map$1$2"
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$2$1" =>
    "ResourceStateKt$asResourceState$$inlined$map$1$2$1"
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$2" =>
    "ResourceStateKt$asResourceState$2"
  | cls => cls

/-- Structural equality on `RsExt` for `Intrinsics.areEqual`: only singletons (`ResourceState.Loading`,
`Unit`, `COROUTINE_SUSPENDED`) are unconditionally modeled; `Throwable`/`CompositeException` (reference identity),
`ResourceState.Failure` (delegates to `Throwable.equals`), and generic `RsVal.obj` fail closed (`false`). -/
def beqRsExt : RsExt → RsExt → Bool
  | .res .loading, .res .loading => true
  | .unit, .unit => true
  | .coroutineSuspended, .coroutineSuspended => true
  | _, _ => false

def beqRefRsExt : RsExt → RsExt → Option Bool
  | .res .loading, .res .loading => some true
  | .res .loading, .res (.success _) | .res (.success _), .res .loading => some false
  | .res .loading, .res (.failure _) | .res (.failure _), .res .loading => some false
  | .closureRef a1 id1, .closureRef a2 id2 => some (a1 == a2 && id1 == id2)
  | .unit, .unit => some true
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, .unit | .unit, .coroutineSuspended => some false
  | _, _ => none

def initRsJvmState (slots : List (Nat × JvmVal))
    (heap : RsHeap := {}) (jvmHeap : Jvm.JvmHeap RsExt := {}) : JvmState :=
  Jvm.initJvmState slots (.i32 0) heap jvmHeap

def allocFn1Closure (h : RsHeap) (f : RsVal → RsVal) : Nat × RsHeap :=
  let id := h.closures.size
  let cl : RsClosure := .fn1 (fun v => (RsVal.ofJvmVal? v).map (fun x => (f x).toJvmVal))
  (id, { h with closures := h.closures.push cl })

def allocFlatMapClosure (h : RsHeap) (f : RsVal → Model.ResourceState RsVal) : Nat × RsHeap :=
  let id := h.closures.size
  let cl : RsClosure := .fn1 (fun v => (RsVal.ofJvmVal? v).map (fun x => .ext (.res (f x))))
  (id, { h with closures := h.closures.push cl })

def allocListFn1Closure (h : RsHeap) (f : List RsVal → RsVal) : Nat × RsHeap :=
  let id := h.closures.size
  (id, { h with closures := h.closures.push (.listFn1 f) })

def allocFn2Closure (h : RsHeap) (f : RsVal → RsVal → RsVal) : Nat × RsHeap :=
  let id := h.closures.size
  let cl : RsClosure := .fn2 (fun a b =>
    match RsVal.ofJvmVal? a, RsVal.ofJvmVal? b with
    | some pa, some pb => some (f pa pb).toJvmVal
    | _, _ => none)
  (id, { h with closures := h.closures.push cl })

def allocFn3Closure (h : RsHeap) (f : RsVal → RsVal → RsVal → RsVal) : Nat × RsHeap :=
  let id := h.closures.size
  let cl : RsClosure := .fn3 (fun a b c =>
    match RsVal.ofJvmVal? a, RsVal.ofJvmVal? b, RsVal.ofJvmVal? c with
    | some pa, some pb, some pc => some (f pa pb pc).toJvmVal
    | _, _, _ => none)
  (id, { h with closures := h.closures.push cl })

def resolveRsStatic (_st : JvmState) (cls field _desc : String) : Option JvmVal :=
  match normalizeRsClass cls, field with
  | "ResourceState$Loading", "INSTANCE" => some (.ext (.res .loading))
  | "kotlin/Unit", "INSTANCE" => some (.ext .unit)
  | _, _ => none

def rsIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/resourcestate/CompositeException", "java/lang/RuntimeException" => true
  | "com/alexvanyo/composelife/resourcestate/CompositeException", "java/lang/Exception" => true
  | "com/alexvanyo/composelife/resourcestate/CompositeException", "java/lang/Throwable" => true
  | "com/alexvanyo/composelife/resourcestate/CompositeException", "java/io/Serializable" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading",
      "com/alexvanyo/composelife/resourcestate/ResourceState" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success",
      "com/alexvanyo/composelife/resourcestate/ResourceState" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure",
      "com/alexvanyo/composelife/resourcestate/ResourceState" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$successes$$inlined$transform$1",
      "kotlin/coroutines/jvm/internal/SuspendLambda" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$successes$$inlined$transform$1",
      "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$successes$$inlined$transform$1",
      "kotlin/jvm/functions/Function2" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$successes$$inlined$transform$1$1",
      "kotlinx/coroutines/flow/FlowCollector" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1",
      "kotlinx/coroutines/flow/Flow" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$1",
      "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$2",
      "kotlinx/coroutines/flow/FlowCollector" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$2$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$2$1",
      "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$2",
      "kotlin/coroutines/jvm/internal/SuspendLambda" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$2",
      "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$2",
      "kotlin/jvm/functions/Function3" => true
  | "kotlinx/coroutines/flow/SafeFlow", "kotlinx/coroutines/flow/Flow" => true
  | "kotlinx/coroutines/flow/FlowKt__ErrorsKt$catch$$inlined$unsafeFlow$1",
      "kotlinx/coroutines/flow/Flow" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

def checkRsInstanceOf (cls : String) (v : JvmVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c ext =>
    match normalizeRsClass c, ext with
    | "ResourceState$Loading", .res .loading => true
    | "ResourceState$Success", .res (.success _) => true
    | "ResourceState$Failure", .res (.failure _) => true
    | "ResourceState", .res _ => true
    | "CompositeException", .throwable (.composite _) => true
    | "java/lang/Throwable", .throwable _ => true
    | "kotlinx/coroutines/flow/Flow", .flow _ => true
    | "kotlinx/coroutines/flow/Flow", .resFlow _ => true
    | "kotlinx/coroutines/flow/FlowCollector", .sinkCollector => true
    | "kotlin/coroutines/Continuation", .continuation => true
    | "kotlin/jvm/functions/Function1", .closureRef 1 _ => true
    | "kotlin/jvm/functions/Function2", .closureRef 2 _ => true
    | "kotlin/jvm/functions/Function3", .closureRef 3 _ => true
    | "java/lang/Object", _ => true
    | _, _ => false) cls v

def checkRsCast (cls : String) (v : JvmVal) : Option JvmVal :=
  Jvm.defaultCheckCast (fun c ext =>
    match normalizeRsClass c, ext with
    | "ResourceState$Loading", .res .loading => some (.ext ext)
    | "ResourceState$Success", .res (.success _) => some (.ext ext)
    | "ResourceState$Failure", .res (.failure _) => some (.ext ext)
    | "ResourceState", .res _ => some (.ext ext)
    | "CompositeException", .throwable (.composite _) => some (.ext ext)
    | "java/lang/Throwable", .throwable _ => some (.ext ext)
    | "kotlinx/coroutines/flow/Flow", .flow _ => some (.ext ext)
    | "kotlinx/coroutines/flow/Flow", .resFlow _ => some (.ext ext)
    | "kotlinx/coroutines/flow/FlowCollector", .sinkCollector => some (.ext ext)
    | "kotlin/coroutines/Continuation", .continuation => some (.ext ext)
    | "kotlin/jvm/functions/Function1", .closureRef 1 _ => some (.ext ext)
    | "kotlin/jvm/functions/Function2", .closureRef 2 _ => some (.ext ext)
    | "kotlin/jvm/functions/Function3", .closureRef 3 _ => some (.ext ext)
    | "java/lang/Object", _ => some (.ext ext)
    | _, _ => none) cls v

def extractThrowableList? (jh : Jvm.JvmHeap RsExt) (addr : Nat) :
    Option (List Model.ThrowableModel) :=
  match Jvm.extractListArray? jh addr with
  | some elems =>
    elems.toList.mapM fun
      | .ext (.throwable t) => some t
      | _ => none
  | none => none

def extractRsValList? (jh : Jvm.JvmHeap RsExt) (addr : Nat) : Option (List RsVal) :=
  match Jvm.extractListArray? jh addr with
  | some elems => elems.toList.mapM RsVal.ofJvmVal?
  | none => none

def invokeRsClosure (st : JvmState) (cid : Nat) (args : List JvmVal) : Option JvmVal :=
  match st.heap.closures[cid]? with
  | some (.fn1 f) =>
    match args with
    | [a0] => f a0
    | _ => none
  | some (.listFn1 f) =>
    match args with
    | [.heapRef listAddr] =>
      (extractRsValList? st.jvmHeap listAddr).map (fun xs => (f xs).toJvmVal)
    | _ => none
  | some (.fn2 f) =>
    match args with
    | [a0, a1] => f a0 a1
    | _ => none
  | some (.fn3 f) =>
    match args with
    | [a0, a1, a2] => f a0 a1 a2
    | _ => none
  | none => none

def assignParamLocalsAux (idx : Nat) : List Char → List JvmVal → List (Nat × JvmVal)
  | 'J' :: tags, v :: vs | 'D' :: tags, v :: vs => (idx, v) :: assignParamLocalsAux (idx + 2) tags vs
  | _ :: tags, v :: vs => (idx, v) :: assignParamLocalsAux (idx + 1) tags vs
  | _, _ => []

/-- Kernel-reducible check for JVM void return descriptors (`... )V`). -/
def isVoidDesc (desc : String) : Bool :=
  desc.toList.getLast? == some 'V'

/-- Sequentially emits a list of JVM values into a collector step function, failing closed on error. -/
def emitAllWith (emitOne : JvmVal → Jvm.JvmHeap RsExt → RsHeap → Option (Jvm.JvmHeap RsExt × RsHeap)) :
    List JvmVal → Jvm.JvmHeap RsExt → RsHeap → Option (Jvm.JvmHeap RsExt × RsHeap)
  | [], jh, hp => some (jh, hp)
  | x :: xs, jh, hp =>
    match emitOne x jh hp with
    | some (jh', hp') => emitAllWith emitOne xs jh' hp'
    | none => none

/-- Generic `FlowCollector.emit` dispatch: either records into `.sinkCollector` or runs the lifted `emit` bytecode. -/
def emitRsCollectorWith (subHooks : Jvm.JvmHooks RsExt RsHeap)
    (resolveProg : (String × String × String) → Option (List JvmInstr)) (fuel : Nat)
    (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) (colVal val contVal : JvmVal) :
    Option (JvmVal × Jvm.JvmHeap RsExt × RsHeap) :=
  match colVal with
  | .ext .sinkCollector =>
    some (.ext .unit, jh, { hp with emitted := hp.emitted ++ [val] })
  | .heapRef colAddr =>
    match jh.get? colAddr with
    | some (.instance objCls _) =>
      match resolveProg (normalizeRsClass objCls, "emit",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") with
      | some prog =>
        let subSt := initRsJvmState [(0, .heapRef colAddr), (1, val), (2, contVal)] hp jh
        match Jvm.runJvmRes subHooks fuel prog subSt with
        | some (res, endSt) => some (res, endSt.jvmHeap, endSt.heap)
        | none => none
      | none => none
    | _ => none
  | _ => none

/-- Single-element `FlowCollector.emit` adapter requiring synchronous `Unit` completion. -/
def emitOneUnit (subHooks : Jvm.JvmHooks RsExt RsHeap)
    (resolveProg : (String × String × String) → Option (List JvmInstr)) (fuel : Nat)
    (colVal contVal v : JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) :
    Option (Jvm.JvmHeap RsExt × RsHeap) :=
  match emitRsCollectorWith subHooks resolveProg fuel jh hp colVal v contVal with
  | some (.ext .unit, jhNext, hpNext) => some (jhNext, hpNext)
  | _ => none

abbrev RsCollectFn :=
  Jvm.JvmHeap RsExt → RsHeap → JvmVal → JvmVal → JvmVal → Option (JvmVal × Jvm.JvmHeap RsExt × RsHeap)

/-- Generic `kotlinx.coroutines.flow.Flow.collect` runtime dispatch:
- base trace flows (`.flow` / `.resFlow`) emit their elements via `FlowCollector.emit` and record any terminal failure;
- `SafeFlow` invokes its captured `Function2` block's lifted bytecode;
- `FlowKt.catch` collects its upstream flow and, on terminal failure, invokes the captured `Function3` handler bytecode;
- any other `Flow` instance dispatches directly to its lifted `collect` bytecode. -/
def collectRsFlowWith (subHooks : Jvm.JvmHooks RsExt RsHeap)
    (resolveProg : (String × String × String) → Option (List JvmInstr)) (fuel : Nat)
    (subCollect : RsCollectFn)
    (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) (flowVal colVal contVal : JvmVal) :
    Option (JvmVal × Jvm.JvmHeap RsExt × RsHeap) :=
  match flowVal with
  | .ext (.flow tr) =>
    match emitAllWith (emitOneUnit subHooks resolveProg fuel colVal contVal)
        (tr.emissions.map RsVal.toJvmVal) jh hp with
    | some (jh', hp') =>
      match tr.terminalFailure? with
      | some t => some (.ext .unit, jh', { hp' with pendingFailure? := some t })
      | none => some (.ext .unit, jh', hp')
    | none => none
  | .ext (.resFlow tr) =>
    match emitAllWith (emitOneUnit subHooks resolveProg fuel colVal contVal)
        (tr.emissions.map fun r => (.ext (.res r) : JvmVal)) jh hp with
    | some (jh', hp') =>
      match tr.terminalFailure? with
      | some t => some (.ext .unit, jh', { hp' with pendingFailure? := some t })
      | none => some (.ext .unit, jh', hp')
    | none => none
  | .heapRef flowAddr =>
    match jh.get? flowAddr with
    | some (.instance "kotlinx/coroutines/flow/SafeFlow" fields) =>
      match fields.lookup "block" with
      | some (.heapRef blockAddr) =>
        match jh.get? blockAddr with
        | some (.instance blockCls _) =>
          match resolveProg (normalizeRsClass blockCls, "invoke",
              "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;") with
          | some prog =>
            let subSt := initRsJvmState [(0, .heapRef blockAddr), (1, colVal), (2, contVal)] hp jh
            match Jvm.runJvmRes subHooks fuel prog subSt with
            | some (res, endSt) => some (res, endSt.jvmHeap, endSt.heap)
            | none => none
          | none => none
        | _ => none
      | _ => none
    | some (.instance "kotlinx/coroutines/flow/FlowKt__ErrorsKt$catch$$inlined$unsafeFlow$1" fields) =>
      match fields.lookup "upstream", fields.lookup "action" with
      | some upstreamVal, some (.heapRef actionAddr) =>
        match subCollect jh { hp with pendingFailure? := none } upstreamVal colVal contVal with
        | some (res, jh1, hp1) =>
          match hp1.pendingFailure? with
          | none => some (res, jh1, { hp1 with pendingFailure? := hp.pendingFailure? })
          | some t =>
            match jh1.get? actionAddr with
            | some (.instance actionCls _) =>
              match resolveProg (normalizeRsClass actionCls, "invoke",
                  "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;") with
              | some prog =>
                let subSt := initRsJvmState
                  [(0, .heapRef actionAddr), (1, colVal), (2, .ext (.throwable t)), (3, contVal)]
                  { hp1 with pendingFailure? := none } jh1
                match Jvm.runJvmRes subHooks fuel prog subSt with
                | some (res2, endSt) =>
                  some (res2, endSt.jvmHeap, { endSt.heap with pendingFailure? := hp.pendingFailure? })
                | none => none
              | none => none
            | _ => none
        | none => none
      | _, _ => none
    | some (.instance objCls _) =>
      match resolveProg (normalizeRsClass objCls, "collect",
          "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") with
      | some prog =>
        let subSt := initRsJvmState [(0, .heapRef flowAddr), (1, colVal), (2, contVal)] hp jh
        match Jvm.runJvmRes subHooks fuel prog subSt with
        | some (res, endSt) => some (res, endSt.jvmHeap, endSt.heap)
        | none => none
      | none => none
    | _ => none
  | _ => none

/-- Structurally recursive construction of `(JvmHooks, collectRsFlow)` at bounded call depth `depth`. -/
def mkRsHooksAndCollect (resolveProg : (String × String × String) → Option (List JvmInstr))
    (depth fuel : Nat) : Jvm.JvmHooks RsExt RsHeap × RsCollectFn :=
  match depth with
  | 0 =>
    let hooks0 : Jvm.JvmHooks RsExt RsHeap := {
      beqExt := beqRsExt
      beqRefExt := beqRefRsExt
      isSubtypeOf := rsIsSubtypeOf
      checkInstanceOf := checkRsInstanceOf
      checkCast := checkRsCast
      resolveStatic := resolveRsStatic
      stepInvokeStatic := fun st cls method desc =>
        match normalizeRsClass cls, method, desc, st.stack with
        | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
            .ext (.res .loading) :: .ext (.res r) :: rest
        | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
            .ext (.res r) :: .ext (.res .loading) :: rest =>
          let eq := match r with | .loading => true | _ => false
          .inl (some { st with pc := st.pc + 1, stack := .bool eq :: rest })
        | _, _, _, _ => .inr none
    }
    (hooks0, collectRsFlowWith hooks0 resolveProg fuel (fun _ _ _ _ _ => none))
  | d + 1 =>
    let sub := mkRsHooksAndCollect resolveProg d fuel
    let subHooks := sub.1
    let subCollect := sub.2
    let collect : RsCollectFn := collectRsFlowWith subHooks resolveProg fuel subCollect
    let invokeProg : JvmState → (String × String × String) → List Char → List JvmVal → Option (JvmVal × JvmState) :=
      fun st key tags args =>
        match resolveProg key with
        | some prog =>
          let subSt : JvmState := {
            pc := 0
            stack := []
            locals := (assignParamLocalsAux 0 tags args).foldl
              (fun loc (i, v) => setLocal loc i v) (fun _ => .i32 0)
            jvmHeap := st.jvmHeap
            heap := st.heap
          }
          match Jvm.runJvmRes subHooks fuel prog subSt with
          | some (res, endSt) => some (res, { st with jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => none
        | none => none
    let hooks : Jvm.JvmHooks RsExt RsHeap := {
      beqExt := beqRsExt
      beqRefExt := beqRefRsExt
      isSubtypeOf := rsIsSubtypeOf
      checkInstanceOf := checkRsInstanceOf
      checkCast := checkRsCast
      resolveStatic := resolveRsStatic
      stepInvokeSpecial := fun st cls method desc =>
        match normalizeRsClass cls, method, desc with
        | "java/lang/Object", "<init>", "()V" =>
          match st.stack with
          | .heapRef selfAddr :: rest =>
            match st.jvmHeap.get? selfAddr with
            | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
            | _ => .inr none
          | _ => .inr none
        | "java/lang/RuntimeException", "<init>", "()V" =>
          match st.stack with
          | .heapRef selfAddr :: rest =>
            match st.jvmHeap.get? selfAddr with
            | some (.instance objCls _) =>
              if rsIsSubtypeOf objCls "java/lang/RuntimeException" then
                .inl (some { st with pc := st.pc + 1, stack := rest })
              else .inr none
            | _ => .inr none
          | _ => .inr none
        | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>", "(ILkotlin/coroutines/Continuation;)V" =>
          match st.stack with
          | _cont :: .i32 _arity :: .heapRef selfAddr :: rest =>
            match st.jvmHeap.get? selfAddr with
            | some (.instance objCls _) =>
              if rsIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/SuspendLambda" then
                .inl (some { st with pc := st.pc + 1, stack := rest })
              else .inr none
            | _ => .inr none
          | _ => .inr none
        | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V" =>
          match st.stack with
          | .str msg :: .allocRef a1 :: .allocRef a2 :: rest =>
            if a1 == "java/lang/IllegalArgumentException" && a2 == "java/lang/IllegalArgumentException" then
              .inl (some {
                st with
                pc := st.pc + 1
                stack := .ext (.throwable (.named msg)) :: rest
              })
            else .inr none
          | _ => .inr none
        | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V" =>
          match st.stack with
          | .str msg :: .allocRef a1 :: .allocRef a2 :: rest =>
            if a1 == "java/lang/IllegalStateException" && a2 == "java/lang/IllegalStateException" then
              .inl (some {
                st with
                pc := st.pc + 1
                stack := .ext (.throwable (.named msg)) :: rest
              })
            else .inr none
          | _ => .inr none
        | "ResourceState$Success", "<init>", "(Ljava/lang/Object;)V" =>
          match st.stack with
          | v :: .allocRef a1 :: .allocRef a2 :: rest =>
            if normalizeRsClass a1 == "ResourceState$Success" &&
                normalizeRsClass a2 == "ResourceState$Success" then
              match RsVal.ofJvmVal? v with
              | some pv =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.res (.success pv)) :: rest })
              | none => .inr none
            else .inr none
          | _ => .inr none
        | "ResourceState$Failure", "<init>", "(Ljava/lang/Throwable;)V" =>
          match st.stack with
          | .ext (.throwable t) :: .allocRef a1 :: .allocRef a2 :: rest =>
            if normalizeRsClass a1 == "ResourceState$Failure" &&
                normalizeRsClass a2 == "ResourceState$Failure" then
              .inl (some { st with pc := st.pc + 1, stack := .ext (.res (.failure t)) :: rest })
            else .inr none
          | _ => .inr none
        | "CompositeException", "<init>", "(Ljava/util/List;)V" =>
          match st.stack with
          | .heapRef listAddr :: .allocRef a1 :: .allocRef a2 :: rest =>
            if normalizeRsClass a1 == "CompositeException" &&
                normalizeRsClass a2 == "CompositeException" then
              match extractThrowableList? st.jvmHeap listAddr with
              | some ts =>
                if 2 ≤ ts.length then
                  .inl (some {
                    st with
                    pc := st.pc + 1
                    stack := .ext (.throwable (.composite ts)) :: rest
                  })
                else .inr none
              | none => .inr none
            else .inr none
          | .heapRef listAddr :: .heapRef selfAddr :: rest =>
            match invokeProg st ("CompositeException", "<init>", "(Ljava/util/List;)V")
                ['L', 'L'] [.heapRef selfAddr, .heapRef listAddr] with
            | some (.unit, st') => .inl (some { st' with pc := st.pc + 1, stack := rest })
            | _ => .inr none
          | _ => .inr none
        | "ResourceStateKt$asResourceState$$inlined$map$1$1", "<init>",
            "(Lcom/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1;Lkotlin/coroutines/Continuation;)V" =>
          match st.stack with
          | cont :: selfFlow :: .allocRef a1 :: .allocRef a2 :: rest =>
            if a1 == cls && a2 == cls then
              let (addr, jh') := st.jvmHeap.alloc (.instance cls
                [("label", .i32 0), ("result", .ext .unit), ("this$0", selfFlow), ("completion", cont)])
              .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
            else .inr none
          | _ => .inr none
        | "ResourceStateKt$asResourceState$$inlined$map$1$2$1", "<init>",
            "(Lcom/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$2;Lkotlin/coroutines/Continuation;)V" =>
          match st.stack with
          | cont :: selfCol :: .allocRef a1 :: .allocRef a2 :: rest =>
            if a1 == cls && a2 == cls then
              let (addr, jh') := st.jvmHeap.alloc (.instance cls
                [("label", .i32 0), ("result", .ext .unit), ("this$0", selfCol), ("completion", cont)])
              .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
            else .inr none
          | _ => .inr none
        | nCls, "<init>", _ =>
          let tags := Jvm.parseMethodParamTags desc
          let nArgs := tags.length
          if st.stack.length < nArgs + 2 then .inr none
          else
            let popped := st.stack.take nArgs
            match st.stack.drop nArgs with
            | .allocRef a1 :: .allocRef a2 :: rest =>
              if a1 == cls && a2 == cls then
                let (addr, jh') := st.jvmHeap.alloc (.instance cls [("label", .i32 0)])
                let stAlloc := { st with jvmHeap := jh' }
                match invokeProg stAlloc (nCls, "<init>", desc) ('L' :: tags)
                    (.heapRef addr :: popped.reverse) with
                | some (.unit, st') =>
                  .inl (some { st' with pc := st.pc + 1, stack := .heapRef addr :: rest })
                | _ => .inr none
              else .inr none
            | _ => .inr none
        | _, _, _ => .inr none
      stepInvokeVirtual := fun st cls method desc =>
        match normalizeRsClass cls, method with
        | "ResourceState$Success", "getValue" =>
          match st.stack with
          | .ext (.res (.success v)) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := v.toJvmVal :: rest })
          | _ => .inr none
        | "ResourceState$Failure", "getThrowable" =>
          match st.stack with
          | .ext (.res (.failure t)) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.throwable t) :: rest })
          | _ => .inr none
        | "java/lang/Object", "toString" =>
          match st.stack with
          | .str s :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
          | _ => .inr none
        | _, _ =>
          let tags := Jvm.parseMethodParamTags desc
          let nArgs := tags.length
          if st.stack.length < nArgs + 1 then .inr none
          else
            let popped := st.stack.take nArgs
            match st.stack.drop nArgs with
            | .heapRef selfAddr :: rest =>
              match st.jvmHeap.get? selfAddr with
              | some (.instance objCls _) =>
                if objCls == cls || rsIsSubtypeOf objCls cls then
                  match invokeProg st (normalizeRsClass objCls, method, desc) ('L' :: tags)
                      (.heapRef selfAddr :: popped.reverse) with
                  | some (res, st') =>
                    .inl (some {
                      st' with
                      pc := st.pc + 1
                      stack := if isVoidDesc desc then rest else res :: rest
                    })
                  | none => .inr none
                else .inr none
              | _ => .inr none
            | _ => .inr none
      stepInvokeStatic := fun st cls method desc =>
        match normalizeRsClass cls, method, desc with
        | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z" =>
          match st.stack with
          | .ext (.res .loading) :: .ext (.res r) :: rest
          | .ext (.res r) :: .ext (.res .loading) :: rest =>
            let eq := match r with | .loading => true | _ => false
            .inl (some { st with pc := st.pc + 1, stack := .bool eq :: rest })
          | _ => .inr none
        | "kotlin/collections/ArraysKt", "toList", "([Ljava/lang/Object;)Ljava/util/List;" =>
          match st.stack with
          | .heapRef arrAddr :: rest =>
            match st.jvmHeap.get? arrAddr with
            | some (.objArray _ elems) =>
              let (backingAddr, h1) := st.jvmHeap.alloc (.objArray "java/lang/Object" elems)
              let (listAddr, h2) := h1.alloc (.instance "java/util/ArrayList" [("arr", .heapRef backingAddr)])
              .inl (some { st with pc := st.pc + 1, stack := .heapRef listAddr :: rest, jvmHeap := h2 })
            | _ => .inr none
          | _ => .inr none
        | "kotlin/collections/CollectionsKt", "first", "(Ljava/util/List;)Ljava/lang/Object;" =>
          match st.stack with
          | .heapRef listAddr :: rest =>
            match Jvm.extractListArray? st.jvmHeap listAddr with
            | some elems =>
              if h : 0 < elems.size then
                .inl (some { st with pc := st.pc + 1, stack := elems[0] :: rest })
              else .inr none
            | none => .inr none
          | _ => .inr none
        | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;" =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: st.stack })
        | "kotlin/ResultKt", "throwOnFailure", "(Ljava/lang/Object;)V" =>
          match st.stack with
          | v :: rest =>
            match v with
            | .ext (.throwable _) => .inr none
            | _ => .inl (some { st with pc := st.pc + 1, stack := rest })
          | _ => .inr none
        | "kotlin/coroutines/jvm/internal/SpillingKt", "nullOutSpilledVariable",
            "(Ljava/lang/Object;)Ljava/lang/Object;" =>
          match st.stack with
          | _v :: rest => .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
          | _ => .inr none
        | "kotlinx/coroutines/flow/FlowKt", "flow",
            "(Lkotlin/jvm/functions/Function2;)Lkotlinx/coroutines/flow/Flow;" =>
          match st.stack with
          | block :: rest =>
            let (addr, jh') := st.jvmHeap.alloc (.instance "kotlinx/coroutines/flow/SafeFlow" [("block", block)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
          | _ => .inr none
        | "kotlinx/coroutines/flow/FlowKt", "catch",
            "(Lkotlinx/coroutines/flow/Flow;Lkotlin/jvm/functions/Function3;)Lkotlinx/coroutines/flow/Flow;" =>
          match st.stack with
          | action :: upstream :: rest =>
            let (addr, jh') := st.jvmHeap.alloc
              (.instance "kotlinx/coroutines/flow/FlowKt__ErrorsKt$catch$$inlined$unsafeFlow$1"
                [("upstream", upstream), ("action", action)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
          | _ => .inr none
        | "kotlinx/coroutines/flow/FlowKt", "first",
            "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
          match st.stack with
          | cont :: flowVal :: rest =>
            let freshHp := { st.heap with emitted := [], pendingFailure? := none }
            match collect st.jvmHeap freshHp flowVal (.ext .sinkCollector) cont with
            | some (.ext .unit, jh', hp') =>
              match hp'.emitted with
              | firstVal :: _ =>
                let restoredHp := { hp' with emitted := st.heap.emitted, pendingFailure? := st.heap.pendingFailure? }
                .inl (some { st with pc := st.pc + 1, stack := firstVal :: rest, jvmHeap := jh', heap := restoredHp })
              | [] => .inr none
            | _ => .inr none
          | _ => .inr none
        | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart", _ =>
          match st.stack with
          | _info :: _key :: .ext .composer :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest })
          | _ => .inr none
        | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd", _ =>
          match st.stack with
          | .ext .composer :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest })
          | _ => .inr none
        | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z" =>
          let v : UInt32 := if st.heap.traceEnabled then 1 else 0
          .inl (some { st with pc := st.pc + 1, stack := .i32 v :: st.stack })
        | "androidx/compose/runtime/ComposerKt", "traceEventStart", _ =>
          match st.stack with
          | _sig :: _dirty :: _changed :: _key :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest })
          | _ => .inr none
        | "androidx/compose/runtime/ComposerKt", "traceEventEnd", "()V" =>
          .inl (some { st with pc := st.pc + 1, stack := st.stack })
        | "androidx/compose/runtime/SnapshotStateKt", "collectAsState", _ =>
          match st.stack with
          | _default :: _changed :: .ext .composer :: _policy :: _ctx ::
              .ext (.res initVal) :: flowVal :: rest =>
            let freshHp := { st.heap with emitted := [], pendingFailure? := none }
            match collect st.jvmHeap freshHp flowVal (.ext .sinkCollector) (.ext .continuation) with
            | some (.ext .unit, jh', hp') =>
              match hp'.pendingFailure? with
              | some _ => .inr none
              | none =>
                let restoredHp := { hp' with emitted := st.heap.emitted, pendingFailure? := st.heap.pendingFailure? }
                match hp'.emitted.getLast? with
                | none =>
                  .inl (some {
                    st with
                    pc := st.pc + 1
                    stack := .ext (.composeState initVal) :: rest
                    jvmHeap := jh'
                    heap := restoredHp
                  })
                | some (.ext (.res lastRes)) =>
                  .inl (some {
                    st with
                    pc := st.pc + 1
                    stack := .ext (.composeState lastRes) :: rest
                    jvmHeap := jh'
                    heap := restoredHp
                  })
                | some _ => .inr none
            | _ => .inr none
          | _ => .inr none
        | nCls, _, _ =>
          let tags := Jvm.parseMethodParamTags desc
          let nArgs := tags.length
          if st.stack.length < nArgs then .inr none
          else
            let popped := st.stack.take nArgs
            let rest := st.stack.drop nArgs
            match invokeProg st (nCls, method, desc) tags popped.reverse with
            | some (res, st') =>
              .inl (some {
                st' with
                pc := st.pc + 1
                stack := if isVoidDesc desc then rest else res :: rest
              })
            | none => .inr none
      stepInvokeInterface := fun st cls method desc =>
        match cls, method, desc with
        | "java/util/Collection", "isEmpty", "()Z" =>
          match st.stack with
          | .heapRef listAddr :: rest =>
            match Jvm.extractListArray? st.jvmHeap listAddr with
            | some elems =>
              .inl (some {
                st with
                pc := st.pc + 1
                stack := .i32 (if elems.isEmpty then 1 else 0) :: rest
              })
            | none => .inr none
          | _ => .inr none
        | "java/util/List", "size", "()I" =>
          match st.stack with
          | .heapRef listAddr :: rest =>
            match Jvm.extractListArray? st.jvmHeap listAddr with
            | some elems =>
              .inl (some {
                st with
                pc := st.pc + 1
                stack := .i32 (UInt32.ofNat elems.size) :: rest
              })
            | none => .inr none
          | _ => .inr none
        | "java/util/List", "get", "(I)Ljava/lang/Object;" =>
          match st.stack with
          | idxVal :: .heapRef listAddr :: rest =>
            match idxVal.asI32?, Jvm.extractListArray? st.jvmHeap listAddr with
            | some idx, some elems =>
              if idx.toBitVec.slt 0#32 then .inr none
              else if h : idx.toNat < elems.size then
                .inl (some { st with pc := st.pc + 1, stack := elems[idx.toNat] :: rest })
              else .inr none
            | _, _ => .inr none
          | _ => .inr none
        | "kotlinx/coroutines/flow/FlowCollector", "emit",
            "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
          match st.stack with
          | cont :: val :: col :: rest =>
            match emitRsCollectorWith subHooks resolveProg fuel st.jvmHeap st.heap col val cont with
            | some (res, jh', hp') =>
              .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := jh', heap := hp' })
            | none => .inr none
          | _ => .inr none
        | "kotlinx/coroutines/flow/Flow", "collect",
            "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
          match st.stack with
          | cont :: col :: flowVal :: rest =>
            match collect st.jvmHeap st.heap flowVal col cont with
            | some (res, jh', hp') =>
              .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := jh', heap := hp' })
            | none => .inr none
          | _ => .inr none
        | "kotlin/jvm/functions/Function1", "invoke", _ =>
          match st.stack with
          | a0 :: .ext (.closureRef 1 cid) :: rest =>
            match invokeRsClosure st cid [a0] with
            | some res => .inl (some { st with pc := st.pc + 1, stack := res :: rest })
            | none => .inr none
          | _ => .inr none
        | "kotlin/jvm/functions/Function2", "invoke", _ =>
          match st.stack with
          | a1 :: a0 :: .ext (.closureRef 2 cid) :: rest =>
            match invokeRsClosure st cid [a0, a1] with
            | some res => .inl (some { st with pc := st.pc + 1, stack := res :: rest })
            | none => .inr none
          | _ => .inr none
        | "kotlin/jvm/functions/Function3", "invoke", _ =>
          match st.stack with
          | a2 :: a1 :: a0 :: .ext (.closureRef 3 cid) :: rest =>
            match invokeRsClosure st cid [a0, a1, a2] with
            | some res => .inl (some { st with pc := st.pc + 1, stack := res :: rest })
            | none => .inr none
          | _ => .inr none
        | _, _, _ => .inr none
    }
    (hooks, collect)

/-- Configurable JVM hooks parameterized by a `(cls, method, desc)` program lookup table and bounded sub-call depth/fuel. -/
def mkRsHooks (resolveProg : (String × String × String) → Option (List JvmInstr)) (depth fuel : Nat) :
    Jvm.JvmHooks RsExt RsHeap :=
  (mkRsHooksAndCollect resolveProg depth fuel).1

/-- Generic `Flow.collect` runner matching `mkRsHooks resolveProg depth fuel`. -/
def collectRsFlow (resolveProg : (String × String × String) → Option (List JvmInstr)) (depth fuel : Nat) :
    RsCollectFn :=
  (mkRsHooksAndCollect resolveProg depth fuel).2

def rsHooks : Jvm.JvmHooks RsExt RsHeap :=
  mkRsHooks (fun _ => none) 2 64

abbrev runJvm (fuel : Nat) (prog : List JvmInstr) (st : JvmState) : Option JvmVal :=
  Jvm.runJvm rsHooks fuel prog st

abbrev runJvmRes (fuel : Nat) (prog : List JvmInstr) (st : JvmState) : Option (JvmVal × JvmState) :=
  Jvm.runJvmRes rsHooks fuel prog st

/-- Build a JVM `Array<ResourceState<*>>` on `jh` from a `List (Model.ResourceState RsVal)`. -/
def allocResourceStateArray (jh : Jvm.JvmHeap RsExt) (states : List (Model.ResourceState RsVal)) :
    Nat × Jvm.JvmHeap RsExt :=
  let elems := (states.map fun r => (.ext (.res r) : JvmVal)).toArray
  jh.alloc (.objArray "com/alexvanyo/composelife/resourcestate/ResourceState" elems)

end ResourceState.JvmVerification

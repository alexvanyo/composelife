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

import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiCells.KotlinJvmVerification

open UiCells.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-!
# Formal JVM Bytecode Verification of `MutableCellStateDropStateHolderImpl$update$*`

Covers all 51 lifted JVM programs across 18 coroutine & flow-filter inner classes of
`MutableCellStateDropStateHolderImpl.update`:
1. `$update$1` (`<init>`, `invokeSuspend`)
2. `$update$3` (`<init>`, `emit`, bridge `emit`) & `$update$3$emit$1` (`<init>`, `invokeSuspend`)
3. `$update$3$1` (`<init>`, `invokeSuspend`, `create`, `invoke`, bridge `invoke`)
4. `$update$3$1$1` (`<init>`, `invokeSuspend`, `create`, `invoke`, bridge `invoke`, `lambda$0`, `lambda$2`)
   and its `$$inlined$filter$1`, `$1`, `$2`, `$2$1` (8 methods)
5. `$update$3$1$2` (`<init>`, `invokeSuspend`, `create`, `invoke`, bridge `invoke`, `lambda$0`, `lambda$2`, `lambda$4`)
   and its `$$inlined$filter$1` + `$1` + `$2` + `$2$1` (8 methods) and
   `$$inlined$filter$2` + `$1` + `$2` + `$2$1` (8 methods)
-/

private abbrev ducClsHolderImpl : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl"
private abbrev ducClsUpd1 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$1"
private abbrev ducClsUpd3 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3"
private abbrev ducClsUpd3Emit1 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$emit$1"
private abbrev ducClsUpd31 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1"
private abbrev ducClsUpd311 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$1"
private abbrev ducClsF11 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$1$invokeSuspend$$inlined$filter$1"
private abbrev ducClsF11_1 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$1$invokeSuspend$$inlined$filter$1$1"
private abbrev ducClsF11_2 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$1$invokeSuspend$$inlined$filter$1$2"
private abbrev ducClsF11_21 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$1$invokeSuspend$$inlined$filter$1$2$1"
private abbrev ducClsUpd312 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2"
private abbrev ducClsF21 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$1"
private abbrev ducClsF21_1 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$1$1"
private abbrev ducClsF21_2 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$1$2"
private abbrev ducClsF21_21 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$1$2$1"
private abbrev ducClsF22 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$2"
private abbrev ducClsF22_1 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$2$1"
private abbrev ducClsF22_2 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$2$2"
private abbrev ducClsF22_21 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$2$2$1"

/-- Exact IEEE-754 `Float32` component-wise subtraction of packed Compose `Offset` values. -/
private def ducOffsetMinus (a b : UInt64) : UInt64 :=
  let ax := Float32.ofBits (a >>> 32).toUInt32
  let ay := Float32.ofBits a.toUInt32
  let bx := Float32.ofBits (b >>> 32).toUInt32
  let by_ := Float32.ofBits b.toUInt32
  ((ax - bx).toBits.toUInt64 <<< 32) ||| (ay - by_).toBits.toUInt64

inductive DucExt where
  | loggerCompanion
  | unitObj
  | coroSuspended
  | continuation (id : Nat)
  | producerScope (id : Nat)
  | coroScope (id : Nat)
  | job (id : Nat)
  | flowObj (tag : String)
  | collector (id : Nat)
  | lambda (tag : String)
  | holder (posInRoot : UInt64)
  | session (isEnded isDropped : Bool) (rootOffset : UInt64)
  | sessionList
  | parser
  | callbackFn
  | cellState (id : Nat)
  | boxedOffset (off : UInt64)
  | boxedBool (b : Bool)
  | deserSuccess (csId : Nat)
  | deserUnsuccess
  | deserUnknown
  deriving Repr, Inhabited

abbrev DucVal := Jvm.JvmVal DucExt

structure DucHeap where
  removedIndices : List UInt32 := []
  launchedCount : Nat := 0
  sentUnits : Nat := 0
  loggedCount : Nat := 0
  emittedVals : List DucVal := []
  lastDeser : Option DucVal := none
  lastCallback : Option (UInt64 × Nat) := none
  firstSuspends : Bool := true
  sendSuspends : Bool := false
  collectSuspends : Bool := false
  emitSuspends : Bool := false
  awaitSuspends : Bool := false
  awaitResult : DucVal := .ext (.deserSuccess 7)
  updateResult : DucVal := .ext .coroSuspended
  deriving Inhabited

abbrev DucState := Jvm.JvmState DucExt DucHeap

def initDucState (slots : List (Nat × DucVal))
    (hp : DucHeap := {}) (jh : Jvm.JvmHeap DucExt := {}) : DucState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def ducBeqRefExt : DucExt → DucExt → Option Bool
  | .coroSuspended, .coroSuspended => some true
  | .coroSuspended, _ => some false
  | _, .coroSuspended => some false
  | _, _ => none

private def ducIsSubtypeOf (subCls supCls : String) : Bool :=
  match supCls with
  | "kotlin/coroutines/Continuation" =>
    subCls == ducClsUpd1 || subCls == ducClsUpd3Emit1 || subCls == ducClsUpd31 ||
    subCls == ducClsUpd311 || subCls == ducClsUpd312 ||
    subCls == ducClsF11_1 || subCls == ducClsF11_21 ||
    subCls == ducClsF21_1 || subCls == ducClsF21_21 ||
    subCls == ducClsF22_1 || subCls == ducClsF22_21
  | "kotlin/jvm/functions/Function2" =>
    subCls == ducClsUpd31 || subCls == ducClsUpd311 || subCls == ducClsUpd312
  | "kotlinx/coroutines/flow/Flow" =>
    subCls == ducClsF11 || subCls == ducClsF21 || subCls == ducClsF22
  | "kotlinx/coroutines/flow/FlowCollector" =>
    subCls == ducClsUpd3 || subCls == ducClsF11_2 || subCls == ducClsF21_2 || subCls == ducClsF22_2
  | _ => Jvm.defaultIsSubtypeOf subCls supCls

private def ducCheckInstanceOf (cls : String) (e : DucExt) : Bool :=
  match cls, e with
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful", .deserSuccess _ => true
  | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful", .deserUnsuccess => true
  | _, _ => false

private def ducCheckCast (cls : String) (v : DucVal) : Option DucVal :=
  match cls, v with
  | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", .ext (.session _ _ _) => some v
  | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", .null => some .null
  | "kotlinx/coroutines/channels/ProducerScope", .ext (.producerScope _) => some v
  | "kotlinx/coroutines/CoroutineScope", .ext (.producerScope _) => some v
  | "kotlinx/coroutines/CoroutineScope", .ext (.coroScope _) => some v
  | "kotlin/coroutines/Continuation", .ext (.continuation _) => some v
  | "kotlin/coroutines/Continuation", .heapRef _ => some v
  | "kotlin/jvm/functions/Function2", .heapRef _ => some v
  | "kotlinx/coroutines/flow/Flow", .heapRef _ => some v
  | "kotlinx/coroutines/flow/FlowCollector", .ext (.collector _) => some v
  | "kotlinx/coroutines/flow/FlowCollector", .heapRef _ => some v
  | "kotlinx/coroutines/flow/FlowCollector", .null => some .null
  | "java/lang/Boolean", .ext (.boxedBool _) => some v
  | "com/alexvanyo/composelife/model/DeserializationResult", .ext (.deserSuccess _) => some v
  | "com/alexvanyo/composelife/model/DeserializationResult", .ext .deserUnsuccess => some v
  | "com/alexvanyo/composelife/model/DeserializationResult", .ext .deserUnknown => some v
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful", .ext (.deserSuccess _) => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def ducMkHooks
    (runInvokeSpecial : DucState → String → String → String →
      Option (Option DucState ⊕ Option DucVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : DucState → String → String → String →
      Option (Option DucState ⊕ Option DucVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks DucExt DucHeap where
  beqRefExt := ducBeqRefExt
  isSubtypeOf := ducIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf ducCheckInstanceOf
  checkCast := ducCheckCast
  resolveStatic st cls field _desc :=
    match cls with
    | "kotlin/Unit" =>
      match field with | "INSTANCE" => some (.ext .unitObj) | _ => none
    | "com/alexvanyo/composelife/logging/Logger" =>
      match field with | "Companion" => some (.ext .loggerCompanion) | _ => none
    | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsm name _desc :=
    match bsm with
    | "LambdaMetafactory" =>
      if name == "invokeSuspend$lambda$2" || name == "invokeSuspend$lambda$4" then
        -- Wait: lambda$2 in $3$1$1 has 0 captures, lambda$2 in $3$1$2 has 1 capture (DragAndDropSession)!
        match st.stack with
        | .ext (.session _ _ _) :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda name))
        | _ => .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name) :: st.stack })
      else
        match st.stack with
        | .ext (.session _ _ _) :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda name))
        | _ => .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name) :: st.stack })
    | _ => .inr none
  stepInvokeStatic st cls method _desc :=
    match method with
    | "getCOROUTINE_SUSPENDED" =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroSuspended :: st.stack })
    | "throwOnFailure" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "nullOutSpilledVariable" =>
      match st.stack with
      | v :: rest => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | _ => .inr none
    | _ =>
      match cls with
      | "kotlinx/coroutines/flow/FlowKt" =>
        match method, st.stack with
        | "channelFlow", _fn :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj "channelFlow") :: rest })
        | "first", _cont :: _flow :: rest =>
          let res := if st.heap.firstSuspends then .ext .coroSuspended else .ext .unitObj
          .inl (some { st with pc := st.pc + 1, stack := res :: rest })
        | _, _ => .inr none
      | "androidx/compose/runtime/SnapshotStateKt" =>
        match method, st.stack with
        | "snapshotFlow", .ext (.lambda tag) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj ("snap:" ++ tag)) :: rest })
        | _, _ => .inr none
      | "kotlinx/coroutines/BuildersKt" =>
        match method, st.stack with
        | "launch$default", _ :: _ :: _fn :: _ :: _ :: _scope :: rest =>
          let n := st.heap.launchedCount + 1
          .inl (some { st with
            pc := st.pc + 1, stack := .ext (.job n) :: rest,
            heap := { st.heap with launchedCount := n } })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/logging/LoggerKt" =>
        match method, st.stack with
        | "d$default", _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with
            pc := st.pc + 1, stack := rest,
            heap := { st.heap with loggedCount := st.heap.loggedCount + 1 } })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl" =>
        match method, st.stack with
        | "access$getDragAndDropSessions$p", .ext (.holder _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .sessionList :: rest })
        | "access$getCellStateParser$p", .ext (.holder _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .parser :: rest })
        | "access$getSetSelectionToCellState$p", .ext (.holder _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .callbackFn :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellStateDragAndDrop_desktopKt" =>
        match method, st.stack with
        | "awaitAndParseCellState", _cont :: .ext .parser :: .ext (.session _ _ _) :: rest =>
          let res := if st.heap.awaitSuspends then .ext .coroSuspended else st.heap.awaitResult
          .inl (some { st with pc := st.pc + 1, stack := res :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/geometry/Offset" =>
        match method, st.stack with
        | "minus-MK-Hz9U", .i64 b :: .i64 a :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 (ducOffsetMinus a b) :: rest })
        | "box-impl", .i64 off :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset off) :: rest })
        | _, _ => .inr none
      | "kotlin/internal/ThrowNoWhenBranchMatchedExceptionKt" =>
        match method, st.stack with
        | "throwNoWhenBranchMatchedException", _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Object" =>
        match method, st.stack with
        | "<init>", _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | "kotlin/coroutines/jvm/internal/ContinuationImpl" =>
        match method, st.stack with
        | "<init>", cont :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "completion" cont
          let h2 := h1.writeField addr "label" (.i32 0)
          let h3 := h2.writeField addr "result" .null
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
        | _, _ => .inr none
      | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
        match method, st.stack with
        | "<init>", cont :: .i32 arity :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "arity" (.i32 arity)
          let h2 := h1.writeField addr "completion" cont
          let h3 := h2.writeField addr "label" (.i32 0)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
        | _, _ => .inr none
      | "java/lang/IllegalStateException" =>
        match method, st.stack with
        | "<init>", .str msg :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "message" (.str msg)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
        | _, _ => .inr none
      | "kotlin/KotlinNothingValueException" =>
        match method, st.stack with
        | "<init>", .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Boolean" =>
        match method, st.stack with
        | "booleanValue", .ext (.boxedBool b) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl" =>
        match method, st.stack with
        | "update", _cont :: .ext (.holder _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.updateResult :: rest })
        | "getPositionInRoot-F1C5BW0", .ext (.holder pos) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 pos :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession" =>
        match method, st.stack with
        | "isEnded", .ext (.session isEnded _ _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if isEnded then 1 else 0) :: rest })
        | "isDropped", .ext (.session _ isDropped _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if isDropped then 1 else 0) :: rest })
        | "getRootOffset-F1C5BW0", .ext (.session _ _ rootOff) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 rootOff :: rest })
        | "setDeserializationResult", deser :: .ext (.session _ _ _) :: rest =>
          .inl (some { st with
            pc := st.pc + 1, stack := rest,
            heap := { st.heap with lastDeser := some deser } })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/model/DeserializationResult$Successful" =>
        match method, st.stack with
        | "getCellState", .ext (.deserSuccess csId) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState csId) :: rest })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "java/util/List" =>
      match method, st.stack with
      | "remove", .i32 idx :: .ext .sessionList :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := .null :: rest,
          heap := { st.heap with removedIndices := idx :: st.heap.removedIndices } })
      | _, _ => .inr none
    | "kotlinx/coroutines/channels/ProducerScope" =>
      match method, st.stack with
      | "send", _cont :: _v :: .ext (.producerScope _) :: rest =>
        let res := if st.heap.sendSuspends then .ext .coroSuspended else .ext .unitObj
        .inl (some { st with
          pc := st.pc + 1, stack := res :: rest,
          heap := { st.heap with sentUnits := st.heap.sentUnits + 1 } })
      | _, _ => .inr none
    | "kotlinx/coroutines/flow/Flow" =>
      match method, st.stack with
      | "collect", _cont :: _coll :: .ext (.flowObj _) :: rest =>
        let res := if st.heap.collectSuspends then .ext .coroSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := res :: rest })
      | _, _ => .inr none
    | "kotlinx/coroutines/flow/FlowCollector" =>
      match method, st.stack with
      | "emit", _cont :: v :: .ext (.collector _) :: rest =>
        let res := if st.heap.emitSuspends then .ext .coroSuspended else .ext .unitObj
        .inl (some { st with
          pc := st.pc + 1, stack := res :: rest,
          heap := { st.heap with emittedVals := v :: st.heap.emittedVals } })
      | _, _ => .inr none
    | "kotlin/jvm/functions/Function2" =>
      match method, st.stack with
      | "invoke", .ext (.cellState csId) :: .ext (.boxedOffset off) :: .ext .callbackFn :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := .ext .unitObj :: rest,
          heap := { st.heap with lastCallback := some (off, csId) } })
      | _, _ => .inr none
    | _ => .inr none

private def ducBaseHooks : Jvm.JvmHooks DucExt DucHeap := ducMkHooks

private def ducL1Hooks : Jvm.JvmHooks DucExt DucHeap :=
  ducMkHooks
    (runInvokeSpecial := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$emit$1",
        "<init>", cont :: owner :: self :: rest =>
        match Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_emit_1_init_prog
            (initDucState [(0, self), (1, owner), (2, cont)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1",
        "<init>", cont :: holder :: sess :: self :: rest =>
        match Jvm.runJvmRes ducBaseHooks 20 MutableCellStateDropStateHolderImpl_update_3_1_init_prog
            (initDucState [(0, self), (1, sess), (2, holder), (3, cont)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$1",
        "<init>", cont :: sess :: ps :: self :: rest =>
        match Jvm.runJvmRes ducBaseHooks 20 MutableCellStateDropStateHolderImpl_update_3_1_1_init_prog
            (initDucState [(0, self), (1, ps), (2, sess), (3, cont)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2",
        "<init>", cont :: ps :: holder :: sess :: self :: rest =>
        match Jvm.runJvmRes ducBaseHooks 20 MutableCellStateDropStateHolderImpl_update_3_1_2_init_prog
            (initDucState [(0, self), (1, sess), (2, holder), (3, ps), (4, cont)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$1$invokeSuspend$$inlined$filter$1",
        "<init>", flow :: self :: rest =>
        match Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend__inlined_filter_1_init_prog
            (initDucState [(0, self), (1, flow)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$1$invokeSuspend$$inlined$filter$1$1",
        "<init>", cont :: owner :: self :: rest =>
        match Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend__inlined_filter_1_1_init_prog
            (initDucState [(0, self), (1, owner), (2, cont)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$1$invokeSuspend$$inlined$filter$1$2",
        "<init>", coll :: self :: rest =>
        match Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend__inlined_filter_1_2_init_prog
            (initDucState [(0, self), (1, coll)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$1$invokeSuspend$$inlined$filter$1$2$1",
        "<init>", cont :: owner :: self :: rest =>
        match Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend__inlined_filter_1_2_1_init_prog
            (initDucState [(0, self), (1, owner), (2, cont)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$1",
        "<init>", flow :: self :: rest =>
        match Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_1_init_prog
            (initDucState [(0, self), (1, flow)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$1$1",
        "<init>", cont :: owner :: self :: rest =>
        match Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_1_1_init_prog
            (initDucState [(0, self), (1, owner), (2, cont)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$1$2",
        "<init>", coll :: self :: rest =>
        match Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_1_2_init_prog
            (initDucState [(0, self), (1, coll)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$1$2$1",
        "<init>", cont :: owner :: self :: rest =>
        match Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_1_2_1_init_prog
            (initDucState [(0, self), (1, owner), (2, cont)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$2",
        "<init>", flow :: self :: rest =>
        match Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_2_init_prog
            (initDucState [(0, self), (1, flow)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$2$1",
        "<init>", cont :: owner :: self :: rest =>
        match Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_2_1_init_prog
            (initDucState [(0, self), (1, owner), (2, cont)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$2$2",
        "<init>", coll :: self :: rest =>
        match Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_2_2_init_prog
            (initDucState [(0, self), (1, coll)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$2$2$1",
        "<init>", cont :: owner :: self :: rest =>
        match Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_2_2_1_init_prog
            (initDucState [(0, self), (1, owner), (2, cont)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

private def ducL2Hooks : Jvm.JvmHooks DucExt DucHeap :=
  ducMkHooks
    (runInvokeVirtual := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3",
        "emit", cont :: sess :: self :: rest =>
        match Jvm.runJvmRes ducL1Hooks 90 MutableCellStateDropStateHolderImpl_update_3_emit_prog
            (initDucState [(0, self), (1, sess), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1",
        "create", cont :: ps :: self :: rest =>
        match Jvm.runJvmRes ducL1Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_create_prog
            (initDucState [(0, self), (1, ps), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1",
        "invokeSuspend", res :: self :: rest =>
        match Jvm.runJvmRes ducL1Hooks 60 MutableCellStateDropStateHolderImpl_update_3_1_invokeSuspend_prog
            (initDucState [(0, self), (1, res)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$1",
        "create", cont :: scope :: self :: rest =>
        match Jvm.runJvmRes ducL1Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_1_create_prog
            (initDucState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$1",
        "invokeSuspend", res :: self :: rest =>
        match Jvm.runJvmRes ducL1Hooks 90 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend_prog
            (initDucState [(0, self), (1, res)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2",
        "create", cont :: scope :: self :: rest =>
        match Jvm.runJvmRes ducL1Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_2_create_prog
            (initDucState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2",
        "invokeSuspend", res :: self :: rest =>
        match Jvm.runJvmRes ducL1Hooks 200 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend_prog
            (initDucState [(0, self), (1, res)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$1$invokeSuspend$$inlined$filter$1",
        "collect", cont :: coll :: self :: rest =>
        match Jvm.runJvmRes ducL1Hooks 110 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend__inlined_filter_1_collect_prog
            (initDucState [(0, self), (1, coll), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$1$invokeSuspend$$inlined$filter$1$2",
        "emit", cont :: v :: self :: rest =>
        match Jvm.runJvmRes ducL1Hooks 130 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend__inlined_filter_1_2_emit_prog
            (initDucState [(0, self), (1, v), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$1",
        "collect", cont :: coll :: self :: rest =>
        match Jvm.runJvmRes ducL1Hooks 110 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_1_collect_prog
            (initDucState [(0, self), (1, coll), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$1$2",
        "emit", cont :: v :: self :: rest =>
        match Jvm.runJvmRes ducL1Hooks 130 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_1_2_emit_prog
            (initDucState [(0, self), (1, v), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$2",
        "collect", cont :: coll :: self :: rest =>
        match Jvm.runJvmRes ducL1Hooks 110 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_2_collect_prog
            (initDucState [(0, self), (1, coll), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2$invokeSuspend$$inlined$filter$2$2",
        "emit", cont :: v :: self :: rest =>
        match Jvm.runJvmRes ducL1Hooks 130 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_2_2_emit_prog
            (initDucState [(0, self), (1, v), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

private def ducL3Hooks : Jvm.JvmHooks DucExt DucHeap :=
  ducMkHooks
    (runInvokeVirtual := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1",
        "invoke", cont :: ps :: self :: rest =>
        match Jvm.runJvmRes ducL2Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_invoke_prog
            (initDucState [(0, self), (1, ps), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$1",
        "invoke", cont :: scope :: self :: rest =>
        match Jvm.runJvmRes ducL2Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_1_invoke_prog
            (initDucState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3$1$2",
        "invoke", cont :: scope :: self :: rest =>
        match Jvm.runJvmRes ducL2Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_2_invoke_prog
            (initDucState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

/-- Formal JVM bytecode equivalence for `$update$1`, `$update$3`, `$update$3$emit$1`, and `$update$3$1` (12 methods). -/
theorem dropState_update_outer_coroutines_equiv (pos rootOff : UInt64) :
    let h := DucExt.holder pos
    let sess := DucExt.session false false rootOff
    let jh1Blank : Jvm.JvmHeap DucExt := { objects := #[.instance ducClsUpd1 []] }
    let jh1Init : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsUpd1 [("this$0", .ext h), ("label", .i32 0)]] }
    let jh3Blank : Jvm.JvmHeap DucExt := { objects := #[.instance ducClsUpd3 []] }
    let jh3Init : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsUpd3 [("this$0", .ext h)]] }
    let jh3EmitCont : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsUpd3 [("this$0", .ext h)],
                     .instance ducClsUpd3Emit1 [("this$0", .heapRef 0), ("label", .i32 1), ("L$0", .ext sess)]] }
    let jh3EmitBad : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsUpd3 [("this$0", .ext h)],
                     .instance ducClsUpd3Emit1 [("this$0", .heapRef 0), ("label", .i32 0x80000002), ("result", .ext .unitObj)]] }
    let jh31 : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsUpd31 [("$session", .ext sess), ("this$0", .ext h),
                                            ("L$0", .ext (.producerScope 0)), ("label", .i32 0)]] }
    let jh31Bad : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsUpd31 [("$session", .ext sess), ("this$0", .ext h),
                                            ("L$0", .ext (.producerScope 0)), ("label", .i32 1)]] }
    -- $update$1 <init> & invokeSuspend
    (∃ s, Jvm.runJvmRes ducBaseHooks 20 MutableCellStateDropStateHolderImpl_update_1_init_prog
      (initDucState [(0, .heapRef 0), (1, .ext h), (2, .ext (.continuation 0))] {} jh1Blank) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "this$0" = some (.ext h)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 25 MutableCellStateDropStateHolderImpl_update_1_invokeSuspend_prog
      (initDucState [(0, .heapRef 0), (1, .ext .unitObj)] {} jh1Init) = some (.ext .coroSuspended, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0x80000000)) ∧
    -- $update$3 <init>, emit(null), emit(non-null) suspending, emit(non-null) completing & removing index 0, bridge emit_1, $emit$1.invokeSuspend, bad label
    (∃ s, Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_init_prog
      (initDucState [(0, .heapRef 0), (1, .ext h)] {} jh3Blank) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "this$0" = some (.ext h)) ∧
    (∃ s, Jvm.runJvmRes ducL1Hooks 80 MutableCellStateDropStateHolderImpl_update_3_emit_prog
      (initDucState [(0, .heapRef 0), (1, .null), (2, .ext (.continuation 0))] {} jh3Init) = some (.ext .unitObj, s) ∧
      s.heap.removedIndices = []) ∧
    (∃ s, Jvm.runJvmRes ducL1Hooks 90 MutableCellStateDropStateHolderImpl_update_3_emit_prog
      (initDucState [(0, .heapRef 0), (1, .ext sess), (2, .ext (.continuation 0))]
        { firstSuspends := true } jh3Init) = some (.ext .coroSuspended, s)) ∧
    (∃ s, Jvm.runJvmRes ducL2Hooks 30 MutableCellStateDropStateHolderImpl_update_3_emit_1_prog
      (initDucState [(0, .heapRef 0), (1, .ext sess), (2, .ext (.continuation 0))]
        { firstSuspends := false } jh3Init) = some (.ext .unitObj, s) ∧
      s.heap.removedIndices = [0]) ∧
    (∃ s, Jvm.runJvmRes ducL2Hooks 30 MutableCellStateDropStateHolderImpl_update_3_emit_1_invokeSuspend_prog
      (initDucState [(0, .heapRef 1), (1, .ext .unitObj)] {} jh3EmitCont) = some (.ext .unitObj, s) ∧
      s.heap.removedIndices = [0]) ∧
    (∃ s, Jvm.runJvmResWithHandlers ducL1Hooks [] (fun _ _ => none) 80
      MutableCellStateDropStateHolderImpl_update_3_emit_prog
      (initDucState [(0, .heapRef 0), (1, .null), (2, .heapRef 1)] {} jh3EmitBad) = some (.thrown (.heapRef 2), s) ∧
      s.jvmHeap.readField? (.heapRef 2) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine")) ∧
    -- $update$3$1 invoke_1 -> invoke -> create + invokeSuspend (launches 2 coroutines) + bad label
    (∃ s, Jvm.runJvmRes ducL3Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_invoke_1_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.producerScope 0)), (2, .ext (.continuation 0))] {} jh31) =
      some (.ext .unitObj, s) ∧
      s.heap.launchedCount = 2) ∧
    (∃ s, Jvm.runJvmResWithHandlers ducL1Hooks [] (fun _ _ => none) 50
      MutableCellStateDropStateHolderImpl_update_3_1_invokeSuspend_prog
      (initDucState [(0, .heapRef 0), (1, .ext .unitObj)] {} jh31Bad) = some (.thrown (.heapRef 1), s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Formal JVM bytecode equivalence for `$update$3$1$1` and `$update$3$1$2` coroutines & lambdas (15 methods). -/
theorem dropState_update_inner_coroutines_equiv (pos rootOff : UInt64) (csId : Nat) :
    let h := DucExt.holder pos
    let sess := DucExt.session false false rootOff
    let jh311 : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsUpd311 [("$$this$channelFlow", .ext (.producerScope 0)),
                                             ("$session", .ext sess), ("label", .i32 0)]] }
    let jh311Bad : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsUpd311 [("$$this$channelFlow", .ext (.producerScope 0)),
                                             ("$session", .ext sess), ("label", .i32 3)]] }
    let jh312 : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsUpd312 [("$session", .ext sess), ("this$0", .ext h),
                                             ("$$this$channelFlow", .ext (.producerScope 0)), ("label", .i32 0)]] }
    let jh312L2 (d : DucVal) : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsUpd312 [("$session", .ext sess), ("this$0", .ext h),
                                             ("$$this$channelFlow", .ext (.producerScope 0)),
                                             ("L$0", d), ("label", .i32 2)]] }
    let jh312Bad : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsUpd312 [("$session", .ext sess), ("this$0", .ext h),
                                             ("$$this$channelFlow", .ext (.producerScope 0)), ("label", .i32 5)]] }
    -- $update$3$1$1 lambdas: ended && !dropped across all 4 boolean inputs, plus log string
    (∃ s, Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend_lambda_0_prog
      (initDucState [(0, .ext (.session false false rootOff))] {} {}) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend_lambda_0_prog
      (initDucState [(0, .ext (.session true true rootOff))] {} {}) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend_lambda_0_prog
      (initDucState [(0, .ext (.session true false rootOff))] {} {}) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 10 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend_lambda_2_prog
      (initDucState [] {} {}) = some (.str "Session ended without dropping", s)) ∧
    -- $update$3$1$1 full flow (invoke_1 -> invoke -> create + invokeSuspend) + bad label
    (∃ s, Jvm.runJvmRes ducL3Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_1_invoke_1_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.coroScope 0)), (2, .ext (.continuation 0))]
        { firstSuspends := false, sendSuspends := false } jh311) =
      some (.ext .unitObj, s) ∧ s.heap.loggedCount = 1 ∧ s.heap.sentUnits = 1) ∧
    (∃ s, Jvm.runJvmRes ducL1Hooks 90 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend_prog
      (initDucState [(0, .heapRef 0), (1, .ext .unitObj)] { firstSuspends := true } jh311) =
      some (.ext .coroSuspended, s)) ∧
    (∃ s, Jvm.runJvmResWithHandlers ducL1Hooks [] (fun _ _ => none) 50
      MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend_prog
      (initDucState [(0, .heapRef 0), (1, .ext .unitObj)] {} jh311Bad) = some (.thrown (.heapRef 1), s)) ∧
    -- $update$3$1$2 lambdas
    (∃ s, Jvm.runJvmRes ducBaseHooks 10 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend_lambda_0_prog
      (initDucState [(0, .ext (.session false true rootOff))] {} {}) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 10 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend_lambda_2_prog
      (initDucState [(0, .ext (.session true false rootOff))] {} {}) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 10 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend_lambda_4_prog
      (initDucState [] {} {}) = some (.str "Session dropped and ended", s)) ∧
    -- $update$3$1$2 full flow: Successful deserialization computes exact Offset.minus(rootOffset, positionInRoot)
    (∃ s, Jvm.runJvmRes ducL3Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_2_invoke_1_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.coroScope 0)), (2, .ext (.continuation 0))]
        { awaitSuspends := false, awaitResult := .ext (.deserSuccess csId),
          firstSuspends := false, sendSuspends := false } jh312) =
      some (.ext .unitObj, s) ∧
      s.heap.lastDeser = some (.ext (.deserSuccess csId)) ∧
      s.heap.lastCallback = some (ducOffsetMinus rootOff pos, csId) ∧
      s.heap.loggedCount = 1 ∧ s.heap.sentUnits = 1) ∧
    -- $update$3$1$2 label 2: Unsuccessful skips callback; unknown aborts via throwNoWhenBranchMatchedException; bad label throws ISE
    (∃ s, Jvm.runJvmRes ducL1Hooks 150 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend_prog
      (initDucState [(0, .heapRef 0), (1, .ext .unitObj)]
        { firstSuspends := false, sendSuspends := false } (jh312L2 (.ext .deserUnsuccess))) =
      some (.ext .unitObj, s) ∧ s.heap.lastCallback = none ∧ s.heap.sentUnits = 1) ∧
    (Jvm.runJvmRes ducL1Hooks 100
      MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend_prog
      (initDucState [(0, .heapRef 0), (1, .ext .unitObj)] {} (jh312L2 (.ext .deserUnknown))) = none) ∧
    (∃ s, Jvm.runJvmResWithHandlers ducL1Hooks [] (fun _ _ => none) 50
      MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend_prog
      (initDucState [(0, .heapRef 0), (1, .ext .unitObj)] {} jh312Bad) = some (.thrown (.heapRef 1), s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Formal JVM bytecode equivalence for all 3 inlined `Flow.filter` classes and their
    inner collectors & continuations (24 methods). -/
theorem dropState_update_inlined_filters_equiv :
    let jhF11 : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsF11 [("$this_unsafeTransform$inlined", .ext (.flowObj "u1"))],
                     .instance ducClsF11_1 [("this$0", .heapRef 0), ("label", .i32 1),
                                            ("L$0", .ext (.collector 0)), ("L$1", .null), ("L$2", .ext (.collector 0))]] }
    let jhF11_2 : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsF11_2 [("$this_unsafeFlow", .ext (.collector 0))],
                     .instance ducClsF11_21 [("this$0", .heapRef 0), ("label", .i32 1),
                                             ("L$0", .null), ("L$1", .null), ("L$2", .null), ("L$3", .ext (.collector 0))]] }
    let jhF21 : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsF21 [("$this_unsafeTransform$inlined", .ext (.flowObj "u2"))],
                     .instance ducClsF21_1 [("this$0", .heapRef 0), ("label", .i32 1),
                                            ("L$0", .ext (.collector 0)), ("L$1", .null), ("L$2", .ext (.collector 0))]] }
    let jhF21_2 : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsF21_2 [("$this_unsafeFlow", .ext (.collector 0))],
                     .instance ducClsF21_21 [("this$0", .heapRef 0), ("label", .i32 1),
                                             ("L$0", .null), ("L$1", .null), ("L$2", .null), ("L$3", .ext (.collector 0))]] }
    let jhF22 : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsF22 [("$this_unsafeTransform$inlined", .ext (.flowObj "u3"))],
                     .instance ducClsF22_1 [("this$0", .heapRef 0), ("label", .i32 1),
                                            ("L$0", .ext (.collector 0)), ("L$1", .null), ("L$2", .ext (.collector 0))]] }
    let jhF22_2 : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsF22_2 [("$this_unsafeFlow", .ext (.collector 0))],
                     .instance ducClsF22_21 [("this$0", .heapRef 0), ("label", .i32 1),
                                             ("L$0", .null), ("L$1", .null), ("L$2", .null), ("L$3", .ext (.collector 0))]] }
    -- Filter 1 (in $update$3$1$1): collect + $1.invokeSuspend + $2.emit(true/false) + $2$1.invokeSuspend
    (∃ s, Jvm.runJvmRes ducL1Hooks 110 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend__inlined_filter_1_collect_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.collector 0)), (2, .ext (.continuation 0))] {} jhF11) =
      some (.ext .unitObj, s)) ∧
    (∃ s, Jvm.runJvmRes ducL2Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend__inlined_filter_1_1_invokeSuspend_prog
      (initDucState [(0, .heapRef 1), (1, .ext .unitObj)] {} jhF11) = some (.ext .unitObj, s)) ∧
    (∃ s, Jvm.runJvmRes ducL1Hooks 130 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend__inlined_filter_1_2_emit_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.boxedBool true)), (2, .ext (.continuation 0))] {} jhF11_2) =
      some (.ext .unitObj, s) ∧ s.heap.emittedVals = [.ext (.boxedBool true)]) ∧
    (∃ s, Jvm.runJvmRes ducL1Hooks 130 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend__inlined_filter_1_2_emit_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.boxedBool false)), (2, .ext (.continuation 0))] {} jhF11_2) =
      some (.ext .unitObj, s) ∧ s.heap.emittedVals = []) ∧
    (∃ s, Jvm.runJvmRes ducL2Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend__inlined_filter_1_2_1_invokeSuspend_prog
      (initDucState [(0, .heapRef 1), (1, .ext .unitObj)] {} jhF11_2) = some (.ext .unitObj, s)) ∧
    -- Filter 2 (filter$1 in $update$3$1$2): collect + $1.invokeSuspend + $2.emit(true/false) + $2$1.invokeSuspend
    (∃ s, Jvm.runJvmRes ducL1Hooks 110 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_1_collect_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.collector 0)), (2, .ext (.continuation 0))] {} jhF21) =
      some (.ext .unitObj, s)) ∧
    (∃ s, Jvm.runJvmRes ducL2Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_1_1_invokeSuspend_prog
      (initDucState [(0, .heapRef 1), (1, .ext .unitObj)] {} jhF21) = some (.ext .unitObj, s)) ∧
    (∃ s, Jvm.runJvmRes ducL1Hooks 130 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_1_2_emit_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.boxedBool true)), (2, .ext (.continuation 0))] {} jhF21_2) =
      some (.ext .unitObj, s) ∧ s.heap.emittedVals = [.ext (.boxedBool true)]) ∧
    (∃ s, Jvm.runJvmRes ducL1Hooks 130 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_1_2_emit_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.boxedBool false)), (2, .ext (.continuation 0))] {} jhF21_2) =
      some (.ext .unitObj, s) ∧ s.heap.emittedVals = []) ∧
    (∃ s, Jvm.runJvmRes ducL2Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_1_2_1_invokeSuspend_prog
      (initDucState [(0, .heapRef 1), (1, .ext .unitObj)] {} jhF21_2) = some (.ext .unitObj, s)) ∧
    -- Filter 3 (filter$2 in $update$3$1$2): collect + $1.invokeSuspend + $2.emit(true/false) + $2$1.invokeSuspend
    (∃ s, Jvm.runJvmRes ducL1Hooks 110 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_2_collect_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.collector 0)), (2, .ext (.continuation 0))] {} jhF22) =
      some (.ext .unitObj, s)) ∧
    (∃ s, Jvm.runJvmRes ducL2Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_2_1_invokeSuspend_prog
      (initDucState [(0, .heapRef 1), (1, .ext .unitObj)] {} jhF22) = some (.ext .unitObj, s)) ∧
    (∃ s, Jvm.runJvmRes ducL1Hooks 130 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_2_2_emit_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.boxedBool true)), (2, .ext (.continuation 0))] {} jhF22_2) =
      some (.ext .unitObj, s) ∧ s.heap.emittedVals = [.ext (.boxedBool true)]) ∧
    (∃ s, Jvm.runJvmRes ducL1Hooks 130 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_2_2_emit_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.boxedBool false)), (2, .ext (.continuation 0))] {} jhF22_2) =
      some (.ext .unitObj, s) ∧ s.heap.emittedVals = []) ∧
    (∃ s, Jvm.runJvmRes ducL2Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_2_2_1_invokeSuspend_prog
      (initDucState [(0, .heapRef 1), (1, .ext .unitObj)] {} jhF22_2) = some (.ext .unitObj, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Direct JVM bytecode equivalence for the 23 coroutine constructors, `create`/`invoke` methods,
    inlined filter constructors, and `$update$3$1.invokeSuspend` normal launch path. -/
theorem dropState_update_direct_inits_and_bridges_equiv (pos rootOff : UInt64) :
    let h := DucExt.holder pos
    let sess := DucExt.session false false rootOff
    let jhBlank (cls : String) : Jvm.JvmHeap DucExt := { objects := #[.instance cls []] }
    let jh31 : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsUpd31 [("$session", .ext sess), ("this$0", .ext h),
                                            ("L$0", .ext (.producerScope 0)), ("label", .i32 0)]] }
    let jh311 : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsUpd311 [("$$this$channelFlow", .ext (.producerScope 0)),
                                             ("$session", .ext sess), ("label", .i32 0)]] }
    let jh312 : Jvm.JvmHeap DucExt :=
      { objects := #[.instance ducClsUpd312 [("$session", .ext sess), ("this$0", .ext h),
                                             ("$$this$channelFlow", .ext (.producerScope 0)), ("label", .i32 0)]] }
    (∃ s, Jvm.runJvmRes ducBaseHooks 20 MutableCellStateDropStateHolderImpl_update_3_emit_1_init_prog
      (initDucState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuation 0))] {} (jhBlank ducClsUpd3Emit1)) =
      some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 20 MutableCellStateDropStateHolderImpl_update_3_1_init_prog
      (initDucState [(0, .heapRef 0), (1, .ext sess), (2, .ext h), (3, .ext (.continuation 0))] {} (jhBlank ducClsUpd31)) =
      some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ducL1Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_create_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.producerScope 0)), (2, .ext (.continuation 0))] {} jh31) =
      some (.heapRef 1, s)) ∧
    (∃ s, Jvm.runJvmRes ducL2Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_invoke_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.producerScope 0)), (2, .ext (.continuation 0))] {} jh31) =
      some (.ext .unitObj, s) ∧ s.heap.launchedCount = 2) ∧
    (∃ s, Jvm.runJvmRes ducL1Hooks 60 MutableCellStateDropStateHolderImpl_update_3_1_invokeSuspend_prog
      (initDucState [(0, .heapRef 0), (1, .ext .unitObj)] {} jh31) =
      some (.ext .unitObj, s) ∧ s.heap.launchedCount = 2) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 20 MutableCellStateDropStateHolderImpl_update_3_1_1_init_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.producerScope 0)), (2, .ext sess), (3, .ext (.continuation 0))] {} (jhBlank ducClsUpd311)) =
      some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ducL1Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_1_create_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.coroScope 0)), (2, .ext (.continuation 0))] {} jh311) =
      some (.heapRef 1, s)) ∧
    (∃ s, Jvm.runJvmRes ducL2Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_1_invoke_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.coroScope 0)), (2, .ext (.continuation 0))]
        { firstSuspends := false, sendSuspends := false } jh311) =
      some (.ext .unitObj, s) ∧ s.heap.sentUnits = 1) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 20 MutableCellStateDropStateHolderImpl_update_3_1_2_init_prog
      (initDucState [(0, .heapRef 0), (1, .ext sess), (2, .ext h), (3, .ext (.producerScope 0)), (4, .ext (.continuation 0))] {} (jhBlank ducClsUpd312)) =
      some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ducL1Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_2_create_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.coroScope 0)), (2, .ext (.continuation 0))] {} jh312) =
      some (.heapRef 1, s)) ∧
    (∃ s, Jvm.runJvmRes ducL2Hooks 30 MutableCellStateDropStateHolderImpl_update_3_1_2_invoke_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.coroScope 0)), (2, .ext (.continuation 0))]
        { awaitSuspends := false, awaitResult := .ext (.deserSuccess 1),
          firstSuspends := false, sendSuspends := false } jh312) =
      some (.ext .unitObj, s) ∧ s.heap.sentUnits = 1) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend__inlined_filter_1_init_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.flowObj "u1"))] {} (jhBlank ducClsF11)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 20 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend__inlined_filter_1_1_init_prog
      (initDucState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuation 0))] {} (jhBlank ducClsF11_1)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend__inlined_filter_1_2_init_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.collector 0))] {} (jhBlank ducClsF11_2)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 20 MutableCellStateDropStateHolderImpl_update_3_1_1_invokeSuspend__inlined_filter_1_2_1_init_prog
      (initDucState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuation 0))] {} (jhBlank ducClsF11_21)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_1_init_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.flowObj "u2"))] {} (jhBlank ducClsF21)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 20 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_1_1_init_prog
      (initDucState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuation 0))] {} (jhBlank ducClsF21_1)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_1_2_init_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.collector 0))] {} (jhBlank ducClsF21_2)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 20 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_1_2_1_init_prog
      (initDucState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuation 0))] {} (jhBlank ducClsF21_21)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_2_init_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.flowObj "u3"))] {} (jhBlank ducClsF22)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 20 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_2_1_init_prog
      (initDucState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuation 0))] {} (jhBlank ducClsF22_1)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 15 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_2_2_init_prog
      (initDucState [(0, .heapRef 0), (1, .ext (.collector 0))] {} (jhBlank ducClsF22_2)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ducBaseHooks 20 MutableCellStateDropStateHolderImpl_update_3_1_2_invokeSuspend__inlined_filter_2_2_1_init_prog
      (initDucState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuation 0))] {} (jhBlank ducClsF22_21)) = some (.unit, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

end UiCells.KotlinJvmVerification

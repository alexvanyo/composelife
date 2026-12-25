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
import Jvm.Coroutines
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiCommon.KotlinJvmVerification

open UiCommon.KotlinJvmBytecode

set_option maxRecDepth 8000

/-!
# Cooperative Coroutine Cancellation Verification for `AnchoredDraggable2DState.anchoredDrag`

Applies the cooperative single-threaded coroutine scheduler (`Jvm.Coroutines.runSchedule`)
directly to ComposeLife's lifted production `suspend` bytecode and JVM exception tables:

1. `AnchoredDraggable2DState.anchoredDrag(targetValue, dragPriority, block)`:
   - Lifted state machine: `AnchoredDraggable2DState_anchoredDrag_1_prog`
   - Lifted JVM exception table: `AnchoredDraggable2DState_anchoredDrag_1_handlers`
   - Lifted `ContinuationImpl.invokeSuspend`: `AnchoredDraggable2DState_anchoredDrag_3_invokeSuspend_prog`
   - Lifted `dragMutex.mutate` body: `AnchoredDraggable2DState_anchoredDrag_4_{init,create,invoke,invokeSuspend}_prog`
   - Proves that initial entry suspends at `dragMutex.mutate` while holding `dragTarget = targetValue`,
     and that normal completion, direct `CancellationException` injection at resumption, and
     structured parent-job `ScheduleAction.cancelTree` ALL unwind through the lifted `finally`
     block to restore `dragTarget = null` and perform closest-anchor settlement.

2. `AnchoredDraggable2DState.anchoredDrag(dragPriority, block)` (without `targetValue`):
   - Lifted state machine: `AnchoredDraggable2DState_anchoredDrag_prog`
   - Lifted JVM exception table: `AnchoredDraggable2DState_anchoredDrag_handlers`
   - Lifted `ContinuationImpl.invokeSuspend`: `AnchoredDraggable2DState_anchoredDrag_1_invokeSuspend_prog`
   - Lifted `dragMutex.mutate` body: `AnchoredDraggable2DState_anchoredDrag_2_{init,create,invoke,invokeSuspend}_prog`
   - Proves that both normal completion and cancellation (direct or via `cancelTree`) at
     `dragMutex.mutate` run the lifted `finally` closest-anchor settlement block.
-/

/-! ### Self-Contained Coroutine Domain, Heap, and Hooks -/

/-- Domain extension values for cooperative coroutine scheduling of `AnchoredDraggable2DState.anchoredDrag`. -/
private inductive DragCoroExt where
  | unitObj
  | coroutineSuspended
  | cancelEx
  | resultFailure (ex : DragCoroExt)
  | mutatePriority (tag : String)
  | boxedOffset (bits : UInt64)
  | anchors (id : UInt32)
  | fn0 (tag : String)
  | fn1 (tag : String)
  | fn3 (tag : String)
  | fn4 (tag : String)
  | continuation
  deriving Repr, DecidableEq, Inhabited

private abbrev DragCoroVal := Jvm.JvmVal DragCoroExt

/-- Auxiliary heap state modeling Compose anchors, offset distance, confirmation, and coroutine call counts. -/
private structure DragCoroHeap where
  hasPositionForFn : UInt32 → DragCoroVal → Bool := fun _ _ => true
  closestAnchorFn : UInt32 → UInt64 → DragCoroVal := fun _ _ => .null
  positionOfFn : UInt32 → DragCoroVal → UInt64 := fun _ _ => 0
  offsetMinusFn : UInt64 → UInt64 → UInt64 := fun a b => a - b
  distanceSqFn : UInt64 → Float32 := fun _ => Float32.ofBits 0
  confirmResult : Bool := true
  mutateCalls : Nat := 0
  restartableCalls : Nat := 0
  deriving Inhabited

private abbrev DragCoroState := Jvm.JvmState DragCoroExt DragCoroHeap

private def dragCoroInitState (slots : List (Nat × DragCoroVal))
    (hp : DragCoroHeap := {}) (jh : Jvm.JvmHeap DragCoroExt := {}) : DragCoroState :=
  Jvm.initJvmState slots (.i32 0) hp jh

/-- Extracts the wrapped `Throwable` from `kotlin.Result$Failure` for `ResultKt.throwOnFailure`. -/
private def dragCoroExtractFailure? : DragCoroVal → Option DragCoroVal
  | .ext (.resultFailure ex) => some (.ext ex)
  | _ => none

private def dragCoroIsSubtype (sub sup : String) : Bool :=
  Jvm.defaultClassIsSubtypeOf sub sup ||
  match sub, sup with
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$1",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2",
    "kotlin/jvm/functions/Function1" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2$2",
    "kotlin/jvm/functions/Function2" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$3",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4",
    "kotlin/jvm/functions/Function1" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4$2",
    "kotlin/jvm/functions/Function2" => true
  | "androidx/compose/runtime/MutableState",
    "androidx/compose/runtime/State" => true
  | "java/util/concurrent/CancellationException", "java/lang/Exception" => true
  | "java/util/concurrent/CancellationException", "java/lang/RuntimeException" => true
  | "java/util/concurrent/CancellationException", "java/lang/Throwable" => true
  | _, _ => false

private def dragCoroBeqExt (a b : DragCoroExt) : Bool := a == b

private def dragCoroBeqRefExt (a b : DragCoroExt) : Option Bool := some (a == b)

private def dragCoroNewClassFields (cls : String) : List (String × DragCoroVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$1" =>
    [("label", .i32 0), ("result", .null), ("L$0", .null), ("L$1", .null)]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2" =>
    [("label", .i32 0)]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$3" =>
    [("label", .i32 0), ("result", .null), ("L$0", .null), ("L$1", .null), ("L$2", .null)]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4" =>
    [("label", .i32 0)]
  | _ => []

/-- Initial `JvmHeap` containing an `AnchoredDraggable2DState` (addr `0`), `MutatorMutex` (`1`),
and its `MutableState` delegates: `currentValue` (`2`), `offset` (`3`), `dragTarget` (`4`),
`anchors` (`5`), and `targetValue` (`6`). -/
private def dragCoroMkStateHeap
    (curVal : DragCoroVal)
    (offBits : UInt64 := 0)
    (dragTargetVal : DragCoroVal := .null)
    (anchorsId : UInt32 := 1) : Jvm.JvmHeap DragCoroExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState"
        [("confirmValueChange", .ext (.fn1 "confirm")),
         ("dragMutex", .heapRef 1),
         ("currentValue$delegate", .heapRef 2),
         ("offset$delegate", .heapRef 3),
         ("dragTarget$delegate", .heapRef 4),
         ("anchors$delegate", .heapRef 5),
         ("targetValue$delegate", .heapRef 6)],
      .instance "androidx/compose/foundation/MutatorMutex" [],
      .instance "androidx/compose/runtime/MutableState" [("value", curVal)],
      .instance "androidx/compose/runtime/MutableState" [("value", .ext (.boxedOffset offBits))],
      .instance "androidx/compose/runtime/MutableState" [("value", dragTargetVal)],
      .instance "androidx/compose/runtime/MutableState" [("value", .ext (.anchors anchorsId))],
      .instance "androidx/compose/runtime/State" [("value", curVal)]
    ] }

private def dragCoroReadCurrentValue? (jh : Jvm.JvmHeap DragCoroExt) : Option DragCoroVal :=
  jh.readField? (.heapRef 2) "value"

private def dragCoroReadDragTarget? (jh : Jvm.JvmHeap DragCoroExt) : Option DragCoroVal :=
  jh.readField? (.heapRef 4) "value"

/-- Distance squared `0.0f` (`<= 0.5f`) when `withinThreshold = true`, or `1.0f` (`> 0.5f`) otherwise. -/
private def dragCoroDistSqOf (withinThreshold : Bool) : Float32 :=
  if withinThreshold then Float32.ofBits 0 else Float32.ofBits 1065353216

private def dragCoroMkHeap (closestVal : String) (withinThreshold confirm : Bool) : DragCoroHeap :=
  { hasPositionForFn := fun _ _ => true
    closestAnchorFn := fun _ _ => .str closestVal
    positionOfFn := fun _ _ => 0
    distanceSqFn := fun _ => dragCoroDistSqOf withinThreshold
    confirmResult := confirm }

/-- Level 0 hooks: JDK/Kotlin/Compose runtime primitives and `access$restartable` suspension point. -/
private def dragCoroHooks0 : Jvm.JvmHooks DragCoroExt DragCoroHeap where
  beqExt := dragCoroBeqExt
  beqRefExt := dragCoroBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := dragCoroIsSubtype
  checkCast cls v :=
    match cls, v with
    | "androidx/compose/foundation/MutatePriority", .ext (.mutatePriority _) => some v
    | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => some v
    | "com/alexvanyo/composelife/ui/util/DraggableAnchors2D", .ext (.anchors _) => some v
    | "kotlin/coroutines/Continuation", .ext .continuation => some v
    | "kotlin/jvm/functions/Function0", .ext (.fn0 _) => some v
    | "kotlin/jvm/functions/Function1", .ext (.fn1 _) => some v
    | "kotlin/jvm/functions/Function3", .ext (.fn3 _) => some v
    | "kotlin/jvm/functions/Function4", .ext (.fn4 _) => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "androidx/compose/foundation/MutatePriority", "Default" => some (.ext (.mutatePriority "Default"))
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls (dragCoroNewClassFields cls))
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind _bsmArg desc :=
    if bsmKind == "LambdaMetafactory" then
      if desc.startsWith "()" then
        Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.fn1 "defaultConfirm"))
      else
        Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.fn0 "inputsFn0"))
    else .inr none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "message" (.str msg)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "kotlin/coroutines/jvm/internal/ContinuationImpl", "<init>",
        "(Lkotlin/coroutines/Continuation;)V", cont :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "completion" cont
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>",
        "(ILkotlin/coroutines/Continuation;)V", cont :: arity :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "arity" arity
      let h2 := h1.writeField addr "completion" cont
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2$2", "<init>",
        "(Lkotlin/jvm/functions/Function3;Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Lkotlin/coroutines/Continuation;)V",
        cont :: stateV :: blk :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "$block" blk
      let h2 := h1.writeField addr "this$0" stateV
      let h3 := h2.writeField addr "completion" cont
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4$2", "<init>",
        "(Lkotlin/jvm/functions/Function4;Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Lkotlin/coroutines/Continuation;)V",
        cont :: stateV :: blk :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "$block" blk
      let h2 := h1.writeField addr "this$0" stateV
      let h3 := h2.writeField addr "completion" cont
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
    | some r => r
    | none =>
      match cls, method, desc, st.stack with
      | "androidx/compose/ui/geometry/Offset", "minus-MK-Hz9U", "(JJ)J",
          .i64 b :: .i64 a :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.offsetMinusFn a b) :: rest })
      | "androidx/compose/ui/geometry/Offset", "getDistanceSquared-impl", "(J)F",
          .i64 bits :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (st.heap.distanceSqFn bits) :: rest })
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt", "access$restartable",
          "(Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: _blk :: _inputs :: rest =>
        let hp' := { st.heap with restartableCalls := st.heap.restartableCalls + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest, heap := hp' })
      | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/geometry/Offset", "unbox-impl", "()J",
        .ext (.boxedOffset bits) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/State", "getValue", "()Ljava/lang/Object;", recv :: rest =>
      match st.jvmHeap.readField? recv "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "androidx/compose/runtime/MutableState", "setValue", "(Ljava/lang/Object;)V",
        v :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "value" v
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/util/DraggableAnchors2D", "closestAnchor-k-4lQ0M",
        "(J)Ljava/lang/Object;", .i64 off :: .ext (.anchors id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.closestAnchorFn id off :: rest })
    | "com/alexvanyo/composelife/ui/util/DraggableAnchors2D", "positionOf-tuRUvjQ",
        "(Ljava/lang/Object;)J", v :: .ext (.anchors id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.positionOfFn id v) :: rest })
    | "com/alexvanyo/composelife/ui/util/DraggableAnchors2D", "hasPositionFor",
        "(Ljava/lang/Object;)Z", v :: .ext (.anchors id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool (st.heap.hasPositionForFn id v) :: rest })
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        _arg :: .ext (.fn1 _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool st.heap.confirmResult :: rest })
    | _, _, _, _ => .inr none

private def dragCoroCallVoid (hooks : Jvm.JvmHooks DragCoroExt DragCoroHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × DragCoroVal))
    (st : DragCoroState) (rest : List DragCoroVal) : Option DragCoroState ⊕ Option DragCoroVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (dragCoroInitState slots st.heap st.jvmHeap) with
  | some (_, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

private def dragCoroCallVal (hooks : Jvm.JvmHooks DragCoroExt DragCoroHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × DragCoroVal))
    (st : DragCoroState) (rest : List DragCoroVal) : Option DragCoroState ⊕ Option DragCoroVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (dragCoroInitState slots st.heap st.jvmHeap) with
  | some (res, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

/-- Level 1 hooks: dispatch `AnchoredDraggable2DState` property accessors and `$anchoredDrag$1..4.<init>`. -/
private def dragCoroHooks1 : Jvm.JvmHooks DragCoroExt DragCoroHeap :=
  { dragCoroHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "setCurrentValue",
          "(Ljava/lang/Object;)V", v :: recv :: rest =>
        dragCoroCallVoid dragCoroHooks0 25 AnchoredDraggable2DState_setCurrentValue_prog
          [(0, recv), (1, v)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "setDragTarget",
          "(Ljava/lang/Object;)V", v :: recv :: rest =>
        dragCoroCallVoid dragCoroHooks0 25 AnchoredDraggable2DState_setDragTarget_prog
          [(0, recv), (1, v)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$1", "<init>",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Lkotlin/coroutines/Continuation;)V",
          cont :: stateV :: recv :: rest =>
        dragCoroCallVoid dragCoroHooks0 15 AnchoredDraggable2DState_anchoredDrag_1_init_prog
          [(0, recv), (1, stateV), (2, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2", "<init>",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Lkotlin/jvm/functions/Function3;Lkotlin/coroutines/Continuation;)V",
          cont :: blk :: stateV :: recv :: rest =>
        dragCoroCallVoid dragCoroHooks0 20 AnchoredDraggable2DState_anchoredDrag_2_init_prog
          [(0, recv), (1, stateV), (2, blk), (3, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$3", "<init>",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Lkotlin/coroutines/Continuation;)V",
          cont :: stateV :: recv :: rest =>
        dragCoroCallVoid dragCoroHooks0 15 AnchoredDraggable2DState_anchoredDrag_3_init_prog
          [(0, recv), (1, stateV), (2, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4", "<init>",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Ljava/lang/Object;Lkotlin/jvm/functions/Function4;Lkotlin/coroutines/Continuation;)V",
          cont :: blk :: tgt :: stateV :: recv :: rest =>
        dragCoroCallVoid dragCoroHooks0 25 AnchoredDraggable2DState_anchoredDrag_4_init_prog
          [(0, recv), (1, stateV), (2, tgt), (3, blk), (4, cont)] st rest
      | _, _, _, _ => dragCoroHooks0.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "access$setDragTarget",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Ljava/lang/Object;)V",
          v :: recv :: rest =>
        dragCoroCallVoid dragCoroHooks0 25 AnchoredDraggable2DState_setDragTarget_prog
          [(0, recv), (1, v)] st rest
      | _, _, _, _ => dragCoroHooks0.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "getOffset-F1C5BW0",
          "()J", recv :: rest =>
        dragCoroCallVal dragCoroHooks0 25 AnchoredDraggable2DState_getOffset_prog
          [(0, recv)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "getAnchors",
          "()Lcom/alexvanyo/composelife/ui/util/DraggableAnchors2D;", recv :: rest =>
        dragCoroCallVal dragCoroHooks0 25 AnchoredDraggable2DState_getAnchors_prog
          [(0, recv)] st rest
      | _, _, _, _ => dragCoroHooks0.stepInvokeVirtual st cls method desc }

/-- Level 2 hooks: dispatch `$anchoredDrag$2.{create,invokeSuspend}` and
`$anchoredDrag$4.{create,invokeSuspend}` so `dragMutex.mutate` runs the real lifted lambda body
(which executes `access$setDragTarget(this$0, targetValue)` before suspending at `restartable`). -/
private def dragCoroHooks2 : Jvm.JvmHooks DragCoroExt DragCoroHeap :=
  { dragCoroHooks1 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2", "create",
          "(Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;", cont :: recv :: rest =>
        dragCoroCallVal dragCoroHooks1 25 AnchoredDraggable2DState_anchoredDrag_2_create_prog
          [(0, recv), (1, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2", "invokeSuspend",
          "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: recv :: rest =>
        dragCoroCallVal dragCoroHooks1 60 AnchoredDraggable2DState_anchoredDrag_2_invokeSuspend_prog
          [(0, recv), (1, arg)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4", "create",
          "(Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;", cont :: recv :: rest =>
        dragCoroCallVal dragCoroHooks1 25 AnchoredDraggable2DState_anchoredDrag_4_create_prog
          [(0, recv), (1, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4", "invokeSuspend",
          "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: recv :: rest =>
        dragCoroCallVal dragCoroHooks1 65 AnchoredDraggable2DState_anchoredDrag_4_invokeSuspend_prog
          [(0, recv), (1, arg)] st rest
      | _, _, _, _ => dragCoroHooks1.stepInvokeVirtual st cls method desc }

/-- Level 3 hooks: `MutatorMutex.mutate` invokes the lifted `$anchoredDrag$4.invoke` (setting
`dragTarget = targetValue` via `access$setDragTarget`) or `$anchoredDrag$2.invoke` until
`access$restartable` suspends with `COROUTINE_SUSPENDED`. -/
private def dragCoroBaseHooks : Jvm.JvmHooks DragCoroExt DragCoroHeap :=
  { dragCoroHooks2 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "androidx/compose/foundation/MutatorMutex", "mutate",
          "(Landroidx/compose/foundation/MutatePriority;Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: fn1 :: _prio :: recv :: rest =>
        if recv.isRef && !recv.isNull then
          let hp1 := { st.heap with mutateCalls := st.heap.mutateCalls + 1 }
          let st1 := { st with heap := hp1 }
          match fn1 with
          | .heapRef fnAddr =>
            match st.jvmHeap.get? fnAddr with
            | some (.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4" _) =>
              dragCoroCallVal dragCoroHooks2 25 AnchoredDraggable2DState_anchoredDrag_4_invoke_prog
                [(0, fn1), (1, cont)] st1 rest
            | some (.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2" _) =>
              dragCoroCallVal dragCoroHooks2 25 AnchoredDraggable2DState_anchoredDrag_2_invoke_prog
                [(0, fn1), (1, cont)] st1 rest
            | _ => .inr none
          | _ => .inr none
        else .inr none
      | _, _, _, _ => dragCoroHooks2.stepInvokeVirtual st cls method desc }

/-- Throw delegation hook for `ContinuationImpl.invokeSuspend`: invokes the real lifted
`AnchoredDraggable2DState_anchoredDrag_1_prog` / `AnchoredDraggable2DState_anchoredDrag_prog`
with their real lifted exception handler tables (`*_handlers`) and `coroThrowOnFailureHook`,
propagating any uncaught `.thrown` exception out of `invokeSuspend` after `finally` cleanup. -/
private def dragCoroDelegateThrowHook : Jvm.JvmThrowHook DragCoroExt DragCoroHeap := fun st instr =>
  match instr, st.stack with
  | .invokevirtual "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" "anchoredDrag"
      "(Ljava/lang/Object;Landroidx/compose/foundation/MutatePriority;Lkotlin/jvm/functions/Function4;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
      cont :: blk :: prio :: tgt :: recv :: _ =>
    let stCall := dragCoroInitState [(0, recv), (1, tgt), (2, prio), (3, blk), (4, cont)]
      st.heap st.jvmHeap
    match Jvm.runJvmResWithHandlersFast dragCoroBaseHooks
        AnchoredDraggable2DState_anchoredDrag_1_handlers
        (Jvm.Coroutines.coroThrowOnFailureHook dragCoroExtractFailure?)
        180 AnchoredDraggable2DState_anchoredDrag_1_prog 0
        AnchoredDraggable2DState_anchoredDrag_1_prog stCall with
    | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
    | _ => none
  | .invokevirtual "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" "anchoredDrag"
      "(Landroidx/compose/foundation/MutatePriority;Lkotlin/jvm/functions/Function3;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
      cont :: blk :: prio :: recv :: _ =>
    let stCall := dragCoroInitState [(0, recv), (1, prio), (2, blk), (3, cont)]
      st.heap st.jvmHeap
    match Jvm.runJvmResWithHandlersFast dragCoroBaseHooks
        AnchoredDraggable2DState_anchoredDrag_handlers
        (Jvm.Coroutines.coroThrowOnFailureHook dragCoroExtractFailure?)
        160 AnchoredDraggable2DState_anchoredDrag_prog 0
        AnchoredDraggable2DState_anchoredDrag_prog stCall with
    | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
    | _ => none
  | _, _ => none

/-- Resume hooks for `ContinuationImpl.invokeSuspend`: dispatches normal returns of both
`AnchoredDraggable2DState.anchoredDrag` overloads with their real lifted exception tables. -/
private def dragCoroResumeHooks : Jvm.JvmHooks DragCoroExt DragCoroHeap :=
  { dragCoroBaseHooks with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "anchoredDrag",
          "(Ljava/lang/Object;Landroidx/compose/foundation/MutatePriority;Lkotlin/jvm/functions/Function4;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: blk :: prio :: tgt :: recv :: rest =>
        let stCall := dragCoroInitState [(0, recv), (1, tgt), (2, prio), (3, blk), (4, cont)]
          st.heap st.jvmHeap
        match Jvm.runJvmResWithHandlersFast dragCoroBaseHooks
            AnchoredDraggable2DState_anchoredDrag_1_handlers
            (Jvm.Coroutines.coroThrowOnFailureHook dragCoroExtractFailure?)
            180 AnchoredDraggable2DState_anchoredDrag_1_prog 0
            AnchoredDraggable2DState_anchoredDrag_1_prog stCall with
        | some (.returned retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "anchoredDrag",
          "(Landroidx/compose/foundation/MutatePriority;Lkotlin/jvm/functions/Function3;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: blk :: prio :: recv :: rest =>
        let stCall := dragCoroInitState [(0, recv), (1, prio), (2, blk), (3, cont)]
          st.heap st.jvmHeap
        match Jvm.runJvmResWithHandlersFast dragCoroBaseHooks
            AnchoredDraggable2DState_anchoredDrag_handlers
            (Jvm.Coroutines.coroThrowOnFailureHook dragCoroExtractFailure?)
            160 AnchoredDraggable2DState_anchoredDrag_prog 0
            AnchoredDraggable2DState_anchoredDrag_prog stCall with
        | some (.returned retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | _ => .inr none
      | _, _, _, _ => dragCoroBaseHooks.stepInvokeVirtual st cls method desc }

/-- Cooperative coroutine scheduler configuration tying `Jvm.Coroutines.runSchedule` directly to
the lifted `AnchoredDraggable2DState$anchoredDrag$3.invokeSuspend` and
`AnchoredDraggable2DState$anchoredDrag$1.invokeSuspend` state machines. -/
private def dragCoroSchedCfg : Jvm.Coroutines.SchedulerConfig DragCoroExt DragCoroHeap := {
  hooks := dragCoroResumeHooks
  lookupProgram := fun
    | "anchoredDragTarget" =>
      some {
        prog := AnchoredDraggable2DState_anchoredDrag_3_invokeSuspend_prog
        handlers := []
        fuel := 40
      }
    | "anchoredDragNoTarget" =>
      some {
        prog := AnchoredDraggable2DState_anchoredDrag_1_invokeSuspend_prog
        handlers := []
        fuel := 40
      }
    | _ => none
  encodePayload := fun
    | .ok v => v
    | .failure (.ext ex) => .ext (.resultFailure ex)
    | .failure _ => .ext (.resultFailure .cancelEx)
  extractFailure? := dragCoroExtractFailure?
  isSuspendedVal := fun a b =>
    match a, b with
    | .ext .coroutineSuspended, .ext .coroutineSuspended => true
    | _, _ => false
  baseThrowHook := dragCoroDelegateThrowHook
}

/-! ### Zero-Materialization Single-Pass Coroutine Proof Helpers -/

/-- Proves `∃ a, x = some a ∧ proj a = expected` in a single evaluation pass without
materializing `a` across multiple `rfl` checks. -/
private theorem dragCoro_exists_of_map {α β : Type} (x : Option α) (proj : α → β) (expected : β)
    (h : x.map proj = some expected) :
    ∃ a, x = some a ∧ proj a = expected := by
  cases hx : x with
  | none => simp [hx] at h
  | some a =>
    simp only [hx, Option.map_some, Option.some.injEq] at h
    exact ⟨a, rfl, h⟩

/-- Proves `∃ s0 sEnd, startOpt = some s0 ∧ runFn s0 = some sEnd ∧ proj s0 sEnd = expected`
in a single kernel evaluation pass without materializing intermediate `SchedulerState`s. -/
private theorem dragCoro_exists_start_and_run {α β γ : Type}
    (startOpt : Option α) (runFn : α → Option β) (proj : α → β → γ) (expected : γ)
    (h : (startOpt.bind fun s0 => (runFn s0).map fun sEnd => proj s0 sEnd) = some expected) :
    ∃ s0 sEnd, startOpt = some s0 ∧ runFn s0 = some sEnd ∧ proj s0 sEnd = expected := by
  cases hs0 : startOpt with
  | none => simp [hs0] at h
  | some s0 =>
    simp only [hs0, Option.bind_some] at h
    cases hrun : runFn s0 with
    | none => simp [hrun] at h
    | some sEnd =>
      simp only [hrun, Option.map_some, Option.some.injEq] at h
      exact ⟨s0, sEnd, rfl, hrun, h⟩

/-! ### Part 1: `anchoredDrag(targetValue, dragPriority, block)` (`anchoredDrag_1_prog`) -/

/-- Starts `AnchoredDraggable2DState.anchoredDrag(targetValue, ...)` from `label = 0` via the
real lifted `AnchoredDraggable2DState_anchoredDrag_1_prog` + `AnchoredDraggable2DState_anchoredDrag_1_handlers`.
When `dragMutex.mutate` suspends inside `$anchoredDrag$4.invokeSuspend`, returns the cooperative
`SchedulerState` with parent UI job `0` and suspended drag child `1` referencing the newly
allocated `$anchoredDrag$3` continuation at heap address `7`. -/
private def dragCoroStartTarget? (curVal targetVal closestVal : String)
    (withinThreshold confirm : Bool) :
    Option (Jvm.Coroutines.SchedulerState DragCoroExt DragCoroHeap) :=
  let st0 := dragCoroInitState
    [(0, .heapRef 0), (1, .str targetVal), (2, .ext (.mutatePriority "Default")),
     (3, .ext (.fn4 "block")), (4, .ext .continuation)]
    (dragCoroMkHeap closestVal withinThreshold confirm)
    (dragCoroMkStateHeap (curVal := .str curVal) (offBits := 0) (dragTargetVal := .null))
  match Jvm.runJvmResWithHandlersFast dragCoroBaseHooks
      AnchoredDraggable2DState_anchoredDrag_1_handlers
      (Jvm.Coroutines.coroThrowOnFailureHook dragCoroExtractFailure?)
      180 AnchoredDraggable2DState_anchoredDrag_1_prog 0
      AnchoredDraggable2DState_anchoredDrag_1_prog st0 with
  | some (.returned (.ext .coroutineSuspended), endSt) =>
    some {
      tasks := [
        { id := 1
          parent? := some 0
          contRef := 7
          programKey := "anchoredDragTarget"
          status := .suspended },
        { id := 0
          parent? := none
          contRef := 99
          programKey := "parentUiJob"
          status := .suspended }
      ]
      jvmHeap := endSt.jvmHeap
      heap := endSt.heap
      suspendedSentinel := .ext .coroutineSuspended
      cancelExVal := .ext .cancelEx
    }
  | _ => none

private def dragCoroNormalSchedule : List (Jvm.Coroutines.ScheduleAction DragCoroExt) := [
  .deliverResume 1 (.ok (.ext .unitObj)),
  .stepTask 1,
]

private def dragCoroCancelAtMutateSchedule : List (Jvm.Coroutines.ScheduleAction DragCoroExt) := [
  .deliverResume 1 (.failure (.ext .cancelEx)),
  .stepTask 1,
]

private def dragCoroCancelTreeSchedule : List (Jvm.Coroutines.ScheduleAction DragCoroExt) := [
  .cancelTree 0,
  .stepTask 1,
]

/-- Initial entry of `anchoredDrag(targetValue, ...)` executes `$anchoredDrag$4.invokeSuspend`
inside `dragMutex.mutate`, setting `dragTarget = some targetVal`, suspending at `label = 1` on
continuation `heapRef 7`, and preserving `currentValue = curVal` prior to `finally`. -/
theorem anchoredDragTarget_initialSuspend_setsDragTarget
    (curVal targetVal closestVal : String) (withinThreshold confirm : Bool) :
    ∃ s0,
      dragCoroStartTarget? curVal targetVal closestVal withinThreshold confirm = some s0 ∧
      dragCoroReadDragTarget? s0.jvmHeap = some (.str targetVal) ∧
      dragCoroReadCurrentValue? s0.jvmHeap = some (.str curVal) ∧
      s0.jvmHeap.readField? (.heapRef 7) "label" = some (.i32 1) ∧
      s0.heap.mutateCalls = 1 ∧
      s0.heap.restartableCalls = 1 := by
  let proj := fun s0 : Jvm.Coroutines.SchedulerState DragCoroExt DragCoroHeap =>
    (dragCoroReadDragTarget? s0.jvmHeap,
     dragCoroReadCurrentValue? s0.jvmHeap,
     s0.jvmHeap.readField? (.heapRef 7) "label",
     s0.heap.mutateCalls,
     s0.heap.restartableCalls)
  have h : ∃ s0,
      dragCoroStartTarget? curVal targetVal closestVal withinThreshold confirm = some s0 ∧
      proj s0 = (some (.str targetVal), some (.str curVal), some (.i32 1), 1, 1) := by
    cases withinThreshold <;> cases confirm <;>
      exact dragCoro_exists_of_map _ proj _ (by jvm_rfl)
  rcases h with ⟨s0, hs0, hp⟩
  rcases Prod.mk.inj hp with ⟨hdt, hp1⟩
  rcases Prod.mk.inj hp1 with ⟨hcur, hp2⟩
  rcases Prod.mk.inj hp2 with ⟨hlbl, hp3⟩
  rcases Prod.mk.inj hp3 with ⟨hmut, hrest⟩
  exact ⟨s0, hs0, hdt, hcur, hlbl, hmut, hrest⟩

/-- Part 1(a): Normal completion across `dragMutex.mutate` suspension (`.ok .unitObj`) executes
the real lifted `AnchoredDraggable2DState_anchoredDrag_3_invokeSuspend_prog` ->
`AnchoredDraggable2DState_anchoredDrag_1_prog` `finally` block, restoring `dragTarget = null`,
settling `currentValue` to `closestVal` iff within `0.5f` and confirmed, and completing normally. -/
theorem anchoredDragTarget_normalCompletion_runsFinally
    (curVal targetVal closestVal : String) (withinThreshold confirm : Bool) :
    let expCur : String := if withinThreshold && confirm then closestVal else curVal
    ∃ s0 sEnd,
      dragCoroStartTarget? curVal targetVal closestVal withinThreshold confirm = some s0 ∧
      Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroNormalSchedule s0 = some sEnd ∧
      dragCoroReadDragTarget? sEnd.jvmHeap = some .null ∧
      dragCoroReadCurrentValue? sEnd.jvmHeap = some (.str expCur) ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.completed (.ext .unitObj)) := by
  dsimp only
  let proj := fun (_ : Jvm.Coroutines.SchedulerState DragCoroExt DragCoroHeap)
      (sEnd : Jvm.Coroutines.SchedulerState DragCoroExt DragCoroHeap) =>
    (dragCoroReadDragTarget? sEnd.jvmHeap,
     dragCoroReadCurrentValue? sEnd.jvmHeap,
     (sEnd.findTask? 1).map (fun t => t.status))
  cases withinThreshold <;> cases confirm
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartTarget? curVal targetVal closestVal false false)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroNormalSchedule) proj
        (some .null, some (.str curVal), some (.completed (.ext .unitObj))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hdt, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hcur, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hdt, hcur, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartTarget? curVal targetVal closestVal false true)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroNormalSchedule) proj
        (some .null, some (.str curVal), some (.completed (.ext .unitObj))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hdt, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hcur, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hdt, hcur, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartTarget? curVal targetVal closestVal true false)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroNormalSchedule) proj
        (some .null, some (.str curVal), some (.completed (.ext .unitObj))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hdt, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hcur, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hdt, hcur, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartTarget? curVal targetVal closestVal true true)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroNormalSchedule) proj
        (some .null, some (.str closestVal), some (.completed (.ext .unitObj))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hdt, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hcur, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hdt, hcur, hst⟩

/-- Part 1(b): Cancellation injected at `dragMutex.mutate` resumption (`.failure cancelEx`)
throws inside `ResultKt.throwOnFailure` (PC 86), unwinds through the real lifted
`AnchoredDraggable2DState_anchoredDrag_1_handlers` `finally` handler (`[84, 89) -> 122`),
restores `dragTarget = null`, settles `currentValue`, and exits `.failed (.ext .cancelEx)`. -/
theorem anchoredDragTarget_cancelAtMutate_unwindsFinally
    (curVal targetVal closestVal : String) (withinThreshold confirm : Bool) :
    let expCur : String := if withinThreshold && confirm then closestVal else curVal
    ∃ s0 sEnd,
      dragCoroStartTarget? curVal targetVal closestVal withinThreshold confirm = some s0 ∧
      Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelAtMutateSchedule s0 = some sEnd ∧
      dragCoroReadDragTarget? sEnd.jvmHeap = some .null ∧
      dragCoroReadCurrentValue? sEnd.jvmHeap = some (.str expCur) ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) := by
  dsimp only
  let proj := fun (_ : Jvm.Coroutines.SchedulerState DragCoroExt DragCoroHeap)
      (sEnd : Jvm.Coroutines.SchedulerState DragCoroExt DragCoroHeap) =>
    (dragCoroReadDragTarget? sEnd.jvmHeap,
     dragCoroReadCurrentValue? sEnd.jvmHeap,
     (sEnd.findTask? 1).map (fun t => t.status))
  cases withinThreshold <;> cases confirm
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartTarget? curVal targetVal closestVal false false)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelAtMutateSchedule) proj
        (some .null, some (.str curVal), some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hdt, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hcur, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hdt, hcur, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartTarget? curVal targetVal closestVal false true)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelAtMutateSchedule) proj
        (some .null, some (.str curVal), some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hdt, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hcur, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hdt, hcur, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartTarget? curVal targetVal closestVal true false)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelAtMutateSchedule) proj
        (some .null, some (.str curVal), some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hdt, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hcur, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hdt, hcur, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartTarget? curVal targetVal closestVal true true)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelAtMutateSchedule) proj
        (some .null, some (.str closestVal), some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hdt, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hcur, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hdt, hcur, hst⟩

/-- Part 1(c): Structured concurrency `ScheduleAction.cancelTree 0` on parent UI job `0` wakes
suspended drag child `1` (while `dragTarget = some targetVal`), marks `cancelRequested = true`,
and its next `.stepTask 1` unwinds through the lifted `finally` block restoring `dragTarget = null`,
settling `currentValue`, and terminating `.failed (.ext .cancelEx)`. -/
theorem anchoredDragTarget_cancelTree_wakesAndRestoresDragTarget
    (curVal targetVal closestVal : String) (withinThreshold confirm : Bool) :
    let expCur : String := if withinThreshold && confirm then closestVal else curVal
    ∃ s0 sEnd,
      dragCoroStartTarget? curVal targetVal closestVal withinThreshold confirm = some s0 ∧
      dragCoroReadDragTarget? s0.jvmHeap = some (.str targetVal) ∧
      Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelTreeSchedule s0 = some sEnd ∧
      dragCoroReadDragTarget? sEnd.jvmHeap = some .null ∧
      dragCoroReadCurrentValue? sEnd.jvmHeap = some (.str expCur) ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) := by
  dsimp only
  let proj := fun (s0 sEnd : Jvm.Coroutines.SchedulerState DragCoroExt DragCoroHeap) =>
    (dragCoroReadDragTarget? s0.jvmHeap,
     dragCoroReadDragTarget? sEnd.jvmHeap,
     dragCoroReadCurrentValue? sEnd.jvmHeap,
     (sEnd.findTask? 1).map (fun t => t.cancelRequested),
     (sEnd.findTask? 1).map (fun t => t.status))
  cases withinThreshold <;> cases confirm
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartTarget? curVal targetVal closestVal false false)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelTreeSchedule) proj
        (some (.str targetVal), some .null, some (.str curVal), some true, some (.failed (.ext .cancelEx)))
        (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hdt0, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hdt, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨hcur, hp3⟩; rcases Prod.mk.inj hp3 with ⟨hcan, hst⟩
    exact ⟨s0, sEnd, hs0, hdt0, hrun, hdt, hcur, hcan, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartTarget? curVal targetVal closestVal false true)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelTreeSchedule) proj
        (some (.str targetVal), some .null, some (.str curVal), some true, some (.failed (.ext .cancelEx)))
        (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hdt0, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hdt, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨hcur, hp3⟩; rcases Prod.mk.inj hp3 with ⟨hcan, hst⟩
    exact ⟨s0, sEnd, hs0, hdt0, hrun, hdt, hcur, hcan, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartTarget? curVal targetVal closestVal true false)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelTreeSchedule) proj
        (some (.str targetVal), some .null, some (.str curVal), some true, some (.failed (.ext .cancelEx)))
        (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hdt0, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hdt, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨hcur, hp3⟩; rcases Prod.mk.inj hp3 with ⟨hcan, hst⟩
    exact ⟨s0, sEnd, hs0, hdt0, hrun, hdt, hcur, hcan, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartTarget? curVal targetVal closestVal true true)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelTreeSchedule) proj
        (some (.str targetVal), some .null, some (.str closestVal), some true, some (.failed (.ext .cancelEx)))
        (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hdt0, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hdt, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨hcur, hp3⟩; rcases Prod.mk.inj hp3 with ⟨hcan, hst⟩
    exact ⟨s0, sEnd, hs0, hdt0, hrun, hdt, hcur, hcan, hst⟩

/-- Part 1(d): Universal cleanup invariant over `cancelled : Bool`: whether `anchoredDrag(targetValue, ...)`
completes normally (`cancelled = false`) or is cancelled at `dragMutex.mutate` (`cancelled = true`),
`dragTarget = null` ALWAYS holds on exit and `currentValue` is identically settled. -/
theorem anchoredDragTarget_alwaysRestoresDragTarget
    (curVal targetVal closestVal : String) (withinThreshold confirm cancelled : Bool) :
    let sched := if cancelled then dragCoroCancelAtMutateSchedule else dragCoroNormalSchedule
    let expCur : String := if withinThreshold && confirm then closestVal else curVal
    let expStatus : Jvm.Coroutines.CoroutineStatus DragCoroExt :=
      if cancelled then .failed (.ext .cancelEx) else .completed (.ext .unitObj)
    ∃ s0 sEnd,
      dragCoroStartTarget? curVal targetVal closestVal withinThreshold confirm = some s0 ∧
      Jvm.Coroutines.runSchedule dragCoroSchedCfg sched s0 = some sEnd ∧
      dragCoroReadDragTarget? sEnd.jvmHeap = some .null ∧
      dragCoroReadCurrentValue? sEnd.jvmHeap = some (.str expCur) ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some expStatus := by
  cases cancelled with
  | false =>
    exact anchoredDragTarget_normalCompletion_runsFinally curVal targetVal closestVal withinThreshold confirm
  | true =>
    exact anchoredDragTarget_cancelAtMutate_unwindsFinally curVal targetVal closestVal withinThreshold confirm

/-! ### Part 2: `anchoredDrag(dragPriority, block)` without `targetValue` (`anchoredDrag_prog`) -/

/-- Starts `AnchoredDraggable2DState.anchoredDrag(dragPriority, block)` from `label = 0` via the
real lifted `AnchoredDraggable2DState_anchoredDrag_prog` + `AnchoredDraggable2DState_anchoredDrag_handlers`.
When `dragMutex.mutate` suspends inside `$anchoredDrag$2.invokeSuspend`, returns the cooperative
`SchedulerState` with parent UI job `0` and suspended drag child `1` referencing the newly
allocated `$anchoredDrag$1` continuation at heap address `7`. -/
private def dragCoroStartNoTarget? (curVal closestVal : String)
    (withinThreshold confirm : Bool) :
    Option (Jvm.Coroutines.SchedulerState DragCoroExt DragCoroHeap) :=
  let st0 := dragCoroInitState
    [(0, .heapRef 0), (1, .ext (.mutatePriority "Default")),
     (2, .ext (.fn3 "block")), (3, .ext .continuation)]
    (dragCoroMkHeap closestVal withinThreshold confirm)
    (dragCoroMkStateHeap (curVal := .str curVal) (offBits := 0) (dragTargetVal := .null))
  match Jvm.runJvmResWithHandlersFast dragCoroBaseHooks
      AnchoredDraggable2DState_anchoredDrag_handlers
      (Jvm.Coroutines.coroThrowOnFailureHook dragCoroExtractFailure?)
      160 AnchoredDraggable2DState_anchoredDrag_prog 0
      AnchoredDraggable2DState_anchoredDrag_prog st0 with
  | some (.returned (.ext .coroutineSuspended), endSt) =>
    some {
      tasks := [
        { id := 1
          parent? := some 0
          contRef := 7
          programKey := "anchoredDragNoTarget"
          status := .suspended },
        { id := 0
          parent? := none
          contRef := 99
          programKey := "parentUiJob"
          status := .suspended }
      ]
      jvmHeap := endSt.jvmHeap
      heap := endSt.heap
      suspendedSentinel := .ext .coroutineSuspended
      cancelExVal := .ext .cancelEx
    }
  | _ => none

/-- Initial entry of `anchoredDrag(dragPriority, block)` executes `$anchoredDrag$2.invokeSuspend`
inside `dragMutex.mutate`, suspends at `label = 1` on continuation `heapRef 7`, and leaves
`currentValue = curVal` prior to `finally`. -/
theorem anchoredDragNoTarget_initialSuspend
    (curVal closestVal : String) (withinThreshold confirm : Bool) :
    ∃ s0,
      dragCoroStartNoTarget? curVal closestVal withinThreshold confirm = some s0 ∧
      dragCoroReadCurrentValue? s0.jvmHeap = some (.str curVal) ∧
      s0.jvmHeap.readField? (.heapRef 7) "label" = some (.i32 1) ∧
      s0.heap.mutateCalls = 1 ∧
      s0.heap.restartableCalls = 1 := by
  let proj := fun s0 : Jvm.Coroutines.SchedulerState DragCoroExt DragCoroHeap =>
    (dragCoroReadCurrentValue? s0.jvmHeap,
     s0.jvmHeap.readField? (.heapRef 7) "label",
     s0.heap.mutateCalls,
     s0.heap.restartableCalls)
  have h : ∃ s0,
      dragCoroStartNoTarget? curVal closestVal withinThreshold confirm = some s0 ∧
      proj s0 = (some (.str curVal), some (.i32 1), 1, 1) := by
    cases withinThreshold <;> cases confirm <;>
      exact dragCoro_exists_of_map _ proj _ (by jvm_rfl)
  rcases h with ⟨s0, hs0, hp⟩
  rcases Prod.mk.inj hp with ⟨hcur, hp1⟩
  rcases Prod.mk.inj hp1 with ⟨hlbl, hp2⟩
  rcases Prod.mk.inj hp2 with ⟨hmut, hrest⟩
  exact ⟨s0, hs0, hcur, hlbl, hmut, hrest⟩

/-- Part 2(a): Normal completion across `dragMutex.mutate` suspension (`.ok .unitObj`) executes
the real lifted `AnchoredDraggable2DState_anchoredDrag_1_invokeSuspend_prog` ->
`AnchoredDraggable2DState_anchoredDrag_prog` `finally` closest-anchor settlement block. -/
theorem anchoredDragNoTarget_normalCompletion_settlesClosestAnchor
    (curVal closestVal : String) (withinThreshold confirm : Bool) :
    let expCur : String := if withinThreshold && confirm then closestVal else curVal
    ∃ s0 sEnd,
      dragCoroStartNoTarget? curVal closestVal withinThreshold confirm = some s0 ∧
      Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroNormalSchedule s0 = some sEnd ∧
      dragCoroReadCurrentValue? sEnd.jvmHeap = some (.str expCur) ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.completed (.ext .unitObj)) := by
  dsimp only
  let proj := fun (_ : Jvm.Coroutines.SchedulerState DragCoroExt DragCoroHeap)
      (sEnd : Jvm.Coroutines.SchedulerState DragCoroExt DragCoroHeap) =>
    (dragCoroReadCurrentValue? sEnd.jvmHeap,
     (sEnd.findTask? 1).map (fun t => t.status))
  cases withinThreshold <;> cases confirm
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartNoTarget? curVal closestVal false false)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroNormalSchedule) proj
        (some (.str curVal), some (.completed (.ext .unitObj))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hcur, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hcur, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartNoTarget? curVal closestVal false true)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroNormalSchedule) proj
        (some (.str curVal), some (.completed (.ext .unitObj))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hcur, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hcur, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartNoTarget? curVal closestVal true false)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroNormalSchedule) proj
        (some (.str curVal), some (.completed (.ext .unitObj))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hcur, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hcur, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartNoTarget? curVal closestVal true true)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroNormalSchedule) proj
        (some (.str closestVal), some (.completed (.ext .unitObj))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hcur, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hcur, hst⟩

/-- Part 2(b): Cancellation injected at `dragMutex.mutate` resumption (`.failure cancelEx`)
throws inside `ResultKt.throwOnFailure` (PC 73), unwinds through the real lifted
`AnchoredDraggable2DState_anchoredDrag_handlers` `finally` handler (`[71, 76) -> 106`),
runs closest-anchor settlement, and exits `.failed (.ext .cancelEx)`. -/
theorem anchoredDragNoTarget_cancelAtMutate_unwindsFinallyAndSettles
    (curVal closestVal : String) (withinThreshold confirm : Bool) :
    let expCur : String := if withinThreshold && confirm then closestVal else curVal
    ∃ s0 sEnd,
      dragCoroStartNoTarget? curVal closestVal withinThreshold confirm = some s0 ∧
      Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelAtMutateSchedule s0 = some sEnd ∧
      dragCoroReadCurrentValue? sEnd.jvmHeap = some (.str expCur) ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) := by
  dsimp only
  let proj := fun (_ : Jvm.Coroutines.SchedulerState DragCoroExt DragCoroHeap)
      (sEnd : Jvm.Coroutines.SchedulerState DragCoroExt DragCoroHeap) =>
    (dragCoroReadCurrentValue? sEnd.jvmHeap,
     (sEnd.findTask? 1).map (fun t => t.status))
  cases withinThreshold <;> cases confirm
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartNoTarget? curVal closestVal false false)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelAtMutateSchedule) proj
        (some (.str curVal), some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hcur, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hcur, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartNoTarget? curVal closestVal false true)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelAtMutateSchedule) proj
        (some (.str curVal), some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hcur, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hcur, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartNoTarget? curVal closestVal true false)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelAtMutateSchedule) proj
        (some (.str curVal), some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hcur, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hcur, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartNoTarget? curVal closestVal true true)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelAtMutateSchedule) proj
        (some (.str closestVal), some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hcur, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hcur, hst⟩

/-- Part 2(c): Structured `ScheduleAction.cancelTree 0` on parent UI job `0` wakes suspended
drag child `1` (overload without `targetValue`), runs its lifted `finally` closest-anchor
settlement block, and exits `.failed (.ext .cancelEx)` with `cancelRequested = true`. -/
theorem anchoredDragNoTarget_cancelTree_unwindsFinallyAndSettles
    (curVal closestVal : String) (withinThreshold confirm : Bool) :
    let expCur : String := if withinThreshold && confirm then closestVal else curVal
    ∃ s0 sEnd,
      dragCoroStartNoTarget? curVal closestVal withinThreshold confirm = some s0 ∧
      Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelTreeSchedule s0 = some sEnd ∧
      dragCoroReadCurrentValue? sEnd.jvmHeap = some (.str expCur) ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) := by
  dsimp only
  let proj := fun (_ : Jvm.Coroutines.SchedulerState DragCoroExt DragCoroHeap)
      (sEnd : Jvm.Coroutines.SchedulerState DragCoroExt DragCoroHeap) =>
    (dragCoroReadCurrentValue? sEnd.jvmHeap,
     (sEnd.findTask? 1).map (fun t => t.cancelRequested),
     (sEnd.findTask? 1).map (fun t => t.status))
  cases withinThreshold <;> cases confirm
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartNoTarget? curVal closestVal false false)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelTreeSchedule) proj
        (some (.str curVal), some true, some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hcur, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hcan, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hcur, hcan, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartNoTarget? curVal closestVal false true)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelTreeSchedule) proj
        (some (.str curVal), some true, some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hcur, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hcan, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hcur, hcan, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartNoTarget? curVal closestVal true false)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelTreeSchedule) proj
        (some (.str curVal), some true, some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hcur, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hcan, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hcur, hcan, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragCoro_exists_start_and_run (dragCoroStartNoTarget? curVal closestVal true true)
        (Jvm.Coroutines.runSchedule dragCoroSchedCfg dragCoroCancelTreeSchedule) proj
        (some (.str closestVal), some true, some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hcur, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hcan, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hcur, hcan, hst⟩

/-- Part 2(d): Universal closest-anchor settlement theorem over `cancelled : Bool` for the
overload without `targetValue`: whether completed or cancelled at `dragMutex.mutate`, the lifted
`finally` block ALWAYS settles `currentValue` to `closestVal` iff within `0.5f` and confirmed. -/
theorem anchoredDragNoTarget_alwaysSettlesClosestAnchor
    (curVal closestVal : String) (withinThreshold confirm cancelled : Bool) :
    let sched := if cancelled then dragCoroCancelAtMutateSchedule else dragCoroNormalSchedule
    let expCur : String := if withinThreshold && confirm then closestVal else curVal
    let expStatus : Jvm.Coroutines.CoroutineStatus DragCoroExt :=
      if cancelled then .failed (.ext .cancelEx) else .completed (.ext .unitObj)
    ∃ s0 sEnd,
      dragCoroStartNoTarget? curVal closestVal withinThreshold confirm = some s0 ∧
      Jvm.Coroutines.runSchedule dragCoroSchedCfg sched s0 = some sEnd ∧
      dragCoroReadCurrentValue? sEnd.jvmHeap = some (.str expCur) ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some expStatus := by
  cases cancelled with
  | false =>
    exact anchoredDragNoTarget_normalCompletion_settlesClosestAnchor curVal closestVal withinThreshold confirm
  | true =>
    exact anchoredDragNoTarget_cancelAtMutate_unwindsFinallyAndSettles curVal closestVal withinThreshold confirm

end UiCommon.KotlinJvmVerification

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
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiCommon.KotlinJvmVerification

open UiCommon.KotlinJvmBytecode

set_option maxRecDepth 8000

/-! ### Self-Contained Semantics & Hooks for `AnchoredDraggable2DState$anchoredDrag$2$2` and `$4$2` (10 programs) -/

private abbrev ad2lClsDrag22 : String :=
  "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2$2"
private abbrev ad2lClsDrag42 : String :=
  "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4$2"

/-- Minimal domain extension for `AnchoredDraggable2DState` drag coroutine lambdas. -/
private inductive Ad2lExt where
  | unitObj
  | coroutineSuspended
  | state (id : Nat)
  | dragScope (id : Nat)
  | anchors (id : Nat)
  | target (id : Nat)
  | pair (anchorsId : Nat) (targetId : Nat)
  | blockFn3 (id : Nat)
  | blockFn4 (id : Nat)
  | continuation (id : Nat)
  deriving Inhabited

private abbrev Ad2lVal := Jvm.JvmVal Ad2lExt

/-- Domain heap tracking coroutine suspension and invoked drag block arguments. -/
private structure Ad2lHeap where
  blockSuspends : Bool := false
  fn3Calls : List (Nat × Nat × Nat) := []
  fn4Calls : List (Nat × Nat × Nat × Nat) := []
  deriving Inhabited

private abbrev Ad2lState := Jvm.JvmState Ad2lExt Ad2lHeap

private def ad2lInitState (slots : List (Nat × Ad2lVal))
    (hp : Ad2lHeap := {}) (jh : Jvm.JvmHeap Ad2lExt := {}) : Ad2lState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def ad2lIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4$2",
      "kotlin/coroutines/Continuation" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def ad2lBeqExt : Ad2lExt → Ad2lExt → Bool
  | .unitObj, .unitObj => true
  | .coroutineSuspended, .coroutineSuspended => true
  | _, _ => false

private def ad2lBeqRefExt : Ad2lExt → Ad2lExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ | _, .coroutineSuspended => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def ad2lCheckCast (cls : String) (v : Ad2lVal) : Option Ad2lVal :=
  match cls, v with
  | "com/alexvanyo/composelife/ui/util/DraggableAnchors2D", .ext (.anchors _) => some v
  | "kotlin/Pair", .ext (.pair _ _) => some v
  | "kotlin/coroutines/Continuation", .ext (.continuation _) => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def ad2lMkHooks
    (runInvokeSpecial : Ad2lState → String → String → String →
      Option (Option Ad2lState ⊕ Option Ad2lVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : Ad2lState → String → String → String →
      Option (Option Ad2lState ⊕ Option Ad2lVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks Ad2lExt Ad2lHeap where
  beqExt := ad2lBeqExt
  beqRefExt := ad2lBeqRefExt
  extDisjointFromHeap := fun
    | .coroutineSuspended => true
    | _ => false
  isSubtypeOf := ad2lIsSubtypeOf
  checkCast := ad2lCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls, method, desc, st.stack with
      | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>",
          "(ILkotlin/coroutines/Continuation;)V",
          cont :: .i32 arity :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.writeField addr "label" (.i32 0)
        let jh2 := jh1.writeField addr "arity" (.i32 arity)
        let jh3 := jh2.writeField addr "completion" cont
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh3 })
      | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
          .str msg :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.setFast addr (.instance cls [("message", .str msg)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
    | some r => r
    | none =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState",
          "access$getAnchoredDragScope$p",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;)Lcom/alexvanyo/composelife/ui/util/AnchoredDrag2DScope;",
          .ext (.state sid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.dragScope sid) :: rest })
      | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls, method, desc, st.stack with
      | "kotlin/Pair", "component1", "()Ljava/lang/Object;",
          .ext (.pair aid _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.anchors aid) :: rest })
      | "kotlin/Pair", "component2", "()Ljava/lang/Object;",
          .ext (.pair _ tid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.target tid) :: rest })
      | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/jvm/functions/Function3", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        _cont :: .ext (.anchors aid) :: .ext (.dragScope sid) :: .ext (.blockFn3 bid) :: rest =>
      let hp' := { st.heap with fn3Calls := st.heap.fn3Calls ++ [(bid, sid, aid)] }
      let ret := if st.heap.blockSuspends then .ext .coroutineSuspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | "kotlin/jvm/functions/Function4", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        _cont :: .ext (.target tid) :: .ext (.anchors aid) :: .ext (.dragScope sid) ::
          .ext (.blockFn4 bid) :: rest =>
      let hp' := { st.heap with fn4Calls := st.heap.fn4Calls ++ [(bid, sid, aid, tid)] }
      let ret := if st.heap.blockSuspends then .ext .coroutineSuspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | _, _, _, _ => .inr none

private def ad2lBaseHooks : Jvm.JvmHooks Ad2lExt Ad2lHeap := ad2lMkHooks

private def ad2lHooks1 : Jvm.JvmHooks Ad2lExt Ad2lHeap :=
  ad2lMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2$2",
          "<init>",
          "(Lkotlin/jvm/functions/Function3;Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Lkotlin/coroutines/Continuation;)V",
          cont :: stateV :: blockV :: recv :: rest =>
        let subSt := ad2lInitState [(0, recv), (1, blockV), (2, stateV), (3, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ad2lBaseHooks 20 AnchoredDraggable2DState_anchoredDrag_2_2_init_prog 0
            AnchoredDraggable2DState_anchoredDrag_2_2_init_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4$2",
          "<init>",
          "(Lkotlin/jvm/functions/Function4;Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Lkotlin/coroutines/Continuation;)V",
          cont :: stateV :: blockV :: recv :: rest =>
        let subSt := ad2lInitState [(0, recv), (1, blockV), (2, stateV), (3, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ad2lBaseHooks 20 AnchoredDraggable2DState_anchoredDrag_4_2_init_prog 0
            AnchoredDraggable2DState_anchoredDrag_4_2_init_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _, _ => none)

private def ad2lHooks2 : Jvm.JvmHooks Ad2lExt Ad2lHeap :=
  ad2lMkHooks
    (runInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2$2",
          "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          cont :: obj :: recv :: rest =>
        let subSt := ad2lInitState [(0, recv), (1, obj), (2, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ad2lHooks1 25 AnchoredDraggable2DState_anchoredDrag_2_2_create_prog 0
            AnchoredDraggable2DState_anchoredDrag_2_2_create_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2$2",
          "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;",
          res :: recv :: rest =>
        let subSt := ad2lInitState [(0, recv), (1, res)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ad2lBaseHooks 50 AnchoredDraggable2DState_anchoredDrag_2_2_invokeSuspend_prog 0
            AnchoredDraggable2DState_anchoredDrag_2_2_invokeSuspend_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4$2",
          "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          cont :: obj :: recv :: rest =>
        let subSt := ad2lInitState [(0, recv), (1, obj), (2, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ad2lHooks1 25 AnchoredDraggable2DState_anchoredDrag_4_2_create_prog 0
            AnchoredDraggable2DState_anchoredDrag_4_2_create_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4$2",
          "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;",
          res :: recv :: rest =>
        let subSt := ad2lInitState [(0, recv), (1, res)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ad2lBaseHooks 70 AnchoredDraggable2DState_anchoredDrag_4_2_invokeSuspend_prog 0
            AnchoredDraggable2DState_anchoredDrag_4_2_invokeSuspend_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _, _ => none)

private def ad2lHooks3 : Jvm.JvmHooks Ad2lExt Ad2lHeap :=
  ad2lMkHooks
    (runInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2$2",
          "invoke", "(Lcom/alexvanyo/composelife/ui/util/DraggableAnchors2D;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: anchorsV :: recv :: rest =>
        let subSt := ad2lInitState [(0, recv), (1, anchorsV), (2, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ad2lHooks2 25 AnchoredDraggable2DState_anchoredDrag_2_2_invoke_prog 0
            AnchoredDraggable2DState_anchoredDrag_2_2_invoke_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4$2",
          "invoke", "(Lkotlin/Pair;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: pairV :: recv :: rest =>
        let subSt := ad2lInitState [(0, recv), (1, pairV), (2, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ad2lHooks2 25 AnchoredDraggable2DState_anchoredDrag_4_2_invoke_prog 0
            AnchoredDraggable2DState_anchoredDrag_4_2_invoke_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _, _ => none)

/-! ### Group 1: `AnchoredDraggable2DState$anchoredDrag$2$2` (5 programs) -/

theorem anchoredDrag_2_2_init_equiv (bid sid cid : Nat) (hp : Ad2lHeap) :
    let jh0 : Jvm.JvmHeap Ad2lExt := { objects := #[.instance ad2lClsDrag22 []] }
    ∃ endSt,
      Jvm.runJvmRes ad2lBaseHooks 20 AnchoredDraggable2DState_anchoredDrag_2_2_init_prog
        (ad2lInitState
          [(0, .heapRef 0), (1, .ext (.blockFn3 bid)), (2, .ext (.state sid)), (3, .ext (.continuation cid))]
          hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$block" = some (.ext (.blockFn3 bid)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.ext (.state sid)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) := by
  jvm_prove

theorem anchoredDrag_2_2_invokeSuspend_label0_equiv
    (bid sid aid : Nat) (suspends : Bool) (hp : Ad2lHeap) :
    let jh0 : Jvm.JvmHeap Ad2lExt :=
      { objects := #[.instance ad2lClsDrag22
          [("$block", .ext (.blockFn3 bid)),
           ("this$0", .ext (.state sid)),
           ("L$0", .ext (.anchors aid)),
           ("label", .i32 0)]] }
    let hp0 : Ad2lHeap := { hp with blockSuspends := suspends }
    ∃ endSt,
      Jvm.runJvmRes ad2lBaseHooks 50 AnchoredDraggable2DState_anchoredDrag_2_2_invokeSuspend_prog
        (ad2lInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jh0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$0" = some .null ∧
      endSt.heap.fn3Calls = hp.fn3Calls ++ [(bid, sid, aid)] := by
  cases suspends <;> jvm_prove

theorem anchoredDrag_2_2_invokeSuspend_label1_equiv
    (bid sid : Nat) (hp : Ad2lHeap) :
    let jh0 : Jvm.JvmHeap Ad2lExt :=
      { objects := #[.instance ad2lClsDrag22
          [("$block", .ext (.blockFn3 bid)),
           ("this$0", .ext (.state sid)),
           ("L$0", .null),
           ("label", .i32 1)]] }
    ∃ endSt,
      Jvm.runJvmRes ad2lBaseHooks 30 AnchoredDraggable2DState_anchoredDrag_2_2_invokeSuspend_prog
        (ad2lInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.fn3Calls = hp.fn3Calls := by
  jvm_prove

theorem anchoredDrag_2_2_create_equiv (bid sid aid cid : Nat) (hp : Ad2lHeap) :
    let jh0 : Jvm.JvmHeap Ad2lExt :=
      { objects := #[.instance ad2lClsDrag22
          [("$block", .ext (.blockFn3 bid)),
           ("this$0", .ext (.state sid)),
           ("label", .i32 0)]] }
    ∃ endSt,
      Jvm.runJvmRes ad2lHooks1 25 AnchoredDraggable2DState_anchoredDrag_2_2_create_prog
        (ad2lInitState [(0, .heapRef 0), (1, .ext (.anchors aid)), (2, .ext (.continuation cid))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$block" = some (.ext (.blockFn3 bid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "this$0" = some (.ext (.state sid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "L$0" = some (.ext (.anchors aid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 0) := by
  jvm_prove

theorem anchoredDrag_2_2_invoke_equiv
    (bid sid aid cid : Nat) (suspends : Bool) (hp : Ad2lHeap) :
    let jh0 : Jvm.JvmHeap Ad2lExt :=
      { objects := #[.instance ad2lClsDrag22
          [("$block", .ext (.blockFn3 bid)),
           ("this$0", .ext (.state sid)),
           ("label", .i32 0)]] }
    let hp0 : Ad2lHeap := { hp with blockSuspends := suspends }
    ∃ endSt,
      Jvm.runJvmRes ad2lHooks2 25 AnchoredDraggable2DState_anchoredDrag_2_2_invoke_prog
        (ad2lInitState [(0, .heapRef 0), (1, .ext (.anchors aid)), (2, .ext (.continuation cid))] hp0 jh0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.heap.fn3Calls = hp.fn3Calls ++ [(bid, sid, aid)] := by
  cases suspends <;> jvm_prove

theorem anchoredDrag_2_2_invoke_1_equiv
    (bid sid aid cid : Nat) (suspends : Bool) (hp : Ad2lHeap) :
    let jh0 : Jvm.JvmHeap Ad2lExt :=
      { objects := #[.instance ad2lClsDrag22
          [("$block", .ext (.blockFn3 bid)),
           ("this$0", .ext (.state sid)),
           ("label", .i32 0)]] }
    let hp0 : Ad2lHeap := { hp with blockSuspends := suspends }
    ∃ endSt,
      Jvm.runJvmRes ad2lHooks3 25 AnchoredDraggable2DState_anchoredDrag_2_2_invoke_1_prog
        (ad2lInitState [(0, .heapRef 0), (1, .ext (.anchors aid)), (2, .ext (.continuation cid))] hp0 jh0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.heap.fn3Calls = hp.fn3Calls ++ [(bid, sid, aid)] := by
  cases suspends <;> jvm_prove

/-! ### Group 2: `AnchoredDraggable2DState$anchoredDrag$4$2` (5 programs) -/

theorem anchoredDrag_4_2_init_equiv (bid sid cid : Nat) (hp : Ad2lHeap) :
    let jh0 : Jvm.JvmHeap Ad2lExt := { objects := #[.instance ad2lClsDrag42 []] }
    ∃ endSt,
      Jvm.runJvmRes ad2lBaseHooks 20 AnchoredDraggable2DState_anchoredDrag_4_2_init_prog
        (ad2lInitState
          [(0, .heapRef 0), (1, .ext (.blockFn4 bid)), (2, .ext (.state sid)), (3, .ext (.continuation cid))]
          hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$block" = some (.ext (.blockFn4 bid)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.ext (.state sid)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) := by
  jvm_prove

theorem anchoredDrag_4_2_invokeSuspend_label0_equiv
    (bid sid aid tid : Nat) (suspends : Bool) (hp : Ad2lHeap) :
    let jh0 : Jvm.JvmHeap Ad2lExt :=
      { objects := #[.instance ad2lClsDrag42
          [("$block", .ext (.blockFn4 bid)),
           ("this$0", .ext (.state sid)),
           ("L$0", .ext (.pair aid tid)),
           ("label", .i32 0)]] }
    let hp0 : Ad2lHeap := { hp with blockSuspends := suspends }
    ∃ endSt,
      Jvm.runJvmRes ad2lBaseHooks 70 AnchoredDraggable2DState_anchoredDrag_4_2_invokeSuspend_prog
        (ad2lInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jh0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$0" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$1" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$2" = some .null ∧
      endSt.heap.fn4Calls = hp.fn4Calls ++ [(bid, sid, aid, tid)] := by
  cases suspends <;> jvm_prove

theorem anchoredDrag_4_2_invokeSuspend_label1_equiv
    (bid sid : Nat) (hp : Ad2lHeap) :
    let jh0 : Jvm.JvmHeap Ad2lExt :=
      { objects := #[.instance ad2lClsDrag42
          [("$block", .ext (.blockFn4 bid)),
           ("this$0", .ext (.state sid)),
           ("L$0", .null),
           ("L$1", .null),
           ("L$2", .null),
           ("label", .i32 1)]] }
    ∃ endSt,
      Jvm.runJvmRes ad2lBaseHooks 35 AnchoredDraggable2DState_anchoredDrag_4_2_invokeSuspend_prog
        (ad2lInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.fn4Calls = hp.fn4Calls := by
  jvm_prove

theorem anchoredDrag_4_2_create_equiv (bid sid aid tid cid : Nat) (hp : Ad2lHeap) :
    let jh0 : Jvm.JvmHeap Ad2lExt :=
      { objects := #[.instance ad2lClsDrag42
          [("$block", .ext (.blockFn4 bid)),
           ("this$0", .ext (.state sid)),
           ("label", .i32 0)]] }
    ∃ endSt,
      Jvm.runJvmRes ad2lHooks1 25 AnchoredDraggable2DState_anchoredDrag_4_2_create_prog
        (ad2lInitState [(0, .heapRef 0), (1, .ext (.pair aid tid)), (2, .ext (.continuation cid))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$block" = some (.ext (.blockFn4 bid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "this$0" = some (.ext (.state sid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "L$0" = some (.ext (.pair aid tid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 0) := by
  jvm_prove

theorem anchoredDrag_4_2_invoke_equiv
    (bid sid aid tid cid : Nat) (suspends : Bool) (hp : Ad2lHeap) :
    let jh0 : Jvm.JvmHeap Ad2lExt :=
      { objects := #[.instance ad2lClsDrag42
          [("$block", .ext (.blockFn4 bid)),
           ("this$0", .ext (.state sid)),
           ("label", .i32 0)]] }
    let hp0 : Ad2lHeap := { hp with blockSuspends := suspends }
    ∃ endSt,
      Jvm.runJvmRes ad2lHooks2 25 AnchoredDraggable2DState_anchoredDrag_4_2_invoke_prog
        (ad2lInitState [(0, .heapRef 0), (1, .ext (.pair aid tid)), (2, .ext (.continuation cid))] hp0 jh0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.heap.fn4Calls = hp.fn4Calls ++ [(bid, sid, aid, tid)] := by
  cases suspends <;> jvm_prove

theorem anchoredDrag_4_2_invoke_1_equiv
    (bid sid aid tid cid : Nat) (suspends : Bool) (hp : Ad2lHeap) :
    let jh0 : Jvm.JvmHeap Ad2lExt :=
      { objects := #[.instance ad2lClsDrag42
          [("$block", .ext (.blockFn4 bid)),
           ("this$0", .ext (.state sid)),
           ("label", .i32 0)]] }
    let hp0 : Ad2lHeap := { hp with blockSuspends := suspends }
    ∃ endSt,
      Jvm.runJvmRes ad2lHooks3 25 AnchoredDraggable2DState_anchoredDrag_4_2_invoke_1_prog
        (ad2lInitState [(0, .heapRef 0), (1, .ext (.pair aid tid)), (2, .ext (.continuation cid))] hp0 jh0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.heap.fn4Calls = hp.fn4Calls ++ [(bid, sid, aid, tid)] := by
  cases suspends <;> jvm_prove

end UiCommon.KotlinJvmVerification

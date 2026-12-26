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

/-! ### Self-Contained Semantics & Hooks for `AnchoredDraggable2D` Helpers & `AnimateContentSizeKt` -/

/-- Minimal domain extension for `AnchoredDrag2DScope`, `AnchoredDraggable2D*`, and `AnimateContentSizeKt`. -/
inductive Ad2dExt where
  | unitObj
  | coroutineSuspended
  | velocityCompanion
  | alignmentCompanion
  | alignment (name : String)
  | animationSpec (tag : String)
  | modifier (tag : String)
  | stateHandle (id : UInt32)
  | interactionSource (id : UInt32)
  | mutatePriority (tag : String)
  | callback (tag : String)
  | continuation
  | saverScope
  | inspectorInfo
  | valueElementSeq
  deriving DecidableEq, Inhabited

abbrev Ad2dVal := Jvm.JvmVal Ad2dExt

/-- Domain heap tracking side effects of drag scopes, inspector properties, and raw deltas. -/
structure Ad2dHeap where
  lastDragOffset : UInt64 := 0
  lastDragVelocity : UInt64 := 0
  rawDeltaOffset : UInt64 := 0
  deltaFn : UInt64 → UInt64 := fun d => d
  anchoredDragSuspends : Bool := false
  inspectorName : String := ""
  inspectorProps : List (String × Ad2dVal) := []
  deriving Inhabited

abbrev Ad2dState := Jvm.JvmState Ad2dExt Ad2dHeap

def initAd2dState (slots : List (Nat × Ad2dVal))
    (hp : Ad2dHeap := {}) (jh : Jvm.JvmHeap Ad2dExt := {}) : Ad2dState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def ad2dGetField? (jh : Jvm.JvmHeap Ad2dExt) (addr : Nat) (field : String) : Option Ad2dVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

def ad2dIsSubtype (sub sup : String) : Bool :=
  Jvm.defaultClassIsSubtypeOf sub sup ||
  (sub == "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode" &&
    sup == "androidx/compose/ui/Modifier$Node") ||
  (sub == "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDragScope$1" &&
    sup == "com/alexvanyo/composelife/ui/util/AnchoredDrag2DScope") ||
  (sub == "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1$drag$2" &&
    sup == "kotlin/jvm/functions/Function3") ||
  (sub == "com/alexvanyo/composelife/ui/util/SizeAnimationModifierElement" &&
    sup == "androidx/compose/ui/Modifier")

def ad2dBeqExt : Ad2dExt → Ad2dExt → Bool
  | .stateHandle a, .stateHandle b => a == b
  | .interactionSource a, .interactionSource b => a == b
  | .unitObj, .unitObj => true
  | .coroutineSuspended, .coroutineSuspended => true
  | .alignment a, .alignment b => a == b
  | .animationSpec a, .animationSpec b => a == b
  | .modifier a, .modifier b => a == b
  | _, _ => false

def ad2dBeqRefExt : Ad2dExt → Ad2dExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .unitObj, .unitObj => some true
  | .unitObj, .coroutineSuspended => some false
  | .coroutineSuspended, .unitObj => some false
  | _, _ => none

/-- Exact `java.lang.Boolean.hashCode(boolean)` model. -/
def ad2dBoolHash (b : Bool) : UInt32 :=
  if b then 1231 else 1237

/-- Base (level 0) hooks for `AnchoredDraggable2D` helpers and `AnimateContentSizeKt`. -/
def ad2dHooks0 : Jvm.JvmHooks Ad2dExt Ad2dHeap where
  beqExt := ad2dBeqExt
  beqRefExt := ad2dBeqRefExt
  isSubtypeOf := ad2dIsSubtype
  checkCast cls v :=
    match cls, v with
    | "androidx/compose/animation/core/FiniteAnimationSpec", .ext (.animationSpec _) => some v
    | "androidx/compose/ui/Modifier", .ext (.modifier _) => some v
    | "androidx/compose/ui/Alignment", .ext (.alignment _) => some v
    | "kotlin/jvm/functions/Function1", .ext (.callback _) => some v
    | "kotlin/jvm/functions/Function2", .ext (.callback _) => some v
    | "kotlin/jvm/functions/Function3", .ext (.callback _) => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "androidx/compose/ui/unit/Velocity", "Companion" => some (.ext .velocityCompanion)
    | "androidx/compose/ui/Alignment", "Companion" => some (.ext .alignmentCompanion)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind bsmArg desc :=
    if bsmKind == "LambdaMetafactory" then
      match desc, st.stack with
      | "()Lkotlin/jvm/functions/Function2;", rest =>
        let (addr, h') := st.jvmHeap.alloc
          (.instance "kotlin/jvm/functions/Function2" [("bsm", .str bsmArg)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | "()Lkotlin/jvm/functions/Function1;", rest =>
        let (addr, h') := st.jvmHeap.alloc
          (.instance "kotlin/jvm/functions/Function1" [("bsm", .str bsmArg)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | "(Landroidx/compose/animation/core/AnimationSpec;Lkotlin/jvm/functions/Function1;)Lkotlin/jvm/functions/Function1;",
          c1 :: c0 :: rest =>
        let (addr, h') := st.jvmHeap.alloc
          (.instance "kotlin/jvm/functions/Function1" [("bsm", .str bsmArg), ("c0", c0), ("c1", c1)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    else .inr none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "androidx/compose/ui/node/ModifierNodeElement", "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "java/util/concurrent/CancellationException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls fields) =>
        let h' := st.jvmHeap.set addr
          (.instance objCls (("message", .str msg) :: fields.filter (fun (k, _) => k != "message")))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "java/lang/UnsupportedOperationException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls fields) =>
        let h' := st.jvmHeap.set addr
          (.instance objCls (("message", .str msg) :: fields.filter (fun (k, _) => k != "message")))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode", "<init>",
        "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;ZLandroidx/compose/foundation/interaction/MutableInteractionSource;ZZ)V",
        rev :: startImm :: inter :: en :: stateV :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode" _) =>
        let h' := st.jvmHeap.set addr (.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode"
          [("state", stateV), ("enabled", en), ("interactionSource", inter),
           ("startDragImmediately", startImm), ("reverseDirection", rev)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "<init>",
        "(Ljava/lang/Object;Landroidx/compose/animation/core/AnimationSpec;Lkotlin/jvm/functions/Function1;)V",
        confirmFn :: animSpec :: initVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" _) =>
        let h' := st.jvmHeap.set addr (.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState"
          [("currentValue", initVal), ("animationSpec", animSpec), ("confirmValueChange", confirmFn)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1$drag$2", "<init>",
        "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)V",
        cont :: blk :: ds :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance c _) =>
        let h' := st.jvmHeap.set addr (.instance c [("this$0", ds), ("$block", blk), ("cont", cont)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/util/SizeAnimationModifierElement", "<init>",
        "(Landroidx/compose/animation/core/FiniteAnimationSpec;Landroidx/compose/ui/Alignment;Lkotlin/jvm/functions/Function2;)V",
        fin :: align :: spec :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/ui/util/SizeAnimationModifierElement" _) =>
        let h' := st.jvmHeap.set addr (.instance "com/alexvanyo/composelife/ui/util/SizeAnimationModifierElement"
          [("animationSpec", spec), ("alignment", align), ("finishedListener", fin)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Boolean", "hashCode", "(Z)I", v :: rest =>
      match v.asI32? with
      | some x =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (ad2dBoolHash (x != 0)) :: rest })
      | none => .inr none
    | "androidx/compose/runtime/saveable/SaverKt", "Saver",
        "(Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function1;)Landroidx/compose/runtime/saveable/Saver;",
        restoreFn :: saveFn :: rest =>
      let (addr, h') := st.jvmHeap.alloc
        (.instance "androidx/compose/runtime/saveable/Saver" [("save", saveFn), ("restore", restoreFn)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "access$setOffset-k-4lQ0M",
        "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;J)V",
        .i64 off :: recv :: rest =>
      if recv.isRef && !recv.isNull then
        let hp' := { st.heap with lastDragOffset := off }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      else .inr none
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "access$setLastVelocity-TH1AsA0",
        "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;J)V",
        .i64 vel :: recv :: rest =>
      if recv.isRef && !recv.isNull then
        let hp' := { st.heap with lastDragVelocity := vel }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      else .inr none
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "access$getAnchoredDragScope$p",
        "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;)Lcom/alexvanyo/composelife/ui/util/AnchoredDrag2DScope;",
        .heapRef addr :: rest =>
      match ad2dGetField? st.jvmHeap addr "anchoredDragScope" with
      | some scopeVal =>
        .inl (some { st with pc := st.pc + 1, stack := scopeVal :: rest })
      | none => .inr none
    | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
    | "androidx/compose/ui/draw/ClipKt", "clipToBounds",
        "(Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;",
        .ext (.modifier tag) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier ("clipToBounds(" ++ tag ++ ")")) :: rest })
    | "androidx/compose/animation/core/AnimationSpecKt", "spring$default",
        "(FFLjava/lang/Object;ILjava/lang/Object;)Landroidx/compose/animation/core/SpringSpec;",
        _ :: _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.animationSpec "springDefault") :: rest })
    | "androidx/compose/ui/unit/IntSize", "constructor-impl", "(J)J", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "androidx/compose/ui/unit/IntSize", "equals-impl0", "(JJ)Z", .i64 b :: .i64 a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool (a == b) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/unit/Velocity$Companion", "getZero-9UxMQ8M", "()J",
        .ext .velocityCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
    | "androidx/compose/ui/Alignment$Companion", "getTopStart", "()Landroidx/compose/ui/Alignment;",
        .ext .alignmentCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.alignment "TopStart") :: rest })
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode", "update",
        "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;ZLandroidx/compose/foundation/interaction/MutableInteractionSource;ZZ)V",
        rev :: startImm :: inter :: en :: stateV :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode" _) =>
        let h' := st.jvmHeap.set addr (.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode"
          [("state", stateV), ("enabled", en), ("interactionSource", inter),
           ("startDragImmediately", startImm), ("reverseDirection", rev)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "hashCode", "()I",
        .ext (.stateHandle id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 id :: rest })
    | "java/lang/Object", "hashCode", "()I", .ext (.interactionSource id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 id :: rest })
    | "androidx/compose/ui/platform/InspectorInfo", "setName", "(Ljava/lang/String;)V",
        .str name :: .ext .inspectorInfo :: rest =>
      let hp' := { st.heap with inspectorName := name }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/ui/platform/InspectorInfo", "getProperties",
        "()Landroidx/compose/ui/platform/ValueElementSequence;", .ext .inspectorInfo :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .valueElementSeq :: rest })
    | "androidx/compose/ui/platform/ValueElementSequence", "set",
        "(Ljava/lang/String;Ljava/lang/Object;)V", val :: .str key :: .ext .valueElementSeq :: rest =>
      let hp' := { st.heap with inspectorProps := st.heap.inspectorProps ++ [(key, val)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "getCurrentValue",
        "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match ad2dGetField? st.jvmHeap addr "currentValue" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "newOffsetForDelta-MK-Hz9U$ComposeLife_ui_common",
        "(J)J", .i64 delta :: recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.deltaFn delta) :: rest })
      else .inr none
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "anchoredDrag",
        "(Landroidx/compose/foundation/MutatePriority;Lkotlin/jvm/functions/Function3;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _fn3 :: _prio :: recv :: rest =>
      if recv.isRef && !recv.isNull then
        let ret : Ad2dVal := if st.heap.anchoredDragSuspends then .ext .coroutineSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      else .inr none
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "dispatchRawDelta-MK-Hz9U",
        "(J)J", .i64 delta :: recv :: rest =>
      if recv.isRef && !recv.isNull then
        let hp' := { st.heap with rawDeltaOffset := delta }
        .inl (some { st with pc := st.pc + 1, stack := .i64 delta :: rest, heap := hp' })
      else .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/Modifier", "then",
        "(Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;",
        other :: recv :: rest =>
      let (addr, h') := st.jvmHeap.alloc (.instance "ModifierCombined" [("outer", recv), ("inner", other)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _, _ => .inr none

/-- Level 1 hooks: dispatch leaf lifted methods directly to their lifted `*_prog`s. -/
def ad2dHooks1 : Jvm.JvmHooks Ad2dExt Ad2dHeap :=
  { ad2dHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$Companion", "<init>", "()V",
          recv :: rest =>
        match Jvm.runJvmResFast ad2dHooks0 10 AnchoredDraggable2DState_Companion_init_prog 0
            AnchoredDraggable2DState_Companion_init_prog (initAd2dState [(0, recv)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1$dragScope$1", "<init>",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;)V", stateV :: recv :: rest =>
        match Jvm.runJvmResFast ad2dHooks0 15 AnchoredDraggable2DState_draggableState_1_dragScope_1_init_prog 0
            AnchoredDraggable2DState_draggableState_1_dragScope_1_init_prog
            (initAd2dState [(0, recv), (1, stateV)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => ad2dHooks0.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DElement", "create",
          "()Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode;", recv :: rest =>
        match Jvm.runJvmResFast ad2dHooks0 35 AnchoredDraggable2DElement_create_prog 0
            AnchoredDraggable2DElement_create_prog (initAd2dState [(0, recv)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DElement", "update",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode;)V", nodeV :: recv :: rest =>
        match Jvm.runJvmResFast ad2dHooks0 35 AnchoredDraggable2DElement_update_prog 0
            AnchoredDraggable2DElement_update_prog (initAd2dState [(0, recv), (1, nodeV)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$Companion", "Saver",
          "(Landroidx/compose/animation/core/AnimationSpec;Lkotlin/jvm/functions/Function1;)Landroidx/compose/runtime/saveable/Saver;",
          confirmFn :: spec :: recv :: rest =>
        match Jvm.runJvmResFast ad2dHooks0 25 AnchoredDraggable2DState_Companion_Saver_prog 0
            AnchoredDraggable2DState_Companion_Saver_prog
            (initAd2dState [(0, recv), (1, spec), (2, confirmFn)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => ad2dHooks0.stepInvokeVirtual st cls method desc
    stepInvokeInterface := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDrag2DScope", "dragTo-KzKsnYA", "(JJ)V",
          vel :: off :: recv :: rest =>
        match Jvm.runJvmResFast ad2dHooks0 20 AnchoredDraggable2DState_anchoredDragScope_1_dragTo_prog 0
            AnchoredDraggable2DState_anchoredDragScope_1_dragTo_prog
            (initAd2dState [(0, recv), (1, off), (3, vel)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => ad2dHooks0.stepInvokeInterface st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnimateContentSizeKt", "animateContentSize",
          "(Landroidx/compose/ui/Modifier;Landroidx/compose/animation/core/FiniteAnimationSpec;Landroidx/compose/ui/Alignment;Lkotlin/jvm/functions/Function2;)Landroidx/compose/ui/Modifier;",
          fin :: align :: spec :: modV :: rest =>
        match Jvm.runJvmResFast ad2dHooks0 30 AnimateContentSizeKt_animateContentSize_prog 0
            AnimateContentSizeKt_animateContentSize_prog
            (initAd2dState [(0, modV), (1, spec), (2, align), (3, fin)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => ad2dHooks0.stepInvokeStatic st cls method desc }

/-- Level 2 hooks: add `AnchoredDrag2DScope.dragTo-KzKsnYA$default` dispatch for `DefaultImpls` and `dragBy`. -/
def ad2dHooks2 : Jvm.JvmHooks Ad2dExt Ad2dHeap :=
  { ad2dHooks1 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDrag2DScope", "dragTo-KzKsnYA$default",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDrag2DScope;JJILjava/lang/Object;)V",
          superArg :: mask :: vel :: off :: scope :: rest =>
        match Jvm.runJvmResFast ad2dHooks1 30 AnchoredDrag2DScope_dragTo_KzKsnYA_default_prog 0
            AnchoredDrag2DScope_dragTo_KzKsnYA_default_prog
            (initAd2dState [(0, scope), (1, off), (3, vel), (5, mask), (6, superArg)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => ad2dHooks1.stepInvokeStatic st cls method desc }

/-! ### `AnchoredDrag2DScope`, `DefaultImpls`, & `AnchoredDragFinishedSignal` (3 methods) -/

theorem anchoredDrag2DScope_default_and_signal_equiv (newOff vel : UInt64) (useDefaultVel : Bool)
    (hp : Ad2dHeap) :
    let jh : Jvm.JvmHeap Ad2dExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" [],
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDragScope$1"
            [("this$0", .heapRef 0)]
        ] }
    let mask : UInt32 := if useDefaultVel then 2 else 0
    let expectedVel : UInt64 := if useDefaultVel then 0 else vel
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 30 AnchoredDrag2DScope_dragTo_KzKsnYA_default_prog
        (initAd2dState [(0, .heapRef 1), (1, .i64 newOff), (3, .i64 vel), (5, .i32 mask), (6, .null)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.lastDragOffset = newOff ∧
      endSt.heap.lastDragVelocity = expectedVel) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 30 AnchoredDrag2DScope_DefaultImpls_dragTo_KzKsnYA_default_prog
        (initAd2dState [(0, .heapRef 1), (1, .i64 newOff), (3, .i64 vel), (5, .i32 mask), (6, .null)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.lastDragOffset = newOff ∧
      endSt.heap.lastDragVelocity = expectedVel) ∧
    (let jhSig : Jvm.JvmHeap Ad2dExt :=
        { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDragFinishedSignal" []] }
      ∃ endSt,
        Jvm.runJvmRes ad2dHooks2 15 AnchoredDragFinishedSignal_init_prog
          (initAd2dState [(0, .heapRef 0)] hp jhSig) = some (.unit, endSt) ∧
        ad2dGetField? endSt.jvmHeap 0 "message" = some (.str "Anchored drag finished")) := by
  cases useDefaultVel <;> exact ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

theorem anchoredDrag2DScope_super_call_throws (newOff vel : UInt64) (hp : Ad2dHeap) :
    let jh : Jvm.JvmHeap Ad2dExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" [],
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDragScope$1"
            [("this$0", .heapRef 0)]
        ] }
    Jvm.runJvmRes ad2dHooks2 30 AnchoredDrag2DScope_dragTo_KzKsnYA_default_prog
      (initAd2dState [(0, .heapRef 1), (1, .i64 newOff), (3, .i64 vel), (5, .i32 0), (6, .ext .unitObj)] hp jh) =
      none := rfl

/-! ### `AnchoredDraggable2DElement` (8 methods) -/

private def mkAd2dElementHeap (stateId : UInt32) (enabled rev startImm : Bool)
    (inter : Option UInt32) (extraObjs : Array (Jvm.HeapObj Ad2dExt) := #[]) : Jvm.JvmHeap Ad2dExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DElement"
        [("state", .ext (.stateHandle stateId)),
         ("enabled", .bool enabled),
         ("reverseDirection", .bool rev),
         ("interactionSource", match inter with | some i => .ext (.interactionSource i) | none => .null),
         ("startDragImmediately", .bool startImm)]
    ] ++ extraObjs }

theorem anchoredDraggable2DElement_lifecycle_equiv (stateId : UInt32) (enabled rev startImm : Bool)
    (inter : Option UInt32) (hp : Ad2dHeap) :
    let interVal : Ad2dVal := match inter with | some i => .ext (.interactionSource i) | none => .null
    let jhInit : Jvm.JvmHeap Ad2dExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DElement" []] }
    let jhElem := mkAd2dElementHeap stateId enabled rev startImm inter
    let jhElemWithNode := mkAd2dElementHeap stateId enabled rev startImm inter
      #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode" []]
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 35 AnchoredDraggable2DElement_init_prog
        (initAd2dState [(0, .heapRef 0), (1, .ext (.stateHandle stateId)), (2, .bool enabled),
          (3, .bool rev), (4, interVal), (5, .bool startImm)] hp jhInit) = some (.unit, endSt) ∧
      ad2dGetField? endSt.jvmHeap 0 "state" = some (.ext (.stateHandle stateId)) ∧
      ad2dGetField? endSt.jvmHeap 0 "interactionSource" = some interVal) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 35 AnchoredDraggable2DElement_create_prog
        (initAd2dState [(0, .heapRef 0)] hp jhElem) = some (.heapRef 1, endSt) ∧
      ad2dGetField? endSt.jvmHeap 1 "state" = some (.ext (.stateHandle stateId)) ∧
      ad2dGetField? endSt.jvmHeap 1 "interactionSource" = some interVal) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 40 AnchoredDraggable2DElement_create_1_prog
        (initAd2dState [(0, .heapRef 0)] hp jhElem) = some (.heapRef 1, endSt) ∧
      ad2dGetField? endSt.jvmHeap 1 "state" = some (.ext (.stateHandle stateId))) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 35 AnchoredDraggable2DElement_update_prog
        (initAd2dState [(0, .heapRef 0), (1, .heapRef 1)] hp jhElemWithNode) = some (.unit, endSt) ∧
      ad2dGetField? endSt.jvmHeap 1 "state" = some (.ext (.stateHandle stateId)) ∧
      ad2dGetField? endSt.jvmHeap 1 "interactionSource" = some interVal) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 40 AnchoredDraggable2DElement_update_1_prog
        (initAd2dState [(0, .heapRef 0), (1, .heapRef 1)] hp jhElemWithNode) = some (.unit, endSt) ∧
      ad2dGetField? endSt.jvmHeap 1 "state" = some (.ext (.stateHandle stateId))) :=
  ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

theorem anchoredDraggable2DElement_inspectableProperties_equiv (stateId : UInt32) (enabled rev startImm : Bool)
    (inter : Option UInt32) (hp : Ad2dHeap) :
    let interVal : Ad2dVal := match inter with | some i => .ext (.interactionSource i) | none => .null
    let jhElem := mkAd2dElementHeap stateId enabled rev startImm inter
    ∃ endSt,
      Jvm.runJvmRes ad2dHooks2 50 AnchoredDraggable2DElement_inspectableProperties_prog
        (initAd2dState [(0, .heapRef 0), (1, .ext .inspectorInfo)] hp jhElem) = some (.unit, endSt) ∧
      endSt.heap.inspectorName = "anchoredDraggable" ∧
      endSt.heap.inspectorProps =
        hp.inspectorProps ++
          [("state", .ext (.stateHandle stateId)),
           ("enabled", .boxedBool enabled),
           ("reverseDirection", .boxedBool rev),
           ("interactionSource", interVal),
           ("startDragImmediately", .boxedBool startImm)] := by
  cases enabled <;> cases rev <;> cases startImm <;>
    exact ⟨_, rfl, rfl, by simp [List.append_assoc, initAd2dState, Jvm.initJvmState]⟩

theorem anchoredDraggable2DElement_hashCode_equiv (stateId : UInt32) (enabled rev startImm : Bool)
    (inter : Option UInt32) (hp : Ad2dHeap) :
    let jh := mkAd2dElementHeap stateId enabled rev startImm inter
    let interHash : UInt32 := match inter with | some i => i | none => 0
    let expected : UInt32 :=
      31 * (31 * (31 * (31 * stateId + ad2dBoolHash enabled) + ad2dBoolHash rev) + interHash) +
        ad2dBoolHash startImm
    Jvm.runJvm ad2dHooks2 60 AnchoredDraggable2DElement_hashCode_prog
      (initAd2dState [(0, .heapRef 0)] hp jh) = some (.i32 expected) := by
  cases enabled <;> cases rev <;> cases startImm <;> cases inter <;> rfl

private def mkTwoAd2dElemHeap (s1 s2 : UInt32) (en1 rev1 st1 en2 rev2 st2 : Bool)
    (i1 i2 : Option UInt32) : Jvm.JvmHeap Ad2dExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DElement"
        [("state", .ext (.stateHandle s1)), ("enabled", .bool en1),
         ("reverseDirection", .bool rev1),
         ("interactionSource", match i1 with | some i => .ext (.interactionSource i) | none => .null),
         ("startDragImmediately", .bool st1)],
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DElement"
        [("state", .ext (.stateHandle s2)), ("enabled", .bool en2),
         ("reverseDirection", .bool rev2),
         ("interactionSource", match i2 with | some i => .ext (.interactionSource i) | none => .null),
         ("startDragImmediately", .bool st2)]
    ] }

private theorem ad2dElem_eq_step_0_to_15 (s1 s2 : UInt32) (en1 rev1 st1 en2 rev2 st2 : Bool)
    (i1 i2 : Option UInt32) (hp : Ad2dHeap) (f : Nat) :
    let jh := mkTwoAd2dElemHeap s1 s2 en1 rev1 st1 en2 rev2 st2 i1 i2
    let st0 := initAd2dState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
    Jvm.runJvmResFast ad2dHooks2 (f + 11) AnchoredDraggable2DElement_equals_prog 0
      AnchoredDraggable2DElement_equals_prog st0 =
    Jvm.runJvmResFast ad2dHooks2 f AnchoredDraggable2DElement_equals_prog 15
      (AnchoredDraggable2DElement_equals_prog.drop 15)
      ⟨15, [.ext (.stateHandle s2), .ext (.stateHandle s1)], st0.locals, jh, hp⟩ := rfl

private theorem ad2dHooks2_beqExt : ad2dHooks2.beqExt = ad2dBeqExt := rfl

private theorem ad2d_areEqual_stateHandle (s1 s2 : UInt32) (pc : Nat) (locs : Nat → Ad2dVal)
    (jh : Jvm.JvmHeap Ad2dExt) (hp : Ad2dHeap) :
    Jvm.stepInstr ad2dHooks2
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨pc, [.ext (.stateHandle s2), .ext (.stateHandle s1)], locs, jh, hp⟩ =
    .inl (some ⟨pc + 1, [.bool (s1 == s2)], locs, jh, hp⟩) := by
  have hm1 : (Jvm.JvmVal.ext (Ad2dExt.stateHandle s1)).equalsModeled jh
      (fun e => ad2dHooks2.beqExt e e) = true := by
    simp [Jvm.JvmVal.equalsModeled, ad2dHooks2_beqExt, ad2dBeqExt]
  have hm2 : (Jvm.JvmVal.ext (Ad2dExt.stateHandle s2)).equalsModeled jh
      (fun e => ad2dHooks2.beqExt e e) = true := by
    simp [Jvm.JvmVal.equalsModeled, ad2dHooks2_beqExt, ad2dBeqExt]
  exact @Jvm.stepInstr_areEqual _ _ ad2dHooks2 pc (.ext (.stateHandle s1)) (.ext (.stateHandle s2))
    [] locs jh hp hm1 hm2

private theorem ad2d_areEqual_inter (i1 i2 : Option UInt32) (pc : Nat) (locs : Nat → Ad2dVal)
    (jh : Jvm.JvmHeap Ad2dExt) (hp : Ad2dHeap) :
    let iv1 : Ad2dVal := match i1 with | some i => .ext (.interactionSource i) | none => .null
    let iv2 : Ad2dVal := match i2 with | some i => .ext (.interactionSource i) | none => .null
    Jvm.stepInstr ad2dHooks2
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨pc, [iv2, iv1], locs, jh, hp⟩ =
    .inl (some ⟨pc + 1, [.bool (i1 == i2)], locs, jh, hp⟩) := by
  have hm : ∀ i : Option UInt32,
      (match i with | some v => (Jvm.JvmVal.ext (Ad2dExt.interactionSource v) : Ad2dVal) | none => .null).equalsModeled jh
        (fun e => ad2dHooks2.beqExt e e) = true := by
    intro i; cases i <;> simp [Jvm.JvmVal.equalsModeled, ad2dHooks2_beqExt, ad2dBeqExt]
  have h := @Jvm.stepInstr_areEqual _ _ ad2dHooks2 pc
    (match i1 with | some v => .ext (.interactionSource v) | none => .null)
    (match i2 with | some v => .ext (.interactionSource v) | none => .null)
    [] locs jh hp (hm i1) (hm i2)
  cases i1 <;> cases i2 <;> exact h

private theorem ad2dElem_eq_step_16_to_27_eq (s1 s2 : UInt32) (en rev1 st1 rev2 st2 : Bool)
    (i1 i2 : Option UInt32) (hp : Ad2dHeap) (f : Nat) :
    let jh := mkTwoAd2dElemHeap s1 s2 en rev1 st1 en rev2 st2 i1 i2
    let st0 := initAd2dState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
    Jvm.runJvmResFast ad2dHooks2 (f + 7) AnchoredDraggable2DElement_equals_prog 16
      (AnchoredDraggable2DElement_equals_prog.drop 16)
      ⟨16, [.bool true], st0.locals, jh, hp⟩ =
    Jvm.runJvmResFast ad2dHooks2 f AnchoredDraggable2DElement_equals_prog 27
      (AnchoredDraggable2DElement_equals_prog.drop 27)
      ⟨27, [], st0.locals, jh, hp⟩ := by
  cases en <;> rfl

private theorem ad2dElem_eq_step_16_to_end_ne (s1 s2 : UInt32) (en1 en2 rev1 st1 rev2 st2 : Bool)
    (i1 i2 : Option UInt32) (hp : Ad2dHeap) (f : Nat) (hne : en1 ≠ en2) :
    let jh := mkTwoAd2dElemHeap s1 s2 en1 rev1 st1 en2 rev2 st2 i1 i2
    let st0 := initAd2dState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
    ∃ endSt,
      Jvm.runJvmResFast ad2dHooks2 (f + 10) AnchoredDraggable2DElement_equals_prog 16
        (AnchoredDraggable2DElement_equals_prog.drop 16)
        ⟨16, [.bool true], st0.locals, jh, hp⟩ =
      some (.i32 0, endSt) := by
  cases en1 <;> cases en2 <;> first | contradiction | exact ⟨_, rfl⟩

private theorem ad2dElem_eq_step_27_to_40_eq (s1 s2 : UInt32) (en rev st1 st2 : Bool)
    (i1 i2 : Option UInt32) (hp : Ad2dHeap) (f : Nat) :
    let jh := mkTwoAd2dElemHeap s1 s2 en rev st1 en rev st2 i1 i2
    let st0 := initAd2dState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
    let iv1 : Ad2dVal := match i1 with | some i => .ext (.interactionSource i) | none => .null
    let iv2 : Ad2dVal := match i2 with | some i => .ext (.interactionSource i) | none => .null
    Jvm.runJvmResFast ad2dHooks2 (f + 11) AnchoredDraggable2DElement_equals_prog 27
      (AnchoredDraggable2DElement_equals_prog.drop 27)
      ⟨27, [], st0.locals, jh, hp⟩ =
    Jvm.runJvmResFast ad2dHooks2 f AnchoredDraggable2DElement_equals_prog 40
      (AnchoredDraggable2DElement_equals_prog.drop 40)
      ⟨40, [iv2, iv1], st0.locals, jh, hp⟩ := by
  cases rev <;> rfl

private theorem ad2dElem_eq_step_27_to_end_ne (s1 s2 : UInt32) (en rev1 rev2 st1 st2 : Bool)
    (i1 i2 : Option UInt32) (hp : Ad2dHeap) (f : Nat) (hne : rev1 ≠ rev2) :
    let jh := mkTwoAd2dElemHeap s1 s2 en rev1 st1 en rev2 st2 i1 i2
    let st0 := initAd2dState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
    ∃ endSt,
      Jvm.runJvmResFast ad2dHooks2 (f + 10) AnchoredDraggable2DElement_equals_prog 27
        (AnchoredDraggable2DElement_equals_prog.drop 27)
        ⟨27, [], st0.locals, jh, hp⟩ =
      some (.i32 0, endSt) := by
  cases rev1 <;> cases rev2 <;> first | contradiction | exact ⟨_, rfl⟩

private theorem ad2dElem_eq_step_41_to_end (s1 s2 : UInt32) (en rev st1 st2 : Bool)
    (i1 i2 : Option UInt32) (hp : Ad2dHeap) (f : Nat) :
    let jh := mkTwoAd2dElemHeap s1 s2 en rev st1 en rev st2 i1 i2
    let st0 := initAd2dState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
    ∃ endSt,
      Jvm.runJvmResFast ad2dHooks2 (f + 15) AnchoredDraggable2DElement_equals_prog 41
        (AnchoredDraggable2DElement_equals_prog.drop 41)
        ⟨41, [.bool (i1 == i2)], st0.locals, jh, hp⟩ =
      some (.i32 (if (i1 == i2) && (st1 == st2) then 1 else 0), endSt) := by
  cases hi : (i1 == i2)
  · exact ⟨_, rfl⟩
  · cases st1 <;> cases st2 <;> exact ⟨_, rfl⟩

private theorem ad2d_resFast_step_invokestatic (prog : List Jvm.JvmInstr) (pc f : Nat)
    (cls method desc : String) (rest : List Jvm.JvmInstr) (st st' : Ad2dState)
    (hstep : Jvm.stepInstr ad2dHooks2 (.invokestatic cls method desc) { st with pc := pc } = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResFast ad2dHooks2 (f + 1) prog pc (.invokestatic cls method desc :: rest) st =
    Jvm.runJvmResFast ad2dHooks2 f prog (pc + 1) rest st' := by
  conv => lhs; unfold Jvm.runJvmResFast
  simp only [Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte, hstep, hpc]

theorem anchoredDraggable2DElement_equals_equiv (s1 s2 : UInt32)
    (en1 rev1 st1 en2 rev2 st2 : Bool) (i1 i2 : Option UInt32) (hp : Ad2dHeap) :
    let jh := mkTwoAd2dElemHeap s1 s2 en1 rev1 st1 en2 rev2 st2 i1 i2
    let eqFields : Bool :=
      (s1 == s2) && (en1 == en2) && (rev1 == rev2) && (i1 == i2) && (st1 == st2)
    Jvm.runJvm ad2dHooks2 80 AnchoredDraggable2DElement_equals_prog
      (initAd2dState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) = some (.i32 1) ∧
    Jvm.runJvm ad2dHooks2 80 AnchoredDraggable2DElement_equals_prog
      (initAd2dState [(0, .heapRef 0), (1, .null)] hp jh) = some (.i32 0) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 80 AnchoredDraggable2DElement_equals_prog
        (initAd2dState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 (if eqFields then 1 else 0), endSt)) := by
  refine ⟨rfl, rfl, ?_⟩
  let jh := mkTwoAd2dElemHeap s1 s2 en1 rev1 st1 en2 rev2 st2 i1 i2
  let st0 := initAd2dState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
  have hd15 : AnchoredDraggable2DElement_equals_prog.drop 15 =
      .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
        AnchoredDraggable2DElement_equals_prog.drop 16 := rfl
  have hd40 : AnchoredDraggable2DElement_equals_prog.drop 40 =
      .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
        AnchoredDraggable2DElement_equals_prog.drop 41 := rfl
  suffices hfast : ∃ endSt,
      Jvm.runJvmResFast ad2dHooks2 80 AnchoredDraggable2DElement_equals_prog 0
        AnchoredDraggable2DElement_equals_prog st0 =
      some (.i32 (if ((s1 == s2) && (en1 == en2) && (rev1 == rev2) && (i1 == i2) && (st1 == st2)) then 1 else 0), endSt) by
    obtain ⟨endSt, h⟩ := hfast
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h⟩
  rw [show (80 : Nat) = 69 + 11 by rfl, ad2dElem_eq_step_0_to_15 s1 s2 en1 rev1 st1 en2 rev2 st2 i1 i2 hp 69, hd15]
  rw [show (69 : Nat) = 68 + 1 by rfl,
    ad2d_resFast_step_invokestatic _ 15 68 _ _ _ _ _ _ (ad2d_areEqual_stateHandle s1 s2 15 st0.locals jh hp) rfl]
  cases hs : (s1 == s2)
  · exact ⟨_, rfl⟩
  · by_cases hen : en1 = en2
    · subst hen
      rw [show (68 : Nat) = 61 + 7 by rfl, ad2dElem_eq_step_16_to_27_eq]
      by_cases hrev : rev1 = rev2
      · subst hrev
        rw [show (61 : Nat) = 50 + 11 by rfl, ad2dElem_eq_step_27_to_40_eq, hd40]
        rw [show (50 : Nat) = 49 + 1 by rfl,
          ad2d_resFast_step_invokestatic _ 40 49 _ _ _ _ _ _ (ad2d_areEqual_inter i1 i2 40 st0.locals jh hp) rfl]
        rw [show (49 : Nat) = 34 + 15 by rfl]
        simpa [Bool.true_and] using ad2dElem_eq_step_41_to_end s1 s2 en1 rev1 st1 st2 i1 i2 hp 34
      · have hrevF : (rev1 == rev2) = false := beq_false_of_ne hrev
        rw [hrevF, show (61 : Nat) = 51 + 10 by rfl]
        simpa using ad2dElem_eq_step_27_to_end_ne s1 s2 en1 rev1 rev2 st1 st2 i1 i2 hp 51 hrev
    · have henF : (en1 == en2) = false := beq_false_of_ne hen
      rw [henF, show (68 : Nat) = 58 + 10 by rfl]
      simpa using ad2dElem_eq_step_16_to_end_ne s1 s2 en1 en2 rev1 st1 rev2 st2 i1 i2 hp 58 hen

/-! ### `AnchoredDraggable2DState$Companion` & Saver Lambdas (7 methods) -/

theorem anchoredDraggable2DState_companion_and_saver_equiv
    (specTag confirmTag curVal : String) (useDefaultConfirm : Bool) (hp : Ad2dHeap) :
    let jhComp : Jvm.JvmHeap Ad2dExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$Companion" []] }
    let jhState : Jvm.JvmHeap Ad2dExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState"
          [("currentValue", .str curVal)]] }
    let mask : UInt32 := if useDefaultConfirm then 2 else 0
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 10 AnchoredDraggable2DState_Companion_init_prog
        (initAd2dState [(0, .heapRef 0)] hp jhComp) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 15 AnchoredDraggable2DState_Companion_init_1_prog
        (initAd2dState [(0, .heapRef 0), (1, .null)] hp jhComp) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 25 AnchoredDraggable2DState_Companion_Saver_prog
        (initAd2dState [(0, .heapRef 0), (1, .ext (.animationSpec specTag)),
          (2, .ext (.callback confirmTag))] hp jhComp) = some (.heapRef 3, endSt) ∧
      ad2dGetField? endSt.jvmHeap 3 "save" = some (.heapRef 1) ∧
      ad2dGetField? endSt.jvmHeap 3 "restore" = some (.heapRef 2)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 35 AnchoredDraggable2DState_Companion_Saver_default_prog
        (initAd2dState [(0, .heapRef 0), (1, .ext (.animationSpec specTag)),
          (2, .ext (.callback confirmTag)), (3, .i32 mask), (4, .null)] hp jhComp) =
        some (.heapRef (if useDefaultConfirm then 4 else 3), endSt)) ∧
    Jvm.runJvm ad2dHooks2 15 AnchoredDraggable2DState_Companion_Saver_lambda_0_prog
      (initAd2dState [(0, .str curVal)] hp {}) = some (.i32 1) ∧
    Jvm.runJvm ad2dHooks2 20 AnchoredDraggable2DState_Companion_Saver_lambda_1_prog
      (initAd2dState [(0, .ext .saverScope), (1, .heapRef 0)] hp jhState) = some (.str curVal) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 20 AnchoredDraggable2DState_Companion_Saver_lambda_2_prog
        (initAd2dState [(0, .ext (.animationSpec specTag)), (1, .ext (.callback confirmTag)),
          (2, .str curVal)] hp {}) = some (.heapRef 0, endSt) ∧
      ad2dGetField? endSt.jvmHeap 0 "currentValue" = some (.str curVal) ∧
      ad2dGetField? endSt.jvmHeap 0 "animationSpec" = some (.ext (.animationSpec specTag)) ∧
      ad2dGetField? endSt.jvmHeap 0 "confirmValueChange" = some (.ext (.callback confirmTag))) := by
  cases useDefaultConfirm <;>
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl⟩, rfl, rfl, ⟨_, rfl, rfl, rfl, rfl⟩⟩

/-! ### `AnchoredDraggable2DState` Inner Drag Scopes & `draggableState$1` (8 methods) -/

theorem anchoredDraggable2DState_inner_scopes_equiv (off vel delta : UInt64)
    (suspends : Bool) (hp : Ad2dHeap) :
    let hp' := { hp with anchoredDragSuspends := suspends }
    let jhBase : Jvm.JvmHeap Ad2dExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState"
            [("anchoredDragScope", .heapRef 1)],
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDragScope$1"
            [("this$0", .heapRef 0)],
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1$dragScope$1"
            [("this$0", .heapRef 0)],
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1"
            [("this$0", .heapRef 0), ("dragScope", .heapRef 2)]
        ] }
    (let jhInit : Jvm.JvmHeap Ad2dExt :=
        { objects := #[
            .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" [],
            .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDragScope$1" []
          ] }
      ∃ endSt,
        Jvm.runJvmRes ad2dHooks2 15 AnchoredDraggable2DState_anchoredDragScope_1_init_prog
          (initAd2dState [(0, .heapRef 1), (1, .heapRef 0)] hp jhInit) = some (.unit, endSt) ∧
        ad2dGetField? endSt.jvmHeap 1 "this$0" = some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 20 AnchoredDraggable2DState_anchoredDragScope_1_dragTo_prog
        (initAd2dState [(0, .heapRef 1), (1, .i64 off), (3, .i64 vel)] hp jhBase) = some (.unit, endSt) ∧
      endSt.heap.lastDragOffset = off ∧
      endSt.heap.lastDragVelocity = vel) ∧
    (let jhInit : Jvm.JvmHeap Ad2dExt :=
        { objects := #[
            .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" [],
            .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1$dragScope$1" []
          ] }
      ∃ endSt,
        Jvm.runJvmRes ad2dHooks2 15 AnchoredDraggable2DState_draggableState_1_dragScope_1_init_prog
          (initAd2dState [(0, .heapRef 1), (1, .heapRef 0)] hp jhInit) = some (.unit, endSt) ∧
        ad2dGetField? endSt.jvmHeap 1 "this$0" = some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 35 AnchoredDraggable2DState_draggableState_1_dragScope_1_dragBy_prog
        (initAd2dState [(0, .heapRef 2), (1, .i64 delta)] hp jhBase) = some (.unit, endSt) ∧
      endSt.heap.lastDragOffset = hp.deltaFn delta ∧
      endSt.heap.lastDragVelocity = 0) ∧
    (let jhInit : Jvm.JvmHeap Ad2dExt :=
        { objects := #[
            .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" [],
            .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1" []
          ] }
      ∃ endSt,
        Jvm.runJvmRes ad2dHooks2 25 AnchoredDraggable2DState_draggableState_1_init_prog
          (initAd2dState [(0, .heapRef 1), (1, .heapRef 0)] hp jhInit) = some (.unit, endSt) ∧
        ad2dGetField? endSt.jvmHeap 1 "this$0" = some (.heapRef 0) ∧
        ad2dGetField? endSt.jvmHeap 1 "dragScope" = some (.heapRef 2) ∧
        ad2dGetField? endSt.jvmHeap 2 "this$0" = some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 60 AnchoredDraggable2DState_draggableState_1_drag_prog
        (initAd2dState [(0, .heapRef 3), (1, .ext (.mutatePriority "Default")),
          (2, .ext (.callback "block")), (3, .ext .continuation)] hp' jhBase) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 15 AnchoredDraggable2DState_draggableState_1_dispatchRawDelta_prog
        (initAd2dState [(0, .heapRef 3), (1, .i64 delta)] hp jhBase) = some (.unit, endSt) ∧
      endSt.heap.rawDeltaOffset = delta) ∧
    Jvm.runJvm ad2dHooks2 10 AnchoredDraggable2DState_draggableState_1_access_getDragScope_p_prog
      (initAd2dState [(0, .heapRef 3)] hp jhBase) = some (.heapRef 2) := by
  cases suspends <;>
    refine ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl⟩, ?_, ⟨_, rfl, rfl⟩, rfl⟩ <;>
    jvm_prove

/-! ### `AnimateContentSizeKt` (5 methods) -/

/-- Exact `InvalidSize = IntSize(Int.MIN_VALUE, Int.MIN_VALUE)` packed bit pattern. -/
def invalidIntSizeBits : UInt64 := 0x8000000080000000

private theorem animateContentSize_isValid_step_0_to_3 (sz : UInt64) (hp : Ad2dHeap) (f : Nat) :
    let jh : Jvm.JvmHeap Ad2dExt :=
      { statics := [("com/alexvanyo/composelife/ui/util/AnimateContentSizeKt", "InvalidSize",
          .i64 invalidIntSizeBits)] }
    let st0 := initAd2dState [(0, .i64 sz)] hp jh
    Jvm.runJvmResFast ad2dHooks2 (f + 3) AnimateContentSizeKt_isValid_prog 0
      AnimateContentSizeKt_isValid_prog st0 =
    Jvm.runJvmResFast ad2dHooks2 f AnimateContentSizeKt_isValid_prog 3
      (AnimateContentSizeKt_isValid_prog.drop 3)
      ⟨3, [.bool (sz == invalidIntSizeBits)], st0.locals, jh, hp⟩ := rfl

theorem animateContentSize_clinit_and_validity_equiv (sz : UInt64) (hp : Ad2dHeap) :
    let jhAfterClinit : Jvm.JvmHeap Ad2dExt :=
      { statics := [("com/alexvanyo/composelife/ui/util/AnimateContentSizeKt", "InvalidSize",
          .i64 invalidIntSizeBits)] }
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 35 AnimateContentSizeKt_clinit_prog
        (initAd2dState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/AnimateContentSizeKt" "InvalidSize" =
        some (.i64 invalidIntSizeBits)) ∧
    Jvm.runJvm ad2dHooks2 10 AnimateContentSizeKt_getInvalidSize_prog
      (initAd2dState [] hp jhAfterClinit) = some (.i64 invalidIntSizeBits) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 15 AnimateContentSizeKt_isValid_prog
        (initAd2dState [(0, .i64 sz)] hp jhAfterClinit) =
        some (.i32 (if sz == invalidIntSizeBits then 0 else 1), endSt)) := by
  refine ⟨⟨_, rfl, rfl⟩, rfl, ?_⟩
  suffices hfast : ∃ endSt,
      Jvm.runJvmResFast ad2dHooks2 15 AnimateContentSizeKt_isValid_prog 0
        AnimateContentSizeKt_isValid_prog
        (initAd2dState [(0, .i64 sz)] hp
          { statics := [("com/alexvanyo/composelife/ui/util/AnimateContentSizeKt", "InvalidSize",
              .i64 invalidIntSizeBits)] }) =
      some (.i32 (if sz == invalidIntSizeBits then 0 else 1), endSt) by
    obtain ⟨endSt, h⟩ := hfast
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h⟩
  rw [show (15 : Nat) = 12 + 3 by rfl, animateContentSize_isValid_step_0_to_3 sz hp 12]
  cases h : (sz == invalidIntSizeBits) <;> exact ⟨_, rfl⟩

theorem animateContentSize_modifier_equiv (modTag specTag alignName : String)
    (dfltSpec dfltAlign dfltFin : Bool) (hp : Ad2dHeap) :
    let mask : UInt32 :=
      (if dfltSpec then 1 else 0) + (if dfltAlign then 2 else 0) + (if dfltFin then 4 else 0)
    let expSpec : Ad2dVal := .ext (.animationSpec (if dfltSpec then "springDefault" else specTag))
    let expAlign : Ad2dVal := .ext (.alignment (if dfltAlign then "TopStart" else alignName))
    let expFin : Ad2dVal := if dfltFin then .null else .ext (.callback "finished")
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 35 AnimateContentSizeKt_animateContentSize_prog
        (initAd2dState [(0, .ext (.modifier modTag)), (1, .ext (.animationSpec specTag)),
          (2, .ext (.alignment alignName)), (3, .ext (.callback "finished"))] hp {}) =
        some (.heapRef 1, endSt) ∧
      ad2dGetField? endSt.jvmHeap 1 "outer" = some (.ext (.modifier ("clipToBounds(" ++ modTag ++ ")"))) ∧
      ad2dGetField? endSt.jvmHeap 1 "inner" = some (.heapRef 0) ∧
      ad2dGetField? endSt.jvmHeap 0 "animationSpec" = some (.ext (.animationSpec specTag)) ∧
      ad2dGetField? endSt.jvmHeap 0 "alignment" = some (.ext (.alignment alignName)) ∧
      ad2dGetField? endSt.jvmHeap 0 "finishedListener" = some (.ext (.callback "finished"))) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dHooks2 50 AnimateContentSizeKt_animateContentSize_default_prog
        (initAd2dState [(0, .ext (.modifier modTag)), (1, .ext (.animationSpec specTag)),
          (2, .ext (.alignment alignName)), (3, .ext (.callback "finished")),
          (4, .i32 mask), (5, .null)] hp {}) =
        some (.heapRef 1, endSt) ∧
      ad2dGetField? endSt.jvmHeap 1 "outer" = some (.ext (.modifier ("clipToBounds(" ++ modTag ++ ")"))) ∧
      ad2dGetField? endSt.jvmHeap 0 "animationSpec" = some expSpec ∧
      ad2dGetField? endSt.jvmHeap 0 "alignment" = some expAlign ∧
      ad2dGetField? endSt.jvmHeap 0 "finishedListener" = some expFin) := by
  cases dfltSpec <;> cases dfltAlign <;> cases dfltFin <;>
    exact ⟨⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl⟩⟩

end UiCommon.KotlinJvmVerification

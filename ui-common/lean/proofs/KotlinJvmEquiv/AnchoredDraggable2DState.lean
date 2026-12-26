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

/-! ### Self-Contained Semantics & Hooks for `AnchoredDraggable2DState` and Coroutine Inner Classes -/

/-- Exact `Offset.Unspecified` packed 64-bit representation (`0x7fc000007fc00000`). -/
private def ad2sUnspecifiedOffset : UInt64 := 9205357640488583168

/-- Exact `Offset.isSpecified` bitmask (`0x7fffffff7fffffff`). -/
private def ad2sSpecifiedMask : UInt64 := 9223372034707292159

/-- Exact `0.5f` threshold used in `anchoredDrag` finally cleanup (`0x3f000000`). -/
private def ad2sHalfF32 : Float32 := Float32.ofBits 1056964608

/-- Exact `Offset.isSpecified` predicate matching Compose's inline bitmask check. -/
private def ad2sIsSpecified (bits : UInt64) : Bool :=
  (bits &&& ad2sSpecifiedMask) != ad2sUnspecifiedOffset

/-- Sign-extension of `UInt32` to `UInt64` matching JVM `i2l`. -/
private def ad2sSignExt32To64 (x : UInt32) : UInt64 :=
  UInt64.ofBitVec (x.toBitVec.signExtend 64)

/-- Exact packed `Offset(velocity.x, velocity.y)` bit pattern produced by `computeTarget`. -/
private def ad2sVelToOffset (vel : UInt64) : UInt64 :=
  let xb := (Float32.ofBits (vel >>> 32).toUInt32).toBits
  let yb := (Float32.ofBits vel.toUInt32).toBits
  (ad2sSignExt32To64 xb <<< 32) ||| (ad2sSignExt32To64 yb &&& 4294967295)

/-- Minimal domain extension for `AnchoredDraggable2DState` and its coroutine inner classes. -/
private inductive Ad2sExt where
  | unitObj
  | coroutineSuspended
  | offsetCompanion
  | velocityCompanion
  | mutatePriority (tag : String)
  | animationSpec (tag : String)
  | decaySpec
  | offsetConverter
  | boxedOffset (bits : UInt64)
  | boxedVelocity (bits : UInt64)
  | anchors (id : UInt32)
  | fn0 (tag : String)
  | fn1 (tag : String)
  | fn2 (tag : String)
  | fn3 (tag : String)
  | fn4 (tag : String)
  | continuation
  | dragScope
  deriving Inhabited

private abbrev Ad2sVal := Jvm.JvmVal Ad2sExt

/-- Domain heap modeling Compose anchors, offset arithmetic, mutex locking, and coroutine effects. -/
private structure Ad2sHeap where
  closestAnchorFn : UInt32 → UInt64 → Ad2sVal := fun _ _ => .null
  positionOfFn : UInt32 → Ad2sVal → UInt64 := fun _ _ => ad2sUnspecifiedOffset
  hasPositionForFn : UInt32 → Ad2sVal → Bool := fun _ _ => false
  offsetPlusFn : UInt64 → UInt64 → UInt64 := fun a b => a + b
  offsetMinusFn : UInt64 → UInt64 → UInt64 := fun a b => a - b
  distanceSqFn : UInt64 → Float32 := fun _ => Float32.ofBits 0
  decayTargetFn : UInt64 → UInt64 → UInt64 := fun off _ => off
  confirmResult : Bool := true
  mutexLocked : Bool := false
  unlockCount : Nat := 0
  mutateCalls : Nat := 0
  mutateSuspends : Bool := false
  restartableSuspends : Bool := false
  restartableCalls : Nat := 0
  animateToSuspends : Bool := false
  lastAnimateToTarget : Ad2sVal := .null
  lastAnimateToVel : UInt64 := 0
  drag2BlockSuspends : Bool := false
  drag2BlockCalls : Nat := 0
  lastDragToOffset : UInt64 := 0
  lastDragToVel : UInt64 := 0
  dragToCalls : Nat := 0
  lastDecayInitOff : UInt64 := 0
  lastDecayVelOff : UInt64 := 0
  lastClosestQueryOff : UInt64 := 0
  deriving Inhabited

private abbrev Ad2sState := Jvm.JvmState Ad2sExt Ad2sHeap

private def initAd2sState (slots : List (Nat × Ad2sVal))
    (hp : Ad2sHeap := {}) (jh : Jvm.JvmHeap Ad2sExt := {}) : Ad2sState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def ad2sIsSubtype (sub sup : String) : Bool :=
  Jvm.defaultClassIsSubtypeOf sub sup ||
  match sub, sup with
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1",
    "androidx/compose/foundation/gestures/Draggable2DState" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDragScope$1",
    "com/alexvanyo/composelife/ui/util/AnchoredDrag2DScope" => true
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
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1$drag$2",
    "kotlin/coroutines/Continuation" => true
  | "androidx/compose/runtime/MutableState",
    "androidx/compose/runtime/State" => true
  | "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D",
    "com/alexvanyo/composelife/ui/util/DraggableAnchors2D" => true
  | _, _ => false

private def ad2sBeqExt : Ad2sExt → Ad2sExt → Bool
  | .anchors a, .anchors b => a == b
  | .unitObj, .unitObj => true
  | .coroutineSuspended, .coroutineSuspended => true
  | .mutatePriority a, .mutatePriority b => a == b
  | .animationSpec a, .animationSpec b => a == b
  | .boxedOffset a, .boxedOffset b => a == b
  | .boxedVelocity a, .boxedVelocity b => a == b
  | _, _ => false

private def ad2sBeqRefExt : Ad2sExt → Ad2sExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .unitObj, .unitObj => some true
  | .unitObj, .coroutineSuspended => some false
  | .coroutineSuspended, .unitObj => some false
  | _, _ => none

private def ad2sExtDisjointFromHeap : Ad2sExt → Bool
  | .coroutineSuspended | .unitObj => true
  | _ => false

private def ad2sNewClassFields (cls : String) : List (String × Ad2sVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$1" =>
    [("label", .i32 0), ("result", .null)]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2" =>
    [("label", .i32 0)]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$3" =>
    [("label", .i32 0), ("result", .null)]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4" =>
    [("label", .i32 0)]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1$drag$2" =>
    [("label", .i32 0), ("L$0", .null)]
  | _ => []

/-- Standard initialized heap layout for an `AnchoredDraggable2DState` instance at address `0`. -/
private def mkAd2sStateHeap
    (curVal : Ad2sVal := .str "A")
    (targetVal : Ad2sVal := .str "A")
    (closestVal : Ad2sVal := .str "A")
    (offBits : UInt64 := ad2sUnspecifiedOffset)
    (velBits : UInt64 := 0)
    (dragTargetVal : Ad2sVal := .null)
    (anchorsId : UInt32 := 1)
    (specTag : String := "spring")
    (confirmTag : String := "confirm")
    (extraObjs : Array (Jvm.HeapObj Ad2sExt) := #[]) : Jvm.JvmHeap Ad2sExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState"
        [("animationSpec", .ext (.animationSpec specTag)),
         ("confirmValueChange", .ext (.fn1 confirmTag)),
         ("dragMutex", .heapRef 1),
         ("draggableState", .heapRef 2),
         ("currentValue$delegate", .heapRef 3),
         ("targetValue$delegate", .heapRef 4),
         ("closestValue$delegate", .heapRef 5),
         ("offset$delegate", .heapRef 6),
         ("lastVelocity$delegate", .heapRef 7),
         ("dragTarget$delegate", .heapRef 8),
         ("anchors$delegate", .heapRef 9),
         ("anchoredDragScope", .heapRef 10)],
      .instance "androidx/compose/foundation/MutatorMutex" [],
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1"
        [("this$0", .heapRef 0)],
      .instance "androidx/compose/runtime/MutableState" [("value", curVal)],
      .instance "androidx/compose/runtime/State" [("value", targetVal)],
      .instance "androidx/compose/runtime/State" [("value", closestVal)],
      .instance "androidx/compose/runtime/MutableState" [("value", .ext (.boxedOffset offBits))],
      .instance "androidx/compose/runtime/MutableState" [("value", .ext (.boxedVelocity velBits))],
      .instance "androidx/compose/runtime/MutableState" [("value", dragTargetVal)],
      .instance "androidx/compose/runtime/MutableState" [("value", .ext (.anchors anchorsId))],
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDragScope$1"
        [("this$0", .heapRef 0)]
    ] ++ extraObjs }

/-- Level 0 hooks: external JDK/Kotlin/Compose runtime primitives and non-`AnchoredDraggable2DState` helpers. -/
private def ad2sHooks0 : Jvm.JvmHooks Ad2sExt Ad2sHeap where
  beqExt := ad2sBeqExt
  beqRefExt := ad2sBeqRefExt
  extDisjointFromHeap := ad2sExtDisjointFromHeap
  isSubtypeOf := ad2sIsSubtype
  checkCast cls v :=
    match cls, v with
    | "androidx/compose/foundation/MutatePriority", .ext (.mutatePriority _) => some v
    | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => some v
    | "androidx/compose/ui/unit/Velocity", .ext (.boxedVelocity _) => some v
    | "com/alexvanyo/composelife/ui/util/DraggableAnchors2D", .ext (.anchors _) => some v
    | "com/alexvanyo/composelife/ui/util/AnchoredDrag2DScope", .ext .dragScope => some v
    | "kotlin/coroutines/Continuation", .ext .continuation => some v
    | "kotlin/jvm/functions/Function1", .ext (.fn1 _) => some v
    | "kotlin/jvm/functions/Function2", .ext (.fn2 _) => some v
    | "kotlin/jvm/functions/Function3", .ext (.fn3 _) => some v
    | "kotlin/jvm/functions/Function4", .ext (.fn4 _) => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "androidx/compose/ui/geometry/Offset", "Companion" => some (.ext .offsetCompanion)
    | "androidx/compose/ui/unit/Velocity", "Companion" => some (.ext .velocityCompanion)
    | "androidx/compose/foundation/MutatePriority", "Default" => some (.ext (.mutatePriority "Default"))
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls (ad2sNewClassFields cls))
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind _bsmArg desc :=
    if bsmKind == "LambdaMetafactory" then
      if desc.startsWith "()" then
        Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.fn1 "defaultConfirm"))
      else
        Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.fn0 "stateFn0"))
    else .inr none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "androidx/compose/foundation/MutatorMutex", "<init>", "()V", recv :: rest =>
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
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1", "<init>",
        "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;)V",
        stateV :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "this$0" stateV
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDragScope$1", "<init>",
        "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;)V",
        stateV :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "this$0" stateV
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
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
      | "java/lang/Long", "valueOf", "(J)Ljava/lang/Long;", .i64 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedLong v :: rest })
      | "androidx/compose/runtime/SnapshotStateKt", "mutableStateOf$default",
          "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;",
          _ :: _ :: _ :: initVal :: rest =>
        let (addr, h') := st.jvmHeap.allocFast
          (.instance "androidx/compose/runtime/MutableState" [("value", initVal)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | "androidx/compose/runtime/SnapshotStateKt", "derivedStateOf",
          "(Lkotlin/jvm/functions/Function0;)Landroidx/compose/runtime/State;",
          calcFn :: rest =>
        let (addr, h') := st.jvmHeap.allocFast
          (.instance "androidx/compose/runtime/State" [("calc", calcFn), ("value", .null)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | "androidx/compose/ui/geometry/Offset", "box-impl",
          "(J)Landroidx/compose/ui/geometry/Offset;", .i64 bits :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset bits) :: rest })
      | "androidx/compose/ui/geometry/Offset", "constructor-impl", "(J)J", .i64 bits :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
      | "androidx/compose/ui/geometry/Offset", "equals-impl0", "(JJ)Z",
          .i64 b :: .i64 a :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .bool (a == b) :: rest })
      | "androidx/compose/ui/geometry/Offset", "plus-MK-Hz9U", "(JJ)J",
          .i64 b :: .i64 a :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.offsetPlusFn a b) :: rest })
      | "androidx/compose/ui/geometry/Offset", "minus-MK-Hz9U", "(JJ)J",
          .i64 b :: .i64 a :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.offsetMinusFn a b) :: rest })
      | "androidx/compose/ui/geometry/Offset", "getDistanceSquared-impl", "(J)F",
          .i64 bits :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (st.heap.distanceSqFn bits) :: rest })
      | "androidx/compose/ui/unit/Velocity", "box-impl",
          "(J)Landroidx/compose/ui/unit/Velocity;", .i64 bits :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedVelocity bits) :: rest })
      | "androidx/compose/ui/unit/Velocity", "getX-impl", "(J)F", .i64 bits :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (Float32.ofBits (bits >>> 32).toUInt32) :: rest })
      | "androidx/compose/ui/unit/Velocity", "getY-impl", "(J)F", .i64 bits :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (Float32.ofBits bits.toUInt32) :: rest })
      | "androidx/compose/animation/core/DecayAnimationSpecKt", "exponentialDecay$default",
          "(FFILjava/lang/Object;)Landroidx/compose/animation/core/DecayAnimationSpec;",
          _ :: _ :: _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .decaySpec :: rest })
      | "androidx/compose/animation/core/VectorConvertersKt", "getVectorConverter",
          "(Landroidx/compose/ui/geometry/Offset$Companion;)Landroidx/compose/animation/core/TwoWayConverter;",
          .ext .offsetCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .offsetConverter :: rest })
      | "androidx/compose/animation/core/DecayAnimationSpecKt", "calculateTargetValue",
          "(Landroidx/compose/animation/core/DecayAnimationSpec;Landroidx/compose/animation/core/TwoWayConverter;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
          .ext (.boxedOffset velOff) :: .ext (.boxedOffset initOff) :: .ext .offsetConverter :: .ext .decaySpec :: rest =>
        let hp' := { st.heap with lastDecayInitOff := initOff, lastDecayVelOff := velOff }
        let outOff := st.heap.decayTargetFn initOff velOff
        .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset outOff) :: rest, heap := hp' })
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt", "access$emptyDraggableAnchors",
          "()Lcom/alexvanyo/composelife/ui/util/MapDraggableAnchors2D;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.anchors 0) :: rest })
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt", "access$restartable",
          "(Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: _blk :: _inputs :: rest =>
        let ret : Ad2sVal := if st.heap.restartableSuspends then .ext .coroutineSuspended else .ext .unitObj
        let hp' := { st.heap with restartableCalls := st.heap.restartableCalls + 1 }
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt", "animateTo-ZYB5eno",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Ljava/lang/Object;JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: .i64 vel :: tgt :: recv :: rest =>
        if recv.isRef && !recv.isNull then
          let ret : Ad2sVal := if st.heap.animateToSuspends then .ext .coroutineSuspended else .ext .unitObj
          let hp' := { st.heap with lastAnimateToTarget := tgt, lastAnimateToVel := vel }
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
        else .inr none
      | "com/alexvanyo/composelife/ui/util/AnchoredDrag2DScope", "dragTo-KzKsnYA$default",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDrag2DScope;JJILjava/lang/Object;)V",
          _superArg :: mask :: .i64 vel :: .i64 off :: recv :: rest =>
        if recv.isRef && !recv.isNull then
          let effVel := match mask.asI32? with
            | some m => if (m &&& 2) != 0 then 0 else vel
            | none => vel
          let hp' := { st.heap with
            lastDragToOffset := off, lastDragToVel := effVel,
            dragToCalls := st.heap.dragToCalls + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        else .inr none
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1",
          "access$getDragScope$p",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1;)Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1$dragScope$1;",
          recv :: rest =>
        match st.jvmHeap.readField? recv "dragScope" with
        | some scopeV => .inl (some { st with pc := st.pc + 1, stack := scopeV :: rest })
        | none => .inr none
      | "kotlin/TuplesKt", "to", "(Ljava/lang/Object;Ljava/lang/Object;)Lkotlin/Pair;",
          b :: a :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
      | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/geometry/Offset$Companion", "getUnspecified-F1C5BW0", "()J",
        .ext .offsetCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 ad2sUnspecifiedOffset :: rest })
    | "androidx/compose/ui/geometry/Offset$Companion", "getZero-F1C5BW0", "()J",
        .ext .offsetCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
    | "androidx/compose/ui/geometry/Offset", "unbox-impl", "()J",
        .ext (.boxedOffset bits) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
    | "androidx/compose/ui/unit/Velocity$Companion", "getZero-9UxMQ8M", "()J",
        .ext .velocityCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
    | "androidx/compose/ui/unit/Velocity", "unbox-impl", "()J",
        .ext (.boxedVelocity bits) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
    | "androidx/compose/foundation/MutatorMutex", "tryLock", "()Z", recv :: rest =>
      if recv.isRef && !recv.isNull then
        if st.heap.mutexLocked then
          .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
        else
          let hp' := { st.heap with mutexLocked := true }
          .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := hp' })
      else .inr none
    | "androidx/compose/foundation/MutatorMutex", "unlock", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        let hp' := { st.heap with mutexLocked := false, unlockCount := st.heap.unlockCount + 1 }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      else .inr none
    | "androidx/compose/foundation/MutatorMutex", "mutate",
        "(Landroidx/compose/foundation/MutatePriority;Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _fn1 :: _prio :: recv :: rest =>
      if recv.isRef && !recv.isNull then
        let ret : Ad2sVal := if st.heap.mutateSuspends then .ext .coroutineSuspended else .ext .unitObj
        let hp' := { st.heap with mutateCalls := st.heap.mutateCalls + 1 }
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
      else .inr none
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
      let hp' := { st.heap with lastClosestQueryOff := off }
      .inl (some { st with pc := st.pc + 1, stack := st.heap.closestAnchorFn id off :: rest, heap := hp' })
    | "com/alexvanyo/composelife/ui/util/DraggableAnchors2D", "positionOf-tuRUvjQ",
        "(Ljava/lang/Object;)J", v :: .ext (.anchors id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.positionOfFn id v) :: rest })
    | "com/alexvanyo/composelife/ui/util/DraggableAnchors2D", "hasPositionFor",
        "(Ljava/lang/Object;)Z", v :: .ext (.anchors id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool (st.heap.hasPositionForFn id v) :: rest })
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        _arg :: .ext (.fn1 _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool st.heap.confirmResult :: rest })
    | "kotlin/jvm/functions/Function2", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        _cont :: _scope :: .ext (.fn2 _) :: rest =>
      let ret : Ad2sVal := if st.heap.drag2BlockSuspends then .ext .coroutineSuspended else .ext .unitObj
      let hp' := { st.heap with drag2BlockCalls := st.heap.drag2BlockCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | _, _, _, _ => .inr none

/-- Helper to run a lifted void callee via `runJvmResFast` and advance the caller PC. -/
private def ad2sCallVoid (hooks : Jvm.JvmHooks Ad2sExt Ad2sHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × Ad2sVal))
    (st : Ad2sState) (rest : List Ad2sVal) : Option Ad2sState ⊕ Option Ad2sVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (initAd2sState slots st.heap st.jvmHeap) with
  | some (_, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

/-- Helper to run a lifted value-returning callee via `runJvmResFast` and push its result. -/
private def ad2sCallVal (hooks : Jvm.JvmHooks Ad2sExt Ad2sHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × Ad2sVal))
    (st : Ad2sState) (rest : List Ad2sVal) : Option Ad2sState ⊕ Option Ad2sVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (initAd2sState slots st.heap st.jvmHeap) with
  | some (res, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

/-- Level 1 hooks: dispatch leaf lifted methods of `AnchoredDraggable2DState` and its coroutine classes. -/
private def ad2sHooks1 : Jvm.JvmHooks Ad2sExt Ad2sHeap :=
  { ad2sHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "setCurrentValue",
          "(Ljava/lang/Object;)V", v :: recv :: rest =>
        ad2sCallVoid ad2sHooks0 25 AnchoredDraggable2DState_setCurrentValue_prog [(0, recv), (1, v)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "setOffset-k-4lQ0M",
          "(J)V", v :: recv :: rest =>
        ad2sCallVoid ad2sHooks0 25 AnchoredDraggable2DState_setOffset_prog [(0, recv), (1, v)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "setLastVelocity-TH1AsA0",
          "(J)V", v :: recv :: rest =>
        ad2sCallVoid ad2sHooks0 25 AnchoredDraggable2DState_setLastVelocity_prog [(0, recv), (1, v)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "getDragTarget",
          "()Ljava/lang/Object;", recv :: rest =>
        ad2sCallVal ad2sHooks0 25 AnchoredDraggable2DState_getDragTarget_prog [(0, recv)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "setDragTarget",
          "(Ljava/lang/Object;)V", v :: recv :: rest =>
        ad2sCallVoid ad2sHooks0 25 AnchoredDraggable2DState_setDragTarget_prog [(0, recv), (1, v)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "setAnchors",
          "(Lcom/alexvanyo/composelife/ui/util/DraggableAnchors2D;)V", v :: recv :: rest =>
        ad2sCallVoid ad2sHooks0 25 AnchoredDraggable2DState_setAnchors_prog [(0, recv), (1, v)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$1", "<init>",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Lkotlin/coroutines/Continuation;)V",
          cont :: stateV :: recv :: rest =>
        ad2sCallVoid ad2sHooks0 15 AnchoredDraggable2DState_anchoredDrag_1_init_prog
          [(0, recv), (1, stateV), (2, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2", "<init>",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Lkotlin/jvm/functions/Function3;Lkotlin/coroutines/Continuation;)V",
          cont :: blk :: stateV :: recv :: rest =>
        ad2sCallVoid ad2sHooks0 20 AnchoredDraggable2DState_anchoredDrag_2_init_prog
          [(0, recv), (1, stateV), (2, blk), (3, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$3", "<init>",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Lkotlin/coroutines/Continuation;)V",
          cont :: stateV :: recv :: rest =>
        ad2sCallVoid ad2sHooks0 15 AnchoredDraggable2DState_anchoredDrag_3_init_prog
          [(0, recv), (1, stateV), (2, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4", "<init>",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Ljava/lang/Object;Lkotlin/jvm/functions/Function4;Lkotlin/coroutines/Continuation;)V",
          cont :: blk :: tgt :: stateV :: recv :: rest =>
        ad2sCallVoid ad2sHooks0 25 AnchoredDraggable2DState_anchoredDrag_4_init_prog
          [(0, recv), (1, stateV), (2, tgt), (3, blk), (4, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1$drag$2", "<init>",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)V",
          cont :: blk :: ds :: recv :: rest =>
        ad2sCallVoid ad2sHooks0 20 AnchoredDraggable2DState_draggableState_1_drag_2_init_prog
          [(0, recv), (1, ds), (2, blk), (3, cont)] st rest
      | _, _, _, _ => ad2sHooks0.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "access$setDragTarget",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Ljava/lang/Object;)V",
          v :: recv :: rest =>
        ad2sCallVoid ad2sHooks0 25 AnchoredDraggable2DState_setDragTarget_prog [(0, recv), (1, v)] st rest
      | _, _, _, _ => ad2sHooks0.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "getCurrentValue",
          "()Ljava/lang/Object;", recv :: rest =>
        ad2sCallVal ad2sHooks0 25 AnchoredDraggable2DState_getCurrentValue_prog [(0, recv)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "getTargetValue",
          "()Ljava/lang/Object;", recv :: rest =>
        ad2sCallVal ad2sHooks0 25 AnchoredDraggable2DState_getTargetValue_prog [(0, recv)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "getOffset-F1C5BW0",
          "()J", recv :: rest =>
        ad2sCallVal ad2sHooks0 25 AnchoredDraggable2DState_getOffset_prog [(0, recv)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "getAnchors",
          "()Lcom/alexvanyo/composelife/ui/util/DraggableAnchors2D;", recv :: rest =>
        ad2sCallVal ad2sHooks0 25 AnchoredDraggable2DState_getAnchors_prog [(0, recv)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1$drag$2",
          "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: recv :: rest =>
        ad2sCallVal ad2sHooks0 65 AnchoredDraggable2DState_draggableState_1_drag_2_invokeSuspend_prog
          [(0, recv), (1, arg)] st rest
      | _, _, _, _ => ad2sHooks0.stepInvokeVirtual st cls method desc }

/-- Level 2 hooks: dispatch mid-level lifted methods that invoke Level 1 callees. -/
private def ad2sHooks2 : Jvm.JvmHooks Ad2sExt Ad2sHeap :=
  { ad2sHooks1 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "<init>",
          "(Ljava/lang/Object;Landroidx/compose/animation/core/AnimationSpec;Lkotlin/jvm/functions/Function1;)V",
          confirmFn :: animSpec :: initVal :: recv :: rest =>
        ad2sCallVoid ad2sHooks1 120 AnchoredDraggable2DState_init_prog
          [(0, recv), (1, initVal), (2, animSpec), (3, confirmFn)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "computeTarget-3co4OG8",
          "(JLjava/lang/Object;J)Ljava/lang/Object;", vel :: curVal :: off :: recv :: rest =>
        ad2sCallVal ad2sHooks1 80 AnchoredDraggable2DState_computeTarget_prog
          [(0, recv), (1, off), (3, curVal), (4, vel)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState",
          "computeTargetWithoutThresholds-3MmeM6k", "(JLjava/lang/Object;)Ljava/lang/Object;",
          curVal :: off :: recv :: rest =>
        ad2sCallVal ad2sHooks1 60 AnchoredDraggable2DState_computeTargetWithoutThresholds_prog
          [(0, recv), (1, off), (3, curVal)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "trySnapTo",
          "(Ljava/lang/Object;)Z", tgt :: recv :: rest =>
        match Jvm.runJvmResWithHandlersFast ad2sHooks1 AnchoredDraggable2DState_trySnapTo_handlers
            (fun _ _ => none) 80 AnchoredDraggable2DState_trySnapTo_prog 0
            AnchoredDraggable2DState_trySnapTo_prog
            (initAd2sState [(0, recv), (1, tgt)] st.heap st.jvmHeap) with
        | some (.returned res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | _ => .inr none
      | _, _, _, _ => ad2sHooks1.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "requireOffset-F1C5BW0",
          "()J", recv :: rest =>
        ad2sCallVal ad2sHooks1 40 AnchoredDraggable2DState_requireOffset_prog [(0, recv)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState",
          "newOffsetForDelta-MK-Hz9U$ComposeLife_ui_common", "(J)J", delta :: recv :: rest =>
        ad2sCallVal ad2sHooks1 40 AnchoredDraggable2DState_newOffsetForDelta_MK_Hz9U_ComposeLife_ui_common_prog
          [(0, recv), (1, delta)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2", "create",
          "(Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;", cont :: recv :: rest =>
        ad2sCallVal ad2sHooks1 25 AnchoredDraggable2DState_anchoredDrag_2_create_prog
          [(0, recv), (1, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2", "invokeSuspend",
          "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: recv :: rest =>
        ad2sCallVal ad2sHooks1 60 AnchoredDraggable2DState_anchoredDrag_2_invokeSuspend_prog
          [(0, recv), (1, arg)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4", "create",
          "(Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;", cont :: recv :: rest =>
        ad2sCallVal ad2sHooks1 25 AnchoredDraggable2DState_anchoredDrag_4_create_prog
          [(0, recv), (1, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4", "invokeSuspend",
          "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: recv :: rest =>
        ad2sCallVal ad2sHooks1 65 AnchoredDraggable2DState_anchoredDrag_4_invokeSuspend_prog
          [(0, recv), (1, arg)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1$drag$2",
          "invoke",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDrag2DScope;Lcom/alexvanyo/composelife/ui/util/DraggableAnchors2D;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: anch :: scope :: recv :: rest =>
        ad2sCallVal ad2sHooks1 35 AnchoredDraggable2DState_draggableState_1_drag_2_invoke_prog
          [(0, recv), (1, scope), (2, anch), (3, cont)] st rest
      | _, _, _, _ => ad2sHooks1.stepInvokeVirtual st cls method desc }

/-- Level 3 hooks: dispatch top-level callers (`init_3 -> init_2`, `updateAnchors_default -> updateAnchors`,
    `anchoredDrag_default* -> anchoredDrag*`, `anchoredDrag$1/$3.invokeSuspend -> anchoredDrag*`,
    `anchoredDrag$2/$4.invoke_1 -> invoke`). -/
private def ad2sHooks3 : Jvm.JvmHooks Ad2sExt Ad2sHeap :=
  { ad2sHooks2 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "<init>",
          "(Ljava/lang/Object;Lcom/alexvanyo/composelife/ui/util/DraggableAnchors2D;Landroidx/compose/animation/core/AnimationSpec;Lkotlin/jvm/functions/Function1;)V",
          confirmFn :: animSpec :: anch :: initVal :: recv :: rest =>
        ad2sCallVoid ad2sHooks2 40 AnchoredDraggable2DState_init_2_prog
          [(0, recv), (1, initVal), (2, anch), (3, animSpec), (4, confirmFn)] st rest
      | _, _, _, _ => ad2sHooks2.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "updateAnchors",
          "(Lcom/alexvanyo/composelife/ui/util/DraggableAnchors2D;Ljava/lang/Object;)V",
          newTgt :: newAnch :: recv :: rest =>
        ad2sCallVoid ad2sHooks2 40 AnchoredDraggable2DState_updateAnchors_prog
          [(0, recv), (1, newAnch), (2, newTgt)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "anchoredDrag",
          "(Landroidx/compose/foundation/MutatePriority;Lkotlin/jvm/functions/Function3;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: blk :: prio :: recv :: rest =>
        match Jvm.runJvmResWithHandlersFast ad2sHooks2 AnchoredDraggable2DState_anchoredDrag_handlers
            (fun _ _ => none) 120 AnchoredDraggable2DState_anchoredDrag_prog 0
            AnchoredDraggable2DState_anchoredDrag_prog
            (initAd2sState [(0, recv), (1, prio), (2, blk), (3, cont)] st.heap st.jvmHeap) with
        | some (.returned res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "anchoredDrag",
          "(Ljava/lang/Object;Landroidx/compose/foundation/MutatePriority;Lkotlin/jvm/functions/Function4;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: blk :: prio :: tgt :: recv :: rest =>
        match Jvm.runJvmResWithHandlersFast ad2sHooks2 AnchoredDraggable2DState_anchoredDrag_1_handlers
            (fun _ _ => none) 140 AnchoredDraggable2DState_anchoredDrag_1_prog 0
            AnchoredDraggable2DState_anchoredDrag_1_prog
            (initAd2sState [(0, recv), (1, tgt), (2, prio), (3, blk), (4, cont)] st.heap st.jvmHeap) with
        | some (.returned res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2", "invoke",
          "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;", cont :: recv :: rest =>
        ad2sCallVal ad2sHooks2 25 AnchoredDraggable2DState_anchoredDrag_2_invoke_prog
          [(0, recv), (1, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4", "invoke",
          "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;", cont :: recv :: rest =>
        ad2sCallVal ad2sHooks2 25 AnchoredDraggable2DState_anchoredDrag_4_invoke_prog
          [(0, recv), (1, cont)] st rest
      | _, _, _, _ => ad2sHooks2.stepInvokeVirtual st cls method desc }

/-! ### Section 1: `<clinit>`, Constructors, & Default Confirm Lambdas (7 programs) -/

theorem anchoredDraggable2DState_clinit_and_default_lambdas_equiv (arg : Ad2sVal) (hp : Ad2sHeap) :
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 20 AnchoredDraggable2DState_clinit_prog
        (initAd2sState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" "Companion" =
        some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 10 AnchoredDraggable2DState__init__lambda_0_prog
        (initAd2sState [(0, arg)] hp {}) = some (.i32 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 10 AnchoredDraggable2DState__init__lambda_1_prog
        (initAd2sState [(0, arg)] hp {}) = some (.i32 1, endSt)) := by
  jvm_prove

theorem anchoredDraggable2DState_init_3arg_equiv (initVal : String) (specTag confirmTag : String)
    (useDefaultConfirm : Bool) (hp : Ad2sHeap) :
    let jh0 : Jvm.JvmHeap Ad2sExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" []] }
    let mask : UInt32 := if useDefaultConfirm then 4 else 0
    let expConfirm : Ad2sVal :=
      if useDefaultConfirm then .ext (.fn1 "defaultConfirm") else .ext (.fn1 confirmTag)
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 120 AnchoredDraggable2DState_init_prog
        (initAd2sState [(0, .heapRef 0), (1, .str initVal),
          (2, .ext (.animationSpec specTag)), (3, .ext (.fn1 confirmTag))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "animationSpec" = some (.ext (.animationSpec specTag)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "confirmValueChange" = some (.ext (.fn1 confirmTag)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.str initVal) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "value" = some (.ext (.boxedOffset ad2sUnspecifiedOffset)) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "value" = some (.ext (.boxedVelocity 0)) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "value" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef 9) "value" = some (.ext (.anchors 0))) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks2 30 AnchoredDraggable2DState_init_1_prog
        (initAd2sState [(0, .heapRef 0), (1, .str initVal),
          (2, .ext (.animationSpec specTag)), (3, .ext (.fn1 confirmTag)),
          (4, .i32 mask), (5, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "confirmValueChange" = some expConfirm ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.str initVal)) := by
  refine ⟨by jvm_prove, ?_⟩
  cases useDefaultConfirm <;> jvm_prove

theorem anchoredDraggable2DState_init_4arg_equiv (initVal specTag confirmTag : String)
    (anchorsId : UInt32) (snapSpecified useDefaultConfirm : Bool) (hp : Ad2sHeap) :
    let snapPos : UInt64 := if snapSpecified then 12345 else ad2sUnspecifiedOffset
    let hp' := { hp with
      mutexLocked := false,
      positionOfFn := fun _ _ => snapPos }
    let jh0 : Jvm.JvmHeap Ad2sExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" []] }
    let mask : UInt32 := if useDefaultConfirm then 8 else 0
    let expConfirm : Ad2sVal :=
      if useDefaultConfirm then .ext (.fn1 "defaultConfirm") else .ext (.fn1 confirmTag)
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks2 40 AnchoredDraggable2DState_init_2_prog
        (initAd2sState [(0, .heapRef 0), (1, .str initVal), (2, .ext (.anchors anchorsId)),
          (3, .ext (.animationSpec specTag)), (4, .ext (.fn1 confirmTag))] hp' jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "confirmValueChange" = some (.ext (.fn1 confirmTag)) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "value" = some (.ext (.anchors anchorsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.str initVal) ∧
      endSt.heap.dragToCalls = (if snapSpecified then hp.dragToCalls + 1 else hp.dragToCalls) ∧
      endSt.heap.unlockCount = hp.unlockCount + 1) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks3 30 AnchoredDraggable2DState_init_3_prog
        (initAd2sState [(0, .heapRef 0), (1, .str initVal), (2, .ext (.anchors anchorsId)),
          (3, .ext (.animationSpec specTag)), (4, .ext (.fn1 confirmTag)),
          (5, .i32 mask), (6, .null)] hp' jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "confirmValueChange" = some expConfirm ∧
      endSt.jvmHeap.readField? (.heapRef 9) "value" = some (.ext (.anchors anchorsId)) ∧
      endSt.heap.dragToCalls = (if snapSpecified then hp.dragToCalls + 1 else hp.dragToCalls) ∧
      endSt.heap.unlockCount = hp.unlockCount + 1) := by
  refine ⟨?_, ?_⟩
  · cases snapSpecified <;> jvm_prove
  · cases snapSpecified <;> cases useDefaultConfirm <;> jvm_prove

/-! ### Section 2: Direct Field Getters, Annotations Stub, & `access$*` Bridges (8 programs) -/

theorem anchoredDraggable2DState_accessors_and_bridges_equiv
    (specTag confirmTag newDragTarget : String) (newOff newVel : UInt64) (hp : Ad2sHeap) :
    let jh := mkAd2sStateHeap (specTag := specTag) (confirmTag := confirmTag)
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 10 AnchoredDraggable2DState_getAnimationSpec_prog
        (initAd2sState [(0, .heapRef 0)] hp jh) = some (.ext (.animationSpec specTag), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 10 AnchoredDraggable2DState_getConfirmValueChange_ComposeLife_ui_common_prog
        (initAd2sState [(0, .heapRef 0)] hp jh) = some (.ext (.fn1 confirmTag), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 10 AnchoredDraggable2DState_getDraggableState_ComposeLife_ui_common_prog
        (initAd2sState [(0, .heapRef 0)] hp jh) = some (.heapRef 2, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 5 AnchoredDraggable2DState_getDraggableState_ComposeLife_ui_common_annotations_prog
        (initAd2sState [] hp jh) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 10 AnchoredDraggable2DState_access_getAnchoredDragScope_p_prog
        (initAd2sState [(0, .heapRef 0)] hp jh) = some (.heapRef 10, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks1 15 AnchoredDraggable2DState_access_setDragTarget_prog
        (initAd2sState [(0, .heapRef 0), (1, .str newDragTarget)] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "value" = some (.str newDragTarget)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks1 15 AnchoredDraggable2DState_access_setOffset_prog
        (initAd2sState [(0, .heapRef 0), (1, .i64 newOff)] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "value" = some (.ext (.boxedOffset newOff))) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks1 15 AnchoredDraggable2DState_access_setLastVelocity_prog
        (initAd2sState [(0, .heapRef 0), (1, .i64 newVel)] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "value" = some (.ext (.boxedVelocity newVel))) := by
  jvm_prove

/-! ### Section 3: Delegated Property Getters/Setters, `isAnimationRunning`, & `requireOffset` (14 programs) -/

theorem anchoredDraggable2DState_delegated_props_equiv
    (curVal targetVal closestVal newCurVal newDragTarget : String)
    (offBits velBits newOffBits newVelBits : UInt64)
    (anchorsId newAnchorsId : UInt32) (dragTargetOpt : Option String) (hp : Ad2sHeap) :
    let dtVal : Ad2sVal := match dragTargetOpt with | some s => .str s | none => .null
    let jh := mkAd2sStateHeap (.str curVal) (.str targetVal) (.str closestVal)
      offBits velBits dtVal anchorsId
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 25 AnchoredDraggable2DState_getCurrentValue_prog
        (initAd2sState [(0, .heapRef 0)] hp jh) = some (.str curVal, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 25 AnchoredDraggable2DState_setCurrentValue_prog
        (initAd2sState [(0, .heapRef 0), (1, .str newCurVal)] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.str newCurVal)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 25 AnchoredDraggable2DState_getTargetValue_prog
        (initAd2sState [(0, .heapRef 0)] hp jh) = some (.str targetVal, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 25 AnchoredDraggable2DState_getClosestValue_ComposeLife_ui_common_prog
        (initAd2sState [(0, .heapRef 0)] hp jh) = some (.str closestVal, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 25 AnchoredDraggable2DState_getOffset_prog
        (initAd2sState [(0, .heapRef 0)] hp jh) = some (.i64 offBits, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 25 AnchoredDraggable2DState_setOffset_prog
        (initAd2sState [(0, .heapRef 0), (1, .i64 newOffBits)] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "value" = some (.ext (.boxedOffset newOffBits))) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 25 AnchoredDraggable2DState_getLastVelocity_prog
        (initAd2sState [(0, .heapRef 0)] hp jh) = some (.i64 velBits, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 25 AnchoredDraggable2DState_setLastVelocity_prog
        (initAd2sState [(0, .heapRef 0), (1, .i64 newVelBits)] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "value" = some (.ext (.boxedVelocity newVelBits))) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 25 AnchoredDraggable2DState_getDragTarget_prog
        (initAd2sState [(0, .heapRef 0)] hp jh) = some (dtVal, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 25 AnchoredDraggable2DState_setDragTarget_prog
        (initAd2sState [(0, .heapRef 0), (1, .str newDragTarget)] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "value" = some (.str newDragTarget)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 25 AnchoredDraggable2DState_getAnchors_prog
        (initAd2sState [(0, .heapRef 0)] hp jh) = some (.ext (.anchors anchorsId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 25 AnchoredDraggable2DState_setAnchors_prog
        (initAd2sState [(0, .heapRef 0), (1, .ext (.anchors newAnchorsId))] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "value" = some (.ext (.anchors newAnchorsId))) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks1 20 AnchoredDraggable2DState_isAnimationRunning_prog
        (initAd2sState [(0, .heapRef 0)] hp jh) =
        some (.i32 (if dragTargetOpt.isSome then 1 else 0), endSt)) := by
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove,
    by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove, ?_⟩
  cases dragTargetOpt <;> jvm_prove

private theorem ad2s_fast_step_lcmp (hooks : Jvm.JvmHooks Ad2sExt Ad2sHeap)
    (f pc : Nat) (prog rest : List Jvm.JvmInstr) (a b : UInt64)
    (stk : List Ad2sVal) (locs : Nat → Ad2sVal) (jh : Jvm.JvmHeap Ad2sExt) (hp : Ad2sHeap) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.lcmp :: rest)
      ⟨pc, .i64 b :: .i64 a :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest
      ⟨pc + 1, .i32 (if a == b then 0 else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) :: stk,
        locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  dsimp only [Jvm.isBranchInstr, Jvm.stepInstr, Jvm.JvmVal.asI64?]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- Single-pass kernel helper: steps `stepFastUntil` up to `.lcmp` at `stopPc`, records the two
    popped `UInt64` operands `(a, b)`, substitutes `cmpRes`, and finishes in `runJvmResFast`. -/
private def ad2sRunAcrossLcmp (hooks : Jvm.JvmHooks Ad2sExt Ad2sHeap)
    (stopPc fuel : Nat) (prog : List Jvm.JvmInstr) (st0 : Ad2sState) (cmpRes : UInt32) :
    Option (UInt64 × UInt64 × Ad2sVal × Ad2sState) :=
  match Jvm.stepFastUntil hooks stopPc fuel prog 0 prog st0 with
  | some (rem + 1, .lcmp :: rest, ⟨pc, .i64 b :: .i64 a :: stk, locs, jh, hp⟩) =>
    if pc == stopPc then
      (Jvm.runJvmResFast hooks rem prog (pc + 1) rest
        ⟨pc + 1, .i32 cmpRes :: stk, locs, jh, hp⟩).map (fun (v, s) => (a, b, v, s))
    else none
  | _ => none

private theorem ad2s_exists_of_acrossLcmp {α : Type}
    (hooks : Jvm.JvmHooks Ad2sExt Ad2sHeap) (stopPc fuel : Nat) (prog : List Jvm.JvmInstr)
    (st0 : Ad2sState) (a b : UInt64) (cmpRes : UInt32)
    (proj : Ad2sVal × Ad2sState → α) (expected : α)
    (hpc0 : st0.pc = 0)
    (hcmp : (if a == b then (0 : UInt32) else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) = cmpRes)
    (hrun : (ad2sRunAcrossLcmp hooks stopPc fuel prog st0 cmpRes).map
      (fun (va, vb, val, endSt) => (va, vb, proj (val, endSt))) = some (a, b, expected)) :
    ∃ val endSt,
      Jvm.runJvmRes hooks fuel prog st0 = some (val, endSt) ∧
      proj (val, endSt) = expected := by
  cases hstep : Jvm.stepFastUntil hooks stopPc fuel prog 0 prog st0 with
  | none => simp [ad2sRunAcrossLcmp, hstep] at hrun
  | some triple =>
    rcases triple with ⟨rem, instrs', st'⟩
    rcases rem with _ | rem'
    · simp [ad2sRunAcrossLcmp, hstep] at hrun
    · rcases instrs' with _ | ⟨ins, rest⟩
      · simp [ad2sRunAcrossLcmp, hstep] at hrun
      · cases ins <;> try (simp [ad2sRunAcrossLcmp, hstep] at hrun; done)
        rcases st' with ⟨pc, stk', locs, jh, hp⟩
        rcases stk' with _ | ⟨v1, _ | ⟨v2, stk⟩⟩ <;> try (simp [ad2sRunAcrossLcmp, hstep] at hrun; done)
        cases v1 <;> try (simp [ad2sRunAcrossLcmp, hstep] at hrun; done)
        cases v2 <;> try (simp [ad2sRunAcrossLcmp, hstep] at hrun; done)
        unfold ad2sRunAcrossLcmp at hrun
        simp only [hstep] at hrun
        split at hrun
        · rename_i hpcEq
          have hpc : pc = stopPc := eq_of_beq hpcEq
          subst hpc
          cases hfin : Jvm.runJvmResFast hooks rem' prog (pc + 1) rest
              ⟨pc + 1, .i32 cmpRes :: stk, locs, jh, hp⟩ with
          | none => simp [hfin] at hrun
          | some p =>
            rcases p with ⟨val, endSt⟩
            simp only [hfin, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrun
            rcases hrun with ⟨rfl, rfl, hproj⟩
            refine ⟨val, endSt, ?_, hproj⟩
            apply Jvm.runJvmRes_of_runJvmResFast0 hooks fuel prog st0 (val, endSt) hpc0
            rw [Jvm.runJvmResFast_of_stepFastUntil hooks pc fuel prog 0 prog st0 (rem' + 1) (.lcmp :: rest) _ hstep]
            rw [ad2s_fast_step_lcmp, hcmp, hfin]
        · simp at hrun

theorem anchoredDraggable2DState_requireOffset_equiv (offBits : UInt64) (hp : Ad2sHeap)
    (hspec : ad2sIsSpecified offBits = true) :
    let jh := mkAd2sStateHeap (offBits := offBits)
    ∃ endSt,
      Jvm.runJvmRes ad2sHooks1 40 AnchoredDraggable2DState_requireOffset_prog
        (initAd2sState [(0, .heapRef 0)] hp jh) = some (.i64 offBits, endSt) := by
  have hne : (offBits &&& ad2sSpecifiedMask == ad2sUnspecifiedOffset) = false := by
    simpa [ad2sIsSpecified, bne_iff_ne] using hspec
  cases hSlt : (offBits &&& ad2sSpecifiedMask).toBitVec.slt ad2sUnspecifiedOffset.toBitVec
  · have ⟨val, endSt, hrun, hval⟩ :=
      ad2s_exists_of_acrossLcmp ad2sHooks1 9 40 AnchoredDraggable2DState_requireOffset_prog
        (initAd2sState [(0, .heapRef 0)] hp (mkAd2sStateHeap (offBits := offBits)))
        (offBits &&& ad2sSpecifiedMask) ad2sUnspecifiedOffset 1 Prod.fst (.i64 offBits) rfl
        (by simp only [hne, hSlt, Bool.false_eq_true, ↓reduceIte]) (by jvm_rfl)
    exact ⟨endSt, hval ▸ hrun⟩
  · have ⟨val, endSt, hrun, hval⟩ :=
      ad2s_exists_of_acrossLcmp ad2sHooks1 9 40 AnchoredDraggable2DState_requireOffset_prog
        (initAd2sState [(0, .heapRef 0)] hp (mkAd2sStateHeap (offBits := offBits)))
        (offBits &&& ad2sSpecifiedMask) ad2sUnspecifiedOffset 4294967295 Prod.fst (.i64 offBits) rfl
        (by simp only [hne, hSlt, Bool.false_eq_true, ↓reduceIte]) (by jvm_rfl)
    exact ⟨endSt, hval ▸ hrun⟩

theorem anchoredDraggable2DState_requireOffset_unspecified_traps (hp : Ad2sHeap) :
    Jvm.runJvmRes ad2sHooks1 40 AnchoredDraggable2DState_requireOffset_prog
      (initAd2sState [(0, .heapRef 0)] hp (mkAd2sStateHeap (offBits := ad2sUnspecifiedOffset))) = none := by
  jvm_rfl

/-! ### Section 4: Target Computation & Derived-State Lambdas (4 programs) -/

theorem anchoredDraggable2DState_computeTarget_equiv (offBits velBits : UInt64)
    (curVal : String) (anchorsId : UInt32) (closestOpt : Option String) (hp : Ad2sHeap) :
    let jh := mkAd2sStateHeap (curVal := .str curVal) (offBits := offBits) (anchorsId := anchorsId)
    let targetOff := hp.decayTargetFn offBits (ad2sVelToOffset velBits)
    let closestV : Ad2sVal := match closestOpt with | some s => .str s | none => .null
    let hp' := { hp with closestAnchorFn := fun _ _ => closestV }
    let expected : Ad2sVal := match closestOpt with | some s => .str s | none => .str curVal
    ∃ endSt,
      Jvm.runJvmRes ad2sHooks1 80 AnchoredDraggable2DState_computeTarget_prog
        (initAd2sState [(0, .heapRef 0), (1, .i64 offBits), (3, .str curVal), (4, .i64 velBits)] hp' jh) =
        some (expected, endSt) ∧
      endSt.heap.lastDecayInitOff = offBits ∧
      endSt.heap.lastDecayVelOff = ad2sVelToOffset velBits ∧
      endSt.heap.lastClosestQueryOff = targetOff := by
  cases closestOpt <;> jvm_prove

theorem anchoredDraggable2DState_computeTargetWithoutThresholds_equiv
    (curVal : String) (anchorsId : UInt32) (posKind : Fin 3) (closestOpt : Option String) (hp : Ad2sHeap) :
    let offBits : UInt64 := 100
    let posBits : UInt64 :=
      match posKind with
      | ⟨0, _⟩ => offBits
      | ⟨1, _⟩ => ad2sUnspecifiedOffset
      | ⟨2, _⟩ => 200
    let jh := mkAd2sStateHeap (curVal := .str curVal) (offBits := offBits) (anchorsId := anchorsId)
    let closestV : Ad2sVal := match closestOpt with | some s => .str s | none => .null
    let hp' := { hp with
      positionOfFn := fun _ _ => posBits,
      closestAnchorFn := fun _ _ => closestV }
    let expected : Ad2sVal :=
      match posKind with
      | ⟨0, _⟩ | ⟨1, _⟩ => .str curVal
      | ⟨2, _⟩ => match closestOpt with | some s => .str s | none => .str curVal
    ∃ endSt,
      Jvm.runJvmRes ad2sHooks1 60 AnchoredDraggable2DState_computeTargetWithoutThresholds_prog
        (initAd2sState [(0, .heapRef 0), (1, .i64 offBits), (3, .str curVal)] hp' jh) =
        some (expected, endSt) := by
  rcases posKind with ⟨k, hk⟩
  match k, hk with
  | 0, _ => cases closestOpt <;> jvm_prove
  | 1, _ => cases closestOpt <;> jvm_prove
  | 2, _ => cases closestOpt <;> jvm_prove

theorem anchoredDraggable2DState_derived_lambdas_equiv
    (curVal : String) (dragTargetOpt closestOpt : Option String)
    (offSpecified : Bool) (hp : Ad2sHeap) :
    let offBits : UInt64 := if offSpecified then 0 else ad2sUnspecifiedOffset
    let dtVal : Ad2sVal := match dragTargetOpt with | some s => .str s | none => .null
    let closestV : Ad2sVal := match closestOpt with | some s => .str s | none => .null
    let jh := mkAd2sStateHeap (curVal := .str curVal) (offBits := offBits) (dragTargetVal := dtVal)
    let hp' := { hp with
      positionOfFn := fun _ _ => 42,
      closestAnchorFn := fun _ _ => closestV }
    let expected : Ad2sVal :=
      match dragTargetOpt with
      | some dt => .str dt
      | none =>
        if offSpecified then
          match closestOpt with | some s => .str s | none => .str curVal
        else .str curVal
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks2 60 AnchoredDraggable2DState_targetValue_delegate_lambda_0_prog
        (initAd2sState [(0, .heapRef 0)] hp' jh) = some (expected, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks2 60 AnchoredDraggable2DState_closestValue_delegate_lambda_0_prog
        (initAd2sState [(0, .heapRef 0)] hp' jh) = some (expected, endSt)) := by
  cases dragTargetOpt with
  | some _ => jvm_prove
  | none =>
    cases offSpecified with
    | false => jvm_prove
    | true => cases closestOpt <;> jvm_prove

/-! ### Section 5: Offset Delta, `dispatchRawDelta`, & `settle` (3 programs) -/

theorem anchoredDraggable2DState_newOffsetForDelta_equiv
    (delta specOff : UInt64) (offSpecified : Bool) (hSpec : ad2sIsSpecified specOff = true)
    (hp : Ad2sHeap) :
    let offBits : UInt64 := if offSpecified then specOff else ad2sUnspecifiedOffset
    let baseOff : UInt64 := if offSpecified then specOff else 0
    let newOff : UInt64 := hp.offsetPlusFn baseOff delta
    let jh := mkAd2sStateHeap (offBits := offBits)
    ∃ endSt,
      Jvm.runJvmRes ad2sHooks1 40 AnchoredDraggable2DState_newOffsetForDelta_MK_Hz9U_ComposeLife_ui_common_prog
        (initAd2sState [(0, .heapRef 0), (1, .i64 delta)] hp jh) = some (.i64 newOff, endSt) := by
  cases offSpecified with
  | false => jvm_prove
  | true =>
    have hUnsp : (specOff &&& ad2sSpecifiedMask == ad2sUnspecifiedOffset) = false := by
      simpa [ad2sIsSpecified, bne_iff_ne] using hSpec
    cases hSlt : (specOff &&& ad2sSpecifiedMask).toBitVec.slt ad2sUnspecifiedOffset.toBitVec
    · have ⟨val, endSt, hrun, hval⟩ :=
        ad2s_exists_of_acrossLcmp ad2sHooks1 9 40
          AnchoredDraggable2DState_newOffsetForDelta_MK_Hz9U_ComposeLife_ui_common_prog
          (initAd2sState [(0, .heapRef 0), (1, .i64 delta)] hp (mkAd2sStateHeap (offBits := specOff)))
          (specOff &&& ad2sSpecifiedMask) ad2sUnspecifiedOffset 1 Prod.fst
          (.i64 (hp.offsetPlusFn specOff delta)) rfl
          (by simp only [hUnsp, hSlt, Bool.false_eq_true, ↓reduceIte]) (by jvm_rfl)
      exact ⟨endSt, hval ▸ hrun⟩
    · have ⟨val, endSt, hrun, hval⟩ :=
        ad2s_exists_of_acrossLcmp ad2sHooks1 9 40
          AnchoredDraggable2DState_newOffsetForDelta_MK_Hz9U_ComposeLife_ui_common_prog
          (initAd2sState [(0, .heapRef 0), (1, .i64 delta)] hp (mkAd2sStateHeap (offBits := specOff)))
          (specOff &&& ad2sSpecifiedMask) ad2sUnspecifiedOffset 4294967295 Prod.fst
          (.i64 (hp.offsetPlusFn specOff delta)) rfl
          (by simp only [hUnsp, hSlt, Bool.false_eq_true, ↓reduceIte]) (by jvm_rfl)
      exact ⟨endSt, hval ▸ hrun⟩

theorem anchoredDraggable2DState_dispatchRawDelta_equiv
    (delta : UInt64) (offSpecified : Bool) (hp : Ad2sHeap) :
    let specOff : UInt64 := 0x4120000041a00000
    let offBits : UInt64 := if offSpecified then specOff else ad2sUnspecifiedOffset
    let baseOff : UInt64 := if offSpecified then specOff else 0
    let newOff : UInt64 := hp.offsetPlusFn baseOff delta
    let consumed : UInt64 := hp.offsetMinusFn newOff baseOff
    let jh := mkAd2sStateHeap (offBits := offBits)
    ∃ endSt,
      Jvm.runJvmRes ad2sHooks2 60 AnchoredDraggable2DState_dispatchRawDelta_prog
        (initAd2sState [(0, .heapRef 0), (1, .i64 delta)] hp jh) = some (.i64 consumed, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "value" = some (.ext (.boxedOffset newOff)) := by
  cases offSpecified <;> jvm_prove

theorem anchoredDraggable2DState_settle_equiv (curVal nextVal : String) (velBits : UInt64)
    (confirm suspends : Bool) (hp : Ad2sHeap) :
    let jh := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0)
    let hp' := { hp with
      closestAnchorFn := fun _ _ => .str nextVal,
      confirmResult := confirm,
      animateToSuspends := suspends }
    let expectedTarget : Ad2sVal := if confirm then .str nextVal else .str curVal
    let expectedRet : Ad2sVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes ad2sHooks2 130 AnchoredDraggable2DState_settle_prog
        (initAd2sState [(0, .heapRef 0), (1, .i64 velBits), (3, .ext .continuation)] hp' jh) =
        some (expectedRet, endSt) ∧
      endSt.heap.lastAnimateToTarget = expectedTarget ∧
      endSt.heap.lastAnimateToVel = velBits := by
  cases confirm <;> cases suspends <;> jvm_prove

/-! ### Section 6: `trySnapTo` (with `try/finally` handlers) & `updateAnchors` (3 programs + 1 handlers) -/

/-- Throw hook modeling an exception raised by `DraggableAnchors2D.positionOf` at PC 21 inside
    `trySnapTo`'s `try` region `[10, 53)`. -/
private def ad2sThrowInTrySnapTo (exVal : Ad2sVal) : Jvm.JvmThrowHook Ad2sExt Ad2sHeap :=
  fun st instr =>
    match instr with
    | .invokeinterface "com/alexvanyo/composelife/ui/util/DraggableAnchors2D" "positionOf-tuRUvjQ"
        "(Ljava/lang/Object;)J" =>
      if st.pc == 21 then some (exVal, st.jvmHeap, st.heap) else none
    | _ => none

theorem anchoredDraggable2DState_trySnapTo_equiv (curVal targetVal : String)
    (mutexLocked posSpecified : Bool) (hp : Ad2sHeap) :
    let posBits : UInt64 := if posSpecified then 12345 else ad2sUnspecifiedOffset
    let hp' := { hp with
      mutexLocked := mutexLocked,
      positionOfFn := fun _ _ => posBits }
    let jh := mkAd2sStateHeap (curVal := .str curVal) (dragTargetVal := .str "oldTarget")
    ∃ endSt,
      Jvm.runJvmResWithHandlers ad2sHooks1 AnchoredDraggable2DState_trySnapTo_handlers
        (fun _ _ => none) 80 AnchoredDraggable2DState_trySnapTo_prog
        (initAd2sState [(0, .heapRef 0), (1, .str targetVal)] hp' jh) =
        some (.returned (.i32 (if mutexLocked then 0 else 1)), endSt) ∧
      endSt.heap.mutexLocked = mutexLocked ∧
      endSt.heap.unlockCount = (if mutexLocked then hp.unlockCount else hp.unlockCount + 1) ∧
      endSt.heap.dragToCalls = (if !mutexLocked && posSpecified then hp.dragToCalls + 1 else hp.dragToCalls) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" =
        some (.str (if mutexLocked then curVal else targetVal)) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "value" =
        some (if !mutexLocked && posSpecified then .null else .str "oldTarget") := by
  cases mutexLocked with
  | true => jvm_prove
  | false => cases posSpecified <;> jvm_prove

theorem anchoredDraggable2DState_trySnapTo_exception_unlocks_equiv
    (targetVal errMsg : String) (hp : Ad2sHeap) :
    let hp' := { hp with mutexLocked := false }
    let jh := mkAd2sStateHeap (extraObjs := #[.instance "java/lang/RuntimeException" [("message", .str errMsg)]])
    ∃ endSt,
      Jvm.runJvmResWithHandlers ad2sHooks1 AnchoredDraggable2DState_trySnapTo_handlers
        (ad2sThrowInTrySnapTo (.heapRef 11)) 80 AnchoredDraggable2DState_trySnapTo_prog
        (initAd2sState [(0, .heapRef 0), (1, .str targetVal)] hp' jh) =
        some (.thrown (.heapRef 11), endSt) ∧
      endSt.heap.mutexLocked = false ∧
      endSt.heap.unlockCount = hp.unlockCount + 1 := by
  jvm_prove

theorem anchoredDraggable2DState_updateAnchors_equiv
    (curVal newTarget : String) (sameAnchors mutexLocked : Bool) (hp : Ad2sHeap) :
    let oldAnchId : UInt32 := 1
    let newAnchId : UInt32 := if sameAnchors then 1 else 2
    let hp' := { hp with mutexLocked := mutexLocked, positionOfFn := fun _ _ => 200 }
    let jh := mkAd2sStateHeap (curVal := .str curVal) (dragTargetVal := .null) (anchorsId := oldAnchId)
    ∃ endSt,
      Jvm.runJvmRes ad2sHooks2 60 AnchoredDraggable2DState_updateAnchors_prog
        (initAd2sState [(0, .heapRef 0), (1, .ext (.anchors newAnchId)), (2, .str newTarget)] hp' jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "value" = some (.ext (.anchors newAnchId)) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "value" =
        some (if !sameAnchors && mutexLocked then .str newTarget else .null) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" =
        some (.str (if !sameAnchors && !mutexLocked then newTarget else curVal)) := by
  cases sameAnchors with
  | true => jvm_prove
  | false => cases mutexLocked <;> jvm_prove

theorem anchoredDraggable2DState_updateAnchors_default_equiv
    (curVal targetVal newTarget : String) (sameAnchors mutexLocked useDefaultTarget offSpecified : Bool)
    (closestOpt : Option String) (hp : Ad2sHeap) :
    let oldAnchId : UInt32 := 1
    let newAnchId : UInt32 := if sameAnchors then 1 else 2
    let offBits : UInt64 := if offSpecified then 100 else ad2sUnspecifiedOffset
    let closestV : Ad2sVal := match closestOpt with | some s => .str s | none => .null
    let effTarget : String :=
      if useDefaultTarget then
        if offSpecified then match closestOpt with | some s => s | none => targetVal
        else targetVal
      else newTarget
    let hp' := { hp with
      mutexLocked := mutexLocked,
      closestAnchorFn := fun _ _ => closestV,
      positionOfFn := fun _ _ => 200 }
    let jh := mkAd2sStateHeap (curVal := .str curVal) (targetVal := .str targetVal)
      (offBits := offBits) (dragTargetVal := .null) (anchorsId := oldAnchId)
    let mask : UInt32 := if useDefaultTarget then 2 else 0
    ∃ endSt,
      Jvm.runJvmRes ad2sHooks3 80 AnchoredDraggable2DState_updateAnchors_default_prog
        (initAd2sState [(0, .heapRef 0), (1, .ext (.anchors newAnchId)), (2, .str newTarget),
          (3, .i32 mask), (4, .null)] hp' jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "value" = some (.ext (.anchors newAnchId)) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "value" =
        some (if !sameAnchors && mutexLocked then .str effTarget else .null) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" =
        some (.str (if !sameAnchors && !mutexLocked then effTarget else curVal)) := by
  cases useDefaultTarget with
  | false =>
    cases sameAnchors with
    | true => jvm_prove
    | false => cases mutexLocked <;> jvm_prove
  | true =>
    cases offSpecified with
    | false =>
      cases sameAnchors with
      | true => jvm_prove
      | false => cases mutexLocked <;> jvm_prove
    | true =>
      cases closestOpt <;> cases sameAnchors with
      | true => jvm_prove
      | false => cases mutexLocked <;> jvm_prove

/-! ### Section 7: `anchoredDrag` (2 overloads with `try/finally` handlers) & Default Wrappers (4 programs + 2 handlers) -/

/-- Generic step lemma for `.fcmpg` inside `runJvmResWithHandlersFast` (`.fcmpg` never throws). -/
private theorem ad2s_handlersFast_step_fcmpg (hooks : Jvm.JvmHooks Ad2sExt Ad2sHeap)
    (handlers : List Jvm.JvmExceptionHandler) (th : Jvm.JvmThrowHook Ad2sExt Ad2sHeap)
    (f pc : Nat) (prog rest : List Jvm.JvmInstr) (a b : Float32)
    (stk : List Ad2sVal) (locs : Nat → Ad2sVal) (jh : Jvm.JvmHeap Ad2sExt) (hp : Ad2sHeap) :
    Jvm.runJvmResWithHandlersFast hooks handlers th (f + 1) prog pc (.fcmpg :: rest)
      ⟨pc, .f32 b :: .f32 a :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlersFast hooks handlers th f prog (pc + 1) rest
      ⟨pc + 1, .i32 (if a < b then 4294967295 else if a == b then 0 else 1) :: stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmResWithHandlersFast
  dsimp only [Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr, Jvm.JvmVal.asF32?]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- Single-pass kernel helper: steps `stepFastWithHandlersUntil` up to `.fcmpg` at `stopPc`,
    records the two popped `Float32` operands `(a, b)`, substitutes `cmpRes`, and finishes in
    `runJvmResWithHandlersFast` in one kernel evaluation. -/
private def ad2sRunAcrossFcmpg (hooks : Jvm.JvmHooks Ad2sExt Ad2sHeap)
    (handlers : List Jvm.JvmExceptionHandler) (th : Jvm.JvmThrowHook Ad2sExt Ad2sHeap)
    (stopPc fuel : Nat) (prog : List Jvm.JvmInstr) (st0 : Ad2sState) (cmpRes : UInt32) :
    Option (Float32 × Float32 × Jvm.JvmExecOutcome Ad2sExt × Ad2sState) :=
  match Jvm.stepFastWithHandlersUntil hooks handlers th stopPc fuel prog 0 prog st0 with
  | some (rem + 1, .fcmpg :: rest, ⟨pc, .f32 b :: .f32 a :: stk, locs, jh, hp⟩) =>
    if pc == stopPc then
      (Jvm.runJvmResWithHandlersFast hooks handlers th rem prog (pc + 1) rest
        ⟨pc + 1, .i32 cmpRes :: stk, locs, jh, hp⟩).map (fun (out, s) => (a, b, out, s))
    else none
  | _ => none

private theorem ad2s_exists_withHandlers_of_acrossFcmpg {α : Type}
    (hooks : Jvm.JvmHooks Ad2sExt Ad2sHeap) (handlers : List Jvm.JvmExceptionHandler)
    (th : Jvm.JvmThrowHook Ad2sExt Ad2sHeap) (stopPc fuel : Nat) (prog : List Jvm.JvmInstr)
    (st0 : Ad2sState) (a b : Float32) (cmpRes : UInt32)
    (proj : Jvm.JvmExecOutcome Ad2sExt × Ad2sState → α) (expected : α)
    (hpc0 : st0.pc = 0)
    (hcmp : (if a < b then (4294967295 : UInt32) else if a == b then 0 else 1) = cmpRes)
    (hrun : (ad2sRunAcrossFcmpg hooks handlers th stopPc fuel prog st0 cmpRes).map
      (fun (va, vb, out, endSt) => (va, vb, proj (out, endSt))) = some (a, b, expected)) :
    ∃ out endSt,
      Jvm.runJvmResWithHandlers hooks handlers th fuel prog st0 = some (out, endSt) ∧
      proj (out, endSt) = expected := by
  cases hstep : Jvm.stepFastWithHandlersUntil hooks handlers th stopPc fuel prog 0 prog st0 with
  | none => simp [ad2sRunAcrossFcmpg, hstep] at hrun
  | some triple =>
    rcases triple with ⟨rem, instrs', st'⟩
    rcases rem with _ | rem'
    · simp [ad2sRunAcrossFcmpg, hstep] at hrun
    · rcases instrs' with _ | ⟨ins, rest⟩
      · simp [ad2sRunAcrossFcmpg, hstep] at hrun
      · cases ins <;> try (simp [ad2sRunAcrossFcmpg, hstep] at hrun; done)
        rcases st' with ⟨pc, stk', locs, jh, hp⟩
        rcases stk' with _ | ⟨v1, _ | ⟨v2, stk⟩⟩ <;> try (simp [ad2sRunAcrossFcmpg, hstep] at hrun; done)
        cases v1 <;> try (simp [ad2sRunAcrossFcmpg, hstep] at hrun; done)
        cases v2 <;> try (simp [ad2sRunAcrossFcmpg, hstep] at hrun; done)
        unfold ad2sRunAcrossFcmpg at hrun
        simp only [hstep] at hrun
        split at hrun
        · rename_i hpcEq
          have hpc : pc = stopPc := eq_of_beq hpcEq
          subst hpc
          cases hfin : Jvm.runJvmResWithHandlersFast hooks handlers th rem' prog (pc + 1) rest
              ⟨pc + 1, .i32 cmpRes :: stk, locs, jh, hp⟩ with
          | none => simp [hfin] at hrun
          | some p =>
            rcases p with ⟨out, endSt⟩
            simp only [hfin, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrun
            rcases hrun with ⟨rfl, rfl, hproj⟩
            refine ⟨out, endSt, ?_, hproj⟩
            apply Jvm.runJvmResWithHandlers_of_fast0 hooks handlers th fuel prog st0 (out, endSt) hpc0
            rw [Jvm.runJvmResWithHandlersFast_of_stepUntil hooks handlers th pc fuel prog 0 prog st0
              (rem' + 1) (.fcmpg :: rest) _ hstep]
            rw [ad2s_handlersFast_step_fcmpg, hcmp, hfin]
        · simp at hrun

/-- Whether `distSq ≤ 0.5f` (with IEEE NaN returning `false`, matching `fcmpg; ifgt`). -/
private def ad2sWithinSnapDist (distSq : Float32) : Bool :=
  decide (distSq < ad2sHalfF32) || (distSq == ad2sHalfF32)

/-- Throw hook modeling an exception raised by `MutatorMutex.mutate` at `throwPc` inside `anchoredDrag*`. -/
private def ad2sThrowAtMutate (throwPc : Nat) (exVal : Ad2sVal) : Jvm.JvmThrowHook Ad2sExt Ad2sHeap :=
  fun st instr =>
    match instr with
    | .invokevirtual "androidx/compose/foundation/MutatorMutex" "mutate"
        "(Landroidx/compose/foundation/MutatePriority;Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
      if st.pc == throwPc then some (exVal, st.jvmHeap, st.heap) else none
    | _ => none

theorem anchoredDraggable2DState_anchoredDrag_normal_and_suspend_equiv
    (curVal : String) (closestOpt : Option String) (distSq : Float32)
    (confirm suspends : Bool) (hp : Ad2sHeap) :
    let closestV : Ad2sVal := match closestOpt with | some s => .str s | none => .null
    let hp' := { hp with
      closestAnchorFn := fun _ _ => closestV,
      positionOfFn := fun _ _ => 0,
      distanceSqFn := fun _ => distSq,
      confirmResult := confirm,
      mutateSuspends := suspends }
    let jh := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0)
    let expRet : Ad2sVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    let expCur : String :=
      if !suspends then
        match closestOpt with
        | some c => if ad2sWithinSnapDist distSq && confirm then c else curVal
        | none => curVal
      else curVal
    ∃ endSt,
      Jvm.runJvmResWithHandlers ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_handlers
        (fun _ _ => none) 120 AnchoredDraggable2DState_anchoredDrag_prog
        (initAd2sState [(0, .heapRef 0), (1, .ext (.mutatePriority "Default")),
          (2, .ext (.fn3 "block")), (3, .ext .continuation)] hp' jh) =
        some (.returned expRet, endSt) ∧
      endSt.heap.mutateCalls = hp.mutateCalls + 1 ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.str expCur) := by
  cases suspends with
  | true => jvm_prove
  | false =>
    cases closestOpt with
    | none => jvm_prove
    | some c =>
      let hp' := { hp with
        closestAnchorFn := fun _ _ => .str c,
        positionOfFn := fun _ _ => 0,
        distanceSqFn := fun _ => distSq,
        confirmResult := confirm,
        mutateSuspends := false }
      let st0 := initAd2sState [(0, .heapRef 0), (1, .ext (.mutatePriority "Default")),
        (2, .ext (.fn3 "block")), (3, .ext .continuation)] hp'
        (mkAd2sStateHeap (curVal := .str curVal) (offBits := 0))
      let proj := fun p : Jvm.JvmExecOutcome Ad2sExt × Ad2sState =>
        (p.1, p.2.heap.mutateCalls, p.2.jvmHeap.readField? (.heapRef 3) "value")
      by_cases hlt : distSq < ad2sHalfF32
      · cases confirm with
        | false =>
          have ⟨out, endSt, hrun, hpj⟩ :=
            ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_handlers
              (fun _ _ => none) 93 120 AnchoredDraggable2DState_anchoredDrag_prog st0
              distSq ad2sHalfF32 4294967295 proj
              (.returned (.ext .unitObj), hp.mutateCalls + 1, some (.str curVal))
              rfl (by simp [hlt]) (by jvm_rfl)
          rcases Prod.mk.inj hpj with ⟨rfl, h1⟩
          rcases Prod.mk.inj h1 with ⟨hmut, hcur⟩
          exact ⟨endSt, hrun, hmut, by simpa [ad2sWithinSnapDist, hlt] using hcur⟩
        | true =>
          have ⟨out, endSt, hrun, hpj⟩ :=
            ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_handlers
              (fun _ _ => none) 93 120 AnchoredDraggable2DState_anchoredDrag_prog st0
              distSq ad2sHalfF32 4294967295 proj
              (.returned (.ext .unitObj), hp.mutateCalls + 1, some (.str c))
              rfl (by simp [hlt]) (by jvm_rfl)
          rcases Prod.mk.inj hpj with ⟨rfl, h1⟩
          rcases Prod.mk.inj h1 with ⟨hmut, hcur⟩
          exact ⟨endSt, hrun, hmut, by simpa [ad2sWithinSnapDist, hlt] using hcur⟩
      · by_cases heq : (distSq == ad2sHalfF32) = true
        · cases confirm with
          | false =>
            have ⟨out, endSt, hrun, hpj⟩ :=
              ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_handlers
                (fun _ _ => none) 93 120 AnchoredDraggable2DState_anchoredDrag_prog st0
                distSq ad2sHalfF32 0 proj
                (.returned (.ext .unitObj), hp.mutateCalls + 1, some (.str curVal))
                rfl (by simp [hlt, heq]) (by jvm_rfl)
            rcases Prod.mk.inj hpj with ⟨rfl, h1⟩
            rcases Prod.mk.inj h1 with ⟨hmut, hcur⟩
            exact ⟨endSt, hrun, hmut, by simpa [ad2sWithinSnapDist, hlt, heq] using hcur⟩
          | true =>
            have ⟨out, endSt, hrun, hpj⟩ :=
              ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_handlers
                (fun _ _ => none) 93 120 AnchoredDraggable2DState_anchoredDrag_prog st0
                distSq ad2sHalfF32 0 proj
                (.returned (.ext .unitObj), hp.mutateCalls + 1, some (.str c))
                rfl (by simp [hlt, heq]) (by jvm_rfl)
            rcases Prod.mk.inj hpj with ⟨rfl, h1⟩
            rcases Prod.mk.inj h1 with ⟨hmut, hcur⟩
            exact ⟨endSt, hrun, hmut, by simpa [ad2sWithinSnapDist, hlt, heq] using hcur⟩
        · have heqF : (distSq == ad2sHalfF32) = false := Bool.eq_false_iff.mpr heq
          have ⟨out, endSt, hrun, hpj⟩ :=
            ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_handlers
              (fun _ _ => none) 93 120 AnchoredDraggable2DState_anchoredDrag_prog st0
              distSq ad2sHalfF32 1 proj
              (.returned (.ext .unitObj), hp.mutateCalls + 1, some (.str curVal))
              rfl (by simp [hlt, heqF]) (by jvm_rfl)
          rcases Prod.mk.inj hpj with ⟨rfl, h1⟩
          rcases Prod.mk.inj h1 with ⟨hmut, hcur⟩
          exact ⟨endSt, hrun, hmut, by simpa [ad2sWithinSnapDist, hlt, heqF] using hcur⟩

theorem anchoredDraggable2DState_anchoredDrag_resume_and_exception_equiv
    (curVal closestVal errMsg : String) (confirm : Bool) (hp : Ad2sHeap) :
    let hpClose := { hp with
      closestAnchorFn := fun _ _ => .str closestVal,
      positionOfFn := fun _ _ => 0,
      distanceSqFn := fun _ => Float32.ofBits 0,
      confirmResult := confirm,
      mutateSuspends := false }
    let jhResume := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0)
      (extraObjs := #[
        .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$1"
          [("this$0", .heapRef 0), ("label", .i32 2147483649), ("result", .ext .unitObj),
           ("L$0", .ext (.mutatePriority "Default")), ("L$1", .ext (.fn3 "block"))]])
    let jhEx := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0)
      (extraObjs := #[.instance "java/lang/RuntimeException" [("message", .str errMsg)]])
    let expCur : String := if confirm then closestVal else curVal
    -- Resumed continuation (`label = 0x80000001`) executes finally and returns `Unit.INSTANCE`
    (∃ endSt,
      Jvm.runJvmResWithHandlers ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_handlers
        (fun _ _ => none) 100 AnchoredDraggable2DState_anchoredDrag_prog
        (initAd2sState [(0, .heapRef 0), (1, .null), (2, .null), (3, .heapRef 11)] hpClose jhResume) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.str expCur)) ∧
    -- Exception thrown at PC 57 (`dragMutex.mutate`) runs finally cleanup (PC 106) and rethrows
    (∃ endSt,
      Jvm.runJvmResWithHandlers ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_handlers
        (ad2sThrowAtMutate 57 (.heapRef 11)) 140 AnchoredDraggable2DState_anchoredDrag_prog
        (initAd2sState [(0, .heapRef 0), (1, .ext (.mutatePriority "Default")),
          (2, .ext (.fn3 "block")), (3, .ext .continuation)] hpClose jhEx) =
        some (.thrown (.heapRef 11), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.str expCur)) := by
  have hlt0 : Float32.ofBits 0 < ad2sHalfF32 := by decide
  let proj := fun p : Jvm.JvmExecOutcome Ad2sExt × Ad2sState =>
    (p.1, p.2.jvmHeap.readField? (.heapRef 3) "value")
  cases confirm with
  | false =>
    let hpClose := { hp with
      closestAnchorFn := fun _ _ => .str closestVal, positionOfFn := fun _ _ => 0,
      distanceSqFn := fun _ => Float32.ofBits 0, confirmResult := false, mutateSuspends := false }
    let jhResume := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0) (extraObjs := #[
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$1"
        [("this$0", .heapRef 0), ("label", .i32 2147483649), ("result", .ext .unitObj),
         ("L$0", .ext (.mutatePriority "Default")), ("L$1", .ext (.fn3 "block"))]])
    let jhEx := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0)
      (extraObjs := #[.instance "java/lang/RuntimeException" [("message", .str errMsg)]])
    refine ⟨?_, ?_⟩
    · have ⟨out, endSt, hrun, hpj⟩ :=
        ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_handlers
          (fun _ _ => none) 93 100 AnchoredDraggable2DState_anchoredDrag_prog
          (initAd2sState [(0, .heapRef 0), (1, .null), (2, .null), (3, .heapRef 11)] hpClose jhResume)
          (Float32.ofBits 0) ad2sHalfF32 4294967295 proj
          (.returned (.ext .unitObj), some (.str curVal))
          rfl (by simp [hlt0]) (by jvm_rfl)
      rcases Prod.mk.inj hpj with ⟨rfl, hcur⟩
      exact ⟨endSt, hrun, hcur⟩
    · have ⟨out, endSt, hrun, hpj⟩ :=
        ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_handlers
          (ad2sThrowAtMutate 57 (.heapRef 11)) 124 140 AnchoredDraggable2DState_anchoredDrag_prog
          (initAd2sState [(0, .heapRef 0), (1, .ext (.mutatePriority "Default")),
            (2, .ext (.fn3 "block")), (3, .ext .continuation)] hpClose jhEx)
          (Float32.ofBits 0) ad2sHalfF32 4294967295 proj
          (.thrown (.heapRef 11), some (.str curVal))
          rfl (by simp [hlt0]) (by jvm_rfl)
      rcases Prod.mk.inj hpj with ⟨rfl, hcur⟩
      exact ⟨endSt, hrun, hcur⟩
  | true =>
    let hpClose := { hp with
      closestAnchorFn := fun _ _ => .str closestVal, positionOfFn := fun _ _ => 0,
      distanceSqFn := fun _ => Float32.ofBits 0, confirmResult := true, mutateSuspends := false }
    let jhResume := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0) (extraObjs := #[
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$1"
        [("this$0", .heapRef 0), ("label", .i32 2147483649), ("result", .ext .unitObj),
         ("L$0", .ext (.mutatePriority "Default")), ("L$1", .ext (.fn3 "block"))]])
    let jhEx := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0)
      (extraObjs := #[.instance "java/lang/RuntimeException" [("message", .str errMsg)]])
    refine ⟨?_, ?_⟩
    · have ⟨out, endSt, hrun, hpj⟩ :=
        ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_handlers
          (fun _ _ => none) 93 100 AnchoredDraggable2DState_anchoredDrag_prog
          (initAd2sState [(0, .heapRef 0), (1, .null), (2, .null), (3, .heapRef 11)] hpClose jhResume)
          (Float32.ofBits 0) ad2sHalfF32 4294967295 proj
          (.returned (.ext .unitObj), some (.str closestVal))
          rfl (by simp [hlt0]) (by jvm_rfl)
      rcases Prod.mk.inj hpj with ⟨rfl, hcur⟩
      exact ⟨endSt, hrun, hcur⟩
    · have ⟨out, endSt, hrun, hpj⟩ :=
        ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_handlers
          (ad2sThrowAtMutate 57 (.heapRef 11)) 124 140 AnchoredDraggable2DState_anchoredDrag_prog
          (initAd2sState [(0, .heapRef 0), (1, .ext (.mutatePriority "Default")),
            (2, .ext (.fn3 "block")), (3, .ext .continuation)] hpClose jhEx)
          (Float32.ofBits 0) ad2sHalfF32 4294967295 proj
          (.thrown (.heapRef 11), some (.str closestVal))
          rfl (by simp [hlt0]) (by jvm_rfl)
      rcases Prod.mk.inj hpj with ⟨rfl, hcur⟩
      exact ⟨endSt, hrun, hcur⟩

theorem anchoredDraggable2DState_anchoredDrag_default_equiv
    (prioTag : String) (useDefaultPrio suspends : Bool) (hp : Ad2sHeap) :
    let hp' := { hp with
      closestAnchorFn := fun _ _ => .null,
      mutateSuspends := suspends }
    let jh := mkAd2sStateHeap (offBits := 0)
    let mask : UInt32 := if useDefaultPrio then 1 else 0
    let expRet : Ad2sVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes ad2sHooks3 30 AnchoredDraggable2DState_anchoredDrag_default_prog
        (initAd2sState [(0, .heapRef 0), (1, .ext (.mutatePriority prioTag)),
          (2, .ext (.fn3 "block")), (3, .ext .continuation), (4, .i32 mask), (5, .null)] hp' jh) =
        some (expRet, endSt) ∧
      endSt.heap.mutateCalls = hp.mutateCalls + 1 := by
  cases useDefaultPrio <;> cases suspends <;> jvm_prove

theorem anchoredDraggable2DState_anchoredDrag_1_normal_and_suspend_equiv
    (curVal targetVal : String) (hasPos suspends : Bool) (closestOpt : Option String)
    (distSq : Float32) (confirm : Bool) (hp : Ad2sHeap) :
    let closestV : Ad2sVal := match closestOpt with | some s => .str s | none => .null
    let hp' := { hp with
      hasPositionForFn := fun _ _ => hasPos,
      closestAnchorFn := fun _ _ => closestV,
      positionOfFn := fun _ _ => 0,
      distanceSqFn := fun _ => distSq,
      confirmResult := confirm,
      mutateSuspends := suspends }
    let jh := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0) (dragTargetVal := .str "active")
    let expRet : Ad2sVal := if hasPos && suspends then .ext .coroutineSuspended else .ext .unitObj
    let expCur : String :=
      if !hasPos then targetVal
      else if suspends then curVal
      else match closestOpt with
        | some c => if ad2sWithinSnapDist distSq && confirm then c else curVal
        | none => curVal
    let expDragTarget : Ad2sVal := if hasPos && !suspends then .null else .str "active"
    ∃ endSt,
      Jvm.runJvmResWithHandlers ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_1_handlers
        (fun _ _ => none) 140 AnchoredDraggable2DState_anchoredDrag_1_prog
        (initAd2sState [(0, .heapRef 0), (1, .str targetVal),
          (2, .ext (.mutatePriority "Default")), (3, .ext (.fn4 "block")),
          (4, .ext .continuation)] hp' jh) =
        some (.returned expRet, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.str expCur) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "value" = some expDragTarget := by
  cases hasPos with
  | false => jvm_prove
  | true =>
    cases suspends with
    | true => jvm_prove
    | false =>
      cases closestOpt with
      | none => jvm_prove
      | some c =>
        let hp' := { hp with
          hasPositionForFn := fun _ _ => true,
          closestAnchorFn := fun _ _ => .str c,
          positionOfFn := fun _ _ => 0,
          distanceSqFn := fun _ => distSq,
          confirmResult := confirm,
          mutateSuspends := false }
        let st0 := initAd2sState [(0, .heapRef 0), (1, .str targetVal),
          (2, .ext (.mutatePriority "Default")), (3, .ext (.fn4 "block")),
          (4, .ext .continuation)] hp'
          (mkAd2sStateHeap (curVal := .str curVal) (offBits := 0) (dragTargetVal := .str "active"))
        let proj := fun p : Jvm.JvmExecOutcome Ad2sExt × Ad2sState =>
          (p.1, p.2.jvmHeap.readField? (.heapRef 3) "value", p.2.jvmHeap.readField? (.heapRef 8) "value")
        by_cases hlt : distSq < ad2sHalfF32
        · cases confirm with
          | false =>
            have ⟨out, endSt, hrun, hpj⟩ :=
              ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_1_handlers
                (fun _ _ => none) 109 140 AnchoredDraggable2DState_anchoredDrag_1_prog st0
                distSq ad2sHalfF32 4294967295 proj
                (.returned (.ext .unitObj), some (.str curVal), some .null)
                rfl (by simp [hlt]) (by jvm_rfl)
            rcases Prod.mk.inj hpj with ⟨rfl, h1⟩
            rcases Prod.mk.inj h1 with ⟨hcur, hdt⟩
            exact ⟨endSt, hrun, by simpa [ad2sWithinSnapDist, hlt] using hcur, hdt⟩
          | true =>
            have ⟨out, endSt, hrun, hpj⟩ :=
              ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_1_handlers
                (fun _ _ => none) 109 140 AnchoredDraggable2DState_anchoredDrag_1_prog st0
                distSq ad2sHalfF32 4294967295 proj
                (.returned (.ext .unitObj), some (.str c), some .null)
                rfl (by simp [hlt]) (by jvm_rfl)
            rcases Prod.mk.inj hpj with ⟨rfl, h1⟩
            rcases Prod.mk.inj h1 with ⟨hcur, hdt⟩
            exact ⟨endSt, hrun, by simpa [ad2sWithinSnapDist, hlt] using hcur, hdt⟩
        · by_cases heq : (distSq == ad2sHalfF32) = true
          · cases confirm with
            | false =>
              have ⟨out, endSt, hrun, hpj⟩ :=
                ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_1_handlers
                  (fun _ _ => none) 109 140 AnchoredDraggable2DState_anchoredDrag_1_prog st0
                  distSq ad2sHalfF32 0 proj
                  (.returned (.ext .unitObj), some (.str curVal), some .null)
                  rfl (by simp [hlt, heq]) (by jvm_rfl)
              rcases Prod.mk.inj hpj with ⟨rfl, h1⟩
              rcases Prod.mk.inj h1 with ⟨hcur, hdt⟩
              exact ⟨endSt, hrun, by simpa [ad2sWithinSnapDist, hlt, heq] using hcur, hdt⟩
            | true =>
              have ⟨out, endSt, hrun, hpj⟩ :=
                ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_1_handlers
                  (fun _ _ => none) 109 140 AnchoredDraggable2DState_anchoredDrag_1_prog st0
                  distSq ad2sHalfF32 0 proj
                  (.returned (.ext .unitObj), some (.str c), some .null)
                  rfl (by simp [hlt, heq]) (by jvm_rfl)
              rcases Prod.mk.inj hpj with ⟨rfl, h1⟩
              rcases Prod.mk.inj h1 with ⟨hcur, hdt⟩
              exact ⟨endSt, hrun, by simpa [ad2sWithinSnapDist, hlt, heq] using hcur, hdt⟩
          · have heqF : (distSq == ad2sHalfF32) = false := Bool.eq_false_iff.mpr heq
            have ⟨out, endSt, hrun, hpj⟩ :=
              ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_1_handlers
                (fun _ _ => none) 109 140 AnchoredDraggable2DState_anchoredDrag_1_prog st0
                distSq ad2sHalfF32 1 proj
                (.returned (.ext .unitObj), some (.str curVal), some .null)
                rfl (by simp [hlt, heqF]) (by jvm_rfl)
            rcases Prod.mk.inj hpj with ⟨rfl, h1⟩
            rcases Prod.mk.inj h1 with ⟨hcur, hdt⟩
            exact ⟨endSt, hrun, by simpa [ad2sWithinSnapDist, hlt, heqF] using hcur, hdt⟩

theorem anchoredDraggable2DState_anchoredDrag_1_resume_and_exception_equiv
    (curVal targetVal closestVal errMsg : String) (confirm : Bool) (hp : Ad2sHeap) :
    let hpClose := { hp with
      hasPositionForFn := fun _ _ => true,
      closestAnchorFn := fun _ _ => .str closestVal,
      positionOfFn := fun _ _ => 0,
      distanceSqFn := fun _ => Float32.ofBits 0,
      confirmResult := confirm,
      mutateSuspends := false }
    let jhResume := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0) (dragTargetVal := .str "active")
      (extraObjs := #[
        .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$3"
          [("this$0", .heapRef 0), ("label", .i32 2147483649), ("result", .ext .unitObj),
           ("L$0", .str targetVal), ("L$1", .ext (.mutatePriority "Default")),
           ("L$2", .ext (.fn4 "block"))]])
    let jhEx := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0) (dragTargetVal := .str "active")
      (extraObjs := #[.instance "java/lang/RuntimeException" [("message", .str errMsg)]])
    let expCur : String := if confirm then closestVal else curVal
    -- Resumed continuation (`label = 0x80000001`) clears `dragTarget`, updates `currentValue`, returns `Unit`
    (∃ endSt,
      Jvm.runJvmResWithHandlers ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_1_handlers
        (fun _ _ => none) 120 AnchoredDraggable2DState_anchoredDrag_1_prog
        (initAd2sState [(0, .heapRef 0), (1, .null), (2, .null), (3, .null), (4, .heapRef 11)] hpClose jhResume) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "value" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.str expCur)) ∧
    -- Exception at PC 67 (`dragMutex.mutate`) triggers PC 122 finally: clears `dragTarget`, updates `currentValue`, rethrows
    (∃ endSt,
      Jvm.runJvmResWithHandlers ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_1_handlers
        (ad2sThrowAtMutate 67 (.heapRef 11)) 160 AnchoredDraggable2DState_anchoredDrag_1_prog
        (initAd2sState [(0, .heapRef 0), (1, .str targetVal),
          (2, .ext (.mutatePriority "Default")), (3, .ext (.fn4 "block")),
          (4, .ext .continuation)] hpClose jhEx) =
        some (.thrown (.heapRef 11), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "value" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.str expCur)) := by
  have hlt0 : Float32.ofBits 0 < ad2sHalfF32 := by decide
  let proj := fun p : Jvm.JvmExecOutcome Ad2sExt × Ad2sState =>
    (p.1, p.2.jvmHeap.readField? (.heapRef 8) "value", p.2.jvmHeap.readField? (.heapRef 3) "value")
  cases confirm with
  | false =>
    let hpClose := { hp with
      hasPositionForFn := fun _ _ => true, closestAnchorFn := fun _ _ => .str closestVal,
      positionOfFn := fun _ _ => 0, distanceSqFn := fun _ => Float32.ofBits 0,
      confirmResult := false, mutateSuspends := false }
    let jhResume := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0) (dragTargetVal := .str "active")
      (extraObjs := #[
        .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$3"
          [("this$0", .heapRef 0), ("label", .i32 2147483649), ("result", .ext .unitObj),
           ("L$0", .str targetVal), ("L$1", .ext (.mutatePriority "Default")),
           ("L$2", .ext (.fn4 "block"))]])
    let jhEx := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0) (dragTargetVal := .str "active")
      (extraObjs := #[.instance "java/lang/RuntimeException" [("message", .str errMsg)]])
    refine ⟨?_, ?_⟩
    · have ⟨out, endSt, hrun, hpj⟩ :=
        ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_1_handlers
          (fun _ _ => none) 109 120 AnchoredDraggable2DState_anchoredDrag_1_prog
          (initAd2sState [(0, .heapRef 0), (1, .null), (2, .null), (3, .null), (4, .heapRef 11)] hpClose jhResume)
          (Float32.ofBits 0) ad2sHalfF32 4294967295 proj
          (.returned (.ext .unitObj), some .null, some (.str curVal))
          rfl (by simp [hlt0]) (by jvm_rfl)
      rcases Prod.mk.inj hpj with ⟨rfl, h1⟩
      rcases Prod.mk.inj h1 with ⟨hdt, hcur⟩
      exact ⟨endSt, hrun, hdt, hcur⟩
    · have ⟨out, endSt, hrun, hpj⟩ :=
        ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_1_handlers
          (ad2sThrowAtMutate 67 (.heapRef 11)) 143 160 AnchoredDraggable2DState_anchoredDrag_1_prog
          (initAd2sState [(0, .heapRef 0), (1, .str targetVal),
            (2, .ext (.mutatePriority "Default")), (3, .ext (.fn4 "block")),
            (4, .ext .continuation)] hpClose jhEx)
          (Float32.ofBits 0) ad2sHalfF32 4294967295 proj
          (.thrown (.heapRef 11), some .null, some (.str curVal))
          rfl (by simp [hlt0]) (by jvm_rfl)
      rcases Prod.mk.inj hpj with ⟨rfl, h1⟩
      rcases Prod.mk.inj h1 with ⟨hdt, hcur⟩
      exact ⟨endSt, hrun, hdt, hcur⟩
  | true =>
    let hpClose := { hp with
      hasPositionForFn := fun _ _ => true, closestAnchorFn := fun _ _ => .str closestVal,
      positionOfFn := fun _ _ => 0, distanceSqFn := fun _ => Float32.ofBits 0,
      confirmResult := true, mutateSuspends := false }
    let jhResume := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0) (dragTargetVal := .str "active")
      (extraObjs := #[
        .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$3"
          [("this$0", .heapRef 0), ("label", .i32 2147483649), ("result", .ext .unitObj),
           ("L$0", .str targetVal), ("L$1", .ext (.mutatePriority "Default")),
           ("L$2", .ext (.fn4 "block"))]])
    let jhEx := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0) (dragTargetVal := .str "active")
      (extraObjs := #[.instance "java/lang/RuntimeException" [("message", .str errMsg)]])
    refine ⟨?_, ?_⟩
    · have ⟨out, endSt, hrun, hpj⟩ :=
        ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_1_handlers
          (fun _ _ => none) 109 120 AnchoredDraggable2DState_anchoredDrag_1_prog
          (initAd2sState [(0, .heapRef 0), (1, .null), (2, .null), (3, .null), (4, .heapRef 11)] hpClose jhResume)
          (Float32.ofBits 0) ad2sHalfF32 4294967295 proj
          (.returned (.ext .unitObj), some .null, some (.str closestVal))
          rfl (by simp [hlt0]) (by jvm_rfl)
      rcases Prod.mk.inj hpj with ⟨rfl, h1⟩
      rcases Prod.mk.inj h1 with ⟨hdt, hcur⟩
      exact ⟨endSt, hrun, hdt, hcur⟩
    · have ⟨out, endSt, hrun, hpj⟩ :=
        ad2s_exists_withHandlers_of_acrossFcmpg ad2sHooks1 AnchoredDraggable2DState_anchoredDrag_1_handlers
          (ad2sThrowAtMutate 67 (.heapRef 11)) 143 160 AnchoredDraggable2DState_anchoredDrag_1_prog
          (initAd2sState [(0, .heapRef 0), (1, .str targetVal),
            (2, .ext (.mutatePriority "Default")), (3, .ext (.fn4 "block")),
            (4, .ext .continuation)] hpClose jhEx)
          (Float32.ofBits 0) ad2sHalfF32 4294967295 proj
          (.thrown (.heapRef 11), some .null, some (.str closestVal))
          rfl (by simp [hlt0]) (by jvm_rfl)
      rcases Prod.mk.inj hpj with ⟨rfl, h1⟩
      rcases Prod.mk.inj h1 with ⟨hdt, hcur⟩
      exact ⟨endSt, hrun, hdt, hcur⟩

theorem anchoredDraggable2DState_anchoredDrag_default_1_equiv
    (targetVal prioTag : String) (useDefaultPrio hasPos suspends : Bool) (hp : Ad2sHeap) :
    let hp' := { hp with
      hasPositionForFn := fun _ _ => hasPos,
      closestAnchorFn := fun _ _ => .null,
      mutateSuspends := suspends }
    let jh := mkAd2sStateHeap (offBits := 0)
    let mask : UInt32 := if useDefaultPrio then 2 else 0
    let expRet : Ad2sVal := if hasPos && suspends then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes ad2sHooks3 30 AnchoredDraggable2DState_anchoredDrag_default_1_prog
        (initAd2sState [(0, .heapRef 0), (1, .str targetVal),
          (2, .ext (.mutatePriority prioTag)), (3, .ext (.fn4 "block")),
          (4, .ext .continuation), (5, .i32 mask), (6, .null)] hp' jh) =
        some (expRet, endSt) := by
  cases useDefaultPrio <;> cases hasPos with
  | false => jvm_prove
  | true => cases suspends <;> jvm_prove

/-! ### Section 8: `AnchoredDraggable2DState$anchoredDrag$1..4` Inner Classes (16 programs) -/

theorem anchoredDraggable2DState_anchoredDrag_1_and_3_cont_equiv
    (curVal targetVal : String) (hp : Ad2sHeap) :
    let hp' := { hp with closestAnchorFn := fun _ _ => .null, mutateSuspends := false }
    let jh1Init := mkAd2sStateHeap (offBits := 0) (extraObjs := #[
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$1" []])
    let jh1Run := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0) (extraObjs := #[
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$1"
        [("this$0", .heapRef 0), ("label", .i32 1), ("result", .null),
         ("L$0", .ext (.mutatePriority "Default")), ("L$1", .ext (.fn3 "block"))]])
    let jh3Init := mkAd2sStateHeap (offBits := 0) (extraObjs := #[
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$3" []])
    let jh3Run := mkAd2sStateHeap (curVal := .str curVal) (offBits := 0) (dragTargetVal := .str "active")
      (extraObjs := #[
        .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$3"
          [("this$0", .heapRef 0), ("label", .i32 1), ("result", .null),
           ("L$0", .str targetVal), ("L$1", .ext (.mutatePriority "Default")),
           ("L$2", .ext (.fn4 "block"))]])
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks3 15 AnchoredDraggable2DState_anchoredDrag_1_init_prog
        (initAd2sState [(0, .heapRef 11), (1, .heapRef 0), (2, .ext .continuation)] hp' jh1Init) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 11) "this$0" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 11) "completion" = some (.ext .continuation)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks3 30 AnchoredDraggable2DState_anchoredDrag_1_invokeSuspend_prog
        (initAd2sState [(0, .heapRef 11), (1, .ext .unitObj)] hp' jh1Run) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 11) "result" = some (.ext .unitObj)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks3 15 AnchoredDraggable2DState_anchoredDrag_3_init_prog
        (initAd2sState [(0, .heapRef 11), (1, .heapRef 0), (2, .ext .continuation)] hp' jh3Init) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 11) "this$0" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 11) "completion" = some (.ext .continuation)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks3 30 AnchoredDraggable2DState_anchoredDrag_3_invokeSuspend_prog
        (initAd2sState [(0, .heapRef 11), (1, .ext .unitObj)] hp' jh3Run) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 11) "result" = some (.ext .unitObj) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "value" = some .null) := by
  jvm_prove

theorem anchoredDraggable2DState_anchoredDrag_2_equiv
    (anchorsId : UInt32) (blkTag : String) (labelVal : UInt32) (suspends : Bool)
    (hLabel : labelVal = 0 ∨ labelVal = 1) (hp : Ad2sHeap) :
    let hp' := { hp with restartableSuspends := suspends }
    let jhInit := mkAd2sStateHeap (anchorsId := anchorsId) (extraObjs := #[
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2" []])
    let jhObj := mkAd2sStateHeap (anchorsId := anchorsId) (extraObjs := #[
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$2"
        [("this$0", .heapRef 0), ("$block", .ext (.fn3 blkTag)), ("label", .i32 labelVal)]])
    let expInvokeSuspend : Ad2sVal :=
      if labelVal == 0 && suspends then .ext .coroutineSuspended else .ext .unitObj
    let expInvoke : Ad2sVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 20 AnchoredDraggable2DState_anchoredDrag_2_init_prog
        (initAd2sState [(0, .heapRef 11), (1, .heapRef 0), (2, .ext (.fn3 blkTag)),
          (3, .ext .continuation)] hp' jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 11) "this$0" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 11) "$block" = some (.ext (.fn3 blkTag))) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 60 AnchoredDraggable2DState_anchoredDrag_2_invokeSuspend_prog
        (initAd2sState [(0, .heapRef 11), (1, .ext .unitObj)] hp' jhObj) =
        some (expInvokeSuspend, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks1 25 AnchoredDraggable2DState_anchoredDrag_2_create_prog
        (initAd2sState [(0, .heapRef 11), (1, .ext .continuation)] hp' jhObj) =
        some (.heapRef 12, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 12) "this$0" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 12) "$block" = some (.ext (.fn3 blkTag))) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks2 25 AnchoredDraggable2DState_anchoredDrag_2_invoke_prog
        (initAd2sState [(0, .heapRef 11), (1, .ext .continuation)] hp' jhObj) =
        some (expInvoke, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks1 15 AnchoredDraggable2DState_anchoredDrag_2_invokeSuspend_lambda_0_prog
        (initAd2sState [(0, .heapRef 0)] hp' jhObj) = some (.ext (.anchors anchorsId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks3 25 AnchoredDraggable2DState_anchoredDrag_2_invoke_1_prog
        (initAd2sState [(0, .heapRef 11), (1, .ext .continuation)] hp' jhObj) =
        some (expInvoke, endSt)) := by
  refine ⟨by jvm_prove, ?_, by jvm_prove, ?_, by jvm_prove, ?_⟩
  · rcases hLabel with rfl | rfl
    · cases suspends <;> jvm_prove
    · jvm_prove
  · cases suspends <;> jvm_prove
  · cases suspends <;> jvm_prove

theorem anchoredDraggable2DState_anchoredDrag_4_equiv
    (anchorsId : UInt32) (targetVal derivedTarget blkTag : String) (labelVal : UInt32)
    (suspends : Bool) (hLabel : labelVal = 0 ∨ labelVal = 1) (hp : Ad2sHeap) :
    let hp' := { hp with restartableSuspends := suspends }
    let jhInit := mkAd2sStateHeap (targetVal := .str derivedTarget) (anchorsId := anchorsId)
      (extraObjs := #[
        .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4" []])
    let jhObj := mkAd2sStateHeap (targetVal := .str derivedTarget) (anchorsId := anchorsId)
      (extraObjs := #[
        .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$anchoredDrag$4"
          [("this$0", .heapRef 0), ("$targetValue", .str targetVal),
           ("$block", .ext (.fn4 blkTag)), ("label", .i32 labelVal)]])
    let expInvokeSuspend : Ad2sVal :=
      if labelVal == 0 && suspends then .ext .coroutineSuspended else .ext .unitObj
    let expInvoke : Ad2sVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 25 AnchoredDraggable2DState_anchoredDrag_4_init_prog
        (initAd2sState [(0, .heapRef 11), (1, .heapRef 0), (2, .str targetVal),
          (3, .ext (.fn4 blkTag)), (4, .ext .continuation)] hp' jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 11) "this$0" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 11) "$targetValue" = some (.str targetVal) ∧
      endSt.jvmHeap.readField? (.heapRef 11) "$block" = some (.ext (.fn4 blkTag))) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks1 65 AnchoredDraggable2DState_anchoredDrag_4_invokeSuspend_prog
        (initAd2sState [(0, .heapRef 11), (1, .ext .unitObj)] hp' jhObj) =
        some (expInvokeSuspend, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "value" =
        some (if labelVal == 0 then .str targetVal else .null)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks1 25 AnchoredDraggable2DState_anchoredDrag_4_create_prog
        (initAd2sState [(0, .heapRef 11), (1, .ext .continuation)] hp' jhObj) =
        some (.heapRef 12, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 12) "$targetValue" = some (.str targetVal)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks2 25 AnchoredDraggable2DState_anchoredDrag_4_invoke_prog
        (initAd2sState [(0, .heapRef 11), (1, .ext .continuation)] hp' jhObj) =
        some (expInvoke, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "value" = some (.str targetVal)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks1 20 AnchoredDraggable2DState_anchoredDrag_4_invokeSuspend_lambda_0_prog
        (initAd2sState [(0, .heapRef 0)] hp' jhObj) =
        some (.pair (.ext (.anchors anchorsId)) (.str derivedTarget), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks3 25 AnchoredDraggable2DState_anchoredDrag_4_invoke_1_prog
        (initAd2sState [(0, .heapRef 11), (1, .ext .continuation)] hp' jhObj) =
        some (expInvoke, endSt)) := by
  refine ⟨by jvm_prove, ?_, by jvm_prove, ?_, by jvm_prove, ?_⟩
  · rcases hLabel with rfl | rfl
    · cases suspends <;> jvm_prove
    · jvm_prove
  · cases suspends <;> jvm_prove
  · cases suspends <;> jvm_prove

/-! ### Section 9: `AnchoredDraggable2DState$draggableState$1$drag$2` Inner Class (4 programs) -/

theorem anchoredDraggable2DState_draggableState_drag2_equiv
    (blkTag : String) (anchorsId : UInt32) (labelVal : UInt32) (suspends : Bool)
    (hLabel : labelVal = 0 ∨ labelVal = 1) (hp : Ad2sHeap) :
    let hp' := { hp with drag2BlockSuspends := suspends }
    let jhInit : Jvm.JvmHeap Ad2sExt := { objects := #[
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1$dragScope$1" [],
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1"
        [("dragScope", .heapRef 0)],
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1$drag$2" []] }
    let jhObj : Jvm.JvmHeap Ad2sExt := { objects := #[
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1$dragScope$1" [],
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1"
        [("dragScope", .heapRef 0)],
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState$draggableState$1$drag$2"
        [("this$0", .heapRef 1), ("$block", .ext (.fn2 blkTag)),
         ("label", .i32 labelVal), ("L$0", .null)]] }
    let expInvokeSuspend : Ad2sVal :=
      if labelVal == 0 && suspends then .ext .coroutineSuspended else .ext .unitObj
    let expInvoke : Ad2sVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 20 AnchoredDraggable2DState_draggableState_1_drag_2_init_prog
        (initAd2sState [(0, .heapRef 2), (1, .heapRef 1), (2, .ext (.fn2 blkTag)),
          (3, .ext .continuation)] hp' jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "this$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$block" = some (.ext (.fn2 blkTag))) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks0 65 AnchoredDraggable2DState_draggableState_1_drag_2_invokeSuspend_prog
        (initAd2sState [(0, .heapRef 2), (1, .ext .unitObj)] hp' jhObj) =
        some (expInvokeSuspend, endSt) ∧
      endSt.heap.drag2BlockCalls =
        (if labelVal == 0 then hp.drag2BlockCalls + 1 else hp.drag2BlockCalls)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks1 35 AnchoredDraggable2DState_draggableState_1_drag_2_invoke_prog
        (initAd2sState [(0, .heapRef 2), (1, .ext .dragScope), (2, .ext (.anchors anchorsId)),
          (3, .ext .continuation)] hp' jhObj) =
        some (expInvoke, endSt) ∧
      endSt.heap.drag2BlockCalls = hp.drag2BlockCalls + 1) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2sHooks2 35 AnchoredDraggable2DState_draggableState_1_drag_2_invoke_1_prog
        (initAd2sState [(0, .heapRef 2), (1, .ext .dragScope), (2, .ext (.anchors anchorsId)),
          (3, .ext .continuation)] hp' jhObj) =
        some (expInvoke, endSt) ∧
      endSt.heap.drag2BlockCalls = hp.drag2BlockCalls + 1) := by
  refine ⟨by jvm_prove, ?_, ?_, ?_⟩
  · rcases hLabel with rfl | rfl
    · cases suspends <;> jvm_prove
    · jvm_prove
  · cases suspends <;> jvm_prove
  · cases suspends <;> jvm_prove

end UiCommon.KotlinJvmVerification

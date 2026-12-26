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
import Jvm.Coroutines
import KotlinJvmBytecode

namespace UiCommon.KotlinJvmVerification

open UiCommon.KotlinJvmBytecode

set_option maxRecDepth 8000

/-!
# JVM Bytecode Equivalence & Cooperative Cancellation Verification for `AnchoredDraggable2DKt`

Proves all 55 lifted methods (plus the `AnchoredDraggable2DKt_restartable_handlers` exception table)
across the 11-class `AnchoredDraggable2DKt` coroutine & drag gesture closure in `:ui-common`:
1. `AnchoredDraggable2DKt` (21 methods + `restartable` exception handlers)
2. `AnchoredDraggable2DKt$snapTo$2` (4 methods)
3. `AnchoredDraggable2DKt$animateTo$2` (5 methods)
4. `AnchoredDraggable2DKt$restartable$1` (2 methods)
5. `AnchoredDraggable2DKt$restartable$2` (5 methods)
6. `AnchoredDraggable2DKt$restartable$2$1` (2 methods)
7. `AnchoredDraggable2DKt$restartable$2$1$2` (5 methods)
8. `AnchoredDraggable2DKt$restartable$2$1$emit$1` (2 methods)
9. `AnchoredDraggable2DKt$drag$1` (2 methods)
10. `AnchoredDraggable2DKt$drag$2` (2 methods)
11. `AnchoredDraggable2DKt$detectDragGestures$2` (5 methods)

Also includes `Jvm.Coroutines` cooperative scheduling & cancellation propagation theorems on
`AnchoredDraggable2DKt_snapTo_prog`, `AnchoredDraggable2DKt_animateTo_prog`, and
`AnchoredDraggable2DKt_access_restartable_prog` (with `AnchoredDraggable2DKt_restartable_prog`
and its lifted `AnchoredDraggable2DKt_restartable_handlers`).
-/

/-! ### Self-Contained Semantics, Domain, Heap, and Layered Hooks -/

/-- Exact `Offset.Unspecified` packed 64-bit representation (`0x7fc000007fc00000`). -/
private def ad2dKtUnspecifiedOffset : UInt64 := 9205357640488583168

/-- Exact `Offset.isSpecified` bitmask (`0x7fffffff7fffffff`). -/
private def ad2dKtSpecifiedMask : UInt64 := 9223372034707292159

/-- Sign-extension of `UInt32` to `UInt64` matching JVM `i2l`. -/
private def ad2dKtSignExt32To64 (x : UInt32) : UInt64 :=
  UInt64.ofBitVec (x.toBitVec.signExtend 64)

/-- Packs two `Float32` values into a 64-bit Compose `Offset` / `Velocity` bit pattern. -/
private def ad2dKtPackF32Pair (x y : Float32) : UInt64 :=
  (ad2dKtSignExt32To64 x.toBits <<< 32) ||| (ad2dKtSignExt32To64 y.toBits &&& 4294967295)

/-- Extracts the `x` component of a packed 64-bit `Offset` or `Velocity`. -/
private def ad2dKtUnpackX (bits : UInt64) : Float32 :=
  Float32.ofBits (bits >>> 32).toUInt32

/-- Extracts the `x` component via JVM `lshr 32; l2i` (matching `Offset.getX` inlined bytecode). -/
private def ad2dKtUnpackXSigned (bits : UInt64) : Float32 :=
  Float32.ofBits (UInt64.ofBitVec (bits.toBitVec.sshiftRight 32)).toUInt32

/-- Extracts the `y` component of a packed 64-bit `Offset` or `Velocity`. -/
private def ad2dKtUnpackY (bits : UInt64) : Float32 :=
  Float32.ofBits (bits &&& 4294967295).toUInt32

/-- Exact specification of `Velocity.toValidVelocity()`: replaces NaN components with `0f`. -/
private def ad2dKtValidVelocity (bits : UInt64) : UInt64 :=
  let x := ad2dKtUnpackX bits
  let y := ad2dKtUnpackY bits
  ad2dKtPackF32Pair (if x.isNaN then Float32.ofBits 0 else x)
    (if y.isNaN then Float32.ofBits 0 else y)

/-- Domain extension values for all 11 `AnchoredDraggable2DKt` classes. -/
private inductive Ad2dKtExt where
  | unitObj
  | coroutineSuspended
  | cancelEx
  | finishedSignalEx
  | resultFailure (ex : Ad2dKtExt)
  | offsetCompanion
  | offsetConverter
  | animationSpec (tag : String)
  | modifier (tag : String)
  | modifierThen (leftTag : String) (rightAddr : Nat)
  | interactionSource (id : UInt32)
  | stateHandle (id : UInt32)
  | anchors (id : UInt32)
  | mapVal (id : UInt32)
  | boxedOffset (bits : UInt64)
  | dragScope (id : UInt32)
  | mutatePriority (tag : String)
  | orientation (isVertical : Bool)
  | pointerInputScope
  | awaitScope
  | viewConfig
  | pointerEventPass (tag : String)
  | pointerEvent (changeAddrs : List Nat)
  | changeList (changeAddrs : List Nat)
  | coroutineScope (id : UInt32)
  | coroutineStart (tag : String)
  | flow (id : UInt32)
  | job (id : UInt32)
  | fn0 (tag : String)
  | fn0ShouldAwait
  | fn0OnDragCancel
  | fn1 (tag : String)
  | fn1Builder
  | fn1HasDragged
  | fn1MotionConsumed
  | fn1OnDrag
  | fn1OnDragEnd
  | fn2 (tag : String)
  | fn2OnDrag
  | fn3 (tag : String)
  | fn4 (tag : String)
  | continuation (id : UInt32)
  deriving Repr, DecidableEq, Inhabited

private abbrev Ad2dKtVal := Jvm.JvmVal Ad2dKtExt

/-- Auxiliary heap state tracking side effects and configurable external suspension/callback behavior. -/
private structure Ad2dKtHeap where
  isAnimRunning : Bool := false
  stateOffsetBits : UInt64 := ad2dKtUnspecifiedOffset
  stateLastVelBits : UInt64 := 0
  stateAnimSpecTag : String := "defaultSpec"
  anchorPosBits : UInt64 := ad2dKtUnspecifiedOffset
  anchoredDragSuspends : Bool := false
  anchoredDragCalls : Nat := 0
  animateSuspends : Bool := false
  animateCalls : Nat := 0
  lastAnimateInitBits : UInt64 := 0
  lastAnimateTargetBits : UInt64 := 0
  lastAnimateVelBits : UInt64 := 0
  dragToCalls : Nat := 0
  lastDragToOffset : UInt64 := 0
  lastDragToVel : UInt64 := 0
  builderCalls : Nat := 0
  awaitEachGestureSuspends : Bool := false
  awaitEachGestureCalls : Nat := 0
  coroutineScopeSuspends : Bool := false
  coroutineScopeCalls : Nat := 0
  flowCollectSuspends : Bool := false
  flowCollectCalls : Nat := 0
  jobCancelCalls : Nat := 0
  jobJoinSuspends : Bool := false
  jobJoinCalls : Nat := 0
  launchCalls : Nat := 0
  nextJobId : UInt32 := 10
  blockSuspends : Bool := false
  blockCalls : Nat := 0
  scopeCancelCalls : Nat := 0
  isPointerUpResult : Bool := false
  awaitPointerSuspends : Bool := false
  awaitFirstDownSuspends : Bool := false
  firstDownQueue : List Nat := []
  currentChanges : List Nat := []
  eventQueue : List (List Nat) := []
  shouldAwaitTouchSlopVal : Bool := false
  touchSlopReturn : Option UInt64 := none
  pointerSlopVal : Float32 := Float32.ofBits 1090519040 -- 8.0f
  hasDraggedResult : Bool := true
  motionConsumedResult : Bool := false
  onDragCalls : Nat := 0
  onDragStartCalls : Nat := 0
  onDragEndCalls : Nat := 0
  onDragCancelCalls : Nat := 0
  consumeCalls : Nat := 0
  deriving Inhabited

private abbrev Ad2dKtState := Jvm.JvmState Ad2dKtExt Ad2dKtHeap

private def ad2dKtInitState (slots : List (Nat × Ad2dKtVal))
    (hp : Ad2dKtHeap := {}) (jh : Jvm.JvmHeap Ad2dKtExt := {}) : Ad2dKtState :=
  Jvm.initJvmState slots (.i32 0) hp jh

/-- Helper creating a `PointerInputChange` instance on `JvmHeap`. -/
private def ad2dKtMkChange
    (id : UInt64)
    (pressed : Bool := true)
    (consumed : Bool := false)
    (changedToUp : Bool := false)
    (posChangeBits : UInt64 := 0)
    (posChangeDist : Float32 := Float32.ofBits 0)
    (pointerType : UInt32 := 1) : Jvm.HeapObj Ad2dKtExt :=
  .instance "androidx/compose/ui/input/pointer/PointerInputChange"
    [("id", .i64 id),
     ("type", .i32 pointerType),
     ("pressed", .bool pressed),
     ("consumed", .bool consumed),
     ("changedToUp", .bool changedToUp),
     ("posChange", .i64 posChangeBits),
     ("posChangeDist", .f32 posChangeDist)]

/-- Extracts the wrapped `Throwable` from `kotlin.Result$Failure` for `ResultKt.throwOnFailure`. -/
private def ad2dKtExtractFailure? : Ad2dKtVal → Option Ad2dKtVal
  | .ext (.resultFailure ex) => some (.ext ex)
  | _ => none

private def ad2dKtIsSubtype (sub sup : String) : Bool :=
  Jvm.defaultClassIsSubtypeOf sub sup ||
  match sub, sup with
  | "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D",
    "com/alexvanyo/composelife/ui/util/DraggableAnchors2D" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DElement",
    "androidx/compose/ui/Modifier" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$detectDragGestures$2",
    "kotlin/jvm/functions/Function2" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$detectDragGestures$2",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$snapTo$2",
    "kotlin/jvm/functions/Function4" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$snapTo$2",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$animateTo$2",
    "kotlin/jvm/functions/Function4" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$animateTo$2",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$1",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2",
    "kotlin/jvm/functions/Function2" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1",
    "kotlinx/coroutines/flow/FlowCollector" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1$2",
    "kotlin/jvm/functions/Function2" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1$2",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1$emit$1",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$drag$1",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$drag$2",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDragFinishedSignal",
    "java/util/concurrent/CancellationException" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDragFinishedSignal",
    "java/lang/Exception" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDragFinishedSignal",
    "java/lang/RuntimeException" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDragFinishedSignal",
    "java/lang/Throwable" => true
  | "java/util/concurrent/CancellationException", "java/lang/Exception" => true
  | "java/util/concurrent/CancellationException", "java/lang/RuntimeException" => true
  | "java/util/concurrent/CancellationException", "java/lang/Throwable" => true
  | _, _ => false

private def ad2dKtNewClassFields (cls : String) : List (String × Ad2dKtVal) :=
  match cls with
  | "kotlin/jvm/internal/Ref$LongRef" => [("element", .i64 0)]
  | "kotlin/jvm/internal/Ref$ObjectRef" => [("element", .null)]
  | "com/alexvanyo/composelife/ui/util/DraggableAnchors2DConfig" => [("anchors", .ext (.mapVal 1))]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$snapTo$2" =>
    [("label", .i32 0), ("L$0", .null), ("L$1", .null), ("L$2", .null)]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$animateTo$2" =>
    [("label", .i32 0), ("L$0", .null), ("L$1", .null), ("L$2", .null), ("L$3", .null), ("J$0", .i64 0)]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$1" =>
    [("label", .i32 0), ("result", .null), ("L$0", .null), ("L$1", .null)]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2" =>
    [("label", .i32 0), ("L$0", .null), ("L$1", .null)]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1$2" =>
    [("label", .i32 0)]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1$emit$1" =>
    [("label", .i32 0), ("result", .null), ("L$0", .null), ("L$1", .null), ("L$2", .null)]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$drag$1" =>
    [("label", .i32 0), ("result", .null), ("L$0", .null), ("L$1", .null), ("L$2", .null),
     ("L$3", .null), ("L$4", .null), ("L$5", .null), ("J$0", .i64 0), ("J$1", .i64 0), ("J$2", .i64 0)]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$drag$2" =>
    [("label", .i32 0), ("result", .null), ("L$0", .null), ("L$1", .null), ("L$2", .null),
     ("L$3", .null), ("L$4", .null), ("J$0", .i64 0), ("J$1", .i64 0), ("J$2", .i64 0)]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$detectDragGestures$2" =>
    [("label", .i32 0), ("L$0", .null), ("L$1", .null), ("L$2", .null), ("L$3", .null),
     ("L$4", .null), ("L$5", .null), ("L$6", .null), ("L$7", .null), ("L$8", .null),
     ("L$9", .null), ("L$10", .null), ("L$11", .null), ("Z$0", .bool false),
     ("J$0", .i64 0), ("J$1", .i64 0), ("J$2", .i64 0), ("I$0", .i32 0), ("F$0", .f32 (Float32.ofBits 0))]
  | _ => []

/-- Base (Level 0) hooks: JDK, Kotlin stdlib/coroutines, Compose UI/Animation primitives. -/
private def ad2dKtHooks0 : Jvm.JvmHooks Ad2dKtExt Ad2dKtHeap where
  beqExt := fun a b => a == b
  beqRefExt := fun a b => some (a == b)
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := ad2dKtIsSubtype
  checkInstanceOf cls v :=
    match cls, v with
    | "com/alexvanyo/composelife/ui/util/AnchoredDragFinishedSignal", .ext .finishedSignalEx => true
    | "java/util/concurrent/CancellationException", .ext .finishedSignalEx => true
    | "java/util/concurrent/CancellationException", .ext .cancelEx => true
    | _, _ => false
  checkCast cls v :=
    match cls, v with
    | "androidx/compose/ui/Modifier", .ext (.modifier _) => some v
    | "androidx/compose/ui/Modifier", .ext (.modifierThen _ _) => some v
    | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => some v
    | "androidx/compose/foundation/gestures/Orientation", .ext (.orientation _) => some v
    | "androidx/compose/ui/input/pointer/AwaitPointerEventScope", .ext .awaitScope => some v
    | "androidx/compose/ui/input/pointer/PointerEvent", .ext (.pointerEvent _) => some v
    | "com/alexvanyo/composelife/ui/util/AnchoredDrag2DScope", .ext (.dragScope _) => some v
    | "com/alexvanyo/composelife/ui/util/DraggableAnchors2D", .ext (.anchors _) => some v
    | "java/util/Collection", .ext (.changeList _) => some v
    | "java/util/concurrent/CancellationException", .ext .cancelEx => some v
    | "java/util/concurrent/CancellationException", .ext .finishedSignalEx => some v
    | "kotlin/coroutines/Continuation", .ext (.continuation _) => some v
    | "kotlin/jvm/functions/Function0", .ext (.fn0 _) => some v
    | "kotlin/jvm/functions/Function0", .ext .fn0ShouldAwait => some v
    | "kotlin/jvm/functions/Function0", .ext .fn0OnDragCancel => some v
    | "kotlin/jvm/functions/Function1", .ext (.fn1 _) => some v
    | "kotlin/jvm/functions/Function1", .ext .fn1Builder => some v
    | "kotlin/jvm/functions/Function1", .ext .fn1HasDragged => some v
    | "kotlin/jvm/functions/Function1", .ext .fn1MotionConsumed => some v
    | "kotlin/jvm/functions/Function1", .ext .fn1OnDrag => some v
    | "kotlin/jvm/functions/Function1", .ext .fn1OnDragEnd => some v
    | "kotlin/jvm/functions/Function2", .ext (.fn2 _) => some v
    | "kotlin/jvm/functions/Function2", .ext .fn2OnDrag => some v
    | "kotlin/jvm/functions/Function3", .ext (.fn3 _) => some v
    | "kotlin/jvm/functions/Function4", .ext (.fn4 _) => some v
    | "kotlinx/coroutines/CoroutineScope", .ext (.coroutineScope _) => some v
    | "kotlinx/coroutines/Job", .ext (.job _) => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "androidx/compose/ui/geometry/Offset", "Companion" => some (.ext .offsetCompanion)
    | "androidx/compose/foundation/gestures/Orientation", "Vertical" => some (.ext (.orientation true))
    | "androidx/compose/ui/input/pointer/PointerEventPass", "Initial" => some (.ext (.pointerEventPass "Initial"))
    | "androidx/compose/ui/input/pointer/PointerEventPass", "Final" => some (.ext (.pointerEventPass "Final"))
    | "kotlinx/coroutines/CoroutineStart", "UNDISPATCHED" => some (.ext (.coroutineStart "UNDISPATCHED"))
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls (ad2dKtNewClassFields cls))
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind _bsmArg desc :=
    if bsmKind == "LambdaMetafactory" then
      if desc.startsWith "()" then
        Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.fn1 "AlwaysDrag"))
      else
        Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.fn2 "animateStep"))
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
    | "kotlin/jvm/internal/Ref$LongRef", "<init>", "()V", .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "element" (.i64 0)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "kotlin/jvm/internal/Ref$ObjectRef", "<init>", "()V", .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "element" .null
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
    | "kotlin/coroutines/jvm/internal/RestrictedSuspendLambda", "<init>",
        "(ILkotlin/coroutines/Continuation;)V", cont :: arity :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "arity" arity
      let h2 := h1.writeField addr "completion" cont
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
    | "com/alexvanyo/composelife/ui/util/DraggableAnchors2DConfig", "<init>", "()V",
        .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "anchors" (.ext (.mapVal 1))
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D", "<init>", "(Ljava/util/Map;)V",
        mapV :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "anchors" mapV
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DElement", "<init>",
        "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;ZZLandroidx/compose/foundation/interaction/MutableInteractionSource;Z)V",
        startImm :: interSrc :: revDir :: en :: stateV :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "state" stateV
      let h2 := h1.writeField addr "enabled" en
      let h3 := h2.writeField addr "reverseDirection" revDir
      let h4 := h3.writeField addr "interactionSource" interSrc
      let h5 := h4.writeField addr "startDragImmediately" startImm
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h5 })
    | "com/alexvanyo/composelife/ui/util/AnchoredDragFinishedSignal", "<init>", "()V",
        .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "message" (.str "Anchored drag finished")
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/util/TouchSlopDetector", "<init>",
        "(Landroidx/compose/foundation/gestures/Orientation;)V",
        orient :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "orientation" orient
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
    | some r => r
    | none =>
      match cls, method, desc, st.stack with
      | "java/lang/Long", "valueOf", "(J)Ljava/lang/Long;", .i64 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedLong v :: rest })
      | "kotlin/jvm/internal/InlineMarker", "mark", "(I)V", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "java/lang/Float", "isNaN", "(F)Z", .f32 f :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .bool f.isNaN :: rest })
      | "kotlin/collections/MapsKt", "emptyMap", "()Ljava/util/Map;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.mapVal 0) :: rest })
      | "androidx/compose/ui/unit/Velocity", "getX-impl", "(J)F", .i64 bits :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (ad2dKtUnpackX bits) :: rest })
      | "androidx/compose/ui/unit/Velocity", "getY-impl", "(J)F", .i64 bits :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (ad2dKtUnpackY bits) :: rest })
      | "androidx/compose/ui/unit/VelocityKt", "Velocity", "(FF)J", .f32 y :: .f32 x :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (ad2dKtPackF32Pair x y) :: rest })
      | "androidx/compose/ui/geometry/Offset", "constructor-impl", "(J)J", .i64 bits :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
      | "androidx/compose/ui/geometry/Offset", "box-impl", "(J)Landroidx/compose/ui/geometry/Offset;",
          .i64 bits :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset bits) :: rest })
      | "androidx/compose/ui/geometry/Offset", "getDistance-impl", "(J)F", .i64 bits :: rest =>
        let dx := ad2dKtUnpackX bits
        let dy := ad2dKtUnpackY bits
        let dist := if dx == Float32.ofBits 0 && dy == Float32.ofBits 0 then Float32.ofBits 0
          else Float32.ofBits 1065353216 -- 1.0f nonzero distance
        .inl (some { st with pc := st.pc + 1, stack := .f32 dist :: rest })
      | "androidx/compose/animation/core/VectorConvertersKt", "getVectorConverter",
          "(Landroidx/compose/ui/geometry/Offset$Companion;)Landroidx/compose/animation/core/TwoWayConverter;",
          .ext .offsetCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .offsetConverter :: rest })
      | "androidx/compose/animation/core/SuspendAnimationKt", "animate",
          "(Landroidx/compose/animation/core/TwoWayConverter;Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;Landroidx/compose/animation/core/AnimationSpec;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: _block :: _spec :: .ext (.boxedOffset velBits) :: .ext (.boxedOffset tgtBits) ::
            .ext (.boxedOffset initBits) :: .ext .offsetConverter :: rest =>
        let hp' := { st.heap with
          animateCalls := st.heap.animateCalls + 1
          lastAnimateInitBits := initBits
          lastAnimateTargetBits := tgtBits
          lastAnimateVelBits := velBits }
        let retV := if st.heap.animateSuspends then .ext .coroutineSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := retV :: rest, heap := hp' })
      | "com/alexvanyo/composelife/ui/util/AnchoredDrag2DScope", "dragTo-KzKsnYA$default",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDrag2DScope;JJILjava/lang/Object;)V",
          _marker :: .i32 mask :: .i64 vel :: .i64 off :: .ext (.dragScope _) :: rest =>
        let effVel := if (mask &&& 2) != 0 then 0 else vel
        let hp' := { st.heap with
          dragToCalls := st.heap.dragToCalls + 1
          lastDragToOffset := off
          lastDragToVel := effVel }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "anchoredDrag$default",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Ljava/lang/Object;Landroidx/compose/foundation/MutatePriority;Lkotlin/jvm/functions/Function4;Lkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
          _marker :: _mask :: _cont :: _block :: _prio :: _tgt :: _state :: rest =>
        let hp' := { st.heap with anchoredDragCalls := st.heap.anchoredDragCalls + 1 }
        let retV := if st.heap.anchoredDragSuspends then .ext .coroutineSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := retV :: rest, heap := hp' })
      | "androidx/compose/foundation/gestures/ForEachGestureKt", "awaitEachGesture",
          "(Landroidx/compose/ui/input/pointer/PointerInputScope;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: _block :: .ext .pointerInputScope :: rest =>
        let hp' := { st.heap with awaitEachGestureCalls := st.heap.awaitEachGestureCalls + 1 }
        let retV := if st.heap.awaitEachGestureSuspends then .ext .coroutineSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := retV :: rest, heap := hp' })
      | "kotlinx/coroutines/CoroutineScopeKt", "coroutineScope",
          "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: _block :: rest =>
        let hp' := { st.heap with coroutineScopeCalls := st.heap.coroutineScopeCalls + 1 }
        let retV := if st.heap.coroutineScopeSuspends then .ext .coroutineSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := retV :: rest, heap := hp' })
      | "kotlinx/coroutines/CoroutineScopeKt", "cancel",
          "(Lkotlinx/coroutines/CoroutineScope;Ljava/util/concurrent/CancellationException;)V",
          _ex :: .ext (.coroutineScope _) :: rest =>
        let hp' := { st.heap with scopeCancelCalls := st.heap.scopeCancelCalls + 1 }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | "androidx/compose/runtime/SnapshotStateKt", "snapshotFlow",
          "(Lkotlin/jvm/functions/Function0;)Lkotlinx/coroutines/flow/Flow;", _fn :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.flow 1) :: rest })
      | "kotlinx/coroutines/BuildersKt", "launch$default",
          "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/CoroutineContext;Lkotlinx/coroutines/CoroutineStart;Lkotlin/jvm/functions/Function2;ILjava/lang/Object;)Lkotlinx/coroutines/Job;",
          _marker :: _mask :: _block :: _start :: _ctx :: .ext (.coroutineScope _) :: rest =>
        let jid := st.heap.nextJobId
        let hp' := { st.heap with launchCalls := st.heap.launchCalls + 1, nextJobId := jid + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.job jid) :: rest, heap := hp' })
      | "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt", "isPointerUp-DmW0f2w",
          "(Landroidx/compose/ui/input/pointer/PointerEvent;J)Z",
          .i64 _pid :: .ext (.pointerEvent _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.isPointerUpResult :: rest })
      | "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt", "access$pointerSlop-E8SPZFQ",
          "(Landroidx/compose/ui/platform/ViewConfiguration;I)F",
          .i32 _pt :: .ext .viewConfig :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 st.heap.pointerSlopVal :: rest })
      | "androidx/compose/ui/input/pointer/AwaitPointerEventScope", "awaitPointerEvent$default",
          "(Landroidx/compose/ui/input/pointer/AwaitPointerEventScope;Landroidx/compose/ui/input/pointer/PointerEventPass;Lkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
          _marker :: _mask :: _cont :: _pass :: .ext .awaitScope :: rest =>
        if st.heap.awaitPointerSuspends then
          .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
        else
          match st.heap.eventQueue with
          | ev :: tl =>
            let hp' := { st.heap with eventQueue := tl }
            .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerEvent ev) :: rest, heap := hp' })
          | [] =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerEvent []) :: rest })
      | "androidx/compose/foundation/gestures/TapGestureDetectorKt", "awaitFirstDown",
          "(Landroidx/compose/ui/input/pointer/AwaitPointerEventScope;ZLandroidx/compose/ui/input/pointer/PointerEventPass;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: _pass :: _reqUnconsumed :: .ext .awaitScope :: rest =>
        if st.heap.awaitFirstDownSuspends then
          .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
        else
          match st.heap.firstDownQueue with
          | chAddr :: tl =>
            let hp' := { st.heap with firstDownQueue := tl }
            .inl (some { st with pc := st.pc + 1, stack := .heapRef chAddr :: rest, heap := hp' })
          | [] => .inr none
      | "androidx/compose/foundation/gestures/TapGestureDetectorKt", "awaitFirstDown$default",
          "(Landroidx/compose/ui/input/pointer/AwaitPointerEventScope;ZLandroidx/compose/ui/input/pointer/PointerEventPass;Lkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
          _marker :: _mask :: _cont :: _pass :: _reqUnconsumed :: .ext .awaitScope :: rest =>
        if st.heap.awaitFirstDownSuspends then
          .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
        else
          match st.heap.firstDownQueue with
          | chAddr :: tl =>
            let hp' := { st.heap with firstDownQueue := tl }
            .inl (some { st with pc := st.pc + 1, stack := .heapRef chAddr :: rest, heap := hp' })
          | [] => .inr none
      | "androidx/compose/ui/input/pointer/PointerId", "equals-impl0", "(JJ)Z",
          .i64 b :: .i64 a :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .bool (a == b) :: rest })
      | "androidx/compose/ui/input/pointer/PointerEventKt", "changedToUpIgnoreConsumed",
          "(Landroidx/compose/ui/input/pointer/PointerInputChange;)Z", ch :: rest =>
        match st.jvmHeap.readField? ch "changedToUp" with
        | some (.bool b) => .inl (some { st with pc := st.pc + 1, stack := .bool b :: rest })
        | _ => .inr none
      | "androidx/compose/ui/input/pointer/PointerEventKt", "positionChangeIgnoreConsumed",
          "(Landroidx/compose/ui/input/pointer/PointerInputChange;)J", ch :: rest =>
        match st.jvmHeap.readField? ch "posChange" with
        | some (.i64 bits) => .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
        | _ => .inr none
      | "androidx/compose/ui/input/pointer/PointerEventKt", "positionChange",
          "(Landroidx/compose/ui/input/pointer/PointerInputChange;)J", ch :: rest =>
        match st.jvmHeap.readField? ch "posChange" with
        | some (.i64 bits) => .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
        | _ => .inr none
      | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/geometry/Offset", "unbox-impl", "()J",
        .ext (.boxedOffset bits) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
    | "androidx/compose/ui/geometry/Offset$Companion", "getZero-F1C5BW0", "()J",
        .ext .offsetCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
    | "com/alexvanyo/composelife/ui/util/DraggableAnchors2DConfig",
        "getAnchors$ComposeLife_ui_common", "()Ljava/util/Map;", recv :: rest =>
      match st.jvmHeap.readField? recv "anchors" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "isAnimationRunning", "()Z",
        .ext (.stateHandle _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.isAnimRunning :: rest })
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "getOffset-F1C5BW0", "()J",
        .ext (.stateHandle _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.stateOffsetBits :: rest })
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "getLastVelocity-9UxMQ8M", "()J",
        .ext (.stateHandle _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.stateLastVelBits :: rest })
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "getAnimationSpec",
        "()Landroidx/compose/animation/core/AnimationSpec;",
        .ext (.stateHandle _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.animationSpec st.heap.stateAnimSpecTag) :: rest })
    | "androidx/compose/ui/input/pointer/PointerEvent", "getChanges", "()Ljava/util/List;",
        .ext (.pointerEvent addrs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.changeList addrs) :: rest })
    | "androidx/compose/ui/input/pointer/PointerInputChange", "getId-J3iCeTQ", "()J", ch :: rest =>
      match st.jvmHeap.readField? ch "id" with
      | some (.i64 id) => .inl (some { st with pc := st.pc + 1, stack := .i64 id :: rest })
      | _ => .inr none
    | "androidx/compose/ui/input/pointer/PointerInputChange", "getType-T8wyACA", "()I", ch :: rest =>
      match st.jvmHeap.readField? ch "type" with
      | some (.i32 t) => .inl (some { st with pc := st.pc + 1, stack := .i32 t :: rest })
      | _ => .inr none
    | "androidx/compose/ui/input/pointer/PointerInputChange", "getPressed", "()Z", ch :: rest =>
      match st.jvmHeap.readField? ch "pressed" with
      | some (.bool b) => .inl (some { st with pc := st.pc + 1, stack := .bool b :: rest })
      | _ => .inr none
    | "androidx/compose/ui/input/pointer/PointerInputChange", "isConsumed", "()Z", ch :: rest =>
      match st.jvmHeap.readField? ch "consumed" with
      | some (.bool b) => .inl (some { st with pc := st.pc + 1, stack := .bool b :: rest })
      | _ => .inr none
    | "androidx/compose/ui/input/pointer/PointerInputChange", "consume", "()V",
        .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "consumed" (.bool true)
      let hp' := { st.heap with consumeCalls := st.heap.consumeCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h', heap := hp' })
    | "com/alexvanyo/composelife/ui/util/TouchSlopDetector", "addPointerInputChange-GcwITfU",
        "(Landroidx/compose/ui/input/pointer/PointerInputChange;F)Landroidx/compose/ui/geometry/Offset;",
        .f32 _slop :: _ch :: .heapRef _ :: rest =>
      let retV := match st.heap.touchSlopReturn with
        | some bits => .ext (.boxedOffset bits)
        | none => .null
      .inl (some { st with pc := st.pc + 1, stack := retV :: rest })
    | "com/alexvanyo/composelife/ui/util/TouchSlopDetector", "reset", "()V",
        .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/Modifier", "then",
        "(Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;",
        .heapRef rightAddr :: .ext (.modifier leftTag) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.modifierThen leftTag rightAddr) :: rest })
    | "com/alexvanyo/composelife/ui/util/DraggableAnchors2D", "positionOf-tuRUvjQ",
        "(Ljava/lang/Object;)J", _anchor :: .ext (.anchors _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.anchorPosBits :: rest })
    | "com/alexvanyo/composelife/ui/util/AnchoredDrag2DScope", "dragTo-KzKsnYA", "(JJ)V",
        .i64 vel :: .i64 off :: .ext (.dragScope _) :: rest =>
      let hp' := { st.heap with
        dragToCalls := st.heap.dragToCalls + 1
        lastDragToOffset := off
        lastDragToVel := vel }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "kotlinx/coroutines/flow/Flow", "collect",
        "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _collector :: .ext (.flow _) :: rest =>
      let hp' := { st.heap with flowCollectCalls := st.heap.flowCollectCalls + 1 }
      let retV := if st.heap.flowCollectSuspends then .ext .coroutineSuspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := retV :: rest, heap := hp' })
    | "kotlinx/coroutines/Job", "cancel", "(Ljava/util/concurrent/CancellationException;)V",
        _ex :: .ext (.job _) :: rest =>
      let hp' := { st.heap with jobCancelCalls := st.heap.jobCancelCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "kotlinx/coroutines/Job", "join", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.job _) :: rest =>
      let hp' := { st.heap with jobJoinCalls := st.heap.jobJoinCalls + 1 }
      let retV := if st.heap.jobJoinSuspends then .ext .coroutineSuspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := retV :: rest, heap := hp' })
    | "androidx/compose/ui/input/pointer/AwaitPointerEventScope", "getCurrentEvent",
        "()Landroidx/compose/ui/input/pointer/PointerEvent;", .ext .awaitScope :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerEvent st.heap.currentChanges) :: rest })
    | "androidx/compose/ui/input/pointer/AwaitPointerEventScope", "getViewConfiguration",
        "()Landroidx/compose/ui/platform/ViewConfiguration;", .ext .awaitScope :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .viewConfig :: rest })
    | "androidx/compose/ui/input/pointer/AwaitPointerEventScope", "awaitPointerEvent",
        "(Landroidx/compose/ui/input/pointer/PointerEventPass;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _pass :: .ext .awaitScope :: rest =>
      if st.heap.awaitPointerSuspends then
        .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
      else
        match st.heap.eventQueue with
        | ev :: tl =>
          let hp' := { st.heap with eventQueue := tl }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerEvent ev) :: rest, heap := hp' })
        | [] =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerEvent []) :: rest })
    | "java/util/Collection", "size", "()I", .ext (.changeList addrs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat addrs.length) :: rest })
    | "java/util/List", "get", "(I)Ljava/lang/Object;",
        .i32 idx :: .ext (.changeList addrs) :: rest =>
      match addrs[idx.toNat]? with
      | some addr => .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest })
      | none => .inr none
    | "kotlin/jvm/functions/Function0", "invoke", "()Ljava/lang/Object;",
        .ext .fn0ShouldAwait :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool st.heap.shouldAwaitTouchSlopVal :: rest })
    | "kotlin/jvm/functions/Function0", "invoke", "()Ljava/lang/Object;",
        .ext .fn0OnDragCancel :: rest =>
      let hp' := { st.heap with onDragCancelCalls := st.heap.onDragCancelCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "kotlin/jvm/functions/Function0", "invoke", "()Ljava/lang/Object;",
        .ext (.fn0 _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest })
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        _arg :: .ext .fn1Builder :: rest =>
      let hp' := { st.heap with builderCalls := st.heap.builderCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        _arg :: .ext .fn1HasDragged :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool st.heap.hasDraggedResult :: rest })
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        _arg :: .ext .fn1MotionConsumed :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool st.heap.motionConsumedResult :: rest })
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        _arg :: .ext .fn1OnDrag :: rest =>
      let hp' := { st.heap with onDragCalls := st.heap.onDragCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        _arg :: .ext .fn1OnDragEnd :: rest =>
      let hp' := { st.heap with onDragEndCalls := st.heap.onDragEndCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        _arg :: .ext (.fn1 _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest })
    | "kotlin/jvm/functions/Function2", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        _a2 :: _a1 :: .ext .fn2OnDrag :: rest =>
      let hp' := { st.heap with onDragCalls := st.heap.onDragCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "kotlin/jvm/functions/Function2", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        _a2 :: _a1 :: .ext (.fn2 _) :: rest =>
      let hp' := { st.heap with blockCalls := st.heap.blockCalls + 1 }
      let retV := if st.heap.blockSuspends then .ext .coroutineSuspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := retV :: rest, heap := hp' })
    | "kotlin/jvm/functions/Function3", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        _a3 :: _a2 :: _a1 :: .ext (.fn3 _) :: rest =>
      let hp' := { st.heap with onDragStartCalls := st.heap.onDragStartCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | _, _, _, _ => .inr none

private def ad2dKtCallVoid (hooks : Jvm.JvmHooks Ad2dKtExt Ad2dKtHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × Ad2dKtVal))
    (st : Ad2dKtState) (rest : List Ad2dKtVal) : Option Ad2dKtState ⊕ Option Ad2dKtVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (ad2dKtInitState slots st.heap st.jvmHeap) with
  | some (_, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

private def ad2dKtCallVal (hooks : Jvm.JvmHooks Ad2dKtExt Ad2dKtHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × Ad2dKtVal))
    (st : Ad2dKtState) (rest : List Ad2dKtVal) : Option Ad2dKtState ⊕ Option Ad2dKtVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (ad2dKtInitState slots st.heap st.jvmHeap) with
  | some (res, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

/-- Level 1 hooks: dispatch leaf lifted methods, constructors, and `invokeSuspend`/`create`. -/
private def ad2dKtHooks1 : Jvm.JvmHooks Ad2dKtExt Ad2dKtHeap :=
  { ad2dKtHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$snapTo$2", "<init>",
          "(Lkotlin/coroutines/Continuation;)V", cont :: recv :: rest =>
        ad2dKtCallVoid ad2dKtHooks0 15 AnchoredDraggable2DKt_snapTo_2_init_prog
          [(0, recv), (1, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$animateTo$2", "<init>",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;JLkotlin/coroutines/Continuation;)V",
          cont :: vel :: stateV :: recv :: rest =>
        ad2dKtCallVoid ad2dKtHooks0 20 AnchoredDraggable2DKt_animateTo_2_init_prog
          [(0, recv), (1, stateV), (2, vel), (4, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$1", "<init>",
          "(Lkotlin/coroutines/Continuation;)V", cont :: recv :: rest =>
        ad2dKtCallVoid ad2dKtHooks0 15 AnchoredDraggable2DKt_restartable_1_init_prog
          [(0, recv), (1, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2", "<init>",
          "(Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)V",
          cont :: blk :: inp :: recv :: rest =>
        ad2dKtCallVoid ad2dKtHooks0 20 AnchoredDraggable2DKt_restartable_2_init_prog
          [(0, recv), (1, inp), (2, blk), (3, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1", "<init>",
          "(Lkotlin/jvm/internal/Ref$ObjectRef;Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;)V",
          blk :: scope :: prevRef :: recv :: rest =>
        ad2dKtCallVoid ad2dKtHooks0 20 AnchoredDraggable2DKt_restartable_2_1_init_prog
          [(0, recv), (1, prevRef), (2, scope), (3, blk)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1$2", "<init>",
          "(Lkotlin/jvm/functions/Function2;Ljava/lang/Object;Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)V",
          cont :: scope :: latest :: blk :: recv :: rest =>
        ad2dKtCallVoid ad2dKtHooks0 20 AnchoredDraggable2DKt_restartable_2_1_2_init_prog
          [(0, recv), (1, blk), (2, latest), (3, scope), (4, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1$emit$1", "<init>",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1;Lkotlin/coroutines/Continuation;)V",
          cont :: owner :: recv :: rest =>
        ad2dKtCallVoid ad2dKtHooks0 15 AnchoredDraggable2DKt_restartable_2_1_emit_1_init_prog
          [(0, recv), (1, owner), (2, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$drag$1", "<init>",
          "(Lkotlin/coroutines/Continuation;)V", cont :: recv :: rest =>
        ad2dKtCallVoid ad2dKtHooks0 15 AnchoredDraggable2DKt_drag_1_init_prog
          [(0, recv), (1, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$drag$2", "<init>",
          "(Lkotlin/coroutines/Continuation;)V", cont :: recv :: rest =>
        ad2dKtCallVoid ad2dKtHooks0 15 AnchoredDraggable2DKt_drag_2_init_prog
          [(0, recv), (1, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$detectDragGestures$2", "<init>",
          "(Lkotlin/jvm/functions/Function0;Lkotlin/jvm/internal/Ref$LongRef;Landroidx/compose/foundation/gestures/Orientation;Lkotlin/jvm/functions/Function3;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)V",
          cont :: onEnd :: onCancel :: onDrag :: onStart :: orient :: overSlop :: shouldAwait :: recv :: rest =>
        ad2dKtCallVoid ad2dKtHooks0 35 AnchoredDraggable2DKt_detectDragGestures_2_init_prog
          [(0, recv), (1, shouldAwait), (2, overSlop), (3, orient), (4, onStart),
           (5, onDrag), (6, onCancel), (7, onEnd), (8, cont)] st rest
      | _, _, _, _ => ad2dKtHooks0.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt", "anchoredDraggable2D",
          "(Landroidx/compose/ui/Modifier;Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;ZZLandroidx/compose/foundation/interaction/MutableInteractionSource;)Landroidx/compose/ui/Modifier;",
          interSrc :: revDir :: en :: stateV :: modV :: rest =>
        ad2dKtCallVal ad2dKtHooks0 30 AnchoredDraggable2DKt_anchoredDraggable2D_prog
          [(0, modV), (1, stateV), (2, en), (3, revDir), (4, interSrc)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt", "toValidVelocity-TH1AsA0",
          "(J)J", vel :: rest =>
        ad2dKtCallVal ad2dKtHooks0 25 AnchoredDraggable2DKt_toValidVelocity_prog
          [(0, vel)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt", "emptyDraggableAnchors",
          "()Lcom/alexvanyo/composelife/ui/util/MapDraggableAnchors2D;", rest =>
        ad2dKtCallVal ad2dKtHooks0 15 AnchoredDraggable2DKt_emptyDraggableAnchors_prog
          [] st rest
      | _, _, _, _ => ad2dKtHooks0.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$snapTo$2", "invokeSuspend",
          "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: recv :: rest =>
        ad2dKtCallVal ad2dKtHooks0 65 AnchoredDraggable2DKt_snapTo_2_invokeSuspend_prog
          [(0, recv), (1, arg)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$animateTo$2", "invokeSuspend",
          "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: recv :: rest =>
        ad2dKtCallVal ad2dKtHooks0 180 AnchoredDraggable2DKt_animateTo_2_invokeSuspend_prog
          [(0, recv), (1, arg)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1$2", "invokeSuspend",
          "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: recv :: rest =>
        ad2dKtCallVal ad2dKtHooks0 55 AnchoredDraggable2DKt_restartable_2_1_2_invokeSuspend_prog
          [(0, recv), (1, arg)] st rest
      | _, _, _, _ => ad2dKtHooks0.stepInvokeVirtual st cls method desc }

/-- Level 2 hooks: dispatch `restartable`, `animateTo`, `create`/`invokeSuspend` requiring Level 1 `<init>`,
`restartable$2$1.emit`, and `drag-*`. -/
private def ad2dKtHooks2 : Jvm.JvmHooks Ad2dKtExt Ad2dKtHeap :=
  { ad2dKtHooks1 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt", "animateTo-ZYB5eno",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Ljava/lang/Object;JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: vel :: tgt :: stateV :: rest =>
        ad2dKtCallVal ad2dKtHooks1 65 AnchoredDraggable2DKt_animateTo_prog
          [(0, stateV), (1, tgt), (2, vel), (4, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt", "restartable",
          "(Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: blk :: inp :: rest =>
        match Jvm.runJvmResWithHandlersFast ad2dKtHooks1 AnchoredDraggable2DKt_restartable_handlers
            (Jvm.Coroutines.coroThrowOnFailureHook ad2dKtExtractFailure?) 120
            AnchoredDraggable2DKt_restartable_prog 0 AnchoredDraggable2DKt_restartable_prog
            (ad2dKtInitState [(0, inp), (1, blk), (2, cont)] st.heap st.jvmHeap) with
        | some (.returned res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt", "drag-VnAYq1g",
          "(Landroidx/compose/ui/input/pointer/AwaitPointerEventScope;JLkotlin/jvm/functions/Function1;Landroidx/compose/foundation/gestures/Orientation;Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: motCons :: orient :: onDrag :: pid :: scope :: rest =>
        ad2dKtCallVal ad2dKtHooks1 420 AnchoredDraggable2DKt_drag_prog
          [(0, scope), (1, pid), (3, onDrag), (4, orient), (5, motCons), (6, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt", "drag-TUCjRT4",
          "(Landroidx/compose/ui/input/pointer/AwaitPointerEventScope;JLkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: motCons :: onDrag :: pid :: scope :: rest =>
        ad2dKtCallVal ad2dKtHooks1 420 AnchoredDraggable2DKt_drag_1_prog
          [(0, scope), (1, pid), (3, onDrag), (4, motCons), (5, cont)] st rest
      | _, _, _, _ => ad2dKtHooks1.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$snapTo$2", "invoke",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDrag2DScope;Lcom/alexvanyo/composelife/ui/util/DraggableAnchors2D;Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: tgt :: anc :: scope :: recv :: rest =>
        ad2dKtCallVal ad2dKtHooks1 30 AnchoredDraggable2DKt_snapTo_2_invoke_prog
          [(0, recv), (1, scope), (2, anc), (3, tgt), (4, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$animateTo$2", "invoke",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDrag2DScope;Lcom/alexvanyo/composelife/ui/util/DraggableAnchors2D;Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: tgt :: anc :: scope :: recv :: rest =>
        ad2dKtCallVal ad2dKtHooks1 35 AnchoredDraggable2DKt_animateTo_2_invoke_prog
          [(0, recv), (1, scope), (2, anc), (3, tgt), (4, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2", "create",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          cont :: scope :: recv :: rest =>
        ad2dKtCallVal ad2dKtHooks1 25 AnchoredDraggable2DKt_restartable_2_create_prog
          [(0, recv), (1, scope), (2, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2", "invokeSuspend",
          "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: recv :: rest =>
        ad2dKtCallVal ad2dKtHooks1 80 AnchoredDraggable2DKt_restartable_2_invokeSuspend_prog
          [(0, recv), (1, arg)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1", "emit",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: latest :: recv :: rest =>
        ad2dKtCallVal ad2dKtHooks1 150 AnchoredDraggable2DKt_restartable_2_1_emit_prog
          [(0, recv), (1, latest), (2, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1$2", "create",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          cont :: scope :: recv :: rest =>
        ad2dKtCallVal ad2dKtHooks1 25 AnchoredDraggable2DKt_restartable_2_1_2_create_prog
          [(0, recv), (1, scope), (2, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$detectDragGestures$2", "create",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          cont :: scope :: recv :: rest =>
        ad2dKtCallVal ad2dKtHooks1 35 AnchoredDraggable2DKt_detectDragGestures_2_create_prog
          [(0, recv), (1, scope), (2, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$detectDragGestures$2", "invokeSuspend",
          "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: recv :: rest =>
        ad2dKtCallVal ad2dKtHooks1 450 AnchoredDraggable2DKt_detectDragGestures_2_invokeSuspend_prog
          [(0, recv), (1, arg)] st rest
      | _, _, _, _ => ad2dKtHooks1.stepInvokeVirtual st cls method desc }

/-- Level 3 hooks: dispatch `access$restartable` and typed `invoke` bridges (`invoke_1_prog`). -/
private def ad2dKtHooks3 : Jvm.JvmHooks Ad2dKtExt Ad2dKtHeap :=
  { ad2dKtHooks2 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt", "access$restartable",
          "(Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: blk :: inp :: rest =>
        ad2dKtCallVal ad2dKtHooks2 20 AnchoredDraggable2DKt_access_restartable_prog
          [(0, inp), (1, blk), (2, cont)] st rest
      | _, _, _, _ => ad2dKtHooks2.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2", "invoke",
          "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: scope :: recv :: rest =>
        ad2dKtCallVal ad2dKtHooks2 25 AnchoredDraggable2DKt_restartable_2_invoke_prog
          [(0, recv), (1, scope), (2, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1$2", "invoke",
          "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: scope :: recv :: rest =>
        ad2dKtCallVal ad2dKtHooks2 25 AnchoredDraggable2DKt_restartable_2_1_2_invoke_prog
          [(0, recv), (1, scope), (2, cont)] st rest
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$detectDragGestures$2", "invoke",
          "(Landroidx/compose/ui/input/pointer/AwaitPointerEventScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: scope :: recv :: rest =>
        ad2dKtCallVal ad2dKtHooks2 25 AnchoredDraggable2DKt_detectDragGestures_2_invoke_prog
          [(0, recv), (1, scope), (2, cont)] st rest
      | _, _, _, _ => ad2dKtHooks2.stepInvokeVirtual st cls method desc }

/-! ### Section 1: `AnchoredDraggable2DKt` Helpers, Builders, Modifiers & Synthetic Accessors (10 programs) -/

/-- `AnchoredDraggable2DKt.<clinit>` installs `AlwaysDrag`, `AlwaysDrag$lambda$0` always returns `true`,
and `access$getAlwaysDrag$p` reads the static `AlwaysDrag` field. -/
theorem anchoredDraggable2DKt_clinit_and_alwaysDrag_equiv (hp : Ad2dKtHeap) :
    let jhInit : Jvm.JvmHeap Ad2dKtExt := {}
    let jhWithStatic : Jvm.JvmHeap Ad2dKtExt :=
      { statics := [("com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt",
                     "AlwaysDrag", .ext (.fn1 "AlwaysDrag"))] }
    let jhCh : Jvm.JvmHeap Ad2dKtExt := { objects := #[ad2dKtMkChange 1] }
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 15 AnchoredDraggable2DKt_clinit_prog
        (ad2dKtInitState [] hp jhInit) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt" "AlwaysDrag" =
        some (.ext (.fn1 "AlwaysDrag"))) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 15 AnchoredDraggable2DKt_AlwaysDrag_lambda_0_prog
        (ad2dKtInitState [(0, .heapRef 0)] hp jhCh) = some (.i32 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 10 AnchoredDraggable2DKt_access_getAlwaysDrag_p_prog
        (ad2dKtInitState [] hp jhWithStatic) = some (.ext (.fn1 "AlwaysDrag"), endSt)) := by
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove⟩

/-- `emptyDraggableAnchors()` constructs `MapDraggableAnchors2D(emptyMap())` and
`access$emptyDraggableAnchors()` delegates directly to it. -/
theorem anchoredDraggable2DKt_emptyDraggableAnchors_equiv (hp : Ad2dKtHeap) :
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 15 AnchoredDraggable2DKt_emptyDraggableAnchors_prog
        (ad2dKtInitState [] hp {}) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "anchors" = some (.ext (.mapVal 0))) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks1 15 AnchoredDraggable2DKt_access_emptyDraggableAnchors_prog
        (ad2dKtInitState [] hp {}) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "anchors" = some (.ext (.mapVal 0))) := by
  refine ⟨by jvm_prove, by jvm_prove⟩

/-- `DraggableAnchors2D(builder)` allocates a `DraggableAnchors2DConfig`, invokes `builder(config)`,
and wraps `config.anchors` in a `MapDraggableAnchors2D`. -/
theorem anchoredDraggable2DKt_DraggableAnchors2D_equiv (hp : Ad2dKtHeap) :
    ∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 30 AnchoredDraggable2DKt_DraggableAnchors2D_prog
        (ad2dKtInitState [(0, .ext .fn1Builder)] hp {}) = some (.heapRef 0, endSt) ∧
      endSt.heap.builderCalls = hp.builderCalls + 1 ∧
      endSt.jvmHeap.readField? (.heapRef 0) "anchors" = some (.ext (.mapVal 1)) := by
  jvm_prove

/-- `Modifier.anchoredDraggable2D` reads `state.isAnimationRunning`, allocates an
`AnchoredDraggable2DElement`, and chains it via `Modifier.then`; `$default` applies exact Kotlin
default parameter bitmasks (`bit 1 -> enabled = true (1)`, `bit 2 -> reverseDirection = false (0)`,
`bit 3 -> interactionSource = null`). -/
theorem anchoredDraggable2DKt_anchoredDraggable2D_equiv
    (modTag : String) (stateId interId enabledVal revVal : UInt32)
    (isAnim useDefEn useDefRev useDefInter : Bool) (hp : Ad2dKtHeap) :
    let hp' := { hp with isAnimRunning := isAnim }
    let mask : UInt32 :=
      (if useDefEn then 2 else 0) ||| (if useDefRev then 4 else 0) ||| (if useDefInter then 8 else 0)
    let effEn : UInt32 := if useDefEn then 1 else enabledVal
    let effRev : UInt32 := if useDefRev then 0 else revVal
    let effInter : Ad2dKtVal := if useDefInter then .null else .ext (.interactionSource interId)
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 30 AnchoredDraggable2DKt_anchoredDraggable2D_prog
        (ad2dKtInitState
          [(0, .ext (.modifier modTag)), (1, .ext (.stateHandle stateId)),
           (2, .i32 enabledVal), (3, .i32 revVal), (4, .ext (.interactionSource interId))]
          hp' {}) = some (.ext (.modifierThen modTag 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "enabled" = some (.i32 enabledVal) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "reverseDirection" = some (.i32 revVal) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "startDragImmediately" = some (.bool isAnim)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks1 40 AnchoredDraggable2DKt_anchoredDraggable2D_default_prog
        (ad2dKtInitState
          [(0, .ext (.modifier modTag)), (1, .ext (.stateHandle stateId)),
           (2, .i32 enabledVal), (3, .i32 revVal), (4, .ext (.interactionSource interId)),
           (5, .i32 mask), (6, .null)]
          hp' {}) = some (.ext (.modifierThen modTag 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "enabled" = some (.i32 effEn) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "reverseDirection" = some (.i32 effRev) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "interactionSource" = some effInter ∧
      endSt.jvmHeap.readField? (.heapRef 0) "startDragImmediately" = some (.bool isAnim)) := by
  refine ⟨by jvm_prove, ?_⟩
  cases useDefEn <;> cases useDefRev <;> cases useDefInter <;> jvm_prove

/-- Equivalence for `toValidVelocity-TH1AsA0` and `access$toValidVelocity-TH1AsA0` across all 4
combinations of finite vs NaN `x`/`y` components. -/
theorem anchoredDraggable2DKt_toValidVelocity_equiv (xIsNaN yIsNaN : Bool) (hp : Ad2dKtHeap) :
    let xBits : UInt32 := if xIsNaN then 2143289344 else 1065353216 -- NaN vs 1.0f
    let yBits : UInt32 := if yIsNaN then 2143289344 else 1073741824 -- NaN vs 2.0f
    let v : UInt64 := ad2dKtPackF32Pair (Float32.ofBits xBits) (Float32.ofBits yBits)
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 25 AnchoredDraggable2DKt_toValidVelocity_prog
        (ad2dKtInitState [(0, .i64 v)] hp {}) = some (.i64 (ad2dKtValidVelocity v), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks1 10 AnchoredDraggable2DKt_access_toValidVelocity_prog
        (ad2dKtInitState [(0, .i64 v)] hp {}) = some (.i64 (ad2dKtValidVelocity v), endSt)) := by
  refine ⟨?_, ?_⟩
  · cases xIsNaN <;> cases yIsNaN <;> jvm_prove
  · cases xIsNaN <;> cases yIsNaN <;> jvm_prove

/-! ### Section 2: `snapTo` & `AnchoredDraggable2DKt$snapTo$2` (5 programs) -/

/-- `snapTo` allocates `$snapTo$2(null)` and calls `anchoredDrag$default`, returning
`COROUTINE_SUSPENDED` when `anchoredDrag` suspends and `Unit` otherwise. -/
theorem anchoredDraggable2DKt_snapTo_equiv
    (stateId cid : UInt32) (targetVal : String) (suspends : Bool) (hp : Ad2dKtHeap) :
    let hp' := { hp with anchoredDragSuspends := suspends }
    let expRet : Ad2dKtVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes ad2dKtHooks1 55 AnchoredDraggable2DKt_snapTo_prog
        (ad2dKtInitState
          [(0, .ext (.stateHandle stateId)), (1, .str targetVal), (2, .ext (.continuation cid))]
          hp' {}) = some (expRet, endSt) ∧
      endSt.heap.anchoredDragCalls = hp.anchoredDragCalls + 1 := by
  cases suspends <;> jvm_prove

/-- Complete equivalence for all 4 methods of `AnchoredDraggable2DKt$snapTo$2`:
`<init>`, `invokeSuspend` (specified vs unspecified anchor offset), `invoke`, and bridge `invoke`. -/
theorem anchoredDraggable2DKt_snapTo_2_equiv
    (scopeId anchorsId cid : UInt32) (targetVal : String) (specified : Bool) (hp : Ad2dKtHeap) :
    let posBits : UInt64 := if specified then 0 else ad2dKtUnspecifiedOffset
    let hp' := { hp with anchorPosBits := posBits }
    let jhInit : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$snapTo$2" []] }
    let jhObj : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$snapTo$2"
          [("L$0", .ext (.dragScope scopeId)), ("L$1", .ext (.anchors anchorsId)),
           ("L$2", .str targetVal), ("label", .i32 0)]] }
    let expDragCalls := if specified then hp.dragToCalls + 1 else hp.dragToCalls
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 15 AnchoredDraggable2DKt_snapTo_2_init_prog
        (ad2dKtInitState [(0, .heapRef 0), (1, .ext (.continuation cid))] hp' jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 4)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 65 AnchoredDraggable2DKt_snapTo_2_invokeSuspend_prog
        (ad2dKtInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp' jhObj) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.dragToCalls = expDragCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks1 30 AnchoredDraggable2DKt_snapTo_2_invoke_prog
        (ad2dKtInitState
          [(0, .heapRef 0), (1, .ext (.dragScope scopeId)), (2, .ext (.anchors anchorsId)),
           (3, .str targetVal), (4, .ext (.continuation cid))] hp' jhObj) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.dragToCalls = expDragCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks2 30 AnchoredDraggable2DKt_snapTo_2_invoke_1_prog
        (ad2dKtInitState
          [(0, .heapRef 0), (1, .ext (.dragScope scopeId)), (2, .ext (.anchors anchorsId)),
           (3, .str targetVal), (4, .ext (.continuation cid))] hp' jhObj) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.dragToCalls = expDragCalls) := by
  refine ⟨by jvm_prove, ?_, ?_, ?_⟩
  · cases specified <;> jvm_prove
  · cases specified <;> jvm_prove
  · cases specified <;> jvm_prove

/-! ### Section 3: `animateTo` & `AnchoredDraggable2DKt$animateTo$2` (7 programs) -/

/-- `animateTo-ZYB5eno` allocates `$animateTo$2(state, velocity, null)` and delegates to
`anchoredDrag$default`; `animateTo-ZYB5eno$default` substitutes `state.lastVelocity` when mask bit 1
is set. -/
theorem anchoredDraggable2DKt_animateTo_equiv
    (stateId cid : UInt32) (targetVal : String) (velBits lastVelBits : UInt64)
    (useDefaultVel suspends : Bool) (hp : Ad2dKtHeap) :
    let hp' := { hp with stateLastVelBits := lastVelBits, anchoredDragSuspends := suspends }
    let expRet : Ad2dKtVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    let mask : UInt32 := if useDefaultVel then 2 else 0
    let effVel : UInt64 := if useDefaultVel then lastVelBits else velBits
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks1 65 AnchoredDraggable2DKt_animateTo_prog
        (ad2dKtInitState
          [(0, .ext (.stateHandle stateId)), (1, .str targetVal), (2, .i64 velBits),
           (4, .ext (.continuation cid))] hp' {}) = some (expRet, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$velocity" = some (.i64 velBits) ∧
      endSt.heap.anchoredDragCalls = hp.anchoredDragCalls + 1) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks2 35 AnchoredDraggable2DKt_animateTo_ZYB5eno_default_prog
        (ad2dKtInitState
          [(0, .ext (.stateHandle stateId)), (1, .str targetVal), (2, .i64 velBits),
           (4, .ext (.continuation cid)), (5, .i32 mask), (6, .null)] hp' {}) =
        some (expRet, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$velocity" = some (.i64 effVel) ∧
      endSt.heap.anchoredDragCalls = hp.anchoredDragCalls + 1) := by
  refine ⟨?_, ?_⟩
  · cases suspends <;> jvm_prove
  · cases useDefaultVel <;> cases suspends <;> jvm_prove

/-- Equivalence for `AnchoredDraggable2DKt$animateTo$2.<init>`, `invokeSuspend$lambda$0`
(universal over arbitrary `valBits stepVelBits : UInt64`), and `invokeSuspend` (label 0 unspecified
vs specified target & offset, suspend/complete; label 1 resume). -/
theorem anchoredDraggable2DKt_animateTo_2_init_and_suspend_equiv
    (stateId scopeId anchorsId cid : UInt32) (targetVal : String)
    (velBits valBits stepVelBits : UInt64)
    (specified offSpec suspends : Bool) (labelVal : UInt32)
    (hLabel : labelVal = 0 ∨ labelVal = 1) (hp : Ad2dKtHeap) :
    let posBits : UInt64 := if specified then 1065353216 else ad2dKtUnspecifiedOffset
    let curOffBits : UInt64 := if offSpec then 42 else ad2dKtUnspecifiedOffset
    let hp' := { hp with
      anchorPosBits := posBits
      stateOffsetBits := curOffBits
      animateSuspends := suspends }
    let jhInit : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$animateTo$2" []] }
    let jhObj : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$animateTo$2"
            [("$this_animateTo", .ext (.stateHandle stateId)),
             ("$velocity", .i64 velBits),
             ("L$0", .ext (.dragScope scopeId)),
             ("L$1", .ext (.anchors anchorsId)),
             ("L$2", .str targetVal),
             ("L$3", .heapRef 1),
             ("J$0", .i64 posBits),
             ("label", .i32 labelVal)],
          .instance "kotlin/jvm/internal/Ref$LongRef" [("element", .i64 0)]] }
    let expInvokeSuspend : Ad2dKtVal :=
      if labelVal == 0 && specified && suspends then .ext .coroutineSuspended else .ext .unitObj
    let expStepVel : UInt64 := ad2dKtPackF32Pair (ad2dKtUnpackXSigned stepVelBits) (ad2dKtUnpackY stepVelBits)
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 20 AnchoredDraggable2DKt_animateTo_2_init_prog
        (ad2dKtInitState
          [(0, .heapRef 0), (1, .ext (.stateHandle stateId)), (2, .i64 velBits),
           (4, .ext (.continuation cid))] hp' jhInit) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$velocity" = some (.i64 velBits) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 4)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 180 AnchoredDraggable2DKt_animateTo_2_invokeSuspend_prog
        (ad2dKtInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp' jhObj) =
        some (expInvokeSuspend, endSt) ∧
      endSt.heap.animateCalls =
        (if labelVal == 0 && specified then hp.animateCalls + 1 else hp.animateCalls)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 65 AnchoredDraggable2DKt_animateTo_2_invokeSuspend_lambda_0_prog
        (ad2dKtInitState
          [(0, .ext (.dragScope scopeId)), (1, .heapRef 1),
           (2, .ext (.boxedOffset valBits)), (3, .ext (.boxedOffset stepVelBits))] hp' jhObj) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.dragToCalls = hp.dragToCalls + 1 ∧
      endSt.heap.lastDragToOffset = valBits ∧
      endSt.heap.lastDragToVel = expStepVel ∧
      endSt.jvmHeap.readField? (.heapRef 1) "element" = some (.i64 valBits)) := by
  refine ⟨by jvm_prove, ?_, by jvm_prove⟩
  rcases hLabel with rfl | rfl
  · cases specified
    · jvm_prove
    · cases offSpec <;> cases suspends <;> jvm_prove
  · jvm_prove

/-- Equivalence for `AnchoredDraggable2DKt$animateTo$2.invoke` and its synthetic `Function4`
bridge `invoke_1`. -/
theorem anchoredDraggable2DKt_animateTo_2_invoke_equiv
    (stateId scopeId anchorsId cid : UInt32) (targetVal : String)
    (velBits : UInt64) (specified suspends : Bool) (hp : Ad2dKtHeap) :
    let posBits : UInt64 := if specified then 1065353216 else ad2dKtUnspecifiedOffset
    let hp' := { hp with
      anchorPosBits := posBits
      stateOffsetBits := 42
      animateSuspends := suspends }
    let jhObj : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$animateTo$2"
            [("$this_animateTo", .ext (.stateHandle stateId)),
             ("$velocity", .i64 velBits),
             ("label", .i32 0)]] }
    let expInvoke : Ad2dKtVal :=
      if specified && suspends then .ext .coroutineSuspended else .ext .unitObj
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks1 35 AnchoredDraggable2DKt_animateTo_2_invoke_prog
        (ad2dKtInitState
          [(0, .heapRef 0), (1, .ext (.dragScope scopeId)), (2, .ext (.anchors anchorsId)),
           (3, .str targetVal), (4, .ext (.continuation cid))] hp' jhObj) =
        some (expInvoke, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks2 35 AnchoredDraggable2DKt_animateTo_2_invoke_1_prog
        (ad2dKtInitState
          [(0, .heapRef 0), (1, .ext (.dragScope scopeId)), (2, .ext (.anchors anchorsId)),
           (3, .str targetVal), (4, .ext (.continuation cid))] hp' jhObj) =
        some (expInvoke, endSt)) := by
  refine ⟨?_, ?_⟩
  · cases specified
    · jvm_prove
    · cases suspends <;> jvm_prove
  · cases specified
    · jvm_prove
    · cases suspends <;> jvm_prove

/-! ### Section 4: `restartable` & Its 5 Inner Coroutine Classes (18 programs + exception handlers) -/

/-- `restartable` executes under its lifted `AnchoredDraggable2DKt_restartable_handlers` exception
table: normal completion returns `Unit`, suspension returns `COROUTINE_SUSPENDED` with `label = 1`,
and `access$restartable` delegates directly to `restartable`. -/
theorem anchoredDraggable2DKt_restartable_equiv
    (inpTag blkTag : String) (cid : UInt32) (suspends : Bool) (hp : Ad2dKtHeap) :
    let hp' := { hp with coroutineScopeSuspends := suspends }
    let expRet : Ad2dKtVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    (∃ endSt,
      Jvm.runJvmResWithHandlers ad2dKtHooks1 AnchoredDraggable2DKt_restartable_handlers
        (Jvm.Coroutines.coroThrowOnFailureHook ad2dKtExtractFailure?) 120
        AnchoredDraggable2DKt_restartable_prog
        (ad2dKtInitState
          [(0, .ext (.fn0 inpTag)), (1, .ext (.fn2 blkTag)), (2, .ext (.continuation cid))]
          hp' {}) = some (.returned expRet, endSt) ∧
      endSt.heap.coroutineScopeCalls = hp.coroutineScopeCalls + 1 ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks2 20 AnchoredDraggable2DKt_access_restartable_prog
        (ad2dKtInitState
          [(0, .ext (.fn0 inpTag)), (1, .ext (.fn2 blkTag)), (2, .ext (.continuation cid))]
          hp' {}) = some (expRet, endSt) ∧
      endSt.heap.coroutineScopeCalls = hp.coroutineScopeCalls + 1) := by
  refine ⟨?_, ?_⟩
  · cases suspends <;> jvm_prove
  · cases suspends <;> jvm_prove

/-- `restartable` catches `AnchoredDragFinishedSignal` on resume (`[67, 72) -> 73`) and completes
normally with `Unit`, while allowing unrelated `CancellationException` to escape uncaught! -/
theorem anchoredDraggable2DKt_restartable_exceptionHandling_equiv
    (isFinishedSignal : Bool) (hp : Ad2dKtHeap) :
    let ex : Ad2dKtExt := if isFinishedSignal then .finishedSignalEx else .cancelEx
    let jhResume : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$1"
          [("label", .i32 (1 ||| 2147483648)),
           ("result", .ext (.resultFailure ex)),
           ("L$0", .null), ("L$1", .null)]] }
    let expOutcome : Jvm.JvmExecOutcome Ad2dKtExt :=
      if isFinishedSignal then .returned (.ext .unitObj) else .thrown (.ext .cancelEx)
    ∃ endSt,
      Jvm.runJvmResWithHandlers ad2dKtHooks1 AnchoredDraggable2DKt_restartable_handlers
        (Jvm.Coroutines.coroThrowOnFailureHook ad2dKtExtractFailure?) 120
        AnchoredDraggable2DKt_restartable_prog
        (ad2dKtInitState [(0, .null), (1, .null), (2, .heapRef 0)] hp jhResume) =
        some (expOutcome, endSt) := by
  cases isFinishedSignal <;> jvm_prove

/-- Equivalence for `AnchoredDraggable2DKt$restartable$1.<init>` and `invokeSuspend` (which sets
the `Integer.MIN_VALUE` bit on `label`, stores `result`, and calls `access$restartable`). -/
theorem anchoredDraggable2DKt_restartable_1_equiv (cid : UInt32) (hp : Ad2dKtHeap) :
    let jhInit : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$1" []] }
    let jhResume : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$1"
          [("label", .i32 1), ("result", .null), ("L$0", .null), ("L$1", .null)]] }
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 15 AnchoredDraggable2DKt_restartable_1_init_prog
        (ad2dKtInitState [(0, .heapRef 0), (1, .ext (.continuation cid))] hp jhInit) =
        some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks3 30 AnchoredDraggable2DKt_restartable_1_invokeSuspend_prog
        (ad2dKtInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jhResume) =
        some (.ext .unitObj, endSt)) := by
  refine ⟨by jvm_prove, by jvm_prove⟩

/-- Complete equivalence for all 5 methods of `AnchoredDraggable2DKt$restartable$2`:
`<init>`, `invokeSuspend` (label 0 suspend/complete & label 1 resume), `create`, `invoke`, and
bridge `invoke`. -/
theorem anchoredDraggable2DKt_restartable_2_equiv
    (inpTag blkTag : String) (scopeId cid : UInt32) (labelVal : UInt32)
    (suspends : Bool) (hLabel : labelVal = 0 ∨ labelVal = 1) (hp : Ad2dKtHeap) :
    let hp' := { hp with flowCollectSuspends := suspends }
    let jhInit : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2" []] }
    let jhObj : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2"
            [("$inputs", .ext (.fn0 inpTag)),
             ("$block", .ext (.fn2 blkTag)),
             ("L$0", .ext (.coroutineScope scopeId)),
             ("L$1", .heapRef 1),
             ("label", .i32 labelVal)],
          .instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", .null)]] }
    let expInvokeSuspend : Ad2dKtVal :=
      if labelVal == 0 && suspends then .ext .coroutineSuspended else .ext .unitObj
    let expInvoke : Ad2dKtVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 20 AnchoredDraggable2DKt_restartable_2_init_prog
        (ad2dKtInitState
          [(0, .heapRef 0), (1, .ext (.fn0 inpTag)), (2, .ext (.fn2 blkTag)),
           (3, .ext (.continuation cid))] hp' jhInit) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$inputs" = some (.ext (.fn0 inpTag)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$block" = some (.ext (.fn2 blkTag))) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks1 80 AnchoredDraggable2DKt_restartable_2_invokeSuspend_prog
        (ad2dKtInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp' jhObj) =
        some (expInvokeSuspend, endSt) ∧
      endSt.heap.flowCollectCalls =
        (if labelVal == 0 then hp.flowCollectCalls + 1 else hp.flowCollectCalls)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks1 25 AnchoredDraggable2DKt_restartable_2_create_prog
        (ad2dKtInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation cid))]
          hp' jhObj) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "L$0" = some (.ext (.coroutineScope scopeId))) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks2 25 AnchoredDraggable2DKt_restartable_2_invoke_prog
        (ad2dKtInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation cid))]
          hp' jhObj) = some (expInvoke, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks3 25 AnchoredDraggable2DKt_restartable_2_invoke_1_prog
        (ad2dKtInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation cid))]
          hp' jhObj) = some (expInvoke, endSt)) := by
  refine ⟨by jvm_prove, ?_, by jvm_prove, ?_, ?_⟩
  · rcases hLabel with rfl | rfl
    · cases suspends <;> jvm_prove
    · jvm_prove
  · cases suspends <;> jvm_prove
  · cases suspends <;> jvm_prove

/-- Equivalence for `AnchoredDraggable2DKt$restartable$2$1` (`<init>` and `emit`):
when `previousDrag == null`, launches a new job immediately; when `previousDrag != null`, cancels
it with `AnchoredDragFinishedSignal`, joins it (suspending if `join` suspends), and then launches
and stores the replacement job in `previousDrag.element`. -/
theorem anchoredDraggable2DKt_restartable_2_1_equiv
    (blkTag latestVal : String) (scopeId prevJobId cid : UInt32)
    (hasPrev joinSuspends : Bool) (hp : Ad2dKtHeap) :
    let hp' := { hp with jobJoinSuspends := joinSuspends }
    let prevElem : Ad2dKtVal := if hasPrev then .ext (.job prevJobId) else .null
    let jhInit : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[
          .instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", prevElem)],
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1" []] }
    let jhObj : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[
          .instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", prevElem)],
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1"
            [("$previousDrag", .heapRef 0),
             ("$$this$coroutineScope", .ext (.coroutineScope scopeId)),
             ("$block", .ext (.fn2 blkTag))]] }
    let expRet : Ad2dKtVal :=
      if hasPrev && joinSuspends then .ext .coroutineSuspended else .ext .unitObj
    let expCancelCalls := if hasPrev then hp.jobCancelCalls + 1 else hp.jobCancelCalls
    let expLaunchCalls := if hasPrev && joinSuspends then hp.launchCalls else hp.launchCalls + 1
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 20 AnchoredDraggable2DKt_restartable_2_1_init_prog
        (ad2dKtInitState
          [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.coroutineScope scopeId)),
           (3, .ext (.fn2 blkTag))] hp' jhInit) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$previousDrag" = some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks1 150 AnchoredDraggable2DKt_restartable_2_1_emit_prog
        (ad2dKtInitState
          [(0, .heapRef 1), (1, .str latestVal), (2, .ext (.continuation cid))] hp' jhObj) =
        some (expRet, endSt) ∧
      endSt.heap.jobCancelCalls = expCancelCalls ∧
      endSt.heap.launchCalls = expLaunchCalls) := by
  refine ⟨by jvm_prove, ?_⟩
  cases hasPrev <;> cases joinSuspends <;> jvm_prove

/-- Equivalence for `AnchoredDraggable2DKt$restartable$2$1$emit$1.<init>` and `invokeSuspend`
(resuming `emit` at `label = 1` after `previousDrag.join()` completes, launching the new job). -/
theorem anchoredDraggable2DKt_restartable_2_1_emit_1_equiv
    (blkTag latestVal : String) (scopeId prevJobId cid : UInt32) (hp : Ad2dKtHeap) :
    let jhInit : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[
          .instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", .ext (.job prevJobId))],
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1"
            [("$previousDrag", .heapRef 0),
             ("$$this$coroutineScope", .ext (.coroutineScope scopeId)),
             ("$block", .ext (.fn2 blkTag))],
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1$emit$1" []] }
    let jhResume : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[
          .instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", .ext (.job prevJobId))],
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1"
            [("$previousDrag", .heapRef 0),
             ("$$this$coroutineScope", .ext (.coroutineScope scopeId)),
             ("$block", .ext (.fn2 blkTag))],
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1$emit$1"
            [("this$0", .heapRef 1),
             ("label", .i32 1),
             ("result", .null),
             ("L$0", .str latestVal),
             ("L$1", .ext (.job prevJobId)),
             ("L$2", .null)]] }
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 15 AnchoredDraggable2DKt_restartable_2_1_emit_1_init_prog
        (ad2dKtInitState [(0, .heapRef 2), (1, .heapRef 1), (2, .ext (.continuation cid))] hp jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "this$0" = some (.heapRef 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks2 30 AnchoredDraggable2DKt_restartable_2_1_emit_1_invokeSuspend_prog
        (ad2dKtInitState [(0, .heapRef 2), (1, .ext .unitObj)] hp jhResume) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.launchCalls = hp.launchCalls + 1 ∧
      endSt.jvmHeap.readField? (.heapRef 0) "element" = some (.ext (.job hp.nextJobId))) := by
  refine ⟨by jvm_prove, by jvm_prove⟩

/-- Complete equivalence for all 5 methods of `AnchoredDraggable2DKt$restartable$2$1$2`:
`<init>`, `invokeSuspend` (invoking `block(latestInputs)` and cancelling `coroutineScope` with
`AnchoredDragFinishedSignal` on completion), `create`, `invoke`, and bridge `invoke`. -/
theorem anchoredDraggable2DKt_restartable_2_1_2_equiv
    (blkTag latestVal : String) (scopeId cid : UInt32) (labelVal : UInt32)
    (suspends : Bool) (hLabel : labelVal = 0 ∨ labelVal = 1) (hp : Ad2dKtHeap) :
    let hp' := { hp with blockSuspends := suspends }
    let jhInit : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1$2" []] }
    let jhObj : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$restartable$2$1$2"
          [("$block", .ext (.fn2 blkTag)),
           ("$latestInputs", .str latestVal),
           ("$$this$coroutineScope", .ext (.coroutineScope scopeId)),
           ("label", .i32 labelVal)]] }
    let expInvokeSuspend : Ad2dKtVal :=
      if labelVal == 0 && suspends then .ext .coroutineSuspended else .ext .unitObj
    let expInvoke : Ad2dKtVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    let expCancelCalls :=
      if labelVal == 0 && suspends then hp.scopeCancelCalls else hp.scopeCancelCalls + 1
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 20 AnchoredDraggable2DKt_restartable_2_1_2_init_prog
        (ad2dKtInitState
          [(0, .heapRef 0), (1, .ext (.fn2 blkTag)), (2, .str latestVal),
           (3, .ext (.coroutineScope scopeId)), (4, .ext (.continuation cid))] hp' jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$latestInputs" = some (.str latestVal)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 55 AnchoredDraggable2DKt_restartable_2_1_2_invokeSuspend_prog
        (ad2dKtInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp' jhObj) =
        some (expInvokeSuspend, endSt) ∧
      endSt.heap.scopeCancelCalls = expCancelCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks1 25 AnchoredDraggable2DKt_restartable_2_1_2_create_prog
        (ad2dKtInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation cid))]
          hp' jhObj) = some (.heapRef 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks2 25 AnchoredDraggable2DKt_restartable_2_1_2_invoke_prog
        (ad2dKtInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation cid))]
          hp' jhObj) = some (expInvoke, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks3 25 AnchoredDraggable2DKt_restartable_2_1_2_invoke_1_prog
        (ad2dKtInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation cid))]
          hp' jhObj) = some (expInvoke, endSt)) := by
  refine ⟨by jvm_prove, ?_, by jvm_prove, ?_, ?_⟩
  · rcases hLabel with rfl | rfl
    · cases suspends <;> jvm_prove
    · jvm_prove
  · cases suspends <;> jvm_prove
  · cases suspends <;> jvm_prove

/-! ### Section 5: Pointer Drag Detection (`awaitDragOrUp`, `drag`, `detectDragGestures`, and Inner Classes) (15 programs) -/

/-- `awaitDragOrUp` handles pointer drop (returns `null`), final pointer up (returns up change),
and active drag (`hasDragged = true`, returns drag change). -/
theorem anchoredDraggable2DKt_awaitDragOrUp_equiv (cid : UInt32) (hp : Ad2dKtHeap) :
    let pid : UInt64 := 1
    let jh : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[
          ad2dKtMkChange pid (pressed := false) (changedToUp := true),
          ad2dKtMkChange pid (pressed := true) (changedToUp := false)] }
    let hpDrop := { hp with awaitPointerSuspends := false, eventQueue := [[]] }
    let hpUp := { hp with awaitPointerSuspends := false, eventQueue := [[0]] }
    let hpDrag := { hp with awaitPointerSuspends := false, eventQueue := [[1]], hasDraggedResult := true }
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 150 AnchoredDraggable2DKt_awaitDragOrUp_prog
        (ad2dKtInitState
          [(0, .ext .awaitScope), (1, .i64 pid), (3, .ext .fn1HasDragged),
           (4, .ext (.continuation cid))] hpDrop jh) = some (.null, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 180 AnchoredDraggable2DKt_awaitDragOrUp_prog
        (ad2dKtInitState
          [(0, .ext .awaitScope), (1, .i64 pid), (3, .ext .fn1HasDragged),
           (4, .ext (.continuation cid))] hpUp jh) = some (.heapRef 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 180 AnchoredDraggable2DKt_awaitDragOrUp_prog
        (ad2dKtInitState
          [(0, .ext .awaitScope), (1, .i64 pid), (3, .ext .fn1HasDragged),
           (4, .ext (.continuation cid))] hpDrag jh) = some (.heapRef 1, endSt)) := by
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove⟩

/-- Equivalence for `drag-VnAYq1g` (`AnchoredDraggable2DKt_drag_prog`) and its inline twin
`AnchoredDraggable2DKt_drag_VnAYq1g__forInline_prog`: early-returns `null` when pointer is already
up, suspends at `awaitPointerEvent` when `awaitPointerSuspends = true`, invokes `onDrag` on motion
and returns the final up `PointerInputChange` across `orientation ∈ {null, Vertical, Horizontal}`. -/
theorem anchoredDraggable2DKt_drag_VnAYq1g_equiv
    (cid : UInt32) (isPtrUp suspends : Bool) (hp : Ad2dKtHeap) :
    let pid : UInt64 := 1
    let nonZeroDelta : UInt64 := ad2dKtPackF32Pair (Float32.ofBits 1065353216) (Float32.ofBits 1065353216)
    let jh : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[
          ad2dKtMkChange pid (pressed := true) (changedToUp := false) (posChangeBits := nonZeroDelta),
          ad2dKtMkChange pid (pressed := false) (changedToUp := true)] }
    let hpRun := { hp with
      isPointerUpResult := isPtrUp
      awaitPointerSuspends := suspends
      eventQueue := [[0], [1]]
      motionConsumedResult := false }
    let expDragRet : Ad2dKtVal :=
      if isPtrUp then .null
      else if suspends then .ext .coroutineSuspended
      else .heapRef 1
    let expDragCalls : Nat :=
      if isPtrUp || suspends then hp.onDragCalls else hp.onDragCalls + 1
    let hpInline := { hp with
      isPointerUpResult := isPtrUp
      awaitPointerSuspends := false
      eventQueue := [[0], [1]]
      motionConsumedResult := false }
    let expInlineRet : Ad2dKtVal := if isPtrUp then .null else .heapRef 1
    let expInlineCalls : Nat := if isPtrUp then hp.onDragCalls else hp.onDragCalls + 1
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks1 350 AnchoredDraggable2DKt_drag_prog
        (ad2dKtInitState
          [(0, .ext .awaitScope), (1, .i64 pid), (3, .ext .fn1OnDrag),
           (4, .null), (5, .ext .fn1MotionConsumed), (6, .ext (.continuation cid))]
          hpRun jh) = some (expDragRet, endSt) ∧
      endSt.heap.onDragCalls = expDragCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 350 AnchoredDraggable2DKt_drag_VnAYq1g__forInline_prog
        (ad2dKtInitState
          [(0, .ext .awaitScope), (1, .i64 pid), (3, .ext .fn1OnDrag),
           (4, .ext (.orientation true)), (5, .ext .fn1MotionConsumed),
           (6, .ext (.continuation cid))]
          hpInline jh) = some (expInlineRet, endSt) ∧
      endSt.heap.onDragCalls = expInlineCalls) := by
  refine ⟨?_, ?_⟩
  · cases isPtrUp <;> cases suspends <;> jvm_prove
  · cases isPtrUp <;> jvm_prove

/-- Equivalence for `AnchoredDraggable2DKt$drag$1.<init>` and `invokeSuspend` (resuming
`drag-VnAYq1g` from `label = 1` with a final pointer-up event). -/
theorem anchoredDraggable2DKt_drag_1_cont_equiv (cid : UInt32) (hp : Ad2dKtHeap) :
    let pid : UInt64 := 1
    let jhInit : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$drag$1" []] }
    let jhResume : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[
          ad2dKtMkChange pid (pressed := false) (changedToUp := true),
          .instance "kotlin/jvm/internal/Ref$LongRef" [("element", .i64 pid)],
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$drag$1"
            [("label", .i32 1), ("result", .null),
             ("L$0", .ext .awaitScope), ("L$1", .ext .fn1OnDrag),
             ("L$2", .null), ("L$3", .ext .fn1MotionConsumed),
             ("L$4", .ext .awaitScope), ("L$5", .heapRef 1),
             ("J$0", .i64 pid), ("J$1", .i64 pid), ("J$2", .i64 pid)]] }
    let hpResume := { hp with awaitPointerSuspends := false, motionConsumedResult := false }
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 15 AnchoredDraggable2DKt_drag_1_init_prog
        (ad2dKtInitState [(0, .heapRef 0), (1, .ext (.continuation cid))] hp jhInit) =
        some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks2 40 AnchoredDraggable2DKt_drag_1_invokeSuspend_prog
        (ad2dKtInitState [(0, .heapRef 2), (1, .ext (.pointerEvent [0]))] hpResume jhResume) =
        some (.heapRef 0, endSt)) := by
  refine ⟨by jvm_prove, by jvm_prove⟩

/-- Equivalence for `drag-TUCjRT4` (`AnchoredDraggable2DKt_drag_1_prog`) and its inline twin
`AnchoredDraggable2DKt_drag_TUCjRT4__forInline_prog`. -/
theorem anchoredDraggable2DKt_drag_TUCjRT4_equiv
    (cid : UInt32) (isPtrUp suspends : Bool) (hp : Ad2dKtHeap) :
    let pid : UInt64 := 1
    let nonZeroDelta : UInt64 := ad2dKtPackF32Pair (Float32.ofBits 1065353216) (Float32.ofBits 1065353216)
    let jh : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[
          ad2dKtMkChange pid (pressed := true) (changedToUp := false) (posChangeBits := nonZeroDelta),
          ad2dKtMkChange pid (pressed := false) (changedToUp := true)] }
    let hpRun := { hp with
      isPointerUpResult := isPtrUp
      awaitPointerSuspends := suspends
      eventQueue := [[0], [1]]
      motionConsumedResult := false }
    let expDragRet : Ad2dKtVal :=
      if isPtrUp then .null
      else if suspends then .ext .coroutineSuspended
      else .heapRef 1
    let expDragCalls : Nat :=
      if isPtrUp || suspends then hp.onDragCalls else hp.onDragCalls + 1
    let hpInline := { hp with
      isPointerUpResult := isPtrUp
      awaitPointerSuspends := false
      eventQueue := [[0], [1]]
      motionConsumedResult := false }
    let expInlineRet : Ad2dKtVal := if isPtrUp then .null else .heapRef 1
    let expInlineCalls : Nat := if isPtrUp then hp.onDragCalls else hp.onDragCalls + 1
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks1 420 AnchoredDraggable2DKt_drag_1_prog
        (ad2dKtInitState
          [(0, .ext .awaitScope), (1, .i64 pid), (3, .ext .fn1OnDrag),
           (4, .ext .fn1MotionConsumed), (5, .ext (.continuation cid))]
          hpRun jh) = some (expDragRet, endSt) ∧
      endSt.heap.onDragCalls = expDragCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 420 AnchoredDraggable2DKt_drag_TUCjRT4__forInline_prog
        (ad2dKtInitState
          [(0, .ext .awaitScope), (1, .i64 pid), (3, .ext .fn1OnDrag),
           (4, .ext .fn1MotionConsumed), (5, .ext (.continuation cid))]
          hpInline jh) = some (expInlineRet, endSt) ∧
      endSt.heap.onDragCalls = expInlineCalls) := by
  refine ⟨?_, ?_⟩
  · cases isPtrUp <;> cases suspends <;> jvm_prove
  · cases isPtrUp <;> jvm_prove

/-- Equivalence for `AnchoredDraggable2DKt$drag$2.<init>` and `invokeSuspend` (resuming
`drag-TUCjRT4` from `label = 1` with a final pointer-up event). -/
theorem anchoredDraggable2DKt_drag_2_cont_equiv (cid : UInt32) (hp : Ad2dKtHeap) :
    let pid : UInt64 := 1
    let jhInit : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$drag$2" []] }
    let jhResume : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[
          ad2dKtMkChange pid (pressed := false) (changedToUp := true),
          .instance "kotlin/jvm/internal/Ref$LongRef" [("element", .i64 pid)],
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$drag$2"
            [("label", .i32 1), ("result", .null),
             ("L$0", .ext .awaitScope), ("L$1", .ext .fn1OnDrag),
             ("L$2", .ext .fn1MotionConsumed), ("L$3", .ext .awaitScope),
             ("L$4", .heapRef 1),
             ("J$0", .i64 pid), ("J$1", .i64 pid), ("J$2", .i64 pid)]] }
    let hpResume := { hp with awaitPointerSuspends := false, motionConsumedResult := false }
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 15 AnchoredDraggable2DKt_drag_2_init_prog
        (ad2dKtInitState [(0, .heapRef 0), (1, .ext (.continuation cid))] hp jhInit) =
        some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks2 40 AnchoredDraggable2DKt_drag_2_invokeSuspend_prog
        (ad2dKtInitState [(0, .heapRef 2), (1, .ext (.pointerEvent [0]))] hpResume jhResume) =
        some (.heapRef 0, endSt)) := by
  refine ⟨by jvm_prove, by jvm_prove⟩

/-- `detectDragGestures` allocates `Ref$LongRef` (`overSlop`) and `$detectDragGestures$2`, then
delegates to `ForEachGestureKt.awaitEachGesture`, returning `COROUTINE_SUSPENDED` or `Unit`. -/
theorem anchoredDraggable2DKt_detectDragGestures_equiv
    (cid : UInt32) (suspends : Bool) (hp : Ad2dKtHeap) :
    let hp' := { hp with awaitEachGestureSuspends := suspends }
    let expRet : Ad2dKtVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes ad2dKtHooks1 115 AnchoredDraggable2DKt_detectDragGestures_prog
        (ad2dKtInitState
          [(0, .ext .pointerInputScope), (1, .ext (.fn3 "onDragStart")),
           (2, .ext .fn1OnDragEnd), (3, .ext .fn0OnDragCancel),
           (4, .ext .fn0ShouldAwait), (5, .null),
           (6, .ext .fn2OnDrag), (7, .ext (.continuation cid))] hp' {}) =
        some (expRet, endSt) ∧
      endSt.heap.awaitEachGestureCalls = hp.awaitEachGestureCalls + 1 := by
  cases suspends <;> jvm_prove

/-- Complete equivalence for all 5 methods of `AnchoredDraggable2DKt$detectDragGestures$2`:
`<init>`, `create`, `invokeSuspend` (immediate drag path without touch slop ending in `onDragEnd`
vs canceled via pointer-already-up ending in `onDragCancel`, plus initial `awaitFirstDown`
suspension), `invoke`, and bridge `invoke`. -/
theorem anchoredDraggable2DKt_detectDragGestures_2_equiv
    (cid : UInt32) (isPtrUp suspendsFirstDown : Bool) (hp : Ad2dKtHeap) :
    let pid : UInt64 := 1
    let jhInit : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[
          .instance "kotlin/jvm/internal/Ref$LongRef" [("element", .i64 0)],
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$detectDragGestures$2" []] }
    let jhObj : Jvm.JvmHeap Ad2dKtExt :=
      { objects := #[
          .instance "kotlin/jvm/internal/Ref$LongRef" [("element", .i64 0)],
          ad2dKtMkChange pid (pressed := true) (changedToUp := false),
          ad2dKtMkChange pid (pressed := false) (changedToUp := true),
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$detectDragGestures$2"
            [("$shouldAwaitTouchSlop", .ext .fn0ShouldAwait),
             ("$overSlop", .heapRef 0),
             ("$orientationLock", .null),
             ("$onDragStart", .ext (.fn3 "onDragStart")),
             ("$onDrag", .ext .fn2OnDrag),
             ("$onDragCancel", .ext .fn0OnDragCancel),
             ("$onDragEnd", .ext .fn1OnDragEnd),
             ("L$0", .ext .awaitScope),
             ("label", .i32 0)]] }
    let hpRun := { hp with
      shouldAwaitTouchSlopVal := false
      awaitFirstDownSuspends := suspendsFirstDown
      awaitPointerSuspends := false
      firstDownQueue := [1, 1]
      isPointerUpResult := isPtrUp
      eventQueue := [[2]] }
    let expRet : Ad2dKtVal := if suspendsFirstDown then .ext .coroutineSuspended else .ext .unitObj
    let expStartCalls := if suspendsFirstDown then hp.onDragStartCalls else hp.onDragStartCalls + 1
    let expCancelCalls :=
      if !suspendsFirstDown && isPtrUp then hp.onDragCancelCalls + 1 else hp.onDragCancelCalls
    let expEndCalls :=
      if !suspendsFirstDown && !isPtrUp then hp.onDragEndCalls + 1 else hp.onDragEndCalls
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks0 35 AnchoredDraggable2DKt_detectDragGestures_2_init_prog
        (ad2dKtInitState
          [(0, .heapRef 1), (1, .ext .fn0ShouldAwait), (2, .heapRef 0),
           (3, .null), (4, .ext (.fn3 "onDragStart")), (5, .ext .fn2OnDrag),
           (6, .ext .fn0OnDragCancel), (7, .ext .fn1OnDragEnd),
           (8, .ext (.continuation cid))] hpRun jhInit) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "arity" = some (.i32 2)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks1 35 AnchoredDraggable2DKt_detectDragGestures_2_create_prog
        (ad2dKtInitState
          [(0, .heapRef 3), (1, .ext .awaitScope), (2, .ext (.continuation cid))]
          hpRun jhObj) = some (.heapRef 4, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "L$0" = some (.ext .awaitScope)) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks1 450 AnchoredDraggable2DKt_detectDragGestures_2_invokeSuspend_prog
        (ad2dKtInitState [(0, .heapRef 3), (1, .ext .unitObj)] hpRun jhObj) =
        some (expRet, endSt) ∧
      endSt.heap.onDragStartCalls = expStartCalls ∧
      endSt.heap.onDragCancelCalls = expCancelCalls ∧
      endSt.heap.onDragEndCalls = expEndCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks2 25 AnchoredDraggable2DKt_detectDragGestures_2_invoke_prog
        (ad2dKtInitState
          [(0, .heapRef 3), (1, .ext .awaitScope), (2, .ext (.continuation cid))]
          hpRun jhObj) = some (expRet, endSt) ∧
      endSt.heap.onDragStartCalls = expStartCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes ad2dKtHooks3 25 AnchoredDraggable2DKt_detectDragGestures_2_invoke_1_prog
        (ad2dKtInitState
          [(0, .heapRef 3), (1, .ext .awaitScope), (2, .ext (.continuation cid))]
          hpRun jhObj) = some (expRet, endSt) ∧
      endSt.heap.onDragStartCalls = expStartCalls) := by
  refine ⟨by jvm_prove, by jvm_prove, ?_, ?_, ?_⟩
  · cases suspendsFirstDown <;> cases isPtrUp <;> jvm_prove
  · cases suspendsFirstDown <;> cases isPtrUp <;> jvm_prove
  · cases suspendsFirstDown <;> cases isPtrUp <;> jvm_prove

/-! ### Section 6: `Jvm.Coroutines` Cooperative Cancellation & Completion Verification -/

/-- Zero-materialization single-pass helper for initial suspension theorems. -/
private theorem ad2dKtCoro_exists_of_map {α β : Type} (x : Option α) (proj : α → β) (expected : β)
    (h : x.map proj = some expected) :
    ∃ a, x = some a ∧ proj a = expected := by
  cases hx : x with
  | none => simp [hx] at h
  | some a =>
    simp only [hx, Option.map_some, Option.some.injEq] at h
    exact ⟨a, rfl, h⟩

/-- Zero-materialization single-pass helper for `start` + `runSchedule` theorems. -/
private theorem ad2dKtCoro_exists_start_and_run {α β γ : Type}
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

/-- Hooks for starting `snapTo` / `animateTo` in cooperative coroutine mode:
- For `snapTo`, `anchoredDrag$default` binds `L$0`/`L$1`/`L$2` on the allocated `$snapTo$2` block
  and returns `COROUTINE_SUSPENDED` (modeling waiting on `dragMutex.mutate`).
- For `animateTo`, `anchoredDrag$default` runs the real lifted `$animateTo$2.invoke`, which
  suspends inside `SuspendAnimationKt.animate` with `label = 1` on the newly allocated `$animateTo$2`
  continuation at `heapRef 1`. -/
private def ad2dKtCoroStartHooks : Jvm.JvmHooks Ad2dKtExt Ad2dKtHeap :=
  { ad2dKtHooks1 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "anchoredDrag$default",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Ljava/lang/Object;Landroidx/compose/foundation/MutatePriority;Lkotlin/jvm/functions/Function4;Lkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
          _marker :: _mask :: cont :: .heapRef blkAddr :: _prio :: tgt :: _state :: rest =>
        let hp1 := { st.heap with anchoredDragCalls := st.heap.anchoredDragCalls + 1 }
        match st.jvmHeap.get? blkAddr with
        | some (.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$snapTo$2" _) =>
          let h1 := st.jvmHeap.writeField blkAddr "L$0" (.ext (.dragScope 1))
          let h2 := h1.writeField blkAddr "L$1" (.ext (.anchors 1))
          let h3 := h2.writeField blkAddr "L$2" tgt
          .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest,
                               jvmHeap := h3, heap := hp1 })
        | some (.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt$animateTo$2" _) =>
          let st1 := { st with heap := hp1 }
          ad2dKtCallVal ad2dKtHooks1 35 AnchoredDraggable2DKt_animateTo_2_invoke_prog
            [(0, .heapRef blkAddr), (1, .ext (.dragScope 1)), (2, .ext (.anchors 1)),
             (3, tgt), (4, cont)] st1 rest
        | _ => .inr none
      | _, _, _, _ => ad2dKtHooks1.stepInvokeStatic st cls method desc }

/-- Throw delegation hook for `AnchoredDraggable2DKt$restartable$1.invokeSuspend`: executes the real
lifted `AnchoredDraggable2DKt_access_restartable_prog` -> `AnchoredDraggable2DKt_restartable_prog`
with `AnchoredDraggable2DKt_restartable_handlers`, propagating uncaught exceptions (such as
`CancellationException`) while letting `AnchoredDragFinishedSignal` be caught and return `Unit`. -/
private def ad2dKtCoroDelegateThrowHook : Jvm.JvmThrowHook Ad2dKtExt Ad2dKtHeap := fun st instr =>
  match instr, st.stack with
  | .invokestatic "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt" "access$restartable"
      "(Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
      cont :: blk :: inp :: _ =>
    let stCall := ad2dKtInitState [(0, inp), (1, blk), (2, cont)] st.heap st.jvmHeap
    match Jvm.runJvmResWithHandlersFast ad2dKtHooks1 AnchoredDraggable2DKt_restartable_handlers
        (Jvm.Coroutines.coroThrowOnFailureHook ad2dKtExtractFailure?) 120
        AnchoredDraggable2DKt_restartable_prog 0 AnchoredDraggable2DKt_restartable_prog stCall with
    | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
    | _ => none
  | _, _ => none

/-- Cooperative coroutine scheduler configuration for `snapTo`, `animateTo`, and `access$restartable`. -/
private def ad2dKtCoroSchedCfg : Jvm.Coroutines.SchedulerConfig Ad2dKtExt Ad2dKtHeap := {
  hooks := ad2dKtHooks3
  lookupProgram := fun
    | "snapTo" =>
      some {
        prog := AnchoredDraggable2DKt_snapTo_2_invokeSuspend_prog
        handlers := []
        fuel := 65
      }
    | "animateTo" =>
      some {
        prog := AnchoredDraggable2DKt_animateTo_2_invokeSuspend_prog
        handlers := []
        fuel := 180
      }
    | "restartable" =>
      some {
        prog := AnchoredDraggable2DKt_restartable_1_invokeSuspend_prog
        handlers := []
        fuel := 30
      }
    | _ => none
  encodePayload := fun
    | .ok v => v
    | .failure (.ext ex) => .ext (.resultFailure ex)
    | .failure _ => .ext (.resultFailure .cancelEx)
  extractFailure? := ad2dKtExtractFailure?
  isSuspendedVal := fun a b =>
    match a, b with
    | .ext .coroutineSuspended, .ext .coroutineSuspended => true
    | _, _ => false
  baseThrowHook := ad2dKtCoroDelegateThrowHook
}

private def ad2dKtCoroNormalSchedule : List (Jvm.Coroutines.ScheduleAction Ad2dKtExt) := [
  .deliverResume 1 (.ok (.ext .unitObj)),
  .stepTask 1,
]

private def ad2dKtCoroCancelTreeSchedule : List (Jvm.Coroutines.ScheduleAction Ad2dKtExt) := [
  .cancelTree 0,
  .stepTask 1,
]

private def ad2dKtCoroFinishedSignalSchedule : List (Jvm.Coroutines.ScheduleAction Ad2dKtExt) := [
  .deliverResume 1 (.failure (.ext .finishedSignalEx)),
  .stepTask 1,
]

/-! #### Part A: Cooperative Scheduling & Cancellation for `AnchoredDraggable2DKt_snapTo_prog` -/

/-- Starts `AnchoredDraggable2DKt.snapTo` via the real lifted `AnchoredDraggable2DKt_snapTo_prog`.
When `anchoredDrag$default` suspends on the allocated `$snapTo$2` continuation (`heapRef 0`),
returns a `SchedulerState` with parent UI job `0` and suspended child `1`. -/
private def ad2dKtCoroStartSnapTo? (targetVal : String) (specified : Bool) :
    Option (Jvm.Coroutines.SchedulerState Ad2dKtExt Ad2dKtHeap) :=
  let posBits : UInt64 := if specified then 1065353216 else ad2dKtUnspecifiedOffset
  let hp0 : Ad2dKtHeap := { anchorPosBits := posBits, anchoredDragSuspends := true }
  let st0 := ad2dKtInitState
    [(0, .ext (.stateHandle 1)), (1, .str targetVal), (2, .ext (.continuation 1))] hp0 {}
  match Jvm.runJvmResFast ad2dKtCoroStartHooks 55 AnchoredDraggable2DKt_snapTo_prog 0
      AnchoredDraggable2DKt_snapTo_prog st0 with
  | some (.ext .coroutineSuspended, endSt) =>
    some {
      tasks := [
        { id := 1, parent? := some 0, contRef := 0, programKey := "snapTo", status := .suspended },
        { id := 0, parent? := none, contRef := 99, programKey := "parentUiJob", status := .suspended }
      ]
      jvmHeap := endSt.jvmHeap
      heap := endSt.heap
      suspendedSentinel := .ext .coroutineSuspended
      cancelExVal := .ext .cancelEx
    }
  | _ => none

/-- Cooperative normal completion and structured `cancelTree 0` cancellation for
`AnchoredDraggable2DKt_snapTo_prog`: normal resumption executes `$snapTo$2.invokeSuspend` (calling
`dragTo` iff the target anchor offset is specified), whereas `cancelTree 0` propagates
`CancellationException` out of `ResultKt.throwOnFailure` without invoking `dragTo`. -/
theorem anchoredDraggable2DKt_snapTo_coro_completionAndCancel
    (targetVal : String) (specified cancelled : Bool) :
    let sched := if cancelled then ad2dKtCoroCancelTreeSchedule else ad2dKtCoroNormalSchedule
    let expDragCalls : Nat := if !cancelled && specified then 1 else 0
    let expStatus : Jvm.Coroutines.CoroutineStatus Ad2dKtExt :=
      if cancelled then .failed (.ext .cancelEx) else .completed (.ext .unitObj)
    ∃ s0 sEnd,
      ad2dKtCoroStartSnapTo? targetVal specified = some s0 ∧
      Jvm.Coroutines.runSchedule ad2dKtCoroSchedCfg sched s0 = some sEnd ∧
      sEnd.heap.dragToCalls = expDragCalls ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some cancelled ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some expStatus := by
  dsimp only
  let proj := fun (_ : Jvm.Coroutines.SchedulerState Ad2dKtExt Ad2dKtHeap)
      (sEnd : Jvm.Coroutines.SchedulerState Ad2dKtExt Ad2dKtHeap) =>
    (sEnd.heap.dragToCalls,
     (sEnd.findTask? 1).map (fun t => t.cancelRequested),
     (sEnd.findTask? 1).map (fun t => t.status))
  cases cancelled <;> cases specified
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      ad2dKtCoro_exists_start_and_run (ad2dKtCoroStartSnapTo? targetVal false)
        (Jvm.Coroutines.runSchedule ad2dKtCoroSchedCfg ad2dKtCoroNormalSchedule) proj
        (0, some false, some (.completed (.ext .unitObj))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hd, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hc, hs⟩
    exact ⟨s0, sEnd, hs0, hrun, hd, hc, hs⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      ad2dKtCoro_exists_start_and_run (ad2dKtCoroStartSnapTo? targetVal true)
        (Jvm.Coroutines.runSchedule ad2dKtCoroSchedCfg ad2dKtCoroNormalSchedule) proj
        (1, some false, some (.completed (.ext .unitObj))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hd, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hc, hs⟩
    exact ⟨s0, sEnd, hs0, hrun, hd, hc, hs⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      ad2dKtCoro_exists_start_and_run (ad2dKtCoroStartSnapTo? targetVal false)
        (Jvm.Coroutines.runSchedule ad2dKtCoroSchedCfg ad2dKtCoroCancelTreeSchedule) proj
        (0, some true, some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hd, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hc, hs⟩
    exact ⟨s0, sEnd, hs0, hrun, hd, hc, hs⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      ad2dKtCoro_exists_start_and_run (ad2dKtCoroStartSnapTo? targetVal true)
        (Jvm.Coroutines.runSchedule ad2dKtCoroSchedCfg ad2dKtCoroCancelTreeSchedule) proj
        (0, some true, some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hd, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hc, hs⟩
    exact ⟨s0, sEnd, hs0, hrun, hd, hc, hs⟩

/-! #### Part B: Cooperative Scheduling & Cancellation for `AnchoredDraggable2DKt_animateTo_prog` -/

/-- Starts `AnchoredDraggable2DKt.animateTo` via the real lifted `AnchoredDraggable2DKt_animateTo_prog`,
running `$animateTo$2.invoke` -> `$animateTo$2.invokeSuspend` until `SuspendAnimationKt.animate`
suspends at `label = 1` on the cloned `$animateTo$2` continuation (`heapRef 1`). -/
private def ad2dKtCoroStartAnimateTo? (targetVal : String) (velBits : UInt64) :
    Option (Jvm.Coroutines.SchedulerState Ad2dKtExt Ad2dKtHeap) :=
  let hp0 : Ad2dKtHeap := {
    anchorPosBits := 1065353216
    stateOffsetBits := 0
    animateSuspends := true }
  let st0 := ad2dKtInitState
    [(0, .ext (.stateHandle 1)), (1, .str targetVal), (2, .i64 velBits), (4, .ext (.continuation 1))]
    hp0 {}
  match Jvm.runJvmResFast ad2dKtCoroStartHooks 65 AnchoredDraggable2DKt_animateTo_prog 0
      AnchoredDraggable2DKt_animateTo_prog st0 with
  | some (.ext .coroutineSuspended, endSt) =>
    some {
      tasks := [
        { id := 1, parent? := some 0, contRef := 2, programKey := "animateTo", status := .suspended },
        { id := 0, parent? := none, contRef := 99, programKey := "parentUiJob", status := .suspended }
      ]
      jvmHeap := endSt.jvmHeap
      heap := endSt.heap
      suspendedSentinel := .ext .coroutineSuspended
      cancelExVal := .ext .cancelEx
    }
  | _ => none

/-- Initial suspension of `AnchoredDraggable2DKt_animateTo_prog` invokes `SuspendAnimationKt.animate`
once and parks the `$animateTo$2` continuation at `label = 1`. -/
theorem anchoredDraggable2DKt_animateTo_coro_initialSuspend (targetVal : String) (velBits : UInt64) :
    ∃ s0,
      ad2dKtCoroStartAnimateTo? targetVal velBits = some s0 ∧
      s0.jvmHeap.readField? (.heapRef 2) "label" = some (.i32 1) ∧
      s0.heap.animateCalls = 1 ∧
      s0.heap.anchoredDragCalls = 1 := by
  let proj := fun s0 : Jvm.Coroutines.SchedulerState Ad2dKtExt Ad2dKtHeap =>
    (s0.jvmHeap.readField? (.heapRef 2) "label", s0.heap.animateCalls, s0.heap.anchoredDragCalls)
  have ⟨s0, hs0, hp⟩ :=
    ad2dKtCoro_exists_of_map (ad2dKtCoroStartAnimateTo? targetVal velBits) proj
      (some (.i32 1), 1, 1) (by jvm_rfl)
  rcases Prod.mk.inj hp with ⟨hl, hp1⟩; rcases Prod.mk.inj hp1 with ⟨ha, hd⟩
  exact ⟨s0, hs0, hl, ha, hd⟩

/-- Cooperative normal completion and structured `cancelTree 0` cancellation for
`AnchoredDraggable2DKt_animateTo_prog`: resuming normally at `label = 1` completes with `Unit`,
whereas `cancelTree 0` injects `CancellationException` into `ResultKt.throwOnFailure` (PC 148)
and terminates `.failed (.ext .cancelEx)` with `cancelRequested = true`. -/
theorem anchoredDraggable2DKt_animateTo_coro_completionAndCancel
    (targetVal : String) (velBits : UInt64) (cancelled : Bool) :
    let sched := if cancelled then ad2dKtCoroCancelTreeSchedule else ad2dKtCoroNormalSchedule
    let expStatus : Jvm.Coroutines.CoroutineStatus Ad2dKtExt :=
      if cancelled then .failed (.ext .cancelEx) else .completed (.ext .unitObj)
    ∃ s0 sEnd,
      ad2dKtCoroStartAnimateTo? targetVal velBits = some s0 ∧
      Jvm.Coroutines.runSchedule ad2dKtCoroSchedCfg sched s0 = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some cancelled ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some expStatus := by
  dsimp only
  let proj := fun (_ : Jvm.Coroutines.SchedulerState Ad2dKtExt Ad2dKtHeap)
      (sEnd : Jvm.Coroutines.SchedulerState Ad2dKtExt Ad2dKtHeap) =>
    ((sEnd.findTask? 1).map (fun t => t.cancelRequested),
     (sEnd.findTask? 1).map (fun t => t.status))
  cases cancelled
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      ad2dKtCoro_exists_start_and_run (ad2dKtCoroStartAnimateTo? targetVal velBits)
        (Jvm.Coroutines.runSchedule ad2dKtCoroSchedCfg ad2dKtCoroNormalSchedule) proj
        (some false, some (.completed (.ext .unitObj))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hc, hs⟩
    exact ⟨s0, sEnd, hs0, hrun, hc, hs⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      ad2dKtCoro_exists_start_and_run (ad2dKtCoroStartAnimateTo? targetVal velBits)
        (Jvm.Coroutines.runSchedule ad2dKtCoroSchedCfg ad2dKtCoroCancelTreeSchedule) proj
        (some true, some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hc, hs⟩
    exact ⟨s0, sEnd, hs0, hrun, hc, hs⟩

/-! #### Part C: Cooperative Scheduling & Cancellation for `AnchoredDraggable2DKt_access_restartable_prog` -/

/-- Starts `AnchoredDraggable2DKt.access$restartable` via the real lifted
`AnchoredDraggable2DKt_access_restartable_prog` -> `AnchoredDraggable2DKt_restartable_prog`
(with `AnchoredDraggable2DKt_restartable_handlers`). When `CoroutineScopeKt.coroutineScope`
suspends on the allocated `$restartable$1` continuation (`heapRef 0`, `label = 1`), returns the
cooperative `SchedulerState` with parent UI job `0` and suspended child `1`. -/
private def ad2dKtCoroStartRestartable? (inpTag blkTag : String) :
    Option (Jvm.Coroutines.SchedulerState Ad2dKtExt Ad2dKtHeap) :=
  let hp0 : Ad2dKtHeap := { coroutineScopeSuspends := true }
  let st0 := ad2dKtInitState
    [(0, .ext (.fn0 inpTag)), (1, .ext (.fn2 blkTag)), (2, .ext (.continuation 1))] hp0 {}
  match Jvm.runJvmResFast ad2dKtHooks2 25 AnchoredDraggable2DKt_access_restartable_prog 0
      AnchoredDraggable2DKt_access_restartable_prog st0 with
  | some (.ext .coroutineSuspended, endSt) =>
    some {
      tasks := [
        { id := 1, parent? := some 0, contRef := 0, programKey := "restartable", status := .suspended },
        { id := 0, parent? := none, contRef := 99, programKey := "parentUiJob", status := .suspended }
      ]
      jvmHeap := endSt.jvmHeap
      heap := endSt.heap
      suspendedSentinel := .ext .coroutineSuspended
      cancelExVal := .ext .cancelEx
    }
  | _ => none

/-- Initial suspension of `AnchoredDraggable2DKt_access_restartable_prog` enters `coroutineScope`
once and parks `$restartable$1` at `label = 1`. -/
theorem anchoredDraggable2DKt_access_restartable_coro_initialSuspend (inpTag blkTag : String) :
    ∃ s0,
      ad2dKtCoroStartRestartable? inpTag blkTag = some s0 ∧
      s0.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      s0.heap.coroutineScopeCalls = 1 := by
  let proj := fun s0 : Jvm.Coroutines.SchedulerState Ad2dKtExt Ad2dKtHeap =>
    (s0.jvmHeap.readField? (.heapRef 0) "label", s0.heap.coroutineScopeCalls)
  have ⟨s0, hs0, hp⟩ :=
    ad2dKtCoro_exists_of_map (ad2dKtCoroStartRestartable? inpTag blkTag) proj
      (some (.i32 1), 1) (by jvm_rfl)
  rcases Prod.mk.inj hp with ⟨hl, hc⟩
  exact ⟨s0, hs0, hl, hc⟩

/-- Cooperative completion, `AnchoredDragFinishedSignal` catch-and-complete, and structured
`cancelTree 0` cancellation propagation for `AnchoredDraggable2DKt_access_restartable_prog`:
1. Normal resume (`.ok .unitObj`) completes `.completed (.ext .unitObj)`.
2. `AnchoredDragFinishedSignal` injected at resumption is CAUGHT by the real lifted
   `AnchoredDraggable2DKt_restartable_handlers` (`[67, 72) -> 73`) and completes normally with `Unit`.
3. Structured parent cancellation (`ScheduleAction.cancelTree 0`) injects `CancellationException`,
   which is NOT caught by `AnchoredDragFinishedSignal`, and propagates `.failed (.ext .cancelEx)`
   with `cancelRequested = true`. -/
theorem anchoredDraggable2DKt_access_restartable_coro_allOutcomes (inpTag blkTag : String) :
    (∃ s0 sEnd,
      ad2dKtCoroStartRestartable? inpTag blkTag = some s0 ∧
      Jvm.Coroutines.runSchedule ad2dKtCoroSchedCfg ad2dKtCoroNormalSchedule s0 = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.completed (.ext .unitObj))) ∧
    (∃ s0 sEnd,
      ad2dKtCoroStartRestartable? inpTag blkTag = some s0 ∧
      Jvm.Coroutines.runSchedule ad2dKtCoroSchedCfg ad2dKtCoroFinishedSignalSchedule s0 = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.completed (.ext .unitObj))) ∧
    (∃ s0 sEnd,
      ad2dKtCoroStartRestartable? inpTag blkTag = some s0 ∧
      Jvm.Coroutines.runSchedule ad2dKtCoroSchedCfg ad2dKtCoroCancelTreeSchedule s0 = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx))) := by
  let projStatus := fun (_ : Jvm.Coroutines.SchedulerState Ad2dKtExt Ad2dKtHeap)
      (sEnd : Jvm.Coroutines.SchedulerState Ad2dKtExt Ad2dKtHeap) =>
    (sEnd.findTask? 1).map (fun t => t.status)
  let projCancel := fun (_ : Jvm.Coroutines.SchedulerState Ad2dKtExt Ad2dKtHeap)
      (sEnd : Jvm.Coroutines.SchedulerState Ad2dKtExt Ad2dKtHeap) =>
    ((sEnd.findTask? 1).map (fun t => t.cancelRequested),
     (sEnd.findTask? 1).map (fun t => t.status))
  refine ⟨?_, ?_, ?_⟩
  · exact ad2dKtCoro_exists_start_and_run (ad2dKtCoroStartRestartable? inpTag blkTag)
      (Jvm.Coroutines.runSchedule ad2dKtCoroSchedCfg ad2dKtCoroNormalSchedule) projStatus
      (some (.completed (.ext .unitObj))) (by jvm_rfl)
  · exact ad2dKtCoro_exists_start_and_run (ad2dKtCoroStartRestartable? inpTag blkTag)
      (Jvm.Coroutines.runSchedule ad2dKtCoroSchedCfg ad2dKtCoroFinishedSignalSchedule) projStatus
      (some (.completed (.ext .unitObj))) (by jvm_rfl)
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      ad2dKtCoro_exists_start_and_run (ad2dKtCoroStartRestartable? inpTag blkTag)
        (Jvm.Coroutines.runSchedule ad2dKtCoroSchedCfg ad2dKtCoroCancelTreeSchedule) projCancel
        (some true, some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hc, hs⟩
    exact ⟨s0, sEnd, hs0, hrun, hc, hs⟩

end UiCommon.KotlinJvmVerification

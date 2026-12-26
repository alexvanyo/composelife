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
# JVM Bytecode Equivalence & Cooperative Cancellation Verification for
`AnchoredDraggable2DNode`, `DragEvent`, and `DragGestureNode`

Proves all 98 lifted methods (plus the `DragGestureNode_initializePointerInputNode_1_1_invokeSuspend_handlers`
and `DragGestureNode_startListeningForEvents_1_invokeSuspend_handlers` exception tables) across the 16-class
`AnchoredDraggable2DNode` + `DragGestureNode` + `DragEvent` closure in `:ui-common`:
1. `AnchoredDraggable2DNode` (11m), `AnchoredDraggable2DNode$drag$2` (5m),
   `AnchoredDraggable2DNode$onDragStopped$1` (5m)
2. `DragEvent` (3m), `DragEvent$DragCancelled` (5m), `DragEvent$DragDelta` (4m),
   `DragEvent$DragStarted` (4m), `DragEvent$DragStopped` (4m)
3. `DragGestureNode` (29m), `DragGestureNode$initializePointerInputNode$1` (7m),
   `DragGestureNode$initializePointerInputNode$1$1` (5m + handlers),
   `DragGestureNode$processDragCancel$1` (2m), `DragGestureNode$processDragStart$1` (2m),
   `DragGestureNode$processDragStop$1` (2m),
   `DragGestureNode$startListeningForEvents$1` (5m + handlers),
   `DragGestureNode$startListeningForEvents$1$1` (5m)

Also includes `Jvm.Coroutines` cooperative scheduling & structured cancellation proofs on
`AnchoredDraggable2DNode$onDragStopped$1.invokeSuspend`, `AnchoredDraggable2DNode$drag$2.invokeSuspend`,
and `DragGestureNode$initializePointerInputNode$1$1.invokeSuspend`.
-/

/-! ### Self-Contained Semantics, Packed Float Geometry, Domain, Heap, and Layered Hooks -/

/-- Sign-extension of `UInt32` to `UInt64` matching JVM `i2l`. -/
private def dragNodeSignExt32To64 (x : UInt32) : UInt64 :=
  UInt64.ofBitVec (x.toBitVec.signExtend 64)

/-- Packs two `Float32` values into a 64-bit Compose `Offset` / `Velocity` bit pattern. -/
private def dragNodePackF32Pair (x y : Float32) : UInt64 :=
  (dragNodeSignExt32To64 x.toBits <<< 32) ||| (dragNodeSignExt32To64 y.toBits &&& 4294967295)

/-- Extracts the `x` component of a packed 64-bit `Offset` or `Velocity`. -/
private def dragNodeUnpackX (bits : UInt64) : Float32 :=
  Float32.ofBits (bits >>> 32).toUInt32

/-- Extracts the `y` component of a packed 64-bit `Offset` or `Velocity`. -/
private def dragNodeUnpackY (bits : UInt64) : Float32 :=
  Float32.ofBits (bits &&& 4294967295).toUInt32

/-- Scales a packed 64-bit `Offset` or `Velocity` by a `Float32` scalar. -/
private def dragNodeScalePair (bits : UInt64) (s : Float32) : UInt64 :=
  dragNodePackF32Pair (dragNodeUnpackX bits * s) (dragNodeUnpackY bits * s)

/-- Subtracts two packed 64-bit `Offset` values componentwise. -/
private def dragNodeSubPair (a b : UInt64) : UInt64 :=
  dragNodePackF32Pair (dragNodeUnpackX a - dragNodeUnpackX b)
    (dragNodeUnpackY a - dragNodeUnpackY b)

/-- Replaces NaN components of a packed 64-bit `Velocity` with `0.0f`. -/
private def dragNodeValidVelocity (bits : UInt64) : UInt64 :=
  let x := dragNodeUnpackX bits
  let y := dragNodeUnpackY bits
  dragNodePackF32Pair (if x.isNaN then Float32.ofBits 0 else x)
    (if y.isNaN then Float32.ofBits 0 else y)

/-- Negate-if-reversed helper matching `AnchoredDraggable2DNode.reverseIfNeeded`. -/
private def dragNodeReversePair (rev : Bool) (bits : UInt64) : UInt64 :=
  dragNodeScalePair bits (if rev then Float32.ofBits 3212836864 else Float32.ofBits 1065353216)

/-- Minimal domain extension for the 16-class `AnchoredDraggable2DNode` / `DragGestureNode` / `DragEvent` closure. -/
private inductive DragNodeExt where
  | unitObj
  | coroutineSuspended
  | cancelEx
  | resultFailure (ex : DragNodeExt)
  | velocityCompanion
  | dragCancelledSingleton
  | stateHandle (id : UInt32)
  | interactionSource (id : UInt32)
  | orientation (isVertical : Bool)
  | dragScope (id : UInt32)
  | anchors (id : UInt32)
  | coroutineScope (id : UInt32)
  | pointerInputScope (id : UInt32)
  | pointerInputNode (id : UInt32)
  | pointerEvent (id : UInt32)
  | pointerEventPass (id : UInt32)
  | pointerChange (id : UInt32) (posBits : UInt64)
  | boxedOffset (bits : UInt64)
  | localViewConfig
  | viewConfig
  | channel (id : UInt32)
  | channelResult (ok : Bool)
  | job (id : UInt32)
  | fn0 (tag : String)
  | fn1 (tag : String)
  | fn2 (tag : String)
  | fn3 (tag : String)
  | continuation (id : UInt32)
  deriving Inhabited

private abbrev DragNodeVal := Jvm.JvmVal DragNodeExt

/-- Auxiliary heap state modeling Compose node delegation, interaction sources, channels,
velocity tracking, and configurable coroutine suspension/callback behavior. -/
private structure DragNodeHeap where
  anchoredDragSuspends : Bool := false
  anchoredDragCalls : Nat := 0
  settleSuspends : Bool := false
  settleCalls : Nat := 0
  lastSettleVel : UInt64 := 0
  newOffsetDeltaAdd : UInt64 := 0
  dragToCalls : Nat := 0
  lastDragToOffset : UInt64 := 0
  lastDragToVel : UInt64 := 0
  forEachDeltaSuspends : Bool := false
  forEachDeltaCalls : Nat := 0
  launchCalls : Nat := 0
  lastLaunchedCls : String := ""
  coroutineScopeSuspends : Bool := false
  coroutineScopeCalls : Nat := 0
  scopeActiveSteps : Nat := 0
  detectDragSuspends : Bool := false
  detectDragCalls : Nat := 0
  canDragResult : Bool := true
  canDragCalls : Nat := 0
  startDragImmResult : Bool := false
  emitSuspends : Bool := false
  emitCalls : Nat := 0
  lastEmitCls : String := ""
  tryEmitCalls : Nat := 0
  lastTryEmitCls : String := ""
  delegateCalls : Nat := 0
  undelegateCalls : Nat := 0
  pointerEventCalls : Nat := 0
  lastPointerEventBounds : UInt64 := 0
  cancelPointerInputCalls : Nat := 0
  resetPointerInputCalls : Nat := 0
  onDragStartedCalls : Nat := 0
  lastOnDragStartedPos : UInt64 := 0
  onDragStoppedCalls : Nat := 0
  lastOnDragStoppedVel : UInt64 := 0
  dragMethodSuspends : Bool := false
  dragMethodCalls : Nat := 0
  processDeltaCalls : Nat := 0
  lastProcessedDelta : UInt64 := 0
  channelCreatedCount : Nat := 0
  channelTrySendCalls : Nat := 0
  lastChannelSentKind : String := ""
  lastChannelSentBits : UInt64 := 0
  channelReceiveSuspends : Bool := false
  channelReceiveCalls : Nat := 0
  channelQueue : List DragNodeVal := []
  vtAddCalls : Nat := 0
  vtResetCalls : Nat := 0
  maxFlingVelocity : Float32 := Float32.ofBits 1148846080 -- 1000.0f
  lastCalcMaxVel : UInt64 := 0
  calculatedVelocity : UInt64 := 0
  onDensityChangeCalls : Nat := 0
  onViewConfigChangeCalls : Nat := 0
  interceptOutOfBoundsResult : Bool := false
  sharePointerInputResult : Bool := false
  touchBoundsExpansionResult : UInt64 := 0
  deriving Inhabited

private abbrev DragNodeState := Jvm.JvmState DragNodeExt DragNodeHeap

private def dragNodeInitState (slots : List (Nat × DragNodeVal))
    (hp : DragNodeHeap := {}) (jh : Jvm.JvmHeap DragNodeExt := {}) : DragNodeState :=
  Jvm.initJvmState slots (.i32 0) hp jh

/-- Extracts wrapped `Throwable` from `kotlin.Result$Failure` for `ResultKt.throwOnFailure`. -/
private def dragNodeExtractFailure? : DragNodeVal → Option DragNodeVal
  | .ext (.resultFailure ex) => some (.ext ex)
  | _ => none

/-- Fast structural equality on `DragNodeExt` (without deriving a giant `DecidableEq`). -/
private def dragNodeBeqExt : DragNodeExt → DragNodeExt → Bool
  | .unitObj, .unitObj => true
  | .coroutineSuspended, .coroutineSuspended => true
  | .cancelEx, .cancelEx => true
  | .dragCancelledSingleton, .dragCancelledSingleton => true
  | .stateHandle a, .stateHandle b => a == b
  | .interactionSource a, .interactionSource b => a == b
  | .orientation a, .orientation b => a == b
  | .dragScope a, .dragScope b => a == b
  | .anchors a, .anchors b => a == b
  | .coroutineScope a, .coroutineScope b => a == b
  | .pointerInputScope a, .pointerInputScope b => a == b
  | .pointerInputNode a, .pointerInputNode b => a == b
  | .channel a, .channel b => a == b
  | .fn0 a, .fn0 b => a == b
  | .fn1 a, .fn1 b => a == b
  | .fn2 a, .fn2 b => a == b
  | .fn3 a, .fn3 b => a == b
  | .continuation a, .continuation b => a == b
  | _, _ => false

/-- Fast reference-equality hook for `if_acmpeq`/`if_acmpne` on `DragNodeExt`. -/
private def dragNodeBeqRefExt : DragNodeExt → DragNodeExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ | _, .coroutineSuspended => some false
  | .unitObj, .unitObj => some true
  | .orientation a, .orientation b => some (a == b)
  | .dragCancelledSingleton, .dragCancelledSingleton => some true
  | .dragCancelledSingleton, _ | _, .dragCancelledSingleton => some false
  | _, _ => none

/-- Exact JVM class/interface subtyping relation for all 16 lifted classes and Compose/Coroutines types. -/
private def dragNodeIsSubtypeOf (sub sup : String) : Bool :=
  Jvm.defaultClassIsSubtypeOf sub sup ||
  match sub, sup with
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode",
    "com/alexvanyo/composelife/ui/util/DragGestureNode" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode",
    "androidx/compose/ui/node/CompositionLocalConsumerModifierNode" => true
  | "com/alexvanyo/composelife/ui/util/DragGestureNode",
    "androidx/compose/ui/node/CompositionLocalConsumerModifierNode" => true
  | "com/alexvanyo/composelife/ui/util/DragEvent$DragCancelled",
    "com/alexvanyo/composelife/ui/util/DragEvent" => true
  | "com/alexvanyo/composelife/ui/util/DragEvent$DragDelta",
    "com/alexvanyo/composelife/ui/util/DragEvent" => true
  | "com/alexvanyo/composelife/ui/util/DragEvent$DragStarted",
    "com/alexvanyo/composelife/ui/util/DragEvent" => true
  | "com/alexvanyo/composelife/ui/util/DragEvent$DragStopped",
    "com/alexvanyo/composelife/ui/util/DragEvent" => true
  | "androidx/compose/foundation/interaction/DragInteraction$Start",
    "androidx/compose/foundation/interaction/Interaction" => true
  | "androidx/compose/foundation/interaction/DragInteraction$Stop",
    "androidx/compose/foundation/interaction/Interaction" => true
  | "androidx/compose/foundation/interaction/DragInteraction$Cancel",
    "androidx/compose/foundation/interaction/Interaction" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$drag$2",
    "kotlin/jvm/functions/Function3" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$drag$2",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$onDragStopped$1",
    "kotlin/jvm/functions/Function2" => true
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$onDragStopped$1",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/DragGestureNode$initializePointerInputNode$1",
    "androidx/compose/ui/input/pointer/PointerInputEventHandler" => true
  | "com/alexvanyo/composelife/ui/util/DragGestureNode$initializePointerInputNode$1$1",
    "kotlin/jvm/functions/Function2" => true
  | "com/alexvanyo/composelife/ui/util/DragGestureNode$initializePointerInputNode$1$1",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragCancel$1",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragStart$1",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragStop$1",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1",
    "kotlin/jvm/functions/Function2" => true
  | "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1$1",
    "kotlin/jvm/functions/Function2" => true
  | "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1$1",
    "kotlin/coroutines/Continuation" => true
  | "java/util/concurrent/CancellationException", "java/lang/Exception" => true
  | "java/util/concurrent/CancellationException", "java/lang/RuntimeException" => true
  | "java/util/concurrent/CancellationException", "java/lang/Throwable" => true
  | _, _ => false

/-- Type-checked cast hook for non-heap extension values. -/
private def dragNodeCheckCast (cls : String) (v : DragNodeVal) : Option DragNodeVal :=
  match cls, v with
  | "com/alexvanyo/composelife/ui/util/DragEvent", .ext .dragCancelledSingleton => some v
  | "com/alexvanyo/composelife/ui/util/DragEvent$DragCancelled", .ext .dragCancelledSingleton => some v
  | "com/alexvanyo/composelife/ui/util/AnchoredDrag2DScope", .ext (.dragScope _) => some v
  | "com/alexvanyo/composelife/ui/util/DraggableAnchors2D", .ext (.anchors _) => some v
  | "androidx/compose/ui/node/DelegatableNode", .ext (.pointerInputNode _) => some v
  | "androidx/compose/ui/input/pointer/SuspendingPointerInputModifierNode",
    .ext (.pointerInputNode _) => some v
  | "androidx/compose/runtime/CompositionLocal", .ext .localViewConfig => some v
  | "androidx/compose/ui/platform/ViewConfiguration", .ext .viewConfig => some v
  | "kotlinx/coroutines/CoroutineScope", .ext (.coroutineScope _) => some v
  | "kotlin/coroutines/Continuation", .ext (.continuation _) => some v
  | "kotlin/jvm/functions/Function1", .ext (.fn1 _) => some v
  | "kotlin/jvm/functions/Function2", .ext (.fn2 _) => some v
  | "kotlin/jvm/functions/Function3", .ext (.fn3 _) => some v
  | "java/util/concurrent/CancellationException", .ext .cancelEx => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

/-- Helper classifying an emitted/sent `DragEvent` or `DragInteraction` heap/ext value for heap logging. -/
private def dragNodeClassifyEvent (jh : Jvm.JvmHeap DragNodeExt) : DragNodeVal → String × UInt64
  | .ext .dragCancelledSingleton => ("DragCancelled", 0)
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance "com/alexvanyo/composelife/ui/util/DragEvent$DragCancelled" _) =>
      ("DragCancelled", 0)
    | some (.instance "com/alexvanyo/composelife/ui/util/DragEvent$DragStarted" fields) =>
      let bits := match fields.find? (fun p => p.1 == "startPoint") with
        | some (_, .i64 b) => b | _ => 0
      ("DragStarted", bits)
    | some (.instance "com/alexvanyo/composelife/ui/util/DragEvent$DragDelta" fields) =>
      let bits := match fields.find? (fun p => p.1 == "delta") with
        | some (_, .i64 b) => b | _ => 0
      ("DragDelta", bits)
    | some (.instance "com/alexvanyo/composelife/ui/util/DragEvent$DragStopped" fields) =>
      let bits := match fields.find? (fun p => p.1 == "velocity") with
        | some (_, .i64 b) => b | _ => 0
      ("DragStopped", bits)
    | some (.instance cls _) => (cls, 0)
    | _ => ("unknown", 0)
  | _ => ("other", 0)

/-- Extracts the short class name of a heap ref (or `"ext"`). -/
private def dragNodeObjCls (jh : Jvm.JvmHeap DragNodeExt) : DragNodeVal → String
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance cls _) => cls
    | _ => "nonInstance"
  | _ => "ext"

/-- Default fields initialized on `newClass` allocation. -/
private def dragNodeNewClassFields (cls : String) : List (String × DragNodeVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$drag$2" =>
    [("label", .i32 0), ("L$0", .null)]
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$onDragStopped$1" =>
    [("label", .i32 0)]
  | "com/alexvanyo/composelife/ui/util/DragGestureNode$initializePointerInputNode$1$1" =>
    [("label", .i32 0), ("L$0", .null)]
  | "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragCancel$1" =>
    [("label", .i32 0), ("result", .null), ("L$0", .null)]
  | "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragStart$1" =>
    [("label", .i32 0), ("result", .null), ("L$0", .null), ("L$1", .null)]
  | "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragStop$1" =>
    [("label", .i32 0), ("result", .null), ("L$0", .null), ("L$1", .null)]
  | "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1" =>
    [("label", .i32 0), ("L$0", .null), ("L$1", .null), ("L$2", .null)]
  | "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1$1" =>
    [("label", .i32 0), ("L$0", .null), ("L$1", .null)]
  | "kotlin/jvm/internal/Ref$ObjectRef" => [("element", .null)]
  | _ => []

/-- Level 0 (leaf) hooks: external runtime, Compose UI, Coroutines, and abstract `DragGestureNode` methods. -/
private def dragNodeHooks0 : Jvm.JvmHooks DragNodeExt DragNodeHeap where
  beqExt := dragNodeBeqExt
  beqRefExt := dragNodeBeqRefExt
  extDisjointFromHeap := fun
    | .coroutineSuspended => true
    | .unitObj => true
    | .dragCancelledSingleton => false
    | _ => false
  isSubtypeOf := dragNodeIsSubtypeOf
  checkCast := dragNodeCheckCast
  checkInstanceOf := fun cls v =>
    match cls, v with
    | "java/util/concurrent/CancellationException", .ext .cancelEx => true
    | "java/lang/Exception", .ext .cancelEx => true
    | "java/lang/RuntimeException", .ext .cancelEx => true
    | "java/lang/Throwable", .ext .cancelEx => true
    | "com/alexvanyo/composelife/ui/util/DragEvent", .ext .dragCancelledSingleton => true
    | "com/alexvanyo/composelife/ui/util/DragEvent$DragCancelled", .ext .dragCancelledSingleton => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  resolveStatic st cls field _desc :=
    match st.jvmHeap.getStatic? cls field with
    | some v => some v
    | none =>
      match cls, field with
      | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
      | "androidx/compose/ui/unit/Velocity", "Companion" => some (.ext .velocityCompanion)
      | "com/alexvanyo/composelife/ui/util/DragEvent$DragCancelled", "INSTANCE" =>
        some (.ext .dragCancelledSingleton)
      | _, _ => none
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls (dragNodeNewClassFields cls))
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind _bsmArg desc :=
    if bsmKind == "LambdaMetafactory" then
      if desc.utf8ByteSize < 100 then
        Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.fn0 "dragNodeLambda"))
      else
        Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.fn1 "dragNodeLambda2"))
    else .inr none
  stepInvokeSpecial st cls method desc :=
    match method, cls, desc, st.stack with
    | "<init>", "java/lang/Object", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "<init>", "androidx/compose/ui/node/DelegatingNode", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "<init>", "kotlin/coroutines/jvm/internal/SuspendLambda",
        "(ILkotlin/coroutines/Continuation;)V",
        cont :: .i32 arity :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "label" (.i32 0)
      let h2 := h1.writeField addr "arity" (.i32 arity)
      let h3 := h2.writeField addr "completion" cont
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
    | "<init>", "kotlin/coroutines/jvm/internal/ContinuationImpl",
        "(Lkotlin/coroutines/Continuation;)V",
        cont :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "label" (.i32 0)
      let h2 := h1.writeField addr "completion" cont
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
    | "<init>", "kotlin/jvm/internal/Ref$ObjectRef", "()V", .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "element" .null
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
    | "<init>", "java/lang/IllegalStateException", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "message" (.str msg)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
    | "<init>", "java/lang/UnsupportedOperationException", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "message" (.str msg)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
    | "<init>", "androidx/compose/ui/input/pointer/util/VelocityTracker", "()V",
        .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "<init>", "androidx/compose/foundation/interaction/DragInteraction$Start", "()V",
        .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "<init>", "androidx/compose/foundation/interaction/DragInteraction$Stop",
        "(Landroidx/compose/foundation/interaction/DragInteraction$Start;)V",
        startVal :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "start" startVal
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
    | "<init>", "androidx/compose/foundation/interaction/DragInteraction$Cancel",
        "(Landroidx/compose/foundation/interaction/DragInteraction$Start;)V",
        startVal :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "start" startVal
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
    | "onDensityChange", "androidx/compose/ui/node/PointerInputModifierNode", "()V",
        _recv :: rest =>
      let hp' := { st.heap with onDensityChangeCalls := st.heap.onDensityChangeCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "onViewConfigurationChange", "androidx/compose/ui/node/PointerInputModifierNode", "()V",
        _recv :: rest =>
      let hp' := { st.heap with onViewConfigChangeCalls := st.heap.onViewConfigChangeCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "interceptOutOfBoundsChildEvents", "androidx/compose/ui/node/PointerInputModifierNode", "()Z",
        _recv :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.interceptOutOfBoundsResult :: rest })
    | "sharePointerInputWithSiblings", "androidx/compose/ui/node/PointerInputModifierNode", "()Z",
        _recv :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.sharePointerInputResult :: rest })
    | "getTouchBoundsExpansion-RZrCHBk", "androidx/compose/ui/node/PointerInputModifierNode", "()J",
        _recv :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.touchBoundsExpansionResult :: rest })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
    | some r => r
    | none =>
      match method, cls, desc, st.stack with
      | "checkNotNullParameter", "kotlin/jvm/internal/Intrinsics",
          "(Ljava/lang/Object;Ljava/lang/String;)V", _msg :: obj :: rest =>
        if !obj.isNull then .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | "checkNotNull", "kotlin/jvm/internal/Intrinsics",
          "(Ljava/lang/Object;Ljava/lang/String;)V", _msg :: obj :: rest =>
        if !obj.isNull then .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | "areEqual", "kotlin/jvm/internal/Intrinsics",
          "(Ljava/lang/Object;Ljava/lang/Object;)Z", b :: a :: rest =>
        let eq := match a, b with
          | .null, .null => true
          | .ext ea, .ext eb => dragNodeBeqExt ea eb
          | .heapRef ra, .heapRef rb => ra == rb
          | .str sa, .str sb => sa == sb
          | .i32 x, .i32 y => x == y
          | .i64 x, .i64 y => x == y
          | .bool x, .bool y => x == y
          | _, _ => false
        .inl (some { st with pc := st.pc + 1, stack := .bool eq :: rest })
      | "times-adjELrA", "androidx/compose/ui/unit/Velocity", "(JF)J",
          .f32 s :: .i64 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (dragNodeScalePair v s) :: rest })
      | "times-tuRUvjQ", "androidx/compose/ui/geometry/Offset", "(JF)J",
          .f32 s :: .i64 o :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (dragNodeScalePair o s) :: rest })
      | "minus-MK-Hz9U", "androidx/compose/ui/geometry/Offset", "(JJ)J",
          .i64 b :: .i64 a :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (dragNodeSubPair a b) :: rest })
      | "Velocity", "androidx/compose/ui/unit/VelocityKt", "(FF)J",
          .f32 y :: .f32 x :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (dragNodePackF32Pair x y) :: rest })
      | "addPointerInputChange", "androidx/compose/ui/input/pointer/util/VelocityTrackerKt",
          "(Landroidx/compose/ui/input/pointer/util/VelocityTracker;Landroidx/compose/ui/input/pointer/PointerInputChange;)V",
          _chg :: _vt :: rest =>
        let hp' := { st.heap with vtAddCalls := st.heap.vtAddCalls + 1 }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | "SuspendingPointerInputModifierNode",
          "androidx/compose/ui/input/pointer/SuspendingPointerInputFilterKt",
          "(Landroidx/compose/ui/input/pointer/PointerInputEventHandler;)Landroidx/compose/ui/input/pointer/SuspendingPointerInputModifierNode;",
          _handler :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerInputNode 1) :: rest })
      | "getLocalViewConfiguration", "androidx/compose/ui/platform/CompositionLocalsKt",
          "()Landroidx/compose/runtime/ProvidableCompositionLocal;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .localViewConfig :: rest })
      | "currentValueOf", "androidx/compose/ui/node/CompositionLocalConsumerModifierNodeKt",
          "(Landroidx/compose/ui/node/CompositionLocalConsumerModifierNode;Landroidx/compose/runtime/CompositionLocal;)Ljava/lang/Object;",
          .ext .localViewConfig :: _node :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .viewConfig :: rest })
      | "dragTo-KzKsnYA$default", "com/alexvanyo/composelife/ui/util/AnchoredDrag2DScope",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDrag2DScope;JJILjava/lang/Object;)V",
          _sup :: _mask :: .i64 vel :: .i64 off :: .ext (.dragScope _) :: rest =>
        let hp' := { st.heap with
          dragToCalls := st.heap.dragToCalls + 1
          lastDragToOffset := off
          lastDragToVel := vel }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | "access$getAlwaysDrag$p", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt",
          "()Lkotlin/jvm/functions/Function1;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "AlwaysDrag") :: rest })
      | "access$toValidVelocity-TH1AsA0", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt",
          "(J)J", .i64 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (dragNodeValidVelocity v) :: rest })
      | "detectDragGestures", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt",
          "(Landroidx/compose/ui/input/pointer/PointerInputScope;Lkotlin/jvm/functions/Function3;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Landroidx/compose/foundation/gestures/Orientation;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: _onDrag :: _orient :: _shouldAwait :: _onCancel :: _onEnd :: _onStart :: _scope :: rest =>
        let hp' := { st.heap with detectDragCalls := st.heap.detectDragCalls + 1 }
        let retV := if st.heap.detectDragSuspends then .ext .coroutineSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := retV :: rest, heap := hp' })
      | "anchoredDrag$default", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Landroidx/compose/foundation/MutatePriority;Lkotlin/jvm/functions/Function3;Lkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
          _sup :: _mask :: _cont :: _blk :: _prio :: _state :: rest =>
        let hp' := { st.heap with anchoredDragCalls := st.heap.anchoredDragCalls + 1 }
        let retV := if st.heap.anchoredDragSuspends then .ext .coroutineSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := retV :: rest, heap := hp' })
      | "launch$default", "kotlinx/coroutines/BuildersKt",
          "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/CoroutineContext;Lkotlinx/coroutines/CoroutineStart;Lkotlin/jvm/functions/Function2;ILjava/lang/Object;)Lkotlinx/coroutines/Job;",
          _sup :: _mask :: fn2 :: _start :: _ctx :: _scope :: rest =>
        let hp' := { st.heap with
          launchCalls := st.heap.launchCalls + 1
          lastLaunchedCls := dragNodeObjCls st.jvmHeap fn2 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.job 1) :: rest, heap := hp' })
      | "coroutineScope", "kotlinx/coroutines/CoroutineScopeKt",
          "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: _blk :: rest =>
        let hp' := { st.heap with coroutineScopeCalls := st.heap.coroutineScopeCalls + 1 }
        let retV := if st.heap.coroutineScopeSuspends then .ext .coroutineSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := retV :: rest, heap := hp' })
      | "isActive", "kotlinx/coroutines/CoroutineScopeKt",
          "(Lkotlinx/coroutines/CoroutineScope;)Z", _scope :: rest =>
        match st.heap.scopeActiveSteps with
        | 0 => .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
        | n + 1 =>
          let hp' := { st.heap with scopeActiveSteps := n }
          .inl (some { st with pc := st.pc + 1, stack := .bool true :: rest, heap := hp' })
      | "Channel$default", "kotlinx/coroutines/channels/ChannelKt",
          "(ILkotlinx/coroutines/channels/BufferOverflow;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Lkotlinx/coroutines/channels/Channel;",
          _sup :: _mask :: _onUndel :: _onOver :: _cap :: rest =>
        let hp' := { st.heap with channelCreatedCount := st.heap.channelCreatedCount + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.channel 1) :: rest, heap := hp' })
      | "box-impl", "kotlinx/coroutines/channels/ChannelResult",
          "(Ljava/lang/Object;)Lkotlinx/coroutines/channels/ChannelResult;", _v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.channelResult true) :: rest })
      | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match method, cls, desc, st.stack with
    | "booleanValue", "java/lang/Boolean", "()Z", .boxedBool b :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool b :: rest })
    | "unbox-impl", "androidx/compose/ui/geometry/Offset", "()J",
        .ext (.boxedOffset bits) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
    | "getPosition-F1C5BW0", "androidx/compose/ui/input/pointer/PointerInputChange", "()J",
        .ext (.pointerChange _ posBits) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 posBits :: rest })
    | "calculateVelocity-AH228Gc", "androidx/compose/ui/input/pointer/util/VelocityTracker", "(J)J",
        .i64 maxVel :: _vt :: rest =>
      let hp' := { st.heap with lastCalcMaxVel := maxVel }
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.calculatedVelocity :: rest, heap := hp' })
    | "resetTracking", "androidx/compose/ui/input/pointer/util/VelocityTracker", "()V",
        _vt :: rest =>
      let hp' := { st.heap with vtResetCalls := st.heap.vtResetCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "getZero-9UxMQ8M", "androidx/compose/ui/unit/Velocity$Companion", "()J",
        .ext .velocityCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
    | "newOffsetForDelta-MK-Hz9U$ComposeLife_ui_common",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "(J)J",
        .i64 delta :: .ext (.stateHandle _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (delta + st.heap.newOffsetDeltaAdd) :: rest })
    | "settle-sF-c-tU", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState",
        "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i64 vel :: .ext (.stateHandle _) :: rest =>
      let hp' := { st.heap with settleCalls := st.heap.settleCalls + 1, lastSettleVel := vel }
      let retV := if st.heap.settleSuspends then .ext .coroutineSuspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := retV :: rest, heap := hp' })
    | "getCoroutineScope", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode",
        "()Lkotlinx/coroutines/CoroutineScope;", _recv :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineScope 1) :: rest })
    | "getCoroutineScope", "com/alexvanyo/composelife/ui/util/DragGestureNode",
        "()Lkotlinx/coroutines/CoroutineScope;", _recv :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineScope 1) :: rest })
    | "delegate", "com/alexvanyo/composelife/ui/util/DragGestureNode",
        "(Landroidx/compose/ui/node/DelegatableNode;)Landroidx/compose/ui/node/DelegatableNode;",
        node :: _recv :: rest =>
      let hp' := { st.heap with delegateCalls := st.heap.delegateCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := node :: rest, heap := hp' })
    | "undelegate", "com/alexvanyo/composelife/ui/util/DragGestureNode",
        "(Landroidx/compose/ui/node/DelegatableNode;)V",
        _node :: _recv :: rest =>
      let hp' := { st.heap with undelegateCalls := st.heap.undelegateCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "onDragStarted-k-4lQ0M", "com/alexvanyo/composelife/ui/util/DragGestureNode", "(J)V",
        .i64 pt :: _recv :: rest =>
      let hp' := { st.heap with
        onDragStartedCalls := st.heap.onDragStartedCalls + 1
        lastOnDragStartedPos := pt }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "onDragStopped-TH1AsA0", "com/alexvanyo/composelife/ui/util/DragGestureNode", "(J)V",
        .i64 vel :: _recv :: rest =>
      let hp' := { st.heap with
        onDragStoppedCalls := st.heap.onDragStoppedCalls + 1
        lastOnDragStoppedVel := vel }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "drag", "com/alexvanyo/composelife/ui/util/DragGestureNode",
        "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _fn :: _recv :: rest =>
      let hp' := { st.heap with dragMethodCalls := st.heap.dragMethodCalls + 1 }
      let retV := if st.heap.dragMethodSuspends then .ext .coroutineSuspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := retV :: rest, heap := hp' })
    | "startDragImmediately", "com/alexvanyo/composelife/ui/util/DragGestureNode", "()Z",
        _recv :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.startDragImmResult :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match method, cls, desc, st.stack with
    | "emit", "androidx/compose/foundation/interaction/MutableInteractionSource",
        "(Landroidx/compose/foundation/interaction/Interaction;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: inter :: .ext (.interactionSource _) :: rest =>
      let hp' := { st.heap with
        emitCalls := st.heap.emitCalls + 1
        lastEmitCls := dragNodeObjCls st.jvmHeap inter }
      let retV := if st.heap.emitSuspends then .ext .coroutineSuspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := retV :: rest, heap := hp' })
    | "tryEmit", "androidx/compose/foundation/interaction/MutableInteractionSource",
        "(Landroidx/compose/foundation/interaction/Interaction;)Z",
        inter :: .ext (.interactionSource _) :: rest =>
      let hp' := { st.heap with
        tryEmitCalls := st.heap.tryEmitCalls + 1
        lastTryEmitCls := dragNodeObjCls st.jvmHeap inter }
      .inl (some { st with pc := st.pc + 1, stack := .bool true :: rest, heap := hp' })
    | "onCancelPointerInput",
        "androidx/compose/ui/input/pointer/SuspendingPointerInputModifierNode", "()V",
        .ext (.pointerInputNode _) :: rest =>
      let hp' := { st.heap with cancelPointerInputCalls := st.heap.cancelPointerInputCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "onPointerEvent-H0pRuoY",
        "androidx/compose/ui/input/pointer/SuspendingPointerInputModifierNode",
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Landroidx/compose/ui/input/pointer/PointerEventPass;J)V",
        .i64 bounds :: _pass :: _ev :: .ext (.pointerInputNode _) :: rest =>
      let hp' := { st.heap with
        pointerEventCalls := st.heap.pointerEventCalls + 1
        lastPointerEventBounds := bounds }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "resetPointerInputHandler",
        "androidx/compose/ui/input/pointer/SuspendingPointerInputModifierNode", "()V",
        .ext (.pointerInputNode _) :: rest =>
      let hp' := { st.heap with resetPointerInputCalls := st.heap.resetPointerInputCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "getMaximumFlingVelocity", "androidx/compose/ui/platform/ViewConfiguration", "()F",
        .ext .viewConfig :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 st.heap.maxFlingVelocity :: rest })
    | "invoke", "kotlin/jvm/functions/Function1",
        "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: .ext (.fn1 tag) :: rest =>
      if tag == "canDrag" then
        let hp' := { st.heap with canDragCalls := st.heap.canDragCalls + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .boxedBool st.heap.canDragResult :: rest, heap := hp' })
      else
        let (_, deltaBits) := dragNodeClassifyEvent st.jvmHeap arg
        let hp' := { st.heap with
          processDeltaCalls := st.heap.processDeltaCalls + 1
          lastProcessedDelta := deltaBits }
        .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "invoke", "kotlin/jvm/functions/Function2",
        "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        _cont :: _fn :: .ext (.fn2 _) :: rest =>
      let hp' := { st.heap with forEachDeltaCalls := st.heap.forEachDeltaCalls + 1 }
      let retV := if st.heap.forEachDeltaSuspends then .ext .coroutineSuspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := retV :: rest, heap := hp' })
    | "receive", "kotlinx/coroutines/channels/Channel",
        "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.channel _) :: rest =>
      let hp1 := { st.heap with channelReceiveCalls := st.heap.channelReceiveCalls + 1 }
      if st.heap.channelReceiveSuspends then
        .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest, heap := hp1 })
      else
        match st.heap.channelQueue with
        | ev :: tl =>
          .inl (some { st with pc := st.pc + 1, stack := ev :: rest,
                               heap := { hp1 with channelQueue := tl } })
        | [] =>
          .inl (some { st with pc := st.pc + 1, stack := .null :: rest, heap := hp1 })
    | "trySend-JP2dKIU", "kotlinx/coroutines/channels/Channel",
        "(Ljava/lang/Object;)Ljava/lang/Object;",
        ev :: .ext (.channel _) :: rest =>
      let (kind, bits) := dragNodeClassifyEvent st.jvmHeap ev
      let hp' := { st.heap with
        channelTrySendCalls := st.heap.channelTrySendCalls + 1
        lastChannelSentKind := kind
        lastChannelSentBits := bits }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | _, _, _, _ => .inr none

private def dragNodeCallVoid (hooks : Jvm.JvmHooks DragNodeExt DragNodeHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × DragNodeVal))
    (st : DragNodeState) (rest : List DragNodeVal) : Option DragNodeState ⊕ Option DragNodeVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (dragNodeInitState slots st.heap st.jvmHeap) with
  | some (_, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

private def dragNodeCallVal (hooks : Jvm.JvmHooks DragNodeExt DragNodeHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × DragNodeVal))
    (st : DragNodeState) (rest : List DragNodeVal) : Option DragNodeState ⊕ Option DragNodeVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (dragNodeInitState slots st.heap st.jvmHeap) with
  | some (res, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

/-- Level 1 hooks: dispatch leaf lifted programs from `DragEvent`, `AnchoredDraggable2DNode`,
and `DragGestureNode` (constructors, field accessors, `reverseIfNeeded`, `disposeInteractionSource`). -/
private def dragNodeHooks1 : Jvm.JvmHooks DragNodeExt DragNodeHeap :=
  { dragNodeHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      match method, cls, desc, st.stack with
      | "<init>", "com/alexvanyo/composelife/ui/util/DragEvent", "()V", recv :: rest =>
        dragNodeCallVoid dragNodeHooks0 10 DragEvent_init_prog [(0, recv)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/DragEvent",
          "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _m :: recv :: rest =>
        dragNodeCallVoid dragNodeHooks0 10 DragEvent_init_prog [(0, recv)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/DragEvent$DragCancelled", "()V", recv :: rest =>
        dragNodeCallVoid dragNodeHooks0 10 DragEvent_init_prog [(0, recv)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/DragEvent$DragDelta", "(J)V",
          v :: recv :: rest =>
        let h1 := match recv with
          | .heapRef addr => st.jvmHeap.writeField addr "delta" v
          | _ => st.jvmHeap
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
      | "<init>", "com/alexvanyo/composelife/ui/util/DragEvent$DragStarted", "(J)V",
          v :: recv :: rest =>
        let h1 := match recv with
          | .heapRef addr => st.jvmHeap.writeField addr "startPoint" v
          | _ => st.jvmHeap
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
      | "<init>", "com/alexvanyo/composelife/ui/util/DragEvent$DragStopped", "(J)V",
          v :: recv :: rest =>
        let h1 := match recv with
          | .heapRef addr => st.jvmHeap.writeField addr "velocity" v
          | _ => st.jvmHeap
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
      | "<init>", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$drag$2",
          "(Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode;Lkotlin/coroutines/Continuation;)V",
          cont :: node :: fn :: recv :: rest =>
        dragNodeCallVoid dragNodeHooks0 20 AnchoredDraggable2DNode_drag_2_init_prog
          [(0, recv), (1, fn), (2, node), (3, cont)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$onDragStopped$1",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode;JLkotlin/coroutines/Continuation;)V",
          cont :: vel :: node :: recv :: rest =>
        dragNodeCallVoid dragNodeHooks0 20 AnchoredDraggable2DNode_onDragStopped_1_init_prog
          [(0, recv), (1, node), (2, vel), (4, cont)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/DragGestureNode",
          "(Lkotlin/jvm/functions/Function1;ZLandroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/foundation/gestures/Orientation;)V",
          orient :: inter :: en :: canDrag :: recv :: rest =>
        dragNodeCallVoid dragNodeHooks0 25 DragGestureNode_init_prog
          [(0, recv), (1, canDrag), (2, en), (3, inter), (4, orient)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/DragGestureNode$initializePointerInputNode$1",
          "(Lcom/alexvanyo/composelife/ui/util/DragGestureNode;)V",
          node :: recv :: rest =>
        dragNodeCallVoid dragNodeHooks0 15 DragGestureNode_initializePointerInputNode_1_init_prog
          [(0, recv), (1, node)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/DragGestureNode$initializePointerInputNode$1$1",
          "(Lcom/alexvanyo/composelife/ui/util/DragGestureNode;Landroidx/compose/ui/input/pointer/PointerInputScope;Lkotlin/jvm/functions/Function3;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)V",
          cont :: onD :: shAw :: onC :: onE :: onS :: scope :: node :: recv :: rest =>
        dragNodeCallVoid dragNodeHooks0 35 DragGestureNode_initializePointerInputNode_1_1_init_prog
          [(0, recv), (1, node), (2, scope), (3, onS), (4, onE), (5, onC), (6, shAw), (7, onD), (8, cont)]
          st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragCancel$1",
          "(Lcom/alexvanyo/composelife/ui/util/DragGestureNode;Lkotlin/coroutines/Continuation;)V",
          cont :: node :: recv :: rest =>
        dragNodeCallVoid dragNodeHooks0 15 DragGestureNode_processDragCancel_1_init_prog
          [(0, recv), (1, node), (2, cont)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragStart$1",
          "(Lcom/alexvanyo/composelife/ui/util/DragGestureNode;Lkotlin/coroutines/Continuation;)V",
          cont :: node :: recv :: rest =>
        dragNodeCallVoid dragNodeHooks0 15 DragGestureNode_processDragStart_1_init_prog
          [(0, recv), (1, node), (2, cont)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragStop$1",
          "(Lcom/alexvanyo/composelife/ui/util/DragGestureNode;Lkotlin/coroutines/Continuation;)V",
          cont :: node :: recv :: rest =>
        dragNodeCallVoid dragNodeHooks0 15 DragGestureNode_processDragStop_1_init_prog
          [(0, recv), (1, node), (2, cont)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1",
          "(Lcom/alexvanyo/composelife/ui/util/DragGestureNode;Lkotlin/coroutines/Continuation;)V",
          cont :: node :: recv :: rest =>
        dragNodeCallVoid dragNodeHooks0 20 DragGestureNode_startListeningForEvents_1_init_prog
          [(0, recv), (1, node), (2, cont)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1$1",
          "(Lkotlin/jvm/internal/Ref$ObjectRef;Lcom/alexvanyo/composelife/ui/util/DragGestureNode;Lkotlin/coroutines/Continuation;)V",
          cont :: node :: evRef :: recv :: rest =>
        dragNodeCallVoid dragNodeHooks0 20 DragGestureNode_startListeningForEvents_1_1_init_prog
          [(0, recv), (1, evRef), (2, node), (3, cont)] st rest
      | "reverseIfNeeded-AH228Gc", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode",
          "(J)J", v :: recv :: rest =>
        dragNodeCallVal dragNodeHooks0 20 AnchoredDraggable2DNode_reverseIfNeeded_prog
          [(0, recv), (1, v)] st rest
      | "reverseIfNeeded-MK-Hz9U", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode",
          "(J)J", o :: recv :: rest =>
        dragNodeCallVal dragNodeHooks0 20 AnchoredDraggable2DNode_reverseIfNeeded_1_prog
          [(0, recv), (1, o)] st rest
      | _, _, _, _ => dragNodeHooks0.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match method, cls, desc, st.stack with
      | "access$getState$p", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode;)Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;",
          node :: rest =>
        dragNodeCallVal dragNodeHooks0 10 AnchoredDraggable2DNode_access_getState_p_prog
          [(0, node)] st rest
      | "access$getChannel$p", "com/alexvanyo/composelife/ui/util/DragGestureNode",
          "(Lcom/alexvanyo/composelife/ui/util/DragGestureNode;)Lkotlinx/coroutines/channels/Channel;",
          node :: rest =>
        dragNodeCallVal dragNodeHooks0 10 DragGestureNode_access_getChannel_p_prog
          [(0, node)] st rest
      | "access$setChannel$p", "com/alexvanyo/composelife/ui/util/DragGestureNode",
          "(Lcom/alexvanyo/composelife/ui/util/DragGestureNode;Lkotlinx/coroutines/channels/Channel;)V",
          ch :: node :: rest =>
        dragNodeCallVoid dragNodeHooks0 10 DragGestureNode_access_setChannel_p_prog
          [(0, node), (1, ch)] st rest
      | "access$getOrientationLock$p", "com/alexvanyo/composelife/ui/util/DragGestureNode",
          "(Lcom/alexvanyo/composelife/ui/util/DragGestureNode;)Landroidx/compose/foundation/gestures/Orientation;",
          node :: rest =>
        dragNodeCallVal dragNodeHooks0 10 DragGestureNode_access_getOrientationLock_p_prog
          [(0, node)] st rest
      | "access$isListeningForEvents$p", "com/alexvanyo/composelife/ui/util/DragGestureNode",
          "(Lcom/alexvanyo/composelife/ui/util/DragGestureNode;)Z",
          node :: rest =>
        dragNodeCallVal dragNodeHooks0 10 DragGestureNode_access_isListeningForEvents_p_prog
          [(0, node)] st rest
      | _, _, _, _ => dragNodeHooks0.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match method, cls, desc, st.stack with
      | "getDelta-F1C5BW0", "com/alexvanyo/composelife/ui/util/DragEvent$DragDelta", "()J",
          recv :: rest =>
        dragNodeCallVal dragNodeHooks0 10 DragEvent_DragDelta_getDelta_prog [(0, recv)] st rest
      | "getStartPoint-F1C5BW0", "com/alexvanyo/composelife/ui/util/DragEvent$DragStarted", "()J",
          recv :: rest =>
        dragNodeCallVal dragNodeHooks0 10 DragEvent_DragStarted_getStartPoint_prog [(0, recv)] st rest
      | "getVelocity-9UxMQ8M", "com/alexvanyo/composelife/ui/util/DragEvent$DragStopped", "()J",
          recv :: rest =>
        dragNodeCallVal dragNodeHooks0 10 DragEvent_DragStopped_getVelocity_prog [(0, recv)] st rest
      | "getCanDrag", "com/alexvanyo/composelife/ui/util/DragGestureNode",
          "()Lkotlin/jvm/functions/Function1;", recv :: rest =>
        dragNodeCallVal dragNodeHooks0 10 DragGestureNode_getCanDrag_prog [(0, recv)] st rest
      | "getCanDrag", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode",
          "()Lkotlin/jvm/functions/Function1;", recv :: rest =>
        dragNodeCallVal dragNodeHooks0 10 DragGestureNode_getCanDrag_prog [(0, recv)] st rest
      | "disposeInteractionSource", "com/alexvanyo/composelife/ui/util/DragGestureNode", "()V",
          recv :: rest =>
        dragNodeCallVoid dragNodeHooks0 35 DragGestureNode_disposeInteractionSource_prog
          [(0, recv)] st rest
      | _, _, _, _ => dragNodeHooks0.stepInvokeVirtual st cls method desc }

/-- Level 2 hooks: dispatch mid-level lifted methods that invoke Level 1 helpers. -/
private def dragNodeHooks2 : Jvm.JvmHooks DragNodeExt DragNodeHeap :=
  { dragNodeHooks1 with
    stepInvokeSpecial := fun st cls method desc =>
      match method, cls, desc, st.stack with
      | "<init>", "com/alexvanyo/composelife/ui/util/DragEvent$DragDelta",
          "(JLkotlin/jvm/internal/DefaultConstructorMarker;)V", _m :: v :: recv :: rest =>
        dragNodeCallVoid dragNodeHooks1 15 DragEvent_DragDelta_init_1_prog
          [(0, recv), (1, v)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/DragEvent$DragStarted",
          "(JLkotlin/jvm/internal/DefaultConstructorMarker;)V", _m :: v :: recv :: rest =>
        dragNodeCallVoid dragNodeHooks1 15 DragEvent_DragStarted_init_1_prog
          [(0, recv), (1, v)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/DragEvent$DragStopped",
          "(JLkotlin/jvm/internal/DefaultConstructorMarker;)V", _m :: v :: recv :: rest =>
        dragNodeCallVoid dragNodeHooks1 15 DragEvent_DragStopped_init_1_prog
          [(0, recv), (1, v)] st rest
      | "startListeningForEvents", "com/alexvanyo/composelife/ui/util/DragGestureNode", "()V",
          recv :: rest =>
        dragNodeCallVoid dragNodeHooks1 25 DragGestureNode_startListeningForEvents_prog
          [(0, recv)] st rest
      | "initializePointerInputNode", "com/alexvanyo/composelife/ui/util/DragGestureNode",
          "()Landroidx/compose/ui/input/pointer/SuspendingPointerInputModifierNode;",
          recv :: rest =>
        dragNodeCallVal dragNodeHooks1 20 DragGestureNode_initializePointerInputNode_prog
          [(0, recv)] st rest
      | "processDragStart", "com/alexvanyo/composelife/ui/util/DragGestureNode",
          "(Lcom/alexvanyo/composelife/ui/util/DragEvent$DragStarted;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: ev :: recv :: rest =>
        dragNodeCallVal dragNodeHooks1 150 DragGestureNode_processDragStart_prog
          [(0, recv), (1, ev), (2, cont)] st rest
      | "processDragStop", "com/alexvanyo/composelife/ui/util/DragGestureNode",
          "(Lcom/alexvanyo/composelife/ui/util/DragEvent$DragStopped;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: ev :: recv :: rest =>
        dragNodeCallVal dragNodeHooks1 110 DragGestureNode_processDragStop_prog
          [(0, recv), (1, ev), (2, cont)] st rest
      | "processDragCancel", "com/alexvanyo/composelife/ui/util/DragGestureNode",
          "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: recv :: rest =>
        dragNodeCallVal dragNodeHooks1 110 DragGestureNode_processDragCancel_prog
          [(0, recv), (1, cont)] st rest
      | _, _, _, _ => dragNodeHooks1.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match method, cls, desc, st.stack with
      | "access$reverseIfNeeded-MK-Hz9U", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode;J)J",
          o :: node :: rest =>
        dragNodeCallVal dragNodeHooks1 15 AnchoredDraggable2DNode_access_reverseIfNeeded_prog
          [(0, node), (1, o)] st rest
      | "access$reverseIfNeeded-AH228Gc", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode;J)J",
          v :: node :: rest =>
        dragNodeCallVal dragNodeHooks1 15 AnchoredDraggable2DNode_access_reverseIfNeeded_1_prog
          [(0, node), (1, v)] st rest
      | _, _, _, _ => dragNodeHooks1.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match method, cls, desc, st.stack with
      | "update", "com/alexvanyo/composelife/ui/util/DragGestureNode",
          "(Lkotlin/jvm/functions/Function1;ZLandroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/foundation/gestures/Orientation;Z)V",
          rst :: orient :: inter :: en :: canDrag :: recv :: rest =>
        dragNodeCallVoid dragNodeHooks1 80 DragGestureNode_update_prog
          [(0, recv), (1, canDrag), (2, en), (3, inter), (4, orient), (5, rst)] st rest
      | "update", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode",
          "(Lkotlin/jvm/functions/Function1;ZLandroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/foundation/gestures/Orientation;Z)V",
          rst :: orient :: inter :: en :: canDrag :: recv :: rest =>
        dragNodeCallVoid dragNodeHooks1 80 DragGestureNode_update_prog
          [(0, recv), (1, canDrag), (2, en), (3, inter), (4, orient), (5, rst)] st rest
      | "invokeSuspend", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$drag$2",
          "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: recv :: rest =>
        dragNodeCallVal dragNodeHooks1 50 AnchoredDraggable2DNode_drag_2_invokeSuspend_prog
          [(0, recv), (1, arg)] st rest
      | "create", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$onDragStopped$1",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          cont :: valV :: recv :: rest =>
        dragNodeCallVal dragNodeHooks1 25 AnchoredDraggable2DNode_onDragStopped_1_create_prog
          [(0, recv), (1, valV), (2, cont)] st rest
      | "create", "com/alexvanyo/composelife/ui/util/DragGestureNode$initializePointerInputNode$1$1",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          cont :: valV :: recv :: rest =>
        dragNodeCallVal dragNodeHooks1 35 DragGestureNode_initializePointerInputNode_1_1_create_prog
          [(0, recv), (1, valV), (2, cont)] st rest
      | "invokeSuspend",
          "com/alexvanyo/composelife/ui/util/DragGestureNode$initializePointerInputNode$1$1",
          "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: recv :: rest =>
        dragNodeCallVal dragNodeHooks1 80
          DragGestureNode_initializePointerInputNode_1_1_invokeSuspend_prog
          [(0, recv), (1, arg)] st rest
      | "create", "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          cont :: valV :: recv :: rest =>
        dragNodeCallVal dragNodeHooks1 25 DragGestureNode_startListeningForEvents_1_create_prog
          [(0, recv), (1, valV), (2, cont)] st rest
      | "create", "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1$1",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          cont :: valV :: recv :: rest =>
        dragNodeCallVal dragNodeHooks1 25 DragGestureNode_startListeningForEvents_1_1_create_prog
          [(0, recv), (1, valV), (2, cont)] st rest
      | "invokeSuspend",
          "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1$1",
          "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: recv :: rest =>
        dragNodeCallVal dragNodeHooks1 120
          DragGestureNode_startListeningForEvents_1_1_invokeSuspend_prog
          [(0, recv), (1, arg)] st rest
      | _, _, _, _ => dragNodeHooks1.stepInvokeVirtual st cls method desc }

/-- Level 3 hooks: dispatch bridge `invoke`, `$onDragStopped$1.invokeSuspend`, and `access$*` bridges. -/
private def dragNodeHooks3 : Jvm.JvmHooks DragNodeExt DragNodeHeap :=
  { dragNodeHooks2 with
    stepInvokeStatic := fun st cls method desc =>
      match method, cls, desc, st.stack with
      | "access$startListeningForEvents", "com/alexvanyo/composelife/ui/util/DragGestureNode",
          "(Lcom/alexvanyo/composelife/ui/util/DragGestureNode;)V", node :: rest =>
        dragNodeCallVoid dragNodeHooks2 15 DragGestureNode_access_startListeningForEvents_prog
          [(0, node)] st rest
      | "access$processDragStart", "com/alexvanyo/composelife/ui/util/DragGestureNode",
          "(Lcom/alexvanyo/composelife/ui/util/DragGestureNode;Lcom/alexvanyo/composelife/ui/util/DragEvent$DragStarted;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: ev :: node :: rest =>
        dragNodeCallVal dragNodeHooks2 20 DragGestureNode_access_processDragStart_prog
          [(0, node), (1, ev), (2, cont)] st rest
      | "access$processDragStop", "com/alexvanyo/composelife/ui/util/DragGestureNode",
          "(Lcom/alexvanyo/composelife/ui/util/DragGestureNode;Lcom/alexvanyo/composelife/ui/util/DragEvent$DragStopped;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: ev :: node :: rest =>
        dragNodeCallVal dragNodeHooks2 20 DragGestureNode_access_processDragStop_prog
          [(0, node), (1, ev), (2, cont)] st rest
      | "access$processDragCancel", "com/alexvanyo/composelife/ui/util/DragGestureNode",
          "(Lcom/alexvanyo/composelife/ui/util/DragGestureNode;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: node :: rest =>
        dragNodeCallVal dragNodeHooks2 20 DragGestureNode_access_processDragCancel_prog
          [(0, node), (1, cont)] st rest
      | _, _, _, _ => dragNodeHooks2.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match method, cls, desc, st.stack with
      | "invoke", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$drag$2",
          "(Lcom/alexvanyo/composelife/ui/util/AnchoredDrag2DScope;Lcom/alexvanyo/composelife/ui/util/DraggableAnchors2D;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: anc :: scope :: recv :: rest =>
        dragNodeCallVal dragNodeHooks2 35 AnchoredDraggable2DNode_drag_2_invoke_prog
          [(0, recv), (1, scope), (2, anc), (3, cont)] st rest
      | "invokeSuspend", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$onDragStopped$1",
          "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: recv :: rest =>
        dragNodeCallVal dragNodeHooks2 50 AnchoredDraggable2DNode_onDragStopped_1_invokeSuspend_prog
          [(0, recv), (1, arg)] st rest
      | "invoke", "com/alexvanyo/composelife/ui/util/DragGestureNode$initializePointerInputNode$1$1",
          "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: scope :: recv :: rest =>
        dragNodeCallVal dragNodeHooks2 35 DragGestureNode_initializePointerInputNode_1_1_invoke_prog
          [(0, recv), (1, scope), (2, cont)] st rest
      | "invoke", "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1$1",
          "(Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: fn1 :: recv :: rest =>
        dragNodeCallVal dragNodeHooks2 35 DragGestureNode_startListeningForEvents_1_1_invoke_prog
          [(0, recv), (1, fn1), (2, cont)] st rest
      | _, _, _, _ => dragNodeHooks2.stepInvokeVirtual st cls method desc }

/-- Level 4 hooks: dispatch `$onDragStopped$1.invoke` and `$startListeningForEvents$1.invokeSuspend`. -/
private def dragNodeHooks4 : Jvm.JvmHooks DragNodeExt DragNodeHeap :=
  { dragNodeHooks3 with
    stepInvokeVirtual := fun st cls method desc =>
      match method, cls, desc, st.stack with
      | "invoke", "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$onDragStopped$1",
          "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: scope :: recv :: rest =>
        dragNodeCallVal dragNodeHooks3 30 AnchoredDraggable2DNode_onDragStopped_1_invoke_prog
          [(0, recv), (1, scope), (2, cont)] st rest
      | "invokeSuspend",
          "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1",
          "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: recv :: rest =>
        dragNodeCallVal dragNodeHooks3 200
          DragGestureNode_startListeningForEvents_1_invokeSuspend_prog
          [(0, recv), (1, arg)] st rest
      | _, _, _, _ => dragNodeHooks3.stepInvokeVirtual st cls method desc }

/-- Level 5 hooks: dispatch `$startListeningForEvents$1.invoke` for its `Function2` synthetic bridge. -/
private def dragNodeHooks5 : Jvm.JvmHooks DragNodeExt DragNodeHeap :=
  { dragNodeHooks4 with
    stepInvokeVirtual := fun st cls method desc =>
      match method, cls, desc, st.stack with
      | "invoke", "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1",
          "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: scope :: recv :: rest =>
        dragNodeCallVal dragNodeHooks4 30 DragGestureNode_startListeningForEvents_1_invoke_prog
          [(0, recv), (1, scope), (2, cont)] st rest
      | _, _, _, _ => dragNodeHooks4.stepInvokeVirtual st cls method desc }

/-! ### Heap Fixture Builders -/

/-- JVM integer representation of a boolean `"Z"` field (`1` for `true`, `0` for `false`). -/
private def dragNodeBoolI32 (b : Bool) : DragNodeVal :=
  .i32 (if b then 1 else 0)

/-- Builds a `JvmHeap` with an `AnchoredDraggable2DNode` instance at `heapRef 0`. -/
private def dragNodeMkAnchoredHeap
    (stateId : UInt32 := 1)
    (enabled : Bool := true)
    (interVal : DragNodeVal := .null)
    (startImm : Bool := false)
    (revDir : Bool := false)
    (canDragTag : String := "AlwaysDrag")
    (pointerNodeVal : DragNodeVal := .null)
    (dragInterVal : DragNodeVal := .null) : Jvm.JvmHeap DragNodeExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode"
        [("state", .ext (.stateHandle stateId)),
         ("startDragImmediately", dragNodeBoolI32 startImm),
         ("reverseDirection", dragNodeBoolI32 revDir),
         ("canDrag", .ext (.fn1 canDragTag)),
         ("enabled", dragNodeBoolI32 enabled),
         ("interactionSource", interVal),
         ("orientationLock", .null),
         ("pointerInputNode", pointerNodeVal),
         ("dragInteraction", dragInterVal),
         ("channel", .null),
         ("isListeningForEvents", dragNodeBoolI32 false)]
    ] }

/-- Builds a `JvmHeap` with a `DragGestureNode` instance at `heapRef 0`. -/
private def dragNodeMkGestureHeap
    (canDragTag : String := "canDrag")
    (enabled : Bool := true)
    (interVal : DragNodeVal := .null)
    (orientVal : DragNodeVal := .null)
    (pointerNodeVal : DragNodeVal := .null)
    (dragInterVal : DragNodeVal := .null)
    (channelVal : DragNodeVal := .null)
    (listening : Bool := false)
    (extraObjs : Array (Jvm.HeapObj DragNodeExt) := #[]) : Jvm.JvmHeap DragNodeExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/ui/util/DragGestureNode"
        [("canDrag", .ext (.fn1 canDragTag)),
         ("enabled", dragNodeBoolI32 enabled),
         ("interactionSource", interVal),
         ("orientationLock", orientVal),
         ("pointerInputNode", pointerNodeVal),
         ("dragInteraction", dragInterVal),
         ("channel", channelVal),
         ("isListeningForEvents", dragNodeBoolI32 listening)]
    ] ++ extraObjs }

/-! ### Section 1: `DragEvent` and Subclasses (20 programs) -/

/-- `DragEvent.<init>()`, `DragEvent.<init>(DefaultConstructorMarker)`, and `DragEvent.<clinit>`
(`$stable = 8`). -/
theorem dragEvent_init_and_clinit_equiv (hp : DragNodeHeap) :
    let jh0 : Jvm.JvmHeap DragNodeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/DragEvent" []] }
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragEvent_init_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 10 DragEvent_init_1_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragEvent_clinit_prog
        (dragNodeInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/DragEvent" "$stable" =
        some (.i32 8)) := by
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove⟩

/-- `DragEvent$DragCancelled` (`<init>`, `toString`, `hashCode`, `equals` across all 3 identity/type
branches, and `<clinit>` storing `INSTANCE`). -/
theorem dragEvent_dragCancelled_equiv (hp : DragNodeHeap) :
    let jhEq : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/DragEvent$DragCancelled" [],
          .instance "com/alexvanyo/composelife/ui/util/DragEvent$DragCancelled" [],
          .instance "com/alexvanyo/composelife/ui/util/DragEvent$DragDelta" [("delta", .i64 0)]
        ] }
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 15 DragEvent_DragCancelled_init_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jhEq) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragEvent_DragCancelled_toString_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jhEq) = some (.str "DragCancelled", endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragEvent_DragCancelled_hashCode_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jhEq) = some (.i32 148062435, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 20 DragEvent_DragCancelled_equals_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .heapRef 0)] hp jhEq) = some (.i32 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 20 DragEvent_DragCancelled_equals_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .heapRef 1)] hp jhEq) = some (.i32 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 20 DragEvent_DragCancelled_equals_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .heapRef 2)] hp jhEq) = some (.i32 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 20 DragEvent_DragCancelled_equals_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .null)] hp jhEq) = some (.i32 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 20 DragEvent_DragCancelled_clinit_prog
        (dragNodeInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/DragEvent$DragCancelled" "INSTANCE" =
        some (.heapRef 0)) := by
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove,
          by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove⟩

/-- `DragEvent$DragDelta` (`<init>(J)`, `getDelta-F1C5BW0`, synthetic `<init>(J, DefaultConstructorMarker)`,
and `<clinit>`). -/
theorem dragEvent_dragDelta_equiv (delta : UInt64) (hp : DragNodeHeap) :
    let jh0 : Jvm.JvmHeap DragNodeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/DragEvent$DragDelta" []] }
    let jh1 : Jvm.JvmHeap DragNodeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/DragEvent$DragDelta"
          [("delta", .i64 delta)]] }
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 15 DragEvent_DragDelta_init_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .i64 delta)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "delta" = some (.i64 delta)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragEvent_DragDelta_getDelta_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh1) = some (.i64 delta, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 15 DragEvent_DragDelta_init_1_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .i64 delta), (3, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "delta" = some (.i64 delta)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 5 DragEvent_DragDelta_clinit_prog
        (dragNodeInitState [] hp {}) = some (.unit, endSt)) := by
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove⟩

/-- `DragEvent$DragStarted` (`<init>(J)`, `getStartPoint-F1C5BW0`, synthetic
`<init>(J, DefaultConstructorMarker)`, and `<clinit>`). -/
theorem dragEvent_dragStarted_equiv (startPoint : UInt64) (hp : DragNodeHeap) :
    let jh0 : Jvm.JvmHeap DragNodeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/DragEvent$DragStarted" []] }
    let jh1 : Jvm.JvmHeap DragNodeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/DragEvent$DragStarted"
          [("startPoint", .i64 startPoint)]] }
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 15 DragEvent_DragStarted_init_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .i64 startPoint)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "startPoint" = some (.i64 startPoint)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragEvent_DragStarted_getStartPoint_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh1) = some (.i64 startPoint, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 15 DragEvent_DragStarted_init_1_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .i64 startPoint), (3, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "startPoint" = some (.i64 startPoint)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 5 DragEvent_DragStarted_clinit_prog
        (dragNodeInitState [] hp {}) = some (.unit, endSt)) := by
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove⟩

/-- `DragEvent$DragStopped` (`<init>(J)`, `getVelocity-9UxMQ8M`, synthetic
`<init>(J, DefaultConstructorMarker)`, and `<clinit>`). -/
theorem dragEvent_dragStopped_equiv (velocity : UInt64) (hp : DragNodeHeap) :
    let jh0 : Jvm.JvmHeap DragNodeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/DragEvent$DragStopped" []] }
    let jh1 : Jvm.JvmHeap DragNodeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/DragEvent$DragStopped"
          [("velocity", .i64 velocity)]] }
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 15 DragEvent_DragStopped_init_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .i64 velocity)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "velocity" = some (.i64 velocity)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragEvent_DragStopped_getVelocity_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh1) = some (.i64 velocity, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 15 DragEvent_DragStopped_init_1_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .i64 velocity), (3, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "velocity" = some (.i64 velocity)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 5 DragEvent_DragStopped_clinit_prog
        (dragNodeInitState [] hp {}) = some (.unit, endSt)) := by
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove⟩

/-! ### Section 2: `AnchoredDraggable2DNode` (11 programs) -/

/-- `AnchoredDraggable2DNode.<init>` initializes `DragGestureNode` superclass fields with
`AlwaysDrag` and `orientationLock = null` plus `state`, `startDragImmediately`, `reverseDirection`;
`startDragImmediately`, `access$getState$p`, and `onDragStarted` match exact field/no-op specs. -/
theorem anchoredDraggable2DNode_init_and_accessors_equiv
    (stateId interId : UInt32) (enabled startImm revDir : Bool) (startPt : UInt64)
    (hp : DragNodeHeap) :
    let jhEmpty : Jvm.JvmHeap DragNodeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode" []] }
    let jhNode := dragNodeMkAnchoredHeap stateId enabled (.ext (.interactionSource interId)) startImm revDir
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 30 AnchoredDraggable2DNode_init_prog
        (dragNodeInitState
          [(0, .heapRef 0), (1, .ext (.stateHandle stateId)), (2, .bool enabled),
           (3, .ext (.interactionSource interId)), (4, .bool startImm), (5, .bool revDir)]
          hp jhEmpty) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "state" = some (.ext (.stateHandle stateId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "canDrag" = some (.ext (.fn1 "AlwaysDrag")) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "enabled" = some (dragNodeBoolI32 enabled) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "startDragImmediately" = some (dragNodeBoolI32 startImm) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "reverseDirection" = some (dragNodeBoolI32 revDir)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 AnchoredDraggable2DNode_startDragImmediately_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jhNode) = some (dragNodeBoolI32 startImm, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 AnchoredDraggable2DNode_access_getState_p_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jhNode) =
        some (.ext (.stateHandle stateId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 5 AnchoredDraggable2DNode_onDragStarted_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .i64 startPt)] hp jhNode) = some (.unit, endSt)) := by
  refine ⟨?_, by jvm_prove, by jvm_prove, by jvm_prove⟩
  cases enabled <;> cases startImm <;> cases revDir <;> jvm_prove

/-- `AnchoredDraggable2DNode.reverseIfNeeded` (both `Velocity` and `Offset` overloads and their
synthetic `access$reverseIfNeeded-*` bridges) scales by `-1.0f` iff `reverseDirection = true` and
by `+1.0f` otherwise. -/
theorem anchoredDraggable2DNode_reverseIfNeeded_equiv
    (bits : UInt64) (revDir : Bool) (hp : DragNodeHeap) :
    let jh := dragNodeMkAnchoredHeap (revDir := revDir)
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 20 AnchoredDraggable2DNode_reverseIfNeeded_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .i64 bits)] hp jh) =
        some (.i64 (dragNodeReversePair revDir bits), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 20 AnchoredDraggable2DNode_reverseIfNeeded_1_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .i64 bits)] hp jh) =
        some (.i64 (dragNodeReversePair revDir bits), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 20 AnchoredDraggable2DNode_access_reverseIfNeeded_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .i64 bits)] hp jh) =
        some (.i64 (dragNodeReversePair revDir bits), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 20 AnchoredDraggable2DNode_access_reverseIfNeeded_1_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .i64 bits)] hp jh) =
        some (.i64 (dragNodeReversePair revDir bits), endSt)) := by
  cases revDir <;> refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove⟩

/-- `AnchoredDraggable2DNode.drag` allocates `$drag$2` and invokes `state.anchoredDrag$default`
(returning `COROUTINE_SUSPENDED` iff suspended, else `Unit`); `onDragStopped` launches
`$onDragStopped$1` on `coroutineScope`. -/
theorem anchoredDraggable2DNode_drag_and_onDragStopped_equiv
    (vel : UInt64) (suspends : Bool) (hp : DragNodeHeap) :
    let jh := dragNodeMkAnchoredHeap
    let hp' := { hp with anchoredDragSuspends := suspends }
    let expRet : DragNodeVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 55 AnchoredDraggable2DNode_drag_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.fn2 "forEach")), (2, .ext (.continuation 1))]
          hp' jh) = some (expRet, endSt) ∧
      endSt.heap.anchoredDragCalls = hp.anchoredDragCalls + 1 ∧
      endSt.jvmHeap.readField? (.heapRef 1) "this$0" = some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 30 AnchoredDraggable2DNode_onDragStopped_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .i64 vel)] hp jh) = some (.unit, endSt) ∧
      endSt.heap.launchCalls = hp.launchCalls + 1 ∧
      endSt.heap.lastLaunchedCls =
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$onDragStopped$1" ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$velocity" = some (.i64 vel)) := by
  refine ⟨?_, by jvm_prove⟩
  cases suspends <;> jvm_prove

/-- `AnchoredDraggable2DNode.update` updates `state`, `reverseDirection`, `startDragImmediately`,
and calls `DragGestureNode.update` with `resetPointerInputHandling = (stateChanged || revChanged)`. -/
theorem anchoredDraggable2DNode_update_equiv
    (stateChanged revChanged newStartImm : Bool) (hp : DragNodeHeap) :
    let newStateId : UInt32 := if stateChanged then 2 else 1
    let jh := dragNodeMkAnchoredHeap
      (stateId := 1) (enabled := true) (interVal := .null) (startImm := false)
      (revDir := false) (pointerNodeVal := .ext (.pointerInputNode 1))
    let expResetCalls : Nat := hp.resetPointerInputCalls + (if stateChanged || revChanged then 1 else 0)
    ∃ endSt,
      Jvm.runJvmRes dragNodeHooks2 60 AnchoredDraggable2DNode_update_prog
        (dragNodeInitState
          [(0, .heapRef 0), (1, .ext (.stateHandle newStateId)), (2, .bool true),
           (3, .null), (4, .bool newStartImm), (5, .bool revChanged)]
          hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "state" = some (.ext (.stateHandle newStateId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "reverseDirection" = some (dragNodeBoolI32 revChanged) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "startDragImmediately" = some (dragNodeBoolI32 newStartImm) ∧
      endSt.heap.resetPointerInputCalls = expResetCalls := by
  cases stateChanged <;> cases revChanged <;> cases newStartImm <;> jvm_prove

/-! ### Section 3: `AnchoredDraggable2DNode$drag$2` & `$onDragStopped$1` (10 programs) -/

/-- `AnchoredDraggable2DNode$drag$2.<init>` stores `$forEachDelta`, `this$0`, and initializes
`SuspendLambda(3, cont)`; `invokeSuspend$lambda$0` computes
`state.newOffsetForDelta(reverseIfNeeded(dragDelta.delta))` and calls `dragScope.dragTo$default`. -/
theorem anchoredDraggable2DNode_drag_2_init_and_lambda_equiv
    (delta : UInt64) (revDir : Bool) (hp : DragNodeHeap) :
    let jhInit : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$drag$2" []
        ] }
    let jhLam : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode"
            [("state", .ext (.stateHandle 1)), ("reverseDirection", .bool revDir)],
          .instance "com/alexvanyo/composelife/ui/util/DragEvent$DragDelta"
            [("delta", .i64 delta)]
        ] }
    let expOff : UInt64 := dragNodeReversePair revDir delta + hp.newOffsetDeltaAdd
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 20 AnchoredDraggable2DNode_drag_2_init_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.fn2 "fe")), (2, .heapRef 9),
                            (3, .ext (.continuation 1))] hp jhInit) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$forEachDelta" = some (.ext (.fn2 "fe")) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 9) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks2 35 AnchoredDraggable2DNode_drag_2_invokeSuspend_lambda_0_prog
        (dragNodeInitState [(0, .ext (.dragScope 1)), (1, .heapRef 0), (2, .heapRef 1)]
          hp jhLam) = some (.ext .unitObj, endSt) ∧
      endSt.heap.dragToCalls = hp.dragToCalls + 1 ∧
      endSt.heap.lastDragToOffset = expOff ∧
      endSt.heap.lastDragToVel = 0) := by
  refine ⟨by jvm_prove, ?_⟩
  cases revDir <;> jvm_prove

/-- `AnchoredDraggable2DNode$drag$2.{invokeSuspend, invoke, invoke_1}`: label 0 invokes
`$forEachDelta` (suspending or completing), label 1 completes with `Unit`, invalid label throws
`IllegalStateException`, and `invoke`/`invoke_1` clone and execute `invokeSuspend`. -/
theorem anchoredDraggable2DNode_drag_2_invokeSuspend_and_bridges_equiv
    (suspends : Bool) (hp : DragNodeHeap) :
    let hp' := { hp with forEachDeltaSuspends := suspends }
    let expRet : DragNodeVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    let jh0 : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$drag$2"
            [("label", .i32 0), ("L$0", .ext (.dragScope 1)),
             ("$forEachDelta", .ext (.fn2 "fe")), ("this$0", .heapRef 1)],
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode"
            [("state", .ext (.stateHandle 1)), ("reverseDirection", .bool false)]
        ] }
    let jh1 : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$drag$2"
            [("label", .i32 1), ("L$0", .null),
             ("$forEachDelta", .ext (.fn2 "fe")), ("this$0", .heapRef 1)]
        ] }
    let jhBad : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$drag$2"
            [("label", .i32 2), ("L$0", .null)]
        ] }
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 50 AnchoredDraggable2DNode_drag_2_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp' jh0) = some (expRet, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$0" = some .null ∧
      endSt.heap.forEachDeltaCalls = hp.forEachDeltaCalls + 1) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 30 AnchoredDraggable2DNode_drag_2_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jh1) =
        some (.ext .unitObj, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers dragNodeHooks1 [] (fun _ _ => none) 30
        AnchoredDraggable2DNode_drag_2_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jhBad) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine")) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks2 40 AnchoredDraggable2DNode_drag_2_invoke_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.dragScope 1)),
                            (2, .ext (.anchors 1)), (3, .ext (.continuation 1))] hp' jh0) =
        some (expRet, endSt) ∧
      endSt.heap.forEachDeltaCalls = hp.forEachDeltaCalls + 1) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks3 30 AnchoredDraggable2DNode_drag_2_invoke_1_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.dragScope 1)),
                            (2, .ext (.anchors 1)), (3, .ext (.continuation 1))] hp' jh0) =
        some (expRet, endSt) ∧
      endSt.heap.forEachDeltaCalls = hp.forEachDeltaCalls + 1) := by
  refine ⟨?_, by jvm_prove, by jvm_prove, ?_, ?_⟩
  · cases suspends <;> jvm_prove
  · cases suspends <;> jvm_prove
  · cases suspends <;> jvm_prove

/-- `AnchoredDraggable2DNode$onDragStopped$1.{<init>, create, invokeSuspend, invoke, invoke_1}`:
reverses velocity iff `reverseDirection`, settles `state`, suspends/completes at label 0/1,
throws `IllegalStateException` on invalid label, and wires `create`/`invoke`/`invoke_1`. -/
theorem anchoredDraggable2DNode_onDragStopped_1_equiv
    (vel : UInt64) (revDir suspends : Bool) (hp : DragNodeHeap) :
    let hp' := { hp with settleSuspends := suspends }
    let expRet : DragNodeVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    let expVel : UInt64 := dragNodeReversePair revDir vel
    let jhInit : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$onDragStopped$1" []
        ] }
    let jh0 : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$onDragStopped$1"
            [("label", .i32 0), ("this$0", .heapRef 1), ("$velocity", .i64 vel)],
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode"
            [("state", .ext (.stateHandle 1)), ("reverseDirection", .bool revDir)]
        ] }
    let jh1 : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$onDragStopped$1"
            [("label", .i32 1), ("this$0", .heapRef 1), ("$velocity", .i64 vel)]
        ] }
    let jhBad : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$onDragStopped$1"
            [("label", .i32 2)]
        ] }
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 20 AnchoredDraggable2DNode_onDragStopped_1_init_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .heapRef 5), (2, .i64 vel),
                            (4, .ext (.continuation 1))] hp jhInit) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$velocity" = some (.i64 vel) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 25 AnchoredDraggable2DNode_onDragStopped_1_create_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.coroutineScope 1)),
                            (2, .ext (.continuation 2))] hp jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$velocity" = some (.i64 vel) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "this$0" = some (.heapRef 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks2 50 AnchoredDraggable2DNode_onDragStopped_1_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp' jh0) = some (expRet, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.settleCalls = hp.settleCalls + 1 ∧
      endSt.heap.lastSettleVel = expVel) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks2 25 AnchoredDraggable2DNode_onDragStopped_1_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jh1) =
        some (.ext .unitObj, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers dragNodeHooks2 [] (fun _ _ => none) 25
        AnchoredDraggable2DNode_onDragStopped_1_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jhBad) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine")) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks3 30 AnchoredDraggable2DNode_onDragStopped_1_invoke_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.coroutineScope 1)),
                            (2, .ext (.continuation 2))] hp' jh0) = some (expRet, endSt) ∧
      endSt.heap.settleCalls = hp.settleCalls + 1 ∧
      endSt.heap.lastSettleVel = expVel) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks4 30 AnchoredDraggable2DNode_onDragStopped_1_invoke_1_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.coroutineScope 1)),
                            (2, .ext (.continuation 2))] hp' jh0) = some (expRet, endSt) ∧
      endSt.heap.settleCalls = hp.settleCalls + 1 ∧
      endSt.heap.lastSettleVel = expVel) := by
  refine ⟨by jvm_prove, by jvm_prove, ?_, by jvm_prove, by jvm_prove, ?_, ?_⟩
  · cases revDir <;> cases suspends <;> jvm_prove
  · cases revDir <;> cases suspends <;> jvm_prove
  · cases revDir <;> cases suspends <;> jvm_prove

/-! ### Section 4: `DragGestureNode` Core, Lifecycle, Updates, ProcessDrag*, and Accessors (29 programs) -/

/-- `DragGestureNode.{<init>, getCanDrag, getEnabled, getInteractionSource, <clinit>}`. -/
theorem dragGestureNode_init_getters_and_clinit_equiv
    (interId : UInt32) (enabled isVert : Bool) (hp : DragNodeHeap) :
    let jhEmpty : Jvm.JvmHeap DragNodeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/DragGestureNode" []] }
    let jhNode := dragNodeMkGestureHeap "canDrag" enabled (.ext (.interactionSource interId))
      (.ext (.orientation isVert))
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 25 DragGestureNode_init_prog
        (dragNodeInitState
          [(0, .heapRef 0), (1, .ext (.fn1 "canDrag")), (2, .bool enabled),
           (3, .ext (.interactionSource interId)), (4, .ext (.orientation isVert))]
          hp jhEmpty) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "canDrag" = some (.ext (.fn1 "canDrag")) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "enabled" = some (dragNodeBoolI32 enabled) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "interactionSource" =
        some (.ext (.interactionSource interId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "orientationLock" =
        some (.ext (.orientation isVert))) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragGestureNode_getCanDrag_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jhNode) = some (.ext (.fn1 "canDrag"), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragGestureNode_getEnabled_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jhNode) = some (dragNodeBoolI32 enabled, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragGestureNode_getInteractionSource_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jhNode) =
        some (.ext (.interactionSource interId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragGestureNode_clinit_prog
        (dragNodeInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/DragGestureNode" "$stable" =
        some (.i32 8)) := by
  refine ⟨?_, by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove⟩
  cases enabled <;> jvm_prove

/-- `DragGestureNode` pointer input & lifecycle methods: `initializePointerInputNode`,
`onPointerEvent` (lazy delegation when `enabled && pointerInputNode == null`, forwarding when
non-null), `onCancelPointerInput`, `onDetach`, `disposeInteractionSource`, and
`startListeningForEvents`. -/
theorem dragGestureNode_pointerInput_and_lifecycle_equiv
    (bounds : UInt64) (enabled hasNode hasDragInter hasInterSrc : Bool) (hp : DragNodeHeap) :
    let nodeVal : DragNodeVal := if hasNode then .ext (.pointerInputNode 1) else .null
    let dragInterVal : DragNodeVal := if hasDragInter then .heapRef 1 else .null
    let interSrcVal : DragNodeVal := if hasInterSrc then .ext (.interactionSource 1) else .null
    let extra : Array (Jvm.HeapObj DragNodeExt) :=
      #[.instance "androidx/compose/foundation/interaction/DragInteraction$Start" []]
    let jh := dragNodeMkGestureHeap (enabled := enabled) (interVal := interSrcVal)
      (pointerNodeVal := nodeVal) (dragInterVal := dragInterVal) (listening := true) (extraObjs := extra)
    let willDelegate : Bool := enabled && !hasNode
    let willForward : Bool := hasNode || enabled
    let willTryEmit : Bool := hasDragInter && hasInterSrc
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 20 DragGestureNode_initializePointerInputNode_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh) = some (.ext (.pointerInputNode 1), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks2 45 DragGestureNode_onPointerEvent_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.pointerEvent 1)),
                            (2, .ext (.pointerEventPass 1)), (3, .i64 bounds)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.delegateCalls = hp.delegateCalls + (if willDelegate then 1 else 0) ∧
      endSt.heap.pointerEventCalls = hp.pointerEventCalls + (if willForward then 1 else 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 15 DragGestureNode_onCancelPointerInput_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh) = some (.unit, endSt) ∧
      endSt.heap.cancelPointerInputCalls =
        hp.cancelPointerInputCalls + (if hasNode then 1 else 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 35 DragGestureNode_disposeInteractionSource_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dragInteraction" = some .null ∧
      endSt.heap.tryEmitCalls = hp.tryEmitCalls + (if willTryEmit then 1 else 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 20 DragGestureNode_onDetach_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "isListeningForEvents" = some (.i32 0) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dragInteraction" = some .null) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 25 DragGestureNode_startListeningForEvents_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "isListeningForEvents" = some (.i32 1) ∧
      endSt.heap.launchCalls = hp.launchCalls + 1 ∧
      endSt.heap.lastLaunchedCls =
        "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1") := by
  refine ⟨by jvm_prove, ?_, ?_, ?_, ?_, by jvm_prove⟩
  · cases enabled <;> cases hasNode <;> jvm_prove
  · cases hasNode <;> jvm_prove
  · cases hasDragInter <;> cases hasInterSrc <;> jvm_prove
  · cases hasDragInter <;> cases hasInterSrc <;> jvm_prove

/-- `DragGestureNode.update` and `DragGestureNode.update$default`: disabling disposes interactions,
undelegates & nulls `pointerInputNode`; changing `interactionSource` disposes; changing
`orientationLock` or `shouldResetPointerInput` resets `pointerInputNode`; `$default` rejects
non-null super-calls with `UnsupportedOperationException` and applies Kotlin default bitmasks. -/
theorem dragGestureNode_update_and_default_equiv
    (newEnabled interChanged orientChanged shouldReset : Bool) (hp : DragNodeHeap) :
    let newInter : DragNodeVal := .ext (.interactionSource (if interChanged then 2 else 1))
    let newOrient : DragNodeVal := .ext (.orientation orientChanged)
    let jh := dragNodeMkGestureHeap (enabled := true) (interVal := .ext (.interactionSource 1))
      (orientVal := .ext (.orientation false)) (pointerNodeVal := .ext (.pointerInputNode 1))
      (dragInterVal := .heapRef 1)
      (extraObjs := #[.instance "androidx/compose/foundation/interaction/DragInteraction$Start" []])
    let expUndelegate : Nat := hp.undelegateCalls + (if !newEnabled then 1 else 0)
    let expNodeAfter : DragNodeVal := if !newEnabled then .null else .ext (.pointerInputNode 1)
    let expReset : Nat :=
      hp.resetPointerInputCalls + (if newEnabled && (orientChanged || shouldReset) then 1 else 0)
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 80 DragGestureNode_update_prog
        (dragNodeInitState
          [(0, .heapRef 0), (1, .ext (.fn1 "canDrag2")), (2, .bool newEnabled),
           (3, newInter), (4, newOrient), (5, .bool shouldReset)]
          hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "canDrag" = some (.ext (.fn1 "canDrag2")) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "enabled" = some (dragNodeBoolI32 newEnabled) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "interactionSource" = some newInter ∧
      endSt.jvmHeap.readField? (.heapRef 0) "orientationLock" = some newOrient ∧
      endSt.jvmHeap.readField? (.heapRef 0) "pointerInputNode" = some expNodeAfter ∧
      endSt.heap.undelegateCalls = expUndelegate ∧
      endSt.heap.resetPointerInputCalls = expReset) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks2 60 DragGestureNode_update_default_prog
        (dragNodeInitState
          [(0, .heapRef 0), (1, .null), (2, .bool false), (3, .null), (4, .null),
           (5, .bool true), (6, .i32 31), (7, .null)] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "canDrag" = some (.ext (.fn1 "canDrag")) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "enabled" = some (dragNodeBoolI32 true) ∧
      endSt.heap.resetPointerInputCalls = hp.resetPointerInputCalls) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers dragNodeHooks2 [] (fun _ _ => none) 20
        DragGestureNode_update_default_prog
        (dragNodeInitState
          [(0, .heapRef 0), (1, .null), (2, .bool true), (3, .null), (4, .null),
           (5, .bool false), (6, .i32 0), (7, .ext .unitObj)] hp jh) =
        some (.thrown (.heapRef 2), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "message" =
        some (.str "Super calls with default arguments not supported in this target, function: update")) := by
  refine ⟨?_, by jvm_prove, by jvm_prove⟩
  cases newEnabled <;> cases interChanged <;> cases orientChanged <;> cases shouldReset <;> jvm_prove

/-- `DragGestureNode` `PointerInputModifierNode` default interface delegates: `onDensityChange`,
`interceptOutOfBoundsChildEvents`, `sharePointerInputWithSiblings`, `onViewConfigurationChange`,
and `getTouchBoundsExpansion-RZrCHBk`. -/
theorem dragGestureNode_pointerInputModifierDefaults_equiv (hp : DragNodeHeap) :
    let jh := dragNodeMkGestureHeap
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragGestureNode_onDensityChange_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh) = some (.unit, endSt) ∧
      endSt.heap.onDensityChangeCalls = hp.onDensityChangeCalls + 1) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragGestureNode_interceptOutOfBoundsChildEvents_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh) =
        some (.bool hp.interceptOutOfBoundsResult, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragGestureNode_sharePointerInputWithSiblings_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh) =
        some (.bool hp.sharePointerInputResult, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragGestureNode_onViewConfigurationChange_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh) = some (.unit, endSt) ∧
      endSt.heap.onViewConfigChangeCalls = hp.onViewConfigChangeCalls + 1) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragGestureNode_getTouchBoundsExpansion_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh) =
        some (.i64 hp.touchBoundsExpansionResult, endSt)) := by
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove⟩

/-- All 8 synthetic `DragGestureNode.access$*` bridge methods (`getChannel`, `setChannel`,
`getOrientationLock`, `isListeningForEvents`, `startListeningForEvents`, `processDragStart`,
`processDragStop`, `processDragCancel`). -/
theorem dragGestureNode_accessors_equiv
    (startPt vel : UInt64) (isVert listening : Bool) (hp : DragNodeHeap) :
    let extra : Array (Jvm.HeapObj DragNodeExt) := #[
      .instance "com/alexvanyo/composelife/ui/util/DragEvent$DragStarted" [("startPoint", .i64 startPt)],
      .instance "com/alexvanyo/composelife/ui/util/DragEvent$DragStopped" [("velocity", .i64 vel)]
    ]
    let jh := dragNodeMkGestureHeap (interVal := .null) (orientVal := .ext (.orientation isVert))
      (channelVal := .ext (.channel 7)) (listening := listening) (extraObjs := extra)
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragGestureNode_access_getChannel_p_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh) = some (.ext (.channel 7), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragGestureNode_access_setChannel_p_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.channel 9))] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "channel" = some (.ext (.channel 9))) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragGestureNode_access_getOrientationLock_p_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh) =
        some (.ext (.orientation isVert), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 10 DragGestureNode_access_isListeningForEvents_p_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh) = some (dragNodeBoolI32 listening, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks2 20 DragGestureNode_access_startListeningForEvents_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "isListeningForEvents" = some (.i32 1) ∧
      endSt.heap.launchCalls = hp.launchCalls + 1) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks2 20 DragGestureNode_access_processDragStart_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuation 1))] hp jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.onDragStartedCalls = hp.onDragStartedCalls + 1 ∧
      endSt.heap.lastOnDragStartedPos = startPt) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks2 20 DragGestureNode_access_processDragStop_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .heapRef 2), (2, .ext (.continuation 1))] hp jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.onDragStoppedCalls = hp.onDragStoppedCalls + 1 ∧
      endSt.heap.lastOnDragStoppedVel = vel) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks2 20 DragGestureNode_access_processDragCancel_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.continuation 1))] hp jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.onDragStoppedCalls = hp.onDragStoppedCalls + 1 ∧
      endSt.heap.lastOnDragStoppedVel = 0) := by
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove,
          by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove⟩

/-- `DragGestureNode.processDragStart` `ContinuationImpl` state machine: cancels prior
`dragInteraction` (if any), emits new `DragInteraction$Start`, updates `dragInteraction`, invokes
`onDragStarted(event.startPoint)`, handles suspension/resumption at labels 1 and 2, and throws
`IllegalStateException` on invalid label. -/
theorem dragGestureNode_processDragStart_equiv
    (startPt : UInt64) (hasPrev emitSuspends : Bool) (hp : DragNodeHeap) :
    let hp' := { hp with emitSuspends := emitSuspends }
    let extra : Array (Jvm.HeapObj DragNodeExt) := #[
      .instance "com/alexvanyo/composelife/ui/util/DragEvent$DragStarted" [("startPoint", .i64 startPt)],
      .instance "androidx/compose/foundation/interaction/DragInteraction$Start" [],
      .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragStart$1"
        [("label", .i32 (1 ||| 2147483648)), ("result", .ext .unitObj),
         ("L$0", .heapRef 1), ("L$1", .null)],
      .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragStart$1"
        [("label", .i32 (2 ||| 2147483648)), ("result", .ext .unitObj),
         ("L$0", .heapRef 1), ("L$1", .heapRef 2)],
      .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragStart$1"
        [("label", .i32 (3 ||| 2147483648)), ("result", .ext .unitObj)]
    ]
    let jh := dragNodeMkGestureHeap (interVal := .ext (.interactionSource 1))
      (dragInterVal := if hasPrev then .heapRef 2 else .null) (extraObjs := extra)
    let expRet0 : DragNodeVal := if emitSuspends then .ext .coroutineSuspended else .ext .unitObj
    let expEmits0 : Nat :=
      hp.emitCalls + (if emitSuspends then 1 else if hasPrev then 2 else 1)
    let expStarted0 : Nat := hp.onDragStartedCalls + (if emitSuspends then 0 else 1)
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 150 DragGestureNode_processDragStart_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuation 1))] hp' jh) =
        some (expRet0, endSt) ∧
      endSt.heap.emitCalls = expEmits0 ∧
      endSt.heap.onDragStartedCalls = expStarted0) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 120 DragGestureNode_processDragStart_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .null), (2, .heapRef 3)]
          { hp with emitSuspends := false } jh) = some (.ext .unitObj, endSt) ∧
      endSt.heap.emitCalls = hp.emitCalls + 1 ∧
      endSt.heap.onDragStartedCalls = hp.onDragStartedCalls + 1 ∧
      endSt.heap.lastOnDragStartedPos = startPt) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 120 DragGestureNode_processDragStart_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .null), (2, .heapRef 4)] hp jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dragInteraction" = some (.heapRef 2) ∧
      endSt.heap.onDragStartedCalls = hp.onDragStartedCalls + 1 ∧
      endSt.heap.lastOnDragStartedPos = startPt) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers dragNodeHooks1 [] (fun _ _ => none) 60
        DragGestureNode_processDragStart_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .null), (2, .heapRef 5)] hp jh) =
        some (.thrown (.heapRef 6), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine")) := by
  refine ⟨?_, by jvm_prove, by jvm_prove, by jvm_prove⟩
  cases hasPrev <;> cases emitSuspends <;> jvm_prove

/-- `DragGestureNode.processDragStop` and `DragGestureNode.processDragCancel` `ContinuationImpl`
state machines across label 0 (with/without `dragInteraction`, suspending/completing `emit`),
label 1 resumption, and invalid label `IllegalStateException`. -/
theorem dragGestureNode_processDragStop_and_cancel_equiv
    (vel : UInt64) (hasPrev emitSuspends : Bool) (hp : DragNodeHeap) :
    let hp' := { hp with emitSuspends := emitSuspends }
    let extra : Array (Jvm.HeapObj DragNodeExt) := #[
      .instance "com/alexvanyo/composelife/ui/util/DragEvent$DragStopped" [("velocity", .i64 vel)],
      .instance "androidx/compose/foundation/interaction/DragInteraction$Start" [],
      .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragStop$1"
        [("label", .i32 (1 ||| 2147483648)), ("result", .ext .unitObj),
         ("L$0", .heapRef 1), ("L$1", .null)],
      .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragStop$1"
        [("label", .i32 (2 ||| 2147483648)), ("result", .ext .unitObj)],
      .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragCancel$1"
        [("label", .i32 (1 ||| 2147483648)), ("result", .ext .unitObj), ("L$0", .null)],
      .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragCancel$1"
        [("label", .i32 (2 ||| 2147483648)), ("result", .ext .unitObj)]
    ]
    let jh := dragNodeMkGestureHeap (interVal := .ext (.interactionSource 1))
      (dragInterVal := if hasPrev then .heapRef 2 else .null) (extraObjs := extra)
    let expRet : DragNodeVal :=
      if hasPrev && emitSuspends then .ext .coroutineSuspended else .ext .unitObj
    let expStopped : Nat := hp.onDragStoppedCalls + (if hasPrev && emitSuspends then 0 else 1)
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 110 DragGestureNode_processDragStop_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuation 1))] hp' jh) =
        some (expRet, endSt) ∧
      endSt.heap.onDragStoppedCalls = expStopped) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 90 DragGestureNode_processDragStop_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .null), (2, .heapRef 3)] hp jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dragInteraction" = some .null ∧
      endSt.heap.onDragStoppedCalls = hp.onDragStoppedCalls + 1 ∧
      endSt.heap.lastOnDragStoppedVel = vel) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers dragNodeHooks1 [] (fun _ _ => none) 60
        DragGestureNode_processDragStop_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .null), (2, .heapRef 4)] hp jh) =
        some (.thrown (.heapRef 7), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine")) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 110 DragGestureNode_processDragCancel_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.continuation 1))] hp' jh) =
        some (expRet, endSt) ∧
      endSt.heap.onDragStoppedCalls = expStopped) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 90 DragGestureNode_processDragCancel_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .heapRef 5)] hp jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dragInteraction" = some .null ∧
      endSt.heap.onDragStoppedCalls = hp.onDragStoppedCalls + 1 ∧
      endSt.heap.lastOnDragStoppedVel = 0) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers dragNodeHooks1 [] (fun _ _ => none) 60
        DragGestureNode_processDragCancel_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .heapRef 6)] hp jh) =
        some (.thrown (.heapRef 7), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine")) := by
  refine ⟨?_, by jvm_prove, by jvm_prove, ?_, by jvm_prove, by jvm_prove⟩
  · cases hasPrev <;> cases emitSuspends <;> jvm_prove
  · cases hasPrev <;> cases emitSuspends <;> jvm_prove

/-! ### Section 5: `DragGestureNode$initializePointerInputNode$1` & `$1$1` (12 programs + handlers) -/

/-- `DragGestureNode$initializePointerInputNode$1.{<init>, invoke}`: allocates `VelocityTracker`,
captures 5 drag gesture lambdas, allocates `$1$1`, and invokes `CoroutineScopeKt.coroutineScope`. -/
theorem dragGestureNode_initPointerInput_1_init_and_invoke_equiv
    (suspends : Bool) (hp : DragNodeHeap) :
    let hp' := { hp with coroutineScopeSuspends := suspends }
    let expRet : DragNodeVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    let jhInit : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$initializePointerInputNode$1" []
        ] }
    let jhInv : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$initializePointerInputNode$1"
            [("this$0", .heapRef 1)],
          .instance "com/alexvanyo/composelife/ui/util/DragGestureNode" []
        ] }
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 15 DragGestureNode_initializePointerInputNode_1_init_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .heapRef 5)] hp jhInit) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 5)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 135 DragGestureNode_initializePointerInputNode_1_invoke_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.pointerInputScope 1)),
                            (2, .ext (.continuation 1))] hp' jhInv) = some (expRet, endSt) ∧
      endSt.heap.coroutineScopeCalls = hp.coroutineScopeCalls + 1) := by
  refine ⟨by jvm_prove, ?_⟩
  cases suspends <;> jvm_prove

/-- All 5 pointer-input gesture callback lambdas of `DragGestureNode$initializePointerInputNode$1`:
- `lambda$0` (`onDragStart`): checks `canDrag(down)`, lazily creates channel & starts listening,
  tracks velocity, computes `slopTriggerChange.position - postSlopOffset`, sends `DragStarted`.
- `lambda$1` (`onDragEnd`): tracks velocity, queries `LocalViewConfiguration.maximumFlingVelocity`,
  calculates velocity, resets tracker, sends `DragStopped(toValidVelocity(vel))`.
- `lambda$2` (`onDragCancel`): sends `DragCancelled.INSTANCE`.
- `lambda$3` (`shouldAwaitTouchSlop`): returns `!startDragImmediately()`.
- `lambda$4` (`onDrag`): tracks velocity and sends `DragDelta(delta)`. -/
theorem dragGestureNode_initPointerInput_1_lambdas_equiv
    (downPos slopPos postSlop deltaBits : UInt64)
    (canDrag listening startImm hasChan : Bool) (hp : DragNodeHeap) :
    let hp' := { hp with canDragResult := canDrag, startDragImmResult := startImm }
    let jh : Jvm.JvmHeap DragNodeExt :=
      dragNodeMkGestureHeap (channelVal := if hasChan then .ext (.channel 1) else .null)
        (listening := listening)
        (extraObjs := #[.instance "androidx/compose/ui/input/pointer/util/VelocityTracker" []])
    let expStartChCreated : Nat :=
      hp.channelCreatedCount + (if canDrag && !listening && !hasChan then 1 else 0)
    let expStartSend : Nat :=
      hp.channelTrySendCalls + (if canDrag && (!listening || hasChan) then 1 else 0)
    let expSendIfChan : Nat := hp.channelTrySendCalls + (if hasChan then 1 else 0)
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks3 75
        DragGestureNode_initializePointerInputNode_1_invoke_lambda_0_prog
        (dragNodeInitState
          [(0, .heapRef 0), (1, .heapRef 1),
           (2, .ext (.pointerChange 1 downPos)),
           (3, .ext (.pointerChange 2 slopPos)),
           (4, .ext (.boxedOffset postSlop))] hp' jh) = some (.ext .unitObj, endSt) ∧
      endSt.heap.canDragCalls = hp.canDragCalls + 1 ∧
      endSt.heap.channelCreatedCount = expStartChCreated ∧
      endSt.heap.channelTrySendCalls = expStartSend) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks2 55
        DragGestureNode_initializePointerInputNode_1_invoke_lambda_1_prog
        (dragNodeInitState
          [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.pointerChange 3 downPos))] hp jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.vtAddCalls = hp.vtAddCalls + 1 ∧
      endSt.heap.vtResetCalls = hp.vtResetCalls + 1 ∧
      endSt.heap.lastCalcMaxVel = dragNodePackF32Pair hp.maxFlingVelocity hp.maxFlingVelocity ∧
      endSt.heap.channelTrySendCalls = expSendIfChan) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 25
        DragGestureNode_initializePointerInputNode_1_invoke_lambda_2_prog
        (dragNodeInitState [(0, .heapRef 0)] hp jh) = some (.ext .unitObj, endSt) ∧
      endSt.heap.channelTrySendCalls = expSendIfChan) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 15
        DragGestureNode_initializePointerInputNode_1_invoke_lambda_3_prog
        (dragNodeInitState [(0, .heapRef 0)] hp' jh) =
        some (.i32 (if startImm then 0 else 1), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks2 35
        DragGestureNode_initializePointerInputNode_1_invoke_lambda_4_prog
        (dragNodeInitState
          [(0, .heapRef 1), (1, .heapRef 0),
           (2, .ext (.pointerChange 4 downPos)), (3, .ext (.boxedOffset deltaBits))] hp jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.vtAddCalls = hp.vtAddCalls + 1 ∧
      endSt.heap.channelTrySendCalls = expSendIfChan) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases canDrag <;> cases listening <;> cases hasChan <;> jvm_prove
  · cases hasChan <;> jvm_prove
  · cases hasChan <;> jvm_prove
  · cases startImm <;> jvm_prove
  · cases hasChan <;> jvm_prove

/-- `DragGestureNode$initializePointerInputNode$1$1.{<init>, create, invoke, invoke_1, invokeSuspend}`
plus lifted `DragGestureNode_initializePointerInputNode_1_1_invokeSuspend_handlers`: verifies normal
and suspending `detectDragGestures`, and proves that catching `CancellationException` sends
`DragCancelled.INSTANCE` to `channel` and returns `Unit` iff `isActive(scope)` else rethrows! -/
theorem dragGestureNode_initPointerInput_1_1_equiv
    (suspends scopeActive : Bool) (hp : DragNodeHeap) :
    let hp' := { hp with detectDragSuspends := suspends }
    let expRet : DragNodeVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    let jhInit : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$initializePointerInputNode$1$1" []
        ] }
    let mkJh (lbl : UInt32) : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$initializePointerInputNode$1$1"
            [("label", .i32 lbl), ("L$0", .ext (.coroutineScope 1)),
             ("this$0", .heapRef 1),
             ("$this_SuspendingPointerInputModifierNode", .ext (.pointerInputScope 1)),
             ("$onDragStart", .ext (.fn3 "s")), ("$onDragEnd", .ext (.fn1 "e")),
             ("$onDragCancel", .ext (.fn0 "c")), ("$shouldAwaitTouchSlop", .ext (.fn0 "a")),
             ("$onDrag", .ext (.fn2 "d"))],
          .instance "com/alexvanyo/composelife/ui/util/DragGestureNode"
            [("orientationLock", .null), ("channel", .ext (.channel 1))]
        ] }
    let hpCancel := { hp with scopeActiveSteps := if scopeActive then 1 else 0 }
    let expCancelOut : Jvm.JvmExecOutcome DragNodeExt :=
      if scopeActive then .returned (.ext .unitObj) else .thrown (.ext .cancelEx)
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 35 DragGestureNode_initializePointerInputNode_1_1_init_prog
        (dragNodeInitState
          [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.pointerInputScope 1)),
           (3, .ext (.fn3 "s")), (4, .ext (.fn1 "e")), (5, .ext (.fn0 "c")),
           (6, .ext (.fn0 "a")), (7, .ext (.fn2 "d")), (8, .ext (.continuation 1))] hp jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 35 DragGestureNode_initializePointerInputNode_1_1_create_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.coroutineScope 2)),
                            (2, .ext (.continuation 2))] hp (mkJh 0)) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "L$0" = some (.ext (.coroutineScope 2))) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 75 DragGestureNode_initializePointerInputNode_1_1_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp' (mkJh 0)) =
        some (expRet, endSt) ∧
      endSt.heap.detectDragCalls = hp.detectDragCalls + 1) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers dragNodeHooks1
        DragGestureNode_initializePointerInputNode_1_1_invokeSuspend_handlers
        (Jvm.Coroutines.coroThrowOnFailureHook dragNodeExtractFailure?) 80
        DragGestureNode_initializePointerInputNode_1_1_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.resultFailure .cancelEx))] hpCancel (mkJh 1)) =
        some (expCancelOut, endSt) ∧
      endSt.heap.channelTrySendCalls = hp.channelTrySendCalls + 1 ∧
      endSt.heap.lastChannelSentKind = "DragCancelled") ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers dragNodeHooks1 [] (fun _ _ => none) 30
        DragGestureNode_initializePointerInputNode_1_1_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp (mkJh 2)) =
        some (.thrown (.heapRef 2), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine")) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks2 40 DragGestureNode_initializePointerInputNode_1_1_invoke_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.coroutineScope 1)),
                            (2, .ext (.continuation 2))] hp' (mkJh 0)) = some (expRet, endSt) ∧
      endSt.heap.detectDragCalls = hp.detectDragCalls + 1) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks3 35 DragGestureNode_initializePointerInputNode_1_1_invoke_1_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.coroutineScope 1)),
                            (2, .ext (.continuation 2))] hp' (mkJh 0)) = some (expRet, endSt) ∧
      endSt.heap.detectDragCalls = hp.detectDragCalls + 1) := by
  refine ⟨by jvm_prove, by jvm_prove, ?_, ?_, by jvm_prove, ?_, ?_⟩
  · cases suspends <;> jvm_prove
  · cases scopeActive <;> jvm_prove
  · cases suspends <;> jvm_prove
  · cases suspends <;> jvm_prove

/-! ### Section 6: `DragGestureNode$processDrag{Cancel,Start,Stop}$1` Continuations (6 programs) -/

/-- All 6 methods of `DragGestureNode$processDrag{Cancel,Start,Stop}$1`: each `<init>` stores
`this$0` and calls `ContinuationImpl.<init>(cont)`; each `invokeSuspend` records `result`, sets
the high bit (`label |= 0x80000000`), and re-enters `DragGestureNode.access$processDrag*`. -/
theorem dragGestureNode_processDragContinuations_equiv
    (startPt vel : UInt64) (hp : DragNodeHeap) :
    let jhEmpty (cls : String) : Jvm.JvmHeap DragNodeExt :=
      { objects := #[.instance cls []] }
    let extra : Array (Jvm.HeapObj DragNodeExt) := #[
      .instance "com/alexvanyo/composelife/ui/util/DragEvent$DragStarted" [("startPoint", .i64 startPt)],
      .instance "com/alexvanyo/composelife/ui/util/DragEvent$DragStopped" [("velocity", .i64 vel)],
      .instance "androidx/compose/foundation/interaction/DragInteraction$Start" [],
      .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragCancel$1"
        [("this$0", .heapRef 0), ("label", .i32 1), ("L$0", .null)],
      .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragStart$1"
        [("this$0", .heapRef 0), ("label", .i32 2), ("L$0", .heapRef 1), ("L$1", .heapRef 3)],
      .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragStop$1"
        [("this$0", .heapRef 0), ("label", .i32 1), ("L$0", .heapRef 2), ("L$1", .null)]
    ]
    let jh := dragNodeMkGestureHeap (interVal := .null) (dragInterVal := .heapRef 3) (extraObjs := extra)
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 15 DragGestureNode_processDragCancel_1_init_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .heapRef 9), (2, .ext (.continuation 1))] hp
          (jhEmpty "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragCancel$1")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 9)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks3 30 DragGestureNode_processDragCancel_1_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 4), (1, .ext .unitObj)] hp jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.onDragStoppedCalls = hp.onDragStoppedCalls + 1 ∧
      endSt.heap.lastOnDragStoppedVel = 0) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 15 DragGestureNode_processDragStart_1_init_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .heapRef 9), (2, .ext (.continuation 1))] hp
          (jhEmpty "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragStart$1")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 9)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks3 30 DragGestureNode_processDragStart_1_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 5), (1, .ext .unitObj)] hp jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.onDragStartedCalls = hp.onDragStartedCalls + 1 ∧
      endSt.heap.lastOnDragStartedPos = startPt) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 15 DragGestureNode_processDragStop_1_init_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .heapRef 9), (2, .ext (.continuation 1))] hp
          (jhEmpty "com/alexvanyo/composelife/ui/util/DragGestureNode$processDragStop$1")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 9)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks3 30 DragGestureNode_processDragStop_1_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 6), (1, .ext .unitObj)] hp jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.onDragStoppedCalls = hp.onDragStoppedCalls + 1 ∧
      endSt.heap.lastOnDragStoppedVel = vel) := by
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove⟩

/-! ### Section 7: `DragGestureNode$startListeningForEvents$1` & `$1$1` (10 programs + handlers) -/

/-- `DragGestureNode$startListeningForEvents$1$1.{<init>, create, invoke, invoke_1, invokeSuspend}`:
consumes `DragDelta` events through `processDelta` while receiving from `channel` until
`DragStopped` or `DragCancelled` arrives; suspends at `label = 1` when `channel.receive` suspends;
and throws `IllegalStateException` on invalid label. -/
theorem dragGestureNode_startListening_1_1_equiv
    (deltaBits : UInt64) (stopByCancel recvSuspends : Bool) (hp : DragNodeHeap) :
    let jhInit : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1$1" []
        ] }
    let termRef : DragNodeVal := if stopByCancel then .heapRef 5 else .heapRef 4
    let mkJh (lbl : UInt32) (initEl : DragNodeVal) : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1$1"
            [("label", .i32 lbl), ("L$0", .ext (.fn1 "processDelta")),
             ("L$1", .heapRef 2), ("$event", .heapRef 2), ("this$0", .heapRef 1)],
          .instance "com/alexvanyo/composelife/ui/util/DragGestureNode"
            [("channel", .ext (.channel 1))],
          .instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", initEl)],
          .instance "com/alexvanyo/composelife/ui/util/DragEvent$DragDelta"
            [("delta", .i64 deltaBits)],
          .instance "com/alexvanyo/composelife/ui/util/DragEvent$DragStopped" [("velocity", .i64 0)],
          .instance "com/alexvanyo/composelife/ui/util/DragEvent$DragCancelled" []
        ] }
    let hpLoop := { hp with
      channelReceiveSuspends := recvSuspends
      channelQueue := [termRef] }
    let expRet : DragNodeVal := if recvSuspends then .ext .coroutineSuspended else .ext .unitObj
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 20 DragGestureNode_startListeningForEvents_1_1_init_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .heapRef 2), (2, .heapRef 1),
                            (3, .ext (.continuation 1))] hp jhInit) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$event" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 25 DragGestureNode_startListeningForEvents_1_1_create_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.fn1 "pd2")),
                            (2, .ext (.continuation 2))] hp (mkJh 0 (.heapRef 3))) =
        some (.heapRef 6, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "L$0" = some (.ext (.fn1 "pd2"))) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 120 DragGestureNode_startListeningForEvents_1_1_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext .unitObj)] hpLoop (mkJh 0 (.heapRef 3))) =
        some (expRet, endSt) ∧
      endSt.heap.processDeltaCalls = hp.processDeltaCalls + 1 ∧
      endSt.heap.lastProcessedDelta = deltaBits ∧
      endSt.heap.channelReceiveCalls = hp.channelReceiveCalls + 1) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 50 DragGestureNode_startListeningForEvents_1_1_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 0), (1, termRef)] hp (mkJh 1 (.heapRef 3))) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "element" = some termRef) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers dragNodeHooks1 [] (fun _ _ => none) 25
        DragGestureNode_startListeningForEvents_1_1_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp (mkJh 2 (.heapRef 3))) =
        some (.thrown (.heapRef 6), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine")) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks2 40 DragGestureNode_startListeningForEvents_1_1_invoke_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.fn1 "processDelta")),
                            (2, .ext (.continuation 2))] hpLoop (mkJh 0 (.heapRef 3))) =
        some (expRet, endSt) ∧
      endSt.heap.processDeltaCalls = hp.processDeltaCalls + 1) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks3 40 DragGestureNode_startListeningForEvents_1_1_invoke_1_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.fn1 "processDelta")),
                            (2, .ext (.continuation 2))] hpLoop (mkJh 0 (.heapRef 3))) =
        some (expRet, endSt) ∧
      endSt.heap.processDeltaCalls = hp.processDeltaCalls + 1) := by
  refine ⟨by jvm_prove, by jvm_prove, ?_, ?_, by jvm_prove, ?_, ?_⟩
  · cases stopByCancel <;> cases recvSuspends <;> jvm_prove
  · cases stopByCancel <;> jvm_prove
  · cases stopByCancel <;> cases recvSuspends <;> jvm_prove
  · cases stopByCancel <;> cases recvSuspends <;> jvm_prove

/-- `DragGestureNode$startListeningForEvents$1.{<init>, create, invoke, invoke_1, invokeSuspend}`
plus lifted `DragGestureNode_startListeningForEvents_1_invokeSuspend_handlers`: verifies inactive
termination, `DragStarted -> processDragStart -> drag` loop, label 3 -> `processDragStop` /
`processDragCancel`, `CancellationException` catch routing to `processDragCancel` at `label = 6`,
and invalid label `IllegalStateException`. -/
theorem dragGestureNode_startListening_1_equiv
    (startPt vel : UInt64) (stopByCancel : Bool) (hp : DragNodeHeap) :
    let jhInit : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1" []
        ] }
    let termRef : DragNodeVal := if stopByCancel then .heapRef 4 else .heapRef 3
    let mkJh (lbl : UInt32) (el : DragNodeVal) : Jvm.JvmHeap DragNodeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$startListeningForEvents$1"
            [("label", .i32 lbl), ("L$0", .ext (.coroutineScope 1)),
             ("L$1", .heapRef 5), ("L$2", .null), ("this$0", .heapRef 1)],
          .instance "com/alexvanyo/composelife/ui/util/DragGestureNode"
            [("interactionSource", .null), ("dragInteraction", .null),
             ("channel", .ext (.channel 1))],
          .instance "com/alexvanyo/composelife/ui/util/DragEvent$DragStarted"
            [("startPoint", .i64 startPt)],
          .instance "com/alexvanyo/composelife/ui/util/DragEvent$DragStopped"
            [("velocity", .i64 vel)],
          .instance "com/alexvanyo/composelife/ui/util/DragEvent$DragCancelled" [],
          .instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", el)]
        ] }
    let hpInactive := { hp with scopeActiveSteps := 0 }
    let hpOneIter := { hp with
      scopeActiveSteps := 1
      channelReceiveSuspends := false
      channelQueue := [.heapRef 2]
      dragMethodSuspends := false }
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks0 20 DragGestureNode_startListeningForEvents_1_init_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuation 1))] hp jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks1 25 DragGestureNode_startListeningForEvents_1_create_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.coroutineScope 2)),
                            (2, .ext (.continuation 2))] hp (mkJh 0 .null)) =
        some (.heapRef 6, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "L$0" = some (.ext (.coroutineScope 2))) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks3 180 DragGestureNode_startListeningForEvents_1_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext .unitObj)] hpOneIter (mkJh 0 .null)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.onDragStartedCalls = hp.onDragStartedCalls + 1 ∧
      endSt.heap.lastOnDragStartedPos = startPt ∧
      endSt.heap.dragMethodCalls = hp.dragMethodCalls + 1) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks3 120 DragGestureNode_startListeningForEvents_1_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext .unitObj)] hpInactive (mkJh 3 termRef)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.onDragStoppedCalls = hp.onDragStoppedCalls + 1 ∧
      endSt.heap.lastOnDragStoppedVel = (if stopByCancel then 0 else vel)) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers dragNodeHooks3
        DragGestureNode_startListeningForEvents_1_invokeSuspend_handlers
        (Jvm.Coroutines.coroThrowOnFailureHook dragNodeExtractFailure?) 120
        DragGestureNode_startListeningForEvents_1_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.resultFailure .cancelEx))]
          hpInactive (mkJh 3 (.heapRef 2))) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.onDragStoppedCalls = hp.onDragStoppedCalls + 1 ∧
      endSt.heap.lastOnDragStoppedVel = 0) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers dragNodeHooks3 [] (fun _ _ => none) 25
        DragGestureNode_startListeningForEvents_1_invokeSuspend_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext .unitObj)] hpInactive (mkJh 7 .null)) =
        some (.thrown (.heapRef 6), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine")) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks4 35 DragGestureNode_startListeningForEvents_1_invoke_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.coroutineScope 1)),
                            (2, .ext (.continuation 2))] hpInactive (mkJh 0 .null)) =
        some (.ext .unitObj, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes dragNodeHooks5 35 DragGestureNode_startListeningForEvents_1_invoke_1_prog
        (dragNodeInitState [(0, .heapRef 0), (1, .ext (.coroutineScope 1)),
                            (2, .ext (.continuation 2))] hpInactive (mkJh 0 .null)) =
        some (.ext .unitObj, endSt)) := by
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, ?_, by jvm_prove, by jvm_prove,
          by jvm_prove, by jvm_prove⟩
  cases stopByCancel <;> jvm_prove

/-! ### Section 8: `Jvm.Coroutines` Cooperative Scheduling & Structured Cancellation -/

/-- Cooperative coroutine scheduler configuration tying `Jvm.Coroutines.runSchedule` directly to
the lifted `AnchoredDraggable2DNode$onDragStopped$1.invokeSuspend`,
`AnchoredDraggable2DNode$drag$2.invokeSuspend`, and
`DragGestureNode$initializePointerInputNode$1$1.invokeSuspend` (with its lifted exception table). -/
private def dragNodeCoroSchedCfg : Jvm.Coroutines.SchedulerConfig DragNodeExt DragNodeHeap := {
  hooks := dragNodeHooks2
  lookupProgram := fun
    | "onDragStopped" =>
      some {
        prog := AnchoredDraggable2DNode_onDragStopped_1_invokeSuspend_prog
        handlers := []
        fuel := 50
      }
    | "drag2" =>
      some {
        prog := AnchoredDraggable2DNode_drag_2_invokeSuspend_prog
        handlers := []
        fuel := 50
      }
    | "initPointerInput" =>
      some {
        prog := DragGestureNode_initializePointerInputNode_1_1_invokeSuspend_prog
        handlers := DragGestureNode_initializePointerInputNode_1_1_invokeSuspend_handlers
        fuel := 80
      }
    | _ => none
  encodePayload := fun
    | .ok v => v
    | .failure (.ext ex) => .ext (.resultFailure ex)
    | .failure _ => .ext (.resultFailure .cancelEx)
  extractFailure? := dragNodeExtractFailure?
  isSuspendedVal := fun a b =>
    match a, b with
    | .ext .coroutineSuspended, .ext .coroutineSuspended => true
    | _, _ => false
  baseThrowHook := fun _ _ => none
}

private def dragNodeCoroNormalSchedule : List (Jvm.Coroutines.ScheduleAction DragNodeExt) := [
  .deliverResume 1 (.ok (.ext .unitObj)),
  .stepTask 1,
]

private def dragNodeCoroDirectCancelSchedule : List (Jvm.Coroutines.ScheduleAction DragNodeExt) := [
  .deliverResume 1 (.failure (.ext .cancelEx)),
  .stepTask 1,
]

private def dragNodeCoroCancelTreeSchedule : List (Jvm.Coroutines.ScheduleAction DragNodeExt) := [
  .cancelTree 0,
  .stepTask 1,
]

/-- Single-pass zero-materialization helper for `∃ a, x = some a ∧ proj a = expected`. -/
private theorem dragNodeCoro_exists_of_map {α β : Type} (x : Option α) (proj : α → β) (expected : β)
    (h : x.map proj = some expected) :
    ∃ a, x = some a ∧ proj a = expected := by
  cases hx : x with
  | none => simp [hx] at h
  | some a =>
    simp only [hx, Option.map_some, Option.some.injEq] at h
    exact ⟨a, rfl, h⟩

/-- Single-pass zero-materialization helper for `startOpt` followed by `runFn`. -/
private theorem dragNodeCoro_exists_start_and_run {α β γ : Type}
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

/-! #### Part A: Cooperative Cancellation for `AnchoredDraggable2DNode$onDragStopped$1.invokeSuspend` -/

/-- Starts `AnchoredDraggable2DNode$onDragStopped$1` via the real lifted
`AnchoredDraggable2DNode_onDragStopped_1_invoke_prog` -> `create` -> `invokeSuspend`,
parking the newly cloned continuation at `heapRef 2` (`label = 1`) when `state.settle` suspends. -/
private def dragNodeCoroStartOnDragStopped? (vel : UInt64) (revDir : Bool) :
    Option (Jvm.Coroutines.SchedulerState DragNodeExt DragNodeHeap) :=
  let hp0 : DragNodeHeap := { settleSuspends := true }
  let jh0 : Jvm.JvmHeap DragNodeExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$onDragStopped$1"
          [("label", .i32 0), ("this$0", .heapRef 1), ("$velocity", .i64 vel)],
        .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode"
          [("state", .ext (.stateHandle 1)), ("reverseDirection", .bool revDir)]
      ] }
  let st0 := dragNodeInitState
    [(0, .heapRef 0), (1, .ext (.coroutineScope 1)), (2, .ext (.continuation 1))] hp0 jh0
  match Jvm.runJvmResFast dragNodeHooks3 35 AnchoredDraggable2DNode_onDragStopped_1_invoke_prog 0
      AnchoredDraggable2DNode_onDragStopped_1_invoke_prog st0 with
  | some (.ext .coroutineSuspended, endSt) =>
    some {
      tasks := [
        { id := 1, parent? := some 0, contRef := 2, programKey := "onDragStopped", status := .suspended },
        { id := 0, parent? := none, contRef := 99, programKey := "parentNodeScope", status := .suspended }
      ]
      jvmHeap := endSt.jvmHeap
      heap := endSt.heap
      suspendedSentinel := .ext .coroutineSuspended
      cancelExVal := .ext .cancelEx
    }
  | _ => none

/-- Initial suspension of `AnchoredDraggable2DNode$onDragStopped$1.invokeSuspend` invokes
`state.settle` with exact reversed/unreversed velocity and parks the cloned continuation (`heapRef 2`)
at `label = 1`. -/
theorem anchoredDraggable2DNode_onDragStopped_1_coro_initialSuspend (vel : UInt64) (revDir : Bool) :
    ∃ s0,
      dragNodeCoroStartOnDragStopped? vel revDir = some s0 ∧
      s0.jvmHeap.readField? (.heapRef 2) "label" = some (.i32 1) ∧
      s0.heap.settleCalls = 1 ∧
      s0.heap.lastSettleVel = dragNodeReversePair revDir vel := by
  let proj := fun s0 : Jvm.Coroutines.SchedulerState DragNodeExt DragNodeHeap =>
    (s0.jvmHeap.readField? (.heapRef 2) "label", s0.heap.settleCalls, s0.heap.lastSettleVel)
  cases revDir
  · have ⟨s0, hs0, hp⟩ :=
      dragNodeCoro_exists_of_map (dragNodeCoroStartOnDragStopped? vel false) proj
        (some (.i32 1), 1, dragNodeReversePair false vel) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hl, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hc, hv⟩
    exact ⟨s0, hs0, hl, hc, hv⟩
  · have ⟨s0, hs0, hp⟩ :=
      dragNodeCoro_exists_of_map (dragNodeCoroStartOnDragStopped? vel true) proj
        (some (.i32 1), 1, dragNodeReversePair true vel) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hl, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hc, hv⟩
    exact ⟨s0, hs0, hl, hc, hv⟩

/-- Cooperative normal completion, direct cancellation, and structured `cancelTree 0` cancellation
for `AnchoredDraggable2DNode$onDragStopped$1.invokeSuspend`:
1. Normal resume (`.ok .unitObj`) completes `.completed (.ext .unitObj)`.
2. Direct `CancellationException` resume throws at `ResultKt.throwOnFailure` (PC 27) and exits
   `.failed (.ext .cancelEx)`.
3. Structured parent cancellation (`ScheduleAction.cancelTree 0`) wakes child `1`, sets
   `cancelRequested = true`, and exits `.failed (.ext .cancelEx)`. -/
theorem anchoredDraggable2DNode_onDragStopped_1_coro_completionAndCancel
    (vel : UInt64) (revDir : Bool) :
    (∃ s0 sEnd,
      dragNodeCoroStartOnDragStopped? vel revDir = some s0 ∧
      Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroNormalSchedule s0 = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.completed (.ext .unitObj))) ∧
    (∃ s0 sEnd,
      dragNodeCoroStartOnDragStopped? vel revDir = some s0 ∧
      Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroDirectCancelSchedule s0 = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx))) ∧
    (∃ s0 sEnd,
      dragNodeCoroStartOnDragStopped? vel revDir = some s0 ∧
      Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroCancelTreeSchedule s0 = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx))) := by
  let projStatus := fun (_ : Jvm.Coroutines.SchedulerState DragNodeExt DragNodeHeap)
      (sEnd : Jvm.Coroutines.SchedulerState DragNodeExt DragNodeHeap) =>
    (sEnd.findTask? 1).map (fun t => t.status)
  let projCancel := fun (_ : Jvm.Coroutines.SchedulerState DragNodeExt DragNodeHeap)
      (sEnd : Jvm.Coroutines.SchedulerState DragNodeExt DragNodeHeap) =>
    ((sEnd.findTask? 1).map (fun t => t.cancelRequested),
     (sEnd.findTask? 1).map (fun t => t.status))
  cases revDir <;> refine ⟨?_, ?_, ?_⟩
  · exact dragNodeCoro_exists_start_and_run (dragNodeCoroStartOnDragStopped? vel false)
      (Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroNormalSchedule) projStatus
      (some (.completed (.ext .unitObj))) (by jvm_rfl)
  · exact dragNodeCoro_exists_start_and_run (dragNodeCoroStartOnDragStopped? vel false)
      (Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroDirectCancelSchedule) projStatus
      (some (.failed (.ext .cancelEx))) (by jvm_rfl)
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragNodeCoro_exists_start_and_run (dragNodeCoroStartOnDragStopped? vel false)
        (Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroCancelTreeSchedule) projCancel
        (some true, some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hc, hs⟩
    exact ⟨s0, sEnd, hs0, hrun, hc, hs⟩
  · exact dragNodeCoro_exists_start_and_run (dragNodeCoroStartOnDragStopped? vel true)
      (Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroNormalSchedule) projStatus
      (some (.completed (.ext .unitObj))) (by jvm_rfl)
  · exact dragNodeCoro_exists_start_and_run (dragNodeCoroStartOnDragStopped? vel true)
      (Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroDirectCancelSchedule) projStatus
      (some (.failed (.ext .cancelEx))) (by jvm_rfl)
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragNodeCoro_exists_start_and_run (dragNodeCoroStartOnDragStopped? vel true)
        (Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroCancelTreeSchedule) projCancel
        (some true, some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hc, hs⟩
    exact ⟨s0, sEnd, hs0, hrun, hc, hs⟩

/-! #### Part B: Cooperative Cancellation for `AnchoredDraggable2DNode$drag$2.invokeSuspend` -/

/-- Starts `AnchoredDraggable2DNode$drag$2` via the real lifted
`AnchoredDraggable2DNode_drag_2_invoke_prog` -> `invokeSuspend`, parking the newly allocated
`$drag$2` continuation at `heapRef 2` (`label = 1`, spilled `L$0 = null`) when `$forEachDelta`
suspends. -/
private def dragNodeCoroStartDrag2? :
    Option (Jvm.Coroutines.SchedulerState DragNodeExt DragNodeHeap) :=
  let hp0 : DragNodeHeap := { forEachDeltaSuspends := true }
  let jh0 : Jvm.JvmHeap DragNodeExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode$drag$2"
          [("label", .i32 0), ("L$0", .null),
           ("$forEachDelta", .ext (.fn2 "forEachDelta")), ("this$0", .heapRef 1)],
        .instance "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode"
          [("state", .ext (.stateHandle 1)), ("reverseDirection", .bool false)]
      ] }
  let st0 := dragNodeInitState
    [(0, .heapRef 0), (1, .ext (.dragScope 1)), (2, .ext (.anchors 1)), (3, .ext (.continuation 1))]
    hp0 jh0
  match Jvm.runJvmResFast dragNodeHooks2 40 AnchoredDraggable2DNode_drag_2_invoke_prog 0
      AnchoredDraggable2DNode_drag_2_invoke_prog st0 with
  | some (.ext .coroutineSuspended, endSt) =>
    some {
      tasks := [
        { id := 1, parent? := some 0, contRef := 2, programKey := "drag2", status := .suspended },
        { id := 0, parent? := none, contRef := 99, programKey := "parentDragJob", status := .suspended }
      ]
      jvmHeap := endSt.jvmHeap
      heap := endSt.heap
      suspendedSentinel := .ext .coroutineSuspended
      cancelExVal := .ext .cancelEx
    }
  | _ => none

/-- Initial suspension of `AnchoredDraggable2DNode$drag$2.invokeSuspend` invokes `$forEachDelta`
once, nulls out spilled `L$0`, and parks the cloned continuation (`heapRef 2`) at `label = 1`. -/
theorem anchoredDraggable2DNode_drag_2_coro_initialSuspend :
    ∃ s0,
      dragNodeCoroStartDrag2? = some s0 ∧
      s0.jvmHeap.readField? (.heapRef 2) "label" = some (.i32 1) ∧
      s0.jvmHeap.readField? (.heapRef 2) "L$0" = some .null ∧
      s0.heap.forEachDeltaCalls = 1 := by
  let proj := fun s0 : Jvm.Coroutines.SchedulerState DragNodeExt DragNodeHeap =>
    (s0.jvmHeap.readField? (.heapRef 2) "label",
     s0.jvmHeap.readField? (.heapRef 2) "L$0",
     s0.heap.forEachDeltaCalls)
  have ⟨s0, hs0, hp⟩ :=
    dragNodeCoro_exists_of_map dragNodeCoroStartDrag2? proj
      (some (.i32 1), some .null, 1) (by jvm_rfl)
  rcases Prod.mk.inj hp with ⟨hl, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hl0, hc⟩
  exact ⟨s0, hs0, hl, hl0, hc⟩

/-- Cooperative normal completion, direct cancellation, and structured `cancelTree 0` cancellation
for `AnchoredDraggable2DNode$drag$2.invokeSuspend`:
1. Normal resume (`.ok .unitObj`) completes `.completed (.ext .unitObj)`.
2. Direct `CancellationException` resume throws at `ResultKt.throwOnFailure` (PC 32) and exits
   `.failed (.ext .cancelEx)`.
3. Structured parent cancellation (`ScheduleAction.cancelTree 0`) wakes child `1`, sets
   `cancelRequested = true`, and exits `.failed (.ext .cancelEx)`. -/
theorem anchoredDraggable2DNode_drag_2_coro_completionAndCancel :
    (∃ s0 sEnd,
      dragNodeCoroStartDrag2? = some s0 ∧
      Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroNormalSchedule s0 = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.completed (.ext .unitObj))) ∧
    (∃ s0 sEnd,
      dragNodeCoroStartDrag2? = some s0 ∧
      Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroDirectCancelSchedule s0 = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx))) ∧
    (∃ s0 sEnd,
      dragNodeCoroStartDrag2? = some s0 ∧
      Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroCancelTreeSchedule s0 = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx))) := by
  let projStatus := fun (_ : Jvm.Coroutines.SchedulerState DragNodeExt DragNodeHeap)
      (sEnd : Jvm.Coroutines.SchedulerState DragNodeExt DragNodeHeap) =>
    (sEnd.findTask? 1).map (fun t => t.status)
  let projCancel := fun (_ : Jvm.Coroutines.SchedulerState DragNodeExt DragNodeHeap)
      (sEnd : Jvm.Coroutines.SchedulerState DragNodeExt DragNodeHeap) =>
    ((sEnd.findTask? 1).map (fun t => t.cancelRequested),
     (sEnd.findTask? 1).map (fun t => t.status))
  refine ⟨?_, ?_, ?_⟩
  · exact dragNodeCoro_exists_start_and_run dragNodeCoroStartDrag2?
      (Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroNormalSchedule) projStatus
      (some (.completed (.ext .unitObj))) (by jvm_rfl)
  · exact dragNodeCoro_exists_start_and_run dragNodeCoroStartDrag2?
      (Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroDirectCancelSchedule) projStatus
      (some (.failed (.ext .cancelEx))) (by jvm_rfl)
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragNodeCoro_exists_start_and_run dragNodeCoroStartDrag2?
        (Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroCancelTreeSchedule) projCancel
        (some true, some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hc, hs⟩
    exact ⟨s0, sEnd, hs0, hrun, hc, hs⟩

/-! #### Part C: Cooperative Cancellation with Lifted Handler for
`DragGestureNode$initializePointerInputNode$1$1.invokeSuspend` -/

/-- Starts `DragGestureNode$initializePointerInputNode$1$1` via its lifted `invoke` -> `create` ->
`invokeSuspend`, parking the cloned continuation at `heapRef 2` (`label = 1`) when
`detectDragGestures` suspends. -/
private def dragNodeCoroStartInitPointerInput? (scopeActive : Bool) :
    Option (Jvm.Coroutines.SchedulerState DragNodeExt DragNodeHeap) :=
  let hp0 : DragNodeHeap := {
    detectDragSuspends := true
    scopeActiveSteps := if scopeActive then 1 else 0 }
  let jh0 : Jvm.JvmHeap DragNodeExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/ui/util/DragGestureNode$initializePointerInputNode$1$1"
          [("label", .i32 0), ("L$0", .null), ("this$0", .heapRef 1),
           ("$this_SuspendingPointerInputModifierNode", .ext (.pointerInputScope 1)),
           ("$onDragStart", .ext (.fn3 "s")), ("$onDragEnd", .ext (.fn1 "e")),
           ("$onDragCancel", .ext (.fn0 "c")), ("$shouldAwaitTouchSlop", .ext (.fn0 "a")),
           ("$onDrag", .ext (.fn2 "d"))],
        .instance "com/alexvanyo/composelife/ui/util/DragGestureNode"
          [("orientationLock", .null), ("channel", .ext (.channel 1))]
      ] }
  let st0 := dragNodeInitState
    [(0, .heapRef 0), (1, .ext (.coroutineScope 1)), (2, .ext (.continuation 1))] hp0 jh0
  match Jvm.runJvmResFast dragNodeHooks2 40
      DragGestureNode_initializePointerInputNode_1_1_invoke_prog 0
      DragGestureNode_initializePointerInputNode_1_1_invoke_prog st0 with
  | some (.ext .coroutineSuspended, endSt) =>
    some {
      tasks := [
        { id := 1, parent? := some 0, contRef := 2, programKey := "initPointerInput", status := .suspended },
        { id := 0, parent? := none, contRef := 99, programKey := "parentPointerJob", status := .suspended }
      ]
      jvmHeap := endSt.jvmHeap
      heap := endSt.heap
      suspendedSentinel := .ext .coroutineSuspended
      cancelExVal := .ext .cancelEx
    }
  | _ => none

/-- Structured `cancelTree 0` on `DragGestureNode$initializePointerInputNode$1$1.invokeSuspend`
enters the lifted `CancellationException` handler (`[43, 48) -> 49`), always sends
`DragCancelled.INSTANCE` to `channel`, and either completes normally with `Unit` (when `isActive`
is true) or propagates `.failed (.ext .cancelEx)` (when `isActive` is false). -/
theorem dragGestureNode_initPointerInput_1_1_coro_cancelTree (scopeActive : Bool) :
    let expStatus : Jvm.Coroutines.CoroutineStatus DragNodeExt :=
      if scopeActive then .completed (.ext .unitObj) else .failed (.ext .cancelEx)
    ∃ s0 sEnd,
      dragNodeCoroStartInitPointerInput? scopeActive = some s0 ∧
      Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroCancelTreeSchedule s0 = some sEnd ∧
      sEnd.heap.channelTrySendCalls = 1 ∧
      sEnd.heap.lastChannelSentKind = "DragCancelled" ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some expStatus := by
  dsimp only
  let proj := fun (_ : Jvm.Coroutines.SchedulerState DragNodeExt DragNodeHeap)
      (sEnd : Jvm.Coroutines.SchedulerState DragNodeExt DragNodeHeap) =>
    (sEnd.heap.channelTrySendCalls,
     sEnd.heap.lastChannelSentKind,
     (sEnd.findTask? 1).map (fun t => t.cancelRequested),
     (sEnd.findTask? 1).map (fun t => t.status))
  cases scopeActive
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragNodeCoro_exists_start_and_run (dragNodeCoroStartInitPointerInput? false)
        (Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroCancelTreeSchedule) proj
        (1, "DragCancelled", some true, some (.failed (.ext .cancelEx))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hc, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hk, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨hcr, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hc, hk, hcr, hst⟩
  · have ⟨s0, sEnd, hs0, hrun, hp⟩ :=
      dragNodeCoro_exists_start_and_run (dragNodeCoroStartInitPointerInput? true)
        (Jvm.Coroutines.runSchedule dragNodeCoroSchedCfg dragNodeCoroCancelTreeSchedule) proj
        (1, "DragCancelled", some true, some (.completed (.ext .unitObj))) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨hc, hp1⟩; rcases Prod.mk.inj hp1 with ⟨hk, hp2⟩
    rcases Prod.mk.inj hp2 with ⟨hcr, hst⟩
    exact ⟨s0, sEnd, hs0, hrun, hc, hk, hcr, hst⟩

end UiCommon.KotlinJvmVerification

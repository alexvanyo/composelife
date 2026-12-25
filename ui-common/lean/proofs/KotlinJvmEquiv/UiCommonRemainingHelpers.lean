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

/-! ### Self-Contained Semantics & Hooks for Remaining `ui-common` Helpers (49 programs) -/

/-- Exact Lean model of a mutable `PointerInputChange` for drag and transform gesture coroutines. -/
private structure UcrhPointerChange where
  id : UInt64
  ptype : UInt32
  pos : UInt64
  posChange : UInt64
  pressed : Bool
  posChanged : Bool
  changedToUp : Bool
  consumed : Bool
  deriving Inhabited

/-- Minimal domain extension for the remaining 49 `ui-common` lifted programs. -/
private inductive UcrhExt where
  | unitObj
  | coroutineSuspended
  | layoutDir (id : UInt32)
  | animatable (id : UInt32)
  | animSpec (id : UInt32)
  | continuation (id : UInt32)
  | coroutineScope (id : UInt32)
  | pointerScope (id : UInt32)
  | pointerEvent (changes : List Nat)
  | pointerList (changes : List Nat)
  | pointerChangeRef (idx : Nat)
  | iteratorRef (idx : Nat)
  | pointerType (t : UInt32)
  | pointerSet (excluded : List UInt32)
  | pointerPass (name : String)
  | offsetCompanion
  | boxedOffset (packed : UInt64)
  | boxedFloat (v : Float32)
  | boxedBool (b : Bool)
  | viewConfig (touchSlop : Float32)
  | callback (tag : String)
  | composer
  | scopeUpdateScope
  | recomposeLambda (changed : UInt32)
  | windowInsetsCompanion
  | windowInsets (l t r b : UInt32)
  | windowInsetsDp (l t r b : Float32)
  deriving Inhabited

private abbrev UcrhVal := Jvm.JvmVal UcrhExt

/-- Domain heap tracking coroutine side effects, pointer changes, Compose scopes, and gesture callbacks. -/
private structure UcrhHeap where
  animateToSuspends : Bool := true
  animateToCalls : Nat := 0
  lastAnimateToTarget : Option UInt32 := none
  lastAnimateToSpec : Option UInt32 := none
  formatFloat : Float32 → String := fun _ => "0.0"
  strHash : String → UInt32 := fun _ => 0
  awaitSlopResult : UcrhVal := .ext .coroutineSuspended
  awaitSlopCalls : Nat := 0
  awaitFirstDownSuspends : Bool := true
  awaitFirstDownChangeIdx : Nat := 0
  awaitPointerEventSuspends : Bool := true
  awaitPointerEventChanges : List Nat := []
  currentEventChanges : List Nat := []
  changes : List UcrhPointerChange := []
  pointerSlopVal : Float32 := Float32.ofBits 0
  touchSlopReturn : Option UInt64 := none
  touchSlopResetCount : Nat := 0
  dragSuspends : Bool := true
  dragCompleted : Bool := true
  dragStartCalls : Nat := 0
  lastDragStartPos : Option UInt64 := none
  dragCalls : Nat := 0
  lastDragDelta : Option UInt64 := none
  dragCancelCalls : Nat := 0
  dragEndCalls : Nat := 0
  arrayListElems : List (Nat × List UcrhVal) := []
  iterators : List (List UcrhVal) := []
  calcZoom : Float32 := Float32.ofBits 1065353216
  calcRotation : Float32 := Float32.ofBits 0
  calcPan : UInt64 := 0
  calcCentroidSize : Float32 := Float32.ofBits 0
  calcCentroid : UInt64 := 0
  gestureStartCalls : Nat := 0
  gestureCalls : Nat := 0
  lastGesturePan : Option UInt64 := none
  lastGestureZoom : Option Float32 := none
  lastGestureRotation : Option Float32 := none
  gestureEndCalls : Nat := 0
  viewTouchSlop : Float32 := Float32.ofBits 0
  composerShouldExecute : Bool := true
  composerTraceInProgress : Bool := false
  composerHasUpdateScope : Bool := true
  composerSkipCount : Nat := 0
  composerTraceStartCount : Nat := 0
  composerTraceEndCount : Nat := 0
  updateScopeChanged : Option UInt32 := none
  reportDrawnCalls : Nat := 0
  lastReportDrawnChanged : Option UInt32 := none
  deriving Inhabited

private abbrev UcrhState := Jvm.JvmState UcrhExt UcrhHeap

private def ucrhInitState (slots : List (Nat × UcrhVal))
    (hp : UcrhHeap := {}) (jh : Jvm.JvmHeap UcrhExt := {}) : UcrhState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def ucrhGetField? (jh : Jvm.JvmHeap UcrhExt) (addr : Nat) (field : String) : Option UcrhVal :=
  match jh.objects.toList[addr]? with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

private def ucrhGetChange? (hp : UcrhHeap) (idx : Nat) : Option UcrhPointerChange :=
  hp.changes[idx]?

private def ucrhConsumeChange (hp : UcrhHeap) (idx : Nat) : UcrhHeap :=
  let rec go : Nat → List UcrhPointerChange → List UcrhPointerChange
    | _, [] => []
    | 0, c :: cs => { c with consumed := true } :: cs
    | n + 1, c :: cs => c :: go n cs
  { hp with changes := go idx hp.changes }

private def ucrhListLookup (m : List (Nat × List UcrhVal)) (addr : Nat) : Option (List UcrhVal) :=
  match m with
  | [] => none
  | (k, v) :: rest => if k == addr then some v else ucrhListLookup rest addr

private def ucrhListSet (m : List (Nat × List UcrhVal)) (addr : Nat) (v : List UcrhVal) :
    List (Nat × List UcrhVal) :=
  (addr, v) :: m.filter (fun (k, _) => k != addr)

private def ucrhIterSet (iters : List (List UcrhVal)) (idx : Nat) (xs : List UcrhVal) :
    List (List UcrhVal) :=
  let rec go : Nat → List (List UcrhVal) → List (List UcrhVal)
    | _, [] => []
    | 0, _ :: rest => xs :: rest
    | n + 1, h :: rest => h :: go n rest
  go idx iters

/-- Exact `java.lang.Float.hashCode(float)` model. -/
private def ucrhFloatHash (f : Float32) : UInt32 :=
  if f.isNaN then 0x7fc00000 else f.toBits

/-- Exact `java.lang.Float.compare(float, float)` model. -/
private def ucrhFloatCompare (a b : Float32) : UInt32 :=
  if a < b then 4294967295
  else if a > b then 1
  else
    let ab := if a.isNaN then 0x7fc00000 else a.toBits
    let bb := if b.isNaN then 0x7fc00000 else b.toBits
    if ab == bb then 0
    else if ab < bb then 4294967295
    else 1

/-- Exact `androidx.compose.runtime.RecomposeScopeImplKt.updateChangedFlags(int)` model. -/
private def ucrhUpdateChangedFlags (flags : UInt32) : UInt32 :=
  let lowBit := flags &&& 0x12492492
  let highBit := flags &&& 0x24924924
  (flags &&& (~~~(highBit ||| lowBit))) ||| (highBit >>> 1) ||| lowBit ||| ((lowBit <<< 1) &&& highBit)

private def ucrhPackOffset (x y : Float32) : UInt64 :=
  (x.toBits.toUInt64 <<< 32) ||| y.toBits.toUInt64

private def ucrhOffsetPlus (a b : UInt64) : UInt64 :=
  let ax := Float32.ofBits (a >>> 32).toUInt32
  let ay := Float32.ofBits a.toUInt32
  let bx := Float32.ofBits (b >>> 32).toUInt32
  let by_ := Float32.ofBits b.toUInt32
  ucrhPackOffset (ax + bx) (ay + by_)

private def ucrhOffsetDistance (a : UInt64) : Float32 :=
  let x := Float32.ofBits (a >>> 32).toUInt32
  let y := Float32.ofBits a.toUInt32
  Float32.sqrt (x * x + y * y)

private def ucrhIsPointerUp (hp : UcrhHeap) (evChanges : List Nat) (pid : UInt64) : Bool :=
  evChanges.all fun idx =>
    match hp.changes[idx]? with
    | some c => c.id != pid || !c.pressed
    | none => true

private def ucrhIsSubtype (sub sup : String) : Bool :=
  Jvm.defaultClassIsSubtypeOf sub sup ||
  (sub == "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1$animateTo$animatable$1$1" &&
    sup == "kotlin/coroutines/Continuation") ||
  (sub == "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt$awaitPointerSlopOrCancellation$1" &&
    sup == "kotlin/coroutines/Continuation") ||
  (sub == "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt$detectDragGestures$5" &&
    sup == "kotlin/coroutines/Continuation") ||
  (sub == "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt$detectTransformGestures$4" &&
    sup == "kotlin/coroutines/Continuation")

private def ucrhBeqExt : UcrhExt → UcrhExt → Bool
  | .unitObj, .unitObj => true
  | .coroutineSuspended, .coroutineSuspended => true
  | .layoutDir a, .layoutDir b => a == b
  | .animatable a, .animatable b => a == b
  | .animSpec a, .animSpec b => a == b
  | .boxedBool a, .boxedBool b => a == b
  | .boxedOffset a, .boxedOffset b => a == b
  | .pointerType a, .pointerType b => a == b
  | _, _ => false

private def ucrhBeqRefExt : UcrhExt → UcrhExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

/-- Level-0 hooks covering all leaf operations for the 49 remaining `ui-common` programs. -/
private def ucrhHooks0 : Jvm.JvmHooks UcrhExt UcrhHeap where
  beqExt := ucrhBeqExt
  beqRefExt := ucrhBeqRefExt
  extDisjointFromHeap := fun
    | .coroutineSuspended => true
    | _ => false
  isSubtypeOf := ucrhIsSubtype
  formatConcatArgExt := fun _jh hp v =>
    match v with
    | .f32 f => some (hp.formatFloat f)
    | _ => none
  checkInstanceOf cls v :=
    Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "kotlinx/coroutines/CoroutineScope", .ext (.coroutineScope _) => some v
    | "kotlin/coroutines/Continuation", .ext (.continuation _) => some v
    | "androidx/compose/ui/input/pointer/AwaitPointerEventScope", .ext (.pointerScope _) => some v
    | "androidx/compose/ui/input/pointer/PointerEvent", .ext (.pointerEvent _) => some v
    | "androidx/compose/ui/input/pointer/PointerInputChange", .ext (.pointerChangeRef _) => some v
    | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => some v
    | "java/lang/Boolean", .ext (.boxedBool _) => some v
    | "java/lang/Iterable", .ext (.pointerList _) => some v
    | "java/util/Collection", .ext (.pointerList _) => some v
    | "java/util/List", .ext (.pointerList _) => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "androidx/compose/ui/geometry/Offset", "Companion" => some (.ext .offsetCompanion)
    | "androidx/compose/ui/input/pointer/PointerEventPass", "Final" => some (.ext (.pointerPass "Final"))
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      match st.stack with
      | .i32 c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLambda c) :: rest })
      | .ext (.callback tag) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.callback ("dragLambda:" ++ tag)) :: rest })
      | _ => .inr none
    else .inr none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>", "(ILkotlin/coroutines/Continuation;)V",
        _cont :: _arity :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/coroutines/jvm/internal/RestrictedSuspendLambda", "<init>", "(ILkotlin/coroutines/Continuation;)V",
        _cont :: _arity :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/coroutines/jvm/internal/ContinuationImpl", "<init>", "(Lkotlin/coroutines/Continuation;)V",
        _cont :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/jvm/internal/Ref$LongRef", "<init>", "()V", .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance "kotlin/jvm/internal/Ref$LongRef" [("element", .i64 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/util/TouchSlopDetector", "<init>",
        "(Landroidx/compose/foundation/gestures/Orientation;)V",
        orient :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr
        (.instance "com/alexvanyo/composelife/ui/util/TouchSlopDetector" [("orientation", orient)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "java/util/ArrayList", "<init>", "()V", .heapRef addr :: rest =>
      let hp' := { st.heap with arrayListElems := ucrhListSet st.heap.arrayListElems addr [] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance "java/lang/IllegalStateException" [("message", .str msg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "java/util/concurrent/CancellationException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance "java/util/concurrent/CancellationException" [("message", .str msg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/util/ContentStatus$Appearing", "<init>", "(FLjava/lang/Object;)V",
        metaV :: .f32 p :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr
        (.instance "com/alexvanyo/composelife/ui/util/ContentStatus$Appearing"
          [("progressToVisible", .f32 p), ("metadata", metaV)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/util/ContentStatus$Disappearing", "<init>", "(FLjava/lang/Object;)V",
        metaV :: .f32 p :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr
        (.instance "com/alexvanyo/composelife/ui/util/ContentStatus$Disappearing"
          [("progressToNotVisible", .f32 p), ("metadata", metaV)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/util/TargetState$InProgress", "<init>",
        "(Ljava/lang/Object;Ljava/lang/Object;FLjava/lang/Object;)V",
        metaV :: .f32 prog :: provV :: curV :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr
        (.instance "com/alexvanyo/composelife/ui/util/TargetState$InProgress"
          [("current", curV), ("provisional", provV), ("progress", .f32 prog), ("metadata", metaV)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/util/TargetState$InProgress$Companion", "<init>", "()V",
        .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1$animateTo$animatable$1$1",
        "<init>",
        "(Landroidx/compose/animation/core/Animatable;ILandroidx/compose/animation/core/AnimationSpec;Lkotlin/coroutines/Continuation;)V",
        _cont :: specV :: .i32 target :: animV :: .heapRef addr :: rest =>
      let clsName := "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1$animateTo$animatable$1$1"
      let h' := st.jvmHeap.setFast addr (.instance clsName
        [("$this_apply", animV), ("$target", .i32 target), ("$animationSpec", specV), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt$detectDragGestures$5", "<init>",
        "(Ljava/util/Set;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Lkotlin/coroutines/Continuation;)V",
        _cont :: onEnd :: onCancel :: onDrag :: onStart :: excl :: .heapRef addr :: rest =>
      let clsName := "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt$detectDragGestures$5"
      let h' := st.jvmHeap.setFast addr (.instance clsName
        [("$excludedPointerTypes", excl), ("$onDragStart", onStart), ("$onDrag", onDrag),
         ("$onDragCancel", onCancel), ("$onDragEnd", onEnd), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt$detectTransformGestures$4", "<init>",
        "(Ljava/util/Set;ZLkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function4;Lkotlin/jvm/functions/Function0;Lkotlin/coroutines/Continuation;)V",
        _cont :: onEnd :: onGest :: onStart :: panLock :: excl :: .heapRef addr :: rest =>
      let clsName := "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt$detectTransformGestures$4"
      let h' := st.jvmHeap.setFast addr (.instance clsName
        [("$excludedPointerTypes", excl), ("$panZoomLock", panLock), ("$onGestureStart", onStart),
         ("$onGesture", onGest), ("$onGestureEnd", onEnd), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
    | "kotlin/ResultKt", "throwOnFailure", "(Ljava/lang/Object;)V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/coroutines/jvm/internal/SpillingKt", "nullOutSpilledVariable",
        "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | "kotlin/coroutines/jvm/internal/Boxing", "boxInt", "(I)Ljava/lang/Integer;", v :: rest =>
      match v.asI32? with
      | some n => .inl (some { st with pc := st.pc + 1, stack := .boxedInt n :: rest })
      | none => .inr none
    | "kotlin/coroutines/jvm/internal/Boxing", "boxFloat", "(F)Ljava/lang/Float;", v :: rest =>
      match v.asF32? with
      | some f => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
      | none => .inr none
    | "kotlin/jvm/internal/Intrinsics", "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V",
        .str _ :: v :: rest =>
      if v.isNull then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/lang/Float", "hashCode", "(F)I", v :: rest =>
      match v.asF32? with
      | some f => .inl (some { st with pc := st.pc + 1, stack := .i32 (ucrhFloatHash f) :: rest })
      | none => .inr none
    | "java/lang/Float", "compare", "(FF)I", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (ucrhFloatCompare va vb) :: rest })
      | _, _ => .inr none
    | "java/lang/Math", "abs", "(F)F", v :: rest =>
      match v.asF32? with
      | some f => .inl (some { st with pc := st.pc + 1, stack := .f32 f.abs :: rest })
      | none => .inr none
    | "androidx/compose/animation/core/Animatable", "animateTo$default",
        "(Landroidx/compose/animation/core/Animatable;Ljava/lang/Object;Landroidx/compose/animation/core/AnimationSpec;Ljava/lang/Object;Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
        _ :: _ :: _cont :: _ :: _ :: .ext (.animSpec specId) :: .boxedInt tgt :: .ext (.animatable _) :: rest =>
      let hp' := { st.heap with
        animateToCalls := st.heap.animateToCalls + 1,
        lastAnimateToTarget := some tgt,
        lastAnimateToSpec := some specId }
      let ret := if st.heap.animateToSuspends then .ext .coroutineSuspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt", "awaitPointerSlopOrCancellation-pn7EDYM",
        "(Landroidx/compose/ui/input/pointer/AwaitPointerEventScope;JILandroidx/compose/foundation/gestures/Orientation;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _ :: _ :: _ :: _ :: _ :: rest =>
      let hp' := { st.heap with awaitSlopCalls := st.heap.awaitSlopCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := st.heap.awaitSlopResult :: rest, heap := hp' })
    | "androidx/compose/foundation/gestures/TapGestureDetectorKt", "awaitFirstDown$default",
        "(Landroidx/compose/ui/input/pointer/AwaitPointerEventScope;ZLandroidx/compose/ui/input/pointer/PointerEventPass;Lkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
        _ :: _ :: _ :: _ :: _ :: .ext (.pointerScope _) :: rest =>
      let ret :=
        if st.heap.awaitFirstDownSuspends then .ext .coroutineSuspended
        else .ext (.pointerChangeRef st.heap.awaitFirstDownChangeIdx)
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
    | "androidx/compose/ui/input/pointer/AwaitPointerEventScope", "awaitPointerEvent$default",
        "(Landroidx/compose/ui/input/pointer/AwaitPointerEventScope;Landroidx/compose/ui/input/pointer/PointerEventPass;Lkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
        _ :: _ :: _ :: _ :: .ext (.pointerScope _) :: rest =>
      let ret :=
        if st.heap.awaitPointerEventSuspends then .ext .coroutineSuspended
        else .ext (.pointerEvent st.heap.awaitPointerEventChanges)
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
    | "androidx/compose/foundation/gestures/DragGestureDetectorKt", "drag-jO51t88",
        "(Landroidx/compose/ui/input/pointer/AwaitPointerEventScope;JLkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _fn :: .i64 _ :: .ext (.pointerScope _) :: rest =>
      let ret :=
        if st.heap.dragSuspends then .ext .coroutineSuspended
        else .ext (.boxedBool st.heap.dragCompleted)
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
    | "androidx/compose/ui/input/pointer/PointerType", "box-impl",
        "(I)Landroidx/compose/ui/input/pointer/PointerType;", v :: rest =>
      match v.asI32? with
      | some t => .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerType t) :: rest })
      | none => .inr none
    | "androidx/compose/ui/input/pointer/PointerType", "toString-impl",
        "(I)Ljava/lang/String;", v :: rest =>
      match v.asI32? with
      | some t => .inl (some { st with pc := st.pc + 1, stack := .str s!"PointerType({t})" :: rest })
      | none => .inr none
    | "androidx/compose/ui/input/pointer/PointerId", "equals-impl0", "(JJ)Z", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .bool (va == vb) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/input/pointer/PointerEventKt", "changedToUpIgnoreConsumed",
        "(Landroidx/compose/ui/input/pointer/PointerInputChange;)Z", .ext (.pointerChangeRef idx) :: rest =>
      match ucrhGetChange? st.heap idx with
      | some c => .inl (some { st with pc := st.pc + 1, stack := .bool c.changedToUp :: rest })
      | none => .inr none
    | "androidx/compose/ui/input/pointer/PointerEventKt", "positionChange",
        "(Landroidx/compose/ui/input/pointer/PointerInputChange;)J", .ext (.pointerChangeRef idx) :: rest =>
      match ucrhGetChange? st.heap idx with
      | some c => .inl (some { st with pc := st.pc + 1, stack := .i64 c.posChange :: rest })
      | none => .inr none
    | "androidx/compose/ui/input/pointer/PointerEventKt", "positionChanged",
        "(Landroidx/compose/ui/input/pointer/PointerInputChange;)Z", .ext (.pointerChangeRef idx) :: rest =>
      match ucrhGetChange? st.heap idx with
      | some c => .inl (some { st with pc := st.pc + 1, stack := .bool c.posChanged :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "box-impl", "(J)Landroidx/compose/ui/geometry/Offset;",
        v :: rest =>
      match v.asI64? with
      | some o => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset o) :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "equals-impl0", "(JJ)Z", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .bool (va == vb) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/geometry/Offset", "plus-MK-Hz9U", "(JJ)J", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i64 (ucrhOffsetPlus va vb) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/geometry/Offset", "getDistance-impl", "(J)F", a :: rest =>
      match a.asI64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .f32 (ucrhOffsetDistance va) :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt", "isPointerUp-DmW0f2w",
        "(Landroidx/compose/ui/input/pointer/PointerEvent;J)Z",
        .i64 pid :: .ext (.pointerEvent evCs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool (ucrhIsPointerUp st.heap evCs pid) :: rest })
    | "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt", "access$pointerSlop-E8SPZFQ",
        "(Landroidx/compose/ui/platform/ViewConfiguration;I)F",
        _ :: .ext (.viewConfig _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 st.heap.pointerSlopVal :: rest })
    | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt", "calculateZoom",
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)F",
        _ :: .ext (.pointerEvent _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 st.heap.calcZoom :: rest })
    | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt", "calculateRotation",
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)F",
        _ :: .ext (.pointerEvent _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 st.heap.calcRotation :: rest })
    | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt", "calculatePan",
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)J",
        _ :: .ext (.pointerEvent _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.calcPan :: rest })
    | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt", "calculateCentroidSize",
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)F",
        _ :: _ :: .ext (.pointerEvent _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 st.heap.calcCentroidSize :: rest })
    | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt", "calculateCentroid",
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)J",
        _ :: _ :: .ext (.pointerEvent _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.calcCentroid :: rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformation",
        "(Landroidx/compose/runtime/Composer;Ljava/lang/String;)V", _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerTraceInProgress :: rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventStart", "(IIILjava/lang/String;)V",
        _ :: _ :: _ :: _ :: rest =>
      let hp' := { st.heap with composerTraceStartCount := st.heap.composerTraceStartCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/runtime/ComposerKt", "traceEventEnd", "()V", rest =>
      let hp' := { st.heap with composerTraceEndCount := st.heap.composerTraceEndCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/runtime/RecomposeScopeImplKt", "updateChangedFlags", "(I)I", v :: rest =>
      match v.asI32? with
      | some flags =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (ucrhUpdateChangedFlags flags) :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/util/ReportDrawn_nonAndroidKt", "ReportDrawn",
        "(Landroidx/compose/runtime/Composer;I)V", v :: .ext .composer :: rest =>
      match v.asI32? with
      | some ch =>
        let hp' := { st.heap with
          reportDrawnCalls := st.heap.reportDrawnCalls + 1,
          lastReportDrawnChanged := some ch }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "androidx/compose/foundation/layout/WindowInsetsKt", "WindowInsets",
        "(IIII)Landroidx/compose/foundation/layout/WindowInsets;", b :: r :: t :: l :: rest =>
      match l.asI32?, t.asI32?, r.asI32?, b.asI32? with
      | some lv, some tv, some rv, some bv =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.windowInsets lv tv rv bv) :: rest })
      | _, _, _, _ => .inr none
    | "androidx/compose/foundation/layout/WindowInsetsKt", "WindowInsets-a9UjIt4",
        "(FFFF)Landroidx/compose/foundation/layout/WindowInsets;", b :: r :: t :: l :: rest =>
      match l.asF32?, t.asF32?, r.asF32?, b.asF32? with
      | some lv, some tv, some rv, some bv =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.windowInsetsDp lv tv rv bv) :: rest })
      | _, _, _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "hashCode", "()I", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.strHash s) :: rest })
    | "java/lang/Boolean", "booleanValue", "()Z", .ext (.boxedBool b) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool b :: rest })
    | "androidx/compose/ui/geometry/Offset$Companion", "getZero-F1C5BW0", "()J",
        .ext .offsetCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
    | "androidx/compose/ui/geometry/Offset", "unbox-impl", "()J",
        .ext (.boxedOffset packed) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 packed :: rest })
    | "androidx/compose/ui/input/pointer/PointerEvent", "getChanges", "()Ljava/util/List;",
        .ext (.pointerEvent cs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerList cs) :: rest })
    | "androidx/compose/ui/input/pointer/PointerInputChange", "getType-T8wyACA", "()I",
        .ext (.pointerChangeRef idx) :: rest =>
      match ucrhGetChange? st.heap idx with
      | some c => .inl (some { st with pc := st.pc + 1, stack := .i32 c.ptype :: rest })
      | none => .inr none
    | "androidx/compose/ui/input/pointer/PointerInputChange", "getId-J3iCeTQ", "()J",
        .ext (.pointerChangeRef idx) :: rest =>
      match ucrhGetChange? st.heap idx with
      | some c => .inl (some { st with pc := st.pc + 1, stack := .i64 c.id :: rest })
      | none => .inr none
    | "androidx/compose/ui/input/pointer/PointerInputChange", "getPosition-F1C5BW0", "()J",
        .ext (.pointerChangeRef idx) :: rest =>
      match ucrhGetChange? st.heap idx with
      | some c => .inl (some { st with pc := st.pc + 1, stack := .i64 c.pos :: rest })
      | none => .inr none
    | "androidx/compose/ui/input/pointer/PointerInputChange", "getPressed", "()Z",
        .ext (.pointerChangeRef idx) :: rest =>
      match ucrhGetChange? st.heap idx with
      | some c => .inl (some { st with pc := st.pc + 1, stack := .bool c.pressed :: rest })
      | none => .inr none
    | "androidx/compose/ui/input/pointer/PointerInputChange", "isConsumed", "()Z",
        .ext (.pointerChangeRef idx) :: rest =>
      match ucrhGetChange? st.heap idx with
      | some c => .inl (some { st with pc := st.pc + 1, stack := .bool c.consumed :: rest })
      | none => .inr none
    | "androidx/compose/ui/input/pointer/PointerInputChange", "consume", "()V",
        .ext (.pointerChangeRef idx) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := ucrhConsumeChange st.heap idx })
    | "com/alexvanyo/composelife/ui/util/TouchSlopDetector", "addPointerInputChange-GcwITfU",
        "(Landroidx/compose/ui/input/pointer/PointerInputChange;F)Landroidx/compose/ui/geometry/Offset;",
        .f32 _ :: .ext (.pointerChangeRef _) :: .heapRef _ :: rest =>
      let ret := match st.heap.touchSlopReturn with
        | some off => .ext (.boxedOffset off)
        | none => .null
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
    | "com/alexvanyo/composelife/ui/util/TouchSlopDetector", "reset", "()V",
        .heapRef _ :: rest =>
      let hp' := { st.heap with touchSlopResetCount := st.heap.touchSlopResetCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/input/pointer/AwaitPointerEventScope", "getCurrentEvent",
        "()Landroidx/compose/ui/input/pointer/PointerEvent;", .ext (.pointerScope _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerEvent st.heap.currentEventChanges) :: rest })
    | "androidx/compose/ui/input/pointer/AwaitPointerEventScope", "getViewConfiguration",
        "()Landroidx/compose/ui/platform/ViewConfiguration;", .ext (.pointerScope _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.viewConfig st.heap.viewTouchSlop) :: rest })
    | "androidx/compose/ui/input/pointer/AwaitPointerEventScope", "awaitPointerEvent",
        "(Landroidx/compose/ui/input/pointer/PointerEventPass;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _pass :: .ext (.pointerScope _) :: rest =>
      let ret :=
        if st.heap.awaitPointerEventSuspends then .ext .coroutineSuspended
        else .ext (.pointerEvent st.heap.awaitPointerEventChanges)
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
    | "androidx/compose/ui/platform/ViewConfiguration", "getTouchSlop", "()F",
        .ext (.viewConfig ts) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 ts :: rest })
    | "java/util/Set", "contains", "(Ljava/lang/Object;)Z",
        .ext (.pointerType pt) :: .ext (.pointerSet excl) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool (excl.contains pt) :: rest })
    | "java/util/Collection", "size", "()I", .ext (.pointerList cs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 cs.length.toUInt32 :: rest })
    | "java/util/Collection", "size", "()I", .heapRef addr :: rest =>
      match ucrhListLookup st.heap.arrayListElems addr with
      | some xs => .inl (some { st with pc := st.pc + 1, stack := .i32 xs.length.toUInt32 :: rest })
      | none => .inr none
    | "java/util/Collection", "isEmpty", "()Z", .heapRef addr :: rest =>
      match ucrhListLookup st.heap.arrayListElems addr with
      | some xs => .inl (some { st with pc := st.pc + 1, stack := .bool xs.isEmpty :: rest })
      | none => .inr none
    | "java/util/Collection", "add", "(Ljava/lang/Object;)Z", elem :: .heapRef addr :: rest =>
      match ucrhListLookup st.heap.arrayListElems addr with
      | some xs =>
        let hp' := { st.heap with arrayListElems := ucrhListSet st.heap.arrayListElems addr (xs ++ [elem]) }
        .inl (some { st with pc := st.pc + 1, stack := .bool true :: rest, heap := hp' })
      | none => .inr none
    | "java/util/List", "get", "(I)Ljava/lang/Object;", idxV :: .ext (.pointerList cs) :: rest =>
      match idxV.asI32? with
      | some i =>
        match cs[i.toNat]? with
        | some cid => .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerChangeRef cid) :: rest })
        | none => .inr none
      | none => .inr none
    | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", .ext (.pointerList cs) :: rest =>
      let idx := st.heap.iterators.length
      let elems : List UcrhVal := cs.map (fun cid => .ext (.pointerChangeRef cid))
      let hp' := { st.heap with iterators := st.heap.iterators ++ [elems] }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.iteratorRef idx) :: rest, heap := hp' })
    | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", .heapRef addr :: rest =>
      match ucrhListLookup st.heap.arrayListElems addr with
      | some xs =>
        let idx := st.heap.iterators.length
        let hp' := { st.heap with iterators := st.heap.iterators ++ [xs] }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.iteratorRef idx) :: rest, heap := hp' })
      | none => .inr none
    | "java/util/Iterator", "hasNext", "()Z", .ext (.iteratorRef idx) :: rest =>
      match st.heap.iterators[idx]? with
      | some xs => .inl (some { st with pc := st.pc + 1, stack := .bool (!xs.isEmpty) :: rest })
      | none => .inr none
    | "java/util/Iterator", "next", "()Ljava/lang/Object;", .ext (.iteratorRef idx) :: rest =>
      match st.heap.iterators[idx]? with
      | some (hd :: tl) =>
        let hp' := { st.heap with iterators := ucrhIterSet st.heap.iterators idx tl }
        .inl (some { st with pc := st.pc + 1, stack := hd :: rest, heap := hp' })
      | _ => .inr none
    | "kotlin/jvm/functions/Function0", "invoke", "()Ljava/lang/Object;",
        .ext (.callback tag) :: rest =>
      let hp' :=
        if tag == "onDragCancel" then { st.heap with dragCancelCalls := st.heap.dragCancelCalls + 1 }
        else if tag == "onDragEnd" then { st.heap with dragEndCalls := st.heap.dragEndCalls + 1 }
        else if tag == "onGestureStart" then { st.heap with gestureStartCalls := st.heap.gestureStartCalls + 1 }
        else if tag == "onGestureEnd" then { st.heap with gestureEndCalls := st.heap.gestureEndCalls + 1 }
        else st.heap
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        arg :: .ext (.callback tag) :: rest =>
      let hp' :=
        if tag == "onDragStart" then
          match arg with
          | .ext (.boxedOffset off) =>
            { st.heap with dragStartCalls := st.heap.dragStartCalls + 1, lastDragStartPos := some off }
          | _ => { st.heap with dragStartCalls := st.heap.dragStartCalls + 1 }
        else st.heap
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "kotlin/jvm/functions/Function2", "invoke", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        arg2 :: _arg1 :: .ext (.callback tag) :: rest =>
      let hp' :=
        if tag == "onDrag" then
          match arg2 with
          | .ext (.boxedOffset off) =>
            { st.heap with dragCalls := st.heap.dragCalls + 1, lastDragDelta := some off }
          | _ => { st.heap with dragCalls := st.heap.dragCalls + 1 }
        else st.heap
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "kotlin/jvm/functions/Function4", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.boxedFloat rot) :: .ext (.boxedFloat zm) :: .ext (.boxedOffset pan) ::
          .ext (.boxedOffset _) :: .ext (.callback tag) :: rest =>
      let hp' :=
        if tag == "onGesture" then
          { st.heap with
            gestureCalls := st.heap.gestureCalls + 1,
            lastGesturePan := some pan,
            lastGestureZoom := some zm,
            lastGestureRotation := some rot }
        else st.heap
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "androidx/compose/runtime/Composer", "startRestartGroup",
        "(I)Landroidx/compose/runtime/Composer;", _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest })
    | "androidx/compose/runtime/Composer", "shouldExecute", "(ZI)Z",
        _ :: _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerShouldExecute :: rest })
    | "androidx/compose/runtime/Composer", "skipToGroupEnd", "()V",
        .ext .composer :: rest =>
      let hp' := { st.heap with composerSkipCount := st.heap.composerSkipCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/runtime/Composer", "endRestartGroup",
        "()Landroidx/compose/runtime/ScopeUpdateScope;", .ext .composer :: rest =>
      let ret := if st.heap.composerHasUpdateScope then .ext .scopeUpdateScope else .null
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
    | "androidx/compose/runtime/ScopeUpdateScope", "updateScope",
        "(Lkotlin/jvm/functions/Function2;)V", .ext (.recomposeLambda ch) :: .ext .scopeUpdateScope :: rest =>
      let hp' := { st.heap with updateScopeChanged := some ch }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _, _ => .inr none

/-- Level-1 hooks adding lifted-bytecode dispatch for `copy`, `create`, and `invokeSuspend`. -/
private def ucrhHooks1 : Jvm.JvmHooks UcrhExt UcrhHeap :=
  { ucrhHooks0 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/ContentStatus$Appearing", "copy",
          "(FLjava/lang/Object;)Lcom/alexvanyo/composelife/ui/util/ContentStatus$Appearing;",
          metaV :: .f32 p :: recv :: rest =>
        match Jvm.runJvmResFast ucrhHooks0 20 ContentStatus_Appearing_copy_prog 0
            ContentStatus_Appearing_copy_prog
            (ucrhInitState [(0, recv), (1, .f32 p), (2, metaV)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/ContentStatus$Disappearing", "copy",
          "(FLjava/lang/Object;)Lcom/alexvanyo/composelife/ui/util/ContentStatus$Disappearing;",
          metaV :: .f32 p :: recv :: rest =>
        match Jvm.runJvmResFast ucrhHooks0 20 ContentStatus_Disappearing_copy_prog 0
            ContentStatus_Disappearing_copy_prog
            (ucrhInitState [(0, recv), (1, .f32 p), (2, metaV)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1$animateTo$animatable$1$1",
          "create",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          cont :: val :: recv :: rest =>
        match Jvm.runJvmResFast ucrhHooks0 25
            AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_animatable_1_1_create_prog 0
            AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_animatable_1_1_create_prog
            (ucrhInitState [(0, recv), (1, val), (2, cont)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1$animateTo$animatable$1$1",
          "invokeSuspend",
          "(Ljava/lang/Object;)Ljava/lang/Object;",
          resVal :: recv :: rest =>
        match Jvm.runJvmResFast ucrhHooks0 45
            AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_animatable_1_1_invokeSuspend_prog 0
            AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_animatable_1_1_invokeSuspend_prog
            (ucrhInitState [(0, recv), (1, resVal)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt$detectDragGestures$5", "create",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          cont :: val :: recv :: rest =>
        match Jvm.runJvmResFast ucrhHooks0 35
            CustomDragGestureDetectorKt_detectDragGestures_5_create_prog 0
            CustomDragGestureDetectorKt_detectDragGestures_5_create_prog
            (ucrhInitState [(0, recv), (1, val), (2, cont)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt$detectDragGestures$5", "invokeSuspend",
          "(Ljava/lang/Object;)Ljava/lang/Object;",
          resVal :: recv :: rest =>
        match Jvm.runJvmResFast ucrhHooks0 50
            CustomDragGestureDetectorKt_detectDragGestures_5_invokeSuspend_prog 0
            CustomDragGestureDetectorKt_detectDragGestures_5_invokeSuspend_prog
            (ucrhInitState [(0, recv), (1, resVal)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt$detectTransformGestures$4", "create",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          cont :: val :: recv :: rest =>
        match Jvm.runJvmResFast ucrhHooks0 35
            CustomTransformGestureDetectorKt_detectTransformGestures_4_create_prog 0
            CustomTransformGestureDetectorKt_detectTransformGestures_4_create_prog
            (ucrhInitState [(0, recv), (1, val), (2, cont)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt$detectTransformGestures$4", "invokeSuspend",
          "(Ljava/lang/Object;)Ljava/lang/Object;",
          resVal :: recv :: rest =>
        match Jvm.runJvmResFast ucrhHooks0 80
            CustomTransformGestureDetectorKt_detectTransformGestures_4_invokeSuspend_prog 0
            CustomTransformGestureDetectorKt_detectTransformGestures_4_invokeSuspend_prog
            (ucrhInitState [(0, recv), (1, resVal)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => ucrhHooks0.stepInvokeVirtual st cls method desc }

/-- Level-2 hooks adding lifted-bytecode dispatch for typed `invoke` targets of bridge `invoke_1` methods. -/
private def ucrhHooks2 : Jvm.JvmHooks UcrhExt UcrhHeap :=
  { ucrhHooks1 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1$animateTo$animatable$1$1",
          "invoke",
          "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: scope :: recv :: rest =>
        match Jvm.runJvmResFast ucrhHooks1 20
            AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_animatable_1_1_invoke_prog 0
            AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_animatable_1_1_invoke_prog
            (ucrhInitState [(0, recv), (1, scope), (2, cont)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt$detectDragGestures$5", "invoke",
          "(Landroidx/compose/ui/input/pointer/AwaitPointerEventScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: scope :: recv :: rest =>
        match Jvm.runJvmResFast ucrhHooks1 20
            CustomDragGestureDetectorKt_detectDragGestures_5_invoke_prog 0
            CustomDragGestureDetectorKt_detectDragGestures_5_invoke_prog
            (ucrhInitState [(0, recv), (1, scope), (2, cont)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt$detectTransformGestures$4", "invoke",
          "(Landroidx/compose/ui/input/pointer/AwaitPointerEventScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: scope :: recv :: rest =>
        match Jvm.runJvmResFast ucrhHooks1 20
            CustomTransformGestureDetectorKt_detectTransformGestures_4_invoke_prog 0
            CustomTransformGestureDetectorKt_detectTransformGestures_4_invoke_prog
            (ucrhInitState [(0, recv), (1, scope), (2, cont)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => ucrhHooks1.stepInvokeVirtual st cls method desc }

/-! ### 1. `AnimatePlacementKt$animatePlacement$layoutDirectionAwareScope$1$1` (2 programs) -/

theorem animatePlacement_layoutDirectionAwareScope_equiv (dirId : UInt32) (hp : UcrhHeap) :
    let cls := "com/alexvanyo/composelife/ui/util/AnimatePlacementKt$animatePlacement$layoutDirectionAwareScope$1$1"
    let jh0 : Jvm.JvmHeap UcrhExt := { objects := #[.instance cls []] }
    let jh1 : Jvm.JvmHeap UcrhExt := { objects := #[.instance cls [("layoutDirection", .ext (.layoutDir dirId))]] }
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 15
        AnimatePlacementKt_animatePlacement_layoutDirectionAwareScope_1_1_init_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.layoutDir dirId))] hp jh0) =
        some (.unit, endSt) ∧
      ucrhGetField? endSt.jvmHeap 0 "layoutDirection" = some (.ext (.layoutDir dirId))) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 10
        AnimatePlacementKt_animatePlacement_layoutDirectionAwareScope_1_1_getLayoutDirection_prog
        (ucrhInitState [(0, .heapRef 0)] hp jh1) =
        some (.ext (.layoutDir dirId), endSt)) := by
  dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ### 2. `AnimatedWindowInsetsPaddingKt$...$animateTo$animatable$1$1` (5 programs) -/

private def ucrhAwiCls : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1$animateTo$animatable$1$1"

theorem animatedWindowInsets_animateTo_lambda_init_create_equiv
    (animId target specId contId : UInt32) (hp : UcrhHeap) :
    let jhEmpty : Jvm.JvmHeap UcrhExt := { objects := #[.instance ucrhAwiCls []] }
    let jhPop : Jvm.JvmHeap UcrhExt :=
      { objects := #[.instance ucrhAwiCls
          [("$this_apply", .ext (.animatable animId)), ("$target", .i32 target),
           ("$animationSpec", .ext (.animSpec specId)), ("label", .i32 0)]] }
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 25
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_animatable_1_1_init_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.animatable animId)), (2, .i32 target),
          (3, .ext (.animSpec specId)), (4, .ext (.continuation contId))] hp jhEmpty) =
        some (.unit, endSt) ∧
      ucrhGetField? endSt.jvmHeap 0 "$this_apply" = some (.ext (.animatable animId)) ∧
      ucrhGetField? endSt.jvmHeap 0 "$target" = some (.i32 target) ∧
      ucrhGetField? endSt.jvmHeap 0 "$animationSpec" = some (.ext (.animSpec specId))) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 25
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_animatable_1_1_create_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation contId))] hp jhPop) =
        some (.heapRef 1, endSt) ∧
      ucrhGetField? endSt.jvmHeap 1 "$this_apply" = some (.ext (.animatable animId)) ∧
      ucrhGetField? endSt.jvmHeap 1 "$target" = some (.i32 target) ∧
      ucrhGetField? endSt.jvmHeap 1 "$animationSpec" = some (.ext (.animSpec specId))) := by
  dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem animatedWindowInsets_animateTo_lambda_invokeSuspend_equiv
    (animId target specId : UInt32) (suspends : Bool) (hp : UcrhHeap) :
    let hp' := { hp with animateToSuspends := suspends }
    let jh0 : Jvm.JvmHeap UcrhExt :=
      { objects := #[.instance ucrhAwiCls
          [("$this_apply", .ext (.animatable animId)), ("$target", .i32 target),
           ("$animationSpec", .ext (.animSpec specId)), ("label", .i32 0)]] }
    let jh1 : Jvm.JvmHeap UcrhExt :=
      { objects := #[.instance ucrhAwiCls
          [("$this_apply", .ext (.animatable animId)), ("$target", .i32 target),
           ("$animationSpec", .ext (.animSpec specId)), ("label", .i32 1)]] }
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 45
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_animatable_1_1_invokeSuspend_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp' jh0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      ucrhGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
      endSt.heap.animateToCalls = hp.animateToCalls + 1 ∧
      endSt.heap.lastAnimateToTarget = some target ∧
      endSt.heap.lastAnimateToSpec = some specId) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 45
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_animatable_1_1_invokeSuspend_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jh1) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.animateToCalls = hp.animateToCalls) := by
  refine ⟨?_, ?_⟩
  · cases suspends <;> (dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove)
  · dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove

theorem animatedWindowInsets_animateTo_lambda_invoke_equiv
    (animId target specId scopeId contId : UInt32) (suspends : Bool) (hp : UcrhHeap) :
    let hp' := { hp with animateToSuspends := suspends }
    let jhPop : Jvm.JvmHeap UcrhExt :=
      { objects := #[.instance ucrhAwiCls
          [("$this_apply", .ext (.animatable animId)), ("$target", .i32 target),
           ("$animationSpec", .ext (.animSpec specId)), ("label", .i32 0)]] }
    let expected := if suspends then .ext .coroutineSuspended else .ext .unitObj
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks1 20
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_animatable_1_1_invoke_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] hp' jhPop) =
        some (expected, endSt) ∧
      endSt.heap.lastAnimateToTarget = some target ∧
      endSt.heap.lastAnimateToSpec = some specId) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks2 20
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_animatable_1_1_invoke_1_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] hp' jhPop) =
        some (expected, endSt) ∧
      endSt.heap.lastAnimateToTarget = some target ∧
      endSt.heap.lastAnimateToSpec = some specId) := by
  cases suspends <;>
    (dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove)

/-! ### 3. `ContentStatus$Appearing` (11 programs) -/

private def ucrhAppCls : String := "com/alexvanyo/composelife/ui/util/ContentStatus$Appearing"

private def ucrhOptStrVal : Option String → UcrhVal
  | none => .null
  | some s => .str s

private theorem ucrh_resFast_step_ifeq (prog : List Jvm.JvmInstr) (pc target f : Nat)
    (rest : List Jvm.JvmInstr) (x : UInt32) (stk : List UcrhVal) (locs : Nat → UcrhVal)
    (jh : Jvm.JvmHeap UcrhExt) (hp : UcrhHeap) :
    Jvm.runJvmResFast ucrhHooks0 (f + 1) prog pc (.ifeq target :: rest)
      ⟨pc, .i32 x :: stk, locs, jh, hp⟩ =
    if x == 0 then
      Jvm.runJvmResFast ucrhHooks0 f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
    else
      Jvm.runJvmResFast ucrhHooks0 f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  have hz : ucrhHooks0.isZero? (.i32 x) = some (x == 0) := rfl
  dsimp only [Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
  rw [hz]
  cases x == 0 <;> rfl

theorem contentStatus_appearing_basic_equiv (p : Float32) (md : Option String) (hp : UcrhHeap) :
    let mv := ucrhOptStrVal md
    let jhEmpty : Jvm.JvmHeap UcrhExt := { objects := #[.instance ucrhAppCls []] }
    let jhPop : Jvm.JvmHeap UcrhExt :=
      { objects := #[.instance ucrhAppCls [("progressToVisible", .f32 p), ("metadata", mv)]] }
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 10 ContentStatus_Appearing_clinit_prog
        (ucrhInitState [] hp {}) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 15 ContentStatus_Appearing_init_prog
        (ucrhInitState [(0, .heapRef 0), (1, .f32 p), (2, mv)] hp jhEmpty) =
        some (.unit, endSt) ∧
      ucrhGetField? endSt.jvmHeap 0 "progressToVisible" = some (.f32 p) ∧
      ucrhGetField? endSt.jvmHeap 0 "metadata" = some mv) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 10 ContentStatus_Appearing_getProgressToVisible_prog
        (ucrhInitState [(0, .heapRef 0)] hp jhPop) = some (.f32 p, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 10 ContentStatus_Appearing_getMetadata_prog
        (ucrhInitState [(0, .heapRef 0)] hp jhPop) = some (mv, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 10 ContentStatus_Appearing_component1_prog
        (ucrhInitState [(0, .heapRef 0)] hp jhPop) = some (.f32 p, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 10 ContentStatus_Appearing_component2_prog
        (ucrhInitState [(0, .heapRef 0)] hp jhPop) = some (mv, endSt)) := by
  dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem contentStatus_appearing_copy_equiv (p1 p2 : Float32) (m1 m2 : Option String)
    (useDefP useDefM : Bool) (hp : UcrhHeap) :
    let mv1 := ucrhOptStrVal m1
    let mv2 := ucrhOptStrVal m2
    let jhPop : Jvm.JvmHeap UcrhExt :=
      { objects := #[.instance ucrhAppCls [("progressToVisible", .f32 p1), ("metadata", mv1)]] }
    let mask : UInt32 := (if useDefP then 1 else 0) + (if useDefM then 2 else 0)
    let expP : Float32 := if useDefP then p1 else p2
    let expM : UcrhVal := if useDefM then mv1 else mv2
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 15 ContentStatus_Appearing_copy_prog
        (ucrhInitState [(0, .heapRef 0), (1, .f32 p2), (2, mv2)] hp jhPop) =
        some (.heapRef 1, endSt) ∧
      ucrhGetField? endSt.jvmHeap 1 "progressToVisible" = some (.f32 p2) ∧
      ucrhGetField? endSt.jvmHeap 1 "metadata" = some mv2) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks1 30 ContentStatus_Appearing_copy_default_prog
        (ucrhInitState [(0, .heapRef 0), (1, .f32 p2), (2, mv2), (3, .i32 mask), (4, .null)] hp jhPop) =
        some (.heapRef 1, endSt) ∧
      ucrhGetField? endSt.jvmHeap 1 "progressToVisible" = some (.f32 expP) ∧
      ucrhGetField? endSt.jvmHeap 1 "metadata" = some expM) := by
  refine ⟨?_, ?_⟩
  · dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove
  · cases useDefP <;> cases useDefM <;> (dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove)

theorem contentStatus_appearing_toString_hashCode_equiv (p : Float32) (md : Option String) (hp : UcrhHeap) :
    let mv := ucrhOptStrVal md
    let jhPop : Jvm.JvmHeap UcrhExt :=
      { objects := #[.instance ucrhAppCls [("progressToVisible", .f32 p), ("metadata", mv)]] }
    let metaStr := match md with | none => "null" | some s => s
    let metaHash : UInt32 := match md with | none => 0 | some s => hp.strHash s
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 15 ContentStatus_Appearing_toString_prog
        (ucrhInitState [(0, .heapRef 0)] hp jhPop) =
        some (.str ("Appearing(progressToVisible=" ++ hp.formatFloat p ++ ", metadata=" ++ metaStr ++ ")"), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 30 ContentStatus_Appearing_hashCode_prog
        (ucrhInitState [(0, .heapRef 0)] hp jhPop) =
        some (.i32 (ucrhFloatHash p * 31 + metaHash), endSt)) := by
  refine ⟨?_, ?_⟩
  · have hts : ∃ endSt,
        Jvm.runJvmRes ucrhHooks0 15 ContentStatus_Appearing_toString_prog
          (ucrhInitState [(0, .heapRef 0)] hp
            { objects := #[.instance ucrhAppCls [("progressToVisible", .f32 p), ("metadata", ucrhOptStrVal md)]] }) =
        some (.str ("Appearing(progressToVisible=" ++
          (hp.formatFloat p ++ (", metadata=" ++ ((match md with | none => "null" | some s => s) ++ ")")))), endSt) := by
      cases md <;> (dsimp only [ucrhOptStrVal, ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove)
    simpa [String.append_assoc] using hts
  · cases md <;> (dsimp only [ucrhOptStrVal, ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove)

private def ucrhEqLocs2 : Nat → UcrhVal :=
  Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 0)) 1 (.heapRef 1)) 2 (.heapRef 1)

private theorem ucrh_appearing_equals_step_0_to_18 (p1 p2 : Float32) (m1 m2 : Option String)
    (hp : UcrhHeap) (f : Nat) :
    let jh : Jvm.JvmHeap UcrhExt :=
      { objects := #[
          .instance ucrhAppCls [("progressToVisible", .f32 p1), ("metadata", ucrhOptStrVal m1)],
          .instance ucrhAppCls [("progressToVisible", .f32 p2), ("metadata", ucrhOptStrVal m2)]
        ] }
    Jvm.runJvmResFast ucrhHooks0 (f + 14) ContentStatus_Appearing_equals_prog 0
      ContentStatus_Appearing_equals_prog (ucrhInitState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
    Jvm.runJvmResFast ucrhHooks0 f ContentStatus_Appearing_equals_prog 18
      (ContentStatus_Appearing_equals_prog.drop 18)
      ⟨18, [.i32 (ucrhFloatCompare p1 p2)], ucrhEqLocs2, jh, hp⟩ := by
  dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl, ucrhEqLocs2]
  jvm_rfl

private theorem ucrh_appearing_equals_step_18_to_26 (p1 p2 : Float32) (s1 s2 : String)
    (hp : UcrhHeap) (f : Nat) :
    let jh : Jvm.JvmHeap UcrhExt :=
      { objects := #[
          .instance ucrhAppCls [("progressToVisible", .f32 p1), ("metadata", .str s1)],
          .instance ucrhAppCls [("progressToVisible", .f32 p2), ("metadata", .str s2)]
        ] }
    Jvm.runJvmResFast ucrhHooks0 (f + 6) ContentStatus_Appearing_equals_prog 18
      (ContentStatus_Appearing_equals_prog.drop 18)
      ⟨18, [.i32 0], ucrhEqLocs2, jh, hp⟩ =
    Jvm.runJvmResFast ucrhHooks0 f ContentStatus_Appearing_equals_prog 26
      (ContentStatus_Appearing_equals_prog.drop 26)
      ⟨26, [.bool (s1 == s2)], ucrhEqLocs2, jh, hp⟩ := by
  dsimp only [ucrhEqLocs2]
  jvm_rfl

private theorem ucrh_appearing_equals_step_18_eq (p1 p2 : Float32) (m1 m2 : Option String)
    (hp : UcrhHeap) (hfc : (ucrhFloatCompare p1 p2 == 0) = true) :
    let jh : Jvm.JvmHeap UcrhExt :=
      { objects := #[
          .instance ucrhAppCls [("progressToVisible", .f32 p1), ("metadata", ucrhOptStrVal m1)],
          .instance ucrhAppCls [("progressToVisible", .f32 p2), ("metadata", ucrhOptStrVal m2)]
        ] }
    ∃ endSt,
      Jvm.runJvmResFast ucrhHooks0 20 ContentStatus_Appearing_equals_prog 18
        (ContentStatus_Appearing_equals_prog.drop 18)
        ⟨18, [.i32 (ucrhFloatCompare p1 p2)], ucrhEqLocs2, jh, hp⟩ =
      some (.i32 (if m1 == m2 then 1 else 0), endSt) := by
  have hzero : ucrhFloatCompare p1 p2 = 0 := eq_of_beq hfc
  rw [hzero]
  cases m1 with
  | none =>
    cases m2 with
    | none =>
      let jh : Jvm.JvmHeap UcrhExt :=
        { objects := #[
            .instance ucrhAppCls [("progressToVisible", .f32 p1), ("metadata", .null)],
            .instance ucrhAppCls [("progressToVisible", .f32 p2), ("metadata", .null)]
          ] }
      exact ⟨⟨30, [.i32 1], ucrhEqLocs2, jh, hp⟩, by dsimp only [ucrhOptStrVal, ucrhEqLocs2]; jvm_rfl⟩
    | some s2 =>
      let jh : Jvm.JvmHeap UcrhExt :=
        { objects := #[
            .instance ucrhAppCls [("progressToVisible", .f32 p1), ("metadata", .null)],
            .instance ucrhAppCls [("progressToVisible", .f32 p2), ("metadata", .str s2)]
          ] }
      exact ⟨⟨28, [.i32 0], ucrhEqLocs2, jh, hp⟩, by dsimp only [ucrhOptStrVal, ucrhEqLocs2]; jvm_rfl⟩
  | some s1 =>
    cases m2 with
    | none =>
      let jh : Jvm.JvmHeap UcrhExt :=
        { objects := #[
            .instance ucrhAppCls [("progressToVisible", .f32 p1), ("metadata", .str s1)],
            .instance ucrhAppCls [("progressToVisible", .f32 p2), ("metadata", .null)]
          ] }
      exact ⟨⟨28, [.i32 0], ucrhEqLocs2, jh, hp⟩, by dsimp only [ucrhOptStrVal, ucrhEqLocs2]; jvm_rfl⟩
    | some s2 =>
      let jh : Jvm.JvmHeap UcrhExt :=
        { objects := #[
            .instance ucrhAppCls [("progressToVisible", .f32 p1), ("metadata", .str s1)],
            .instance ucrhAppCls [("progressToVisible", .f32 p2), ("metadata", .str s2)]
          ] }
      show ∃ endSt,
        Jvm.runJvmResFast ucrhHooks0 20 ContentStatus_Appearing_equals_prog 18
          (ContentStatus_Appearing_equals_prog.drop 18)
          ⟨18, [.i32 0], ucrhEqLocs2, jh, hp⟩ =
        some (.i32 (if (some s1 == some s2) then 1 else 0), endSt)
      rw [show (20 : Nat) = 14 + 6 by rfl, ucrh_appearing_equals_step_18_to_26 p1 p2 s1 s2 hp 14]
      change ∃ endSt,
        Jvm.runJvmResFast ucrhHooks0 14 ContentStatus_Appearing_equals_prog 26
          (ContentStatus_Appearing_equals_prog.drop 26)
          ⟨26, [.bool (s1 == s2)], ucrhEqLocs2, jh, hp⟩ =
        some (.i32 (if (s1 == s2) then 1 else 0), endSt)
      cases (s1 == s2)
      · exact ⟨⟨28, [.i32 0], ucrhEqLocs2, jh, hp⟩, by jvm_rfl⟩
      · exact ⟨⟨30, [.i32 1], ucrhEqLocs2, jh, hp⟩, by jvm_rfl⟩

private theorem ucrh_appearing_equals_step_18_ne (p1 p2 : Float32) (m1 m2 : Option String)
    (hp : UcrhHeap) (hfc : (ucrhFloatCompare p1 p2 == 0) = false) :
    let jh : Jvm.JvmHeap UcrhExt :=
      { objects := #[
          .instance ucrhAppCls [("progressToVisible", .f32 p1), ("metadata", ucrhOptStrVal m1)],
          .instance ucrhAppCls [("progressToVisible", .f32 p2), ("metadata", ucrhOptStrVal m2)]
        ] }
    ∃ endSt,
      Jvm.runJvmResFast ucrhHooks0 20 ContentStatus_Appearing_equals_prog 18
        (ContentStatus_Appearing_equals_prog.drop 18)
        ⟨18, [.i32 (ucrhFloatCompare p1 p2)], ucrhEqLocs2, jh, hp⟩ =
      some (.i32 0, endSt) := by
  have hd18 : ContentStatus_Appearing_equals_prog.drop 18 =
      .ifeq 21 :: ContentStatus_Appearing_equals_prog.drop 19 := rfl
  let jh : Jvm.JvmHeap UcrhExt :=
    { objects := #[
        .instance ucrhAppCls [("progressToVisible", .f32 p1), ("metadata", ucrhOptStrVal m1)],
        .instance ucrhAppCls [("progressToVisible", .f32 p2), ("metadata", ucrhOptStrVal m2)]
      ] }
  have hstep : Jvm.runJvmResFast ucrhHooks0 20 ContentStatus_Appearing_equals_prog 18
      (ContentStatus_Appearing_equals_prog.drop 18)
      ⟨18, [.i32 (ucrhFloatCompare p1 p2)], ucrhEqLocs2, jh, hp⟩ =
    Jvm.runJvmResFast ucrhHooks0 19 ContentStatus_Appearing_equals_prog 19
      (ContentStatus_Appearing_equals_prog.drop 19)
      ⟨19, [], ucrhEqLocs2, jh, hp⟩ := by
    rw [hd18, ucrh_resFast_step_ifeq]
    simp only [hfc, Bool.false_eq_true, ↓reduceIte]
  exact ⟨⟨20, [.i32 0], ucrhEqLocs2, jh, hp⟩, by rw [hstep]; jvm_rfl⟩

theorem contentStatus_appearing_equals_equiv (p1 p2 : Float32) (m1 m2 : Option String) (hp : UcrhHeap) :
    let jh : Jvm.JvmHeap UcrhExt :=
      { objects := #[
          .instance ucrhAppCls [("progressToVisible", .f32 p1), ("metadata", ucrhOptStrVal m1)],
          .instance ucrhAppCls [("progressToVisible", .f32 p2), ("metadata", ucrhOptStrVal m2)]
        ] }
    let eqFields : Bool := (ucrhFloatCompare p1 p2 == 0) && (m1 == m2)
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 35 ContentStatus_Appearing_equals_prog
        (ucrhInitState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) = some (.i32 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 35 ContentStatus_Appearing_equals_prog
        (ucrhInitState [(0, .heapRef 0), (1, .null)] hp jh) = some (.i32 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 34 ContentStatus_Appearing_equals_prog
        (ucrhInitState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 (if eqFields then 1 else 0), endSt)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove
  · dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove
  · suffices hfast : ∃ endSt,
        Jvm.runJvmResFast ucrhHooks0 34 ContentStatus_Appearing_equals_prog 0
          ContentStatus_Appearing_equals_prog
          (ucrhInitState [(0, .heapRef 0), (1, .heapRef 1)] hp
            { objects := #[
                .instance ucrhAppCls [("progressToVisible", .f32 p1), ("metadata", ucrhOptStrVal m1)],
                .instance ucrhAppCls [("progressToVisible", .f32 p2), ("metadata", ucrhOptStrVal m2)]
              ] }) =
        some (.i32 (if ((ucrhFloatCompare p1 p2 == 0) && (m1 == m2)) then 1 else 0), endSt) by
      obtain ⟨endSt, h⟩ := hfast
      exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h⟩
    rw [show (34 : Nat) = 20 + 14 by rfl, ucrh_appearing_equals_step_0_to_18 p1 p2 m1 m2 hp 20]
    cases hfc : (ucrhFloatCompare p1 p2 == 0)
    · simpa using ucrh_appearing_equals_step_18_ne p1 p2 m1 m2 hp hfc
    · simpa using ucrh_appearing_equals_step_18_eq p1 p2 m1 m2 hp hfc

/-! ### 4. `ContentStatus$Disappearing` (11 programs) -/

private def ucrhDisCls : String := "com/alexvanyo/composelife/ui/util/ContentStatus$Disappearing"

theorem contentStatus_disappearing_basic_equiv (p : Float32) (md : Option String) (hp : UcrhHeap) :
    let mv := ucrhOptStrVal md
    let jhEmpty : Jvm.JvmHeap UcrhExt := { objects := #[.instance ucrhDisCls []] }
    let jhPop : Jvm.JvmHeap UcrhExt :=
      { objects := #[.instance ucrhDisCls [("progressToNotVisible", .f32 p), ("metadata", mv)]] }
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 10 ContentStatus_Disappearing_clinit_prog
        (ucrhInitState [] hp {}) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 15 ContentStatus_Disappearing_init_prog
        (ucrhInitState [(0, .heapRef 0), (1, .f32 p), (2, mv)] hp jhEmpty) =
        some (.unit, endSt) ∧
      ucrhGetField? endSt.jvmHeap 0 "progressToNotVisible" = some (.f32 p) ∧
      ucrhGetField? endSt.jvmHeap 0 "metadata" = some mv) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 10 ContentStatus_Disappearing_getProgressToNotVisible_prog
        (ucrhInitState [(0, .heapRef 0)] hp jhPop) = some (.f32 p, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 10 ContentStatus_Disappearing_getMetadata_prog
        (ucrhInitState [(0, .heapRef 0)] hp jhPop) = some (mv, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 10 ContentStatus_Disappearing_component1_prog
        (ucrhInitState [(0, .heapRef 0)] hp jhPop) = some (.f32 p, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 10 ContentStatus_Disappearing_component2_prog
        (ucrhInitState [(0, .heapRef 0)] hp jhPop) = some (mv, endSt)) := by
  dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem contentStatus_disappearing_copy_equiv (p1 p2 : Float32) (m1 m2 : Option String)
    (useDefP useDefM : Bool) (hp : UcrhHeap) :
    let mv1 := ucrhOptStrVal m1
    let mv2 := ucrhOptStrVal m2
    let jhPop : Jvm.JvmHeap UcrhExt :=
      { objects := #[.instance ucrhDisCls [("progressToNotVisible", .f32 p1), ("metadata", mv1)]] }
    let mask : UInt32 := (if useDefP then 1 else 0) + (if useDefM then 2 else 0)
    let expP : Float32 := if useDefP then p1 else p2
    let expM : UcrhVal := if useDefM then mv1 else mv2
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 15 ContentStatus_Disappearing_copy_prog
        (ucrhInitState [(0, .heapRef 0), (1, .f32 p2), (2, mv2)] hp jhPop) =
        some (.heapRef 1, endSt) ∧
      ucrhGetField? endSt.jvmHeap 1 "progressToNotVisible" = some (.f32 p2) ∧
      ucrhGetField? endSt.jvmHeap 1 "metadata" = some mv2) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks1 30 ContentStatus_Disappearing_copy_default_prog
        (ucrhInitState [(0, .heapRef 0), (1, .f32 p2), (2, mv2), (3, .i32 mask), (4, .null)] hp jhPop) =
        some (.heapRef 1, endSt) ∧
      ucrhGetField? endSt.jvmHeap 1 "progressToNotVisible" = some (.f32 expP) ∧
      ucrhGetField? endSt.jvmHeap 1 "metadata" = some expM) := by
  refine ⟨?_, ?_⟩
  · dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove
  · cases useDefP <;> cases useDefM <;> (dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove)

theorem contentStatus_disappearing_toString_hashCode_equiv (p : Float32) (md : Option String) (hp : UcrhHeap) :
    let mv := ucrhOptStrVal md
    let jhPop : Jvm.JvmHeap UcrhExt :=
      { objects := #[.instance ucrhDisCls [("progressToNotVisible", .f32 p), ("metadata", mv)]] }
    let metaStr := match md with | none => "null" | some s => s
    let metaHash : UInt32 := match md with | none => 0 | some s => hp.strHash s
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 15 ContentStatus_Disappearing_toString_prog
        (ucrhInitState [(0, .heapRef 0)] hp jhPop) =
        some (.str ("Disappearing(progressToNotVisible=" ++ hp.formatFloat p ++ ", metadata=" ++ metaStr ++ ")"), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 30 ContentStatus_Disappearing_hashCode_prog
        (ucrhInitState [(0, .heapRef 0)] hp jhPop) =
        some (.i32 (ucrhFloatHash p * 31 + metaHash), endSt)) := by
  refine ⟨?_, ?_⟩
  · have hts : ∃ endSt,
        Jvm.runJvmRes ucrhHooks0 15 ContentStatus_Disappearing_toString_prog
          (ucrhInitState [(0, .heapRef 0)] hp
            { objects := #[.instance ucrhDisCls [("progressToNotVisible", .f32 p), ("metadata", ucrhOptStrVal md)]] }) =
        some (.str ("Disappearing(progressToNotVisible=" ++
          (hp.formatFloat p ++ (", metadata=" ++ ((match md with | none => "null" | some s => s) ++ ")")))), endSt) := by
      cases md <;> (dsimp only [ucrhOptStrVal, ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove)
    simpa [String.append_assoc] using hts
  · cases md <;> (dsimp only [ucrhOptStrVal, ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove)

private theorem ucrh_disappearing_equals_step_0_to_18 (p1 p2 : Float32) (m1 m2 : Option String)
    (hp : UcrhHeap) (f : Nat) :
    let jh : Jvm.JvmHeap UcrhExt :=
      { objects := #[
          .instance ucrhDisCls [("progressToNotVisible", .f32 p1), ("metadata", ucrhOptStrVal m1)],
          .instance ucrhDisCls [("progressToNotVisible", .f32 p2), ("metadata", ucrhOptStrVal m2)]
        ] }
    Jvm.runJvmResFast ucrhHooks0 (f + 14) ContentStatus_Disappearing_equals_prog 0
      ContentStatus_Disappearing_equals_prog (ucrhInitState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
    Jvm.runJvmResFast ucrhHooks0 f ContentStatus_Disappearing_equals_prog 18
      (ContentStatus_Disappearing_equals_prog.drop 18)
      ⟨18, [.i32 (ucrhFloatCompare p1 p2)], ucrhEqLocs2, jh, hp⟩ := by
  dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl, ucrhEqLocs2]
  jvm_rfl

private theorem ucrh_disappearing_equals_step_18_to_26 (p1 p2 : Float32) (s1 s2 : String)
    (hp : UcrhHeap) (f : Nat) :
    let jh : Jvm.JvmHeap UcrhExt :=
      { objects := #[
          .instance ucrhDisCls [("progressToNotVisible", .f32 p1), ("metadata", .str s1)],
          .instance ucrhDisCls [("progressToNotVisible", .f32 p2), ("metadata", .str s2)]
        ] }
    Jvm.runJvmResFast ucrhHooks0 (f + 6) ContentStatus_Disappearing_equals_prog 18
      (ContentStatus_Disappearing_equals_prog.drop 18)
      ⟨18, [.i32 0], ucrhEqLocs2, jh, hp⟩ =
    Jvm.runJvmResFast ucrhHooks0 f ContentStatus_Disappearing_equals_prog 26
      (ContentStatus_Disappearing_equals_prog.drop 26)
      ⟨26, [.bool (s1 == s2)], ucrhEqLocs2, jh, hp⟩ := by
  dsimp only [ucrhEqLocs2]
  jvm_rfl

private theorem ucrh_disappearing_equals_step_18_eq (p1 p2 : Float32) (m1 m2 : Option String)
    (hp : UcrhHeap) (hfc : (ucrhFloatCompare p1 p2 == 0) = true) :
    let jh : Jvm.JvmHeap UcrhExt :=
      { objects := #[
          .instance ucrhDisCls [("progressToNotVisible", .f32 p1), ("metadata", ucrhOptStrVal m1)],
          .instance ucrhDisCls [("progressToNotVisible", .f32 p2), ("metadata", ucrhOptStrVal m2)]
        ] }
    ∃ endSt,
      Jvm.runJvmResFast ucrhHooks0 20 ContentStatus_Disappearing_equals_prog 18
        (ContentStatus_Disappearing_equals_prog.drop 18)
        ⟨18, [.i32 (ucrhFloatCompare p1 p2)], ucrhEqLocs2, jh, hp⟩ =
      some (.i32 (if m1 == m2 then 1 else 0), endSt) := by
  have hzero : ucrhFloatCompare p1 p2 = 0 := eq_of_beq hfc
  rw [hzero]
  cases m1 with
  | none =>
    cases m2 with
    | none =>
      let jh : Jvm.JvmHeap UcrhExt :=
        { objects := #[
            .instance ucrhDisCls [("progressToNotVisible", .f32 p1), ("metadata", .null)],
            .instance ucrhDisCls [("progressToNotVisible", .f32 p2), ("metadata", .null)]
          ] }
      exact ⟨⟨30, [.i32 1], ucrhEqLocs2, jh, hp⟩, by dsimp only [ucrhOptStrVal, ucrhEqLocs2]; jvm_rfl⟩
    | some s2 =>
      let jh : Jvm.JvmHeap UcrhExt :=
        { objects := #[
            .instance ucrhDisCls [("progressToNotVisible", .f32 p1), ("metadata", .null)],
            .instance ucrhDisCls [("progressToNotVisible", .f32 p2), ("metadata", .str s2)]
          ] }
      exact ⟨⟨28, [.i32 0], ucrhEqLocs2, jh, hp⟩, by dsimp only [ucrhOptStrVal, ucrhEqLocs2]; jvm_rfl⟩
  | some s1 =>
    cases m2 with
    | none =>
      let jh : Jvm.JvmHeap UcrhExt :=
        { objects := #[
            .instance ucrhDisCls [("progressToNotVisible", .f32 p1), ("metadata", .str s1)],
            .instance ucrhDisCls [("progressToNotVisible", .f32 p2), ("metadata", .null)]
          ] }
      exact ⟨⟨28, [.i32 0], ucrhEqLocs2, jh, hp⟩, by dsimp only [ucrhOptStrVal, ucrhEqLocs2]; jvm_rfl⟩
    | some s2 =>
      let jh : Jvm.JvmHeap UcrhExt :=
        { objects := #[
            .instance ucrhDisCls [("progressToNotVisible", .f32 p1), ("metadata", .str s1)],
            .instance ucrhDisCls [("progressToNotVisible", .f32 p2), ("metadata", .str s2)]
          ] }
      show ∃ endSt,
        Jvm.runJvmResFast ucrhHooks0 20 ContentStatus_Disappearing_equals_prog 18
          (ContentStatus_Disappearing_equals_prog.drop 18)
          ⟨18, [.i32 0], ucrhEqLocs2, jh, hp⟩ =
        some (.i32 (if (some s1 == some s2) then 1 else 0), endSt)
      rw [show (20 : Nat) = 14 + 6 by rfl, ucrh_disappearing_equals_step_18_to_26 p1 p2 s1 s2 hp 14]
      change ∃ endSt,
        Jvm.runJvmResFast ucrhHooks0 14 ContentStatus_Disappearing_equals_prog 26
          (ContentStatus_Disappearing_equals_prog.drop 26)
          ⟨26, [.bool (s1 == s2)], ucrhEqLocs2, jh, hp⟩ =
        some (.i32 (if (s1 == s2) then 1 else 0), endSt)
      cases (s1 == s2)
      · exact ⟨⟨28, [.i32 0], ucrhEqLocs2, jh, hp⟩, by jvm_rfl⟩
      · exact ⟨⟨30, [.i32 1], ucrhEqLocs2, jh, hp⟩, by jvm_rfl⟩

private theorem ucrh_disappearing_equals_step_18_ne (p1 p2 : Float32) (m1 m2 : Option String)
    (hp : UcrhHeap) (hfc : (ucrhFloatCompare p1 p2 == 0) = false) :
    let jh : Jvm.JvmHeap UcrhExt :=
      { objects := #[
          .instance ucrhDisCls [("progressToNotVisible", .f32 p1), ("metadata", ucrhOptStrVal m1)],
          .instance ucrhDisCls [("progressToNotVisible", .f32 p2), ("metadata", ucrhOptStrVal m2)]
        ] }
    ∃ endSt,
      Jvm.runJvmResFast ucrhHooks0 20 ContentStatus_Disappearing_equals_prog 18
        (ContentStatus_Disappearing_equals_prog.drop 18)
        ⟨18, [.i32 (ucrhFloatCompare p1 p2)], ucrhEqLocs2, jh, hp⟩ =
      some (.i32 0, endSt) := by
  have hd18 : ContentStatus_Disappearing_equals_prog.drop 18 =
      .ifeq 21 :: ContentStatus_Disappearing_equals_prog.drop 19 := rfl
  let jh : Jvm.JvmHeap UcrhExt :=
    { objects := #[
        .instance ucrhDisCls [("progressToNotVisible", .f32 p1), ("metadata", ucrhOptStrVal m1)],
        .instance ucrhDisCls [("progressToNotVisible", .f32 p2), ("metadata", ucrhOptStrVal m2)]
      ] }
  have hstep : Jvm.runJvmResFast ucrhHooks0 20 ContentStatus_Disappearing_equals_prog 18
      (ContentStatus_Disappearing_equals_prog.drop 18)
      ⟨18, [.i32 (ucrhFloatCompare p1 p2)], ucrhEqLocs2, jh, hp⟩ =
    Jvm.runJvmResFast ucrhHooks0 19 ContentStatus_Disappearing_equals_prog 19
      (ContentStatus_Disappearing_equals_prog.drop 19)
      ⟨19, [], ucrhEqLocs2, jh, hp⟩ := by
    rw [hd18, ucrh_resFast_step_ifeq]
    simp only [hfc, Bool.false_eq_true, ↓reduceIte]
  exact ⟨⟨20, [.i32 0], ucrhEqLocs2, jh, hp⟩, by rw [hstep]; jvm_rfl⟩

theorem contentStatus_disappearing_equals_equiv (p1 p2 : Float32) (m1 m2 : Option String) (hp : UcrhHeap) :
    let jh : Jvm.JvmHeap UcrhExt :=
      { objects := #[
          .instance ucrhDisCls [("progressToNotVisible", .f32 p1), ("metadata", ucrhOptStrVal m1)],
          .instance ucrhDisCls [("progressToNotVisible", .f32 p2), ("metadata", ucrhOptStrVal m2)]
        ] }
    let eqFields : Bool := (ucrhFloatCompare p1 p2 == 0) && (m1 == m2)
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 35 ContentStatus_Disappearing_equals_prog
        (ucrhInitState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) = some (.i32 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 35 ContentStatus_Disappearing_equals_prog
        (ucrhInitState [(0, .heapRef 0), (1, .null)] hp jh) = some (.i32 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 34 ContentStatus_Disappearing_equals_prog
        (ucrhInitState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 (if eqFields then 1 else 0), endSt)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove
  · dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove
  · suffices hfast : ∃ endSt,
        Jvm.runJvmResFast ucrhHooks0 34 ContentStatus_Disappearing_equals_prog 0
          ContentStatus_Disappearing_equals_prog
          (ucrhInitState [(0, .heapRef 0), (1, .heapRef 1)] hp
            { objects := #[
                .instance ucrhDisCls [("progressToNotVisible", .f32 p1), ("metadata", ucrhOptStrVal m1)],
                .instance ucrhDisCls [("progressToNotVisible", .f32 p2), ("metadata", ucrhOptStrVal m2)]
              ] }) =
        some (.i32 (if ((ucrhFloatCompare p1 p2 == 0) && (m1 == m2)) then 1 else 0), endSt) by
      obtain ⟨endSt, h⟩ := hfast
      exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h⟩
    rw [show (34 : Nat) = 20 + 14 by rfl, ucrh_disappearing_equals_step_0_to_18 p1 p2 m1 m2 hp 20]
    cases hfc : (ucrhFloatCompare p1 p2 == 0)
    · simpa using ucrh_disappearing_equals_step_18_ne p1 p2 m1 m2 hp hfc
    · simpa using ucrh_disappearing_equals_step_18_eq p1 p2 m1 m2 hp hfc

/-! ### 5. `CustomDragGestureDetectorKt$awaitPointerSlopOrCancellation$1` (2 programs) -/

private def ucrhAwaitSlopCls : String :=
  "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt$awaitPointerSlopOrCancellation$1"

theorem customDrag_awaitPointerSlopOrCancellation_cont_equiv
    (initLabel contId : UInt32) (resVal : UcrhVal) (hp : UcrhHeap) :
    let jhEmpty : Jvm.JvmHeap UcrhExt := { objects := #[.instance ucrhAwaitSlopCls []] }
    let jhCont : Jvm.JvmHeap UcrhExt := { objects := #[.instance ucrhAwaitSlopCls [("label", .i32 initLabel)]] }
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 10 CustomDragGestureDetectorKt_awaitPointerSlopOrCancellation_1_init_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp jhEmpty) =
        some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 25 CustomDragGestureDetectorKt_awaitPointerSlopOrCancellation_1_invokeSuspend_prog
        (ucrhInitState [(0, .heapRef 0), (1, resVal)] hp jhCont) =
        some (hp.awaitSlopResult, endSt) ∧
      ucrhGetField? endSt.jvmHeap 0 "result" = some resVal ∧
      ucrhGetField? endSt.jvmHeap 0 "label" = some (.i32 (initLabel ||| 2147483648)) ∧
      endSt.heap.awaitSlopCalls = hp.awaitSlopCalls + 1) := by
  dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ### 6. `CustomDragGestureDetectorKt$detectDragGestures$5` (6 programs) -/

private def ucrhDg5Cls : String :=
  "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt$detectDragGestures$5"

private def ucrhDg5PopHeap (excl : List UInt32) (scopeId : UInt32) (label : UInt32)
    (extraFields : List (String × UcrhVal) := []) : Jvm.JvmHeap UcrhExt :=
  { objects := #[.instance ucrhDg5Cls (
      [("$excludedPointerTypes", .ext (.pointerSet excl)),
       ("$onDragStart", .ext (.callback "onDragStart")),
       ("$onDrag", .ext (.callback "onDrag")),
       ("$onDragCancel", .ext (.callback "onDragCancel")),
       ("$onDragEnd", .ext (.callback "onDragEnd")),
       ("L$0", .ext (.pointerScope scopeId)),
       ("label", .i32 label)] ++ extraFields)] }

theorem customDrag_detectDragGestures_5_init_create_equiv
    (excl : List UInt32) (scopeId contId : UInt32) (hp : UcrhHeap) :
    let jhEmpty : Jvm.JvmHeap UcrhExt := { objects := #[.instance ucrhDg5Cls []] }
    let jhPop := ucrhDg5PopHeap excl scopeId 0
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 30 CustomDragGestureDetectorKt_detectDragGestures_5_init_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.pointerSet excl)),
          (2, .ext (.callback "onDragStart")), (3, .ext (.callback "onDrag")),
          (4, .ext (.callback "onDragCancel")), (5, .ext (.callback "onDragEnd")),
          (6, .ext (.continuation contId))] hp jhEmpty) =
        some (.unit, endSt) ∧
      ucrhGetField? endSt.jvmHeap 0 "$excludedPointerTypes" = some (.ext (.pointerSet excl)) ∧
      ucrhGetField? endSt.jvmHeap 0 "$onDragStart" = some (.ext (.callback "onDragStart")) ∧
      ucrhGetField? endSt.jvmHeap 0 "$onDragEnd" = some (.ext (.callback "onDragEnd"))) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 35 CustomDragGestureDetectorKt_detectDragGestures_5_create_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.pointerScope scopeId)),
          (2, .ext (.continuation contId))] hp jhPop) =
        some (.heapRef 1, endSt) ∧
      ucrhGetField? endSt.jvmHeap 1 "L$0" = some (.ext (.pointerScope scopeId)) ∧
      ucrhGetField? endSt.jvmHeap 1 "$excludedPointerTypes" = some (.ext (.pointerSet excl))) := by
  dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem customDrag_detectDragGestures_5_invoke_and_lambda_equiv
    (excl : List UInt32) (scopeId contId : UInt32) (pid pos posDelta : UInt64) (ptype : UInt32)
    (hp : UcrhHeap) :
    let jhPop := ucrhDg5PopHeap excl scopeId 0
    let hpSusp := { hp with awaitFirstDownSuspends := true }
    let c0 : UcrhPointerChange :=
      { id := pid, ptype := ptype, pos := pos, posChange := posDelta,
        pressed := true, posChanged := true, changedToUp := false, consumed := false }
    let hpLam := { hp with changes := [c0] }
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks1 20 CustomDragGestureDetectorKt_detectDragGestures_5_invoke_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.pointerScope scopeId)),
          (2, .ext (.continuation contId))] hpSusp jhPop) =
        some (.ext .coroutineSuspended, endSt) ∧
      ucrhGetField? endSt.jvmHeap 1 "label" = some (.i32 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks2 20 CustomDragGestureDetectorKt_detectDragGestures_5_invoke_1_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.pointerScope scopeId)),
          (2, .ext (.continuation contId))] hpSusp jhPop) =
        some (.ext .coroutineSuspended, endSt) ∧
      ucrhGetField? endSt.jvmHeap 1 "label" = some (.i32 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 20 CustomDragGestureDetectorKt_detectDragGestures_5_invokeSuspend_lambda_1_prog
        (ucrhInitState [(0, .ext (.callback "onDrag")), (1, .ext (.pointerChangeRef 0))] hpLam {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.dragCalls = hp.dragCalls + 1 ∧
      endSt.heap.lastDragDelta = some posDelta ∧
      (ucrhGetChange? endSt.heap 0).map (·.consumed) = some true) := by
  dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem customDrag_detectDragGestures_5_invokeSuspend_equiv
    (scopeId : UInt32) (pos overSlop : UInt64) (slop : Float32)
    (completed : Bool) (hp : UcrhHeap) :
    let pid : UInt64 := 1
    let cUp : UcrhPointerChange :=
      { id := pid, ptype := 1, pos := pos, posChange := 0,
        pressed := false, posChanged := false, changedToUp := false, consumed := false }
    let cDown : UcrhPointerChange :=
      { id := pid, ptype := 1, pos := pos, posChange := overSlop,
        pressed := true, posChanged := true, changedToUp := false, consumed := false }
    let cConsumed : UcrhPointerChange := { cDown with consumed := true }
    let hp0 := { hp with awaitFirstDownSuspends := true }
    let hp1Up := { hp with changes := [cUp], currentEventChanges := [0] }
    let hp1Down := { hp with
      changes := [cDown], currentEventChanges := [0],
      pointerSlopVal := slop, awaitPointerEventSuspends := true }
    let hp2Slop := { hp with
      changes := [cDown], touchSlopReturn := some overSlop,
      dragSuspends := true }
    let hp3Consumed := { hp with changes := [cConsumed] }
    let jh0 := ucrhDg5PopHeap [] scopeId 0
    let jh1 := ucrhDg5PopHeap [] scopeId 1
    let jh2 : Jvm.JvmHeap UcrhExt :=
      { objects := #[
          .instance ucrhDg5Cls
            [("$excludedPointerTypes", .ext (.pointerSet [])),
             ("$onDragStart", .ext (.callback "onDragStart")),
             ("$onDrag", .ext (.callback "onDrag")),
             ("$onDragCancel", .ext (.callback "onDragCancel")),
             ("$onDragEnd", .ext (.callback "onDragEnd")),
             ("L$0", .ext (.pointerScope scopeId)), ("L$1", .ext (.pointerChangeRef 0)),
             ("L$2", .null), ("L$3", .heapRef 1), ("L$4", .ext (.pointerScope scopeId)),
             ("L$5", .heapRef 2), ("L$6", .heapRef 3), ("J$0", .i64 pid),
             ("I$0", .i32 1), ("F$0", .f32 slop), ("label", .i32 2)],
          .instance "kotlin/jvm/internal/Ref$LongRef" [("element", .i64 0)],
          .instance "kotlin/jvm/internal/Ref$LongRef" [("element", .i64 pid)],
          .instance "com/alexvanyo/composelife/ui/util/TouchSlopDetector" [("orientation", .null)]
        ] }
    let jh3 : Jvm.JvmHeap UcrhExt :=
      { objects := #[
          .instance ucrhDg5Cls
            [("$excludedPointerTypes", .ext (.pointerSet [])),
             ("$onDragStart", .ext (.callback "onDragStart")),
             ("$onDrag", .ext (.callback "onDrag")),
             ("$onDragCancel", .ext (.callback "onDragCancel")),
             ("$onDragEnd", .ext (.callback "onDragEnd")),
             ("L$0", .ext (.pointerScope scopeId)), ("L$1", .ext (.pointerChangeRef 0)),
             ("L$2", .null), ("L$3", .heapRef 1), ("L$4", .ext (.pointerScope scopeId)),
             ("L$5", .heapRef 2), ("L$6", .heapRef 3), ("L$7", .null), ("L$8", .null),
             ("L$9", .ext (.pointerChangeRef 0)), ("J$0", .i64 pid),
             ("I$0", .i32 1), ("F$0", .f32 slop), ("label", .i32 3)],
          .instance "kotlin/jvm/internal/Ref$LongRef" [("element", .i64 0)],
          .instance "kotlin/jvm/internal/Ref$LongRef" [("element", .i64 pid)],
          .instance "com/alexvanyo/composelife/ui/util/TouchSlopDetector" [("orientation", .null)]
        ] }
    let jh4 : Jvm.JvmHeap UcrhExt :=
      { objects := #[
          .instance ucrhDg5Cls
            [("$excludedPointerTypes", .ext (.pointerSet [])),
             ("$onDragStart", .ext (.callback "onDragStart")),
             ("$onDrag", .ext (.callback "onDrag")),
             ("$onDragCancel", .ext (.callback "onDragCancel")),
             ("$onDragEnd", .ext (.callback "onDragEnd")),
             ("L$0", .ext (.pointerScope scopeId)), ("L$1", .null), ("L$2", .null),
             ("L$3", .null), ("label", .i32 4)]
        ] }
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 40 CustomDragGestureDetectorKt_detectDragGestures_5_invokeSuspend_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      ucrhGetField? endSt.jvmHeap 0 "label" = some (.i32 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 80 CustomDragGestureDetectorKt_detectDragGestures_5_invokeSuspend_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.pointerChangeRef 0))] hp1Up jh1) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.dragStartCalls = hp.dragStartCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 140 CustomDragGestureDetectorKt_detectDragGestures_5_invokeSuspend_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.pointerChangeRef 0))] hp1Down jh1) =
        some (.ext .coroutineSuspended, endSt) ∧
      ucrhGetField? endSt.jvmHeap 0 "label" = some (.i32 2)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 220 CustomDragGestureDetectorKt_detectDragGestures_5_invokeSuspend_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.pointerEvent [0]))] hp2Slop jh2) =
        some (.ext .coroutineSuspended, endSt) ∧
      ucrhGetField? endSt.jvmHeap 0 "label" = some (.i32 4) ∧
      endSt.heap.dragStartCalls = hp.dragStartCalls + 1 ∧
      endSt.heap.lastDragStartPos = some pos ∧
      endSt.heap.dragCalls = hp.dragCalls + 1 ∧
      endSt.heap.lastDragDelta = some overSlop) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 90 CustomDragGestureDetectorKt_detectDragGestures_5_invokeSuspend_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.pointerEvent []))] hp3Consumed jh3) =
        some (.ext .unitObj, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 60 CustomDragGestureDetectorKt_detectDragGestures_5_invokeSuspend_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.boxedBool completed))] hp jh4) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.dragEndCalls = (if completed then hp.dragEndCalls + 1 else hp.dragEndCalls) ∧
      endSt.heap.dragCancelCalls = (if completed then hp.dragCancelCalls else hp.dragCancelCalls + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove
  · dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove
  · dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove
  · dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove
  · dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove
  · cases completed <;> (dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove)

/-! ### 7. `CustomTransformGestureDetectorKt$detectTransformGestures$4` (5 programs) -/

private def ucrhTg4Cls : String :=
  "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt$detectTransformGestures$4"

private def ucrhTg4PopHeap (excl : List UInt32) (panZoomLock : Bool) (scopeId : UInt32)
    (label : UInt32) (extraFields : List (String × UcrhVal) := []) : Jvm.JvmHeap UcrhExt :=
  { objects := #[.instance ucrhTg4Cls (
      [("$excludedPointerTypes", .ext (.pointerSet excl)),
       ("$panZoomLock", .i32 (if panZoomLock then 1 else 0)),
       ("$onGestureStart", .ext (.callback "onGestureStart")),
       ("$onGesture", .ext (.callback "onGesture")),
       ("$onGestureEnd", .ext (.callback "onGestureEnd")),
       ("L$0", .ext (.pointerScope scopeId)),
       ("label", .i32 label)] ++ extraFields)] }

theorem customTransform_detectTransformGestures_4_init_create_equiv
    (excl : List UInt32) (panZoomLock : Bool) (scopeId contId : UInt32) (hp : UcrhHeap) :
    let jhEmpty : Jvm.JvmHeap UcrhExt := { objects := #[.instance ucrhTg4Cls []] }
    let jhPop := ucrhTg4PopHeap excl panZoomLock scopeId 0
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 30 CustomTransformGestureDetectorKt_detectTransformGestures_4_init_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.pointerSet excl)),
          (2, .i32 (if panZoomLock then 1 else 0)), (3, .ext (.callback "onGestureStart")),
          (4, .ext (.callback "onGesture")), (5, .ext (.callback "onGestureEnd")),
          (6, .ext (.continuation contId))] hp jhEmpty) =
        some (.unit, endSt) ∧
      ucrhGetField? endSt.jvmHeap 0 "$excludedPointerTypes" = some (.ext (.pointerSet excl)) ∧
      ucrhGetField? endSt.jvmHeap 0 "$panZoomLock" = some (.i32 (if panZoomLock then 1 else 0)) ∧
      ucrhGetField? endSt.jvmHeap 0 "$onGestureEnd" = some (.ext (.callback "onGestureEnd"))) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 35 CustomTransformGestureDetectorKt_detectTransformGestures_4_create_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.pointerScope scopeId)),
          (2, .ext (.continuation contId))] hp jhPop) =
        some (.heapRef 1, endSt) ∧
      ucrhGetField? endSt.jvmHeap 1 "L$0" = some (.ext (.pointerScope scopeId)) ∧
      ucrhGetField? endSt.jvmHeap 1 "$panZoomLock" = some (.i32 (if panZoomLock then 1 else 0))) := by
  cases panZoomLock <;>
    (dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove)

theorem customTransform_detectTransformGestures_4_invoke_equiv
    (excl : List UInt32) (panZoomLock : Bool) (scopeId contId : UInt32) (hp : UcrhHeap) :
    let jhPop := ucrhTg4PopHeap excl panZoomLock scopeId 0
    let hpSusp := { hp with awaitFirstDownSuspends := true }
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks1 20 CustomTransformGestureDetectorKt_detectTransformGestures_4_invoke_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.pointerScope scopeId)),
          (2, .ext (.continuation contId))] hpSusp jhPop) =
        some (.ext .coroutineSuspended, endSt) ∧
      ucrhGetField? endSt.jvmHeap 1 "label" = some (.i32 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks2 20 CustomTransformGestureDetectorKt_detectTransformGestures_4_invoke_1_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.pointerScope scopeId)),
          (2, .ext (.continuation contId))] hpSusp jhPop) =
        some (.ext .coroutineSuspended, endSt) ∧
      ucrhGetField? endSt.jvmHeap 1 "label" = some (.i32 1)) := by
  dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem customTransform_detectTransformGestures_4_invokeSuspend_equiv
    (scopeId : UInt32) (rot zm touchSlop : Float32) (pan : UInt64)
    (pastTouchSlop lockedToPanZoom panZoomLock : Bool) (hp : UcrhHeap) :
    let cCanceled : UcrhPointerChange :=
      { id := 1, ptype := 1, pos := 0, posChange := 0,
        pressed := true, posChanged := true, changedToUp := false, consumed := true }
    let hp0 := { hp with viewTouchSlop := touchSlop, awaitFirstDownSuspends := true }
    let hp1 := { hp with awaitPointerEventSuspends := true }
    let hp2 := { hp with changes := [cCanceled], arrayListElems := [], iterators := [] }
    let spilled : List (String × UcrhVal) :=
      [("F$0", .f32 rot), ("F$1", .f32 zm), ("J$0", .i64 pan),
       ("I$0", .i32 (if pastTouchSlop then 1 else 0)),
       ("F$2", .f32 touchSlop), ("I$1", .i32 (if lockedToPanZoom then 1 else 0))]
    let jh0 := ucrhTg4PopHeap [] panZoomLock scopeId 0
    let jh1 := ucrhTg4PopHeap [] panZoomLock scopeId 1 spilled
    let jh2 := ucrhTg4PopHeap [] panZoomLock scopeId 2 spilled
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 80 CustomTransformGestureDetectorKt_detectTransformGestures_4_invokeSuspend_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      ucrhGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
      ucrhGetField? endSt.jvmHeap 0 "F$2" = some (.f32 touchSlop)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 80 CustomTransformGestureDetectorKt_detectTransformGestures_4_invokeSuspend_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp1 jh1) =
        some (.ext .coroutineSuspended, endSt) ∧
      ucrhGetField? endSt.jvmHeap 0 "label" = some (.i32 2)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 200 CustomTransformGestureDetectorKt_detectTransformGestures_4_invokeSuspend_prog
        (ucrhInitState [(0, .heapRef 0), (1, .ext (.pointerEvent [0]))] hp2 jh2) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.gestureEndCalls = (if pastTouchSlop then hp.gestureEndCalls + 1 else hp.gestureEndCalls)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove
  · dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove
  · cases pastTouchSlop <;> (dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove)

/-! ### 8. `ReportDrawn_nonAndroidKt` (2 programs) -/

theorem reportDrawn_nonAndroid_equiv (changed : UInt32) (shouldExec traceActive hasScope : Bool)
    (hp : UcrhHeap) :
    let hp' :=
      { hp with
        composerShouldExecute := shouldExec,
        composerTraceInProgress := traceActive,
        composerHasUpdateScope := hasScope }
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 60 ReportDrawn_nonAndroidKt_ReportDrawn_prog
        (ucrhInitState [(0, .ext .composer), (1, .i32 0)] hp' {}) =
        some (.unit, endSt) ∧
      endSt.heap.composerSkipCount = (if shouldExec then hp.composerSkipCount else hp.composerSkipCount + 1) ∧
      endSt.heap.composerTraceStartCount =
        (if shouldExec && traceActive then hp.composerTraceStartCount + 1 else hp.composerTraceStartCount) ∧
      endSt.heap.composerTraceEndCount =
        (if shouldExec && traceActive then hp.composerTraceEndCount + 1 else hp.composerTraceEndCount) ∧
      endSt.heap.updateScopeChanged = (if hasScope then some 0 else hp.updateScopeChanged)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 20 ReportDrawn_nonAndroidKt_ReportDrawn_lambda_0_prog
        (ucrhInitState [(0, .i32 changed), (1, .ext .composer), (2, .i32 0)] hp {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.reportDrawnCalls = hp.reportDrawnCalls + 1 ∧
      endSt.heap.lastReportDrawnChanged = some (ucrhUpdateChangedFlags (changed ||| 1))) := by
  refine ⟨?_, ?_⟩
  · cases shouldExec <;> cases traceActive <;> cases hasScope <;>
      (dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove)
  · dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]; jvm_prove

/-! ### 9. `TargetState$InProgress$Companion` (3 programs) -/

private def ucrhTsCompCls : String := "com/alexvanyo/composelife/ui/util/TargetState$InProgress$Companion"

theorem targetState_inProgress_companion_equiv (cur prov : String) (progress : Float32) (hp : UcrhHeap) :
    let jhComp : Jvm.JvmHeap UcrhExt := { objects := #[.instance ucrhTsCompCls []] }
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 10 TargetState_InProgress_Companion_init_prog
        (ucrhInitState [(0, .heapRef 0)] hp jhComp) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 10 TargetState_InProgress_Companion_init_1_prog
        (ucrhInitState [(0, .heapRef 0), (1, .null)] hp jhComp) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 20 TargetState_InProgress_Companion_invoke_prog
        (ucrhInitState [(0, .heapRef 0), (1, .str cur), (2, .str prov), (3, .f32 progress)] hp jhComp) =
        some (.heapRef 1, endSt) ∧
      ucrhGetField? endSt.jvmHeap 1 "current" = some (.str cur) ∧
      ucrhGetField? endSt.jvmHeap 1 "provisional" = some (.str prov) ∧
      ucrhGetField? endSt.jvmHeap 1 "progress" = some (.f32 progress) ∧
      ucrhGetField? endSt.jvmHeap 1 "metadata" = some (.ext .unitObj)) := by
  dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ### 10. `WindowInsetsExtensionsKt` (2 programs) -/

theorem windowInsetsExtensions_equiv (allDp : Float32) (hp : UcrhHeap) :
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 15 WindowInsetsExtensionsKt_getZero_prog
        (ucrhInitState [(0, .ext .windowInsetsCompanion)] hp {}) =
        some (.ext (.windowInsets 0 0 0 0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ucrhHooks0 15 WindowInsetsExtensionsKt_WindowInsets_prog
        (ucrhInitState [(0, .f32 allDp)] hp {}) =
        some (.ext (.windowInsetsDp allDp allDp allDp allDp), endSt)) := by
  dsimp only [ucrhInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

end UiCommon.KotlinJvmVerification

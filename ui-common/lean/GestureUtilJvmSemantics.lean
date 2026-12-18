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
import models.GestureAndUtilModel

namespace UiCommon.GestureUtilJvmSemantics

export Jvm (JvmInstr setLocal)

open UiCommon.GestureAndUtilModel

/-- Extension values for `TouchSlopDetector`, `CustomDragGestureDetectorKt`,
    `CustomTransformGestureDetectorKt`, `TrimWhitespace`, `CompositionLocalSharedTransitionScopeKt`,
    and `LayoutDirectionAwareScopeKt`. -/
inductive GestureExt where
  | unitObj
  | coroutineSuspended
  | failureResult
  | offsetCompanion
  | boxedOffset (o : UInt64)
  | orientation (o : GestureOrientation)
  | pointerTypeCompanion
  | boxedPointerType (t : UInt32)
  | pointerTypeSet (xs : List UInt32)
  | pointerChange (c : PointerChange)
  | changeList (xs : List PointerChange)
  | pointerEvent (changes : List PointerChange)
  | viewConfig
  | pointerInputScope (id : Nat)
  | awaitPointerScope
  | passFinal
  | continuation (id : Nat)
  | lambda (tag : String)
  | inputTransform (tag : String)
  | composedInputTransform (first second : GestureExt)
  | textFieldBuffer
  | textChangeList
  | semanticsReceiver
  | keyboardOptions (tag : String)
  | composer
  | compLocal (name : String)
  | animVisScope (id : Nat)
  | sharedTransScope (id : Nat)
  | sharedContentState (parentClip : Option (Option String))
  | clipPath (tag : String)
  | modifier (tag : String)
  | modifierThen (a b : GestureExt)
  | boundsTransform (tag : String)
  | placeholderSizeCompanion
  | placeholderSize (tag : String)
  | overlayClip (tag : String)
  | enterTransition (tag : String)
  | exitTransition (tag : String)
  | resizeModeCompanion
  | resizeMode (tag : String)
  | contentScaleCompanion
  | contentScale (tag : String)
  | alignmentCompanion
  | alignment (tag : String)
  | rectCompanion
  | rect (tag : String)
  | density (tag : String)
  | springSpec (stiffness : Float32) (threshold : String)
  | layoutDir (isRtl : Bool)
  | measureScope (isRtl : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Structured heap state for gesture, text-field, and shared-transition hooks. -/
structure GestureHeap where
  ops : OffsetOps := {}
  atan2Fn : Float → Float → Float := fun _ _ => 0.0
  mouseType : UInt32 := 2
  viewTouchSlop : Float32 := 18.0
  currentEventChanges : List PointerChange := []
  pendingEvents : List (List PointerChange) := []
  suspendAwait : Bool := false
  consumedIds : List UInt64 := []
  consumeOnSlop : Bool := false
  awaitEachGestureCalls : Nat := 0
  lastCallbackTag : Option String := none
  lastSlopOffset : Option UInt64 := none
  bufferText : String := ""
  textRanges : List (UInt32 × UInt32) := []
  isWhitespace : Char → Bool := fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r'
  textReplacements : List (UInt32 × UInt32 × String) := []
  semanticsApplied : Bool := false
  animScopeLocal : Option Nat := none
  sharedScopeLocal : Option Nat := none
  replaceGroups : List UInt32 := []
  deriving Inhabited

abbrev GVal := Jvm.JvmVal GestureExt
abbrev GState := Jvm.JvmState GestureExt GestureHeap

def initGestureJvmState (slots : List (Nat × GVal))
    (hp : GestureHeap := {}) (jh : Jvm.JvmHeap GestureExt := {}) : GState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def gGetField? (jh : Jvm.JvmHeap GestureExt) (addr : Nat) (field : String) : Option GVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

/-- Pack `(start, end)` `UInt32` indices into Compose's 64-bit `TextRange` layout. -/
def packTextRange (startIdx endIdx : UInt32) : UInt64 :=
  (startIdx.toUInt64 <<< 32) ||| (endIdx.toUInt64 &&& 0xFFFFFFFF)

/-- Unpack `(start, end)` from a 64-bit `TextRange`. -/
def unpackTextRangeStart (r : UInt64) : UInt32 := (r >>> 32).toUInt32
def unpackTextRangeEnd (r : UInt64) : UInt32 := (r &&& 0xFFFFFFFF).toUInt32

def textRangeMin (r : UInt64) : UInt32 :=
  let a := unpackTextRangeStart r
  let b := unpackTextRangeEnd r
  if a.toBitVec.slt b.toBitVec then a else b

def textRangeMax (r : UInt64) : UInt32 :=
  let a := unpackTextRangeStart r
  let b := unpackTextRangeEnd r
  if a.toBitVec.slt b.toBitVec then b else a

def textRangeCollapsed (r : UInt64) : Bool :=
  unpackTextRangeStart r == unpackTextRangeEnd r

/-- Substring of a Lean `String` for a `[min, max)` `TextRange`. -/
def stringSliceByRange (s : String) (r : UInt64) : String :=
  let lo := (textRangeMin r).toNat
  let hi := (textRangeMax r).toNat
  String.ofList ((s.toList.drop lo).take (hi - lo))

/-- Extract `TextChangeEntry` list from a `bufferText` and list of `(start, end)` ranges. -/
def buildTextChangeEntries (text : String) (ranges : List (UInt32 × UInt32)) : List TextChangeEntry :=
  ranges.map fun (s, e) =>
    let r := packTextRange s e
    { rangeMin := textRangeMin r
      rangeMax := textRangeMax r
      collapsed := textRangeCollapsed r
      substring := stringSliceByRange text r }

def gestureIsSubtype (sub sup : String) : Bool :=
  Jvm.defaultClassIsSubtypeOf sub sup ||
  (sub == "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt$detectDragGestures$5" &&
    sup == "kotlin/jvm/functions/Function2") ||
  (sub == "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt$detectTransformGestures$4" &&
    sup == "kotlin/jvm/functions/Function2") ||
  (sub == "com/alexvanyo/composelife/ui/util/TrimWhitespace" &&
    sup == "androidx/compose/foundation/text/input/InputTransformation") ||
  (sub == "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt$ParentClip$1" &&
    sup == "androidx/compose/animation/SharedTransitionScope$OverlayClip") ||
  (sub == "com/alexvanyo/composelife/ui/util/LayoutDirectionAwareScopeKt$asLayoutDirectionAwareScope$1" &&
    sup == "com/alexvanyo/composelife/ui/util/LayoutDirectionAwareScope")

/-- Whitelisted extensional equality on `GestureExt`; fails closed (`false`) on opaque handles. -/
def gestureBeqExt : GestureExt → GestureExt → Bool
  | .unitObj, .unitObj => true
  | .coroutineSuspended, .coroutineSuspended => true
  | .offsetCompanion, .offsetCompanion => true
  | .boxedOffset a, .boxedOffset b => a == b
  | .orientation a, .orientation b => a == b
  | .boxedPointerType a, .boxedPointerType b => a == b
  | .layoutDir a, .layoutDir b => a == b
  | .modifier a, .modifier b => a == b
  | _, _ => false

/-- Reference-identity equality (`if_acmpeq`/`if_acmpne`) on whitelisted singleton/enum `GestureExt`
    values (`Orientation`, `COROUTINE_SUSPENDED`, `Unit`, `PointerEvent`); fails closed (`none`) otherwise. -/
def gestureBeqRefExt : GestureExt → GestureExt → Option Bool
  | .orientation a, .orientation b => some (a == b)
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, .unitObj => some false
  | .unitObj, .coroutineSuspended => some false
  | .coroutineSuspended, .pointerEvent _ => some false
  | .pointerEvent _, .coroutineSuspended => some false
  | _, _ => none

/-- Minimal, fail-closed JVM hooks for Wave 1 `:ui-common` gesture & utility classes.
    Intra-module calls (such as `TouchSlopDetector.mainAxis`, `calculateCentroid`, etc.) are intentionally
    not stubbed here; proof modules wrap `gestureBaseHooks` to dispatch directly to the lifted `*_prog`s. -/
def gestureBaseHooks : Jvm.JvmHooks GestureExt GestureHeap where
  beqExt := gestureBeqExt
  beqRefExt := gestureBeqRefExt
  isSubtypeOf := gestureIsSubtype
  checkCast cls v :=
    match cls, v with
    | "java/lang/Iterable", .ext (.changeList _) => some v
    | "java/util/Collection", .ext (.changeList _) => some v
    | "java/util/List", .ext (.changeList _) => some v
    | "androidx/compose/ui/input/pointer/PointerEvent", .ext (.pointerEvent _) => some v
    | "androidx/compose/ui/input/pointer/PointerInputChange", .ext (.pointerChange _) => some v
    | "androidx/compose/foundation/gestures/Orientation", .ext (.orientation _) => some v
    | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => some v
    | "androidx/compose/ui/input/pointer/AwaitPointerEventScope", .ext .awaitPointerScope => some v
    | "kotlin/jvm/functions/Function2", .ext (.lambda _) => some v
    | "java/lang/CharSequence", .str _ => some v
    | "androidx/compose/runtime/CompositionLocal", .ext (.compLocal _) => some v
    | "androidx/compose/animation/AnimatedVisibilityScope", .ext (.animVisScope _) => some v
    | "androidx/compose/animation/SharedTransitionScope", .ext (.sharedTransScope _) => some v
    | "androidx/compose/ui/Modifier", .ext (.modifier _) => some v
    | "androidx/compose/ui/Modifier", .ext (.modifierThen _ _) => some v
    | "androidx/compose/animation/core/FiniteAnimationSpec", .ext (.springSpec _ _) => some v
    | "androidx/compose/animation/SharedTransitionScope$OverlayClip", .ext (.overlayClip _) => some v
    | "androidx/compose/foundation/text/input/InputTransformation", .ext (.inputTransform _) => some v
    | "androidx/compose/foundation/text/input/InputTransformation", .ext (.composedInputTransform _ _) => some v
    | "com/alexvanyo/composelife/ui/util/LayoutDirectionAwareScope", .ext (.measureScope _) => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "androidx/compose/ui/geometry/Offset", "Companion" => some (.ext .offsetCompanion)
    | "androidx/compose/foundation/gestures/Orientation", "Horizontal" => some (.ext (.orientation .horizontal))
    | "androidx/compose/foundation/gestures/Orientation", "Vertical" => some (.ext (.orientation .vertical))
    | "androidx/compose/ui/input/pointer/PointerType", "Companion" => some (.ext .pointerTypeCompanion)
    | "androidx/compose/ui/input/pointer/PointerEventPass", "Final" => some (.ext .passFinal)
    | "androidx/compose/ui/Modifier", "Companion" => some (.ext (.modifier "Modifier"))
    | "androidx/compose/animation/SharedTransitionScope$PlaceholderSize", "Companion" =>
      some (.ext .placeholderSizeCompanion)
    | "androidx/compose/animation/SharedTransitionScope$ResizeMode", "Companion" =>
      some (.ext .resizeModeCompanion)
    | "androidx/compose/ui/layout/ContentScale", "Companion" => some (.ext .contentScaleCompanion)
    | "androidx/compose/ui/Alignment", "Companion" => some (.ext .alignmentCompanion)
    | "androidx/compose/ui/geometry/Rect", "Companion" => some (.ext .rectCompanion)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda bsmArg) :: st.stack })
    else .inr none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "java/util/ArrayList", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/util/ArrayList" _) =>
        let h' := st.jvmHeap.set addr
          (.instance "java/util/ArrayList" [("items", .ext (.changeList []))])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "kotlin/jvm/internal/Ref$LongRef", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlin/jvm/internal/Ref$LongRef" _) =>
        let h' := st.jvmHeap.set addr (.instance "kotlin/jvm/internal/Ref$LongRef" [("element", .i64 0)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt$detectDragGestures$5", "<init>",
        "(Ljava/util/Set;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Lkotlin/coroutines/Continuation;)V",
        _cont :: onEnd :: onCancel :: onDrag :: onStart :: excl :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance c _) =>
        let h' := st.jvmHeap.set addr (.instance c
          [("excluded", excl), ("onStart", onStart), ("onDrag", onDrag), ("onCancel", onCancel), ("onEnd", onEnd)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt$detectTransformGestures$4", "<init>",
        "(Ljava/util/Set;ZLkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function4;Lkotlin/jvm/functions/Function0;Lkotlin/coroutines/Continuation;)V",
        _cont :: onEnd :: onGest :: onStart :: panLock :: excl :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance c _) =>
        let h' := st.jvmHeap.set addr (.instance c
          [("excluded", excl), ("panZoomLock", panLock), ("onStart", onStart), ("onGesture", onGest), ("onEnd", onEnd)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt$awaitPointerSlopOrCancellation$1", "<init>",
        "(Lkotlin/coroutines/Continuation;)V", _cont :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance c _) =>
        let h' := st.jvmHeap.set addr (.instance c [("label", .i32 0), ("result", .ext .unitObj)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "androidx/compose/foundation/text/input/InputTransformation", "applySemantics",
        "(Landroidx/compose/ui/semantics/SemanticsPropertyReceiver;)V",
        .ext .semanticsReceiver :: recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with semanticsApplied := true } })
      else .inr none
    | "androidx/compose/foundation/text/input/InputTransformation", "getKeyboardOptions",
        "()Landroidx/compose/foundation/text/KeyboardOptions;", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
      else .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/geometry/Offset", "minus-MK-Hz9U", "(JJ)J", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.ops.minus va vb) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/geometry/Offset", "plus-MK-Hz9U", "(JJ)J", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.ops.plus va vb) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/geometry/Offset", "div-tuRUvjQ", "(JF)J", s :: a :: rest =>
      match a.asI64?, s.asF32? with
      | some va, some vs => .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.ops.div va vs) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/geometry/Offset", "times-tuRUvjQ", "(JF)J", s :: a :: rest =>
      match a.asI64?, s.asF32? with
      | some va, some vs => .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.ops.times va vs) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/geometry/Offset", "getDistance-impl", "(J)F", a :: rest =>
      match a.asI64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .f32 (st.heap.ops.distance va) :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "constructor-impl", "(J)J", a :: rest =>
      match a.asI64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i64 va :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "box-impl", "(J)Landroidx/compose/ui/geometry/Offset;", a :: rest =>
      match a.asI64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset va) :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "equals-impl0", "(JJ)Z", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .bool (va == vb) :: rest })
      | _, _ => .inr none
    | "java/lang/Math", "abs", "(F)F", a :: rest =>
      match a.asF32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .f32 (float32Abs va) :: rest })
      | none => .inr none
    | "java/lang/Math", "atan2", "(DD)D", b :: a :: rest =>
      match a.asF64?, b.asF64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .f64 (st.heap.atan2Fn va vb) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/unit/Dp", "constructor-impl", "(F)F", a :: rest =>
      match a.asF32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .f32 va :: rest })
      | none => .inr none
    | "androidx/compose/ui/input/pointer/PointerId", "equals-impl0", "(JJ)Z", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .bool (va == vb) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/input/pointer/PointerType", "equals-impl0", "(II)Z", b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .bool (va == vb) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/input/pointer/PointerType", "box-impl", "(I)Landroidx/compose/ui/input/pointer/PointerType;",
        a :: rest =>
      match a.asI32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedPointerType va) :: rest })
      | none => .inr none
    | "androidx/compose/ui/input/pointer/PointerEventKt", "changedToUpIgnoreConsumed",
        "(Landroidx/compose/ui/input/pointer/PointerInputChange;)Z", .ext (.pointerChange c) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool (c.previousPressed && !c.pressed) :: rest })
    | "kotlin/collections/SetsKt", "emptySet", "()Ljava/util/Set;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerTypeSet []) :: rest })
    | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
    | "kotlin/ResultKt", "throwOnFailure", "(Ljava/lang/Object;)V", res :: rest =>
      match res with
      | .ext .failureResult => .inr none
      | _ => .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/coroutines/jvm/internal/SpillingKt", "nullOutSpilledVariable",
        "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | "kotlin/jvm/internal/InlineMarker", "mark", "(I)V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/foundation/gestures/ForEachGestureKt", "awaitEachGesture",
        "(Landroidx/compose/ui/input/pointer/PointerInputScope;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        .ext (.continuation _) :: .heapRef _ :: .ext (.pointerInputScope _) :: rest =>
      let ret : GVal := if st.heap.suspendAwait then .ext .coroutineSuspended else .ext .unitObj
      let hp' := { st.heap with awaitEachGestureCalls := st.heap.awaitEachGestureCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | "androidx/compose/ui/input/pointer/AwaitPointerEventScope", "awaitPointerEvent$default",
        "(Landroidx/compose/ui/input/pointer/AwaitPointerEventScope;Landroidx/compose/ui/input/pointer/PointerEventPass;Lkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
        .null :: .i32 _ :: _cont :: _pass :: .ext .awaitPointerScope :: rest =>
      if st.heap.suspendAwait then
        .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
      else
        match st.heap.pendingEvents with
        | ev :: rem =>
          let hp' := { st.heap with pendingEvents := rem }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerEvent ev) :: rest, heap := hp' })
        | [] => .inr none
    | "androidx/compose/ui/text/TextRange", "getCollapsed-impl", "(J)Z", a :: rest =>
      match a.asI64? with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .bool (textRangeCollapsed r) :: rest })
      | none => .inr none
    | "androidx/compose/ui/text/TextRange", "getMin-impl", "(J)I", a :: rest =>
      match a.asI64? with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .i32 (textRangeMin r) :: rest })
      | none => .inr none
    | "androidx/compose/ui/text/TextRange", "getMax-impl", "(J)I", a :: rest =>
      match a.asI64? with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .i32 (textRangeMax r) :: rest })
      | none => .inr none
    | "androidx/compose/ui/text/TextRangeKt", "substring-FDrldGo",
        "(Ljava/lang/CharSequence;J)Ljava/lang/String;", rVal :: .str text :: rest =>
      match rVal.asI64? with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .str (stringSliceByRange text r) :: rest })
      | none => .inr none
    | "kotlin/text/CharsKt", "isWhitespace", "(C)Z", chVal :: rest =>
      match chVal.asI32? >>= Jvm.utf16UnitToChar? with
      | some ch => .inl (some { st with pc := st.pc + 1, stack := .bool (st.heap.isWhitespace ch) :: rest })
      | none => .inr none
    | "androidx/compose/foundation/text/input/InputTransformationKt", "then",
        "(Landroidx/compose/foundation/text/input/InputTransformation;Landroidx/compose/foundation/text/input/InputTransformation;)Landroidx/compose/foundation/text/input/InputTransformation;",
        b :: a :: rest =>
      match a, b with
      | .ext ea, .ext eb =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.composedInputTransform ea eb) :: rest })
      | .ext ea, .heapRef addr =>
        match st.jvmHeap.get? addr with
        | some (.instance cls _) =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.composedInputTransform ea (.inputTransform cls)) :: rest })
        | _ => .inr none
      | _, _ => .inr none
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart",
        "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V", .str _ :: _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd",
        "(Landroidx/compose/runtime/Composer;)V", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformation",
        "(Landroidx/compose/runtime/Composer;Ljava/lang/String;)V", .str _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | "androidx/compose/runtime/CompositionLocalKt", "compositionLocalOf$default",
        "(Landroidx/compose/runtime/SnapshotMutationPolicy;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)Landroidx/compose/runtime/ProvidableCompositionLocal;",
        .null :: .i32 _ :: .ext (.lambda tag) :: .null :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.compLocal tag) :: rest })
    | "androidx/compose/animation/core/VisibilityThresholdsKt", "getVisibilityThreshold",
        "(Landroidx/compose/ui/geometry/Rect$Companion;)Landroidx/compose/ui/geometry/Rect;",
        .ext .rectCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.rect "VisibilityThreshold") :: rest })
    | "androidx/compose/animation/core/AnimationSpecKt", "spring$default",
        "(FFLjava/lang/Object;ILjava/lang/Object;)Landroidx/compose/animation/core/SpringSpec;",
        .null :: .i32 _ :: .ext (.rect thr) :: stiff :: _damp :: rest =>
      match stiff.asF32? with
      | some sf => .inl (some { st with pc := st.pc + 1, stack := .ext (.springSpec sf thr) :: rest })
      | none => .inr none
    | "androidx/compose/animation/EnterExitTransitionKt", "fadeIn$default",
        "(Landroidx/compose/animation/core/FiniteAnimationSpec;FILjava/lang/Object;)Landroidx/compose/animation/EnterTransition;",
        .null :: .i32 _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.enterTransition "fadeIn") :: rest })
    | "androidx/compose/animation/EnterExitTransitionKt", "fadeOut$default",
        "(Landroidx/compose/animation/core/FiniteAnimationSpec;FILjava/lang/Object;)Landroidx/compose/animation/ExitTransition;",
        .null :: .i32 _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.exitTransition "fadeOut") :: rest })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/geometry/Offset$Companion", "getZero-F1C5BW0", "()J",
        .ext .offsetCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.ops.zero :: rest })
    | "androidx/compose/ui/geometry/Offset$Companion", "getUnspecified-F1C5BW0", "()J",
        .ext .offsetCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.ops.unspecified :: rest })
    | "androidx/compose/ui/input/pointer/PointerInputChange", "getPosition-F1C5BW0", "()J",
        .ext (.pointerChange c) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 c.position :: rest })
    | "androidx/compose/ui/input/pointer/PointerInputChange", "getPreviousPosition-F1C5BW0", "()J",
        .ext (.pointerChange c) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 c.previousPosition :: rest })
    | "androidx/compose/ui/input/pointer/PointerInputChange", "getId-J3iCeTQ", "()J",
        .ext (.pointerChange c) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 c.id :: rest })
    | "androidx/compose/ui/input/pointer/PointerInputChange", "getType-T8wyACA", "()I",
        .ext (.pointerChange c) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 c.pointerType :: rest })
    | "androidx/compose/ui/input/pointer/PointerInputChange", "getPressed", "()Z",
        .ext (.pointerChange c) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool c.pressed :: rest })
    | "androidx/compose/ui/input/pointer/PointerInputChange", "getPreviousPressed", "()Z",
        .ext (.pointerChange c) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool c.previousPressed :: rest })
    | "androidx/compose/ui/input/pointer/PointerInputChange", "isConsumed", "()Z",
        .ext (.pointerChange c) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool (c.consumed || st.heap.consumedIds.contains c.id) :: rest })
    | "androidx/compose/ui/input/pointer/PointerEvent", "getChanges", "()Ljava/util/List;",
        .ext (.pointerEvent cs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.changeList cs) :: rest })
    | "androidx/compose/ui/input/pointer/PointerType$Companion", "getMouse-T8wyACA", "()I",
        .ext .pointerTypeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.mouseType :: rest })
    | "androidx/compose/foundation/text/input/TextFieldBuffer", "getChanges",
        "()Landroidx/compose/foundation/text/input/TextFieldBuffer$ChangeList;",
        .ext .textFieldBuffer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .textChangeList :: rest })
    | "androidx/compose/foundation/text/input/TextFieldBuffer", "asCharSequence",
        "()Ljava/lang/CharSequence;", .ext .textFieldBuffer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str st.heap.bufferText :: rest })
    | "androidx/compose/foundation/text/input/TextFieldBuffer", "replace",
        "(IILjava/lang/CharSequence;)V", .str repl :: hiVal :: loVal :: .ext .textFieldBuffer :: rest =>
      match loVal.asI32?, hiVal.asI32? with
      | some lo, some hi =>
        let hp' := { st.heap with textReplacements := st.heap.textReplacements ++ [(lo, hi, repl)] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "androidx/compose/animation/SharedTransitionScope$SharedContentState", "getParentSharedContentState",
        "()Landroidx/compose/animation/SharedTransitionScope$SharedContentState;",
        .ext (.sharedContentState parentClip) :: rest =>
      let res : GVal :=
        match parentClip with
        | none => .null
        | some clip => .ext (.sharedContentState (some clip))
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | "androidx/compose/animation/SharedTransitionScope$SharedContentState", "getClipPathInOverlay",
        "()Landroidx/compose/ui/graphics/Path;",
        .ext (.sharedContentState (some clip)) :: rest =>
      let res : GVal := match clip with | some p => .ext (.clipPath p) | none => .null
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | "androidx/compose/animation/SharedTransitionScope$PlaceholderSize$Companion", "getContentSize",
        "()Landroidx/compose/animation/SharedTransitionScope$PlaceholderSize;",
        .ext .placeholderSizeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.placeholderSize "ContentSize") :: rest })
    | "androidx/compose/ui/layout/ContentScale$Companion", "getFillWidth",
        "()Landroidx/compose/ui/layout/ContentScale;",
        .ext .contentScaleCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.contentScale "FillWidth") :: rest })
    | "androidx/compose/ui/Alignment$Companion", "getCenter",
        "()Landroidx/compose/ui/Alignment;",
        .ext .alignmentCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.alignment "Center") :: rest })
    | "androidx/compose/animation/SharedTransitionScope$ResizeMode$Companion", "scaleToBounds",
        "(Landroidx/compose/ui/layout/ContentScale;Landroidx/compose/ui/Alignment;)Landroidx/compose/animation/SharedTransitionScope$ResizeMode;",
        .ext (.alignment al) :: .ext (.contentScale cs) :: .ext .resizeModeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.resizeMode (cs ++ ":" ++ al)) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", .ext (.changeList xs) :: rest =>
      let (addr, h') := st.jvmHeap.alloc (.instance "ChangeIter" [("rem", .ext (.changeList xs))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "java/util/Iterator", "hasNext", "()Z", .heapRef addr :: rest =>
      match gGetField? st.jvmHeap addr "rem" with
      | some (.ext (.changeList xs)) =>
        .inl (some { st with pc := st.pc + 1, stack := .bool (!xs.isEmpty) :: rest })
      | _ => .inr none
    | "java/util/Iterator", "next", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "ChangeIter" fields) =>
        match fields.lookup "rem" with
        | some (.ext (.changeList (c :: xs))) =>
          let h' := st.jvmHeap.set addr (.instance "ChangeIter" [("rem", .ext (.changeList xs))])
          .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerChange c) :: rest, jvmHeap := h' })
        | _ => .inr none
      | _ => .inr none
    | "java/util/Set", "contains", "(Ljava/lang/Object;)Z",
        .ext (.boxedPointerType t) :: .ext (.pointerTypeSet xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool (xs.contains t) :: rest })
    | "java/util/Collection", "add", "(Ljava/lang/Object;)Z",
        .ext (.pointerChange c) :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/util/ArrayList" fields) =>
        match fields.lookup "items" with
        | some (.ext (.changeList xs)) =>
          let h' := st.jvmHeap.set addr
            (.instance "java/util/ArrayList" [("items", .ext (.changeList (xs ++ [c])))])
          .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := h' })
        | _ => .inr none
      | _ => .inr none
    | "java/util/Collection", "size", "()I", .ext (.changeList xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat xs.length) :: rest })
    | "java/util/Collection", "size", "()I", .heapRef addr :: rest =>
      match gGetField? st.jvmHeap addr "items" with
      | some (.ext (.changeList xs)) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat xs.length) :: rest })
      | _ => .inr none
    | "java/util/List", "get", "(I)Ljava/lang/Object;", idxVal :: .ext (.changeList xs) :: rest =>
      match idxVal.asI32? with
      | some idx =>
        match xs[idx.toNat]? with
        | some c => .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerChange c) :: rest })
        | none => .inr none
      | none => .inr none
    | "java/util/List", "get", "(I)Ljava/lang/Object;", idxVal :: .heapRef addr :: rest =>
      match idxVal.asI32?, gGetField? st.jvmHeap addr "items" with
      | some idx, some (.ext (.changeList xs)) =>
        match xs[idx.toNat]? with
        | some c => .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerChange c) :: rest })
        | none => .inr none
      | _, _ => .inr none
    | "androidx/compose/ui/platform/ViewConfiguration", "getTouchSlop", "()F", .ext .viewConfig :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 st.heap.viewTouchSlop :: rest })
    | "androidx/compose/ui/input/pointer/AwaitPointerEventScope", "getCurrentEvent",
        "()Landroidx/compose/ui/input/pointer/PointerEvent;", .ext .awaitPointerScope :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerEvent st.heap.currentEventChanges) :: rest })
    | "androidx/compose/ui/input/pointer/AwaitPointerEventScope", "getViewConfiguration",
        "()Landroidx/compose/ui/platform/ViewConfiguration;", .ext .awaitPointerScope :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .viewConfig :: rest })
    | "androidx/compose/ui/input/pointer/AwaitPointerEventScope", "awaitPointerEvent",
        "(Landroidx/compose/ui/input/pointer/PointerEventPass;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext .passFinal :: .ext .awaitPointerScope :: rest =>
      if st.heap.suspendAwait then
        .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
      else
        .inl (some { st with pc := st.pc + 1, stack := .ext (.pointerEvent []) :: rest })
    | "kotlin/jvm/functions/Function2", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.boxedOffset off) :: .ext (.pointerChange c) :: .ext (.lambda tag) :: rest =>
      let cIds := if st.heap.consumeOnSlop then c.id :: st.heap.consumedIds else st.heap.consumedIds
      let hp' := { st.heap with consumedIds := cIds, lastCallbackTag := some tag, lastSlopOffset := some off }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "androidx/compose/foundation/text/input/TextFieldBuffer$ChangeList", "getChangeCount", "()I",
        .ext .textChangeList :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat st.heap.textRanges.length) :: rest })
    | "androidx/compose/foundation/text/input/TextFieldBuffer$ChangeList", "getRange--jx7JFs", "(I)J",
        idxVal :: .ext .textChangeList :: rest =>
      match idxVal.asI32? with
      | some idx =>
        match st.heap.textRanges[idx.toNat]? with
        | some (s, e) => .inl (some { st with pc := st.pc + 1, stack := .i64 (packTextRange s e) :: rest })
        | none => .inr none
      | none => .inr none
    | "androidx/compose/foundation/text/input/TextFieldBuffer$ChangeList", "getOriginalRange--jx7JFs", "(I)J",
        idxVal :: .ext .textChangeList :: rest =>
      match idxVal.asI32? with
      | some idx =>
        match st.heap.textRanges[idx.toNat]? with
        | some (s, e) => .inl (some { st with pc := st.pc + 1, stack := .i64 (packTextRange s e) :: rest })
        | none => .inr none
      | none => .inr none
    | "java/lang/CharSequence", "length", "()I", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat s.toList.length) :: rest })
    | "java/lang/CharSequence", "charAt", "(I)C", idxVal :: .str s :: rest =>
      match idxVal.asI32? with
      | some idx =>
        match s.toList[idx.toNat]? with
        | some ch => .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat ch.toNat) :: rest })
        | none => .inr none
      | none => .inr none
    | "java/lang/Appendable", "append", "(C)Ljava/lang/Appendable;",
        chVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, chVal.asI32? >>= Jvm.utf16UnitToChar? with
      | some (.stringBuilder buf), some ch =>
        let h' := st.jvmHeap.set addr (.stringBuilder (buf ++ String.singleton ch))
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "androidx/compose/runtime/Composer", "consume",
        "(Landroidx/compose/runtime/CompositionLocal;)Ljava/lang/Object;",
        .ext (.compLocal name) :: .ext .composer :: rest =>
      if name == "LocalAnimatedVisibilityScope" then
        let v : GVal := match st.heap.animScopeLocal with | some id => .ext (.animVisScope id) | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      else if name == "LocalSharedTransitionScope" then
        let v : GVal := match st.heap.sharedScopeLocal with | some id => .ext (.sharedTransScope id) | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      else .inr none
    | "androidx/compose/runtime/Composer", "startReplaceGroup", "(I)V",
        keyVal :: .ext .composer :: rest =>
      match keyVal.asI32? with
      | some k =>
        let hp' := { st.heap with replaceGroups := st.heap.replaceGroups ++ [k] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "androidx/compose/runtime/Composer", "endReplaceGroup", "()V",
        .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/animation/SharedTransitionScope", "rememberSharedContentState",
        "(Ljava/lang/Object;Landroidx/compose/runtime/Composer;I)Landroidx/compose/animation/SharedTransitionScope$SharedContentState;",
        .i32 _ :: .ext .composer :: .str keyStr :: .ext (.sharedTransScope _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.sharedContentState (some (some keyStr))) :: rest })
    | "androidx/compose/animation/SharedTransitionScope", "sharedElement",
        "(Landroidx/compose/ui/Modifier;Landroidx/compose/animation/SharedTransitionScope$SharedContentState;Landroidx/compose/animation/AnimatedVisibilityScope;Landroidx/compose/animation/BoundsTransform;Landroidx/compose/animation/SharedTransitionScope$PlaceholderSize;ZFLandroidx/compose/animation/SharedTransitionScope$OverlayClip;)Landroidx/compose/ui/Modifier;",
        _clip :: .f32 _ :: _render :: .ext (.placeholderSize ps) :: _bt ::
        .ext (.animVisScope aid) :: .ext (.sharedContentState (some (some keyStr))) ::
        .ext (.modifier _) :: .ext (.sharedTransScope sid) :: rest =>
      let tag := "sharedElement:" ++ keyStr ++ ":" ++ toString sid ++ ":" ++ toString aid ++ ":" ++ ps
      .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier tag) :: rest })
    | "androidx/compose/animation/SharedTransitionScope", "sharedBounds",
        "(Landroidx/compose/ui/Modifier;Landroidx/compose/animation/SharedTransitionScope$SharedContentState;Landroidx/compose/animation/AnimatedVisibilityScope;Landroidx/compose/animation/EnterTransition;Landroidx/compose/animation/ExitTransition;Landroidx/compose/animation/BoundsTransform;Landroidx/compose/animation/SharedTransitionScope$ResizeMode;Landroidx/compose/animation/SharedTransitionScope$PlaceholderSize;ZFLandroidx/compose/animation/SharedTransitionScope$OverlayClip;)Landroidx/compose/ui/Modifier;",
        _clip :: .f32 _ :: _render :: .ext (.placeholderSize ps) :: .ext (.resizeMode rm) :: _bt ::
        .ext (.exitTransition ex) :: .ext (.enterTransition en) ::
        .ext (.animVisScope aid) :: .ext (.sharedContentState (some (some keyStr))) ::
        .ext (.modifier _) :: .ext (.sharedTransScope sid) :: rest =>
      let tag := "sharedBounds:" ++ keyStr ++ ":" ++ toString sid ++ ":" ++ toString aid ++ ":" ++
        en ++ ":" ++ ex ++ ":" ++ rm ++ ":" ++ ps
      .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier tag) :: rest })
    | "androidx/compose/animation/SharedTransitionScope", "sharedElementWithCallerManagedVisibility",
        "(Landroidx/compose/ui/Modifier;Landroidx/compose/animation/SharedTransitionScope$SharedContentState;ZLandroidx/compose/animation/BoundsTransform;Landroidx/compose/animation/SharedTransitionScope$PlaceholderSize;ZFLandroidx/compose/animation/SharedTransitionScope$OverlayClip;)Landroidx/compose/ui/Modifier;",
        _clip :: .f32 _ :: _render :: .ext (.placeholderSize ps) :: _bt :: visVal ::
        .ext (.sharedContentState (some (some keyStr))) ::
        .ext (.modifier _) :: .ext (.sharedTransScope sid) :: rest =>
      match visVal.asI32? with
      | some v =>
        let vStr := if v != 0 then "true" else "false"
        let tag := "sharedCallerVis:" ++ keyStr ++ ":" ++ toString sid ++ ":" ++ vStr ++ ":" ++ ps
        .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier tag) :: rest })
      | none => .inr none
    | "androidx/compose/ui/Modifier", "then",
        "(Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;",
        .ext m2 :: .ext m1 :: rest =>
      let res : GestureExt := if m2 == .modifier "Modifier" then m1 else .modifierThen m1 m2
      .inl (some { st with pc := st.pc + 1, stack := .ext res :: rest })
    | "androidx/compose/ui/layout/MeasureScope", "getLayoutDirection",
        "()Landroidx/compose/ui/unit/LayoutDirection;", .ext (.measureScope rtl) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.layoutDir rtl) :: rest })
    | _, _, _, _ => .inr none

end UiCommon.GestureUtilJvmSemantics

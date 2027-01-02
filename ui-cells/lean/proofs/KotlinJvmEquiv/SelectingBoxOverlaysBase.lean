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
import models.ViewportMathModel
import KotlinJvmBytecode

namespace UiCells.KotlinJvmVerification

open UiCells.KotlinJvmBytecode

set_option maxRecDepth 32000
set_option maxHeartbeats 800000

/-!
# Formal JVM Bytecode Verification of `:ui-cells` Selecting-Box Overlays

Covers all 32 lifted JVM programs across 3 classes:
1. `FixedSelectingBoxOverlayKt$FixedSelectingBoxOverlay$1$1$1$1` (5 methods)
2. `FixedSelectingBoxOverlayKt` (15 methods)
3. `TransientSelectingBoxOverlayKt` (12 methods)

Proves:
- `FixedSelectingBoxOverlayKt.getInitialHandles` computes exact corner `Offset` lists in both
  branches:
  1. When `previousTransientSelectingBox != null`, it returns
     `[rect.topLeft, rect.topRight, rect.bottomRight, rect.bottomLeft]`.
  2. When `previousTransientSelectingBox == null`, it computes exact IEEE-754 `Float32` offsets
     for `[topLeft, topLeft + (w, 0), topLeft + (w, h), topLeft + (0, h)]`.
- `FixedSelectingBoxOverlayKt$FixedSelectingBoxOverlay$1$1$1$1` invokes
  `Animatable.animateTo$default(Offset.Zero)` on `label = 0`, returns `Unit.INSTANCE` on
  `label = 1`, and throws `IllegalStateException` on invalid labels.
- All 13 `FixedSelectingBoxOverlay` lambdas (`Saver` save/restore bit-packing via `packInts`/
  `unpackInt1`/`unpackInt2`, `confirmValueChange` delegation, `isDragged`/`isHovered`/`isPressed`
  state readers, `.offset` rounding, `.graphicsLayer` `-size/2f` centering, `.semantics`
  `Strings.SelectingBoxHandle(x, y)` contentDescription, and recompose callback) satisfy exact
  functional specifications.
- `FixedSelectingBoxOverlay` active composition executes the lifted `getInitialHandles` and
  all 4-handle loops, launches 4 `LaunchedEffect`s, updates anchors on all 4
  `AnchoredDraggable2DState`s, wires `confirmValueChangeStates`, emits `SelectingBox` with
  `fillMaxSize -> boxLayoutByHandles -> cellStateDragAndDropSource`, and emits 4 `SelectionHandle`s
  with `isActive = isDragged || isHovered || isPressed` and modifier chain
  `offset -> graphicsLayer -> anchoredDraggable2D -> semantics`; the skip path skips cleanly.
- All 8 `TransientSelectingBoxOverlay` corner offset lambdas compute exact IEEE-754 `Float32`
  `corner * scaledCellPixelSize`, `.offset` rounds, `.graphicsLayer` centers by `-size/2f`,
  and `TransientSelectingBoxOverlay` emits `SelectingBox` plus 4 `SelectionHandle`s with exact
  active flags `[false, false, true, false]` (handle index 2 active).
-/

abbrev sboClsFixedBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox"
abbrev sboClsTransientBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox"
abbrev sboClsAnimEffect : String :=
  "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt$FixedSelectingBoxOverlay$1$1$1$1"
abbrev sboClsGridAnchors : String :=
  "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d"
abbrev sboClsHandleState : String :=
  "com/alexvanyo/composelife/ui/cells/HandleState"
abbrev sboClsSelHandleState : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"
abbrev sboClsAnchoredState : String :=
  "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState"
abbrev sboClsAnimatable : String :=
  "androidx/compose/animation/core/Animatable"
private abbrev sboClsIllegalState : String :=
  "java/lang/IllegalStateException"

/-- Exact JVM `lshr 32; l2i` unpack of the high 32-bit word of a packed `UInt64`. -/
def sboUnpackHi (v : UInt64) : UInt32 :=
  (UInt64.ofBitVec (v.toBitVec.sshiftRight 32)).toUInt32

/-- Exact JVM `land 0xFFFFFFFF; l2i` unpack of the low 32-bit word of a packed `UInt64`. -/
def sboUnpackLo (v : UInt64) : UInt32 :=
  (v &&& 4294967295).toUInt32

/-- Exact JVM `i2l` sign-extension of a 32-bit int to 64-bit. -/
def sboI2l (v : UInt32) : UInt64 :=
  UInt64.ofBitVec (v.toBitVec.signExtend 64)

/-- Pack two signed 32-bit ints into Compose's `IntOffset` `UInt64` matching `Jvm.FastExec`'s
    peephole for `.i2l, .lconst 0xFFFFFFFF, .land` (`y.toUInt64`). -/
def sboPackIntOffset (x y : UInt32) : UInt64 :=
  (sboI2l x <<< 32) ||| y.toUInt64

/-- Pack two IEEE-754 `Float32` values into Compose's `Offset` / `Size` `UInt64`. -/
def sboPackOffset (x y : Float32) : UInt64 :=
  (x.toBits.toUInt64 <<< 32) ||| y.toBits.toUInt64

/-- Scale a packed `Offset` by a `Float32` factor component-wise. -/
def sboScaleOffset (off : UInt64) (s : Float32) : UInt64 :=
  let x := Float32.ofBits (off >>> 32).toUInt32
  let y := Float32.ofBits off.toUInt32
  sboPackOffset (x * s) (y * s)

/-- Divide a packed `Offset` by a `Float32` divisor component-wise. -/
def sboDivOffset (off : UInt64) (s : Float32) : UInt64 :=
  let x := Float32.ofBits (off >>> 32).toUInt32
  let y := Float32.ofBits off.toUInt32
  sboPackOffset (x / s) (y / s)

/-- Add two packed `Offset` values component-wise (exact IEEE-754 `Float32` addition). -/
def sboPlusOffset (a b : UInt64) : UInt64 :=
  let ax := Float32.ofBits (a >>> 32).toUInt32
  let ay := Float32.ofBits a.toUInt32
  let bx := Float32.ofBits (b >>> 32).toUInt32
  let by_ := Float32.ofBits b.toUInt32
  sboPackOffset (ax + bx) (ay + by_)

/-- Subtract two packed `Offset` values component-wise (exact IEEE-754 `Float32` subtraction). -/
def sboMinusOffset (a b : UInt64) : UInt64 :=
  let ax := Float32.ofBits (a >>> 32).toUInt32
  let ay := Float32.ofBits a.toUInt32
  let bx := Float32.ofBits (b >>> 32).toUInt32
  let by_ := Float32.ofBits b.toUInt32
  sboPackOffset (ax - bx) (ay - by_)

/-- Exact IEEE-754 `IntOffsetKt.round-k-4lQ0M(Offset)` rounding both packed `Float32` lanes via
    Kotlin `Float.roundToInt()` / Java `Math.round(float)` (fails closed with `none` on `NaN`). -/
def sboRoundOffset? (off : UInt64) : Option UInt64 :=
  UiCells.Model.offsetRoundToIntOffset? off

/-- Add two packed `IntOffset` values component-wise (32-bit wrapping). -/
def sboPlusIntOffset (a b : UInt64) : UInt64 :=
  let ax : UInt32 := (a >>> 32).toUInt32
  let ay : UInt32 := a.toUInt32
  let bx : UInt32 := (b >>> 32).toUInt32
  let by_ : UInt32 := b.toUInt32
  sboPackIntOffset (ax + bx) (ay + by_)

/-- Convert packed `IntOffset` to packed float `Offset` matching `FixedSelectingBoxOverlayKt.getInitialHandles`. -/
def sboIntOffsetToOffset (io : UInt64) : UInt64 :=
  (sboI2l (Jvm.i32ToFloat32 (io >>> 32).toUInt32).toBits <<< 32) |||
    (sboI2l (Jvm.i32ToFloat32 io.toUInt32).toBits &&& 4294967295)

/-- Compact domain extension for selecting-box overlay proofs (no `DecidableEq`). -/
inductive SboExt where
  | composer (shouldExec : Bool)
  | composerCompanion
  | composerEmpty
  | scopeUpdateScope
  | applier
  | compLocalMap
  | composeUiNodeCompanion
  | alignmentCompanion
  | alignmentTopStart
  | measurePolicy
  | boxScopeInstance
  | modifierCompanion
  | modifier (tags : List String)
  | offsetCompanion
  | emptyCoroContext
  | coroScope
  | continuation (id : Nat)
  | coroSuspended
  | vectorConverter
  | springSpec
  | saver
  | interactionSource (id : Nat)
  | mutState (id : Nat)
  | boolState (b : Bool)
  | boxedOffset (off : UInt64)
  | boxedIntOffset (io : UInt64)
  | boxedFloat (f : Float32)
  | rect (tl tr br bl : UInt64)
  | cellWindow (topLeft : UInt64)
  | sessionValue (inner : Nat)
  | graphicsLayerScope (sizePacked : UInt64)
  | semanticsReceiver
  | stringsInstance
  | paramStr (x y : UInt32)
  | paramStrResolver
  | density
  | listRef (id : Nat)
  | iterRef (id : Nat)
  | lambda (tag : String) (payload : Nat)
  | confirmFn (ret : Bool)
  | offsetCalcFn (off : UInt64)
  | setSelectionFn
  | getCellStateFn
  | unitObj
  deriving Repr, Inhabited

abbrev SboVal := Jvm.JvmVal SboExt

/-- Domain heap tracking lists, iterators, `MutableState`s, graphics layer & semantics writes,
    and emitted `SelectingBox` / `SelectionHandle` composables. -/
structure SboHeap where
  lists : List (Nat × List SboVal) := []
  nextListId : Nat := 0
  iters : List (Nat × List SboVal) := []
  nextIterId : Nat := 0
  nextMutStateId : Nat := 0
  mutStateVals : List (Nat × SboVal) := []
  animateSuspends : Bool := true
  animateTargets : List UInt64 := []
  launchedEffects : Nat := 0
  anchorUpdates : Nat := 0
  coldGridAnchorsCreated : Nat := 0
  coldAnimatablesInitial : List UInt64 := []
  coldHandleStatesCreated : Nat := 0
  coldSelHandleStatesCreated : Nat := 0
  coldInteractionSourcesCreated : Nat := 0
  lastTranslatedRect : Option (UInt64 × UInt64 × UInt64 × UInt64) := none
  selectingBoxMods : Option (List String) := none
  handlesActive : List Bool := []
  handlesMods : List (List String) := []
  draggedFlags : List Bool := [false, false, false, false]
  hoveredFlags : List Bool := [false, false, false, false]
  pressedFlags : List Bool := [false, false, false, false]
  nextInteractionId : Nat := 0
  translationX : Option Float32 := none
  translationY : Option Float32 := none
  contentDesc : Option String := none
  skipped : Bool := false
  updateScopeCalls : Nat := 0
  recomposeCalls : Nat := 0
  rememberQueue : List SboVal := []
  deriving Inhabited

abbrev SboState := Jvm.JvmState SboExt SboHeap

def initSboState (slots : List (Nat × SboVal))
    (hp : SboHeap := {}) (jh : Jvm.JvmHeap SboExt := {}) : SboState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def sboGetList (hp : SboHeap) (id : Nat) : List SboVal :=
  match hp.lists.find? (fun p => p.1 == id) with
  | some (_, xs) => xs
  | none => []

private def sboAllocList (hp : SboHeap) (xs : List SboVal) : Nat × SboHeap :=
  let id := hp.nextListId
  (id, { hp with lists := (id, xs) :: hp.lists, nextListId := id + 1 })

private def sboAppendList (hp : SboHeap) (id : Nat) (v : SboVal) : SboHeap :=
  let xs := sboGetList hp id
  { hp with lists := (id, xs ++ [v]) :: hp.lists }

private def sboGetIter (hp : SboHeap) (id : Nat) : List SboVal :=
  match hp.iters.find? (fun p => p.1 == id) with
  | some (_, xs) => xs
  | none => []

private def sboAllocIter (hp : SboHeap) (xs : List SboVal) : Nat × SboHeap :=
  let id := hp.nextIterId
  (id, { hp with iters := (id, xs) :: hp.iters, nextIterId := id + 1 })

private def sboSetIter (hp : SboHeap) (id : Nat) (xs : List SboVal) : SboHeap :=
  { hp with iters := (id, xs) :: hp.iters }

private def sboReadMutState (hp : SboHeap) (id : Nat) : Option SboVal :=
  match hp.mutStateVals.find? (fun p => p.1 == id) with
  | some (_, v) => some v
  | none => none

private def sboWriteMutState (hp : SboHeap) (id : Nat) (v : SboVal) : SboHeap :=
  { hp with mutStateVals := (id, v) :: hp.mutStateVals }

private def sboFlagAt (xs : List Bool) (i : Nat) : Bool :=
  match xs[i]? with
  | some b => b
  | none => false

private def sboBeqRefExt : SboExt → SboExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .coroSuspended, .coroSuspended => some true
  | .coroSuspended, _ => some false
  | _, .coroSuspended => some false
  | _, _ => none

private def sboIsSubtypeOf (subCls supCls : String) : Bool :=
  match supCls with
  | "java/lang/Object" => true
  | "kotlin/coroutines/Continuation" => subCls == sboClsAnimEffect
  | "kotlin/jvm/functions/Function2" => subCls == sboClsAnimEffect
  | "com/alexvanyo/composelife/ui/util/DraggableAnchors2D" => subCls == sboClsGridAnchors
  | _ => Jvm.defaultIsSubtypeOf subCls supCls

private def sboCheckInstanceOf (cls : String) (e : SboExt) : Bool :=
  match cls, e with
  | "java/lang/Object", _ => true
  | "androidx/compose/ui/geometry/Offset", .boxedOffset _ => true
  | "kotlin/jvm/functions/Function0", .lambda _ _ => true
  | "kotlin/jvm/functions/Function0", .offsetCalcFn _ => true
  | _, _ => false

private def sboCheckCast (cls : String) (v : SboVal) : Option SboVal :=
  match cls, v with
  | "androidx/compose/ui/Modifier", .ext .modifierCompanion => some (.ext (.modifier []))
  | "androidx/compose/ui/Modifier", .ext (.modifier _) => some v
  | "androidx/compose/foundation/layout/BoxScope", .ext .boxScopeInstance => some v
  | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => some v
  | "androidx/compose/ui/unit/IntOffset", .ext (.boxedIntOffset _) => some v
  | "androidx/compose/animation/core/AnimationSpec", .ext .springSpec => some v
  | "androidx/compose/runtime/MutableState", .ext (.mutState _) => some v
  | "androidx/compose/foundation/interaction/MutableInteractionSource", .ext (.interactionSource _) => some v
  | "androidx/compose/foundation/interaction/InteractionSource", .ext (.interactionSource _) => some v
  | "java/lang/Iterable", .ext (.listRef _) => some v
  | "java/util/Collection", .ext (.listRef _) => some v
  | "java/util/List", .ext (.listRef _) => some v
  | "kotlin/coroutines/CoroutineContext", .ext .emptyCoroContext => some v
  | "kotlinx/coroutines/CoroutineScope", .ext .coroScope => some v
  | "kotlin/coroutines/Continuation", .ext (.continuation _) => some v
  | "kotlin/jvm/functions/Function0", .ext (.lambda _ _) => some v
  | "kotlin/jvm/functions/Function0", .ext (.offsetCalcFn _) => some v
  | "kotlin/jvm/functions/Function0", .ext .getCellStateFn => some v
  | "kotlin/jvm/functions/Function1", .ext (.lambda _ _) => some v
  | "kotlin/jvm/functions/Function1", .ext (.confirmFn _) => some v
  | "kotlin/jvm/functions/Function1", .ext .setSelectionFn => some v
  | "kotlin/jvm/functions/Function1", .ext .paramStrResolver => some v
  | "kotlin/jvm/functions/Function2", .ext (.lambda _ _) => some v
  | "java/lang/Boolean", .boxedBool _ => some v
  | "java/lang/String", .str _ => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def sboStepInvokeDynamic (st : SboState) (name : String) : Option SboState ⊕ Option SboVal :=
  match st.stack with
  -- Recompose lambdas sit directly above ScopeUpdateScope (8 args for Fixed, 6 args for Transient)
  | .i32 _ :: .i32 _ :: _ :: _ :: .f32 _ :: _ :: _ :: _ :: .ext .scopeUpdateScope :: _ =>
    Jvm.stepInvokeDynamicPopN st 8 (fun _ => .ext (.lambda name 0))
  | .i32 _ :: .i32 _ :: _ :: _ :: .f32 _ :: _ :: .ext .scopeUpdateScope :: _ =>
    Jvm.stepInvokeDynamicPopN st 6 (fun _ => .ext (.lambda name 0))
  -- Fixed $lambda$0$4$2$0 (3 args: J, List, I)
  | .i32 _ :: .ext (.listRef _) :: .i64 _ :: _ =>
    Jvm.stepInvokeDynamicPopN st 3 (fun _ => .ext (.lambda name 0))
  | .i32 _ :: .heapRef _ :: .i64 _ :: _ =>
    Jvm.stepInvokeDynamicPopN st 3 (fun _ => .ext (.lambda name 0))
  -- Fixed $lambda$0$4$1$0 / $lambda$0$4$1$0$0 / $lambda$0$4$2$0$0 (2 args: List, I)
  | .i32 _ :: .ext (.listRef _) :: _ =>
    Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.lambda name 0))
  | .i32 _ :: .heapRef _ :: _ =>
    Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.lambda name 0))
  -- Fixed $lambda$0$8$6$0 (2 args: SelectionDraggableHandleState, Function1 resolver)
  | .ext .paramStrResolver :: .heapRef _ :: _ =>
    Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.lambda name 0))
  -- Transient corner offset lambdas (2 args: Rect, Float)
  | .f32 _ :: .ext (.rect _ _ _ _) :: _ =>
    Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.lambda name 0))
  -- Fixed $lambda$0$8$4$0 (1 arg: SelectionDraggableHandleState)
  | .heapRef _ :: _ =>
    Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda name 0))
  -- Transient $lambda$0$8$0$0 (1 arg: Function0 offsetCalculator)
  | .ext (.lambda _ _) :: _ =>
    Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda name 0))
  -- 0-arg lambdas ($lambda$0$1$0$0, $lambda$0$4$0$0, $lambda$0$8$5$0, Transient $lambda$0$8$1$0)
  | _ =>
    Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.lambda name 0))

/-- Single-source-of-truth exact JVM descriptor validator for every hook in `sboMkHooks`
    (zero wildcard `_` descriptors; fails closed with `false` on any mismatched descriptor
    for any handled `(cls, method)`). -/
private def sboHookDescOk (kind : UInt8) (cls method desc : String) : Bool :=
  match kind with
  | 0 =>
    match cls with
    | "java/lang/Object" =>
      match method with
      | "<init>" => desc == "()V"
      | _ => true
    | "java/util/ArrayList" =>
      match method with
      | "<init>" => desc == "(I)V"
      | _ => true
    | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
      match method with
      | "<init>" => desc == "(ILkotlin/coroutines/Continuation;)V"
      | _ => true
    | "androidx/compose/animation/core/Animatable" =>
      match method with
      | "<init>" => desc == "(Ljava/lang/Object;Landroidx/compose/animation/core/TwoWayConverter;Ljava/lang/Object;Ljava/lang/String;ILkotlin/jvm/internal/DefaultConstructorMarker;)V"
      | _ => true
    | "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d" =>
      match method with
      | "<init>" => desc == "(FLandroidx/compose/ui/unit/IntRect;Lkotlin/jvm/internal/DefaultConstructorMarker;)V"
      | _ => true
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" =>
      match method with
      | "<init>" => desc == "(Ljava/lang/Object;Landroidx/compose/animation/core/AnimationSpec;Lkotlin/jvm/functions/Function1;)V"
      | _ => true
    | "com/alexvanyo/composelife/ui/cells/HandleState" =>
      match method with
      | "<init>" => desc == "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;)V"
      | _ => true
    | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState" =>
      match method with
      | "<init>" => desc == "(Lcom/alexvanyo/composelife/ui/cells/HandleState;Landroidx/compose/animation/core/Animatable;Lcom/alexvanyo/composelife/ui/cells/HandleState;Lcom/alexvanyo/composelife/ui/cells/HandleState;Lcom/alexvanyo/composelife/ui/cells/HandleState;Lkotlin/jvm/functions/Function1;Lkotlinx/coroutines/CoroutineScope;F)V"
      | _ => true
    | "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt$FixedSelectingBoxOverlay$1$1$1$1" =>
      match method with
      | "<init>" => desc == "(Landroidx/compose/animation/core/Animatable;Lkotlin/coroutines/Continuation;)V"
      | _ => true
    | "java/lang/IllegalStateException" =>
      match method with
      | "<init>" => desc == "(Ljava/lang/String;)V"
      | _ => true
    | _ => true
  | 1 =>
    match cls with
    | "java/lang/Float" =>
      match method with
      | "valueOf" => desc == "(F)Ljava/lang/Float;"
      | _ => true
    | "java/lang/Long" =>
      match method with
      | "valueOf" => desc == "(J)Ljava/lang/Long;"
      | _ => true
    | "androidx/compose/ui/geometry/Offset" =>
      match method with
      | "box-impl" => desc == "(J)Landroidx/compose/ui/geometry/Offset;"
      | "times-tuRUvjQ" => desc == "(JF)J"
      | "div-tuRUvjQ" => desc == "(JF)J"
      | "minus-MK-Hz9U" => desc == "(JJ)J"
      | _ => true
    | "androidx/compose/ui/unit/IntOffset" =>
      match method with
      | "box-impl" => desc == "(J)Landroidx/compose/ui/unit/IntOffset;"
      | "getX-impl" => desc == "(J)I"
      | "getY-impl" => desc == "(J)I"
      | "plus-qkQi6aY" => desc == "(JJ)J"
      | _ => true
    | "androidx/compose/ui/unit/IntOffsetKt" =>
      match method with
      | "round-k-4lQ0M" => desc == "(J)J"
      | _ => true
    | "com/alexvanyo/composelife/model/CellWindow" =>
      match method with
      | "box-impl" => desc == "(Landroidx/compose/ui/unit/IntRect;)Lcom/alexvanyo/composelife/model/CellWindow;"
      | "getTopLeft-nOcc-ac" => desc == "(Landroidx/compose/ui/unit/IntRect;)J"
      | _ => true
    | "kotlin/collections/CollectionsKt" =>
      match method with
      | "listOf" => desc == "([Ljava/lang/Object;)Ljava/util/List;"
      | "collectionSizeOrDefault" => desc == "(Ljava/lang/Iterable;I)I"
      | _ => true
    | "androidx/compose/animation/core/Animatable" =>
      match method with
      | "animateTo$default" => desc == "(Landroidx/compose/animation/core/Animatable;Ljava/lang/Object;Landroidx/compose/animation/core/AnimationSpec;Ljava/lang/Object;Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;"
      | _ => true
    | "androidx/compose/animation/core/AnimationSpecKt" =>
      match method with
      | "spring$default" => desc == "(FFLjava/lang/Object;ILjava/lang/Object;)Landroidx/compose/animation/core/SpringSpec;"
      | _ => true
    | "androidx/compose/animation/core/VectorConvertersKt" =>
      match method with
      | "getVectorConverter" => desc == "(Landroidx/compose/ui/geometry/Offset$Companion;)Landroidx/compose/animation/core/TwoWayConverter;"
      | _ => true
    | "androidx/compose/animation/core/VisibilityThresholdsKt" =>
      match method with
      | "getVisibilityThreshold" => desc == "(Landroidx/compose/ui/geometry/Offset$Companion;)J"
      | _ => true
    | "androidx/compose/runtime/SnapshotStateKt" =>
      match method with
      | "mutableStateOf$default" => desc == "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;"
      | _ => true
    | "androidx/compose/runtime/EffectsKt" =>
      match method with
      | "createCompositionCoroutineScope" => desc == "(Lkotlin/coroutines/CoroutineContext;Landroidx/compose/runtime/Composer;)Lkotlinx/coroutines/CoroutineScope;"
      | "LaunchedEffect" => desc == "(Ljava/lang/Object;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V"
      | _ => true
    | "androidx/compose/runtime/saveable/SaverKt" =>
      match method with
      | "Saver" => desc == "(Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function1;)Landroidx/compose/runtime/saveable/Saver;"
      | _ => true
    | "androidx/compose/runtime/saveable/RememberSaveableKt" =>
      match method with
      | "rememberSaveable" => desc == "([Ljava/lang/Object;Landroidx/compose/runtime/saveable/Saver;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Ljava/lang/Object;"
      | _ => true
    | "androidx/compose/foundation/layout/BoxKt" =>
      match method with
      | "maybeCachedBoxMeasurePolicy" => desc == "(Landroidx/compose/ui/Alignment;Z)Landroidx/compose/ui/layout/MeasurePolicy;"
      | _ => true
    | "androidx/compose/foundation/layout/SizeKt" =>
      match method with
      | "fillMaxSize$default" => desc == "(Landroidx/compose/ui/Modifier;FILjava/lang/Object;)Landroidx/compose/ui/Modifier;"
      | _ => true
    | "androidx/compose/foundation/layout/OffsetKt" =>
      match method with
      | "offset" => desc == "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;"
      | _ => true
    | "androidx/compose/ui/graphics/GraphicsLayerModifierKt" =>
      match method with
      | "graphicsLayer" => desc == "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;"
      | _ => true
    | "androidx/compose/ui/semantics/SemanticsModifierKt" =>
      match method with
      | "semantics$default" => desc == "(Landroidx/compose/ui/Modifier;ZLkotlin/jvm/functions/Function1;ILjava/lang/Object;)Landroidx/compose/ui/Modifier;"
      | _ => true
    | "androidx/compose/ui/semantics/SemanticsPropertiesKt" =>
      match method with
      | "setContentDescription" => desc == "(Landroidx/compose/ui/semantics/SemanticsPropertyReceiver;Ljava/lang/String;)V"
      | _ => true
    | "androidx/compose/foundation/interaction/InteractionSourceKt" =>
      match method with
      | "MutableInteractionSource" => desc == "()Landroidx/compose/foundation/interaction/MutableInteractionSource;"
      | _ => true
    | "androidx/compose/foundation/interaction/DragInteractionKt" =>
      match method with
      | "collectIsDraggedAsState" => desc == "(Landroidx/compose/foundation/interaction/InteractionSource;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/State;"
      | _ => true
    | "androidx/compose/foundation/interaction/HoverInteractionKt" =>
      match method with
      | "collectIsHoveredAsState" => desc == "(Landroidx/compose/foundation/interaction/InteractionSource;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/State;"
      | _ => true
    | "androidx/compose/foundation/interaction/PressInteractionKt" =>
      match method with
      | "collectIsPressedAsState" => desc == "(Landroidx/compose/foundation/interaction/InteractionSource;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/State;"
      | _ => true
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" =>
      match method with
      | "parameterizedStringResolver" => desc == "(Landroidx/compose/runtime/Composer;I)Lkotlin/jvm/functions/Function1;"
      | _ => true
    | "com/alexvanyo/composelife/ui/cells/resources/Strings_nonAndroidKt" =>
      match method with
      | "SelectingBoxHandle" => desc == "(Lcom/alexvanyo/composelife/ui/cells/resources/Strings;II)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;"
      | _ => true
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt" =>
      match method with
      | "anchoredDraggable2D$default" => desc == "(Landroidx/compose/ui/Modifier;Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;ZZLandroidx/compose/foundation/interaction/MutableInteractionSource;ILjava/lang/Object;)Landroidx/compose/ui/Modifier;"
      | _ => true
    | "com/alexvanyo/composelife/ui/cells/CellStateDragAndDrop_desktopKt" =>
      match method with
      | "cellStateDragAndDropSource" => desc == "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/Modifier;"
      | _ => true
    | "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt" =>
      match method with
      | "boxLayoutByHandles" => desc == "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;)Landroidx/compose/ui/Modifier;"
      | _ => true
    | "com/alexvanyo/composelife/ui/cells/SelectingBoxKt" =>
      match method with
      | "SelectingBox-iJQMabo" => desc == "(Landroidx/compose/ui/Modifier;JLandroidx/compose/runtime/Composer;II)V"
      | _ => true
    | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt" =>
      match method with
      | "SelectionHandle-FNF3uiM" => desc == "(ZLandroidx/compose/ui/Modifier;JLandroidx/compose/runtime/Composer;II)V"
      | _ => true
    | "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt" =>
      match method with
      | "FixedSelectingBoxOverlay-L6O1Gz0" => desc == "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;FLandroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"
      | _ => true
    | "com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt" =>
      match method with
      | "TransientSelectingBoxOverlay-0ghyQm8" => desc == "(Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;FLandroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V"
      | _ => true
    | _ => true
  | 2 =>
    match cls with
    | "androidx/compose/runtime/Composer$Companion" =>
      match method with
      | "getEmpty" => desc == "()Ljava/lang/Object;"
      | _ => true
    | "androidx/compose/ui/Alignment$Companion" =>
      match method with
      | "getTopStart" => desc == "()Landroidx/compose/ui/Alignment;"
      | _ => true
    | "androidx/compose/ui/node/ComposeUiNode$Companion" =>
      match method with
      | "getConstructor" => desc == "()Lkotlin/jvm/functions/Function0;"
      | "getApplyOnDeactivatedNodeAssertion" => desc == "()Lkotlin/jvm/functions/Function1;"
      | "getSetMeasurePolicy" => desc == "()Lkotlin/jvm/functions/Function2;"
      | "getSetResolvedCompositionLocals" => desc == "()Lkotlin/jvm/functions/Function2;"
      | "getSetCompositeKeyHash" => desc == "()Lkotlin/jvm/functions/Function2;"
      | "getSetModifier" => desc == "()Lkotlin/jvm/functions/Function2;"
      | _ => true
    | "androidx/compose/ui/geometry/Offset$Companion" =>
      match method with
      | "getZero-F1C5BW0" => desc == "()J"
      | _ => true
    | "androidx/compose/ui/geometry/Offset" =>
      match method with
      | "unbox-impl" => desc == "()J"
      | _ => true
    | "androidx/compose/ui/unit/IntOffset" =>
      match method with
      | "unbox-impl" => desc == "()J"
      | _ => true
    | "androidx/compose/ui/geometry/Rect" =>
      match method with
      | "getTopLeft-F1C5BW0" => desc == "()J"
      | "getTopRight-F1C5BW0" => desc == "()J"
      | "getBottomRight-F1C5BW0" => desc == "()J"
      | "getBottomLeft-F1C5BW0" => desc == "()J"
      | "translate-k-4lQ0M" => desc == "(J)Landroidx/compose/ui/geometry/Rect;"
      | _ => true
    | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
      match method with
      | "getValue" => desc == "()Ljava/lang/Object;"
      | _ => true
    | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox" =>
      match method with
      | "getPreviousTransientSelectingBox" => desc == "()Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;"
      | "getTopLeft-nOcc-ac" => desc == "()J"
      | "getWidth" => desc == "()I"
      | "getHeight" => desc == "()I"
      | _ => true
    | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox" =>
      match method with
      | "getRect" => desc == "()Landroidx/compose/ui/geometry/Rect;"
      | _ => true
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" =>
      match method with
      | "getCurrentValue" => desc == "()Ljava/lang/Object;"
      | "getTargetValue" => desc == "()Ljava/lang/Object;"
      | "updateAnchors" => desc == "(Lcom/alexvanyo/composelife/ui/util/DraggableAnchors2D;Ljava/lang/Object;)V"
      | _ => true
    | "com/alexvanyo/composelife/ui/cells/HandleState" =>
      match method with
      | "getState" => desc == "()Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;"
      | _ => true
    | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState" =>
      match method with
      | "getState" => desc == "()Lcom/alexvanyo/composelife/ui/cells/HandleState;"
      | "getConfirmValueChange" => desc == "()Lkotlin/jvm/functions/Function1;"
      | "getOffsetCalculator" => desc == "()Lkotlin/jvm/functions/Function0;"
      | _ => true
    | "java/util/ArrayList" =>
      match method with
      | "add" => desc == "(Ljava/lang/Object;)Z"
      | _ => true
    | _ => true
  | 3 =>
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method with
      | "startRestartGroup" => desc == "(I)Landroidx/compose/runtime/Composer;"
      | "startReplaceGroup" => desc == "(I)V"
      | "endReplaceGroup" => desc == "()V"
      | "startMovableGroup" => desc == "(ILjava/lang/Object;)V"
      | "endMovableGroup" => desc == "()V"
      | "joinKey" => desc == "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;"
      | "changed" => desc == "(F)Z" || desc == "(I)Z" || desc == "(J)Z" || desc == "(Ljava/lang/Object;)Z"
      | "changedInstance" => desc == "(Ljava/lang/Object;)Z"
      | "shouldExecute" => desc == "(ZI)Z"
      | "rememberedValue" => desc == "()Ljava/lang/Object;"
      | "updateRememberedValue" => desc == "(Ljava/lang/Object;)V"
      | "getApplier" => desc == "()Landroidx/compose/runtime/Applier;"
      | "getCurrentCompositionLocalMap" => desc == "()Landroidx/compose/runtime/CompositionLocalMap;"
      | "getInserting" => desc == "()Z"
      | "startReusableNode" => desc == "()V"
      | "createNode" => desc == "(Lkotlin/jvm/functions/Function0;)V"
      | "useNode" => desc == "()V"
      | "endNode" => desc == "()V"
      | "skipToGroupEnd" => desc == "()V"
      | "endRestartGroup" => desc == "()Landroidx/compose/runtime/ScopeUpdateScope;"
      | _ => true
    | "androidx/compose/runtime/ScopeUpdateScope" =>
      match method with
      | "updateScope" => desc == "(Lkotlin/jvm/functions/Function2;)V"
      | _ => true
    | "androidx/compose/runtime/State" =>
      match method with
      | "getValue" => desc == "()Ljava/lang/Object;"
      | _ => true
    | "androidx/compose/runtime/MutableState" =>
      match method with
      | "getValue" => desc == "()Ljava/lang/Object;"
      | "setValue" => desc == "(Ljava/lang/Object;)V"
      | _ => true
    | "androidx/compose/ui/graphics/GraphicsLayerScope" =>
      match method with
      | "getSize-NH-jbRc" => desc == "()J"
      | "setTranslationX" => desc == "(F)V"
      | "setTranslationY" => desc == "(F)V"
      | _ => true
    | "kotlin/jvm/functions/Function0" =>
      match method with
      | "invoke" => desc == "()Ljava/lang/Object;"
      | _ => true
    | "kotlin/jvm/functions/Function1" =>
      match method with
      | "invoke" => desc == "(Ljava/lang/Object;)Ljava/lang/Object;"
      | _ => true
    | "java/util/List" =>
      match method with
      | "size" => desc == "()I"
      | "get" => desc == "(I)Ljava/lang/Object;"
      | _ => true
    | "java/util/Collection" =>
      match method with
      | "add" => desc == "(Ljava/lang/Object;)Z"
      | _ => true
    | "java/lang/Iterable" =>
      match method with
      | "iterator" => desc == "()Ljava/util/Iterator;"
      | _ => true
    | "java/util/Iterator" =>
      match method with
      | "hasNext" => desc == "()Z"
      | "next" => desc == "()Ljava/lang/Object;"
      | _ => true
    | _ => true
  | _ => true

/-- Static exact-descriptor check for a single JVM instruction against `sboHookDescOk`. -/
private def sboInstrDescOk : Jvm.JvmInstr → Bool
  | .invokespecial cls method desc => sboHookDescOk 0 cls method desc
  | .invokestatic cls method desc =>
    cls != "kotlin/collections/ArraysKt" &&
    cls != "kotlin/collections/unsigned/UArraysKt" &&
    (if method == "checkNotNullParameter" then desc == "(Ljava/lang/Object;Ljava/lang/String;)V"
     else sboHookDescOk 1 cls method desc)
  | .invokevirtual cls method desc => sboHookDescOk 2 cls method desc
  | .invokeinterface cls method desc => sboHookDescOk 3 cls method desc
  | _ => true
private def sboInvokeSpecialCore (st : SboState) (cls method : String) : Option SboState ⊕ Option SboVal :=
  match cls with
        | "java/lang/Object" =>
          match method, st.stack with
          | "<init>", .heapRef _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest })
          | _, _ => .inr none
        | "java/util/ArrayList" =>
          match method, st.stack with
          | "<init>", .i32 _ :: .ext (.listRef _) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest })
          | _, _ => .inr none
        | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
          match method, st.stack with
          | "<init>", cont :: .i32 arity :: .heapRef addr :: rest =>
            let h1 := st.jvmHeap.writeField addr "arity" (.i32 arity)
            let h2 := h1.writeField addr "completion" cont
            let h3 := h2.writeField addr "label" (.i32 0)
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
          | _, _ => .inr none
        | "androidx/compose/animation/core/Animatable" =>
          match method, st.stack with
          | "<init>", _ :: .i32 _ :: _ :: vis :: _ :: initV :: .heapRef addr :: rest =>
            let h' := st.jvmHeap.setFast addr (.instance sboClsAnimatable [("initialValue", initV), ("vis", vis)])
            let hp' :=
              match initV with
              | .ext (.boxedOffset initOff) =>
                { st.heap with coldAnimatablesInitial := st.heap.coldAnimatablesInitial ++ [initOff] }
              | _ => st.heap
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h', heap := hp' })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d" =>
          match method, st.stack with
          | "<init>", _ :: cw :: .f32 sc :: .heapRef addr :: rest =>
            let h' := st.jvmHeap.setFast addr (.instance sboClsGridAnchors [("scale", .f32 sc), ("cellWindow", cw)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h',
                                 heap := { st.heap with coldGridAnchorsCreated := st.heap.coldGridAnchorsCreated + 1 } })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" =>
          match method, st.stack with
          | "<init>", confirm :: _spec :: initV :: .heapRef addr :: rest =>
            let h' := st.jvmHeap.setFast addr (.instance sboClsAnchoredState
              [("initialValue", initV), ("targetValue", initV), ("currentValue", initV), ("confirmValueChange", confirm)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/HandleState" =>
          match method, st.stack with
          | "<init>", adState :: .heapRef addr :: rest =>
            let h' := st.jvmHeap.setFast addr (.instance sboClsHandleState [("state", adState)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h',
                                 heap := { st.heap with coldHandleStatesCreated := st.heap.coldHandleStatesCreated + 1 } })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState" =>
          match method, st.stack with
          | "<init>", .f32 sc :: _coro :: _setSel :: _opp :: _vert :: _horiz :: _anim :: hs :: .heapRef addr :: rest =>
            let h' := st.jvmHeap.setFast addr (.instance sboClsSelHandleState
              [("state", hs), ("scaledCellPixelSize", .f32 sc),
               ("confirmValueChange", .ext (.confirmFn true)),
               ("offsetCalculator", .ext (.offsetCalcFn 0))])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h',
                                 heap := { st.heap with coldSelHandleStatesCreated := st.heap.coldSelHandleStatesCreated + 1 } })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt$FixedSelectingBoxOverlay$1$1$1$1" =>
          match method, st.stack with
          | "<init>", cont :: anim :: .heapRef addr :: rest =>
            let h' := st.jvmHeap.setFast addr (.instance sboClsAnimEffect
              [("$animatable", anim), ("completion", cont), ("label", .i32 0)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _, _ => .inr none
        | "java/lang/IllegalStateException" =>
          match method, st.stack with
          | "<init>", msg :: .heapRef addr :: rest =>
            let h' := st.jvmHeap.setFast addr (.instance sboClsIllegalState [("message", msg)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _, _ => .inr none
        | _ => .inr none

private def sboInvokeStaticCore (st : SboState) (cls method : String) : Option SboState ⊕ Option SboVal :=
  match cls with
              | "java/lang/Float" =>
                match method, st.stack with
                | "valueOf", .f32 f :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
                | _, _ => .inr none
              | "java/lang/Long" =>
                match method, st.stack with
                | "valueOf", .i64 v :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .boxedLong v :: rest })
                | _, _ => .inr none
              | "androidx/compose/ui/geometry/Offset" =>
                match method, st.stack with
                | "box-impl", .i64 v :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset v) :: rest })
                | "times-tuRUvjQ", .f32 s :: .i64 v :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .i64 (sboScaleOffset v s) :: rest })
                | "div-tuRUvjQ", .f32 s :: .i64 v :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .i64 (sboDivOffset v s) :: rest })
                | "minus-MK-Hz9U", .i64 b :: .i64 a :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .i64 (sboMinusOffset a b) :: rest })
                | _, _ => .inr none
              | "androidx/compose/ui/unit/IntOffset" =>
                match method, st.stack with
                | "box-impl", .i64 v :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset v) :: rest })
                | "getX-impl", .i64 v :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .i32 (v >>> 32).toUInt32 :: rest })
                | "getY-impl", .i64 v :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .i32 v.toUInt32 :: rest })
                | "plus-qkQi6aY", .i64 b :: .i64 a :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .i64 (sboPlusIntOffset a b) :: rest })
                | _, _ => .inr none
              | "androidx/compose/ui/unit/IntOffsetKt" =>
                match method, st.stack with
                | "round-k-4lQ0M", .i64 v :: rest =>
                  match sboRoundOffset? v with
                  | some rounded => .inl (some { st with pc := st.pc + 1, stack := .i64 rounded :: rest })
                  | none => .inr none
                | _, _ => .inr none
              | "com/alexvanyo/composelife/model/CellWindow" =>
                match method, st.stack with
                | "box-impl", cw :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := cw :: rest })
                | "getTopLeft-nOcc-ac", .ext (.cellWindow tl) :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .i64 tl :: rest })
                | _, _ => .inr none
              | "kotlin/collections/CollectionsKt" =>
                match method, st.stack with
                | "listOf", .heapRef arrAddr :: rest =>
                  match st.jvmHeap.get? arrAddr with
                  | some (.objArray _ elems) =>
                    let (id, hp') := sboAllocList st.heap elems.toList
                    .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef id) :: rest, heap := hp' })
                  | _ => .inr none
                | "collectionSizeOrDefault", .i32 _ :: .ext (.listRef id) :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat (sboGetList st.heap id).length) :: rest })
                | _, _ => .inr none
              | "androidx/compose/animation/core/Animatable" =>
                match method, st.stack with
                | "animateTo$default", _ :: .i32 _ :: _ :: _ :: _ :: _ :: .ext (.boxedOffset target) :: .heapRef _ :: rest =>
                  let ret : SboVal := if st.heap.animateSuspends then .ext .coroSuspended else .ext .unitObj
                  .inl (some {
                    st with
                    pc := st.pc + 1
                    stack := ret :: rest
                    heap := { st.heap with animateTargets := target :: st.heap.animateTargets }
                  })
                | _, _ => .inr none
              | "androidx/compose/animation/core/AnimationSpecKt" =>
                match method, st.stack with
                | "spring$default", _ :: .i32 _ :: _ :: .f32 _ :: .f32 _ :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext .springSpec :: rest })
                | _, _ => .inr none
              | "androidx/compose/animation/core/VectorConvertersKt" =>
                match method, st.stack with
                | "getVectorConverter", .ext .offsetCompanion :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext .vectorConverter :: rest })
                | _, _ => .inr none
              | "androidx/compose/animation/core/VisibilityThresholdsKt" =>
                match method, st.stack with
                | "getVisibilityThreshold", .ext .offsetCompanion :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .i64 (sboPackOffset (Float32.ofBits 0x3f000000) (Float32.ofBits 0x3f000000)) :: rest })
                | _, _ => .inr none
              | "androidx/compose/runtime/SnapshotStateKt" =>
                match method, st.stack with
                | "mutableStateOf$default", _ :: .i32 _ :: _ :: initV :: rest =>
                  let id := st.heap.nextMutStateId
                  let hp' := sboWriteMutState { st.heap with nextMutStateId := id + 1 } id initV
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.mutState id) :: rest, heap := hp' })
                | _, _ => .inr none
              | "androidx/compose/runtime/EffectsKt" =>
                match method, st.stack with
                | "createCompositionCoroutineScope", .ext (.composer _) :: .ext .emptyCoroContext :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext .coroScope :: rest })
                | "LaunchedEffect", .i32 _ :: .ext (.composer _) :: _ :: _ :: rest =>
                  .inl (some {
                    st with
                    pc := st.pc + 1
                    stack := rest
                    heap := { st.heap with launchedEffects := st.heap.launchedEffects + 1 }
                  })
                | _, _ => .inr none
              | "androidx/compose/runtime/saveable/SaverKt" =>
                match method, st.stack with
                | "Saver", _ :: _ :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext .saver :: rest })
                | _, _ => .inr none
              | "androidx/compose/runtime/saveable/RememberSaveableKt" =>
                match method, st.stack with
                | "rememberSaveable", .i32 _ :: .ext (.composer _) :: _init :: _saver :: _inputs :: rest =>
                  let (addr, h') := st.jvmHeap.allocFast (.instance sboClsAnchoredState
                    [("targetValue", .ext (.boxedIntOffset 0)), ("currentValue", .ext (.boxedIntOffset 0))])
                  .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
                | _, _ => .inr none
              | "androidx/compose/foundation/layout/BoxKt" =>
                match method, st.stack with
                | "maybeCachedBoxMeasurePolicy", .i32 _ :: .ext .alignmentTopStart :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext .measurePolicy :: rest })
                | _, _ => .inr none
              | "androidx/compose/foundation/layout/SizeKt" =>
                match method, st.stack with
                | "fillMaxSize$default", _ :: .i32 _ :: .f32 _ :: .ext (.modifier tags) :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["fillMaxSize"])) :: rest })
                | _, _ => .inr none
              | "androidx/compose/foundation/layout/OffsetKt" =>
                match method, st.stack with
                | "offset", _ :: .ext (.modifier tags) :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["offset"])) :: rest })
                | _, _ => .inr none
              | "androidx/compose/ui/graphics/GraphicsLayerModifierKt" =>
                match method, st.stack with
                | "graphicsLayer", _ :: .ext (.modifier tags) :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["graphicsLayer"])) :: rest })
                | _, _ => .inr none
              | "androidx/compose/ui/semantics/SemanticsModifierKt" =>
                match method, st.stack with
                | "semantics$default", _ :: .i32 _ :: _ :: .i32 _ :: .ext (.modifier tags) :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["semantics"])) :: rest })
                | _, _ => .inr none
              | "androidx/compose/ui/semantics/SemanticsPropertiesKt" =>
                match method, st.stack with
                | "setContentDescription", .str descStr :: .ext .semanticsReceiver :: rest =>
                  .inl (some {
                    st with
                    pc := st.pc + 1
                    stack := rest
                    heap := { st.heap with contentDesc := some descStr }
                  })
                | _, _ => .inr none
              | "androidx/compose/foundation/interaction/InteractionSourceKt" =>
                match method, st.stack with
                | "MutableInteractionSource", rest =>
                  let id := st.heap.nextInteractionId
                  .inl (some {
                    st with
                    pc := st.pc + 1
                    stack := .ext (.interactionSource id) :: rest
                    heap := { st.heap with
                      nextInteractionId := id + 1
                      coldInteractionSourcesCreated := st.heap.coldInteractionSourcesCreated + 1 }
                  })
                | _, _ => .inr none
              | "androidx/compose/foundation/interaction/DragInteractionKt" =>
                match method, st.stack with
                | "collectIsDraggedAsState", .i32 _ :: .ext (.composer _) :: .ext (.interactionSource id) :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.boolState (sboFlagAt st.heap.draggedFlags id)) :: rest })
                | _, _ => .inr none
              | "androidx/compose/foundation/interaction/HoverInteractionKt" =>
                match method, st.stack with
                | "collectIsHoveredAsState", .i32 _ :: .ext (.composer _) :: .ext (.interactionSource id) :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.boolState (sboFlagAt st.heap.hoveredFlags id)) :: rest })
                | _, _ => .inr none
              | "androidx/compose/foundation/interaction/PressInteractionKt" =>
                match method, st.stack with
                | "collectIsPressedAsState", .i32 _ :: .ext (.composer _) :: .ext (.interactionSource id) :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.boolState (sboFlagAt st.heap.pressedFlags id)) :: rest })
                | _, _ => .inr none
              | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" =>
                match method, st.stack with
                | "parameterizedStringResolver", .i32 _ :: .ext (.composer _) :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext .paramStrResolver :: rest })
                | _, _ => .inr none
              | "com/alexvanyo/composelife/ui/cells/resources/Strings_nonAndroidKt" =>
                match method, st.stack with
                | "SelectingBoxHandle", .i32 y :: .i32 x :: .ext .stringsInstance :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr x y) :: rest })
                | _, _ => .inr none
              | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt" =>
                match method, st.stack with
                | "anchoredDraggable2D$default", _ :: .i32 _ :: _ :: .i32 _ :: .i32 _ :: _ :: .ext (.modifier tags) :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["anchoredDraggable2D"])) :: rest })
                | _, _ => .inr none
              | "com/alexvanyo/composelife/ui/cells/CellStateDragAndDrop_desktopKt" =>
                match method, st.stack with
                | "cellStateDragAndDropSource", .i32 _ :: .ext (.composer _) :: _ :: .ext (.modifier tags) :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["cellStateDragAndDropSource"])) :: rest })
                | _, _ => .inr none
              | "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt" =>
                match method, st.stack with
                | "boxLayoutByHandles", _ :: _ :: _ :: _ :: .ext (.modifier tags) :: rest =>
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["boxLayoutByHandles"])) :: rest })
                | _, _ => .inr none
              | "com/alexvanyo/composelife/ui/cells/SelectingBoxKt" =>
                match method, st.stack with
                | "SelectingBox-iJQMabo", .i32 _ :: .i32 _ :: .ext (.composer _) :: .i64 _ :: .ext (.modifier tags) :: rest =>
                  .inl (some {
                    st with
                    pc := st.pc + 1
                    stack := rest
                    heap := { st.heap with selectingBoxMods := some tags }
                  })
                | _, _ => .inr none
              | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt" =>
                match method, st.stack with
                | "SelectionHandle-FNF3uiM", .i32 _ :: .i32 _ :: .ext (.composer _) :: .i64 _ :: .ext (.modifier tags) :: .i32 act :: rest =>
                  .inl (some {
                    st with
                    pc := st.pc + 1
                    stack := rest
                    heap := {
                      st.heap with
                      handlesActive := st.heap.handlesActive ++ [act != 0]
                      handlesMods := st.heap.handlesMods ++ [tags]
                    }
                  })
                | _, _ => .inr none
              | "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt" =>
                match method, st.stack with
                | "FixedSelectingBoxOverlay-L6O1Gz0", .i32 _ :: .i32 _ :: .ext (.composer _) :: _ :: _ :: .f32 _ :: _ :: _ :: _ :: rest =>
                  .inl (some {
                    st with
                    pc := st.pc + 1
                    stack := rest
                    heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 }
                  })
                | _, _ => .inr none
              | "com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt" =>
                match method, st.stack with
                | "TransientSelectingBoxOverlay-0ghyQm8", .i32 _ :: .i32 _ :: .ext (.composer _) :: _ :: _ :: .f32 _ :: _ :: rest =>
                  .inl (some {
                    st with
                    pc := st.pc + 1
                    stack := rest
                    heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 }
                  })
                | _, _ => .inr none
              | _ => .inr none

private def sboInvokeVirtualCore (st : SboState) (cls method : String) : Option SboState ⊕ Option SboVal :=
  match cls with
        | "androidx/compose/runtime/Composer$Companion" =>
          match method, st.stack with
          | "getEmpty", .ext .composerCompanion :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/Alignment$Companion" =>
          match method, st.stack with
          | "getTopStart", .ext .alignmentCompanion :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .alignmentTopStart :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/node/ComposeUiNode$Companion" =>
          match method, st.stack with
          | "getConstructor", .ext .composeUiNodeCompanion :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda method 0) :: rest })
          | "getApplyOnDeactivatedNodeAssertion", .ext .composeUiNodeCompanion :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda method 0) :: rest })
          | "getSetMeasurePolicy", .ext .composeUiNodeCompanion :: rest
          | "getSetResolvedCompositionLocals", .ext .composeUiNodeCompanion :: rest
          | "getSetCompositeKeyHash", .ext .composeUiNodeCompanion :: rest
          | "getSetModifier", .ext .composeUiNodeCompanion :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda method 0) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/geometry/Offset$Companion" =>
          match method, st.stack with
          | "getZero-F1C5BW0", .ext .offsetCompanion :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/geometry/Offset" =>
          match method, st.stack with
          | "unbox-impl", .ext (.boxedOffset v) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/unit/IntOffset" =>
          match method, st.stack with
          | "unbox-impl", .ext (.boxedIntOffset v) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/geometry/Rect" =>
          match method, st.stack with
          | "getTopLeft-F1C5BW0", .ext (.rect tl _ _ _) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 tl :: rest })
          | "getTopRight-F1C5BW0", .ext (.rect _ tr _ _) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 tr :: rest })
          | "getBottomRight-F1C5BW0", .ext (.rect _ _ br _) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 br :: rest })
          | "getBottomLeft-F1C5BW0", .ext (.rect _ _ _ bl) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 bl :: rest })
          | "translate-k-4lQ0M", .i64 delta :: .ext (.rect tl tr br bl) :: rest =>
            let tl' := sboPlusOffset tl delta
            let tr' := sboPlusOffset tr delta
            let br' := sboPlusOffset br delta
            let bl' := sboPlusOffset bl delta
            .inl (some {
              st with
              pc := st.pc + 1
              stack := .ext (.rect tl' tr' br' bl') :: rest
              heap := { st.heap with lastTranslatedRect := some (tl', tr', br', bl') }
            })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
          match method, st.stack with
          | "getValue", .ext (.sessionValue innerAddr) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .heapRef innerAddr :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox" =>
          match method, st.stack with
          | "getPreviousTransientSelectingBox", recv :: rest =>
            match st.jvmHeap.readField? recv "previousTransientSelectingBox" with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | "getTopLeft-nOcc-ac", recv :: rest =>
            match st.jvmHeap.readField? recv "topLeft" with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | "getWidth", recv :: rest =>
            match st.jvmHeap.readField? recv "width" with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | "getHeight", recv :: rest =>
            match st.jvmHeap.readField? recv "height" with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox" =>
          match method, st.stack with
          | "getRect", recv :: rest =>
            match st.jvmHeap.readField? recv "rect" with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" =>
          match method, st.stack with
          | "getCurrentValue", recv :: rest =>
            match st.jvmHeap.readField? recv "currentValue" with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | "getTargetValue", recv :: rest =>
            match st.jvmHeap.readField? recv "targetValue" with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | "updateAnchors", _newTarget :: _newAnchors :: .heapRef _ :: rest =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              heap := { st.heap with anchorUpdates := st.heap.anchorUpdates + 1 }
            })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/HandleState" =>
          match method, st.stack with
          | "getState", recv :: rest =>
            match st.jvmHeap.readField? recv "state" with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState" =>
          match method, st.stack with
          | "getState", recv :: rest =>
            match st.jvmHeap.readField? recv "state" with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | "getConfirmValueChange", recv :: rest =>
            match st.jvmHeap.readField? recv "confirmValueChange" with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | "getOffsetCalculator", recv :: rest =>
            match st.jvmHeap.readField? recv "offsetCalculator" with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | _, _ => .inr none
        | "java/util/ArrayList" =>
          match method, st.stack with
          | "add", elem :: .ext (.listRef id) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := sboAppendList st.heap id elem })
          | "add", elem :: .heapRef colAddr :: rest =>
            match st.jvmHeap.get? colAddr with
            | some (.instance cls fields) =>
              match (fields.find? (fun p => p.1 == "arr")).map Prod.snd with
              | some (.heapRef arrAddr) =>
                match st.jvmHeap.get? arrAddr with
                | some (.objArray elemCls elems) =>
                  let h1 := st.jvmHeap.setFast arrAddr (.objArray elemCls (elems.push elem))
                  let h2 := h1.setFast colAddr (.instance cls fields)
                  .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := h2 })
                | _ => .inr none
              | _ => .inr none
            | _ => .inr none
          | _, _ => .inr none
        | _ => .inr none

private def sboInvokeInterfaceCore (st : SboState) (cls method : String) : Option SboState ⊕ Option SboVal :=
  match cls with
      | "androidx/compose/runtime/Composer" =>
        match method, st.stack with
        | "startRestartGroup", _ :: c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := c :: rest })
        | "startReplaceGroup", _ :: .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "endReplaceGroup", .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "startMovableGroup", _ :: _ :: .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "endMovableGroup", .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "joinKey", _ :: a :: .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := a :: rest })
        | "changed", _ :: .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
        | "changedInstance", _ :: .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
        | "shouldExecute", _ :: _ :: .ext (.composer exec) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
        | "rememberedValue", .ext (.composer _) :: rest =>
          match st.heap.rememberQueue with
          | v :: vs =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := v :: rest
              heap := { st.heap with rememberQueue := vs }
            })
          | [] => .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
        | "updateRememberedValue", _ :: .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "getApplier", .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
        | "getCurrentCompositionLocalMap", .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
        | "getInserting", .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
        | "startReusableNode", .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "createNode", _ :: .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "useNode", .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "endNode", .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "skipToGroupEnd", .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with skipped := true } })
        | "endRestartGroup", .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .scopeUpdateScope :: rest })
        | _, _ => .inr none
      | "androidx/compose/runtime/ScopeUpdateScope" =>
        match method, st.stack with
        | "updateScope", _ :: .ext .scopeUpdateScope :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with updateScopeCalls := st.heap.updateScopeCalls + 1 }
          })
        | _, _ => .inr none
      | "androidx/compose/runtime/State" =>
        match method, st.stack with
        | "getValue", .ext (.boolState b) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .boxedBool b :: rest })
        | _, _ => .inr none
      | "androidx/compose/runtime/MutableState" =>
        match method, st.stack with
        | "getValue", .ext (.mutState id) :: rest =>
          match sboReadMutState st.heap id with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "setValue", v :: .ext (.mutState id) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := sboWriteMutState st.heap id v })
        | _, _ => .inr none
      | "androidx/compose/ui/graphics/GraphicsLayerScope" =>
        match method, st.stack with
        | "getSize-NH-jbRc", .ext (.graphicsLayerScope sz) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 sz :: rest })
        | "setTranslationX", .f32 tx :: .ext (.graphicsLayerScope _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with translationX := some tx } })
        | "setTranslationY", .f32 ty :: .ext (.graphicsLayerScope _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with translationY := some ty } })
        | _, _ => .inr none
      | "kotlin/jvm/functions/Function0" =>
        match method, st.stack with
        | "invoke", .ext (.offsetCalcFn off) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset off) :: rest })
        | _, _ => .inr none
      | "kotlin/jvm/functions/Function1" =>
        match method, st.stack with
        | "invoke", _ :: .ext (.confirmFn b) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .boxedBool b :: rest })
        | "invoke", .ext (.paramStr x y) :: .ext .paramStrResolver :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .str ("Handle(" ++ toString x ++ "," ++ toString y ++ ")") :: rest })
        | _, _ => .inr none
      | "java/util/List" =>
        match method, st.stack with
        | "size", .ext (.listRef id) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat (sboGetList st.heap id).length) :: rest })
        | "size", .heapRef colAddr :: rest =>
          match Jvm.extractListArray? st.jvmHeap colAddr with
          | some elems => .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat elems.size) :: rest })
          | none => .inr none
        | "get", .i32 idx :: .ext (.listRef id) :: rest =>
          match (sboGetList st.heap id)[idx.toNat]? with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "get", .i32 idx :: .heapRef colAddr :: rest =>
          match Jvm.extractListArray? st.jvmHeap colAddr with
          | some elems =>
            if h : idx.toNat < elems.size then
              .inl (some { st with pc := st.pc + 1, stack := elems[idx.toNat] :: rest })
            else .inr none
          | none => .inr none
        | _, _ => .inr none
      | "java/util/Collection" =>
        match method, st.stack with
        | "add", elem :: .ext (.listRef id) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := sboAppendList st.heap id elem })
        | "add", elem :: .heapRef colAddr :: rest =>
          match st.jvmHeap.get? colAddr with
          | some (.instance cls fields) =>
            match (fields.find? (fun p => p.1 == "arr")).map Prod.snd with
            | some (.heapRef arrAddr) =>
              match st.jvmHeap.get? arrAddr with
              | some (.objArray elemCls elems) =>
                let h1 := st.jvmHeap.setFast arrAddr (.objArray elemCls (elems.push elem))
                let h2 := h1.setFast colAddr (.instance cls fields)
                .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := h2 })
              | _ => .inr none
            | _ => .inr none
          | _ => .inr none
        | _, _ => .inr none
      | "java/lang/Iterable" =>
        match method, st.stack with
        | "iterator", .ext (.listRef id) :: rest =>
          let (itId, hp') := sboAllocIter st.heap (sboGetList st.heap id)
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iterRef itId) :: rest, heap := hp' })
        | _, _ => .inr none
      | "java/util/Iterator" =>
        match method, st.stack with
        | "hasNext", .ext (.iterRef itId) :: rest =>
          let has := !(sboGetIter st.heap itId).isEmpty
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if has then 1 else 0) :: rest })
        | "next", .ext (.iterRef itId) :: rest =>
          match sboGetIter st.heap itId with
          | x :: xs =>
            .inl (some { st with pc := st.pc + 1, stack := x :: rest, heap := sboSetIter st.heap itId xs })
          | [] => .inr none
        | _, _ => .inr none
      | _ => .inr none

private def sboMkHooks
    (useFastLists : Bool := false)
    (checkDescs : Bool := true)
    (runInvokeSpecial : SboState → String → String → String →
      Option (Option SboState ⊕ Option SboVal) := fun _ _ _ _ => none)
    (runInvokeStatic : SboState → String → String → String →
      Option (Option SboState ⊕ Option SboVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : SboState → String → String → String →
      Option (Option SboState ⊕ Option SboVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks SboExt SboHeap where
  beqRefExt := sboBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := sboIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf sboCheckInstanceOf
  checkCast := sboCheckCast
  resolveStatic _st cls field _desc :=
    if field == "$stable" then some (.i32 8)
    else
      match cls with
    | "androidx/compose/runtime/Composer" =>
      match field with | "Companion" => some (.ext .composerCompanion) | _ => none
    | "androidx/compose/ui/Modifier" =>
      match field with | "Companion" => some (.ext .modifierCompanion) | _ => none
    | "androidx/compose/ui/Alignment" =>
      match field with | "Companion" => some (.ext .alignmentCompanion) | _ => none
    | "androidx/compose/foundation/layout/BoxScopeInstance" =>
      match field with | "INSTANCE" => some (.ext .boxScopeInstance) | _ => none
    | "androidx/compose/ui/node/ComposeUiNode" =>
      match field with | "Companion" => some (.ext .composeUiNodeCompanion) | _ => none
    | "androidx/compose/ui/geometry/Offset" =>
      match field with | "Companion" => some (.ext .offsetCompanion) | _ => none
    | "kotlin/coroutines/EmptyCoroutineContext" =>
      match field with | "INSTANCE" => some (.ext .emptyCoroContext) | _ => none
    | "com/alexvanyo/composelife/ui/cells/resources/Strings" =>
      match field with | "INSTANCE" => some (.ext .stringsInstance) | _ => none
    | "kotlin/Unit" =>
      match field with | "INSTANCE" => some (.ext .unitObj) | _ => none
    | _ => none
  stepNewClass st cls :=
    match cls with
    | "java/util/ArrayList" =>
      if useFastLists then
        let (id, hp') := sboAllocList st.heap []
        .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef id) :: st.stack, heap := hp' })
      else
        .inl (some { st with pc := st.pc + 1, stack := .allocRef "java/util/ArrayList" :: st.stack })
    | _ =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsm name _desc :=
    match bsm with
    | "LambdaMetafactory" => sboStepInvokeDynamic st name
    | _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      if checkDescs && !sboHookDescOk 0 cls method desc then .inr none
      else sboInvokeSpecialCore st cls method
  stepInvokeStatic st cls method desc :=
    if method == "checkNotNullParameter" && (!checkDescs || desc == "(Ljava/lang/Object;Ljava/lang/String;)V") then
      match st.stack with
      | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else
      match runInvokeStatic st cls method desc with
      | some r => r
      | none =>
        match Jvm.composeStdStaticStep st method with
        | some r => r
        | none =>
          match Jvm.kotlinCoroStdStaticStep st method (.ext .coroSuspended) with
          | some r => r
          | none =>
            if checkDescs && !sboHookDescOk 1 cls method desc then .inr none
            else sboInvokeStaticCore st cls method
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      if checkDescs && !sboHookDescOk 2 cls method desc then .inr none
      else sboInvokeVirtualCore st cls method
  stepInvokeInterface st cls method desc :=
    if checkDescs && !sboHookDescOk 3 cls method desc then .inr none
    else sboInvokeInterfaceCore st cls method
private def sboRunSubVoid (hooks : Jvm.JvmHooks SboExt SboHeap) (fuel : Nat)
    (prog : List UiCells.JvmVerification.JvmInstr) (slots : List (Nat × SboVal))
    (st : SboState) (rest : List SboVal) : Option (Option SboState ⊕ Option SboVal) :=
  let subSt := initSboState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (.unit, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def sboRunSubRet (hooks : Jvm.JvmHooks SboExt SboHeap) (fuel : Nat)
    (prog : List UiCells.JvmVerification.JvmInstr) (slots : List (Nat × SboVal))
    (st : SboState) (rest : List SboVal) : Option (Option SboState ⊕ Option SboVal) :=
  let subSt := initSboState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (ret, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

/-- Level-0 leaf hooks for selecting-box overlay proofs. -/
def sboBaseHooks : Jvm.JvmHooks SboExt SboHeap := sboMkHooks

/-- Proof-free list-backed hooks for `FixedSelectingBoxOverlay` 6-loop composition verification. -/
def sboFastListHooks : Jvm.JvmHooks SboExt SboHeap := sboMkHooks (useFastLists := true)

/-- Level-1 compositional hooks dispatching `getInitialHandles`, `$1$1$1$1.<init>`, and
    `$lambda$0$8$1`/`$2`/`$3` to their real lifted JVM bytecode programs (exact descriptors). -/
def sboL1HooksFrom (base sub : Jvm.JvmHooks SboExt SboHeap) : Jvm.JvmHooks SboExt SboHeap :=
  { base with
    stepInvokeSpecial := fun st cls method desc =>
      if cls == "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt$FixedSelectingBoxOverlay$1$1$1$1" &&
         method == "<init>" &&
         desc == "(Landroidx/compose/animation/core/Animatable;Lkotlin/coroutines/Continuation;)V" then
        match st.stack with
        | cont :: anim :: r :: rest =>
          match sboRunSubVoid sub 15 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_init_prog
            [(0, r), (1, anim), (2, cont)] st rest with
          | some res => res
          | none => .inr none
        | _ => .inr none
      else base.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      if cls == "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt" then
        if method == "getInitialHandles" &&
           desc == "(Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox;)Ljava/util/List;" then
          match st.stack with
          | box :: rest =>
            match sboRunSubRet sub 340 FixedSelectingBoxOverlayKt_getInitialHandles_prog [(0, box)] st rest with
            | some res => res
            | none => .inr none
          | _ => .inr none
        else if method == "FixedSelectingBoxOverlay_L6O1Gz0$lambda$0$8$1" &&
            desc == "(Landroidx/compose/runtime/State;)Z" then
          match st.stack with
          | stV :: rest =>
            match sboRunSubRet sub 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_1_prog
              [(0, stV)] st rest with
            | some res => res
            | none => .inr none
          | _ => .inr none
        else if method == "FixedSelectingBoxOverlay_L6O1Gz0$lambda$0$8$2" &&
            desc == "(Landroidx/compose/runtime/State;)Z" then
          match st.stack with
          | stV :: rest =>
            match sboRunSubRet sub 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_2_prog
              [(0, stV)] st rest with
            | some res => res
            | none => .inr none
          | _ => .inr none
        else if method == "FixedSelectingBoxOverlay_L6O1Gz0$lambda$0$8$3" &&
            desc == "(Landroidx/compose/runtime/State;)Z" then
          match st.stack with
          | stV :: rest =>
            match sboRunSubRet sub 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_3_prog
              [(0, stV)] st rest with
            | some res => res
            | none => .inr none
          | _ => .inr none
        else base.stepInvokeStatic st cls method desc
      else base.stepInvokeStatic st cls method desc }

/-- Level-1 compositional hooks (standard heap-backed lists). -/
def sboL1Hooks : Jvm.JvmHooks SboExt SboHeap := sboL1HooksFrom sboBaseHooks sboBaseHooks

/-- Level-1 compositional hooks (fast list-backed, executing REAL lifted `getInitialHandles`,
    `$1$1$1$1.<init>`, and `$lambda$0$8$1`/`$2`/`$3` bytecode with exact descriptors and zero stubs). -/
def sboFastListL1Hooks : Jvm.JvmHooks SboExt SboHeap := sboL1HooksFrom sboFastListHooks sboFastListHooks

/-- Internal simulation twin used to discharge `sbo_fixedOverlay_runJvmRes_eq` after
    statically verifying every exact JVM descriptor in `FixedSelectingBoxOverlay_prog` once
    (avoiding repeated O(L²) Lean 4.28 kernel `String` literal reduction inside 4-handle loops). -/
def sboFastExecHooks : Jvm.JvmHooks SboExt SboHeap :=
  sboMkHooks (useFastLists := true) (checkDescs := false)

def sboFastExecL1Hooks : Jvm.JvmHooks SboExt SboHeap :=
  sboL1HooksFrom sboFastExecHooks sboFastListHooks

private theorem sbo_runJvmRes_congr_prog
    (h1 h2 : Jvm.JvmHooks SboExt SboHeap) (prog : List Jvm.JvmInstr)
    (hZ : h1.isZero? = h2.isZero?)
    (hB : h1.beqRefExt = h2.beqRefExt)
    (hD : h1.extDisjointFromHeap = h2.extDisjointFromHeap)
    (hStep : ∀ ins ∈ prog, ∀ st, Jvm.stepInstr h1 ins st = Jvm.stepInstr h2 ins st) :
    ∀ fuel st, Jvm.runJvmRes h1 fuel prog st = Jvm.runJvmRes h2 fuel prog st
  | 0, _ => rfl
  | fuel + 1, st => by
    unfold Jvm.runJvmRes
    cases hget : prog[st.pc]? with
    | none => rfl
    | some ins =>
      have hmem : ins ∈ prog := List.mem_of_getElem? hget
      have ih : ∀ s, Jvm.runJvmRes h1 fuel prog s = Jvm.runJvmRes h2 fuel prog s :=
        sbo_runJvmRes_congr_prog h1 h2 prog hZ hB hD hStep fuel
      cases ins with
      | ifeq _ | ifne _ | iflt _ | ifge _ | ifgt _ | ifle _
      | ifnull _ | ifnonnull _ | if_icmpeq _ | if_icmpne _ | if_icmplt _
      | if_icmpge _ | if_icmpgt _ | if_icmple _ | if_acmpeq _ | if_acmpne _
      | tableswitch _ _ _ | lookupswitch _ _ =>
        simp only [hZ, hB, hD, ih]
      | _ =>
        dsimp only
        rw [hStep _ hmem st]
        cases Jvm.stepInstr h2 _ st with
        | inl os =>
          cases os with
          | none => rfl
          | some st' => exact ih st'
        | inr ov => cases ov <;> rfl

private theorem sbo_stepInvokeSpecial_eq (cls method desc : String) (st : SboState)
    (hOk : sboHookDescOk 0 cls method desc = true) :
    sboFastListL1Hooks.stepInvokeSpecial st cls method desc =
    sboFastExecL1Hooks.stepInvokeSpecial st cls method desc := by
  dsimp only [sboFastListL1Hooks, sboFastExecL1Hooks, sboL1HooksFrom]
  split
  · rfl
  · dsimp only [sboFastListHooks, sboFastExecHooks, sboMkHooks]
    simp only [hOk, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem sbo_stepInvokeStatic_eq (cls method desc : String) (st : SboState)
    (hOk : (if method == "checkNotNullParameter" then desc == "(Ljava/lang/Object;Ljava/lang/String;)V"
            else sboHookDescOk 1 cls method desc) = true) :
    sboFastListL1Hooks.stepInvokeStatic st cls method desc =
    sboFastExecL1Hooks.stepInvokeStatic st cls method desc := by
  dsimp only [sboFastListL1Hooks, sboFastExecL1Hooks, sboL1HooksFrom]
  split
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · dsimp only [sboFastListHooks, sboFastExecHooks, sboMkHooks]
            by_cases hm : method == "checkNotNullParameter"
            · simp only [hm, ↓reduceIte] at hOk
              simp only [hm, hOk, Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or,
                Bool.and_true, ↓reduceIte]
            · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hOk
              simp only [hm, hOk, Bool.not_true, Bool.and_false, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]
  · dsimp only [sboFastListHooks, sboFastExecHooks, sboMkHooks]
    by_cases hm : method == "checkNotNullParameter"
    · simp only [hm, ↓reduceIte] at hOk
      simp only [hm, hOk, Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or,
        Bool.and_true, ↓reduceIte]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hOk
      simp only [hm, hOk, Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]

private theorem sbo_stepInvokeVirtual_eq (cls method desc : String) (st : SboState)
    (hOk : sboHookDescOk 2 cls method desc = true) :
    sboFastListL1Hooks.stepInvokeVirtual st cls method desc =
    sboFastExecL1Hooks.stepInvokeVirtual st cls method desc := by
  dsimp only [sboFastListL1Hooks, sboFastExecL1Hooks, sboL1HooksFrom,
    sboFastListHooks, sboFastExecHooks, sboMkHooks]
  simp only [hOk, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem sbo_stepInvokeInterface_eq (cls method desc : String) (st : SboState)
    (hOk : sboHookDescOk 3 cls method desc = true) :
    sboFastListL1Hooks.stepInvokeInterface st cls method desc =
    sboFastExecL1Hooks.stepInvokeInterface st cls method desc := by
  dsimp only [sboFastListL1Hooks, sboFastExecL1Hooks, sboL1HooksFrom,
    sboFastListHooks, sboFastExecHooks, sboMkHooks]
  simp only [hOk, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem sbo_stepInvokeSpecialGeneric_congr
    (h1 h2 : Jvm.JvmHooks SboExt SboHeap) (st : SboState) (cls method desc : String)
    (hSp : h1.stepInvokeSpecial st cls method desc = h2.stepInvokeSpecial st cls method desc) :
    Jvm.stepInvokeSpecialGeneric h1 st cls method desc =
    Jvm.stepInvokeSpecialGeneric h2 st cls method desc := by
  unfold Jvm.stepInvokeSpecialGeneric
  simp only [hSp]

private theorem sbo_evalInstanceOf_congr
    (h1 h2 : Jvm.JvmHooks SboExt SboHeap)
    (hSub : h1.isSubtypeOf = h2.isSubtypeOf)
    (hCi : h1.checkInstanceOf = h2.checkInstanceOf) :
    Jvm.evalInstanceOf h1 = Jvm.evalInstanceOf h2 := by
  funext jh cls v
  unfold Jvm.evalInstanceOf
  cases v <;> simp only [hSub, hCi]

private theorem sbo_stepInvokeStaticGeneric_congr
    (h1 h2 : Jvm.JvmHooks SboExt SboHeap) (st : SboState) (cls method desc : String)
    (hNoFill1 : cls ≠ "kotlin/collections/ArraysKt")
    (hNoFill2 : cls ≠ "kotlin/collections/unsigned/UArraysKt")
    (hSt : h1.stepInvokeStatic st cls method desc = h2.stepInvokeStatic st cls method desc)
    (hBeq : h1.beqExt = h2.beqExt)
    (hEval : Jvm.evalInstanceOf h1 = Jvm.evalInstanceOf h2) :
    Jvm.stepInvokeStaticGeneric h1 st cls method desc =
    Jvm.stepInvokeStaticGeneric h2 st cls method desc := by
  unfold Jvm.stepInvokeStaticGeneric Jvm.stepInvokeStaticKotlin25
  split
  all_goals first
    | (exfalso; exact hNoFill1 rfl)
    | (exfalso; exact hNoFill2 rfl)
    | (rw [hSt, hBeq, hEval])
    | (rw [hSt, hBeq])
    | (rw [hSt, hEval])
    | (rw [hSt])
    | rfl

private theorem sbo_stepInvokeVirtualGeneric_congr
    (h1 h2 : Jvm.JvmHooks SboExt SboHeap) (st : SboState) (cls method desc : String)
    (hVi : h1.stepInvokeVirtual st cls method desc = h2.stepInvokeVirtual st cls method desc) :
    Jvm.stepInvokeVirtualGeneric h1 st cls method desc =
    Jvm.stepInvokeVirtualGeneric h2 st cls method desc := by
  unfold Jvm.stepInvokeVirtualGeneric
  simp only [hVi]

private theorem sbo_stepInvokeInterfaceGeneric_congr
    (h1 h2 : Jvm.JvmHooks SboExt SboHeap) (st : SboState) (cls method desc : String)
    (hIn : h1.stepInvokeInterface st cls method desc = h2.stepInvokeInterface st cls method desc)
    (hSub : h1.isSubtypeOf = h2.isSubtypeOf)
    (hEval : Jvm.evalInstanceOf h1 = Jvm.evalInstanceOf h2) :
    Jvm.stepInvokeInterfaceGeneric h1 st cls method desc =
    Jvm.stepInvokeInterfaceGeneric h2 st cls method desc := by
  unfold Jvm.stepInvokeInterfaceGeneric Jvm.isArrayElemCompat
  rw [hIn, hSub, hEval]

private theorem sbo_stepInstr_eq_of_descOk (ins : Jvm.JvmInstr) (st : SboState)
    (hOk : sboInstrDescOk ins = true) :
    Jvm.stepInstr sboFastListL1Hooks ins st = Jvm.stepInstr sboFastExecL1Hooks ins st := by
  cases ins with
  | invokespecial cls method desc =>
    exact sbo_stepInvokeSpecialGeneric_congr _ _ st cls method desc
      (sbo_stepInvokeSpecial_eq cls method desc st hOk)
  | invokestatic cls method desc =>
    simp only [sboInstrDescOk, Bool.and_eq_true, bne_iff_ne] at hOk
    exact sbo_stepInvokeStaticGeneric_congr _ _ st cls method desc
      hOk.1.1 hOk.1.2
      (sbo_stepInvokeStatic_eq cls method desc st hOk.2) rfl
      (sbo_evalInstanceOf_congr _ _ rfl rfl)
  | invokevirtual cls method desc =>
    exact sbo_stepInvokeVirtualGeneric_congr _ _ st cls method desc
      (sbo_stepInvokeVirtual_eq cls method desc st hOk)
  | invokeinterface cls method desc =>
    exact sbo_stepInvokeInterfaceGeneric_congr _ _ st cls method desc
      (sbo_stepInvokeInterface_eq cls method desc st hOk) rfl
      (sbo_evalInstanceOf_congr _ _ rfl rfl)
  | _ => rfl

private theorem sbo_list_all_split (p : Jvm.JvmInstr → Bool) (xs : List Jvm.JvmInstr) (k : Nat)
    (h1 : (xs.take k).all p = true) (h2 : (xs.drop k).all p = true) :
    xs.all p = true := by
  have hcat : xs.take k ++ xs.drop k = xs := List.take_append_drop k xs
  rw [← hcat, List.all_append, h1, h2]
  rfl

private theorem sbo_fixedOverlay_all_descOk :
    FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog.all sboInstrDescOk = true := by
  have h1 : (FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog.take 450).all sboInstrDescOk = true := by jvm_rfl
  have h2 : ((FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog.drop 450).take 450).all sboInstrDescOk = true := by jvm_rfl
  have h3 : ((FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog.drop 900).take 450).all sboInstrDescOk = true := by jvm_rfl
  have h4 : (FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog.drop 1350).all sboInstrDescOk = true := by jvm_rfl
  have h34 : (FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog.drop 900).all sboInstrDescOk = true :=
    sbo_list_all_split sboInstrDescOk _ 450 h3 (by simpa [List.drop_drop] using h4)
  have h234 : (FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog.drop 450).all sboInstrDescOk = true :=
    sbo_list_all_split sboInstrDescOk _ 450 h2 (by simpa [List.drop_drop] using h34)
  exact sbo_list_all_split sboInstrDescOk _ 450 h1 h234

theorem sbo_fixedOverlay_runJvmRes_eq (fuel : Nat) (st : SboState) :
    Jvm.runJvmRes sboFastListL1Hooks fuel FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog st =
    Jvm.runJvmRes sboFastExecL1Hooks fuel FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog st := by
  refine sbo_runJvmRes_congr_prog sboFastListL1Hooks sboFastExecL1Hooks
    FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog rfl rfl rfl ?_ fuel st
  intro ins hmem s
  exact sbo_stepInstr_eq_of_descOk ins s (List.all_eq_true.mp sbo_fixedOverlay_all_descOk ins hmem)

/-- Level-2 hooks dispatching `$1$1$1$1.create` and `$1$1$1$1.invokeSuspend`. -/
def sboL2Hooks : Jvm.JvmHooks SboExt SboHeap :=
  sboMkHooks
    (runInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt$FixedSelectingBoxOverlay$1$1$1$1" =>
        match method, desc, st.stack with
        | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
            cont :: arg :: r :: rest =>
          sboRunSubRet sboL1Hooks 25 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_create_prog
            [(0, r), (1, arg), (2, cont)] st rest
        | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: r :: rest =>
          sboRunSubRet sboBaseHooks 50 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_invokeSuspend_prog
            [(0, r), (1, res)] st rest
        | _, _, _ => none
      | _ => none)

/-- Level-3 hooks dispatching `$1$1$1$1.invoke` (for the `invoke_1` bridge). -/
def sboL3Hooks : Jvm.JvmHooks SboExt SboHeap :=
  sboMkHooks
    (runInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt$FixedSelectingBoxOverlay$1$1$1$1" =>
        match method, desc, st.stack with
        | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            cont :: sc :: r :: rest =>
          sboRunSubRet sboL2Hooks 30 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_invoke_prog
            [(0, r), (1, sc), (2, cont)] st rest
        | _, _, _ => none
      | _ => none)

theorem sbo_stepUntil_proj {α : Type}
    (hooks : Jvm.JvmHooks SboExt SboHeap)
    (stopPc fuel : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (instrs : List Jvm.JvmInstr)
    (st : SboState) (rem : Nat) (nextStack : List SboVal)
    (nextJvmHeap : Jvm.JvmHeap SboExt) (nextHeap : SboHeap)
    (proj : (Nat → SboVal) → α) (expected : α)
    (hProj :
      (Jvm.stepFastUntil hooks stopPc fuel prog pc instrs st).map (fun (r, is, s) =>
        (r, is, s.pc, s.stack, s.jvmHeap, s.heap, proj s.locals)) =
      some (rem, prog.drop stopPc, stopPc, nextStack, nextJvmHeap, nextHeap, expected)) :
    ∃ locs',
      Jvm.runJvmResFast hooks fuel prog pc instrs st =
        Jvm.runJvmResFast hooks rem prog stopPc (prog.drop stopPc)
          ⟨stopPc, nextStack, locs', nextJvmHeap, nextHeap⟩ ∧
      proj locs' = expected := by
  cases h : Jvm.stepFastUntil hooks stopPc fuel prog pc instrs st with
  | none => simp [h] at hProj
  | some p =>
    rcases p with ⟨r, is, s⟩
    rcases s with ⟨spc, sstk, slocs, sjh, shp⟩
    simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
    rcases hProj with ⟨hr, his, hpc, hstk, hjh, hhp, hP⟩
    have hrun := Jvm.runJvmResFast_of_stepFastUntil hooks stopPc fuel prog pc instrs st _ _ _ h
    subst hr his hpc hstk hjh hhp
    exact ⟨slocs, hrun, hP⟩

theorem sbo_finish_proj {α : Type}
    (hooks : Jvm.JvmHooks SboExt SboHeap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (instrs : List Jvm.JvmInstr)
    (st : SboState) (retVal : SboVal) (proj : SboState → α) (expected : α)
    (hProj :
      (Jvm.runJvmResFast hooks fuel prog pc instrs st).map (fun (v, s) => (v, proj s)) =
      some (retVal, expected)) :
    ∃ endSt,
      Jvm.runJvmResFast hooks fuel prog pc instrs st = some (retVal, endSt) ∧
      proj endSt = expected := by
  cases h : Jvm.runJvmResFast hooks fuel prog pc instrs st with
  | none => simp [h] at hProj
  | some p =>
    rcases p with ⟨v, s⟩
    simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
    rcases hProj with ⟨rfl, hP⟩
    exact ⟨s, rfl, hP⟩

theorem sbo_step_roundOffset
    {fuel pc : Nat} {prog rest : List Jvm.JvmInstr}
    {off rounded : UInt64} (hRound : sboRoundOffset? off = some rounded)
    {srest : List SboVal} {locs : Nat → SboVal} {jh : Jvm.JvmHeap SboExt} {hp : SboHeap} :
    Jvm.runJvmResFast sboBaseHooks (fuel + 1) prog pc
      (.invokestatic "androidx/compose/ui/unit/IntOffsetKt" "round-k-4lQ0M" "(J)J" :: rest)
      ⟨pc, .i64 off :: srest, locs, jh, hp⟩ =
    Jvm.runJvmResFast sboBaseHooks fuel prog (pc + 1) rest
      ⟨pc + 1, .i64 rounded :: srest, locs, jh, hp⟩ := by
  have hstep :
      Jvm.stepInstr sboBaseHooks
        (.invokestatic "androidx/compose/ui/unit/IntOffsetKt" "round-k-4lQ0M" "(J)J")
        ⟨pc, .i64 off :: srest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i64 rounded :: srest, locs, jh, hp⟩) := by
    change (match sboRoundOffset? off with
      | some r => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i64 r :: srest) locs jh hp))
      | none => Sum.inr none) = _
    rw [hRound]
  exact Jvm.runJvmResFast_step_of_stepInstr sboBaseHooks rfl (by simp) hstep rfl

end UiCells.KotlinJvmVerification

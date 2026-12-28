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

private abbrev sboClsFixedBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox"
private abbrev sboClsTransientBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox"
private abbrev sboClsAnimEffect : String :=
  "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt$FixedSelectingBoxOverlay$1$1$1$1"
private abbrev sboClsGridAnchors : String :=
  "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d"
private abbrev sboClsHandleState : String :=
  "com/alexvanyo/composelife/ui/cells/HandleState"
private abbrev sboClsSelHandleState : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"
private abbrev sboClsAnchoredState : String :=
  "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState"
private abbrev sboClsAnimatable : String :=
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

/-- Subtract two packed `Offset` values component-wise. -/
def sboMinusOffset (a b : UInt64) : UInt64 :=
  let ax := Float32.ofBits (a >>> 32).toUInt32
  let ay := Float32.ofBits a.toUInt32
  let bx := Float32.ofBits (b >>> 32).toUInt32
  let by_ := Float32.ofBits b.toUInt32
  sboPackOffset (ax - bx) (ay - by_)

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
  roundFn : UInt64 → UInt64 := fun o => o
  animateSuspends : Bool := true
  animateTargets : List UInt64 := []
  launchedEffects : Nat := 0
  anchorUpdates : Nat := 0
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

private def sboMkHooks
    (useFastLists : Bool := false)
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
      match cls with
      | "java/lang/Object" =>
        match method, desc, st.stack with
        | "<init>", "()V", .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "java/util/ArrayList" =>
        match method, desc, st.stack with
        | "<init>", "(I)V", .i32 _ :: .ext (.listRef _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
        match method, desc, st.stack with
        | "<init>", "(ILkotlin/coroutines/Continuation;)V", cont :: .i32 arity :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "arity" (.i32 arity)
          let h2 := h1.writeField addr "completion" cont
          let h3 := h2.writeField addr "label" (.i32 0)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
        | _, _, _ => .inr none
      | "androidx/compose/animation/core/Animatable" =>
        match method, desc, st.stack with
        | "<init>", _, _ :: .i32 _ :: _ :: vis :: _ :: initV :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance sboClsAnimatable [("initialValue", initV), ("vis", vis)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d" =>
        match method, desc, st.stack with
        | "<init>", _, _ :: cw :: .f32 sc :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance sboClsGridAnchors [("scale", .f32 sc), ("cellWindow", cw)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/Object;Landroidx/compose/animation/core/AnimationSpec;Lkotlin/jvm/functions/Function1;)V",
            confirm :: _spec :: initV :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance sboClsAnchoredState
            [("initialValue", initV), ("targetValue", initV), ("currentValue", initV), ("confirmValueChange", confirm)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/HandleState" =>
        match method, desc, st.stack with
        | "<init>", "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;)V",
            adState :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance sboClsHandleState [("state", adState)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState" =>
        match method, desc, st.stack with
        | "<init>", _,
            .f32 sc :: _coro :: _setSel :: _opp :: _vert :: _horiz :: _anim :: hs :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance sboClsSelHandleState
            [("state", hs), ("scaledCellPixelSize", .f32 sc),
             ("confirmValueChange", .ext (.confirmFn true)),
             ("offsetCalculator", .ext (.offsetCalcFn 0))])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt$FixedSelectingBoxOverlay$1$1$1$1" =>
        match method, desc, st.stack with
        | "<init>", "(Landroidx/compose/animation/core/Animatable;Lkotlin/coroutines/Continuation;)V",
            cont :: anim :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance sboClsAnimEffect
            [("$animatable", anim), ("completion", cont), ("label", .i32 0)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "java/lang/IllegalStateException" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/String;)V", msg :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance sboClsIllegalState [("message", msg)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeStatic st cls method desc :=
    if method == "checkNotNullParameter" then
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
            match cls with
            | "java/lang/Float" =>
              match method, desc, st.stack with
              | "valueOf", "(F)Ljava/lang/Float;", .f32 f :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
              | _, _, _ => .inr none
            | "java/lang/Long" =>
              match method, desc, st.stack with
              | "valueOf", "(J)Ljava/lang/Long;", .i64 v :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .boxedLong v :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/ui/geometry/Offset" =>
              match method, desc, st.stack with
              | "box-impl", "(J)Landroidx/compose/ui/geometry/Offset;", .i64 v :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset v) :: rest })
              | "times-tuRUvjQ", "(JF)J", .f32 s :: .i64 v :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i64 (sboScaleOffset v s) :: rest })
              | "div-tuRUvjQ", "(JF)J", .f32 s :: .i64 v :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i64 (sboDivOffset v s) :: rest })
              | "minus-MK-Hz9U", "(JJ)J", .i64 b :: .i64 a :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i64 (sboMinusOffset a b) :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/ui/unit/IntOffset" =>
              match method, desc, st.stack with
              | "box-impl", "(J)Landroidx/compose/ui/unit/IntOffset;", .i64 v :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset v) :: rest })
              | "getX-impl", "(J)I", .i64 v :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i32 (v >>> 32).toUInt32 :: rest })
              | "getY-impl", "(J)I", .i64 v :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i32 v.toUInt32 :: rest })
              | "plus-qkQi6aY", "(JJ)J", .i64 b :: .i64 a :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i64 (sboPlusIntOffset a b) :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/ui/unit/IntOffsetKt" =>
              match method, desc, st.stack with
              | "round-k-4lQ0M", "(J)J", .i64 v :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.roundFn v) :: rest })
              | _, _, _ => .inr none
            | "com/alexvanyo/composelife/model/CellWindow" =>
              match method, desc, st.stack with
              | "box-impl", "(Landroidx/compose/ui/unit/IntRect;)Lcom/alexvanyo/composelife/model/CellWindow;",
                  cw :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := cw :: rest })
              | "getTopLeft-nOcc-ac", "(Landroidx/compose/ui/unit/IntRect;)J", .ext (.cellWindow tl) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i64 tl :: rest })
              | _, _, _ => .inr none
            | "kotlin/collections/CollectionsKt" =>
              match method, desc, st.stack with
              | "listOf", "([Ljava/lang/Object;)Ljava/util/List;", .heapRef arrAddr :: rest =>
                match st.jvmHeap.get? arrAddr with
                | some (.objArray _ elems) =>
                  let (id, hp') := sboAllocList st.heap elems.toList
                  .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef id) :: rest, heap := hp' })
                | _ => .inr none
              | "collectionSizeOrDefault", "(Ljava/lang/Iterable;I)I", .i32 _ :: .ext (.listRef id) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat (sboGetList st.heap id).length) :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/animation/core/Animatable" =>
              match method, desc, st.stack with
              | "animateTo$default", _,
                  _ :: .i32 _ :: _ :: _ :: _ :: _ :: .ext (.boxedOffset target) :: .heapRef _ :: rest =>
                let ret : SboVal := if st.heap.animateSuspends then .ext .coroSuspended else .ext .unitObj
                .inl (some {
                  st with
                  pc := st.pc + 1
                  stack := ret :: rest
                  heap := { st.heap with animateTargets := target :: st.heap.animateTargets }
                })
              | _, _, _ => .inr none
            | "androidx/compose/animation/core/AnimationSpecKt" =>
              match method, desc, st.stack with
              | "spring$default", _, _ :: .i32 _ :: _ :: .f32 _ :: .f32 _ :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .springSpec :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/animation/core/VectorConvertersKt" =>
              match method, desc, st.stack with
              | "getVectorConverter", _, .ext .offsetCompanion :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .vectorConverter :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/animation/core/VisibilityThresholdsKt" =>
              match method, desc, st.stack with
              | "getVisibilityThreshold", _, .ext .offsetCompanion :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i64 (sboPackOffset (Float32.ofBits 0x3f000000) (Float32.ofBits 0x3f000000)) :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/runtime/SnapshotStateKt" =>
              match method, desc, st.stack with
              | "mutableStateOf$default", _, _ :: .i32 _ :: _ :: initV :: rest =>
                let id := st.heap.nextMutStateId
                let hp' := sboWriteMutState { st.heap with nextMutStateId := id + 1 } id initV
                .inl (some { st with pc := st.pc + 1, stack := .ext (.mutState id) :: rest, heap := hp' })
              | _, _, _ => .inr none
            | "androidx/compose/runtime/EffectsKt" =>
              match method, desc, st.stack with
              | "createCompositionCoroutineScope", _, .ext (.composer _) :: .ext .emptyCoroContext :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .coroScope :: rest })
              | "LaunchedEffect", _, .i32 _ :: .ext (.composer _) :: _ :: _ :: rest =>
                .inl (some {
                  st with
                  pc := st.pc + 1
                  stack := rest
                  heap := { st.heap with launchedEffects := st.heap.launchedEffects + 1 }
                })
              | _, _, _ => .inr none
            | "androidx/compose/runtime/saveable/SaverKt" =>
              match method, desc, st.stack with
              | "Saver", _, _ :: _ :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .saver :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/runtime/saveable/RememberSaveableKt" =>
              match method, desc, st.stack with
              | "rememberSaveable", _, .i32 _ :: .ext (.composer _) :: _init :: _saver :: _inputs :: rest =>
                let (addr, h') := st.jvmHeap.allocFast (.instance sboClsAnchoredState
                  [("targetValue", .ext (.boxedIntOffset 0)), ("currentValue", .ext (.boxedIntOffset 0))])
                .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
              | _, _, _ => .inr none
            | "androidx/compose/foundation/layout/BoxKt" =>
              match method, desc, st.stack with
              | "maybeCachedBoxMeasurePolicy", _, .i32 _ :: .ext .alignmentTopStart :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .measurePolicy :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/foundation/layout/SizeKt" =>
              match method, desc, st.stack with
              | "fillMaxSize$default", _, _ :: .i32 _ :: .f32 _ :: .ext (.modifier tags) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["fillMaxSize"])) :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/foundation/layout/OffsetKt" =>
              match method, desc, st.stack with
              | "offset", _, _ :: .ext (.modifier tags) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["offset"])) :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/ui/graphics/GraphicsLayerModifierKt" =>
              match method, desc, st.stack with
              | "graphicsLayer", _, _ :: .ext (.modifier tags) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["graphicsLayer"])) :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/ui/semantics/SemanticsModifierKt" =>
              match method, desc, st.stack with
              | "semantics$default", _, _ :: .i32 _ :: _ :: .i32 _ :: .ext (.modifier tags) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["semantics"])) :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/ui/semantics/SemanticsPropertiesKt" =>
              match method, desc, st.stack with
              | "setContentDescription", _, .str descStr :: .ext .semanticsReceiver :: rest =>
                .inl (some {
                  st with
                  pc := st.pc + 1
                  stack := rest
                  heap := { st.heap with contentDesc := some descStr }
                })
              | _, _, _ => .inr none
            | "androidx/compose/foundation/interaction/InteractionSourceKt" =>
              match method, desc, st.stack with
              | "MutableInteractionSource", "()Landroidx/compose/foundation/interaction/MutableInteractionSource;", rest =>
                let id := st.heap.nextInteractionId
                .inl (some {
                  st with
                  pc := st.pc + 1
                  stack := .ext (.interactionSource id) :: rest
                  heap := { st.heap with nextInteractionId := id + 1 }
                })
              | _, _, _ => .inr none
            | "androidx/compose/foundation/interaction/DragInteractionKt" =>
              match method, desc, st.stack with
              | "collectIsDraggedAsState", _, .i32 _ :: .ext (.composer _) :: .ext (.interactionSource id) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.boolState (sboFlagAt st.heap.draggedFlags id)) :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/foundation/interaction/HoverInteractionKt" =>
              match method, desc, st.stack with
              | "collectIsHoveredAsState", _, .i32 _ :: .ext (.composer _) :: .ext (.interactionSource id) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.boolState (sboFlagAt st.heap.hoveredFlags id)) :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/foundation/interaction/PressInteractionKt" =>
              match method, desc, st.stack with
              | "collectIsPressedAsState", _, .i32 _ :: .ext (.composer _) :: .ext (.interactionSource id) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.boolState (sboFlagAt st.heap.pressedFlags id)) :: rest })
              | _, _, _ => .inr none
            | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" =>
              match method, desc, st.stack with
              | "parameterizedStringResolver", _, .i32 _ :: .ext (.composer _) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .paramStrResolver :: rest })
              | _, _, _ => .inr none
            | "com/alexvanyo/composelife/ui/cells/resources/Strings_nonAndroidKt" =>
              match method, desc, st.stack with
              | "SelectingBoxHandle", _, .i32 y :: .i32 x :: .ext .stringsInstance :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr x y) :: rest })
              | _, _, _ => .inr none
            | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt" =>
              match method, desc, st.stack with
              | "anchoredDraggable2D$default", _,
                  _ :: .i32 _ :: _ :: .i32 _ :: .i32 _ :: _ :: .ext (.modifier tags) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["anchoredDraggable2D"])) :: rest })
              | _, _, _ => .inr none
            | "com/alexvanyo/composelife/ui/cells/CellStateDragAndDrop_desktopKt" =>
              match method, desc, st.stack with
              | "cellStateDragAndDropSource", _,
                  .i32 _ :: .ext (.composer _) :: _ :: .ext (.modifier tags) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["cellStateDragAndDropSource"])) :: rest })
              | _, _, _ => .inr none
            | "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt" =>
              match method, desc, st.stack with
              | "boxLayoutByHandles", _, _ :: _ :: _ :: _ :: .ext (.modifier tags) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["boxLayoutByHandles"])) :: rest })
              | _, _, _ => .inr none
            | "com/alexvanyo/composelife/ui/cells/SelectingBoxKt" =>
              match method, desc, st.stack with
              | "SelectingBox-iJQMabo", _, .i32 _ :: .i32 _ :: .ext (.composer _) :: .i64 _ :: .ext (.modifier tags) :: rest =>
                .inl (some {
                  st with
                  pc := st.pc + 1
                  stack := rest
                  heap := { st.heap with selectingBoxMods := some tags }
                })
              | _, _, _ => .inr none
            | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt" =>
              match method, desc, st.stack with
              | "SelectionHandle-FNF3uiM", _,
                  .i32 _ :: .i32 _ :: .ext (.composer _) :: .i64 _ :: .ext (.modifier tags) :: .i32 act :: rest =>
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
              | _, _, _ => .inr none
            | "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt" =>
              match method, desc, st.stack with
              | "getInitialHandles", _, _box :: rest =>
                let (id, hp') := sboAllocList st.heap
                  [.ext (.boxedOffset 0), .ext (.boxedOffset 0), .ext (.boxedOffset 0), .ext (.boxedOffset 0)]
                .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef id) :: rest, heap := hp' })
              | "FixedSelectingBoxOverlay_L6O1Gz0$lambda$0$8$1", _, .ext (.boolState b) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
              | "FixedSelectingBoxOverlay_L6O1Gz0$lambda$0$8$2", _, .ext (.boolState b) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
              | "FixedSelectingBoxOverlay_L6O1Gz0$lambda$0$8$3", _, .ext (.boolState b) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
              | "FixedSelectingBoxOverlay-L6O1Gz0", _,
                  .i32 _ :: .i32 _ :: .ext (.composer _) :: _ :: _ :: .f32 _ :: _ :: _ :: _ :: rest =>
                .inl (some {
                  st with
                  pc := st.pc + 1
                  stack := rest
                  heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 }
                })
              | _, _, _ => .inr none
            | "com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt" =>
              match method, desc, st.stack with
              | "TransientSelectingBoxOverlay-0ghyQm8", _,
                  .i32 _ :: .i32 _ :: .ext (.composer _) :: _ :: _ :: .f32 _ :: _ :: rest =>
                .inl (some {
                  st with
                  pc := st.pc + 1
                  stack := rest
                  heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 }
                })
              | _, _, _ => .inr none
            | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "androidx/compose/runtime/Composer$Companion" =>
        match method, desc, st.stack with
        | "getEmpty", "()Ljava/lang/Object;", .ext .composerCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/Alignment$Companion" =>
        match method, desc, st.stack with
        | "getTopStart", "()Landroidx/compose/ui/Alignment;", .ext .alignmentCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .alignmentTopStart :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/node/ComposeUiNode$Companion" =>
        match method, desc, st.stack with
        | _, _, .ext .composeUiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda method 0) :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/geometry/Offset$Companion" =>
        match method, desc, st.stack with
        | "getZero-F1C5BW0", "()J", .ext .offsetCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/geometry/Offset" =>
        match method, desc, st.stack with
        | "unbox-impl", "()J", .ext (.boxedOffset v) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/unit/IntOffset" =>
        match method, desc, st.stack with
        | "unbox-impl", "()J", .ext (.boxedIntOffset v) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/geometry/Rect" =>
        match method, desc, st.stack with
        | "getTopLeft-F1C5BW0", "()J", .ext (.rect tl _ _ _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 tl :: rest })
        | "getTopRight-F1C5BW0", "()J", .ext (.rect _ tr _ _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 tr :: rest })
        | "getBottomRight-F1C5BW0", "()J", .ext (.rect _ _ br _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 br :: rest })
        | "getBottomLeft-F1C5BW0", "()J", .ext (.rect _ _ _ bl) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 bl :: rest })
        | "translate-k-4lQ0M", "(J)Landroidx/compose/ui/geometry/Rect;", .i64 delta :: .ext (.rect tl tr br bl) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.rect (sboMinusOffset tl delta) (sboMinusOffset tr delta)
            (sboMinusOffset br delta) (sboMinusOffset bl delta)) :: rest })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
        match method, desc, st.stack with
        | "getValue", "()Ljava/lang/Object;", .ext (.sessionValue innerAddr) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .heapRef innerAddr :: rest })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox" =>
        match method, desc, st.stack with
        | "getPreviousTransientSelectingBox", _, recv :: rest =>
          match st.jvmHeap.readField? recv "previousTransientSelectingBox" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getTopLeft-nOcc-ac", "()J", recv :: rest =>
          match st.jvmHeap.readField? recv "topLeft" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getWidth", "()I", recv :: rest =>
          match st.jvmHeap.readField? recv "width" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getHeight", "()I", recv :: rest =>
          match st.jvmHeap.readField? recv "height" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox" =>
        match method, desc, st.stack with
        | "getRect", "()Landroidx/compose/ui/geometry/Rect;", recv :: rest =>
          match st.jvmHeap.readField? recv "rect" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" =>
        match method, desc, st.stack with
        | "getCurrentValue", "()Ljava/lang/Object;", recv :: rest =>
          match st.jvmHeap.readField? recv "currentValue" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getTargetValue", "()Ljava/lang/Object;", recv :: rest =>
          match st.jvmHeap.readField? recv "targetValue" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "updateAnchors", _, _newTarget :: _newAnchors :: .heapRef _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with anchorUpdates := st.heap.anchorUpdates + 1 }
          })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/HandleState" =>
        match method, desc, st.stack with
        | "getState", _, recv :: rest =>
          match st.jvmHeap.readField? recv "state" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState" =>
        match method, desc, st.stack with
        | "getState", _, recv :: rest =>
          match st.jvmHeap.readField? recv "state" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getConfirmValueChange", _, recv :: rest =>
          match st.jvmHeap.readField? recv "confirmValueChange" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getOffsetCalculator", _, recv :: rest =>
          match st.jvmHeap.readField? recv "offsetCalculator" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "java/util/ArrayList" =>
        match method, desc, st.stack with
        | "add", "(Ljava/lang/Object;)Z", elem :: .ext (.listRef id) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := sboAppendList st.heap id elem })
        | "add", "(Ljava/lang/Object;)Z", elem :: .heapRef colAddr :: rest =>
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
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, desc, st.stack with
      | "startRestartGroup", "(I)Landroidx/compose/runtime/Composer;", _ :: c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := c :: rest })
      | "startReplaceGroup", "(I)V", _ :: .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endReplaceGroup", "()V", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "startMovableGroup", "(ILjava/lang/Object;)V", _ :: _ :: .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endMovableGroup", "()V", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "joinKey", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;", _ :: a :: .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := a :: rest })
      | "changed", _, _ :: .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "changedInstance", _, _ :: .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "shouldExecute", "(ZI)Z", _ :: _ :: .ext (.composer exec) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
      | "rememberedValue", "()Ljava/lang/Object;", .ext (.composer _) :: rest =>
        match st.heap.rememberQueue with
        | v :: vs =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := v :: rest
            heap := { st.heap with rememberQueue := vs }
          })
        | [] => .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | "updateRememberedValue", "(Ljava/lang/Object;)V", _ :: .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getApplier", "()Landroidx/compose/runtime/Applier;", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
      | "getCurrentCompositionLocalMap", "()Landroidx/compose/runtime/CompositionLocalMap;",
          .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
      | "getInserting", "()Z", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
      | "startReusableNode", "()V", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "createNode", "(Lkotlin/jvm/functions/Function0;)V", _ :: .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "useNode", "()V", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endNode", "()V", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "skipToGroupEnd", "()V", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with skipped := true } })
      | "endRestartGroup", "()Landroidx/compose/runtime/ScopeUpdateScope;", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .scopeUpdateScope :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/ScopeUpdateScope" =>
      match method, desc, st.stack with
      | "updateScope", "(Lkotlin/jvm/functions/Function2;)V", _ :: .ext .scopeUpdateScope :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with updateScopeCalls := st.heap.updateScopeCalls + 1 }
        })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/State" =>
      match method, desc, st.stack with
      | "getValue", "()Ljava/lang/Object;", .ext (.boolState b) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedBool b :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/MutableState" =>
      match method, desc, st.stack with
      | "getValue", "()Ljava/lang/Object;", .ext (.mutState id) :: rest =>
        match sboReadMutState st.heap id with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "setValue", "(Ljava/lang/Object;)V", v :: .ext (.mutState id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := sboWriteMutState st.heap id v })
      | _, _, _ => .inr none
    | "androidx/compose/ui/graphics/GraphicsLayerScope" =>
      match method, desc, st.stack with
      | "getSize-NH-jbRc", "()J", .ext (.graphicsLayerScope sz) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 sz :: rest })
      | "setTranslationX", "(F)V", .f32 tx :: .ext (.graphicsLayerScope _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with translationX := some tx } })
      | "setTranslationY", "(F)V", .f32 ty :: .ext (.graphicsLayerScope _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with translationY := some ty } })
      | _, _, _ => .inr none
    | "kotlin/jvm/functions/Function0" =>
      match method, desc, st.stack with
      | "invoke", "()Ljava/lang/Object;", .ext (.offsetCalcFn off) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset off) :: rest })
      | _, _, _ => .inr none
    | "kotlin/jvm/functions/Function1" =>
      match method, desc, st.stack with
      | "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: .ext (.confirmFn b) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedBool b :: rest })
      | "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;", .ext (.paramStr x y) :: .ext .paramStrResolver :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str ("Handle(" ++ toString x ++ "," ++ toString y ++ ")") :: rest })
      | _, _, _ => .inr none
    | "java/util/List" =>
      match method, desc, st.stack with
      | "size", "()I", .ext (.listRef id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat (sboGetList st.heap id).length) :: rest })
      | "size", "()I", .heapRef colAddr :: rest =>
        match Jvm.extractListArray? st.jvmHeap colAddr with
        | some elems => .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat elems.size) :: rest })
        | none => .inr none
      | "get", "(I)Ljava/lang/Object;", .i32 idx :: .ext (.listRef id) :: rest =>
        match (sboGetList st.heap id)[idx.toNat]? with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "get", "(I)Ljava/lang/Object;", .i32 idx :: .heapRef colAddr :: rest =>
        match Jvm.extractListArray? st.jvmHeap colAddr with
        | some elems =>
          if h : idx.toNat < elems.size then
            .inl (some { st with pc := st.pc + 1, stack := elems[idx.toNat] :: rest })
          else .inr none
        | none => .inr none
      | _, _, _ => .inr none
    | "java/util/Collection" =>
      match method, desc, st.stack with
      | "add", "(Ljava/lang/Object;)Z", elem :: .ext (.listRef id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := sboAppendList st.heap id elem })
      | "add", "(Ljava/lang/Object;)Z", elem :: .heapRef colAddr :: rest =>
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
      | _, _, _ => .inr none
    | "java/lang/Iterable" =>
      match method, desc, st.stack with
      | "iterator", "()Ljava/util/Iterator;", .ext (.listRef id) :: rest =>
        let (itId, hp') := sboAllocIter st.heap (sboGetList st.heap id)
        .inl (some { st with pc := st.pc + 1, stack := .ext (.iterRef itId) :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "java/util/Iterator" =>
      match method, desc, st.stack with
      | "hasNext", "()Z", .ext (.iterRef itId) :: rest =>
        let has := !(sboGetIter st.heap itId).isEmpty
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if has then 1 else 0) :: rest })
      | "next", "()Ljava/lang/Object;", .ext (.iterRef itId) :: rest =>
        match sboGetIter st.heap itId with
        | x :: xs =>
          .inl (some { st with pc := st.pc + 1, stack := x :: rest, heap := sboSetIter st.heap itId xs })
        | [] => .inr none
      | _, _, _ => .inr none
    | _ => .inr none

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
    `$lambda$0$8$1`/`$2`/`$3` to their lifted bytecode. -/
def sboL1Hooks : Jvm.JvmHooks SboExt SboHeap :=
  sboMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt$FixedSelectingBoxOverlay$1$1$1$1" =>
        match method, desc, st.stack with
        | "<init>", "(Landroidx/compose/animation/core/Animatable;Lkotlin/coroutines/Continuation;)V",
            cont :: anim :: r :: rest =>
          sboRunSubVoid sboBaseHooks 15 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_init_prog
            [(0, r), (1, anim), (2, cont)] st rest
        | _, _, _ => none
      | _ => none)
    (runInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt" =>
        match method, desc, st.stack with
        | "getInitialHandles", _, box :: rest =>
          sboRunSubRet sboBaseHooks 340 FixedSelectingBoxOverlayKt_getInitialHandles_prog [(0, box)] st rest
        | "FixedSelectingBoxOverlay_L6O1Gz0$lambda$0$8$1", _, stV :: rest =>
          sboRunSubRet sboBaseHooks 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_1_prog
            [(0, stV)] st rest
        | "FixedSelectingBoxOverlay_L6O1Gz0$lambda$0$8$2", _, stV :: rest =>
          sboRunSubRet sboBaseHooks 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_2_prog
            [(0, stV)] st rest
        | "FixedSelectingBoxOverlay_L6O1Gz0$lambda$0$8$3", _, stV :: rest =>
          sboRunSubRet sboBaseHooks 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_3_prog
            [(0, stV)] st rest
        | _, _, _ => none
      | _ => none)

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

/-! ### 1. `FixedSelectingBoxOverlayKt$FixedSelectingBoxOverlay$1$1$1$1` (5 programs) -/

theorem fixedSelectingBoxOverlay_animEffect_equiv :
    let jh0 : Jvm.JvmHeap SboExt :=
      { objects := #[.instance sboClsAnimatable [],
                     .instance sboClsAnimEffect [("$animatable", .heapRef 0), ("label", .i32 0)]] }
    let jhL1 : Jvm.JvmHeap SboExt :=
      { objects := #[.instance sboClsAnimatable [],
                     .instance sboClsAnimEffect [("$animatable", .heapRef 0), ("label", .i32 1)]] }
    let jhBad : Jvm.JvmHeap SboExt :=
      { objects := #[.instance sboClsAnimatable [],
                     .instance sboClsAnimEffect [("$animatable", .heapRef 0), ("label", .i32 7)]] }
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_init_prog
      (initSboState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.continuation 1))] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes sboL1Hooks 25 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_create_prog
      (initSboState [(0, .heapRef 1), (1, .ext .coroScope), (2, .ext (.continuation 2))] {} jh0) =
      some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 50 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_invokeSuspend_prog
      (initSboState [(0, .heapRef 1), (1, .ext .unitObj)] { animateSuspends := true } jh0) =
      some (.ext .coroSuspended, s) ∧
      s.heap.animateTargets = [0] ∧
      s.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 50 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_invokeSuspend_prog
      (initSboState [(0, .heapRef 1), (1, .ext .unitObj)] {} jhL1) = some (.ext .unitObj, s)) ∧
    (∃ s, Jvm.runJvmResWithHandlers sboBaseHooks [] (fun _ _ => none) 50
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_invokeSuspend_prog
      (initSboState [(0, .heapRef 1), (1, .ext .unitObj)] {} jhBad) = some (.thrown (.heapRef 2), s)) ∧
    (∃ s, Jvm.runJvmRes sboL2Hooks 30 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_invoke_prog
      (initSboState [(0, .heapRef 1), (1, .ext .coroScope), (2, .ext (.continuation 2))]
        { animateSuspends := true } jh0) = some (.ext .coroSuspended, s) ∧
      s.heap.animateTargets = [0]) ∧
    (∃ s, Jvm.runJvmRes sboL3Hooks 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_invoke_1_prog
      (initSboState [(0, .heapRef 1), (1, .ext .coroScope), (2, .ext (.continuation 2))]
        { animateSuspends := true } jh0) = some (.ext .coroSuspended, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 2. `FixedSelectingBoxOverlayKt.getInitialHandles` & All 13 Lambdas (14 programs) -/

theorem fixedSelectingBoxOverlay_getInitialHandles_equiv
    (tl tr br bl : UInt64) (topLeft : UInt64) (w h : UInt32) :
    let jhPrev : Jvm.JvmHeap SboExt :=
      { objects := #[
          .instance sboClsTransientBox [("rect", .ext (.rect tl tr br bl))],
          .instance sboClsFixedBox
            [("topLeft", .i64 topLeft), ("width", .i32 w), ("height", .i32 h),
             ("previousTransientSelectingBox", .heapRef 0)]] }
    let jhDirect : Jvm.JvmHeap SboExt :=
      { objects := #[
          .instance sboClsFixedBox
            [("topLeft", .i64 topLeft), ("width", .i32 w), ("height", .i32 h),
             ("previousTransientSelectingBox", .null)]] }
    -- Branch 1: previousTransientSelectingBox != null -> exact 4 rect corners
    (∃ s, Jvm.runJvmRes sboBaseHooks 340 FixedSelectingBoxOverlayKt_getInitialHandles_prog
      (initSboState [(0, .heapRef 1)] {} jhPrev) = some (.heapRef 3, s) ∧
      Jvm.extractListArray? s.jvmHeap 3 =
        some #[.ext (.boxedOffset tl), .ext (.boxedOffset tr), .ext (.boxedOffset br), .ext (.boxedOffset bl)]) ∧
    -- Branch 2: previousTransientSelectingBox == null -> exact 4 IntOffset-to-Offset corners
    (∃ s, Jvm.runJvmRes sboBaseHooks 340 FixedSelectingBoxOverlayKt_getInitialHandles_prog
      (initSboState [(0, .heapRef 0)] {} jhDirect) = some (.heapRef 2, s) ∧
      Jvm.extractListArray? s.jvmHeap 2 =
        some #[.ext (.boxedOffset (sboIntOffsetToOffset topLeft)),
               .ext (.boxedOffset (sboIntOffsetToOffset (sboPlusIntOffset topLeft (sboPackIntOffset w 0)))),
               .ext (.boxedOffset (sboIntOffsetToOffset (sboPlusIntOffset topLeft (sboPackIntOffset w h)))),
               .ext (.boxedOffset (sboIntOffsetToOffset (sboPlusIntOffset topLeft (sboPackIntOffset 0 h))))]) := by
  dsimp only
  constructor
  · jvm_prove
  · jvm_prove

theorem fixedSelectingBoxOverlay_lambdas_equiv
    (curIo packed off sizePacked : UInt64) (b : Bool) (sc : Float32) :
    let jh0 : Jvm.JvmHeap SboExt :=
      { objects := #[
          .instance sboClsAnchoredState
            [("currentValue", .ext (.boxedIntOffset curIo)),
             ("targetValue", .ext (.boxedIntOffset curIo))],
          .instance sboClsHandleState [("state", .heapRef 0)],
          .instance sboClsSelHandleState
            [("state", .heapRef 1), ("offsetCalculator", .ext (.offsetCalcFn off))]] }
    let hpList : SboHeap :=
      { lists := [(0, [.ext (.mutState 0)])], nextListId := 1,
        mutStateVals := [(0, .ext (.confirmFn b))], nextMutStateId := 1 }
    -- Placeholder confirm lambda always returns true (1)
    (∃ s, Jvm.runJvmRes sboBaseHooks 10 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_1_0_0_prog
      (initSboState [(0, .ext (.boxedIntOffset 0))] {} {}) = some (.i32 1, s)) ∧
    -- Saver.save packs currentValue (x, y) into Long via packInts
    (∃ s, Jvm.runJvmRes sboBaseHooks 45 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_0_0_prog
      (initSboState [(0, .ext .saver), (1, .heapRef 0)] {} jh0) =
      some (.boxedLong (sboPackIntOffset (curIo >>> 32).toUInt32 curIo.toUInt32), s)) ∧
    -- confirmValueChange delegators ($lambda$0$4$1$0$0 and $lambda$0$4$2$0$0)
    (∃ s, Jvm.runJvmRes sboBaseHooks 25 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_1_0_0_prog
      (initSboState [(0, .ext (.listRef 0)), (1, .i32 0), (2, .ext (.boxedIntOffset 0))] hpList {}) =
      some (.i32 (if b then 1 else 0), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 25 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_2_0_0_prog
      (initSboState [(0, .ext (.listRef 0)), (1, .i32 0), (2, .ext (.boxedIntOffset 0))] hpList {}) =
      some (.i32 (if b then 1 else 0), s)) ∧
    -- Saver.restore unpacks packed Long into IntOffset and creates AnchoredDraggable2DState
    (∃ s, Jvm.runJvmRes sboBaseHooks 70 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_1_0_prog
      (initSboState [(0, .ext (.listRef 0)), (1, .i32 0), (2, .i64 packed)] hpList {}) =
      some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "initialValue" =
        some (.ext (.boxedIntOffset (sboPackIntOffset (sboUnpackHi packed) (sboUnpackLo packed))))) ∧
    -- rememberSaveable init rounds initialHandleOffset and creates AnchoredDraggable2DState
    (∃ s, Jvm.runJvmRes sboBaseHooks 30 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_2_0_prog
      (initSboState [(0, .i64 off), (2, .ext (.listRef 0)), (3, .i32 0)] hpList {}) =
      some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "initialValue" = some (.ext (.boxedIntOffset off))) ∧
    -- isDragged / isHovered / isPressed state readers
    (∃ s, Jvm.runJvmRes sboBaseHooks 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_1_prog
      (initSboState [(0, .ext (.boolState b))] {} {}) = some (.i32 (if b then 1 else 0), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_2_prog
      (initSboState [(0, .ext (.boolState b))] {} {}) = some (.i32 (if b then 1 else 0), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_3_prog
      (initSboState [(0, .ext (.boolState b))] {} {}) = some (.i32 (if b then 1 else 0), s)) ∧
    -- Handle .offset lambda rounds offsetCalculator()
    (∃ s, Jvm.runJvmRes sboBaseHooks 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_4_0_prog
      (initSboState [(0, .heapRef 2), (1, .ext .density)] {} jh0) = some (.ext (.boxedIntOffset off), s)) ∧
    -- Handle .graphicsLayer lambda centers by (-width/2f, -height/2f)
    (∃ s, Jvm.runJvmRes sboBaseHooks 70 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_5_0_prog
      (initSboState [(0, .ext (.graphicsLayerScope sizePacked))] {} {}) =
      some (.ext .unitObj, s) ∧
      s.heap.translationX = some ((-Float32.ofBits (sboUnpackHi sizePacked)) / Float32.ofBits 0x40000000) ∧
      s.heap.translationY = some ((-Float32.ofBits (sboUnpackLo sizePacked)) / Float32.ofBits 0x40000000)) ∧
    -- Handle .semantics lambda sets contentDescription from Strings.SelectingBoxHandle(targetValue.x, y)
    (∃ s, Jvm.runJvmRes sboBaseHooks 35 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_6_0_prog
      (initSboState [(0, .heapRef 2), (1, .ext .paramStrResolver), (2, .ext .semanticsReceiver)] {} jh0) =
      some (.ext .unitObj, s) ∧
      s.heap.contentDesc = some ("Handle(" ++ toString (curIo >>> 32).toUInt32 ++ "," ++
        toString curIo.toUInt32 ++ ")")) ∧
    -- Recompose lambda
    (∃ s, Jvm.runJvmRes sboBaseHooks 25 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_1_prog
      (initSboState [(0, .ext (.sessionValue 0)), (1, .ext .setSelectionFn), (2, .ext .getCellStateFn),
        (3, .f32 sc), (4, .ext (.cellWindow 0)), (5, .ext (.modifier [])),
        (6, .i32 0), (7, .i32 0), (8, .ext (.composer true)), (9, .i32 0)] {} {}) =
      some (.ext .unitObj, s) ∧
      s.heap.recomposeCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · cases b <;> jvm_prove
  · cases b <;> jvm_prove
  · jvm_prove
  · jvm_prove
  · cases b <;> jvm_prove
  · cases b <;> jvm_prove
  · cases b <;> jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-! ### 3. `FixedSelectingBoxOverlay` Composable (Active + Skip, 1 program) -/

theorem fixedSelectingBoxOverlay_composable_equiv (sc : Float32) :
    let jh0 : Jvm.JvmHeap SboExt :=
      { objects := #[
          .instance sboClsFixedBox
            [("topLeft", .i64 0), ("width", .i32 4), ("height", .i32 5),
             ("previousTransientSelectingBox", .null)],
          .instance sboClsGridAnchors [],
          .instance sboClsAnimatable [],
          .instance sboClsAnimEffect [],
          .instance sboClsAnchoredState [("targetValue", .ext (.boxedIntOffset 0))],
          .instance sboClsHandleState [("state", .heapRef 4)],
          .instance sboClsSelHandleState
            [("state", .heapRef 5), ("confirmValueChange", .ext (.confirmFn true)),
             ("offsetCalculator", .ext (.offsetCalcFn 0))]] }
    let rq : List SboVal :=
      [ .heapRef 1,
        .ext (.mutState 0), .ext (.mutState 1), .ext (.mutState 2), .ext (.mutState 3),
        .ext .coroScope,
        .heapRef 2, .heapRef 2, .heapRef 2, .heapRef 2,
        .heapRef 3, .heapRef 3, .heapRef 3, .heapRef 3,
        .ext (.lambda "save" 0), .ext (.lambda "rest" 0), .ext (.lambda "init" 0),
        .ext (.lambda "save" 0), .ext (.lambda "rest" 0), .ext (.lambda "init" 0),
        .ext (.lambda "save" 0), .ext (.lambda "rest" 0), .ext (.lambda "init" 0),
        .ext (.lambda "save" 0), .ext (.lambda "rest" 0), .ext (.lambda "init" 0),
        .heapRef 5, .heapRef 5, .heapRef 5, .heapRef 5,
        .ext (.listRef 0),
        .ext (.interactionSource 0), .ext (.lambda "o" 0), .ext (.lambda "g" 0), .ext (.lambda "s" 0),
        .ext (.interactionSource 1), .ext (.lambda "o" 0), .ext (.lambda "g" 0), .ext (.lambda "s" 0),
        .ext (.interactionSource 2), .ext (.lambda "o" 0), .ext (.lambda "g" 0), .ext (.lambda "s" 0),
        .ext (.interactionSource 3), .ext (.lambda "o" 0), .ext (.lambda "g" 0), .ext (.lambda "s" 0) ]
    let hpFlags : SboHeap :=
      { lists := [(0, [.heapRef 6, .heapRef 6, .heapRef 6, .heapRef 6])], nextListId := 1,
        draggedFlags := [true, false, false, false],
        hoveredFlags := [false, true, false, false],
        pressedFlags := [false, false, false, true],
        rememberQueue := rq }
    -- Active path: 4 handles, 4 LaunchedEffects, 4 anchor updates, SelectingBox + 4 SelectionHandles
    (∃ s, Jvm.runJvmRes sboFastListHooks 3400 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog
      (initSboState [(0, .ext (.sessionValue 0)), (1, .ext .setSelectionFn), (2, .ext .getCellStateFn),
        (3, .f32 sc), (4, .ext (.cellWindow 0)), (5, .null),
        (6, .ext (.composer true)), (7, .i32 0), (8, .i32 32)] hpFlags jh0) =
      some (.unit, s) ∧
      s.heap.launchedEffects = 4 ∧
      s.heap.anchorUpdates = 4 ∧
      s.heap.selectingBoxMods = some ["fillMaxSize", "boxLayoutByHandles", "cellStateDragAndDropSource"] ∧
      s.heap.handlesActive = [true, true, false, true] ∧
      s.heap.handlesMods = List.replicate 4 ["offset", "graphicsLayer", "anchoredDraggable2D", "semantics"] ∧
      s.heap.updateScopeCalls = 1) ∧
    -- Skip path
    (∃ s, Jvm.runJvmRes sboFastListHooks 220 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog
      (initSboState [(0, .ext (.sessionValue 0)), (1, .ext .setSelectionFn), (2, .ext .getCellStateFn),
        (3, .f32 sc), (4, .ext (.cellWindow 0)), (5, .ext (.modifier [])),
        (6, .ext (.composer false)), (7, .i32 0), (8, .i32 0)] {} jh0) =
      some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.selectingBoxMods = none ∧
      s.heap.handlesActive = []) := by
  dsimp only
  constructor
  · jvm_prove
  · jvm_prove

/-! ### 4. `TransientSelectingBoxOverlayKt` (12 programs) -/

theorem transientSelectingBoxOverlay_lambdas_equiv
    (tl tr br bl : UInt64) (sc : Float32) (off sizePacked : UInt64) :
    let r : SboVal := .ext (.rect tl tr br bl)
    -- 8 corner offset calculators (4 for list + 4 for boxLayoutByHandles)
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_0_0_prog
      (initSboState [(0, r), (1, .f32 sc)] {} {}) = some (.ext (.boxedOffset (sboScaleOffset tl sc)), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_1_0_prog
      (initSboState [(0, r), (1, .f32 sc)] {} {}) = some (.ext (.boxedOffset (sboScaleOffset tr sc)), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_2_0_prog
      (initSboState [(0, r), (1, .f32 sc)] {} {}) = some (.ext (.boxedOffset (sboScaleOffset br sc)), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_3_0_prog
      (initSboState [(0, r), (1, .f32 sc)] {} {}) = some (.ext (.boxedOffset (sboScaleOffset bl sc)), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_4_0_prog
      (initSboState [(0, r), (1, .f32 sc)] {} {}) = some (.ext (.boxedOffset (sboScaleOffset tl sc)), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_5_0_prog
      (initSboState [(0, r), (1, .f32 sc)] {} {}) = some (.ext (.boxedOffset (sboScaleOffset tr sc)), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_6_0_prog
      (initSboState [(0, r), (1, .f32 sc)] {} {}) = some (.ext (.boxedOffset (sboScaleOffset br sc)), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_7_0_prog
      (initSboState [(0, r), (1, .f32 sc)] {} {}) = some (.ext (.boxedOffset (sboScaleOffset bl sc)), s)) ∧
    -- .offset lambda rounds offsetCalculator()
    (∃ s, Jvm.runJvmRes sboBaseHooks 20 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_8_0_0_prog
      (initSboState [(0, .ext (.offsetCalcFn off)), (1, .ext .density)] {} {}) =
      some (.ext (.boxedIntOffset off), s)) ∧
    -- .graphicsLayer lambda centers by (-width/2f, -height/2f)
    (∃ s, Jvm.runJvmRes sboBaseHooks 70 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_8_1_0_prog
      (initSboState [(0, .ext (.graphicsLayerScope sizePacked))] {} {}) =
      some (.ext .unitObj, s) ∧
      s.heap.translationX = some ((-Float32.ofBits (sboUnpackHi sizePacked)) / Float32.ofBits 0x40000000) ∧
      s.heap.translationY = some ((-Float32.ofBits (sboUnpackLo sizePacked)) / Float32.ofBits 0x40000000)) ∧
    -- Recompose lambda
    (∃ s, Jvm.runJvmRes sboBaseHooks 25 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_1_prog
      (initSboState [(0, .heapRef 0), (1, .f32 sc), (2, .ext (.cellWindow 0)), (3, .ext (.modifier [])),
        (4, .i32 0), (5, .i32 0), (6, .ext (.composer true)), (7, .i32 0)] {} {}) =
      some (.ext .unitObj, s) ∧
      s.heap.recomposeCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem transientSelectingBoxOverlay_composable_equiv (sc : Float32) (tl tr br bl cwTopLeft : UInt64) :
    let jh0 : Jvm.JvmHeap SboExt :=
      { objects := #[.instance sboClsTransientBox [("rect", .ext (.rect tl tr br bl))]] }
    -- Active path: SelectingBox + 4 handles with ONLY handle index 2 active ([false, false, true, false])
    (∃ s, Jvm.runJvmRes sboBaseHooks 1800 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_prog
      (initSboState [(0, .heapRef 0), (1, .f32 sc), (2, .ext (.cellWindow cwTopLeft)), (3, .null),
        (4, .ext (.composer true)), (5, .i32 0), (6, .i32 8)] {} jh0) =
      some (.unit, s) ∧
      s.heap.selectingBoxMods = some ["fillMaxSize", "boxLayoutByHandles"] ∧
      s.heap.handlesActive = [false, false, true, false] ∧
      s.heap.handlesMods = List.replicate 4 ["offset", "graphicsLayer"] ∧
      s.heap.updateScopeCalls = 1) ∧
    -- Skip path
    (∃ s, Jvm.runJvmRes sboBaseHooks 200 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_prog
      (initSboState [(0, .heapRef 0), (1, .f32 sc), (2, .ext (.cellWindow cwTopLeft)), (3, .ext (.modifier [])),
        (4, .ext (.composer false)), (5, .i32 0), (6, .i32 0)] {} jh0) =
      some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.selectingBoxMods = none ∧
      s.heap.handlesActive = []) := by
  dsimp only
  constructor
  · jvm_prove
  · jvm_prove

end UiCells.KotlinJvmVerification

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

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-!
# Formal JVM Bytecode Verification of `:ui-cells` Viewport State Composables

Covers all 19 lifted JVM programs across 6 classes:
1. `MutableCellWindowViewportState` & `$Companion` (5 methods)
2. `MutableCellWindowViewportStateKt` (4 methods: `MutableCellWindowViewportState`,
   `MutableCellWindowViewportState$default`, `rememberMutableCellWindowViewportState`,
   and its `rememberSerializable` init lambda)
3. `TrackingCellWindowViewportStateKt` (6 methods: `rememberTrackingCellWindowViewportState`
   and its 5 Compose state/effect lambdas)
4. `TrackingCellWindowViewportStateKt$rememberTrackingCellWindowViewportState$2`
   (2 methods: `<init>` and `calculateCellWindowViewport`)
5. `TrackingCellWindowViewportStateKt$rememberTrackingCellWindowViewportState$lambda$6$0$$inlined$onDispose$1`
   (2 methods: `<init>` and `dispose`)

Proves:
- `MutableCellWindowViewportState$Companion.<clinit>` initializes `defaultOffset = 0` (`Offset.Zero`)
  and `defaultScaleRange = 0.01f..3f`.
- `MutableCellWindowViewportState` factory, `$default` wrapper (both explicit and all-default masks),
  and `@Composable rememberMutableCellWindowViewportState` construct `MutableCellWindowViewportStateImpl`
  with exact `(offset, scale, scaleRange)`.
- `TrackingCellWindowViewportState.calculateCellWindowViewport` computes exact IEEE-754 Float32
  `scale = min(baseCellHeight / height, baseCellWidth / width)` and
  `offset = topLeft + ((width - 1) * centerX, (height - 1) * centerY)`.
- `rememberTrackingCellWindowViewportState` computes the exact union bounding box across the
  tracked window (single window, multi-window union, and already-included paths), applies
  `cellPadding` symmetrically, updates `previousBoundingBoxes` and `isCurrentBoundingBoxIncludedInPrevious`
  via `DisposableEffect`, and throws `UnsupportedOperationException("Empty collection can't be reduced.")`
  if the reduced window is empty (`trackingWindowSize = 0`).
-/

private abbrev vpcClsMutState : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportState"
private abbrev vpcClsMutStateComp : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportState$Companion"
private abbrev vpcClsMutStateImpl : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl"
private abbrev vpcClsMutStateImplComp : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Companion"
private abbrev vpcClsViewport : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowViewport"
private abbrev vpcClsTracking2 : String :=
  "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportStateKt$rememberTrackingCellWindowViewportState$2"
private abbrev vpcClsOnDispose1 : String :=
  "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportStateKt$rememberTrackingCellWindowViewportState$lambda$6$0$$inlined$onDispose$1"
private abbrev vpcClsIntRect : String :=
  "androidx/compose/ui/unit/IntRect"
private abbrev vpcClsRect : String :=
  "androidx/compose/ui/geometry/Rect"
private abbrev vpcClsCellWindow : String :=
  "com/alexvanyo/composelife/model/CellWindow"
private abbrev vpcClsUnsupportedOp : String :=
  "java/lang/UnsupportedOperationException"

/-- Exact IEEE-754 `Float32` pack of `(x, y)` into Compose's packed `Offset` `UInt64`. -/
def vpcPackOffset (x y : Float32) : UInt64 :=
  (x.toBits.toUInt64 <<< 32) ||| y.toBits.toUInt64

/-- Exact IEEE-754 `Float32` unpack of `x` from packed `Offset`. -/
def vpcUnpackX (p : UInt64) : Float32 :=
  Float32.ofBits (p >>> 32).toUInt32

/-- Exact IEEE-754 `Float32` unpack of `y` from packed `Offset`. -/
def vpcUnpackY (p : UInt64) : Float32 :=
  Float32.ofBits p.toUInt32

/-- Signed 32-bit `IntRect` coordinates. -/
structure VpcIntRect where
  left : UInt32
  top : UInt32
  right : UInt32
  bottom : UInt32
  deriving Repr, Inhabited

/-- Signed 32-bit minimum matching `java.lang.Math.min(int, int)`. -/
def vpcI32Min (a b : UInt32) : UInt32 :=
  if a.toBitVec.slt b.toBitVec then a else b

/-- Signed 32-bit maximum matching `java.lang.Math.max(int, int)`. -/
def vpcI32Max (a b : UInt32) : UInt32 :=
  if a.toBitVec.slt b.toBitVec then b else a

/-- Compact domain extension for viewport state composable proofs (no `DecidableEq`). -/
inductive VpcExt where
  | composer
  | composerCompanion
  | composerEmpty
  | offsetCompanion
  | floatRange (lo hi : Float32)
  | kSerializer
  | mutInitLambda (offset : UInt64) (scale : Float32) (lo hi : Float32)
  | gameOfLifeState (bbox : VpcIntRect)
  | cellState (bbox : VpcIntRect)
  | cellWindowList (items : List VpcIntRect)
  | cellWindowIter (id : Nat)
  | mutStateList (slotId : Nat)
  | mutStateBool (slotId : Nat)
  | disposableScope
  | disposableLambda (curList : List VpcIntRect) (prevSlot inclSlot : Nat)
  deriving Repr, Inhabited

abbrev VpcVal := Jvm.JvmVal VpcExt

/-- Domain heap modeling Compose remember slots, mutable states, and list iterators. -/
structure VpcHeap where
  /-- Remember slot values returned sequentially by `Composer.rememberedValue`. -/
  rememberQueue : List VpcVal := []
  /-- Result returned by `Composer.changed` / `Composer.changedInstance`. -/
  changedResult : Bool := true
  /-- MutableState slot for `previousBoundingBoxes`. -/
  prevBoxes : List VpcIntRect := []
  /-- MutableState slot for `isCurrentBoundingBoxIncludedInPrevious`. -/
  isIncluded : Bool := false
  /-- Whether `DisposableEffect` was registered (and invoked). -/
  disposableEffectsRun : Nat := 0
  /-- Active list iterators indexed by `id`. -/
  iters : List (Nat × List VpcIntRect) := []
  nextIterId : Nat := 0
  deriving Inhabited

abbrev VpcState := Jvm.JvmState VpcExt VpcHeap

def initVpcState (slots : List (Nat × VpcVal))
    (hp : VpcHeap := {}) (jh : Jvm.JvmHeap VpcExt := {}) : VpcState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def vpcBeqRefExt : VpcExt → VpcExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ | _, .composerEmpty => some false
  | _, _ => none

private def vpcIsSubtypeOf (subCls supCls : String) : Bool :=
  match supCls with
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportState" =>
    subCls == vpcClsMutStateImpl
  | "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState" =>
    subCls == vpcClsTracking2
  | "androidx/compose/runtime/DisposableEffectResult" =>
    subCls == vpcClsOnDispose1
  | _ => Jvm.defaultIsSubtypeOf subCls supCls

private def vpcCheckCast (cls : String) (v : VpcVal) : Option VpcVal :=
  match cls with
  | "kotlin/ranges/ClosedRange" =>
    match v with | .ext (.floatRange _ _) => some v | _ => none
  | "kotlin/jvm/functions/Function0" =>
    match v with | .ext (.mutInitLambda _ _ _ _) => some v | _ => none
  | "kotlin/jvm/functions/Function1" =>
    match v with | .ext (.disposableLambda _ _ _) => some v | _ => none
  | "androidx/compose/runtime/MutableState" =>
    match v with | .ext (.mutStateList _) | .ext (.mutStateBool _) => some v | _ => none
  | "androidx/compose/runtime/State" =>
    match v with | .ext (.mutStateList _) | .ext (.mutStateBool _) => some v | _ => none
  | "java/util/List" | "java/util/Collection" | "java/lang/Iterable" =>
    match v with | .ext (.cellWindowList _) => some v | _ => none
  | _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def vpcIterLookup : List (Nat × List VpcIntRect) → Nat → Option (List VpcIntRect)
  | [], _ => none
  | (k, v) :: rest, id => if k == id then some v else vpcIterLookup rest id

private def vpcIterSet : List (Nat × List VpcIntRect) → Nat → List VpcIntRect → List (Nat × List VpcIntRect)
  | [], id, v => [(id, v)]
  | (k, old) :: rest, id, v => if k == id then (k, v) :: rest else (k, old) :: vpcIterSet rest id v

private def vpcTakeLast (xs : List VpcIntRect) (n : Nat) : List VpcIntRect :=
  xs.drop (xs.length - n)

private def vpcStepInvokeDynamic (st : VpcState) (_name _bsm _desc : String) :
    Option VpcState ⊕ Option VpcVal :=
  match st.stack with
  -- rememberMutableCellWindowViewportState_N6fFfp4$lambda$0$0: (J, F, ClosedRange)
  | .ext (.floatRange lo hi) :: .f32 sc :: .i64 off :: _ =>
    Jvm.stepInvokeDynamicPopN st 3 (fun _ => .ext (.mutInitLambda off sc lo hi))
  -- rememberTrackingCellWindowViewportState$lambda$6$0: (List, MutableState, MutableState)
  | .ext (.mutStateBool inclId) :: .ext (.mutStateList prevId) :: .ext (.cellWindowList cur) :: _ =>
    Jvm.stepInvokeDynamicPopN st 3 (fun _ => .ext (.disposableLambda cur prevId inclId))
  | _ => .inr none

private def vpcMkHooks
    (runInvokeSpecial : VpcState → String → String → String →
      Option (Option VpcState ⊕ Option VpcVal) := fun _ _ _ _ => none)
    (runInvokeStatic : VpcState → String → String → String →
      Option (Option VpcState ⊕ Option VpcVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : VpcState → String → String → String →
      Option (Option VpcState ⊕ Option VpcVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks VpcExt VpcHeap where
  beqRefExt := vpcBeqRefExt
  isSubtypeOf := vpcIsSubtypeOf
  checkCast := vpcCheckCast
  stepInvokeDynamic := vpcStepInvokeDynamic
  resolveStatic st cls field _desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match field with | "Companion" => some (.ext .composerCompanion) | _ => none
    | "androidx/compose/ui/geometry/Offset" =>
      match field with | "Companion" => some (.ext .offsetCompanion) | _ => none
    | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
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
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl" =>
        match method, desc, st.stack with
        | "<init>", "(JFLkotlin/ranges/ClosedRange;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
            _marker :: sr :: .f32 sc :: .i64 off :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance vpcClsMutStateImpl
            [("offset", .i64 off), ("scale", .f32 sc), ("scaleRange", sr)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellWindowViewport" =>
        match method, desc, st.stack with
        | "<init>", "(JFLkotlin/jvm/internal/DefaultConstructorMarker;)V",
            _marker :: .f32 sc :: .i64 off :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance vpcClsViewport
            [("offset", .i64 off), ("scale", .f32 sc)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "androidx/compose/ui/unit/IntRect" =>
        match method, desc, st.stack with
        | "<init>", "(IIII)V", .i32 b :: .i32 r :: .i32 t :: .i32 l :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance vpcClsIntRect
            [("left", .i32 l), ("top", .i32 t), ("right", .i32 r), ("bottom", .i32 b)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "androidx/compose/ui/geometry/Rect" =>
        match method, desc, st.stack with
        | "<init>", "(FFFF)V", .f32 b :: .f32 r :: .f32 t :: .f32 l :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance vpcClsRect
            [("left", .f32 l), ("top", .f32 t), ("right", .f32 r), ("bottom", .f32 b)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "java/lang/UnsupportedOperationException" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/String;)V", msg :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance vpcClsUnsupportedOp [("message", msg)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match runInvokeStatic st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "androidx/compose/runtime/ComposerKt" =>
        match Jvm.composeStdStaticStep st method with
        | some r => r
        | none => .inr none
      | "kotlin/ranges/RangesKt" =>
        match method, desc, st.stack with
        | "rangeTo", "(FF)Lkotlin/ranges/ClosedFloatingPointRange;", .f32 hi :: .f32 lo :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.floatRange lo hi) :: rest })
        | _, _, _ => .inr none
      | "kotlin/collections/CollectionsKt" =>
        match method, desc, st.stack with
        | "emptyList", "()Ljava/util/List;", rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.cellWindowList []) :: rest })
        | "plus", "(Ljava/util/Collection;Ljava/lang/Object;)Ljava/util/List;",
            .heapRef cwAddr :: .ext (.cellWindowList xs) :: rest =>
          match st.jvmHeap.readField? (.heapRef cwAddr) "intRect" with
          | some rectRef =>
            match st.jvmHeap.readField? rectRef "left", st.jvmHeap.readField? rectRef "top",
                  st.jvmHeap.readField? rectRef "right", st.jvmHeap.readField? rectRef "bottom" with
            | some (.i32 l), some (.i32 t), some (.i32 r), some (.i32 b) =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.cellWindowList (xs ++ [⟨l, t, r, b⟩])) :: rest })
            | _, _, _, _ => .inr none
          | none => .inr none
        | "takeLast", "(Ljava/util/List;I)Ljava/util/List;", .i32 n :: .ext (.cellWindowList xs) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.cellWindowList (vpcTakeLast xs n.toNat)) :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/SnapshotStateKt" =>
        match method, desc, st.stack with
        | "mutableStateOf$default",
            "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;",
            _obj :: .i32 _mask :: _pol :: initVal :: rest =>
          match initVal with
          | .ext (.cellWindowList xs) =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := .ext (.mutStateList 0) :: rest
              heap := { st.heap with prevBoxes := xs }
            })
          | .boxedBool b =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := .ext (.mutStateBool 1) :: rest
              heap := { st.heap with isIncluded := b }
            })
          | _ => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/model/CellWindow" =>
        match method, desc, st.stack with
        | "constructor-impl", "(Landroidx/compose/ui/unit/IntRect;)Landroidx/compose/ui/unit/IntRect;",
            rectRef :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rectRef :: rest })
        | "box-impl", "(Landroidx/compose/ui/unit/IntRect;)Lcom/alexvanyo/composelife/model/CellWindow;",
            rectRef :: rest =>
          let (addr, h') := st.jvmHeap.allocFast (.instance vpcClsCellWindow [("intRect", rectRef)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        | "getLeft-impl", "(Landroidx/compose/ui/unit/IntRect;)I", rectRef :: rest =>
          match st.jvmHeap.readField? rectRef "left" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getTop-impl", "(Landroidx/compose/ui/unit/IntRect;)I", rectRef :: rest =>
          match st.jvmHeap.readField? rectRef "top" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getRight-impl", "(Landroidx/compose/ui/unit/IntRect;)I", rectRef :: rest =>
          match st.jvmHeap.readField? rectRef "right" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getBottom-impl", "(Landroidx/compose/ui/unit/IntRect;)I", rectRef :: rest =>
          match st.jvmHeap.readField? rectRef "bottom" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "androidx/compose/ui/geometry/Offset" =>
        match method, desc, st.stack with
        | "constructor-impl", "(J)J", .i64 packed :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 packed :: rest })
        | "plus-MK-Hz9U", "(JJ)J", .i64 b :: .i64 a :: rest =>
          let res := vpcPackOffset (vpcUnpackX a + vpcUnpackX b) (vpcUnpackY a + vpcUnpackY b)
          .inl (some { st with pc := st.pc + 1, stack := .i64 res :: rest })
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
      | "androidx/compose/ui/geometry/Offset$Companion" =>
        match method, desc, st.stack with
        | "getZero-F1C5BW0", "()J", .ext .offsetCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Companion" =>
        match method, desc, st.stack with
        | "serializer", "()Lkotlinx/serialization/KSerializer;", .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .kSerializer :: rest })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/model/CellState" =>
        match method, desc, st.stack with
        | "getBoundingBox-wpbbTek", "()Landroidx/compose/ui/unit/IntRect;", .ext (.cellState r) :: rest =>
          let (addr, h') := st.jvmHeap.allocFast (.instance vpcClsIntRect
            [("left", .i32 r.left), ("top", .i32 r.top), ("right", .i32 r.right), ("bottom", .i32 r.bottom)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/model/CellWindow" =>
        match method, desc, st.stack with
        | "unbox-impl", "()Landroidx/compose/ui/unit/IntRect;", cwRef :: rest =>
          match st.jvmHeap.readField? cwRef "intRect" with
          | some rectRef => .inl (some { st with pc := st.pc + 1, stack := rectRef :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "androidx/compose/ui/geometry/Rect" =>
        match method, desc, st.stack with
        | "getLeft", "()F", rectRef :: rest =>
          match st.jvmHeap.readField? rectRef "left" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getTop", "()F", rectRef :: rest =>
          match st.jvmHeap.readField? rectRef "top" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getRight", "()F", rectRef :: rest =>
          match st.jvmHeap.readField? rectRef "right" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getBottom", "()F", rectRef :: rest =>
          match st.jvmHeap.readField? rectRef "bottom" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getTopLeft-F1C5BW0", "()J", rectRef :: rest =>
          match st.jvmHeap.readField? rectRef "left", st.jvmHeap.readField? rectRef "top" with
          | some (.f32 l), some (.f32 t) =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 (vpcPackOffset l t) :: rest })
          | _, _ => .inr none
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, desc, st.stack with
      | "changed", _, _ :: .ext .composer :: rest
      | "changedInstance", _, _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.changedResult then 1 else 0) :: rest })
      | "rememberedValue", "()Ljava/lang/Object;", .ext .composer :: rest =>
        match st.heap.rememberQueue with
        | v :: qRest =>
          .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := { st.heap with rememberQueue := qRest } })
        | [] =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | "updateRememberedValue", "(Ljava/lang/Object;)V", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/State" =>
      match method, desc, st.stack with
      | "getValue", "()Ljava/lang/Object;", .ext (.mutStateList _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.cellWindowList st.heap.prevBoxes) :: rest })
      | "getValue", "()Ljava/lang/Object;", .ext (.mutStateBool _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedBool st.heap.isIncluded :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/MutableState" =>
      match method, desc, st.stack with
      | "setValue", "(Ljava/lang/Object;)V", .ext (.cellWindowList xs) :: .ext (.mutStateList _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with prevBoxes := xs } })
      | "setValue", "(Ljava/lang/Object;)V", .boxedBool b :: .ext (.mutStateBool _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with isIncluded := b } })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/GameOfLifeState" =>
      match method, desc, st.stack with
      | "getCellState", "()Lcom/alexvanyo/composelife/model/CellState;", .ext (.gameOfLifeState r) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState r) :: rest })
      | _, _, _ => .inr none
    | "java/lang/Iterable" =>
      match method, desc, st.stack with
      | "iterator", "()Ljava/util/Iterator;", .ext (.cellWindowList xs) :: rest =>
        let id := st.heap.nextIterId
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.cellWindowIter id) :: rest
          heap := { st.heap with iters := vpcIterSet st.heap.iters id xs, nextIterId := id + 1 }
        })
      | _, _, _ => .inr none
    | "java/util/Iterator" =>
      match method, desc, st.stack with
      | "hasNext", "()Z", .ext (.cellWindowIter id) :: rest =>
        match vpcIterLookup st.heap.iters id with
        | some [] => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
        | some (_ :: _) => .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
        | none => .inr none
      | "next", "()Ljava/lang/Object;", .ext (.cellWindowIter id) :: rest =>
        match vpcIterLookup st.heap.iters id with
        | some (r :: xs) =>
          let (rectAddr, h1) := st.jvmHeap.allocFast (.instance vpcClsIntRect
            [("left", .i32 r.left), ("top", .i32 r.top), ("right", .i32 r.right), ("bottom", .i32 r.bottom)])
          let (cwAddr, h2) := h1.allocFast (.instance vpcClsCellWindow [("intRect", .heapRef rectAddr)])
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .heapRef cwAddr :: rest
            jvmHeap := h2
            heap := { st.heap with iters := vpcIterSet st.heap.iters id xs }
          })
        | _ => .inr none
      | _, _, _ => .inr none
    | _ => .inr none

private def vpcRunSubVoid (hooks : Jvm.JvmHooks VpcExt VpcHeap) (fuel : Nat)
    (prog : List UiCells.JvmVerification.JvmInstr) (slots : List (Nat × VpcVal))
    (st : VpcState) (rest : List VpcVal) : Option (Option VpcState ⊕ Option VpcVal) :=
  let subSt := initVpcState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (.unit, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def vpcRunSubRet (hooks : Jvm.JvmHooks VpcExt VpcHeap) (fuel : Nat)
    (prog : List UiCells.JvmVerification.JvmInstr) (slots : List (Nat × VpcVal))
    (st : VpcState) (rest : List VpcVal) : Option (Option VpcState ⊕ Option VpcVal) :=
  let subSt := initVpcState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (ret, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

/-- Level-0 (leaf) hooks for viewport state composables. -/
def vpcBaseHooks : Jvm.JvmHooks VpcExt VpcHeap := vpcMkHooks

/-- Level-1 compositional hooks dispatching leaf lifted methods (`Companion`, `MutableCellWindowViewportState`,
    tracking state lambdas, `$2.<init>`, `$$inlined$onDispose$1.<init>`) to their lifted JVM bytecode. -/
def vpcL1Hooks : Jvm.JvmHooks VpcExt VpcHeap :=
  vpcMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportState$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", recv :: rest =>
          vpcRunSubVoid vpcBaseHooks 10 MutableCellWindowViewportState_Companion_init_prog [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportStateKt$rememberTrackingCellWindowViewportState$2" =>
        match method, desc, st.stack with
        | "<init>", "(Landroidx/compose/ui/geometry/Rect;)V", rect :: recv :: rest =>
          vpcRunSubVoid vpcBaseHooks 15
            TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_2_init_prog
            [(0, recv), (1, rect)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportStateKt$rememberTrackingCellWindowViewportState$lambda$6$0$$inlined$onDispose$1" =>
        match method, desc, st.stack with
        | "<init>", "()V", recv :: rest =>
          vpcRunSubVoid vpcBaseHooks 10
            TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_lambda_6_0__inlined_onDispose_1_init_prog
            [(0, recv)] st rest
        | _, _, _ => none
      | _ => none)
    (runInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateKt" =>
        match method, desc, st.stack with
        | "MutableCellWindowViewportState-9KIMszo",
            "(JFLkotlin/ranges/ClosedRange;)Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowViewportState;",
            sr :: .f32 sc :: .i64 off :: rest =>
          vpcRunSubRet vpcBaseHooks 20 MutableCellWindowViewportStateKt_MutableCellWindowViewportState_prog
            [(0, .i64 off), (2, .f32 sc), (3, sr)] st rest
        | _, _, _ => none
      | "androidx/compose/runtime/saveable/RememberSerializableKt" =>
        match method, desc, st.stack with
        | "rememberSerializable",
            "([Ljava/lang/Object;Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)Ljava/lang/Object;",
            .i32 _def :: .i32 _chg :: .ext .composer :: .ext (.mutInitLambda off sc lo hi) ::
              _cfg :: .ext .kSerializer :: .heapRef _arr :: rest =>
          -- Execute the real lifted init lambda bytecode!
          vpcRunSubRet vpcBaseHooks 20
            MutableCellWindowViewportStateKt_rememberMutableCellWindowViewportState_N6fFfp4_lambda_0_0_prog
            [(0, .i64 off), (2, .f32 sc), (3, .ext (.floatRange lo hi))] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportStateKt" =>
        match method, desc, st.stack with
        | "rememberTrackingCellWindowViewportState$lambda$1",
            "(Landroidx/compose/runtime/MutableState;)Ljava/util/List;", ms :: rest =>
          vpcRunSubRet vpcBaseHooks 20
            TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_lambda_1_prog
            [(0, ms)] st rest
        | "rememberTrackingCellWindowViewportState$lambda$2",
            "(Landroidx/compose/runtime/MutableState;Ljava/util/List;)V", xs :: ms :: rest =>
          vpcRunSubVoid vpcBaseHooks 20
            TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_lambda_2_prog
            [(0, ms), (1, xs)] st rest
        | "rememberTrackingCellWindowViewportState$lambda$4",
            "(Landroidx/compose/runtime/MutableState;)Z", ms :: rest =>
          vpcRunSubRet vpcBaseHooks 20
            TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_lambda_4_prog
            [(0, ms)] st rest
        | "rememberTrackingCellWindowViewportState$lambda$5",
            "(Landroidx/compose/runtime/MutableState;Z)V", b :: ms :: rest =>
          vpcRunSubVoid vpcBaseHooks 20
            TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_lambda_5_prog
            [(0, ms), (1, b)] st rest
        | _, _, _ => none
      | _ => none)
    (runInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportState$Companion" =>
        match method, desc, st.stack with
        | "getDefaultOffset-F1C5BW0", "()J", recv :: rest =>
          vpcRunSubRet vpcBaseHooks 10 MutableCellWindowViewportState_Companion_getDefaultOffset_prog
            [(0, recv)] st rest
        | "getDefaultScaleRange", "()Lkotlin/ranges/ClosedFloatingPointRange;", recv :: rest =>
          vpcRunSubRet vpcBaseHooks 10 MutableCellWindowViewportState_Companion_getDefaultScaleRange_prog
            [(0, recv)] st rest
        | _, _, _ => none
      | _ => none)

/-- Level-2 compositional hooks dispatching `EffectsKt.DisposableEffect` to execute the real lifted
    `rememberTrackingCellWindowViewportState$lambda$6$0` bytecode. -/
def vpcL2Hooks : Jvm.JvmHooks VpcExt VpcHeap :=
  vpcMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportStateKt$rememberTrackingCellWindowViewportState$2" =>
        match method, desc, st.stack with
        | "<init>", "(Landroidx/compose/ui/geometry/Rect;)V", rect :: recv :: rest =>
          vpcRunSubVoid vpcBaseHooks 15
            TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_2_init_prog
            [(0, recv), (1, rect)] st rest
        | _, _, _ => none
      | _ => none)
    (runInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportStateKt" =>
        match method, desc, st.stack with
        | "rememberTrackingCellWindowViewportState$lambda$1",
            "(Landroidx/compose/runtime/MutableState;)Ljava/util/List;", ms :: rest =>
          vpcRunSubRet vpcBaseHooks 20
            TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_lambda_1_prog
            [(0, ms)] st rest
        | "rememberTrackingCellWindowViewportState$lambda$4",
            "(Landroidx/compose/runtime/MutableState;)Z", ms :: rest =>
          vpcRunSubRet vpcBaseHooks 20
            TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_lambda_4_prog
            [(0, ms)] st rest
        | _, _, _ => none
      | "androidx/compose/runtime/EffectsKt" =>
        match method, desc, st.stack with
        | "DisposableEffect",
            "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)V",
            .i32 _chg :: .ext .composer :: .ext (.disposableLambda cur prevId inclId) ::
              _k3 :: _k2 :: _k1 :: rest =>
          let subSt := initVpcState
            [(0, .ext (.cellWindowList cur)), (1, .ext (.mutStateList prevId)),
             (2, .ext (.mutStateBool inclId)), (3, .ext .disposableScope)]
            st.heap st.jvmHeap
          match Jvm.runJvmResFast vpcL1Hooks 35
              TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_lambda_6_0_prog 0
              TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_lambda_6_0_prog subSt with
          | some (_, endSt) =>
            some (.inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              jvmHeap := endSt.jvmHeap
              heap := { endSt.heap with disposableEffectsRun := endSt.heap.disposableEffectsRun + 1 }
            }))
          | none => some (.inr none)
        | _, _, _ => none
      | _ => none)

/-! ### Bit-level Helper Lemmas for Packed `Offset` Extraction & Construction -/

private theorem vpc_lshr32_toUInt32 (x : UInt64) :
    (UInt64.ofBitVec (x.toBitVec.sshiftRight 32)).toUInt32 = (x >>> 32).toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, UInt64.toBitVec_ofNat,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight]
  have hsh : (32#64 % 64) = 32#64 := by decide
  rw [hsh]
  change (decide (i < 32) && (!decide (64 ≤ i) && if 32 + i < 64 then x.toBitVec.getLsbD (32 + i) else x.toBitVec.msb)) =
    (decide (i < 32) && (x.toBitVec >>> (32 : Nat)).getLsbD i)
  rw [BitVec.getLsbD_ushiftRight]
  have hnot : ¬(64 ≤ i) := by omega
  simp only [hi, hnot, decide_true, decide_false, Bool.not_false, Bool.true_and, Nat.add_comm]
  have hlt : i + 32 < 64 := by omega
  simp [hlt]

private theorem vpc_land32_toUInt32 (x : UInt64) :
    (x &&& (4294967295 : UInt64)).toUInt32 = x.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_and, UInt64.toBitVec_ofNat,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  have hmask : (4294967295#64).getLsbD i = true := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    have h4 : (4294967295#64).toNat = 2 ^ 32 - 1 := by decide
    rw [h4, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  simp [hi, hmask]

private theorem vpc_i2l_pack (a b : UInt32) :
    ((UInt64.ofBitVec (a.toBitVec.signExtend 64)) <<< (32 : UInt64) |||
      (UInt64.ofBitVec (b.toBitVec.signExtend 64) &&& (4294967295 : UInt64))) =
    (a.toUInt64 <<< (32 : UInt64) ||| b.toUInt64) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_and,
    UInt64.toBitVec_ofNat, UInt32.toBitVec_toUInt64, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  have hsh : (32#64 % 64) = 32#64 := by decide
  rw [hsh]
  change (((a.toBitVec.signExtend 64 <<< (32 : Nat)).getLsbD i) ||
      (decide (i < 64) && if i < 32 then b.toBitVec.getLsbD i else b.toBitVec.msb) &&
      (4294967295#64).getLsbD i) =
    (((a.toBitVec.setWidth 64 <<< (32 : Nat)).getLsbD i) || decide (i < 64) && b.toBitVec.getLsbD i)
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  by_cases hlt : i < 32
  · have hmask : (4294967295#64).getLsbD i = true := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      have h4 : (4294967295#64).toNat = 2 ^ 32 - 1 := by decide
      rw [h4, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hlt
    rw [hmask]; simp [hi, hlt]
  · have hmask : (4294967295#64).getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      have h4 : (4294967295#64).toNat = 2 ^ 32 - 1 := by decide
      rw [h4, Nat.testBit_two_pow_sub_one]
      exact decide_eq_false hlt
    rw [hmask]
    have hge : 32 ≤ i := by omega
    have hsub : i - 32 < 32 := by omega
    have hsub64 : i - 32 < 64 := by omega
    simp [hi, hlt, hge, hsub, hsub64]

/-! ### 1. `MutableCellWindowViewportState` & `$Companion` (5 programs) -/

theorem mutableCellWindowViewportState_companion_equiv (hp : VpcHeap) :
    let defaultLo := Float32.ofBits 1008981770 -- 0.01f
    let defaultHi := Float32.ofBits 1077936128 -- 3.0f
    let jhComp : Jvm.JvmHeap VpcExt :=
      ((({ objects := #[.instance vpcClsMutStateComp []] } : Jvm.JvmHeap VpcExt).setStatic
          vpcClsMutStateComp "$$INSTANCE" (.heapRef 0)).setStatic
          vpcClsMutStateComp "defaultOffset" (.i64 0)).setStatic
          vpcClsMutStateComp "defaultScaleRange" (.ext (.floatRange defaultLo defaultHi))
    (∃ s, Jvm.runJvmRes vpcBaseHooks 10 MutableCellWindowViewportState_Companion_init_prog
      (initVpcState [(0, .heapRef 0)] hp jhComp) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes vpcL1Hooks 25 MutableCellWindowViewportState_Companion_clinit_prog
      (initVpcState [] hp {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? vpcClsMutStateComp "$$INSTANCE" = some (.heapRef 0) ∧
      s.jvmHeap.getStatic? vpcClsMutStateComp "defaultOffset" = some (.i64 0) ∧
      s.jvmHeap.getStatic? vpcClsMutStateComp "defaultScaleRange" = some (.ext (.floatRange defaultLo defaultHi))) ∧
    (∃ s, Jvm.runJvmRes vpcBaseHooks 10 MutableCellWindowViewportState_clinit_prog
      (initVpcState [] hp jhComp) = some (.unit, s) ∧
      s.jvmHeap.getStatic? vpcClsMutState "Companion" = some (.heapRef 0)) ∧
    (∃ s, Jvm.runJvmRes vpcBaseHooks 10 MutableCellWindowViewportState_Companion_getDefaultOffset_prog
      (initVpcState [(0, .heapRef 0)] hp jhComp) = some (.i64 0, s)) ∧
    (∃ s, Jvm.runJvmRes vpcBaseHooks 10 MutableCellWindowViewportState_Companion_getDefaultScaleRange_prog
      (initVpcState [(0, .heapRef 0)] hp jhComp) = some (.ext (.floatRange defaultLo defaultHi), s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 2. `MutableCellWindowViewportStateKt` (4 programs) -/

private def vpcDefaultCompanionHeap : Jvm.JvmHeap VpcExt :=
  let defaultLo := Float32.ofBits 1008981770 -- 0.01f
  let defaultHi := Float32.ofBits 1077936128 -- 3.0f
  ((({ objects := #[.instance vpcClsMutStateComp [], .instance vpcClsMutStateImplComp []] } : Jvm.JvmHeap VpcExt)
      |>.setStatic vpcClsMutState "Companion" (.heapRef 0))
      |>.setStatic vpcClsMutStateComp "defaultOffset" (.i64 0))
      |>.setStatic vpcClsMutStateComp "defaultScaleRange" (.ext (.floatRange defaultLo defaultHi))
      |>.setStatic vpcClsMutStateImpl "Companion" (.heapRef 1)

theorem mutableCellWindowViewportStateKt_factory_and_lambda_equiv
    (off : UInt64) (sc lo hi : Float32) (hp : VpcHeap) :
    let defaultLo := Float32.ofBits 1008981770
    let defaultHi := Float32.ofBits 1077936128
    let defaultScale := Float32.ofBits 1065353216 -- 1.0f
    -- Direct factory
    (∃ s, Jvm.runJvmRes vpcBaseHooks 20 MutableCellWindowViewportStateKt_MutableCellWindowViewportState_prog
      (initVpcState [(0, .i64 off), (2, .f32 sc), (3, .ext (.floatRange lo hi))] hp {}) =
      some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "offset" = some (.i64 off) ∧
      s.jvmHeap.readField? (.heapRef 0) "scale" = some (.f32 sc) ∧
      s.jvmHeap.readField? (.heapRef 0) "scaleRange" = some (.ext (.floatRange lo hi))) ∧
    -- $default with mask = 0 (all explicit)
    (∃ s, Jvm.runJvmRes vpcL1Hooks 35 MutableCellWindowViewportStateKt_MutableCellWindowViewportState_9KIMszo_default_prog
      (initVpcState [(0, .i64 off), (2, .f32 sc), (3, .ext (.floatRange lo hi)), (4, .i32 0), (5, .null)]
        hp vpcDefaultCompanionHeap) = some (.heapRef 2, s) ∧
      s.jvmHeap.readField? (.heapRef 2) "offset" = some (.i64 off) ∧
      s.jvmHeap.readField? (.heapRef 2) "scale" = some (.f32 sc) ∧
      s.jvmHeap.readField? (.heapRef 2) "scaleRange" = some (.ext (.floatRange lo hi))) ∧
    -- $default with mask = 7 (all defaults)
    (∃ s, Jvm.runJvmRes vpcL1Hooks 40 MutableCellWindowViewportStateKt_MutableCellWindowViewportState_9KIMszo_default_prog
      (initVpcState [(0, .i64 off), (2, .f32 sc), (3, .ext (.floatRange lo hi)), (4, .i32 7), (5, .null)]
        hp vpcDefaultCompanionHeap) = some (.heapRef 2, s) ∧
      s.jvmHeap.readField? (.heapRef 2) "offset" = some (.i64 0) ∧
      s.jvmHeap.readField? (.heapRef 2) "scale" = some (.f32 defaultScale) ∧
      s.jvmHeap.readField? (.heapRef 2) "scaleRange" = some (.ext (.floatRange defaultLo defaultHi))) ∧
    -- rememberSerializable init lambda
    (∃ s, Jvm.runJvmRes vpcBaseHooks 15
      MutableCellWindowViewportStateKt_rememberMutableCellWindowViewportState_N6fFfp4_lambda_0_0_prog
      (initVpcState [(0, .i64 off), (2, .f32 sc), (3, .ext (.floatRange lo hi))] hp {}) =
      some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "offset" = some (.i64 off) ∧
      s.jvmHeap.readField? (.heapRef 0) "scale" = some (.f32 sc) ∧
      s.jvmHeap.readField? (.heapRef 0) "scaleRange" = some (.ext (.floatRange lo hi))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem rememberMutableCellWindowViewportState_equiv (off : UInt64) (sc lo hi : Float32) :
    let defaultLo := Float32.ofBits 1008981770
    let defaultHi := Float32.ofBits 1077936128
    let defaultScale := Float32.ofBits 1065353216
    -- Explicit arguments (defaultMask = 0)
    (∃ s, Jvm.runJvmRes vpcL1Hooks 180
      MutableCellWindowViewportStateKt_rememberMutableCellWindowViewportState_prog
      (initVpcState
        [(0, .i64 off), (2, .f32 sc), (3, .ext (.floatRange lo hi)),
         (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
        {} vpcDefaultCompanionHeap) = some (.heapRef 3, s) ∧
      s.jvmHeap.readField? (.heapRef 3) "offset" = some (.i64 off) ∧
      s.jvmHeap.readField? (.heapRef 3) "scale" = some (.f32 sc) ∧
      s.jvmHeap.readField? (.heapRef 3) "scaleRange" = some (.ext (.floatRange lo hi))) ∧
    -- All-default arguments (defaultMask = 7)
    (∃ s, Jvm.runJvmRes vpcL1Hooks 180
      MutableCellWindowViewportStateKt_rememberMutableCellWindowViewportState_prog
      (initVpcState
        [(0, .i64 off), (2, .f32 sc), (3, .ext (.floatRange lo hi)),
         (4, .ext .composer), (5, .i32 0), (6, .i32 7)]
        {} vpcDefaultCompanionHeap) = some (.heapRef 3, s) ∧
      s.jvmHeap.readField? (.heapRef 3) "offset" = some (.i64 0) ∧
      s.jvmHeap.readField? (.heapRef 3) "scale" = some (.f32 defaultScale) ∧
      s.jvmHeap.readField? (.heapRef 3) "scaleRange" = some (.ext (.floatRange defaultLo defaultHi))) := by
  dsimp only
  constructor <;> jvm_prove

/-! ### 3. `TrackingCellWindowViewportStateKt` Helpers, `onDispose$1`, & `$2` (9 programs) -/

theorem trackingViewport_onDispose_and_stateLambdas_equiv
    (xs newXs : List VpcIntRect) (incl newIncl : Bool) (hp : VpcHeap) :
    let hp0 : VpcHeap := { hp with prevBoxes := xs, isIncluded := incl }
    let jh0 : Jvm.JvmHeap VpcExt := { objects := #[.instance vpcClsOnDispose1 []] }
    -- $$inlined$onDispose$1.<init> and dispose()
    (∃ s, Jvm.runJvmRes vpcBaseHooks 10
      TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_lambda_6_0__inlined_onDispose_1_init_prog
      (initVpcState [(0, .heapRef 0)] hp0 jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes vpcBaseHooks 10
      TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_lambda_6_0__inlined_onDispose_1_dispose_prog
      (initVpcState [(0, .heapRef 0)] hp0 jh0) = some (.unit, s)) ∧
    -- lambda$1 (read previousBoundingBoxes)
    (∃ s, Jvm.runJvmRes vpcBaseHooks 20
      TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_lambda_1_prog
      (initVpcState [(0, .ext (.mutStateList 0))] hp0 {}) = some (.ext (.cellWindowList xs), s)) ∧
    -- lambda$2 (write previousBoundingBoxes)
    (∃ s, Jvm.runJvmRes vpcBaseHooks 20
      TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_lambda_2_prog
      (initVpcState [(0, .ext (.mutStateList 0)), (1, .ext (.cellWindowList newXs))] hp0 {}) =
      some (.unit, s) ∧ s.heap.prevBoxes = newXs) ∧
    -- lambda$4 (read isCurrentBoundingBoxIncludedInPrevious)
    (∃ s, Jvm.runJvmRes vpcBaseHooks 20
      TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_lambda_4_prog
      (initVpcState [(0, .ext (.mutStateBool 1))] hp0 {}) =
      some (.i32 (if incl then 1 else 0), s)) ∧
    -- lambda$5 (write isCurrentBoundingBoxIncludedInPrevious)
    (∃ s, Jvm.runJvmRes vpcBaseHooks 20
      TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_lambda_5_prog
      (initVpcState [(0, .ext (.mutStateBool 1)), (1, .i32 (if newIncl then 1 else 0))] hp0 {}) =
      some (.unit, s) ∧ s.heap.isIncluded = newIncl) ∧
    -- lambda$6$0 (DisposableEffect body: stores currentBoundingBoxes, sets included=true, returns onDispose$1)
    (∃ s, Jvm.runJvmRes vpcL1Hooks 40
      TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_lambda_6_0_prog
      (initVpcState
        [(0, .ext (.cellWindowList newXs)), (1, .ext (.mutStateList 0)),
         (2, .ext (.mutStateBool 1)), (3, .ext .disposableScope)] hp0 {}) =
      some (.heapRef 0, s) ∧
      s.heap.prevBoxes = newXs ∧
      s.heap.isIncluded = true) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · cases incl <;> jvm_prove
  · cases newIncl <;> jvm_prove
  · jvm_prove

theorem trackingViewport_2_init_equiv (l t r b : Float32) (hp : VpcHeap) :
    let jh0 : Jvm.JvmHeap VpcExt :=
      { objects := #[
          .instance vpcClsTracking2 [],
          .instance vpcClsRect [("left", .f32 l), ("top", .f32 t), ("right", .f32 r), ("bottom", .f32 b)]] }
    ∃ endSt,
      Jvm.runJvmRes vpcBaseHooks 15
        TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_2_init_prog
        (initVpcState [(0, .heapRef 0), (1, .heapRef 1)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$boundingBox" = some (.heapRef 1) := by
  jvm_prove

/-- Exact mathematical model of `TrackingCellWindowViewportState.calculateCellWindowViewport`. -/
def trackingCalcViewportModel (l t r b baseW baseH : Float32) (centerOff : UInt64) : UInt64 × Float32 :=
  let h := b - t
  let w := r - l
  let scale := Jvm.mathMinF32 (baseH / h) (baseW / w)
  let dx := (w - Jvm.i32ToFloat32 1) * vpcUnpackX centerOff
  let dy := (h - Jvm.i32ToFloat32 1) * vpcUnpackY centerOff
  let topLeft := vpcPackOffset l t
  let delta := vpcPackOffset dx dy
  let offset := vpcPackOffset (vpcUnpackX topLeft + vpcUnpackX delta) (vpcUnpackY topLeft + vpcUnpackY delta)
  (offset, scale)

private theorem trackingViewport_2_calculateCellWindowViewport_raw
    (l t r b baseW baseH : Float32) (centerOff : UInt64) (hp : VpcHeap) :
    let jh0 : Jvm.JvmHeap VpcExt :=
      { objects := #[
          .instance vpcClsTracking2 [("$boundingBox", .heapRef 1)],
          .instance vpcClsRect [("left", .f32 l), ("top", .f32 t), ("right", .f32 r), ("bottom", .f32 b)]] }
    let dx := (r - l - Jvm.i32ToFloat32 1) *
      Float32.ofBits (UInt64.ofBitVec (centerOff.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32
    let dy := (b - t - Jvm.i32ToFloat32 1) * Float32.ofBits (centerOff &&& 4294967295).toUInt32
    let delta :=
      (UInt64.ofBitVec (dx.toBits.toBitVec.signExtend 64) <<< ((32 : UInt32) &&& 63).toUInt64) |||
      (UInt64.ofBitVec (dy.toBits.toBitVec.signExtend 64) &&& 4294967295)
    let topLeft := vpcPackOffset l t
    let rawOff := vpcPackOffset (vpcUnpackX topLeft + vpcUnpackX delta) (vpcUnpackY topLeft + vpcUnpackY delta)
    ∃ endSt,
      Jvm.runJvmRes vpcBaseHooks 140
        TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_2_calculateCellWindowViewport_prog
        (initVpcState [(0, .heapRef 0), (1, .f32 baseW), (2, .f32 baseH), (3, .i64 centerOff)] hp jh0) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "offset" = some (.i64 rawOff) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "scale" = some (.f32 (Jvm.mathMinF32 (baseH / (b - t)) (baseW / (r - l)))) := by
  dsimp only
  jvm_prove

theorem trackingViewport_2_calculateCellWindowViewport_equiv
    (l t r b baseW baseH : Float32) (centerOff : UInt64) (hp : VpcHeap) :
    let jh0 : Jvm.JvmHeap VpcExt :=
      { objects := #[
          .instance vpcClsTracking2 [("$boundingBox", .heapRef 1)],
          .instance vpcClsRect [("left", .f32 l), ("top", .f32 t), ("right", .f32 r), ("bottom", .f32 b)]] }
    let (expOff, expScale) := trackingCalcViewportModel l t r b baseW baseH centerOff
    ∃ endSt,
      Jvm.runJvmRes vpcBaseHooks 140
        TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_2_calculateCellWindowViewport_prog
        (initVpcState [(0, .heapRef 0), (1, .f32 baseW), (2, .f32 baseH), (3, .i64 centerOff)] hp jh0) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "offset" = some (.i64 expOff) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "scale" = some (.f32 expScale) := by
  dsimp only [trackingCalcViewportModel]
  rcases trackingViewport_2_calculateCellWindowViewport_raw l t r b baseW baseH centerOff hp with
    ⟨endSt, hrun, hoff, hsc⟩
  refine ⟨endSt, hrun, ?_, hsc⟩
  have h32 : ((32 : UInt32) &&& 63).toNat = 32 := rfl
  have h32u : ((32 : UInt32) &&& 63).toUInt64 = 32 := rfl
  rw [hoff, h32, h32u, vpc_lshr32_toUInt32, vpc_land32_toUInt32, vpc_i2l_pack]
  rfl

/-! ### 4. `TrackingCellWindowViewportStateKt.rememberTrackingCellWindowViewportState` (1 program) -/

/-- Exact bounding-box union of two `VpcIntRect`s matching `reduce { a, b -> ... }`. -/
def vpcUnionRect (a b : VpcIntRect) : VpcIntRect :=
  { left := vpcI32Min a.left b.left
    top := vpcI32Min a.top b.top
    right := vpcI32Max a.right b.right
    bottom := vpcI32Max a.bottom b.bottom }

/-- First-composition path with default arguments (`trackingWindowSize = 5`, `cellPadding = 2.0f`):
    tracks the single initial `CellState.boundingBox`, pads by `2.0f`, runs `DisposableEffect`,
    and returns `$rememberTrackingCellWindowViewportState$2` holding the exact padded `Rect`. -/
theorem rememberTrackingCellWindowViewportState_initial_defaults_equiv (r : VpcIntRect) :
    let defaultPad := Float32.ofBits 1073741824 -- 2.0f
    ∃ endSt,
      Jvm.runJvmRes vpcL2Hooks 300
        TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_prog
        (initVpcState
          [(0, .ext (.gameOfLifeState r)), (1, .i32 0), (2, .f32 (Float32.ofBits 0)),
           (3, .ext .composer), (4, .i32 0), (5, .i32 6)] {} {}) =
        some (.heapRef 6, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "$boundingBox" = some (.heapRef 5) ∧
      endSt.jvmHeap.readField? (.heapRef 5) "left" = some (.f32 (Jvm.i32ToFloat32 r.left - defaultPad)) ∧
      endSt.jvmHeap.readField? (.heapRef 5) "top" = some (.f32 (Jvm.i32ToFloat32 r.top - defaultPad)) ∧
      endSt.jvmHeap.readField? (.heapRef 5) "right" = some (.f32 (Jvm.i32ToFloat32 r.right + defaultPad)) ∧
      endSt.jvmHeap.readField? (.heapRef 5) "bottom" = some (.f32 (Jvm.i32ToFloat32 r.bottom + defaultPad)) ∧
      endSt.heap.prevBoxes = [r] ∧
      endSt.heap.isIncluded = true ∧
      endSt.heap.disposableEffectsRun = 1 := by
  dsimp only
  jvm_prove

/-- Multi-window union path (`previousBoundingBoxes = [prev]`, `isIncluded = false`,
    new `gameOfLifeState.cellState.boundingBox = cur`, explicit `trackingWindowSize = 5` and `pad`):
    reduces `[prev, cur]` to `vpcUnionRect prev cur` and pads by `pad`. -/
theorem rememberTrackingCellWindowViewportState_twoWindow_union_equiv
    (prev cur : VpcIntRect) (pad : Float32) :
    let u := vpcUnionRect prev cur
    let hp0 : VpcHeap :=
      { rememberQueue := [.ext (.mutStateList 0), .ext (.mutStateBool 1), .ext .composerEmpty]
        prevBoxes := [prev]
        isIncluded := false }
    ∃ endSt,
      Jvm.runJvmRes vpcL2Hooks 380
        TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_prog
        (initVpcState
          [(0, .ext (.gameOfLifeState cur)), (1, .i32 5), (2, .f32 pad),
           (3, .ext .composer), (4, .i32 0), (5, .i32 0)] hp0 {}) =
        some (.heapRef 10, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "$boundingBox" = some (.heapRef 9) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "left" = some (.f32 (Jvm.i32ToFloat32 u.left - pad)) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "top" = some (.f32 (Jvm.i32ToFloat32 u.top - pad)) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "right" = some (.f32 (Jvm.i32ToFloat32 u.right + pad)) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "bottom" = some (.f32 (Jvm.i32ToFloat32 u.bottom + pad)) ∧
      endSt.heap.prevBoxes = [prev, cur] ∧
      endSt.heap.isIncluded = true ∧
      endSt.heap.disposableEffectsRun = 1 := by
  dsimp only [vpcUnionRect]
  jvm_prove

/-- Already-included recomposition path (`changed = false`, `isIncluded = true`, `previousBoundingBoxes = [prev]`):
    reuses remembered states without duplicating `cur` into `currentBoundingBoxes` and computes padded `Rect` from `prev`. -/
theorem rememberTrackingCellWindowViewportState_alreadyIncluded_equiv
    (prev cur : VpcIntRect) (pad : Float32) :
    let hp0 : VpcHeap :=
      { rememberQueue := [.ext (.mutStateList 0), .ext (.mutStateBool 1), .ext .composerEmpty]
        changedResult := false
        prevBoxes := [prev]
        isIncluded := true }
    ∃ endSt,
      Jvm.runJvmRes vpcL2Hooks 300
        TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_prog
        (initVpcState
          [(0, .ext (.gameOfLifeState cur)), (1, .i32 5), (2, .f32 pad),
           (3, .ext .composer), (4, .i32 0), (5, .i32 0)] hp0 {}) =
        some (.heapRef 4, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "$boundingBox" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "left" = some (.f32 (Jvm.i32ToFloat32 prev.left - pad)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "top" = some (.f32 (Jvm.i32ToFloat32 prev.top - pad)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "right" = some (.f32 (Jvm.i32ToFloat32 prev.right + pad)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "bottom" = some (.f32 (Jvm.i32ToFloat32 prev.bottom + pad)) ∧
      endSt.heap.prevBoxes = [prev] ∧
      endSt.heap.isIncluded = true := by
  dsimp only
  jvm_prove

/-- Empty-window path (`trackingWindowSize = 0` so `takeLast(0) = []`):
    throws `UnsupportedOperationException("Empty collection can't be reduced.")`. -/
theorem rememberTrackingCellWindowViewportState_emptyWindow_throws (r : VpcIntRect) (pad : Float32) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers vpcL2Hooks [] (fun _ _ => none) 280
        TrackingCellWindowViewportStateKt_rememberTrackingCellWindowViewportState_prog
        (initVpcState
          [(0, .ext (.gameOfLifeState r)), (1, .i32 0), (2, .f32 pad),
           (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          { rememberQueue := [], changedResult := true, prevBoxes := [], isIncluded := false,
            disposableEffectsRun := 0, iters := [], nextIterId := 0 } {}) =
        some (.thrown (.heapRef 3), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "message" =
        some (.str "Empty collection can't be reduced.") := by
  jvm_prove

end UiCells.KotlinJvmVerification

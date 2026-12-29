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
# Formal JVM Bytecode Verification of `NonInteractableCellsKt`, `SelectionBoxOverlayKt`, & `Strings`

Covers all 31 lifted JVM programs across 6 classes:
1. `NonInteractableCellsKt` (2 methods: `NonInteractableCells-eFsUips`, recompose lambda)
2. `SelectionBoxOverlayKt` (14 methods: `SelectionBoxOverlay-h8_qAlU`, delegate/access helpers,
   confirmValueChange, Saver save/restore, initial-state factory, 4 corner handle offset lambdas,
   and recompose lambda)
3. `SelectionBoxOverlayKt$SelectionBoxOverlay$1$1` (6 methods)
4. `SelectionBoxOverlayKt$SelectionBoxOverlay$1$1$2` (5 methods)
5. `resources/Strings` (2 methods: `<init>`, `<clinit>`)
6. `resources/Strings_nonAndroidKt` (2 methods: `InteractableCellContentDescription`, `SelectingBoxHandle`)
-/

private abbrev nsbClsStrings : String :=
  "com/alexvanyo/composelife/ui/cells/resources/Strings"
private abbrev nsbClsSbo11 : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt$SelectionBoxOverlay$1$1"
private abbrev nsbClsSbo112 : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt$SelectionBoxOverlay$1$1$2"
private abbrev nsbClsGridAnchors : String :=
  "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d"
private abbrev nsbClsDraggable : String :=
  "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState"
private abbrev nsbClsTrackingCfg : String :=
  "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking"

/-- Pack two `Float32` values into a Compose `Offset` `UInt64` matching JVM `i2l`/shift/mask. -/
def nsbPackOffsetF32 (fx fy : Float32) : UInt64 :=
  ((UInt64.ofBitVec (fx.toBits.toBitVec.signExtend 64)) <<< (32 : UInt64)) |||
    ((UInt64.ofBitVec (fy.toBits.toBitVec.signExtend 64)) &&& (4294967295 : UInt64))

/-- Exact IEEE-754 `Float32` component-wise scalar multiply of a packed Compose `Offset`. -/
def nsbOffsetTimes (off : UInt64) (s : Float32) : UInt64 :=
  let x := Float32.ofBits (off >>> 32).toUInt32
  let y := Float32.ofBits off.toUInt32
  ((x * s).toBits.toUInt64 <<< 32) ||| (y * s).toBits.toUInt64

/-- Exact IEEE-754 `Float32` component-wise addition of two packed Compose `Offset` values. -/
def nsbOffsetPlus (a b : UInt64) : UInt64 :=
  let ax := Float32.ofBits (a >>> 32).toUInt32
  let ay := Float32.ofBits a.toUInt32
  let bx := Float32.ofBits (b >>> 32).toUInt32
  let by_ := Float32.ofBits b.toUInt32
  ((ax + bx).toBits.toUInt64 <<< 32) ||| (ay + by_).toBits.toUInt64

/-- Pack signed 32-bit `(x, y)` into an `IntOffset` `UInt64` matching JVM `i2l`/shift/mask. -/
def nsbPackIntOffset (x y : UInt32) : UInt64 :=
  ((UInt64.ofBitVec (x.toBitVec.signExtend 64)) <<< (32 : UInt64)) ||| y.toUInt64

inductive NsbExt where
  | composer
  | composerCompanion
  | composerEmpty
  | applier
  | compLocalMap
  | uiNodeCompanion
  | alignCompanion
  | alignVal
  | boxScope
  | measurePolicy
  | modCompanion
  | materialTheme
  | colorScheme
  | scopeUpdate
  | unitObj
  | coroSuspended
  | continuation (id : Nat)
  | coroScope
  | flowObj (tag : String)
  | lambda (tag : String)
  | imageLoader
  | prefsHolder
  | golState (id : Nat)
  | cellWindow (w h : UInt32)
  | cellState (id : Nat) (w h : UInt32)
  | modifier (tags : List String)
  | thumbWindow
  | sessionVal (valueId : Nat) (csId : Nat) (w h : UInt32) (off : UInt64)
  | selection (csId : Nat) (w h : UInt32) (off : UInt64)
  | setSelFn
  | getSelCsFn
  | stateBox (v : Nat)
  | saver
  | animSpec
  | draggable (curIntOff : UInt64) (reqOff : UInt64)
  | trackingVpState
  | boxedIntOffset (off : UInt64)
  | boxedOffset (off : UInt64)
  | uuid (id : Nat)
  | paramArg (v : UInt32)
  | paramStr (fmt : String) (argCount : Nat)
  deriving Repr, Inhabited

abbrev NsbVal := Jvm.JvmVal NsbExt

structure NsbHeap where
  shouldExecute : Bool := true
  inserting : Bool := true
  platformNicCalls : Nat := 0
  lastInOverlay : Option Bool := none
  recomposeCalls : Nat := 0
  updateScopeCalls : Nat := 0
  launchedEffects : Nat := 0
  thumbWindowCalls : Nat := 0
  selectingBoxCalls : Nat := 0
  updateAnchorsCalls : Nat := 0
  setSelOffsets : List UInt64 := []
  collectSuspends : Bool := true
  stateSlot1 : NsbVal := .ext (.sessionVal 1 7 4 3 0)
  stateSlot2 : NsbVal := .ext .setSelFn
  deriving Inhabited

abbrev NsbState := Jvm.JvmState NsbExt NsbHeap

def initNsbState (slots : List (Nat × NsbVal))
    (hp : NsbHeap := {}) (jh : Jvm.JvmHeap NsbExt := {}) : NsbState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def nsbBeqRefExt : NsbExt → NsbExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .coroSuspended, .coroSuspended => some true
  | .coroSuspended, _ => some false
  | _, .coroSuspended => some false
  | _, _ => none

private def nsbIsSubtypeOf (subCls supCls : String) : Bool :=
  match supCls with
  | "com/alexvanyo/composelife/ui/util/DraggableAnchors2D" => subCls == nsbClsGridAnchors
  | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig" => subCls == nsbClsTrackingCfg
  | "kotlin/jvm/functions/Function2" => subCls == nsbClsSbo11 || subCls == nsbClsSbo112
  | "kotlin/coroutines/Continuation" => subCls == nsbClsSbo11 || subCls == nsbClsSbo112
  | _ => Jvm.defaultIsSubtypeOf subCls supCls

private def nsbCheckInstanceOf (cls : String) (e : NsbExt) : Bool :=
  match cls, e with
  | "androidx/compose/runtime/Applier", .applier => true
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument", .paramArg _ => true
  | _, _ => false

private def nsbCheckCast (cls : String) (v : NsbVal) : Option NsbVal :=
  match cls, v with
  | "androidx/compose/ui/Modifier", .ext .modCompanion => some (.ext (.modifier ["Companion"]))
  | "androidx/compose/ui/Modifier", .ext (.modifier _) => some v
  | "androidx/compose/foundation/layout/BoxScope", .ext .boxScope => some v
  | "androidx/compose/animation/core/AnimationSpec", .ext .animSpec => some v
  | "com/alexvanyo/composelife/sessionvalue/SessionValue", .ext (.sessionVal _ _ _ _ _) => some v
  | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection", .ext (.selection _ _ _ _) => some v
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", .ext (.draggable _ _) => some v
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", .heapRef _ => some v
  | "com/alexvanyo/composelife/model/GameOfLifeState", .ext (.golState _) => some v
  | "androidx/compose/ui/unit/IntOffset", .ext (.boxedIntOffset _) => some v
  | "kotlin/jvm/functions/Function0", .ext (.lambda _) => some v
  | "kotlin/jvm/functions/Function1", .ext (.lambda _) => some v
  | "kotlin/jvm/functions/Function1", .ext .setSelFn => some v
  | "kotlin/jvm/functions/Function2", .ext (.lambda _) => some v
  | "kotlin/jvm/functions/Function2", .heapRef _ => some v
  | "kotlinx/coroutines/CoroutineScope", .ext .coroScope => some v
  | "kotlin/coroutines/Continuation", .ext (.continuation _) => some v
  | "kotlin/coroutines/Continuation", .heapRef _ => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def nsbMkHooks
    (runInvokeStatic : NsbState → String → String → String →
      Option (Option NsbState ⊕ Option NsbVal) := fun _ _ _ _ => none)
    (runInvokeSpecial : NsbState → String → String → String →
      Option (Option NsbState ⊕ Option NsbVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : NsbState → String → String → String →
      Option (Option NsbState ⊕ Option NsbVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks NsbExt NsbHeap where
  beqRefExt := nsbBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := nsbIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf nsbCheckInstanceOf
  checkCast := nsbCheckCast
  resolveStatic st cls field _desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match field with | "Companion" => some (.ext .composerCompanion) | _ => none
    | "androidx/compose/ui/Modifier" =>
      match field with | "Companion" => some (.ext .modCompanion) | _ => none
    | "androidx/compose/ui/Alignment" =>
      match field with | "Companion" => some (.ext .alignCompanion) | _ => none
    | "androidx/compose/ui/node/ComposeUiNode" =>
      match field with | "Companion" => some (.ext .uiNodeCompanion) | _ => none
    | "androidx/compose/foundation/layout/BoxScopeInstance" =>
      match field with | "INSTANCE" => some (.ext .boxScope) | _ => none
    | "androidx/compose/material3/MaterialTheme" =>
      match field with | "INSTANCE" => some (.ext .materialTheme) | _ => none
    | "kotlin/Unit" =>
      match field with | "INSTANCE" => some (.ext .unitObj) | _ => none
    | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
      match field with | "$stable" => some (.i32 0) | _ => none
    | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection" =>
      match field with | "$stable" => some (.i32 0) | _ => none
    | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking" =>
      match field with | "$stable" => some (.i32 0) | _ => none
    | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsm name _desc :=
    match bsm with
    | "LambdaMetafactory" =>
      match st.stack with
      -- NonInteractableCells recompose lambda (11 args above ScopeUpdateScope)
      | .i32 _ :: .i32 _ :: .i32 _ :: _ :: .i32 _ :: .i64 _ :: _ :: .f32 _ :: _ :: _ :: _ :: .ext .scopeUpdate :: _ =>
        Jvm.stepInvokeDynamicPopN st 11 (fun _ => .ext (.lambda "l11"))
      -- SelectionBoxOverlay recompose lambda (9 args above ScopeUpdateScope)
      | .i32 _ :: .i32 _ :: _ :: _ :: .f32 _ :: _ :: _ :: _ :: _ :: .ext .scopeUpdate :: _ =>
        Jvm.stepInvokeDynamicPopN st 9 (fun _ => .ext (.lambda "l9"))
      -- lambda$10$0 / $11$0 / $12$0 (3 args: draggable, cellWindow, scale)
      | .f32 _ :: .ext (.cellWindow _ _) :: .ext (.draggable _ _) :: _ =>
        Jvm.stepInvokeDynamicPopN st 3 (fun _ => .ext (.lambda "l3"))
      -- lambda$3$0 (2 args: setSelFn, stateBox)
      | .ext (.stateBox _) :: .ext .setSelFn :: _ =>
        Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.lambda "l2"))
      -- lambda$6$0 (2 args: offset, confirmFn)
      | .ext (.lambda _) :: .i64 _ :: _ =>
        Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.lambda "l2"))
      -- lambda$5$0 (1 arg: confirmFn)
      | .ext (.lambda _) :: _ =>
        Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda "l1"))
      -- lambda$9$0 & $1$1.invokeSuspend$lambda$0 (1 arg: draggable)
      | .ext (.draggable _ _) :: _ =>
        Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda "l1"))
      -- lambda$4$0 (0 args)
      | _ =>
        Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.lambda "l0"))
    | "makeConcatWithConstants" =>
      match name, st.stack with
      | "\x01, \x01", .i32 y :: .i32 x :: rest =>
        let s := toString x.toInt32.toInt ++ ", " ++ toString y.toInt32.toInt
        .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match runInvokeStatic st cls method desc with
    | some r => r
    | none =>
      match method with
      | "checkNotNullParameter" =>
        match st.stack with
        | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "sourceInformation" =>
        match st.stack with
        | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "sourceInformationMarkerStart" =>
        match st.stack with
        | _ :: _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "sourceInformationMarkerEnd" =>
        match st.stack with
        | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "isTraceInProgress" =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: st.stack })
      | "updateChangedFlags" =>
        match st.stack with
        | .i32 f :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 f :: rest })
        | _ => .inr none
      | "getCOROUTINE_SUSPENDED" =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .coroSuspended :: st.stack })
      | "throwOnFailure" =>
        match st.stack with
        | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | _ =>
        match cls with
        | "java/lang/Float" =>
          match method, st.stack with
          | "floatToRawIntBits", .f32 f :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 f.toBits :: rest })
          | _, _ => .inr none
        | "java/lang/Long" =>
          match method, st.stack with
          | "hashCode", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 v.toUInt32 :: rest })
          | "valueOf", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .boxedLong v :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/unit/IntOffset" =>
          match method, st.stack with
          | "constructor-impl", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
          | "box-impl", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset v) :: rest })
          | "getX-impl", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (v >>> 32).toUInt32 :: rest })
          | "getY-impl", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 v.toUInt32 :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/geometry/Offset" =>
          match method, st.stack with
          | "constructor-impl", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
          | "box-impl", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset v) :: rest })
          | "times-tuRUvjQ", .f32 s :: .i64 off :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 (nsbOffsetTimes off s) :: rest })
          | "plus-MK-Hz9U", .i64 b :: .i64 a :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 (nsbOffsetPlus a b) :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/model/CellWindow" =>
          match method, st.stack with
          | "getWidth-impl", .ext (.cellWindow w _) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
          | "getHeight-impl", .ext (.cellWindow _ h) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection" =>
          match method, st.stack with
          | "copy-I_oMVgE$default", _ :: _ :: .i64 newOff :: _ :: .ext (.selection csId w h _) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.selection csId w h newOff) :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt" =>
          match method, st.stack with
          | "PlatformNonInteractableCells-eFsUips",
            _ :: _ :: _ :: .i32 inOv :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with
                platformNicCalls := st.heap.platformNicCalls + 1,
                lastInOverlay := some (inOv != 0) } })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/NonInteractableCellsKt" =>
          match method, st.stack with
          | "NonInteractableCells-eFsUips",
            _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 } })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt" =>
          match method, st.stack with
          | "SelectionBoxOverlay-h8_qAlU",
            _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 } })
          | _, _ => .inr none
        | "androidx/compose/runtime/SnapshotStateKt" =>
          match method, st.stack with
          | "rememberUpdatedState", _ :: _ :: v :: rest =>
            let boxId := match v with | .ext (.sessionVal _ _ _ _ _) => 1 | _ => 2
            .inl (some { st with pc := st.pc + 1, stack := .ext (.stateBox boxId) :: rest })
          | "snapshotFlow", .ext (.lambda tag) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj ("snap:" ++ tag)) :: rest })
          | _, _ => .inr none
        | "androidx/compose/runtime/saveable/SaverKt" =>
          match method, st.stack with
          | "Saver", _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .saver :: rest })
          | _, _ => .inr none
        | "androidx/compose/runtime/saveable/RememberSaveableKt" =>
          match method, st.stack with
          | "rememberSaveable", _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.draggable 0 0) :: rest })
          | _, _ => .inr none
        | "androidx/compose/runtime/EffectsKt" =>
          match method, st.stack with
          | "LaunchedEffect", _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with launchedEffects := st.heap.launchedEffects + 1 } })
          | _, _ => .inr none
        | "androidx/compose/animation/core/AnimationSpecKt" =>
          match method, st.stack with
          | "spring$default", _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .animSpec :: rest })
          | "snap$default", _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .animSpec :: rest })
          | _, _ => .inr none
        | "androidx/compose/foundation/layout/SizeKt" =>
          match method, st.stack with
          | "fillMaxSize$default", _ :: _ :: _ :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["fillMaxSize"])) :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt" =>
          match method, st.stack with
          | "boxLayoutByHandles", _ :: _ :: _ :: _ :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["boxLayoutByHandles"])) :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/CellStateDragAndDrop_desktopKt" =>
          match method, st.stack with
          | "cellStateDragAndDropSource", _ :: _ :: _ :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["dndSource"])) :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt" =>
          match method, st.stack with
          | "anchoredDraggable2D$default", _ :: _ :: _ :: _ :: _ :: _ :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["anchoredDraggable2D"])) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/platform/TestTagKt" =>
          match method, st.stack with
          | "testTag", .str tag :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["testTag:" ++ tag])) :: rest })
          | _, _ => .inr none
        | "androidx/compose/foundation/layout/BoxKt" =>
          match method, st.stack with
          | "maybeCachedBoxMeasurePolicy", _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .measurePolicy :: rest })
          | _, _ => .inr none
        | "androidx/compose/runtime/ComposablesKt" =>
          match method, st.stack with
          | "getCurrentCompositeKeyHashCode", _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 1 :: rest })
          | "invalidApplier", rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest })
          | _, _ => .inr none
        | "androidx/compose/ui/ComposedModifierKt" =>
          match method, st.stack with
          | "materializeModifier", m :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := m :: rest })
          | _, _ => .inr none
        | "androidx/compose/runtime/Updater" =>
          match method, st.stack with
          | "constructor-impl", c :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := c :: rest })
          | "set-impl", _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest })
          | "reconcile-impl", _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/model/GameOfLifeStateKt" =>
          match method, st.stack with
          | "GameOfLifeState", .ext (.cellState id _ _) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.golState id) :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportStateKt" =>
          match method, st.stack with
          | "rememberTrackingCellWindowViewportState", _ :: _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .trackingVpState :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/draw/ClipKt" =>
          match method, st.stack with
          | "clipToBounds", .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["clipToBounds"])) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/draw/AlphaKt" =>
          match method, st.stack with
          | "alpha", _ :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["alpha"])) :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/__GENERATED__CALLABLES__Kt" =>
          match method, st.stack with
          | "ThumbnailImmutableCellWindow", _ :: _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with thumbWindowCalls := st.heap.thumbWindowCalls + 1 } })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/SelectingBoxKt" =>
          match method, st.stack with
          | "SelectingBox-iJQMabo", _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with selectingBoxCalls := st.heap.selectingBoxCalls + 1 } })
          | _, _ => .inr none
        | "kotlinx/coroutines/flow/FlowKt" =>
          match method, st.stack with
          | "onEach", _fn :: .ext (.flowObj tag) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj ("onEach:" ++ tag)) :: rest })
          | "collect", _cont :: .ext (.flowObj _) :: rest =>
            let res := if st.heap.collectSuspends then .ext .coroSuspended else .ext .unitObj
            .inl (some { st with pc := st.pc + 1, stack := res :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbKt" =>
          match method, st.stack with
          | "ParameterizedStringArgument", .i32 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.paramArg v) :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbNonAndroidKt" =>
          match method, st.stack with
          | "ParameterizedString", .heapRef arrAddr :: .str fmt :: rest =>
            let cnt := match st.jvmHeap.objects[arrAddr]? with
              | some (.objArray _ elems) => elems.size
              | _ => 0
            .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr fmt cnt) :: rest })
          | _, _ => .inr none
        | _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Object" =>
        match method, st.stack with
        | "<init>", _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
        match method, st.stack with
        | "<init>", cont :: .i32 arity :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "arity" (.i32 arity)
          let h2 := h1.writeField addr "completion" cont
          let h3 := h2.writeField addr "label" (.i32 0)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
        | _, _ => .inr none
      | "java/lang/IllegalStateException" =>
        match method, st.stack with
        | "<init>", .str msg :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "message" (.str msg)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d" =>
        match method, st.stack with
        | "<init>", _marker :: cw :: .f32 sz :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "scaledCellPixelSize" (.f32 sz)
          let h2 := h1.writeField addr "cellWindow" cw
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" =>
        match method, st.stack with
        | "<init>", confirm :: spec :: initVal :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "initialValue" initVal
          let h2 := h1.writeField addr "animationSpec" spec
          let h3 := h2.writeField addr "confirmValueChange" confirm
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking" =>
        match method, st.stack with
        | "<init>", _ :: _ :: _ :: _ :: _ :: .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt$SelectionBoxOverlay$1$1" =>
        match method, st.stack with
        | "<init>", _ :: _ :: _ :: _ :: .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "androidx/compose/runtime/Composer$Companion" =>
        match method, st.stack with
        | "getEmpty", .ext .composerCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/Alignment$Companion" =>
        match method, st.stack with
        | "getTopStart", .ext .alignCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .alignVal :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/node/ComposeUiNode$Companion" =>
        match method, st.stack with
        | "getConstructor", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda "ctor") :: rest })
        | "getSetMeasurePolicy", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda "setMP") :: rest })
        | "getSetResolvedCompositionLocals", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda "setCL") :: rest })
        | "getSetCompositeKeyHash", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda "setCKH") :: rest })
        | "getApplyOnDeactivatedNodeAssertion", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda "applyDeact") :: rest })
        | "getSetModifier", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda "setMod") :: rest })
        | _, _ => .inr none
      | "androidx/compose/material3/MaterialTheme" =>
        match method, st.stack with
        | "getColorScheme", _ :: _ :: .ext .materialTheme :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .colorScheme :: rest })
        | _, _ => .inr none
      | "androidx/compose/material3/ColorScheme" =>
        match method, st.stack with
        | "getTertiary-0d7_KjU", .ext .colorScheme :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 0xFF8844CC :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
        match method, st.stack with
        | "getValue", .ext (.sessionVal _ csId w h off) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.selection csId w h off) :: rest })
        | "getValueId", .ext (.sessionVal vid _ _ _ _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid vid) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection" =>
        match method, st.stack with
        | "getOffset-nOcc-ac", .ext (.selection _ _ _ off) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 off :: rest })
        | "getCellState", .ext (.selection csId w h _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState csId w h) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/model/CellState" =>
        match method, st.stack with
        | "getBoundingBox-wpbbTek", .ext (.cellState _ w h) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.cellWindow w h) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" =>
        match method, st.stack with
        | "getCurrentValue", .ext (.draggable cur _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset cur) :: rest })
        | "getTargetValue", .ext (.draggable cur _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset cur) :: rest })
        | "requireOffset-F1C5BW0", .ext (.draggable _ req) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 req :: rest })
        | "updateAnchors", _ :: _ :: .ext (.draggable _ _) :: rest =>
          .inl (some { st with
            pc := st.pc + 1, stack := rest,
            heap := { st.heap with updateAnchorsCalls := st.heap.updateAnchorsCalls + 1 } })
        | _, _ => .inr none
      | "androidx/compose/ui/unit/IntOffset" =>
        match method, st.stack with
        | "unbox-impl", .ext (.boxedIntOffset off) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 off :: rest })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, st.stack with
      | "startRestartGroup", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest })
      | "changed", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "changedInstance", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "shouldExecute", _ :: _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.shouldExecute then 1 else 0) :: rest })
      | "skipToGroupEnd", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endRestartGroup", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .scopeUpdate :: rest })
      | "rememberedValue", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | "updateRememberedValue", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getCurrentCompositionLocalMap", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
      | "getApplier", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
      | "startReusableNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getInserting", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.inserting then 1 else 0) :: rest })
      | "createNode", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "useNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/ScopeUpdateScope" =>
      match method, st.stack with
      | "updateScope", _ :: .ext .scopeUpdate :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := rest,
          heap := { st.heap with updateScopeCalls := st.heap.updateScopeCalls + 1 } })
      | _, _ => .inr none
    | "androidx/compose/foundation/layout/BoxScope" =>
      match method, st.stack with
      | "matchParentSize", .ext (.modifier tags) :: .ext .boxScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["matchParentSize"])) :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/State" =>
      match method, st.stack with
      | "getValue", .ext (.stateBox 1) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := st.heap.stateSlot1 :: rest })
      | "getValue", .ext (.stateBox 2) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := st.heap.stateSlot2 :: rest })
      | _, _ => .inr none
    | "kotlin/jvm/functions/Function1" =>
      match method, st.stack with
      | "invoke", .ext (.selection _ _ _ newOff) :: .ext .setSelFn :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := .ext .unitObj :: rest,
          heap := { st.heap with setSelOffsets := newOff :: st.heap.setSelOffsets } })
      | _, _ => .inr none
    | _ => .inr none

private def nsbBaseHooks : Jvm.JvmHooks NsbExt NsbHeap := nsbMkHooks

private def nsbL1Hooks : Jvm.JvmHooks NsbExt NsbHeap :=
  nsbMkHooks
    (runInvokeStatic := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt",
        "SelectionBoxOverlay_h8_qAlU$lambda$1", s :: rest =>
        match Jvm.runJvmRes nsbBaseHooks 20 SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_1_prog
            (initNsbState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt",
        "SelectionBoxOverlay_h8_qAlU$lambda$2", s :: rest =>
        match Jvm.runJvmRes nsbBaseHooks 20 SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_2_prog
            (initNsbState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)
    (runInvokeSpecial := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/resources/Strings", "<init>", self :: rest =>
        match Jvm.runJvmRes nsbBaseHooks 10 Strings_init_prog
            (initNsbState [(0, self)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt$SelectionBoxOverlay$1$1",
        "<init>", cont :: s1 :: s2 :: drag :: self :: rest =>
        match Jvm.runJvmRes nsbBaseHooks 20 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_init_prog
            (initNsbState [(0, self), (1, drag), (2, s2), (3, s1), (4, cont)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt$SelectionBoxOverlay$1$1$2",
        "<init>", cont :: s1 :: s2 :: self :: rest =>
        match Jvm.runJvmRes nsbBaseHooks 20 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_2_init_prog
            (initNsbState [(0, self), (1, s2), (2, s1), (3, cont)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

private def nsbL2Hooks : Jvm.JvmHooks NsbExt NsbHeap :=
  nsbMkHooks
    (runInvokeStatic := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt",
        "access$SelectionBoxOverlay_h8_qAlU$lambda$1", s :: rest =>
        match Jvm.runJvmRes nsbL1Hooks 15 SelectionBoxOverlayKt_access_SelectionBoxOverlay_h8_qAlU_lambda_1_prog
            (initNsbState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt",
        "access$SelectionBoxOverlay_h8_qAlU$lambda$2", s :: rest =>
        match Jvm.runJvmRes nsbL1Hooks 15 SelectionBoxOverlayKt_access_SelectionBoxOverlay_h8_qAlU_lambda_2_prog
            (initNsbState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)
    (runInvokeVirtual := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt$SelectionBoxOverlay$1$1",
        "create", cont :: scope :: self :: rest =>
        match Jvm.runJvmRes nsbL1Hooks 30 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_create_prog
            (initNsbState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt$SelectionBoxOverlay$1$1",
        "invokeSuspend", res :: self :: rest =>
        match Jvm.runJvmRes nsbL1Hooks 60 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_invokeSuspend_prog
            (initNsbState [(0, self), (1, res)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt$SelectionBoxOverlay$1$1$2",
        "create", cont :: offBox :: self :: rest =>
        match Jvm.runJvmRes nsbL1Hooks 30 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_2_create_prog
            (initNsbState [(0, self), (1, offBox), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

private def nsbL3Hooks : Jvm.JvmHooks NsbExt NsbHeap :=
  nsbMkHooks
    (runInvokeVirtual := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt$SelectionBoxOverlay$1$1",
        "invoke", cont :: scope :: self :: rest =>
        match Jvm.runJvmRes nsbL2Hooks 30 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_invoke_prog
            (initNsbState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt$SelectionBoxOverlay$1$1$2",
        "create", cont :: offBox :: self :: rest =>
        match Jvm.runJvmRes nsbL1Hooks 30 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_2_create_prog
            (initNsbState [(0, self), (1, offBox), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt$SelectionBoxOverlay$1$1$2",
        "invokeSuspend", res :: self :: rest =>
        match Jvm.runJvmRes nsbL2Hooks 60 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_2_invokeSuspend_prog
            (initNsbState [(0, self), (1, res)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

private def nsbL4Hooks : Jvm.JvmHooks NsbExt NsbHeap :=
  nsbMkHooks
    (runInvokeVirtual := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt$SelectionBoxOverlay$1$1$2",
        "invoke-ar5cAso", cont :: .i64 off :: self :: rest =>
        match Jvm.runJvmRes nsbL3Hooks 30 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_2_invoke_prog
            (initNsbState [(0, self), (1, .i64 off), (3, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

/-- Formal JVM bytecode equivalence for `NonInteractableCellsKt` and `resources/Strings` (6 methods). -/
theorem nonInteractableCells_and_strings_equiv (x y : UInt32) :
    let nicArgs : List (Nat × NsbVal) :=
      [(0, .ext .imageLoader), (1, .ext .prefsHolder), (2, .ext (.golState 0)),
       (3, .f32 (12.0 : Float32)), (4, .ext (.cellWindow 10 10)), (5, .i64 0),
       (7, .i32 0), (8, .null), (9, .i32 1), (10, .ext .composer), (11, .i32 0), (12, .i32 96)]
    -- NonInteractableCells: executes PlatformNonInteractableCells with default modifier & inOverlay=false
    (∃ s, Jvm.runJvmRes nsbBaseHooks 320 NonInteractableCellsKt_NonInteractableCells_prog
      (initNsbState nicArgs { shouldExecute := true } {}) = some (.unit, s) ∧
      s.heap.platformNicCalls = 1 ∧ s.heap.lastInOverlay = some false ∧ s.heap.updateScopeCalls = 1) ∧
    -- NonInteractableCells: skips when shouldExecute = false
    (∃ s, Jvm.runJvmRes nsbBaseHooks 320 NonInteractableCellsKt_NonInteractableCells_prog
      (initNsbState nicArgs { shouldExecute := false } {}) = some (.unit, s) ∧
      s.heap.platformNicCalls = 0 ∧ s.heap.updateScopeCalls = 1) ∧
    -- NonInteractableCells recompose lambda
    (∃ s, Jvm.runJvmRes nsbBaseHooks 30 NonInteractableCellsKt_NonInteractableCells_eFsUips_lambda_0_prog
      (initNsbState [(0, .ext .imageLoader), (1, .ext .prefsHolder), (2, .ext (.golState 0)),
                     (3, .f32 (12.0 : Float32)), (4, .ext (.cellWindow 10 10)), (5, .i64 0),
                     (7, .i32 0), (8, .ext (.modifier [])), (9, .i32 0), (10, .i32 0), (11, .i32 0),
                     (12, .ext .composer)] {} {}) = some (.ext .unitObj, s) ∧
      s.heap.recomposeCalls = 1) ∧
    -- resources/Strings <clinit> -> <init>
    (∃ s, Jvm.runJvmRes nsbL1Hooks 20 Strings_clinit_prog
      (initNsbState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? nsbClsStrings "INSTANCE" = some (.heapRef 0)) ∧
    -- resources/Strings_nonAndroidKt.InteractableCellContentDescription & SelectingBoxHandle
    (∃ s, Jvm.runJvmRes nsbBaseHooks 25 Strings_nonAndroidKt_InteractableCellContentDescription_prog
      (initNsbState [(0, .heapRef 0), (1, .i32 x), (2, .i32 y)] {} {}) =
      some (.ext (.paramStr (Jvm.i32ToDecimalString x ++ ", " ++ Jvm.i32ToDecimalString y) 0), s)) ∧
    (∃ s, Jvm.runJvmRes nsbBaseHooks 35 Strings_nonAndroidKt_SelectingBoxHandle_prog
      (initNsbState [(0, .heapRef 0), (1, .i32 x), (2, .i32 y)] {} {}) =
      some (.ext (.paramStr "Selection handle: %d, %d" 2), s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · have h : ∃ s, Jvm.runJvmRes nsbBaseHooks 25 Strings_nonAndroidKt_InteractableCellContentDescription_prog
        (initNsbState [(0, .heapRef 0), (1, .i32 x), (2, .i32 y)] {} {}) =
        some (.ext (.paramStr (Jvm.i32ToDecimalString x ++ ("," ++ (" " ++ (Jvm.i32ToDecimalString y ++ "")))) 0), s) := by
      jvm_prove
    have hcs : "," ++ " " = ", " := rfl
    simpa only [String.append_assoc, String.append_empty, ← hcs] using h
  · jvm_prove

/-- Formal JVM bytecode equivalence for `SelectionBoxOverlayKt.SelectionBoxOverlay-h8_qAlU`
    composable (execute & skip paths) and its recompose lambda. -/
theorem selectionBoxOverlay_composable_equiv (w h : UInt32) (scale : Float32) :
    let sboArgs : List (Nat × NsbVal) :=
      [(0, .ext .thumbWindow), (1, .ext (.sessionVal 1 7 w h 0)), (2, .ext .setSelFn),
       (3, .ext .getSelCsFn), (4, .f32 scale), (5, .ext (.cellWindow w h)),
       (6, .null), (7, .ext .composer), (8, .i32 0), (9, .i32 32)]
    (∃ s, Jvm.runJvmRes nsbBaseHooks 1200 SelectionBoxOverlayKt_SelectionBoxOverlay_prog
      (initNsbState sboArgs { shouldExecute := true, inserting := true } {}) = some (.unit, s) ∧
      s.heap.updateAnchorsCalls = 1 ∧ s.heap.launchedEffects = 1 ∧
      s.heap.thumbWindowCalls = 1 ∧ s.heap.selectingBoxCalls = 1 ∧ s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes nsbBaseHooks 180 SelectionBoxOverlayKt_SelectionBoxOverlay_prog
      (initNsbState sboArgs { shouldExecute := false } {}) = some (.unit, s) ∧
      s.heap.launchedEffects = 0 ∧ s.heap.thumbWindowCalls = 0 ∧ s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes nsbBaseHooks 30 SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_14_prog
      (initNsbState [(0, .ext .thumbWindow), (1, .ext (.sessionVal 1 7 w h 0)), (2, .ext .setSelFn),
                     (3, .ext .getSelCsFn), (4, .f32 scale), (5, .ext (.cellWindow w h)),
                     (6, .ext (.modifier [])), (7, .i32 0), (8, .i32 0), (9, .ext .composer)] {} {}) =
      some (.ext .unitObj, s) ∧ s.heap.recomposeCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-- Formal JVM bytecode equivalence for `SelectionBoxOverlayKt` corner handle math,
    saver round-trip, and `$SelectionBoxOverlay$1$1` / `$1$1$2` coroutines (23 methods). -/
theorem selectionBoxOverlay_helpers_and_coroutines_equiv (w h : UInt32) (scale : Float32) (reqOff newOff : UInt64) :
    let jh11 : Jvm.JvmHeap NsbExt :=
      { objects := #[.instance nsbClsSbo11
          [("$draggable2DState", .ext (.draggable newOff reqOff)),
           ("$currentSetSelectionState$delegate", .ext (.stateBox 2)),
           ("$currentSelectionSessionState$delegate", .ext (.stateBox 1)),
           ("label", .i32 0)]] }
    let jh11Bad : Jvm.JvmHeap NsbExt :=
      { objects := #[.instance nsbClsSbo11 [("label", .i32 2)]] }
    let jh112 : Jvm.JvmHeap NsbExt :=
      { objects := #[.instance nsbClsSbo112
          [("$currentSetSelectionState$delegate", .ext (.stateBox 2)),
           ("$currentSelectionSessionState$delegate", .ext (.stateBox 1)),
           ("J$0", .i64 newOff), ("label", .i32 0)]] }
    let jh112Bad : Jvm.JvmHeap NsbExt :=
      { objects := #[.instance nsbClsSbo112 [("J$0", .i64 newOff), ("label", .i32 1)]] }
    let fw := Jvm.i32ToFloat32 w
    let fh := Jvm.i32ToFloat32 h
    let f0 := Float32.ofBits 0
    -- confirmValueChange (lambda_3_0)
    (∃ s, Jvm.runJvmRes nsbL1Hooks 35 SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_3_0_prog
      (initNsbState [(0, .ext .setSelFn), (1, .ext (.stateBox 1)), (2, .ext (.boxedIntOffset newOff))] {} {}) =
      some (.i32 1, s) ∧ s.heap.setSelOffsets = [newOff]) ∧
    -- Saver.save (lambda_4_0), Saver.restore (lambda_5_0), initial factory (lambda_6_0)
    (∃ s, Jvm.runJvmRes nsbBaseHooks 40 SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_4_0_prog
      (initNsbState [(0, .ext .saver), (1, .ext (.draggable newOff reqOff))] {} {}) =
      some (.boxedLong (nsbPackIntOffset (newOff >>> 32).toUInt32 newOff.toUInt32), s)) ∧
    (∃ s, Jvm.runJvmRes nsbBaseHooks 60 SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_5_0_prog
      (initNsbState [(0, .ext (.lambda "confirm")), (1, .i64 newOff)] {} {}) = some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "confirmValueChange" = some (.ext (.lambda "confirm"))) ∧
    (∃ s, Jvm.runJvmRes nsbBaseHooks 30 SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_6_0_prog
      (initNsbState [(0, .i64 newOff), (2, .ext (.lambda "confirm"))] {} {}) = some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "initialValue" = some (.ext (.boxedIntOffset newOff))) ∧
    -- All 4 selection box corner handles (topLeft, topRight, bottomRight, bottomLeft)
    (∃ s, Jvm.runJvmRes nsbBaseHooks 15 SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_9_0_prog
      (initNsbState [(0, .ext (.draggable newOff reqOff))] {} {}) = some (.ext (.boxedOffset reqOff), s)) ∧
    (∃ s, Jvm.runJvmRes nsbBaseHooks 45 SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_10_0_prog
      (initNsbState [(0, .ext (.draggable newOff reqOff)), (1, .ext (.cellWindow w h)), (2, .f32 scale)] {} {}) =
      some (.ext (.boxedOffset (nsbOffsetPlus reqOff (nsbOffsetTimes (nsbPackOffsetF32 fw f0) scale))), s)) ∧
    (∃ s, Jvm.runJvmRes nsbBaseHooks 45 SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_11_0_prog
      (initNsbState [(0, .ext (.draggable newOff reqOff)), (1, .ext (.cellWindow w h)), (2, .f32 scale)] {} {}) =
      some (.ext (.boxedOffset (nsbOffsetPlus reqOff (nsbOffsetTimes (nsbPackOffsetF32 fw fh) scale))), s)) ∧
    (∃ s, Jvm.runJvmRes nsbBaseHooks 45 SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_12_0_prog
      (initNsbState [(0, .ext (.draggable newOff reqOff)), (1, .ext (.cellWindow w h)), (2, .f32 scale)] {} {}) =
      some (.ext (.boxedOffset (nsbOffsetPlus reqOff (nsbOffsetTimes (nsbPackOffsetF32 f0 fh) scale))), s)) ∧
    -- $SelectionBoxOverlay$1$1 coroutine (invoke_1 -> invoke -> create + invokeSuspend, lambda_0, bad label)
    (∃ s, Jvm.runJvmRes nsbL3Hooks 30 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_invoke_1_prog
      (initNsbState [(0, .heapRef 0), (1, .ext .coroScope), (2, .ext (.continuation 0))]
        { collectSuspends := false } jh11) = some (.ext .unitObj, s)) ∧
    (∃ s, Jvm.runJvmRes nsbL1Hooks 50 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_invokeSuspend_prog
      (initNsbState [(0, .heapRef 0), (1, .ext .unitObj)] { collectSuspends := true } jh11) =
      some (.ext .coroSuspended, s)) ∧
    (∃ s, Jvm.runJvmRes nsbBaseHooks 15 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_invokeSuspend_lambda_0_prog
      (initNsbState [(0, .ext (.draggable newOff reqOff))] {} {}) = some (.ext (.boxedIntOffset newOff), s)) ∧
    (∃ s, Jvm.runJvmResWithHandlers nsbL1Hooks [] (fun _ _ => none) 40
      SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_invokeSuspend_prog
      (initNsbState [(0, .heapRef 0), (1, .ext .unitObj)] {} jh11Bad) = some (.thrown (.heapRef 1), s)) ∧
    -- $SelectionBoxOverlay$1$1$2 coroutine (invoke_1 -> invoke -> create + invokeSuspend -> access$lambda$1/2, bad label)
    (∃ s, Jvm.runJvmRes nsbL4Hooks 30 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_2_invoke_1_prog
      (initNsbState [(0, .heapRef 0), (1, .ext (.boxedIntOffset newOff)), (2, .ext (.continuation 0))] {} jh112) =
      some (.ext .unitObj, s) ∧ s.heap.setSelOffsets = [newOff]) ∧
    (∃ s, Jvm.runJvmResWithHandlers nsbL2Hooks [] (fun _ _ => none) 40
      SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_2_invokeSuspend_prog
      (initNsbState [(0, .heapRef 0), (1, .ext .unitObj)] {} jh112Bad) = some (.thrown (.heapRef 1), s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Direct JVM bytecode equivalence for `Strings.<init>`, `SelectionBoxOverlayKt` delegate lambdas
    and bridges, and `$SelectionBoxOverlay$1$1` / `$1$1$2` constructors, `create`, `invoke`, and
    normal `invokeSuspend` (12 methods). -/
theorem selectionBoxOverlay_direct_inits_and_delegates_equiv (reqOff newOff : UInt64) :
    let jhBlank (cls : String) : Jvm.JvmHeap NsbExt := { objects := #[.instance cls []] }
    let jh11 : Jvm.JvmHeap NsbExt :=
      { objects := #[.instance nsbClsSbo11
          [("$draggable2DState", .ext (.draggable newOff reqOff)),
           ("$currentSetSelectionState$delegate", .ext (.stateBox 2)),
           ("$currentSelectionSessionState$delegate", .ext (.stateBox 1)),
           ("label", .i32 0)]] }
    let jh112 : Jvm.JvmHeap NsbExt :=
      { objects := #[.instance nsbClsSbo112
          [("$currentSetSelectionState$delegate", .ext (.stateBox 2)),
           ("$currentSelectionSessionState$delegate", .ext (.stateBox 1)),
           ("J$0", .i64 newOff), ("label", .i32 0)]] }
    (∃ s, Jvm.runJvmRes nsbBaseHooks 10 Strings_init_prog
      (initNsbState [(0, .heapRef 0)] {} (jhBlank nsbClsStrings)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes nsbBaseHooks 20 SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_1_prog
      (initNsbState [(0, .ext (.stateBox 1))] {} {}) = some (.ext (.sessionVal 1 7 4 3 0), s)) ∧
    (∃ s, Jvm.runJvmRes nsbBaseHooks 20 SelectionBoxOverlayKt_SelectionBoxOverlay_h8_qAlU_lambda_2_prog
      (initNsbState [(0, .ext (.stateBox 2))] {} {}) = some (.ext .setSelFn, s)) ∧
    (∃ s, Jvm.runJvmRes nsbL1Hooks 15 SelectionBoxOverlayKt_access_SelectionBoxOverlay_h8_qAlU_lambda_1_prog
      (initNsbState [(0, .ext (.stateBox 1))] {} {}) = some (.ext (.sessionVal 1 7 4 3 0), s)) ∧
    (∃ s, Jvm.runJvmRes nsbL1Hooks 15 SelectionBoxOverlayKt_access_SelectionBoxOverlay_h8_qAlU_lambda_2_prog
      (initNsbState [(0, .ext (.stateBox 2))] {} {}) = some (.ext .setSelFn, s)) ∧
    (∃ s, Jvm.runJvmRes nsbBaseHooks 20 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_init_prog
      (initNsbState [(0, .heapRef 0), (1, .ext (.draggable newOff reqOff)), (2, .ext (.stateBox 2)),
                     (3, .ext (.stateBox 1)), (4, .ext (.continuation 0))] {} (jhBlank nsbClsSbo11)) =
      some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes nsbL1Hooks 30 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_create_prog
      (initNsbState [(0, .heapRef 0), (1, .ext .coroScope), (2, .ext (.continuation 0))] {} jh11) =
      some (.heapRef 1, s)) ∧
    (∃ s, Jvm.runJvmRes nsbL2Hooks 30 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_invoke_prog
      (initNsbState [(0, .heapRef 0), (1, .ext .coroScope), (2, .ext (.continuation 0))]
        { collectSuspends := false } jh11) = some (.ext .unitObj, s)) ∧
    (∃ s, Jvm.runJvmRes nsbBaseHooks 20 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_2_init_prog
      (initNsbState [(0, .heapRef 0), (1, .ext (.stateBox 2)), (2, .ext (.stateBox 1)),
                     (3, .ext (.continuation 0))] {} (jhBlank nsbClsSbo112)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes nsbL1Hooks 30 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_2_create_prog
      (initNsbState [(0, .heapRef 0), (1, .ext (.boxedIntOffset newOff)), (2, .ext (.continuation 0))] {} jh112) =
      some (.heapRef 1, s)) ∧
    (∃ s, Jvm.runJvmRes nsbL3Hooks 30 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_2_invoke_prog
      (initNsbState [(0, .heapRef 0), (1, .i64 newOff), (3, .ext (.continuation 0))] {} jh112) =
      some (.ext .unitObj, s) ∧ s.heap.setSelOffsets = [newOff]) ∧
    (∃ s, Jvm.runJvmRes nsbL2Hooks 60 SelectionBoxOverlayKt_SelectionBoxOverlay_1_1_2_invokeSuspend_prog
      (initNsbState [(0, .heapRef 0), (1, .ext .unitObj)] {} jh112) =
      some (.ext .unitObj, s) ∧ s.heap.setSelOffsets = [newOff]) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

end UiCells.KotlinJvmVerification

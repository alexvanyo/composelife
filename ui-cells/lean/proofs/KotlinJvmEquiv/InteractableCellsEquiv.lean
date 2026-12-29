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
# Formal JVM Bytecode Verification of `InteractableCellsKt` & Inner Classes

Covers all 56 lifted JVM programs across 5 classes:
1. `InteractableCellsKt` (36 methods: `InteractableCells`, `drawingCellInput`, `selectingCellInput`,
   13 delegate accessors + 13 synthetic `access$*` bridges, `Surface` content lambda, `graphicsLayer`
   lambda, cell click/long-click lambdas, `DisposableEffect` lambda, and recompose lambda)
2. `InteractableCellsKt$InteractableCells$2$2$1$1` (7 methods: `MeasurePolicy` `<init>`, `measure`,
   placement lambda, and 4 intrinsic dimension defaults)
3. `InteractableCellsKt$drawingCellInput$1$1` (5 methods: `<init>`, `invoke`, `onDragStart`,
   `onDragEnd`, and `onDrag` path-intersection handler)
4. `InteractableCellsKt$selectingCellInput$2$1` (6 methods: `<init>`, `invoke`, `onDragStart`,
   `onDragEnd`, `onDragCancel`, and `onDrag`)
5. `InteractableCellsKt$selectingCellInput_s5lunzU$lambda$15$0$$inlined$onDispose$1` (2 methods)
-/

private abbrev icClsMeasurePolicy : String :=
  "com/alexvanyo/composelife/ui/cells/InteractableCellsKt$InteractableCells$2$2$1$1"
private abbrev icClsDrawHandler : String :=
  "com/alexvanyo/composelife/ui/cells/InteractableCellsKt$drawingCellInput$1$1"
private abbrev icClsSelHandler : String :=
  "com/alexvanyo/composelife/ui/cells/InteractableCellsKt$selectingCellInput$2$1"
private abbrev icClsOnDispose : String :=
  "com/alexvanyo/composelife/ui/cells/InteractableCellsKt$selectingCellInput_s5lunzU$lambda$15$0$$inlined$onDispose$1"
private abbrev icClsSessionVal : String :=
  "com/alexvanyo/composelife/sessionvalue/SessionValue"
private abbrev icClsFixedBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox"
private abbrev icClsTransientBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox"

private def icOffsetDiv (a : UInt64) (s : Float32) : UInt64 :=
  let ax := Float32.ofBits (a >>> 32).toUInt32
  let ay := Float32.ofBits a.toUInt32
  ((ax / s).toBits.toUInt64 <<< 32) ||| (ay / s).toBits.toUInt64

private def icOffsetPlus (a b : UInt64) : UInt64 :=
  let ax := Float32.ofBits (a >>> 32).toUInt32
  let ay := Float32.ofBits a.toUInt32
  let bx := Float32.ofBits (b >>> 32).toUInt32
  let by_ := Float32.ofBits b.toUInt32
  ((ax + bx).toBits.toUInt64 <<< 32) ||| (ay + by_).toBits.toUInt64

inductive IcExt where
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
  | offsetCompanion
  | ptrTypeCompanion
  | uuidCompanion
  | stringsInstance
  | localDensity
  | density (pxPerDp : Float32)
  | scopeUpdate
  | unitObj
  | coroSuspended
  | continuation (id : Nat)
  | prefsHolder
  | prefs (touchCfg stylusCfg mouseCfg : Nat) -- 0=Draw, 1=Erase, 2=Select, 3=Other
  | toolDraw
  | toolErase
  | toolSelect
  | toolOther
  | shape
  | drawAlive
  | drawDead
  | drawPendingAlive
  | drawPendingDead
  | noSelection
  | mutGolState
  | cellState
  | aliveSet (cells : List UInt64)
  | cellWindow (w h : UInt32) (topLeft : UInt64) (pts : List UInt64)
  | boxedCellWindow (w h : UInt32) (topLeft : UInt64) (pts : List UInt64)
  | setSelFn
  | modifier (tags : List String)
  | graphicsLayerScope
  | stateBox (slotId : Nat)
  | mutState (slotId : Nat)
  | pendingMap (id : Nat)
  | entrySet (entries : List (UInt64 × Bool))
  | mapEntry (coord : UInt64) (v : Bool)
  | ptrType (code : UInt32)
  | ptrSet (codes : List UInt32)
  | ptrInputScope
  | ptrChange (prevPos pos : UInt64) (ptrCode : UInt32) (histPos : List UInt64)
  | histChange (pos : UInt64)
  | listRef (id : Nat)
  | boxedOffset (off : UInt64)
  | boxedIntOffset (off : UInt64)
  | boxedFloat (f : Float32)
  | uuid (id : Nat)
  | rect (tl br : UInt64)
  | paramStr
  | dispScope
  | measureScope
  | intrinsicScope
  | measurable (id : Nat)
  | placeable (id : Nat)
  | placementScope
  | measureResult (w h : UInt32)
  | lambda (tag : String)
  | composableLambda
  deriving Repr, Inhabited

abbrev IcVal := Jvm.JvmVal IcExt

structure IcHeap where
  shouldExecute : Bool := true
  inserting : Bool := true
  nextListId : Nat := 0
  lists : List (Nat × List IcVal) := []
  stateVals : List (Nat × IcVal) := []
  pendingEntries : List (UInt64 × Bool) := []
  pendingCleared : Nat := 0
  setCellCalls : List (UInt64 × Bool) := []
  setSelCalls : Nat := 0
  surfaceCalls : Nat := 0
  interactableCellDraws : List IcExt := []
  updateScopeCalls : Nat := 0
  recomposeCalls : Nat := 0
  dispEffects : Nat := 0
  detectDragCalls : Nat := 0
  detectDragSuspends : Bool := false
  glTx : Option Float32 := none
  glTy : Option Float32 := none
  placements : List (Nat × UInt32 × UInt32) := []
  nextUuid : Nat := 1
  deriving Inhabited

abbrev IcState := Jvm.JvmState IcExt IcHeap

def initIcState (slots : List (Nat × IcVal))
    (hp : IcHeap := {}) (jh : Jvm.JvmHeap IcExt := {}) : IcState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def icReadSlot (hp : IcHeap) (slotId : Nat) : Option IcVal :=
  match hp.stateVals.find? (fun p => p.1 == slotId) with
  | some (_, v) => some v
  | none => none

private def icWriteSlot (hp : IcHeap) (slotId : Nat) (v : IcVal) : IcHeap :=
  { hp with stateVals := (slotId, v) :: hp.stateVals }

private def icReadList (hp : IcHeap) (lid : Nat) : List IcVal :=
  match hp.lists.find? (fun p => p.1 == lid) with
  | some (_, xs) => xs
  | none => []

private def icAllocList (hp : IcHeap) (xs : List IcVal) : Nat × IcHeap :=
  let lid := hp.nextListId
  (lid, { hp with nextListId := lid + 1, lists := (lid, xs) :: hp.lists })

private def icAppendList (hp : IcHeap) (lid : Nat) (v : IcVal) : IcHeap :=
  let cur := icReadList hp lid
  { hp with lists := (lid, cur ++ [v]) :: hp.lists }

private def icBeqExt : IcExt → IcExt → Bool
  | .toolDraw, .toolDraw => true
  | .toolErase, .toolErase => true
  | .toolSelect, .toolSelect => true
  | .toolOther, .toolOther => true
  | .ptrType a, .ptrType b => a == b
  | _, _ => false

private def icBeqRefExt : IcExt → IcExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .coroSuspended, .coroSuspended => some true
  | .coroSuspended, _ => some false
  | _, .coroSuspended => some false
  | _, _ => none

private def icIsSubtypeOf (subCls supCls : String) : Bool :=
  match supCls with
  | "androidx/compose/ui/layout/MeasurePolicy" => subCls == icClsMeasurePolicy
  | "androidx/compose/ui/input/pointer/PointerInputEventHandler" =>
    subCls == icClsDrawHandler || subCls == icClsSelHandler
  | "androidx/compose/runtime/DisposableEffectResult" => subCls == icClsOnDispose
  | _ => Jvm.defaultIsSubtypeOf subCls supCls

private def icCheckInstanceOf (cls : String) (e : IcExt) : Bool :=
  match cls, e with
  | "androidx/compose/runtime/Applier", .applier => true
  | "androidx/compose/ui/input/pointer/PointerType", .ptrType _ => true
  | _, _ => false

private def icCheckCast (cls : String) (v : IcVal) : Option IcVal :=
  match cls, v with
  | "androidx/compose/ui/Modifier", .ext .modCompanion => some (.ext (.modifier ["Companion"]))
  | "androidx/compose/ui/Modifier", .ext (.modifier _) => some v
  | "androidx/compose/foundation/layout/BoxScope", .ext .boxScope => some v
  | "androidx/compose/runtime/CompositionLocal", .ext .localDensity => some v
  | "androidx/compose/ui/unit/Density", .ext (.density _) => some v
  | "androidx/compose/runtime/State", .ext (.mutState _) => some v
  | "androidx/compose/runtime/State", .ext (.stateBox _) => some v
  | "androidx/compose/runtime/MutableState", .ext (.mutState _) => some v
  | "androidx/compose/runtime/snapshots/SnapshotStateMap", .ext (.pendingMap _) => some v
  | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => some v
  | "androidx/compose/ui/unit/IntOffset", .ext (.boxedIntOffset _) => some v
  | "androidx/compose/ui/input/pointer/HistoricalChange", .ext (.histChange _) => some v
  | "androidx/compose/ui/layout/Measurable", .ext (.measurable _) => some v
  | "androidx/compose/ui/layout/Placeable", .ext (.placeable _) => some v
  | "com/alexvanyo/composelife/model/CellWindow", .ext (.boxedCellWindow _ _ _ _) => some v
  | "com/alexvanyo/composelife/ui/cells/DrawState", .ext .drawAlive => some v
  | "com/alexvanyo/composelife/ui/cells/DrawState", .ext .drawDead => some v
  | "com/alexvanyo/composelife/ui/cells/DrawState", .ext .drawPendingAlive => some v
  | "com/alexvanyo/composelife/ui/cells/DrawState", .ext .drawPendingDead => some v
  | "java/lang/Number", .ext (.boxedFloat _) => some v
  | "java/lang/Iterable", .ext (.listRef _) => some v
  | "java/lang/Iterable", .ext (.ptrSet _) => some v
  | "java/lang/Iterable", .ext (.entrySet _) => some v
  | "java/util/Collection", .ext (.listRef _) => some v
  | "java/util/List", .ext (.listRef _) => some v
  | "java/util/Map", .ext (.pendingMap _) => some v
  | "java/util/Map$Entry", .ext (.mapEntry _ _) => some v
  | "kotlin/uuid/Uuid", .ext (.uuid _) => some v
  | "kotlin/jvm/functions/Function0", .ext (.lambda _) => some v
  | "kotlin/jvm/functions/Function1", .ext (.lambda _) => some v
  | "kotlin/jvm/functions/Function1", .ext .setSelFn => some v
  | "kotlin/jvm/functions/Function2", .ext (.lambda _) => some v
  | "kotlin/jvm/functions/Function2", .ext .composableLambda => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def icToolOf (k : Nat) : IcExt :=
  match k with
  | 0 => .toolDraw
  | 1 => .toolErase
  | 2 => .toolSelect
  | _ => .toolOther

private def icMkHooks
    (runInvokeStatic : IcState → String → String → String →
      Option (Option IcState ⊕ Option IcVal) := fun _ _ _ _ => none)
    (runInvokeSpecial : IcState → String → String → String →
      Option (Option IcState ⊕ Option IcVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks IcExt IcHeap where
  beqExt := icBeqExt
  beqRefExt := icBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := icIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf icCheckInstanceOf
  checkCast := icCheckCast
  resolveStatic st cls field _desc :=
    if field == "$stable" then some (.i32 0)
    else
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
      | "androidx/compose/ui/geometry/Offset" =>
        match field with | "Companion" => some (.ext .offsetCompanion) | _ => none
      | "androidx/compose/ui/input/pointer/PointerType" =>
        match field with | "Companion" => some (.ext .ptrTypeCompanion) | _ => none
      | "kotlin/uuid/Uuid" =>
        match field with | "Companion" => some (.ext .uuidCompanion) | _ => none
      | "com/alexvanyo/composelife/ui/cells/resources/Strings" =>
        match field with | "INSTANCE" => some (.ext .stringsInstance) | _ => none
      | "com/alexvanyo/composelife/preferences/ToolConfig$Draw" =>
        match field with | "INSTANCE" => some (.ext .toolDraw) | _ => none
      | "com/alexvanyo/composelife/preferences/ToolConfig$Erase" =>
        match field with | "INSTANCE" => some (.ext .toolErase) | _ => none
      | "com/alexvanyo/composelife/preferences/ToolConfig$Select" =>
        match field with | "INSTANCE" => some (.ext .toolSelect) | _ => none
      | "com/alexvanyo/composelife/ui/cells/DrawState$Alive" =>
        match field with | "INSTANCE" => some (.ext .drawAlive) | _ => none
      | "com/alexvanyo/composelife/ui/cells/DrawState$Dead" =>
        match field with | "INSTANCE" => some (.ext .drawDead) | _ => none
      | "com/alexvanyo/composelife/ui/cells/DrawState$PendingAlive" =>
        match field with | "INSTANCE" => some (.ext .drawPendingAlive) | _ => none
      | "com/alexvanyo/composelife/ui/cells/DrawState$PendingDead" =>
        match field with | "INSTANCE" => some (.ext .drawPendingDead) | _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionState$NoSelection" =>
        match field with | "INSTANCE" => some (.ext .noSelection) | _ => none
      | "kotlin/Unit" =>
        match field with | "INSTANCE" => some (.ext .unitObj) | _ => none
      | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    match cls with
    | "java/util/ArrayList" =>
      let (lid, hp') := icAllocList st.heap []
      .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef lid) :: st.stack, heap := hp' })
    | _ =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsm _name _desc :=
    match bsm with
    | "LambdaMetafactory" =>
      match st.stack with
      -- InteractableCells recompose lambda (9 args above ScopeUpdateScope)
      | .i32 _ :: .i32 _ :: _ :: .i64 _ :: _ :: .f32 _ :: _ :: _ :: _ :: .ext .scopeUpdate :: _ =>
        Jvm.stepInvokeDynamicPopN st 9 (fun _ => .ext (.lambda "l9"))
      -- selectingCellInput$2$1.invoke$lambda$0 (7 args)
      | .ext (.stateBox _) :: .ext (.mutState _) :: .ext (.mutState _) :: .ext (.stateBox _) ::
        .ext (.stateBox _) :: .ext (.mutState _) :: .ext (.mutState _) :: _ =>
        Jvm.stepInvokeDynamicPopN st 7 (fun _ => .ext (.lambda "selL0"))
      -- selectingCellInput$2$1.invoke$lambda$3 (6 args)
      | .ext (.mutState _) :: .ext (.mutState _) :: .ext (.stateBox _) :: .ext (.mutState _) ::
        .ext (.stateBox _) :: .ext (.stateBox _) :: _ =>
        Jvm.stepInvokeDynamicPopN st 6 (fun _ => .ext (.lambda "selL3"))
      -- selectingCellInput$2$1.invoke$lambda$1 (5 args)
      | .ext (.mutState _) :: .ext (.mutState _) :: .ext (.mutState _) :: .ext (.stateBox _) ::
        .ext (.mutState _) :: _ =>
        Jvm.stepInvokeDynamicPopN st 5 (fun _ => .ext (.lambda "selL1"))
      -- drawingCellInput$1$1.invoke$lambda$2 (5 args)
      | .ext (.stateBox _) :: .ext (.pendingMap _) :: .ext (.stateBox _) :: .ext (.ptrSet _) ::
        .ext (.ptrSet _) :: _ =>
        Jvm.stepInvokeDynamicPopN st 5 (fun _ => .ext (.lambda "drawL2"))
      -- InteractableCells$lambda$1 (5 args: CellWindow, PrefsHolder, Float, MutGolState, Function1)
      | .ext .setSelFn :: .ext .mutGolState :: .f32 _ :: .ext .prefsHolder :: .ext (.cellWindow _ _ _ _) :: _ =>
        Jvm.stepInvokeDynamicPopN st 5 (fun _ => .ext (.lambda "icL1"))
      -- selectingCellInput$lambda$15$0 & selectingCellInput$2$1.invoke$lambda$2 (3 args)
      | .ext (.mutState _) :: .ext (.stateBox _) :: .ext (.mutState _) :: _ =>
        Jvm.stepInvokeDynamicPopN st 3 (fun _ => .ext (.lambda "selL2"))
      -- measure$lambda$1 (3 args: List, Int, Float)
      | .f32 _ :: .i32 _ :: .ext (.listRef _) :: _ =>
        Jvm.stepInvokeDynamicPopN st 3 (fun _ => .ext (.lambda "measL1"))
      -- InteractableCells$lambda$1$12$1$0$0$0 & $1$0 (2 args: Gol/SetSelFn + J)
      | .i64 _ :: .ext .mutGolState :: _ =>
        Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.lambda "icCellClick"))
      | .i64 _ :: .ext .setSelFn :: _ =>
        Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.lambda "icCellLongClick"))
      -- drawingCellInput$1$1.invoke$lambda$1 (2 args: SnapshotStateMap, MutGolState)
      | .ext .mutGolState :: .ext (.pendingMap _) :: _ =>
        Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.lambda "drawL1"))
      -- 1-arg lambdas: graphicsLayer (J), lambda$1$11$0 (Function1), draw$lambda$0 (SnapshotStateMap)
      | .i64 _ :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda "glL0"))
      | .ext .setSelFn :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda "fwdSel"))
      | .ext (.pendingMap _) :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda "drawL0"))
      | _ => .inr none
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
      | "wrapContinuation" =>
        match st.stack with
        | cont :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := cont :: rest })
        | _ => .inr none
      | _ =>
        match cls with
        | "java/lang/Float" =>
          match method, st.stack with
          | "valueOf", .f32 f :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
          | _, _ => .inr none
        | "java/lang/Long" =>
          match method, st.stack with
          | "hashCode", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 v.toUInt32 :: rest })
          | _, _ => .inr none
        | "kotlin/math/MathKt" =>
          match method, st.stack with
          | "roundToInt", .f32 f :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 f.toInt32.toUInt32 :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/unit/Dp" =>
          match method, st.stack with
          | "constructor-impl", .f32 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .f32 v :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/unit/ConstraintsKt" =>
          match method, st.stack with
          | "Constraints$default", _ :: _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/geometry/Offset" =>
          match method, st.stack with
          | "constructor-impl", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
          | "box-impl", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset v) :: rest })
          | "div-tuRUvjQ", .f32 s :: .i64 a :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 (icOffsetDiv a s) :: rest })
          | "plus-MK-Hz9U", .i64 b :: .i64 a :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 (icOffsetPlus a b) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/geometry/RectKt" =>
          match method, st.stack with
          | "Rect-0a9Yr6o", .i64 br :: .i64 tl :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.rect tl br) :: rest })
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
            .inl (some { st with pc := st.pc + 1, stack := .i64 (a + b) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/unit/IntOffsetKt" =>
          match method, st.stack with
          | "round-k-4lQ0M", .i64 off :: rest =>
            let x := Float32.ofBits (off >>> 32).toUInt32 |>.toInt32.toUInt32
            let y := Float32.ofBits off.toUInt32 |>.toInt32.toUInt32
            let packed := (x.toUInt64 <<< 32) ||| y.toUInt64
            .inl (some { st with pc := st.pc + 1, stack := .i64 packed :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/model/CellWindow" =>
          match method, st.stack with
          | "box-impl", .ext (.cellWindow w h tl pts) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedCellWindow w h tl pts) :: rest })
          | "getWidth-impl", .ext (.cellWindow w _ _ _) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
          | "getHeight-impl", .ext (.cellWindow _ h _ _) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
          | "getTopLeft-nOcc-ac", .ext (.cellWindow _ _ tl _) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 tl :: rest })
          | "containedPoints-impl", .ext (.cellWindow _ _ _ pts) :: rest =>
            let (lid, hp') := icAllocList st.heap (pts.map fun c => .ext (.boxedIntOffset c))
            .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef lid) :: rest, heap := hp' })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/model/GameOfLifeStateKt" =>
          match method, st.stack with
          | "setCellState-70tqf50", .i32 alive :: .i64 coord :: .ext .mutGolState :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with setCellCalls := (coord, alive != 0) :: st.heap.setCellCalls } })
          | "setCellState-70tqf50", .bool alive :: .i64 coord :: .ext .mutGolState :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with setCellCalls := (coord, alive) :: st.heap.setCellCalls } })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/geometry/LineSegmentPathKt" =>
          match method, st.stack with
          | "cellIntersections", .heapRef _ :: rest =>
            let (lid, hp') := icAllocList st.heap [.ext (.boxedIntOffset 0x0000000100000002)]
            .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef lid) :: rest, heap := hp' })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesKt" =>
          match method, st.stack with
          | "getCurrentShape", _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .shape :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/resources/Strings_nonAndroidKt" =>
          match method, st.stack with
          | "InteractableCellContentDescription", _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .paramStr :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" =>
          match method, st.stack with
          | "parameterizedStringResource", _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .str "cell" :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/InteractableCellKt" =>
          match method, st.stack with
          | "InteractableCell", _ :: _ :: _ :: _ :: _ :: _ :: _ :: .ext ds :: _ :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with interactableCellDraws := ds :: st.heap.interactableCellDraws } })
          | _, _ => .inr none
        | "androidx/compose/ui/input/pointer/PointerType" =>
          match method, st.stack with
          | "box-impl", .i32 c :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.ptrType c) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/input/pointer/SuspendingPointerInputFilterKt" =>
          match method, st.stack with
          | "pointerInput", _ :: _ :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["pointerInput"])) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/graphics/GraphicsLayerModifierKt" =>
          match method, st.stack with
          | "graphicsLayer", _ :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["graphicsLayer"])) :: rest })
          | _, _ => .inr none
        | "androidx/compose/foundation/layout/SizeKt" =>
          match method, st.stack with
          | "requiredSize-VpY3zN4", _ :: _ :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["requiredSize"])) :: rest })
          | "size-3ABfNKs", _ :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["size"])) :: rest })
          | "fillMaxSize$default", _ :: _ :: _ :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["fillMaxSize"])) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/platform/TestTagKt" =>
          match method, st.stack with
          | "testTag", .str tag :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["testTag:" ++ tag])) :: rest })
          | _, _ => .inr none
        | "androidx/compose/material3/SurfaceKt" =>
          match method, st.stack with
          | "Surface-T9BRK9s", _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with surfaceCalls := st.heap.surfaceCalls + 1 } })
          | _, _ => .inr none
        | "androidx/compose/runtime/internal/ComposableLambdaKt" =>
          match method, st.stack with
          | "rememberComposableLambda", _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .composableLambda :: rest })
          | _, _ => .inr none
        | "androidx/compose/foundation/layout/BoxKt" =>
          match method, st.stack with
          | "maybeCachedBoxMeasurePolicy", _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .measurePolicy :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/platform/CompositionLocalsKt" =>
          match method with
          | "getLocalDensity" =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .localDensity :: st.stack })
          | _ => .inr none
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
        | "androidx/compose/runtime/SnapshotStateKt" =>
          match method, st.stack with
          | "mutableStateMapOf", rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.pendingMap 0) :: rest })
          | "mutableStateOf$default", _ :: _ :: _ :: initVal :: rest =>
            let sid := match initVal with
              | .boxedBool _ => 0
              | .ext (.boxedOffset _) => 1
              | .ext (.uuid _) => 3
              | _ => 2
            .inl (some { st with
              pc := st.pc + 1, stack := .ext (.mutState sid) :: rest,
              heap := icWriteSlot st.heap sid initVal })
          | "rememberUpdatedState", _ :: _ :: v :: rest =>
            let sid := match v with
              | .ext (.boxedFloat _) => 4
              | .ext (.boxedCellWindow _ _ _ _) => 5
              | _ => 6
            .inl (some { st with
              pc := st.pc + 1, stack := .ext (.stateBox sid) :: rest,
              heap := icWriteSlot st.heap sid v })
          | _, _ => .inr none
        | "androidx/compose/runtime/EffectsKt" =>
          match method, st.stack with
          | "DisposableEffect", _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with dispEffects := st.heap.dispEffects + 1 } })
          | _, _ => .inr none
        | "androidx/compose/ui/layout/MeasureScope" =>
          match method, st.stack with
          | "layout$default", _ :: _ :: _ :: _ :: .i32 h :: .i32 w :: .ext .measureScope :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.measureResult w h) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/layout/Placeable$PlacementScope" =>
          match method, st.stack with
          | "place$default", _ :: _ :: _ :: .i32 y :: .i32 x :: .ext (.placeable pid) :: .ext .placementScope :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with placements := (pid, x, y) :: st.heap.placements } })
          | _, _ => .inr none
        | "kotlin/collections/SetsKt" =>
          match method, st.stack with
          | "setOfNotNull", .heapRef _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.ptrSet [1]) :: rest })
          | "setOf", .heapRef _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.ptrSet [1, 2, 3]) :: rest })
          | "minus", .ext (.ptrSet b) :: .ext (.ptrSet a) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.ptrSet (a.filter fun c => !b.contains c)) :: rest })
          | _, _ => .inr none
        | "kotlin/collections/CollectionsKt" =>
          match method, st.stack with
          | "collectionSizeOrDefault", .i32 d :: .ext (.listRef lid) :: rest =>
            let sz := (icReadList st.heap lid).length
            .inl (some { st with pc := st.pc + 1, stack := .i32 (if sz == 0 then d else UInt32.ofNat sz) :: rest })
          | "listOf", v :: rest =>
            let (lid, hp') := icAllocList st.heap [v]
            .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef lid) :: rest, heap := hp' })
          | "plus", .ext (.listRef b) :: .ext (.listRef a) :: rest =>
            let (lid, hp') := icAllocList st.heap (icReadList st.heap a ++ icReadList st.heap b)
            .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef lid) :: rest, heap := hp' })
          | "first", .ext (.listRef lid) :: rest =>
            match icReadList st.heap lid with
            | x :: _ => .inl (some { st with pc := st.pc + 1, stack := x :: rest })
            | [] => .inr none
          | "throwIndexOverflow", rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt" =>
          match method, st.stack with
          | "detectDragGestures", _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
            let res := if st.heap.detectDragSuspends then .ext .coroSuspended else .ext .unitObj
            .inl (some { st with
              pc := st.pc + 1, stack := res :: rest,
              heap := { st.heap with detectDragCalls := st.heap.detectDragCalls + 1 } })
          | "detectDragGestures$default", _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
            let res := if st.heap.detectDragSuspends then .ext .coroSuspended else .ext .unitObj
            .inl (some { st with
              pc := st.pc + 1, stack := res :: rest,
              heap := { st.heap with detectDragCalls := st.heap.detectDragCalls + 1 } })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt" =>
          match method, st.stack with
          | "InteractableCells-hqcRQO0", _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 } })
          | "drawingCellInput-OaiyUcw", _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["drawingCellInput"])) :: rest })
          | "selectingCellInput-s5lunzU", _ :: _ :: _ :: _ :: _ :: _ :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["selectingCellInput"])) :: rest })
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
      | "java/util/ArrayList" =>
        match method, st.stack with
        | "<init>", .ext (.listRef _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "<init>", .i32 _ :: .ext (.listRef _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/geometry/LineSegmentPath" =>
        match method, st.stack with
        | "<init>", pts :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "points" pts
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
        match method, st.stack with
        | "<init>", valObj :: valId :: sessId :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "sessionId" sessId
          let h2 := h1.writeField addr "valueId" valId
          let h3 := h2.writeField addr "value" valObj
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox" =>
        match method, st.stack with
        | "<init>", _marker :: prev :: .i32 h :: .i32 w :: .i64 tl :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "topLeft" (.i64 tl)
          let h2 := h1.writeField addr "width" (.i32 w)
          let h3 := h2.writeField addr "height" (.i32 h)
          let h4 := h3.writeField addr "prev" prev
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h4 })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox" =>
        match method, st.stack with
        | "<init>", r :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "rect" r
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
        | _, _ => .inr none
      | "java/util/concurrent/CancellationException" =>
        match method, st.stack with
        | "<init>", .str msg :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "message" (.str msg)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
        | _, _ => .inr none
      | "androidx/compose/ui/layout/MeasurePolicy" =>
        match method, st.stack with
        | "minIntrinsicWidth", .i32 h :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (h + 1) :: rest })
        | "minIntrinsicHeight", .i32 w :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (w + 2) :: rest })
        | "maxIntrinsicWidth", .i32 h :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (h + 3) :: rest })
        | "maxIntrinsicHeight", .i32 w :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (w + 4) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt$InteractableCells$2$2$1$1" =>
        match method, st.stack with
        | "<init>", _ :: _ :: _ :: .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt$drawingCellInput$1$1" =>
        match method, st.stack with
        | "<init>", _ :: _ :: _ :: _ :: _ :: _ :: .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt$selectingCellInput$2$1" =>
        match method, st.stack with
        | "<init>", _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual st cls method _desc :=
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
    | "androidx/compose/ui/geometry/Offset$Companion" =>
      match method, st.stack with
      | "getZero-F1C5BW0", .ext .offsetCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/geometry/Offset" =>
      match method, st.stack with
      | "unbox-impl", .ext (.boxedOffset off) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 off :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/unit/IntOffset" =>
      match method, st.stack with
      | "unbox-impl", .ext (.boxedIntOffset off) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 off :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/model/CellWindow" =>
      match method, st.stack with
      | "unbox-impl", .ext (.boxedCellWindow w h tl pts) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.cellWindow w h tl pts) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/input/pointer/PointerType" =>
      match method, st.stack with
      | "unbox-impl", .ext (.ptrType c) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 c :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/input/pointer/PointerType$Companion" =>
      match method, st.stack with
      | "getTouch-T8wyACA", .ext .ptrTypeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
      | "getMouse-T8wyACA", .ext .ptrTypeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 2 :: rest })
      | "getStylus-T8wyACA", .ext .ptrTypeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 3 :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/input/pointer/PointerInputChange" =>
      match method, st.stack with
      | "getPreviousPosition-F1C5BW0", .ext (.ptrChange prev _ _ _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 prev :: rest })
      | "getPosition-F1C5BW0", .ext (.ptrChange _ pos _ _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 pos :: rest })
      | "getType-T8wyACA", .ext (.ptrChange _ _ code _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 code :: rest })
      | "getHistorical", .ext (.ptrChange _ _ _ hs) :: rest =>
        let (lid, hp') := icAllocList st.heap (hs.map fun p => .ext (.histChange p))
        .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef lid) :: rest, heap := hp' })
      | _, _ => .inr none
    | "androidx/compose/ui/input/pointer/HistoricalChange" =>
      match method, st.stack with
      | "getPosition-F1C5BW0", .ext (.histChange pos) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 pos :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/snapshots/SnapshotStateMap" =>
      match method, st.stack with
      | "clear", .ext (.pendingMap _) :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := rest,
          heap := { st.heap with pendingEntries := [], pendingCleared := st.heap.pendingCleared + 1 } })
      | "size", .ext (.pendingMap _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat st.heap.pendingEntries.length) :: rest })
      | "keySet", .ext (.pendingMap _) :: rest =>
        let (lid, hp') := icAllocList st.heap (st.heap.pendingEntries.map fun p => .ext (.boxedIntOffset p.1))
        .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef lid) :: rest, heap := hp' })
      | "get", .ext (.boxedIntOffset coord) :: .ext (.pendingMap _) :: rest =>
        let v := match st.heap.pendingEntries.find? (fun p => p.1 == coord) with
          | some (_, b) => .boxedBool b
          | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/model/CellState" =>
      match method, st.stack with
      | "getAliveCells", .ext .cellState :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.aliveSet [0x0000000000000000]) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" =>
      match method, st.stack with
      | "getTouchToolConfig", .ext (.prefs t _ _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (icToolOf t) :: rest })
      | "getStylusToolConfig", .ext (.prefs _ s _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (icToolOf s) :: rest })
      | "getMouseToolConfig", .ext (.prefs _ _ m) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (icToolOf m) :: rest })
      | _, _ => .inr none
    | "java/lang/Number" =>
      match method, st.stack with
      | "floatValue", .ext (.boxedFloat f) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
      | _, _ => .inr none
    | "kotlin/uuid/Uuid$Companion" =>
      match method, st.stack with
      | "random", .ext .uuidCompanion :: rest =>
        let uid := st.heap.nextUuid
        .inl (some { st with
          pc := st.pc + 1, stack := .ext (.uuid uid) :: rest,
          heap := { st.heap with nextUuid := uid + 1 } })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, st.stack with
      | "startRestartGroup", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest })
      | "startReplaceGroup", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endReplaceGroup", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "startMovableGroup", _ :: _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endMovableGroup", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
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
      | "consume", .ext .localDensity :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.density 2.0) :: rest })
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
    | "androidx/compose/ui/graphics/GraphicsLayerScope" =>
      match method, st.stack with
      | "setTranslationX", .f32 x :: .ext .graphicsLayerScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with glTx := some x } })
      | "setTranslationY", .f32 y :: .ext .graphicsLayerScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with glTy := some y } })
      | _, _ => .inr none
    | "androidx/compose/ui/unit/Density" =>
      match method, st.stack with
      | "toPx-0680j_4", .f32 dp :: .ext (.density d) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (dp * d) :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/State" =>
      match method, st.stack with
      | "getValue", .ext (.stateBox sid) :: rest =>
        match icReadSlot st.heap sid with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "getValue", .ext (.mutState sid) :: rest =>
        match icReadSlot st.heap sid with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _, _ => .inr none
    | "androidx/compose/runtime/MutableState" =>
      match method, st.stack with
      | "setValue", v :: .ext (.mutState sid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := icWriteSlot st.heap sid v })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder" =>
      match method, st.stack with
      | "getPreferences", .ext .prefsHolder :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.prefs 0 1 2) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/model/MutableGameOfLifeState" =>
      match method, st.stack with
      | "getCellState", .ext .mutGolState :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .cellState :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/layout/Measurable" =>
      match method, st.stack with
      | "measure-BRTryo0", .i64 _ :: .ext (.measurable mid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.placeable mid) :: rest })
      | _, _ => .inr none
    | "java/lang/Iterable" =>
      match method, st.stack with
      | "iterator", .ext (.listRef lid) :: rest =>
        let (addr, h1) := st.jvmHeap.allocFast (.instance "ListIter" [("lid", .i32 (UInt32.ofNat lid)), ("idx", .i32 0)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h1 })
      | _, _ => .inr none
    | "java/util/Set" =>
      match method, st.stack with
      | "contains", .ext (.boxedIntOffset c) :: .ext (.aliveSet cells) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if cells.contains c then 1 else 0) :: rest })
      | "contains", .ext (.ptrType c) :: .ext (.ptrSet codes) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if codes.contains c then 1 else 0) :: rest })
      | "iterator", .ext (.entrySet es) :: rest =>
        let (lid, hp') := icAllocList st.heap (es.map fun p => .ext (.mapEntry p.1 p.2))
        let (addr, h1) := st.jvmHeap.allocFast (.instance "ListIter" [("lid", .i32 (UInt32.ofNat lid)), ("idx", .i32 0)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, heap := hp', jvmHeap := h1 })
      | _, _ => .inr none
    | "java/util/Collection" =>
      match method, st.stack with
      | "add", v :: .ext (.listRef lid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := icAppendList st.heap lid v })
      | _, _ => .inr none
    | "java/util/Iterator" =>
      match method, st.stack with
      | "hasNext", .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "lid", st.jvmHeap.readField? (.heapRef addr) "idx" with
        | some (.i32 lid), some (.i32 idx) =>
          let xs := icReadList st.heap lid.toNat
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if idx.toNat < xs.length then 1 else 0) :: rest })
        | _, _ => .inr none
      | "next", .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "lid", st.jvmHeap.readField? (.heapRef addr) "idx" with
        | some (.i32 lid), some (.i32 idx) =>
          match (icReadList st.heap lid.toNat)[idx.toNat]? with
          | some v =>
            let h1 := st.jvmHeap.writeField addr "idx" (.i32 (idx + 1))
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := h1 })
          | none => .inr none
        | _, _ => .inr none
      | _, _ => .inr none
    | "java/util/Map" =>
      match method, st.stack with
      | "entrySet", .ext (.pendingMap _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.entrySet st.heap.pendingEntries) :: rest })
      | "put", .boxedBool b :: .ext (.boxedIntOffset c) :: .ext (.pendingMap _) :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := .null :: rest,
          heap := { st.heap with pendingEntries := (c, b) :: st.heap.pendingEntries } })
      | _, _ => .inr none
    | "java/util/Map$Entry" =>
      match method, st.stack with
      | "getKey", .ext (.mapEntry c _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset c) :: rest })
      | "getValue", .ext (.mapEntry _ b) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedBool b :: rest })
      | _, _ => .inr none
    | "kotlin/jvm/functions/Function1" =>
      match method, st.stack with
      | "invoke", _ :: .ext .setSelFn :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := .ext .unitObj :: rest,
          heap := { st.heap with setSelCalls := st.heap.setSelCalls + 1 } })
      | _, _ => .inr none
    | _ => .inr none

private def icBaseHooks : Jvm.JvmHooks IcExt IcHeap := icMkHooks

private def icL1Hooks : Jvm.JvmHooks IcExt IcHeap :=
  icMkHooks
    (runInvokeStatic := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "drawingCellInput_OaiyUcw$lambda$0", s :: rest =>
        match Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_drawingCellInput_OaiyUcw_lambda_0_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "drawingCellInput_OaiyUcw$lambda$1", s :: rest =>
        match Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_drawingCellInput_OaiyUcw_lambda_1_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "selectingCellInput_s5lunzU$lambda$1", s :: rest =>
        match Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_1_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "selectingCellInput_s5lunzU$lambda$2", b :: s :: rest =>
        match Jvm.runJvmRes icBaseHooks 25 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_2_prog
            (initIcState [(0, s), (1, b)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "selectingCellInput_s5lunzU$lambda$4", s :: rest =>
        match Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_4_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "selectingCellInput_s5lunzU$lambda$5", o :: s :: rest =>
        match Jvm.runJvmRes icBaseHooks 25 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_5_prog
            (initIcState [(0, s), (1, o)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "selectingCellInput_s5lunzU$lambda$7", s :: rest =>
        match Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_7_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "selectingCellInput_s5lunzU$lambda$8", o :: s :: rest =>
        match Jvm.runJvmRes icBaseHooks 25 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_8_prog
            (initIcState [(0, s), (1, o)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "selectingCellInput_s5lunzU$lambda$9", s :: rest =>
        match Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_9_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "selectingCellInput_s5lunzU$lambda$10", s :: rest =>
        match Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_10_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "selectingCellInput_s5lunzU$lambda$11", s :: rest =>
        match Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_11_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "selectingCellInput_s5lunzU$lambda$13", s :: rest =>
        match Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_13_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "selectingCellInput_s5lunzU$lambda$14", u :: s :: rest =>
        match Jvm.runJvmRes icBaseHooks 25 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_14_prog
            (initIcState [(0, s), (1, u)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)
    (runInvokeSpecial := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt$selectingCellInput_s5lunzU$lambda$15$0$$inlined$onDispose$1",
        "<init>", s3 :: s2 :: s1 :: self :: rest =>
        match Jvm.runJvmRes icBaseHooks 20
            InteractableCellsKt_selectingCellInput_s5lunzU_lambda_15_0__inlined_onDispose_1_init_prog
            (initIcState [(0, self), (1, s1), (2, s2), (3, s3)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

private def icL2Hooks : Jvm.JvmHooks IcExt IcHeap :=
  icMkHooks
    (runInvokeStatic := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "access$drawingCellInput_OaiyUcw$lambda$0", s :: rest =>
        match Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_drawingCellInput_OaiyUcw_lambda_0_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "access$drawingCellInput_OaiyUcw$lambda$1", s :: rest =>
        match Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_drawingCellInput_OaiyUcw_lambda_1_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "access$selectingCellInput_s5lunzU$lambda$1", s :: rest =>
        match Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_1_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "access$selectingCellInput_s5lunzU$lambda$2", b :: s :: rest =>
        match Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_2_prog
            (initIcState [(0, s), (1, b)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "access$selectingCellInput_s5lunzU$lambda$4", s :: rest =>
        match Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_4_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "access$selectingCellInput_s5lunzU$lambda$5", o :: s :: rest =>
        match Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_5_prog
            (initIcState [(0, s), (1, o)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "access$selectingCellInput_s5lunzU$lambda$7", s :: rest =>
        match Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_7_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "access$selectingCellInput_s5lunzU$lambda$8", o :: s :: rest =>
        match Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_8_prog
            (initIcState [(0, s), (1, o)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "access$selectingCellInput_s5lunzU$lambda$9", s :: rest =>
        match Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_9_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "access$selectingCellInput_s5lunzU$lambda$10", s :: rest =>
        match Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_10_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "access$selectingCellInput_s5lunzU$lambda$11", s :: rest =>
        match Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_11_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "access$selectingCellInput_s5lunzU$lambda$13", s :: rest =>
        match Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_13_prog
            (initIcState [(0, s)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt", "access$selectingCellInput_s5lunzU$lambda$14", u :: s :: rest =>
        match Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_14_prog
            (initIcState [(0, s), (1, u)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

/-- Formal JVM bytecode equivalence for `InteractableCellsKt.InteractableCells`, its `Surface`
    content lambda, `drawingCellInput`, `selectingCellInput`, and recompose/UI lambdas. -/
theorem interactableCells_composables_equiv :
    let cw := IcExt.cellWindow 2 1 0 [0x0000000000000000, 0x0000000100000000]
    let icArgs : List (Nat × IcVal) :=
      [(0, .ext .prefsHolder), (1, .ext .mutGolState), (2, .ext .setSelFn),
       (3, .f32 16.0), (4, .ext cw), (5, .i64 0), (7, .null),
       (8, .ext .composer), (9, .i32 0), (10, .i32 32)]
    -- InteractableCells composable (execute + skip) & recompose lambda
    (∃ s, Jvm.runJvmRes icBaseHooks 360 InteractableCellsKt_InteractableCells_prog
      (initIcState icArgs { shouldExecute := true } {}) = some (.unit, s) ∧
      s.heap.surfaceCalls = 1 ∧ s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 180 InteractableCellsKt_InteractableCells_prog
      (initIcState icArgs { shouldExecute := false } {}) = some (.unit, s) ∧
      s.heap.surfaceCalls = 0 ∧ s.heap.updateScopeCalls = 1) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 30 InteractableCellsKt_InteractableCells_hqcRQO0_lambda_2_prog
      (initIcState [(0, .ext .prefsHolder), (1, .ext .mutGolState), (2, .ext .setSelFn),
                    (3, .f32 16.0), (4, .ext cw), (5, .i64 0), (7, .ext (.modifier [])),
                    (8, .i32 0), (9, .i32 0), (10, .ext .composer)] {} {}) =
      some (.ext .unitObj, s) ∧ s.heap.recomposeCalls = 1) ∧
    -- Surface content lambda_1 (2 cells: (0,0) Alive + (1,0) Dead -> 2 InteractableCell calls) & skip
    (∃ s, Jvm.runJvmRes icBaseHooks 1500 InteractableCellsKt_InteractableCells_hqcRQO0_lambda_1_prog
      (initIcState [(0, .ext cw), (1, .ext .prefsHolder), (2, .f32 16.0),
                    (3, .ext .mutGolState), (4, .ext .setSelFn), (5, .ext .composer), (6, .i32 0)]
        { shouldExecute := true, inserting := true } {}) = some (.ext .unitObj, s) ∧
      s.heap.interactableCellDraws = [.drawDead, .drawAlive]) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 60 InteractableCellsKt_InteractableCells_hqcRQO0_lambda_1_prog
      (initIcState [(0, .ext cw), (1, .ext .prefsHolder), (2, .f32 16.0),
                    (3, .ext .mutGolState), (4, .ext .setSelFn), (5, .ext .composer), (6, .i32 0)]
        { shouldExecute := false } {}) = some (.ext .unitObj, s) ∧
      s.heap.interactableCellDraws = []) ∧
    -- drawingCellInput & selectingCellInput modifier composables
    (∃ s, Jvm.runJvmRes icBaseHooks 260 InteractableCellsKt_drawingCellInput_prog
      (initIcState [(0, .ext (.modifier ["base"])), (1, .ext (.ptrSet [1])), (2, .ext (.ptrSet [2])),
                    (3, .ext .mutGolState), (4, .ext (.pendingMap 0)), (5, .f32 16.0),
                    (6, .ext cw), (7, .ext .composer), (8, .i32 0)] {} {}) =
      some (.ext (.modifier ["base", "pointerInput"]), s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 440 InteractableCellsKt_selectingCellInput_prog
      (initIcState [(0, .ext (.modifier ["base"])), (1, .ext (.ptrSet [3])), (2, .ext .setSelFn),
                    (3, .f32 16.0), (4, .ext cw), (5, .ext .composer), (6, .i32 0)] {} {}) =
      some (.ext (.modifier ["base", "pointerInput"]), s) ∧ s.heap.dispEffects = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Formal JVM bytecode equivalence for `InteractableCellsKt` UI lambdas, `MeasurePolicy` (`$2$2$1$1`),
    and `DisposableEffect` onDispose inner class. -/
theorem interactableCells_ui_lambdas_and_measure_equiv (off cellCoord : UInt64) (w h : UInt32) (px : Float32) :
    let jhMpBlank : Jvm.JvmHeap IcExt := { objects := #[.instance icClsMeasurePolicy []] }
    let jhMpInit : Jvm.JvmHeap IcExt :=
      { objects := #[.instance icClsMeasurePolicy
          [("$numColumns", .i32 2), ("$scaledCellPixelSize", .f32 px), ("$numRows", .i32 3)]] }
    let hpLists : IcHeap :=
      { nextListId := 2,
        lists := [(0, [.ext (.measurable 0), .ext (.measurable 1)]),
                  (1, [.ext (.placeable 0), .ext (.placeable 1), .ext (.placeable 2)])] }
    let jhDisp : Jvm.JvmHeap IcExt :=
      { objects := #[.instance icClsOnDispose
          [("$isSelecting$delegate$inlined", .ext (.mutState 0)),
           ("$currentSetSelectionSessionState$delegate$inlined", .ext (.stateBox 6)),
           ("$editingSessionId$delegate$inlined", .ext (.mutState 3))]] }
    let hpSelOn : IcHeap :=
      { stateVals := [(0, .boxedBool true), (3, .ext (.uuid 9)), (6, .ext .setSelFn)] }
    let hpSelOff : IcHeap :=
      { stateVals := [(0, .boxedBool false), (3, .ext (.uuid 9)), (6, .ext .setSelFn)] }
    -- graphicsLayer lambda_0_0 sets translationX = -x, translationY = -y
    (∃ s, Jvm.runJvmRes icBaseHooks 70 InteractableCellsKt_InteractableCells_hqcRQO0_lambda_0_0_prog
      (initIcState [(0, .i64 off), (2, .ext .graphicsLayerScope)] {} {}) = some (.ext .unitObj, s) ∧
      s.heap.glTx = some (-(Float32.ofBits (UInt64.ofBitVec (off.toBitVec.sshiftRight 32)).toUInt32)) ∧
      s.heap.glTy = some (-(Float32.ofBits (off &&& 4294967295).toUInt32))) ∧
    -- Forward selection setter, cell click, and cell long-click lambdas
    (∃ s, Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_InteractableCells_hqcRQO0_lambda_1_11_0_prog
      (initIcState [(0, .ext .setSelFn), (1, .ext .noSelection)] {} {}) =
      some (.ext .unitObj, s) ∧ s.heap.setSelCalls = 1) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 15 InteractableCellsKt_InteractableCells_hqcRQO0_lambda_1_12_1_0_0_0_prog
      (initIcState [(0, .ext .mutGolState), (1, .i64 cellCoord), (3, .i32 1)] {} {}) =
      some (.ext .unitObj, s) ∧ s.heap.setCellCalls = [(cellCoord, true)]) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 35 InteractableCellsKt_InteractableCells_hqcRQO0_lambda_1_12_1_0_1_0_prog
      (initIcState [(0, .ext .setSelFn), (1, .i64 cellCoord)] {} {}) =
      some (.ext .unitObj, s) ∧ s.heap.setSelCalls = 1 ∧
      s.jvmHeap.readField? (.heapRef 1) "topLeft" = some (.i64 cellCoord) ∧
      s.jvmHeap.readField? (.heapRef 1) "width" = some (.i32 1) ∧
      s.jvmHeap.readField? (.heapRef 1) "height" = some (.i32 1)) ∧
    -- $InteractableCells$2$2$1$1 MeasurePolicy: <init>, measure, placement lambda, 4 intrinsics
    (∃ s, Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_InteractableCells_2_2_1_1_init_prog
      (initIcState [(0, .heapRef 0), (1, .i32 2), (2, .f32 10.0), (3, .i32 3)] {} jhMpBlank) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 140 InteractableCellsKt_InteractableCells_2_2_1_1_measure_prog
      (initIcState [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.listRef 0)), (3, .i64 0)]
        hpLists jhMpInit) =
      some (.ext (.measureResult
        ((Jvm.i32ToFloat32 2 * px).toInt32.toUInt32)
        ((Jvm.i32ToFloat32 3 * px).toInt32.toUInt32)), s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 200 InteractableCellsKt_InteractableCells_2_2_1_1_measure_3p2s80s_lambda_1_prog
      (initIcState [(0, .ext (.listRef 1)), (1, .i32 2), (2, .f32 px), (3, .ext .placementScope)]
        hpLists {}) = some (.ext .unitObj, s) ∧
      s.heap.placements =
        [(2, (Jvm.i32ToFloat32 0 * px).toInt32.toUInt32, (Jvm.i32ToFloat32 1 * px).toInt32.toUInt32),
         (1, (Jvm.i32ToFloat32 1 * px).toInt32.toUInt32, (Jvm.i32ToFloat32 0 * px).toInt32.toUInt32),
         (0, (Jvm.i32ToFloat32 0 * px).toInt32.toUInt32, (Jvm.i32ToFloat32 0 * px).toInt32.toUInt32)]) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 15 InteractableCellsKt_InteractableCells_2_2_1_1_minIntrinsicWidth_prog
      (initIcState [(0, .heapRef 0), (1, .ext .intrinsicScope), (2, .ext (.listRef 0)), (3, .i32 h)] {} jhMpInit) =
      some (.i32 (h + 1), s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 15 InteractableCellsKt_InteractableCells_2_2_1_1_minIntrinsicHeight_prog
      (initIcState [(0, .heapRef 0), (1, .ext .intrinsicScope), (2, .ext (.listRef 0)), (3, .i32 w)] {} jhMpInit) =
      some (.i32 (w + 2), s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 15 InteractableCellsKt_InteractableCells_2_2_1_1_maxIntrinsicWidth_prog
      (initIcState [(0, .heapRef 0), (1, .ext .intrinsicScope), (2, .ext (.listRef 0)), (3, .i32 h)] {} jhMpInit) =
      some (.i32 (h + 3), s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 15 InteractableCellsKt_InteractableCells_2_2_1_1_maxIntrinsicHeight_prog
      (initIcState [(0, .heapRef 0), (1, .ext .intrinsicScope), (2, .ext (.listRef 0)), (3, .i32 w)] {} jhMpInit) =
      some (.i32 (w + 4), s)) ∧
    -- selectingCellInput DisposableEffect lambda_15_0 & onDispose(isSelecting = true / false)
    (∃ s, Jvm.runJvmRes icL1Hooks 30 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_15_0_prog
      (initIcState [(0, .ext (.mutState 0)), (1, .ext (.stateBox 6)), (2, .ext (.mutState 3)),
                    (3, .ext .dispScope)] {} {}) = some (.heapRef 0, s)) ∧
    (∃ s, Jvm.runJvmRes icL2Hooks 40
      InteractableCellsKt_selectingCellInput_s5lunzU_lambda_15_0__inlined_onDispose_1_dispose_prog
      (initIcState [(0, .heapRef 0)] hpSelOn jhDisp) = some (.unit, s) ∧ s.heap.setSelCalls = 1) ∧
    (∃ s, Jvm.runJvmRes icL2Hooks 40
      InteractableCellsKt_selectingCellInput_s5lunzU_lambda_15_0__inlined_onDispose_1_dispose_prog
      (initIcState [(0, .heapRef 0)] hpSelOff jhDisp) = some (.unit, s) ∧ s.heap.setSelCalls = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Formal JVM bytecode equivalence for `$drawingCellInput$1$1` and `$selectingCellInput$2$1`
    pointer-input handlers, drag lambdas, and all 13 delegate accessors + bridges. -/
theorem interactableCells_pointer_input_handlers_equiv :
    let cw := IcExt.boxedCellWindow 4 4 0 []
    let jhDrawBlank : Jvm.JvmHeap IcExt := { objects := #[.instance icClsDrawHandler []] }
    let jhDrawInit : Jvm.JvmHeap IcExt :=
      { objects := #[.instance icClsDrawHandler
          [("$drawingPointerTypes", .ext (.ptrSet [1])),
           ("$erasingPointerTypes", .ext (.ptrSet [2])),
           ("$pendingCellChanges", .ext (.pendingMap 0)),
           ("$gameOfLifeState", .ext .mutGolState),
           ("$currentScaledCellPixelSize$delegate", .ext (.stateBox 4)),
           ("$currentCellWindow$delegate", .ext (.stateBox 5))]] }
    let jhSelBlank : Jvm.JvmHeap IcExt := { objects := #[.instance icClsSelHandler []] }
    let jhSelInit : Jvm.JvmHeap IcExt :=
      { objects := #[.instance icClsSelHandler
          [("$selectingPointerTypes", .ext (.ptrSet [3])),
           ("$isSelecting$delegate", .ext (.mutState 0)),
           ("$editingSessionId$delegate", .ext (.mutState 3)),
           ("$currentScaledCellPixelSize$delegate", .ext (.stateBox 4)),
           ("$currentCellWindow$delegate", .ext (.stateBox 5)),
           ("$start$delegate", .ext (.mutState 1)),
           ("$end$delegate", .ext (.mutState 2)),
           ("$currentSetSelectionSessionState$delegate", .ext (.stateBox 6))]] }
    let hpBase : IcHeap :=
      { stateVals := [(0, .boxedBool false), (1, .ext (.boxedOffset 0)), (2, .ext (.boxedOffset 0)),
                      (3, .ext (.uuid 1)), (4, .ext (.boxedFloat 10.0)), (5, .ext cw), (6, .ext .setSelFn)] }
    -- $drawingCellInput$1$1: <init>, invoke (completing & suspending), onDragStart, onDragEnd (1-cell toggle & multi-cell), onDrag (draw / erase / invalid CancellationException)
    (∃ s, Jvm.runJvmRes icBaseHooks 30 InteractableCellsKt_drawingCellInput_1_1_init_prog
      (initIcState [(0, .heapRef 0), (1, .ext (.ptrSet [1])), (2, .ext (.ptrSet [2])),
                    (3, .ext (.pendingMap 0)), (4, .ext .mutGolState), (5, .ext (.stateBox 4)),
                    (6, .ext (.stateBox 5))] {} jhDrawBlank) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 120 InteractableCellsKt_drawingCellInput_1_1_invoke_prog
      (initIcState [(0, .heapRef 0), (1, .ext .ptrInputScope), (2, .ext (.continuation 0))]
        { detectDragSuspends := false } jhDrawInit) = some (.ext .unitObj, s) ∧
      s.heap.detectDragCalls = 1) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 120 InteractableCellsKt_drawingCellInput_1_1_invoke_prog
      (initIcState [(0, .heapRef 0), (1, .ext .ptrInputScope), (2, .ext (.continuation 0))]
        { detectDragSuspends := true } jhDrawInit) = some (.ext .coroSuspended, s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 15 InteractableCellsKt_drawingCellInput_1_1_invoke_lambda_0_prog
      (initIcState [(0, .ext (.pendingMap 0)), (1, .ext (.boxedOffset 0))]
        { pendingEntries := [(0, true)] } {}) = some (.ext .unitObj, s) ∧
      s.heap.pendingCleared = 1 ∧ s.heap.pendingEntries = []) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 90 InteractableCellsKt_drawingCellInput_1_1_invoke_lambda_1_prog
      (initIcState [(0, .ext (.pendingMap 0)), (1, .ext .mutGolState)]
        { pendingEntries := [(0, true)] } {}) = some (.ext .unitObj, s) ∧
      s.heap.setCellCalls = [(0, false)] ∧ s.heap.pendingCleared = 1) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 120 InteractableCellsKt_drawingCellInput_1_1_invoke_lambda_1_prog
      (initIcState [(0, .ext (.pendingMap 0)), (1, .ext .mutGolState)]
        { pendingEntries := [(0, true), (1, false)] } {}) = some (.ext .unitObj, s) ∧
      s.heap.setCellCalls = [(1, false), (0, true)] ∧ s.heap.pendingCleared = 1) ∧
    (∃ s, Jvm.runJvmRes icL2Hooks 350 InteractableCellsKt_drawingCellInput_1_1_invoke_lambda_2_prog
      (initIcState [(0, .ext (.ptrSet [1])), (1, .ext (.ptrSet [2])), (2, .ext (.stateBox 4)),
                    (3, .ext (.pendingMap 0)), (4, .ext (.stateBox 5)),
                    (5, .ext (.ptrChange 0 0 1 [])), (6, .ext (.boxedOffset 0))] hpBase {}) =
      some (.ext .unitObj, s) ∧ s.heap.pendingEntries = [(0x0000000100000002, true)]) ∧
    (∃ s, Jvm.runJvmRes icL2Hooks 350 InteractableCellsKt_drawingCellInput_1_1_invoke_lambda_2_prog
      (initIcState [(0, .ext (.ptrSet [1])), (1, .ext (.ptrSet [2])), (2, .ext (.stateBox 4)),
                    (3, .ext (.pendingMap 0)), (4, .ext (.stateBox 5)),
                    (5, .ext (.ptrChange 0 0 2 [])), (6, .ext (.boxedOffset 0))] hpBase {}) =
      some (.ext .unitObj, s) ∧ s.heap.pendingEntries = [(0x0000000100000002, false)]) ∧
    (∃ s, Jvm.runJvmResWithHandlers icL2Hooks [] (fun _ _ => none) 350
      InteractableCellsKt_drawingCellInput_1_1_invoke_lambda_2_prog
      (initIcState [(0, .ext (.ptrSet [1])), (1, .ext (.ptrSet [2])), (2, .ext (.stateBox 4)),
                    (3, .ext (.pendingMap 0)), (4, .ext (.stateBox 5)),
                    (5, .ext (.ptrChange 0 0 3 [])), (6, .ext (.boxedOffset 0))] hpBase {}) =
      some (.thrown (.heapRef 4), s)) ∧
    -- $selectingCellInput$2$1: <init>, invoke (completing & suspending), onDragStart, onDragEnd, onDragCancel, onDrag
    (∃ s, Jvm.runJvmRes icBaseHooks 35 InteractableCellsKt_selectingCellInput_2_1_init_prog
      (initIcState [(0, .heapRef 0), (1, .ext (.ptrSet [3])), (2, .ext (.mutState 0)),
                    (3, .ext (.mutState 3)), (4, .ext (.stateBox 4)), (5, .ext (.stateBox 5)),
                    (6, .ext (.mutState 1)), (7, .ext (.mutState 2)), (8, .ext (.stateBox 6))]
        {} jhSelBlank) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 140 InteractableCellsKt_selectingCellInput_2_1_invoke_prog
      (initIcState [(0, .heapRef 0), (1, .ext .ptrInputScope), (2, .ext (.continuation 0))]
        { detectDragSuspends := false } jhSelInit) = some (.ext .unitObj, s) ∧
      s.heap.detectDragCalls = 1) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 140 InteractableCellsKt_selectingCellInput_2_1_invoke_prog
      (initIcState [(0, .heapRef 0), (1, .ext .ptrInputScope), (2, .ext (.continuation 0))]
        { detectDragSuspends := true } jhSelInit) = some (.ext .coroSuspended, s)) ∧
    (∃ s, Jvm.runJvmRes icL2Hooks 160 InteractableCellsKt_selectingCellInput_2_1_invoke_lambda_0_prog
      (initIcState [(0, .ext (.mutState 0)), (1, .ext (.mutState 3)), (2, .ext (.stateBox 4)),
                    (3, .ext (.stateBox 5)), (4, .ext (.mutState 1)), (5, .ext (.mutState 2)),
                    (6, .ext (.stateBox 6)), (7, .ext (.boxedOffset 0))] hpBase {}) =
      some (.ext .unitObj, s) ∧ icReadSlot s.heap 0 = some (.boxedBool true) ∧ s.heap.setSelCalls = 1) ∧
    (∃ s, Jvm.runJvmRes icL2Hooks 160 InteractableCellsKt_selectingCellInput_2_1_invoke_lambda_1_prog
      (initIcState [(0, .ext (.mutState 0)), (1, .ext (.stateBox 6)), (2, .ext (.mutState 3)),
                    (3, .ext (.mutState 1)), (4, .ext (.mutState 2))] hpBase {}) =
      some (.ext .unitObj, s) ∧ icReadSlot s.heap 0 = some (.boxedBool false) ∧ s.heap.setSelCalls = 1) ∧
    (∃ s, Jvm.runJvmRes icL2Hooks 40 InteractableCellsKt_selectingCellInput_2_1_invoke_lambda_2_prog
      (initIcState [(0, .ext (.mutState 0)), (1, .ext (.stateBox 6)), (2, .ext (.mutState 3))] hpBase {}) =
      some (.ext .unitObj, s) ∧ icReadSlot s.heap 0 = some (.boxedBool false) ∧ s.heap.setSelCalls = 1) ∧
    (∃ s, Jvm.runJvmRes icL2Hooks 120 InteractableCellsKt_selectingCellInput_2_1_invoke_lambda_3_prog
      (initIcState [(0, .ext (.stateBox 4)), (1, .ext (.stateBox 5)), (2, .ext (.mutState 2)),
                    (3, .ext (.stateBox 6)), (4, .ext (.mutState 3)), (5, .ext (.mutState 1)),
                    (6, .ext (.ptrChange 0 0 3 [])), (7, .ext (.boxedOffset 0))] hpBase {}) =
      some (.ext .unitObj, s) ∧ s.heap.setSelCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Direct JVM bytecode equivalence for all 13 `drawingCellInput` / `selectingCellInput` state
    delegate lambdas, their 13 synthetic `access$` bridges, and the `onDispose` constructor (27 methods). -/
theorem interactableCells_direct_delegates_and_bridges_equiv (off : UInt64) (px : Float32) :
    let cw := IcExt.boxedCellWindow 4 4 0 []
    let hp : IcHeap :=
      { stateVals := [(0, .boxedBool true), (1, .ext (.boxedOffset off)), (2, .ext (.boxedOffset off)),
                      (3, .ext (.uuid 5)), (4, .ext (.boxedFloat px)), (5, .ext cw), (6, .ext .setSelFn)] }
    let jhDispBlank : Jvm.JvmHeap IcExt := { objects := #[.instance icClsOnDispose []] }
    -- 13 direct state delegate lambdas
    (∃ s, Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_drawingCellInput_OaiyUcw_lambda_0_prog
      (initIcState [(0, .ext (.stateBox 4))] hp {}) = some (.f32 px, s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_drawingCellInput_OaiyUcw_lambda_1_prog
      (initIcState [(0, .ext (.stateBox 5))] hp {}) = some (.ext (.cellWindow 4 4 0 []), s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_1_prog
      (initIcState [(0, .ext (.mutState 0))] hp {}) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 25 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_2_prog
      (initIcState [(0, .ext (.mutState 0)), (1, .i32 0)] hp {}) = some (.unit, s) ∧
      icReadSlot s.heap 0 = some (.boxedBool false)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_4_prog
      (initIcState [(0, .ext (.mutState 1))] hp {}) = some (.i64 off, s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 25 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_5_prog
      (initIcState [(0, .ext (.mutState 1)), (1, .i64 off)] hp {}) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_7_prog
      (initIcState [(0, .ext (.mutState 2))] hp {}) = some (.i64 off, s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 25 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_8_prog
      (initIcState [(0, .ext (.mutState 2)), (1, .i64 off)] hp {}) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_9_prog
      (initIcState [(0, .ext (.stateBox 4))] hp {}) = some (.f32 px, s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_10_prog
      (initIcState [(0, .ext (.stateBox 5))] hp {}) = some (.ext (.cellWindow 4 4 0 []), s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_11_prog
      (initIcState [(0, .ext (.stateBox 6))] hp {}) = some (.ext .setSelFn, s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 20 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_13_prog
      (initIcState [(0, .ext (.mutState 3))] hp {}) = some (.ext (.uuid 5), s)) ∧
    (∃ s, Jvm.runJvmRes icBaseHooks 25 InteractableCellsKt_selectingCellInput_s5lunzU_lambda_14_prog
      (initIcState [(0, .ext (.mutState 3)), (1, .ext (.uuid 9))] hp {}) = some (.unit, s) ∧
      icReadSlot s.heap 3 = some (.ext (.uuid 9))) ∧
    -- 13 synthetic access$ bridges
    (∃ s, Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_drawingCellInput_OaiyUcw_lambda_0_prog
      (initIcState [(0, .ext (.stateBox 4))] hp {}) = some (.f32 px, s)) ∧
    (∃ s, Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_drawingCellInput_OaiyUcw_lambda_1_prog
      (initIcState [(0, .ext (.stateBox 5))] hp {}) = some (.ext (.cellWindow 4 4 0 []), s)) ∧
    (∃ s, Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_1_prog
      (initIcState [(0, .ext (.mutState 0))] hp {}) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_2_prog
      (initIcState [(0, .ext (.mutState 0)), (1, .i32 0)] hp {}) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_4_prog
      (initIcState [(0, .ext (.mutState 1))] hp {}) = some (.i64 off, s)) ∧
    (∃ s, Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_5_prog
      (initIcState [(0, .ext (.mutState 1)), (1, .i64 off)] hp {}) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_7_prog
      (initIcState [(0, .ext (.mutState 2))] hp {}) = some (.i64 off, s)) ∧
    (∃ s, Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_8_prog
      (initIcState [(0, .ext (.mutState 2)), (1, .i64 off)] hp {}) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_9_prog
      (initIcState [(0, .ext (.stateBox 4))] hp {}) = some (.f32 px, s)) ∧
    (∃ s, Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_10_prog
      (initIcState [(0, .ext (.stateBox 5))] hp {}) = some (.ext (.cellWindow 4 4 0 []), s)) ∧
    (∃ s, Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_11_prog
      (initIcState [(0, .ext (.stateBox 6))] hp {}) = some (.ext .setSelFn, s)) ∧
    (∃ s, Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_13_prog
      (initIcState [(0, .ext (.mutState 3))] hp {}) = some (.ext (.uuid 5), s)) ∧
    (∃ s, Jvm.runJvmRes icL1Hooks 15 InteractableCellsKt_access_selectingCellInput_s5lunzU_lambda_14_prog
      (initIcState [(0, .ext (.mutState 3)), (1, .ext (.uuid 9))] hp {}) = some (.unit, s)) ∧
    -- onDispose.<init>
    (∃ s, Jvm.runJvmRes icBaseHooks 15
      InteractableCellsKt_selectingCellInput_s5lunzU_lambda_15_0__inlined_onDispose_1_init_prog
      (initIcState [(0, .heapRef 0), (1, .ext (.mutState 0)), (2, .ext (.stateBox 6)), (3, .ext (.mutState 3))]
        {} jhDispBlank) = some (.unit, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    jvm_prove

end UiCells.KotlinJvmVerification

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
import ComposeLife.UiCells.Contract
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.CellWindowEquiv

namespace UiCells.KotlinJvmVerification

open UiCells.KotlinJvmBytecode
open ComposeLife.UiCells.Contract

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-!
# Formal JVM Bytecode Verification of `SelectionOverlayKt` Core, Lambdas, & Inner Classes

Covers 22 lifted JVM programs across:
- `SelectionOverlayKt.isDraggingOrAnimating` (discharging `SelectionOverlayIsDraggingContract`)
- `SelectionOverlayKt.drawDropPreview`
- `SelectionOverlayKt.boxLayoutByHandles` + `$lambda$0` + `$lambda$0$0`
- `SelectionOverlayKt$SelectionOverlay$6$1$1` (`<init>`, `invoke`, bridge `invoke`)
- `SelectionOverlayKt$SelectionOverlay$6$5$1` (`<init>`, `invoke`, bridge `invoke`)
- `SelectionOverlayKt` internal lambdas: `$lambda$4`, `$lambda$5`, `$lambda$0$0`, `$lambda$2$0`,
  `$lambda$6$0`, `$lambda$7$0`, `$lambda$8$0`, `$lambda$9$0`, `$lambda$10$0`,
  `$lambda$11$1$0`, `$lambda$11$5$0`
-/

private abbrev soCls611 : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt$SelectionOverlay$6$1$1"
private abbrev soCls651 : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt$SelectionOverlay$6$5$1"
private abbrev soClsDropPreview : String :=
  "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview"
private abbrev soClsStroke : String :=
  "androidx/compose/ui/graphics/drawscope/Stroke"
private abbrev soClsSessionValue : String :=
  "com/alexvanyo/composelife/sessionvalue/SessionValue"
private abbrev soClsSelection : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$Selection"

/-- Minimal domain extension for `SelectionOverlayKt` non-Composable methods and lambdas. -/
inductive SoCoreExt where
  | draggableState (anchorPos : UInt64) (currentOffset : UInt64) (curValId : Nat)
  | anchors (anchorPos : UInt64) (expectedValId : Nat)
  | anchorVal (id : Nat)
  | unitObj
  | modifier (tags : List String)
  | lambda (name : String) (caps : List Nat)
  | boxedOffset (packed : UInt64)
  | boxedConstraints (maxW maxH : UInt32)
  | boxedInt (v : UInt32)
  | measureScope
  | measurable
  | placeable (minW maxW minH maxH : UInt32)
  | placementScope
  | measureResult (w h : UInt32) (placeTarget : String)
  | sessionValueHolder (id : Nat)
  | selectionState (kind : String) (id : Nat)
  | sessionValue (selKind : String) (selId : Nat)
  | uuidCompanion
  | uuid (n : Nat)
  | pair (fst snd : SoCoreExt)
  | fn1 (tag : String)
  | fn0Offset (packed : UInt64)
  | mutableState (id : Nat)
  | relBounds (posInWin : UInt64)
  | contentDrawScope (size : UInt64) (density : Float32)
  | graphicsLayerScope
  | dropHolder
  | dropStateNone
  | dropStateAvailable
  | windowShape (pathId : Nat)
  | pathObj (tag : String)
  | rectObj (tag : String)
  | cellState (id : Nat) (bboxSize : UInt64)
  | cellWindow (topLeft : UInt64)
  deriving Repr, Inhabited

abbrev SoCoreVal := Jvm.JvmVal SoCoreExt

structure SoCoreHeap where
  nextUuid : Nat := 1
  setValueCalls : List (Nat × String × Nat) := []
  fn1Calls : List (String × String) := []
  lastPlacedPos : Option UInt64 := none
  lastMeasured : Option (UInt32 × UInt32 × UInt32 × UInt32) := none
  lastTransX : Option Float32 := none
  lastTransY : Option Float32 := none
  lastLayoutBounds : Option UInt64 := none
  mutStateVal : Option SoCoreVal := none
  drawContentCount : Nat := 0
  drawPathCount : Nat := 0
  drawPathColor : Option UInt64 := none
  drawDashedColor : Option UInt64 := none
  drawDashedStroke : Option Float32 := none
  drawDashedPhase : Option Float32 := none
  dropStateKind : Nat := 0 -- 0 = None, 1 = ApplicableDropAvailable, 2 = DropPreview
  dropPreviewRef : Nat := 0
  deriving Inhabited

abbrev SoCoreState := Jvm.JvmState SoCoreExt SoCoreHeap

def initSoCoreState (slots : List (Nat × SoCoreVal))
    (hp : SoCoreHeap := {}) (jh : Jvm.JvmHeap SoCoreExt := {}) : SoCoreState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def soCoreBeqExt : SoCoreExt → SoCoreExt → Bool
  | .dropStateNone, .dropStateNone => true
  | .dropStateAvailable, .dropStateAvailable => true
  | .selectionState k1 _, .selectionState k2 _ => k1 == k2
  | .unitObj, .unitObj => true
  | _, _ => false

private def soCoreRefEq? : SoCoreExt → SoCoreExt → Option Bool
  | .dropStateNone, .dropStateNone => some true
  | .dropStateAvailable, .dropStateAvailable => some true
  | .dropStateNone, .dropStateAvailable | .dropStateAvailable, .dropStateNone => some false
  | .selectionState k1 i1, .selectionState k2 i2 => some (k1 == k2 && i1 == i2)
  | _, _ => none

private def soCorePackF32 (x y : Float32) : UInt64 :=
  (x.toBits.toUInt64 <<< 32) ||| y.toBits.toUInt64

private def soCoreUnpackHiF32 (p : UInt64) : Float32 :=
  Float32.ofBits (p >>> 32).toUInt32

private def soCoreUnpackLoF32 (p : UInt64) : Float32 :=
  Float32.ofBits p.toUInt32

private def soCoreIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "androidx/compose/ui/graphics/drawscope/Stroke",
      "androidx/compose/ui/graphics/drawscope/DrawStyle" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def soCoreInstanceOf (cls : String) (v : SoCoreVal) : Bool :=
  match cls, v with
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox",
      .ext (.selectionState "FixedSelectingBox" _)
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox",
      .ext (.selectionState "TransientSelectingBox" _)
  | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection",
      .ext (.selectionState "Selection" _) => true
  | _, _ => false

private def soCoreCheckCast (cls : String) (v : SoCoreVal) : Option SoCoreVal :=
  match cls, v with
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", .ext (.sessionValueHolder _)
  | "com/alexvanyo/composelife/ui/cells/SelectionState", .ext (.selectionState _ _)
  | "com/alexvanyo/composelife/sessionvalue/SessionValue", .ext (.sessionValue _ _)
  | "kotlin/uuid/Uuid", .ext (.uuid _)
  | "androidx/compose/runtime/State", .ext (.mutableState _)
  | "androidx/compose/ui/spatial/RelativeLayoutBounds", .ext (.relBounds _)
  | "androidx/compose/ui/spatial/RelativeLayoutBounds", .null
  | "androidx/compose/ui/graphics/drawscope/DrawScope", .ext (.contentDrawScope _ _)
  | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _)
  | "com/alexvanyo/composelife/model/CellState", .ext (.cellState _ _) => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def soCoreMkHooks
    (runInvokeStatic : SoCoreState → String → String → String →
      Option (Option SoCoreState ⊕ Option SoCoreVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : SoCoreState → String → String → String →
      Option (Option SoCoreState ⊕ Option SoCoreVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks SoCoreExt SoCoreHeap where
  beqExt := soCoreBeqExt
  beqRefExt := soCoreRefEq?
  isSubtypeOf := soCoreIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf (fun cls e => soCoreInstanceOf cls (.ext e))
  checkCast := soCoreCheckCast
  resolveStatic st cls field _desc :=
    match cls with
    | "kotlin/Unit" =>
      match field with
      | "INSTANCE" => some (.ext .unitObj)
      | _ => none
    | "kotlin/uuid/Uuid" =>
      match field with
      | "Companion" => some (.ext .uuidCompanion)
      | _ => none
    | "com/alexvanyo/composelife/ui/cells/CellStateDropState$None" =>
      match field with
      | "INSTANCE" => some (.ext .dropStateNone)
      | _ => none
    | "com/alexvanyo/composelife/ui/cells/CellStateDropState$ApplicableDropAvailable" =>
      match field with
      | "INSTANCE" => some (.ext .dropStateAvailable)
      | _ => none
    | "com/alexvanyo/composelife/ui/cells/SelectionState$NoSelection" =>
      match field with
      | "INSTANCE" => some (.ext (.selectionState "NoSelection" 0))
      | _ => none
    | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method _desc :=
    match cls with
    | "java/lang/Object" =>
      match method, st.stack with
      | "<init>", recv :: rest =>
        if recv.isRef && !recv.isNull then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _, _ => .inr none
    | "kotlin/jvm/internal/AdaptedFunctionReference" =>
      match method, st.stack with
      | "<init>", .i32 _flags :: .str _sig :: .str _name :: .classRef _owner ::
          recvArg :: .i32 _arity :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.writeField addr "receiver" recvArg
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
      match method, st.stack with
      | "<init>", valObj :: vId :: sId :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.setFast addr
          (.instance soClsSessionValue [("sessionId", sId), ("valueId", vId), ("value", valObj)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection" =>
      match method, st.stack with
      | "<init>", _marker :: .i64 off :: cs :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.setFast addr
          (.instance soClsSelection [("cellState", cs), ("offset", .i64 off)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | "androidx/compose/ui/graphics/drawscope/Stroke" =>
      match method, st.stack with
      | "<init>", _marker :: .i32 _dflt :: _pe :: .i32 _join :: .i32 _cap ::
          .f32 _miter :: .f32 w :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.setFast addr (.instance soClsStroke [("width", .f32 w)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match runInvokeStatic st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "kotlin/jvm/internal/Intrinsics" =>
        match method, st.stack with
        | "areEqual", .ext .dropStateAvailable :: .heapRef _ :: rest
        | "areEqual", .ext .dropStateNone :: .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/geometry/Offset" =>
        match method, st.stack with
        | "equals-impl0", .i64 b :: .i64 a :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .bool (a == b) :: rest })
        | "constructor-impl", .i64 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
        | "div-tuRUvjQ", .f32 d :: .i64 o :: rest =>
          let res := soCorePackF32 (soCoreUnpackHiF32 o / d) (soCoreUnpackLoF32 o / d)
          .inl (some { st with pc := st.pc + 1, stack := .i64 res :: rest })
        | "plus-MK-Hz9U", .i64 b :: .i64 a :: rest =>
          let res := soCorePackF32 (soCoreUnpackHiF32 a + soCoreUnpackHiF32 b)
                                   (soCoreUnpackLoF32 a + soCoreUnpackLoF32 b)
          .inl (some { st with pc := st.pc + 1, stack := .i64 res :: rest })
        | "minus-MK-Hz9U", .i64 b :: .i64 a :: rest =>
          let res := soCorePackF32 (soCoreUnpackHiF32 a - soCoreUnpackHiF32 b)
                                   (soCoreUnpackLoF32 a - soCoreUnpackLoF32 b)
          .inl (some { st with pc := st.pc + 1, stack := .i64 res :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/geometry/Size" =>
        match method, st.stack with
        | "constructor-impl", .i64 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/geometry/SizeKt" =>
        match method, st.stack with
        | "getCenter-uvyYCjk", .i64 sz :: rest =>
          let res := soCorePackF32 (soCoreUnpackHiF32 sz / (2.0 : Float32))
                                   (soCoreUnpackLoF32 sz / (2.0 : Float32))
          .inl (some { st with pc := st.pc + 1, stack := .i64 res :: rest })
        | "toRect-uvyYCjk", .i64 _sz :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.rectObj "sizeRect") :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/unit/Dp" =>
        match method, st.stack with
        | "constructor-impl", .f32 f :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/unit/IntOffset" =>
        match method, st.stack with
        | "getX-impl", .i64 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (v >>> (32 : UInt64)).toUInt32 :: rest })
        | "getY-impl", .i64 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 v.toUInt32 :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/unit/IntOffsetKt" =>
        match method, st.stack with
        | "round-k-4lQ0M", .i64 o :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 o :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/unit/IntSizeKt" =>
        match method, st.stack with
        | "toIntRect-ozmzZPI", .i64 sz :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.cellWindow sz) :: rest })
        | "toSize-ozmzZPI", .i64 sz :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 sz :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/unit/IntRectKt" =>
        match method, st.stack with
        | "toRect", .ext (.cellWindow _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.rectObj "intRect") :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/model/CellWindow" =>
        match method, st.stack with
        | "getTopLeft-nOcc-ac", .ext (.cellWindow tl) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 tl :: rest })
        | "getSize-YbymL2g", .ext (.cellWindow sz) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 sz :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/geometry/RectExtensionsKt" =>
        match method, st.stack with
        | "times", .f32 _s :: .ext (.rectObj t) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.rectObj (t ++ "*s")) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/DashedDrawingKt" =>
        match method, st.stack with
        | "drawSymmetricDashedRect-3IgeMak",
            .ext (.rectObj _) :: .f32 phase :: .heapRef _ :: .f32 sw :: .i64 color ::
            .ext (.contentDrawScope _ _) :: rest =>
          let hp' := { st.heap with
            drawDashedColor := some color, drawDashedStroke := some sw, drawDashedPhase := some phase }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _ => .inr none
      | "androidx/compose/ui/layout/LayoutModifierKt" =>
        match method, st.stack with
        | "layout", .ext (.lambda nm _) :: .ext (.modifier tags) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["layout:" ++ nm])) :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/layout/Placeable$PlacementScope" =>
        match method, st.stack with
        | "place-70tqf50$default",
            _marker :: .i32 _dflt :: .f32 _z :: .i64 pos :: .ext (.placeable _ _ _ _) ::
            .ext .placementScope :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with lastPlacedPos := some pos } })
        | _, _ => .inr none
      | "androidx/compose/ui/unit/Constraints" =>
        match method, st.stack with
        | "getMaxWidth-impl", .i64 packed :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (packed >>> (32 : UInt64)).toUInt32 :: rest })
        | "getMaxHeight-impl", .i64 packed :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 packed.toUInt32 :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/unit/ConstraintsKt" =>
        match method, st.stack with
        | "Constraints", .i32 maxH :: .i32 minH :: .i32 maxW :: .i32 minW :: rest =>
          let packed := (maxW.toUInt64 <<< 32) ||| maxH.toUInt64
          .inl (some { st with pc := st.pc + 1, stack := .i64 packed :: rest,
                               heap := { st.heap with lastMeasured := some (minW, maxW, minH, maxH) } })
        | _, _ => .inr none
      | "androidx/compose/ui/layout/MeasureScope" =>
        match method, st.stack with
        | "layout$default",
            _marker :: .i32 _dflt :: .ext (.lambda nm _) :: _align :: .i32 h :: .i32 w ::
            .ext .measureScope :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.measureResult w h nm) :: rest })
        | _, _ => .inr none
      | "java/lang/Math" =>
        match method, st.stack with
        | "min", .f32 b :: .f32 a :: rest =>
          let r := if a <= b then a else b
          .inl (some { st with pc := st.pc + 1, stack := .f32 r :: rest })
        | "max", .f32 b :: .f32 a :: rest =>
          let r := if b <= a then a else b
          .inl (some { st with pc := st.pc + 1, stack := .f32 r :: rest })
        | _, _ => .inr none
      | "kotlin/ranges/RangesKt" =>
        match method, st.stack with
        | "coerceIn", .f32 hi :: .f32 lo :: .f32 x :: rest =>
          let r := if x < lo then lo else if hi < x then hi else x
          .inl (some { st with pc := st.pc + 1, stack := .f32 r :: rest })
        | _, _ => .inr none
      | "kotlin/math/MathKt" =>
        match method, st.stack with
        | "roundToInt", .f32 f :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (Jvm.float32ToI32 f) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder" =>
        match method, st.stack with
        | "setValue$default",
            _marker :: .i32 _dflt :: _uid :: .ext (.selectionState k id) ::
            .ext (.sessionValueHolder hid) :: rest =>
          let hp' := { st.heap with setValueCalls := st.heap.setValueCalls ++ [(hid, k, id)] }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _ => .inr none
      | "kotlin/TuplesKt" =>
        match method, st.stack with
        | "to", b :: a :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/graphics/PathKt" =>
        match method, st.stack with
        | "copy", .ext (.pathObj t) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.pathObj (t ++ ".copy")) :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/graphics/Path_nonAndroidKt" =>
        match method, st.stack with
        | "Path", rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.pathObj "newPath") :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/graphics/Path" =>
        match method, st.stack with
        | "addRect$default", _marker :: .i32 _dflt :: _dir :: .ext (.rectObj _) :: .ext (.pathObj _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | "androidx/compose/ui/graphics/drawscope/DrawScope" =>
        match method, st.stack with
        | "drawPath-LG529CI$default",
            _marker :: .i32 _dflt :: .i32 _blend :: _cf :: .heapRef _stroke ::
            .f32 _alpha :: .i64 color :: .ext (.pathObj _) :: .ext (.contentDrawScope _ _) :: rest =>
          let hp' := { st.heap with drawPathCount := st.heap.drawPathCount + 1, drawPathColor := some color }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState" =>
        match method, st.stack with
        | "getAnchors", .ext (.draggableState ap _ cv) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.anchors ap cv) :: rest })
        | "getCurrentValue", .ext (.draggableState _ _ cv) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.anchorVal cv) :: rest })
        | "requireOffset-F1C5BW0", .ext (.draggableState _ off _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 off :: rest })
        | _, _ => .inr none
      | "kotlin/jvm/internal/Intrinsics" =>
        match method, st.stack with
        | "areEqual", .ext .dropStateAvailable :: .heapRef _ :: rest
        | "areEqual", .ext .dropStateNone :: .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/geometry/Offset" =>
        match method, st.stack with
        | "unbox-impl", .ext (.boxedOffset p) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/unit/Constraints" =>
        match method, st.stack with
        | "unbox-impl", .ext (.boxedConstraints mw mh) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 ((mw.toUInt64 <<< 32) ||| mh.toUInt64) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview" =>
        match method, st.stack with
        | "getCellState", recv :: rest =>
          match st.jvmHeap.readField? recv "cellState" with
          | some cs => .inl (some { st with pc := st.pc + 1, stack := cs :: rest })
          | none => .inr none
        | "getOffset-F1C5BW0", recv :: rest =>
          match st.jvmHeap.readField? recv "offset" with
          | some off => .inl (some { st with pc := st.pc + 1, stack := off :: rest })
          | none => .inr none
        | _, _ => .inr none
      | "com/alexvanyo/composelife/model/CellState" =>
        match method, st.stack with
        | "getBoundingBox-wpbbTek", .ext (.cellState _ bsz) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.cellWindow bsz) :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/geometry/Rect" =>
        match method, st.stack with
        | "translate-k-4lQ0M", .i64 _off :: .ext (.rectObj t) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.rectObj (t ++ "+t")) :: rest })
        | _, _ => .inr none
      | "kotlin/uuid/Uuid$Companion" =>
        match method, st.stack with
        | "random", .ext .uuidCompanion :: rest =>
          let n := st.heap.nextUuid
          .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid n) :: rest,
                               heap := { st.heap with nextUuid := n + 1 } })
        | _, _ => .inr none
      | "kotlin/Pair" =>
        match method, st.stack with
        | "component1", .ext (.pair a _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext a :: rest })
        | "component2", .ext (.pair _ b) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext b :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
        match method, st.stack with
        | "getValue", .ext (.sessionValue k id) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.selectionState k id) :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/spatial/RelativeLayoutBounds" =>
        match method, st.stack with
        | "getPositionInWindow-nOcc-ac", .ext (.relBounds pos) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 pos :: rest })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "com/alexvanyo/composelife/ui/util/DraggableAnchors2D" =>
      match method, st.stack with
      | "positionOf-tuRUvjQ", .ext (.anchorVal _) :: .ext (.anchors ap _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 ap :: rest })
      | _, _ => .inr none
    | "kotlin/jvm/functions/Function0" =>
      match method, st.stack with
      | "invoke", .ext (.fn0Offset p) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset p) :: rest })
      | _, _ => .inr none
    | "kotlin/jvm/functions/Function1" =>
      match method, st.stack with
      | "invoke", arg :: .ext (.fn1 tag) :: rest =>
        let ret : SoCoreVal :=
          match tag, arg with
          | "getSelectionCellState", .ext (.selectionState _ sid) => .ext (.cellState sid 0)
          | _, _ => .ext .unitObj
        let argTag := match arg with
          | .ext (.selectionState k _) => k
          | .ext (.sessionValue k _) => "sv:" ++ k
          | .heapRef _ => "heapRef"
          | _ => "other"
        let hp' := { st.heap with fn1Calls := st.heap.fn1Calls ++ [(tag, argTag)] }
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
      | _, _ => .inr none
    | "androidx/compose/ui/layout/Measurable" =>
      match method, st.stack with
      | "measure-BRTryo0", .i64 packed :: .ext .measurable :: rest =>
        let mw := (packed >>> (32 : UInt64)).toUInt32
        let mh := packed.toUInt32
        .inl (some { st with pc := st.pc + 1, stack := .ext (.placeable mw mw mh mh) :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/State" =>
      match method, st.stack with
      | "getValue", .ext (.mutableState _) :: rest =>
        match st.heap.mutStateVal with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _, _ => .inr none
    | "androidx/compose/runtime/MutableState" =>
      match method, st.stack with
      | "setValue", v :: .ext (.mutableState _) :: rest =>
        let lb? := match v with | .ext (.relBounds p) => some p | _ => none
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with mutStateVal := some v, lastLayoutBounds := lb? } })
      | _, _ => .inr none
    | "androidx/compose/ui/graphics/drawscope/ContentDrawScope" =>
      match method, st.stack with
      | "drawContent", .ext (.contentDrawScope _ _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with drawContentCount := st.heap.drawContentCount + 1 } })
      | "toPx-0680j_4", .f32 dp :: .ext (.contentDrawScope _ dens) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (dp * dens) :: rest })
      | "getSize-NH-jbRc", .ext (.contentDrawScope sz _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 sz :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/graphics/GraphicsLayerScope" =>
      match method, st.stack with
      | "setTranslationX", .f32 tx :: .ext .graphicsLayerScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastTransX := some tx } })
      | "setTranslationY", .f32 ty :: .ext .graphicsLayerScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastTransY := some ty } })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolder" =>
      match method, st.stack with
      | "getCellStateDropState", .ext .dropHolder :: rest =>
        let ds : SoCoreVal :=
          if st.heap.dropStateKind == 0 then .ext .dropStateNone
          else if st.heap.dropStateKind == 1 then .ext .dropStateAvailable
          else .heapRef st.heap.dropPreviewRef
        .inl (some { st with pc := st.pc + 1, stack := ds :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/util/WindowShape" =>
      match method, st.stack with
      | "getPath", .ext (.windowShape _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.pathObj "winPath") :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/graphics/Path" =>
      match method, st.stack with
      | "translate-k-4lQ0M", .i64 _off :: .ext (.pathObj _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "and", .ext (.pathObj b) :: .ext (.pathObj a) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.pathObj (a ++ "&" ++ b)) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeDynamic st bsm name desc :=
    match bsm with
    | "LambdaMetafactory" =>
      match desc, st.stack with
      | "(Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;)Lkotlin/jvm/functions/Function3;",
          _ :: _ :: _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name []) :: rest })
      | "(Landroidx/compose/ui/layout/Placeable;J)Lkotlin/jvm/functions/Function1;",
          _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name []) :: rest })
      | _, _ => .inr none
    | _ => .inr none

def soCoreBaseHooks : Jvm.JvmHooks SoCoreExt SoCoreHeap := soCoreMkHooks

/-- Level-1 compositional hooks dispatching `SelectionOverlay_lp7fDWU$lambda$4`, `$lambda$5`,
    `drawDropPreview-EnRY0Kc`, and `$SelectionOverlay$6$1$1` / `$6$5$1` `invoke` to their real
    lifted JVM bytecode programs. -/
def soCoreHooks1 : Jvm.JvmHooks SoCoreExt SoCoreHeap :=
  soCoreMkHooks
    (runInvokeStatic := fun st cls method _desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt" =>
        match method, st.stack with
        | "SelectionOverlay_lp7fDWU$lambda$4", ms :: rest =>
          match Jvm.runJvmResFast soCoreBaseHooks 20
              SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_4_prog 0
              SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_4_prog
              (initSoCoreState [(0, ms)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                       jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
          | _ => some (.inr none)
        | "SelectionOverlay_lp7fDWU$lambda$5", bounds :: ms :: rest =>
          match Jvm.runJvmResFast soCoreBaseHooks 20
              SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_5_prog 0
              SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_5_prog
              (initSoCoreState [(0, ms), (1, bounds)] st.heap st.jvmHeap) with
          | some (.unit, endSt) =>
            some (.inl (some { st with pc := st.pc + 1, stack := rest,
                                       jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
          | _ => some (.inr none)
        | "drawDropPreview-EnRY0Kc", .i64 color :: .f32 dp :: preview :: scope :: rest =>
          match Jvm.runJvmResFast soCoreBaseHooks 100
              SelectionOverlayKt_drawDropPreview_prog 0
              SelectionOverlayKt_drawDropPreview_prog
              (initSoCoreState [(0, scope), (1, preview), (2, .f32 dp), (3, .i64 color)] st.heap st.jvmHeap) with
          | some (.unit, endSt) =>
            some (.inl (some { st with pc := st.pc + 1, stack := rest,
                                       jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
          | _ => some (.inr none)
        | _, _ => none
      | _ => none)
    (runInvokeVirtual := fun st cls method _desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt$SelectionOverlay$6$1$1" =>
        match method, st.stack with
        | "invoke", arg :: recv :: rest =>
          match Jvm.runJvmResFast soCoreBaseHooks 20
              SelectionOverlayKt_SelectionOverlay_6_1_1_invoke_prog 0
              SelectionOverlayKt_SelectionOverlay_6_1_1_invoke_prog
              (initSoCoreState [(0, recv), (1, arg)] st.heap st.jvmHeap) with
          | some (.unit, endSt) =>
            some (.inl (some { st with pc := st.pc + 1, stack := rest,
                                       jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
          | _ => some (.inr none)
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt$SelectionOverlay$6$5$1" =>
        match method, st.stack with
        | "invoke", arg :: recv :: rest =>
          match Jvm.runJvmResFast soCoreBaseHooks 20
              SelectionOverlayKt_SelectionOverlay_6_5_1_invoke_prog 0
              SelectionOverlayKt_SelectionOverlay_6_5_1_invoke_prog
              (initSoCoreState [(0, recv), (1, arg)] st.heap st.jvmHeap) with
          | some (.unit, endSt) =>
            some (.inl (some { st with pc := st.pc + 1, stack := rest,
                                       jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
          | _ => some (.inr none)
        | _, _ => none
      | _ => none)

/-! ### Part 1: Strong Behavioral Theorem for `SelectionOverlayKt.isDraggingOrAnimating` -/

private theorem soCore_stepUntil_proj {α : Type}
    (hooks : Jvm.JvmHooks SoCoreExt SoCoreHeap)
    (stopPc fuel : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (instrs : List Jvm.JvmInstr)
    (st : SoCoreState)
    (rem : Nat) (nextStack : List SoCoreVal)
    (nextJvmHeap : Jvm.JvmHeap SoCoreExt) (nextHeap : SoCoreHeap)
    (proj : (Nat → SoCoreVal) → α) (expected : α)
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

private theorem soCore_finish_proj {α : Type}
    (hooks : Jvm.JvmHooks SoCoreExt SoCoreHeap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (instrs : List Jvm.JvmInstr)
    (st : SoCoreState)
    (retVal : SoCoreVal) (proj : SoCoreState → α) (expected : α)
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

/-- **Exact Behavioral Theorem (`selectionOverlay_isDraggingOrAnimating_equiv`)**:
    Executing the real lifted `SelectionOverlayKt.isDraggingOrAnimating` JVM bytecode on an
    `AnchoredDraggable2DState` with anchor position `anchorPos` and current offset `currentOffset`
    returns `.i32 1` (`true`) iff `anchorPos ≠ currentOffset`, and `.i32 0` (`false`) iff
    `anchorPos = currentOffset`. -/
theorem selectionOverlay_isDraggingOrAnimating_equiv
    (anchorPos currentOffset : UInt64) (cvId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 25 SelectionOverlayKt_isDraggingOrAnimating_prog
        (initSoCoreState [(0, .ext (.draggableState anchorPos currentOffset cvId))]) =
        some (.i32 (if anchorPos != currentOffset then 1 else 0), endSt) := by
  have ⟨locs11, h0_11, _⟩ := soCore_stepUntil_proj soCoreBaseHooks 11 25
    SelectionOverlayKt_isDraggingOrAnimating_prog 0 SelectionOverlayKt_isDraggingOrAnimating_prog
    (initSoCoreState [(0, .ext (.draggableState anchorPos currentOffset cvId))])
    14 [.bool (anchorPos == currentOffset)] {} {} (fun _ => ()) () (by jvm_rfl)
  by_cases heq : anchorPos = currentOffset
  · subst heq
    have hBeq : (anchorPos == anchorPos) = true := beq_self_eq_true anchorPos
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hBeq] at h0_11
    have ⟨endSt, hFin, _⟩ := soCore_finish_proj soCoreBaseHooks 14
      SelectionOverlayKt_isDraggingOrAnimating_prog 11
      (SelectionOverlayKt_isDraggingOrAnimating_prog.drop 11)
      ⟨11, [.bool true], locs11, {}, {}⟩ (.i32 0) (fun _ => ()) () (by jvm_rfl)
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 soCoreBaseHooks 25
      SelectionOverlayKt_isDraggingOrAnimating_prog _ _ rfl (h0_11.trans hFin)⟩
  · have hBeq : (anchorPos == currentOffset) = false := beq_false_of_ne heq
    have hBne : (anchorPos != currentOffset) = true := bne_iff_ne.mpr heq
    simp only [hBne, ↓reduceIte]
    rw [hBeq] at h0_11
    have ⟨endSt, hFin, _⟩ := soCore_finish_proj soCoreBaseHooks 14
      SelectionOverlayKt_isDraggingOrAnimating_prog 11
      (SelectionOverlayKt_isDraggingOrAnimating_prog.drop 11)
      ⟨11, [.bool false], locs11, {}, {}⟩ (.i32 1) (fun _ => ()) () (by jvm_rfl)
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 soCoreBaseHooks 25
      SelectionOverlayKt_isDraggingOrAnimating_prog _ _ rfl (h0_11.trans hFin)⟩

/-- Discharges `ComposeLife.UiCells.Contract.SelectionOverlayIsDraggingContract` directly against
    the real lifted `SelectionOverlayKt_isDraggingOrAnimating_prog` JVM bytecode. -/
theorem selectionOverlayIsDragging_satisfies_contract :
    SelectionOverlayIsDraggingContract
      (fun anchorPos currentOffset =>
        (Jvm.runJvmRes soCoreBaseHooks 25 SelectionOverlayKt_isDraggingOrAnimating_prog
          (initSoCoreState [(0, .ext (.draggableState anchorPos currentOffset 0))])).map Prod.fst) := by
  intro anchorPos currentOffset
  have ⟨endSt, hRun⟩ := selectionOverlay_isDraggingOrAnimating_equiv anchorPos currentOffset 0
  simp [hRun]

/-! ### Part 2: Inner Function References `$SelectionOverlay$6$1$1` & `$SelectionOverlay$6$5$1` (6 methods) -/

theorem selectionOverlay_6_1_1_and_6_5_1_equiv (hid sid : Nat) :
    let jh0 : Jvm.JvmHeap SoCoreExt := { objects := #[.instance soCls611 []] }
    let jh1 : Jvm.JvmHeap SoCoreExt :=
      { objects := #[.instance soCls611 [("receiver", .ext (.sessionValueHolder hid))]] }
    let jh2 : Jvm.JvmHeap SoCoreExt := { objects := #[.instance soCls651 []] }
    let jh3 : Jvm.JvmHeap SoCoreExt :=
      { objects := #[.instance soCls651 [("receiver", .ext (.sessionValueHolder hid))]] }
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 15 SelectionOverlayKt_SelectionOverlay_6_1_1_init_prog
        (initSoCoreState [(0, .heapRef 0), (1, .ext (.sessionValueHolder hid))] {} jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext (.sessionValueHolder hid))) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 20 SelectionOverlayKt_SelectionOverlay_6_1_1_invoke_prog
        (initSoCoreState [(0, .heapRef 0), (1, .ext (.selectionState "FixedSelectingBox" sid))] {} jh1) =
        some (.unit, endSt) ∧
      endSt.heap.setValueCalls = [(hid, "FixedSelectingBox", sid)]) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreHooks1 20 SelectionOverlayKt_SelectionOverlay_6_1_1_invoke_1_prog
        (initSoCoreState [(0, .heapRef 0), (1, .ext (.selectionState "FixedSelectingBox" sid))] {} jh1) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.setValueCalls = [(hid, "FixedSelectingBox", sid)]) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 15 SelectionOverlayKt_SelectionOverlay_6_5_1_init_prog
        (initSoCoreState [(0, .heapRef 0), (1, .ext (.sessionValueHolder hid))] {} jh2) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext (.sessionValueHolder hid))) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 20 SelectionOverlayKt_SelectionOverlay_6_5_1_invoke_prog
        (initSoCoreState [(0, .heapRef 0), (1, .ext (.selectionState "Selection" sid))] {} jh3) =
        some (.unit, endSt) ∧
      endSt.heap.setValueCalls = [(hid, "Selection", sid)]) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreHooks1 20 SelectionOverlayKt_SelectionOverlay_6_5_1_invoke_1_prog
        (initSoCoreState [(0, .heapRef 0), (1, .ext (.selectionState "Selection" sid))] {} jh3) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.setValueCalls = [(hid, "Selection", sid)]) := by
  jvm_prove

/-! ### Part 3: `boxLayoutByHandles`, `drawDropPreview`, and `SelectionOverlay` Lambdas (15 methods) -/

theorem selectionOverlay_boxLayoutByHandles_equiv :
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 30 SelectionOverlayKt_boxLayoutByHandles_prog
        (initSoCoreState
          [(0, .ext (.modifier [])),
           (1, .ext (.fn0Offset 0)), (2, .ext (.fn0Offset 0)),
           (3, .ext (.fn0Offset 0)), (4, .ext (.fn0Offset 0))]) =
        some (.ext (.modifier ["layout:REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectionOverlayKt.boxLayoutByHandles$lambda$0:(Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/layout/MeasureScope;Landroidx/compose/ui/layout/Measurable;Landroidx/compose/ui/unit/Constraints;)Landroidx/compose/ui/layout/MeasureResult;"]),
          endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 20 SelectionOverlayKt_boxLayoutByHandles_lambda_0_0_prog
        (initSoCoreState
          [(0, .ext (.placeable 10 10 20 20)), (1, .i64 42), (3, .ext .placementScope)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.lastPlacedPos = some 42) := by
  jvm_prove

/-- Exact concrete verification of `SelectionOverlayKt.boxLayoutByHandles$lambda$0`:
    measures the selection box clamped to `[0, maxWidth] × [0, maxHeight]` across all 4 handles
    and emits a `MeasureResult` spanning `(maxWidth, maxHeight)` with the placement lambda. -/
theorem selectionOverlay_boxLayoutByHandles_lambda_0_equiv :
    -- 4 handles at (10, 20), (50, 20), (10, 80), (50, 80) inside 100×100 constraints
    let oA := soCorePackF32 (Float32.ofBits 1092616192) (Float32.ofBits 1101004800)
    let oB := soCorePackF32 (Float32.ofBits 1112014848) (Float32.ofBits 1101004800)
    let oC := soCorePackF32 (Float32.ofBits 1092616192) (Float32.ofBits 1117782016)
    let oD := soCorePackF32 (Float32.ofBits 1112014848) (Float32.ofBits 1117782016)
    ∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 620 SelectionOverlayKt_boxLayoutByHandles_lambda_0_prog
        (initSoCoreState
          [(0, .ext (.fn0Offset oA)), (1, .ext (.fn0Offset oB)),
           (2, .ext (.fn0Offset oC)), (3, .ext (.fn0Offset oD)),
           (4, .ext .measureScope), (5, .ext .measurable),
           (6, .ext (.boxedConstraints 100 100))]) =
        some (.ext (.measureResult 100 100
          "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectionOverlayKt.boxLayoutByHandles$lambda$0$0:(Landroidx/compose/ui/layout/Placeable;JLandroidx/compose/ui/layout/Placeable$PlacementScope;)Lkotlin/Unit;"),
          endSt) := by
  jvm_prove

theorem selectionOverlay_drawDropPreview_equiv (color : UInt64) (dp dens : Float32) (off bsz : UInt64) :
    let jh0 : Jvm.JvmHeap SoCoreExt :=
      { objects := #[.instance soClsDropPreview
          [("cellState", .ext (.cellState 1 bsz)), ("offset", .i64 off)]] }
    ∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 100 SelectionOverlayKt_drawDropPreview_prog
        (initSoCoreState
          [(0, .ext (.contentDrawScope 0 dens)), (1, .heapRef 0), (2, .f32 dp), (3, .i64 color)]
          {} jh0) = some (.unit, endSt) ∧
      endSt.heap.drawDashedColor = some color ∧
      endSt.heap.drawDashedStroke = some (Jvm.i32ToFloat32 2 * dens) ∧
      endSt.heap.drawDashedPhase = some (Jvm.i32ToFloat32 12 * dens) := by
  jvm_prove

theorem selectionOverlay_state_and_callback_lambdas_equiv (pos : UInt64) (sid : Nat) :
    let hpGet : SoCoreHeap := { mutStateVal := some (.ext (.relBounds pos)) }
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 20 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_4_prog
        (initSoCoreState [(0, .ext (.mutableState 0))] hpGet) =
        some (.ext (.relBounds pos), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 20 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_5_prog
        (initSoCoreState [(0, .ext (.mutableState 0)), (1, .ext (.relBounds pos))]) =
        some (.unit, endSt) ∧
      endSt.heap.lastLayoutBounds = some pos) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreHooks1 25 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_6_0_prog
        (initSoCoreState [(0, .ext (.mutableState 0)), (1, .ext (.relBounds pos))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.lastLayoutBounds = some pos) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 20 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_0_0_prog
        (initSoCoreState
          [(0, .ext (.fn1 "setSelectionSessionState")),
           (1, .ext (.sessionValue "NoSelection" 0)),
           (2, .ext (.sessionValue "Selection" sid))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.fn1Calls = [("setSelectionSessionState", "sv:Selection")]) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 15 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_11_1_0_prog
        (initSoCoreState
          [(0, .ext (.fn1 "getSelectionCellState")),
           (1, .ext (.selectionState "FixedSelectingBox" sid))]) =
        some (.ext (.cellState sid 0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 15 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_11_5_0_prog
        (initSoCoreState
          [(0, .ext (.fn1 "getSelectionCellState")),
           (1, .ext (.selectionState "Selection" sid))]) =
        some (.ext (.cellState sid 0), endSt)) := by
  jvm_prove

theorem selectionOverlay_lambda_2_0_and_8_0_equiv
    (cwTl dropOff bsz pixOff : UInt64) (scaledPx : Float32) :
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 90 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_2_0_prog
        (initSoCoreState
          [(0, .ext (.fn1 "setSelectionSessionState")),
           (1, .ext (.cellWindow cwTl)),
           (2, .f32 scaledPx),
           (3, .ext (.boxedOffset dropOff)),
           (4, .ext (.cellState 7 bsz))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.fn1Calls = [("setSelectionSessionState", "heapRef")]) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 60 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_8_0_prog
        (initSoCoreState [(0, .i64 pixOff), (2, .ext .graphicsLayerScope)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.lastTransX =
        some (-Float32.ofBits (UInt64.ofBitVec (pixOff.toBitVec.sshiftRight 32)).toUInt32) ∧
      endSt.heap.lastTransY =
        some (-Float32.ofBits (pixOff &&& (4294967295 : UInt64)).toUInt32)) := by
  jvm_prove

/-- Exact behavioral verification of `SelectionOverlay_lp7fDWU$lambda$7$0` (border overlay)
    and `$lambda$9$0` (drop preview overlay) across all 3 `CellStateDropState` cases:
    `None`, `ApplicableDropAvailable`, and `DropPreview`. -/
theorem selectionOverlay_draw_lambdas_7_0_and_9_0_equiv
    (color : UInt64) (dp dens : Float32) (pos off bsz : UInt64) :
    let hpNone : SoCoreHeap := { dropStateKind := 0, mutStateVal := some (.ext (.relBounds pos)) }
    let hpAvail : SoCoreHeap := { dropStateKind := 1, mutStateVal := some (.ext (.relBounds pos)) }
    let hpPrev : SoCoreHeap :=
      { dropStateKind := 2, dropPreviewRef := 0, mutStateVal := some (.ext (.relBounds pos)) }
    let jhPrev : Jvm.JvmHeap SoCoreExt :=
      { objects := #[.instance soClsDropPreview
          [("cellState", .ext (.cellState 1 bsz)), ("offset", .i64 off)]] }
    (∃ endSt,
      Jvm.runJvmRes soCoreHooks1 170 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_7_0_prog
        (initSoCoreState
          [(0, .ext .dropHolder), (1, .ext (.windowShape 0)), (2, .i64 color),
           (4, .ext (.mutableState 0)), (5, .ext (.contentDrawScope 0 dens))] hpNone) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.drawContentCount = 1 ∧ endSt.heap.drawPathCount = 0) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreHooks1 170 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_7_0_prog
        (initSoCoreState
          [(0, .ext .dropHolder), (1, .ext (.windowShape 0)), (2, .i64 color),
           (4, .ext (.mutableState 0)), (5, .ext (.contentDrawScope 0 dens))] hpAvail) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.drawContentCount = 1 ∧ endSt.heap.drawPathCount = 1 ∧
      endSt.heap.drawPathColor = some color) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreHooks1 170 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_7_0_prog
        (initSoCoreState
          [(0, .ext .dropHolder), (1, .ext (.windowShape 0)), (2, .i64 color),
           (4, .ext (.mutableState 0)), (5, .ext (.contentDrawScope 0 dens))] hpPrev jhPrev) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.drawContentCount = 1 ∧ endSt.heap.drawPathCount = 1 ∧
      endSt.heap.drawPathColor = some color) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreHooks1 60 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_9_0_prog
        (initSoCoreState
          [(0, .ext .dropHolder), (1, .f32 dp), (2, .i64 color),
           (4, .ext (.contentDrawScope 0 dens))] hpNone) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.drawContentCount = 1 ∧ endSt.heap.drawDashedColor = none) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreHooks1 60 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_9_0_prog
        (initSoCoreState
          [(0, .ext .dropHolder), (1, .f32 dp), (2, .i64 color),
           (4, .ext (.contentDrawScope 0 dens))] hpAvail) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.drawContentCount = 1 ∧ endSt.heap.drawDashedColor = none) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreHooks1 60 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_9_0_prog
        (initSoCoreState
          [(0, .ext .dropHolder), (1, .f32 dp), (2, .i64 color),
           (4, .ext (.contentDrawScope 0 dens))] hpPrev jhPrev) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.drawContentCount = 1 ∧ endSt.heap.drawDashedColor = some color) := by
  jvm_prove

/-- Exact classification theorem for `SelectionOverlay_lp7fDWU$lambda$10$0` (`AnimatedContent`
    `contentKey`): maps `NoSelection ↦ (0, preLocalSessionId)`, both `SelectingBox` variants
    `↦ (1, preLocalSessionId)`, and `Selection ↦ (2, preLocalSessionId)`. -/
theorem selectionOverlay_contentKey_lambda_10_0_equiv (uid sid : Nat) :
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 55 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_10_0_prog
        (initSoCoreState [(0, .ext (.pair (.sessionValue "NoSelection" 0) (.uuid uid)))]) =
        some (.pair (.boxedInt 0) (.ext (.uuid uid)), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 55 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_10_0_prog
        (initSoCoreState [(0, .ext (.pair (.sessionValue "FixedSelectingBox" sid) (.uuid uid)))]) =
        some (.pair (.boxedInt 1) (.ext (.uuid uid)), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 55 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_10_0_prog
        (initSoCoreState [(0, .ext (.pair (.sessionValue "TransientSelectingBox" sid) (.uuid uid)))]) =
        some (.pair (.boxedInt 1) (.ext (.uuid uid)), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 55 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_10_0_prog
        (initSoCoreState [(0, .ext (.pair (.sessionValue "Selection" sid) (.uuid uid)))]) =
        some (.pair (.boxedInt 2) (.ext (.uuid uid)), endSt)) := by
  jvm_prove

/-- **Combined Touch ↔ Render & Selection Handle Dragging Theorem
    (`touch_crop_render_and_handle_drag_correspondence`)**:
    Unites ALL FOUR real lifted JVM bytecode components in `:ui-cells`:
    1. `CellWindowKt.getSelectedCellState` (exact 1×1 cell crop),
    2. `CanvasNonInteractableCellsKt` + `SKSLNonInteractableCellsKt` (`LeanDisplay` pixel rendering),
    3. `UiCells.Model.cellTileAtPixel` (floor-division pixel-to-cell tile inverse), and
    4. `SelectionOverlayKt.isDraggingOrAnimating` (exact handle drag/animation state predicate).

    Proves simultaneously that tapped pixels map to the exact rendered & cropped cell AND that
    `SelectionOverlayKt.isDraggingOrAnimating` returns `true` iff the handle's `requireOffset()`
    differs from its anchor's `positionOf(currentValue)`. -/
theorem touch_crop_render_and_handle_drag_correspondence
    (q : CellDispQuantizer) (spec : ComposeJvm.Display.CellGridRenderSpec)
    (hwf : spec.WellFormed)
    (hEvenParity : (spec.cellSizePx - spec.sizePx) % 2 = 0)
    (cells : Int → Int → Bool)
    (aliveColor deadColor : UInt64) (cwL cwT : UInt32)
    (cellPx sf cf : Float32) (vpSize pixelOff : UInt64)
    (hq : CellDispExactQuantizer q spec aliveColor deadColor cellPx sf cf vpSize pixelOff)
    (hw32 : spec.windowW < 2 ^ 32) (hh32 : spec.windowH < 2 ^ 32)
    (hLen32 : (cellDispAliveCoords spec.windowW spec.windowH cells).length < 2 ^ 32)
    (cx cy : Nat) (hcx : cx < spec.windowW) (hcy : cy < spec.windowH)
    (cellX cellY : Int32)
    (hCellX : cellX.toInt = cwL.toInt32.toInt + (cx : Int))
    (hCellY : cellY.toInt = cwT.toInt32.toInt + (cy : Int))
    (hCellXBounds : (-2147483648 : Int) ≤ cellX.toInt ∧ cellX.toInt + 2 ≤ 2147483647)
    (hCellYBounds : (-2147483648 : Int) ≤ cellY.toInt ∧ cellY.toInt + 2 ≤ 2147483647)
    (handleAnchorPos handleCurrentOffset : UInt64) :
    (∃ endSt,
      Jvm.runJvmRes soCoreBaseHooks 25 SelectionOverlayKt_isDraggingOrAnimating_prog
        (initSoCoreState [(0, .ext (.draggableState handleAnchorPos handleCurrentOffset 0))]) =
        some (.i32 (if handleAnchorPos != handleCurrentOffset then 1 else 0), endSt)) ∧
    (∀ px py : Int, (spec.tileRect cx cy).containsPoint px py →
      UiCells.Model.cellTileAtPixel 0 spec.cellSizePx (px - spec.originX) = cx ∧
      UiCells.Model.cellTileAtPixel 0 spec.cellSizePx (py - spec.originY) = cy) ∧
    (∃ cropped cropEndSt canvasEndSt skslCacheEndSt skslDrawEndSt,
      let cwR := cwL + UInt32.ofNat spec.windowW
      let cwB := cwT + UInt32.ofNat spec.windowH
      let coords := cellDispAliveCoords spec.windowW spec.windowH cells
      let board : List ComposeLife.Algorithm.Model.Coord := coords.map fun (x, y) =>
        (cwL.toInt32.toInt + (x : Int), cwT.toInt32.toInt + (y : Int))
      let maskCoords := coords.map fun (x, y) => (UInt32.ofNat x, UInt32.ofNat y)
      let canvasInitHp : CellDispHeap :=
        { user :=
          { canvasOriginX := spec.originX
            canvasOriginY := spec.originY
            canvasWindowRect := spec.windowRect
            aliveCells := cellDispAliveIntOffsets cwL cwT spec.windowW spec.windowH cells } }
      let skslInitHp : CellDispHeap :=
        { user :=
          { aliveCells := cellDispAliveIntOffsets cwL cwT spec.windowW spec.windowH cells } }
      let cropJh0 : Jvm.JvmHeap CwDataExt :=
        { objects := #[.instance
            "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox"
            [("topLeft", .i64 (cwPackIntOffset cellX cellY)),
             ("width", .i32 1),
             ("height", .i32 1)]] }
      Jvm.runJvmRes cwDataHooks1 120 CellWindowKt_getSelectedCellState_prog
        (initCwDataState [(0, .ext (.cellState board)), (1, .heapRef 0)] {} cropJh0) =
          some (.ext (.cellState cropped), cropEndSt) ∧
      Jvm.runJvmRes (cellDispCanvasHooks q) 30
        CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_2_0_prog
        (ComposeJvm.initComposeState
          [(0, .ext (.user (.handle "GameState" 0))),
           (1, .i64 aliveColor), (3, .i64 deadColor),
           (5, .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))),
           (6, .f32 cellPx),
           (7, .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0))),
           (8, .ext .drawScope)]
          canvasInitHp) = some (.ext .unitObj, canvasEndSt) ∧
      Jvm.runJvmRes (cellDispSkslHooks q) (220 + 50 * coords.length)
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog
        (ComposeJvm.initComposeState
          [(0, .ext (.user (.handle "RuntimeShaderBuilder" 1))),
           (1, .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0))),
           (2, .i64 aliveColor), (4, .i64 deadColor),
           (6, .ext (.user (.u32Quad "CellWindow" cwL cwT cwR cwB))),
           (7, .i64 pixelOff), (9, .f32 cellPx),
           (10, .ext (.user (.u32Quad "SkiaBitmap" (cwR - cwL) (cwB - cwT) 0 0))),
           (11, .ext (.user (.handle "GameState" 0))),
           (12, .ext (.user (.boxedI64 "CacheDrawScope" vpSize)))]
          skslInitHp) =
        some (.ext (.user (.tagged "DrawResult"
          "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt.SKSLNonInteractableCells_LZQHP4Q$lambda$4$0$1:(Landroidx/compose/ui/graphics/ShaderBrush;Landroidx/compose/ui/graphics/drawscope/ContentDrawScope;)Lkotlin/Unit;")),
          skslCacheEndSt) ∧
      Jvm.runJvmRes (cellDispSkslHooks q) 30
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_1_prog
        (ComposeJvm.initComposeState
          [(0, .ext (.user (.shaderBrush spec maskCoords))),
           (1, .ext (.user (.sentinel "ContentDrawScope")))]) =
        some (.ext .unitObj, skslDrawEndSt) ∧
      ComposeLife.Algorithm.Model.gridOfCells cropped (cellX.toInt, cellY.toInt) = cells cx cy ∧
      (ComposeLife.Algorithm.Model.gridOfCells cropped (cellX.toInt, cellY.toInt) = true →
        let sr := spec.shapeRect cx cy
        let px := sr.left + spec.sizePx / 2
        let py := sr.top + spec.sizePx / 2
        ComposeJvm.Display.evalDrawCmds px py spec.deadColor canvasEndSt.heap.user.displayCmds = spec.aliveColor ∧
        ComposeJvm.Display.evalDrawCmds px py spec.deadColor skslDrawEndSt.heap.user.displayCmds = spec.aliveColor)) := by
  have hDrag := selectionOverlay_isDraggingOrAnimating_equiv handleAnchorPos handleCurrentOffset 0
  have ⟨cropped, cropEndSt, canvasEndSt, skslCacheEndSt, skslDrawEndSt,
        hCropRun, hCanvasRun, hSkslCacheRun, hSkslDrawRun, hTouch, hCropAt, _, hAlive, _⟩ :=
    touch_crop_matches_rendered_cell q spec hwf hEvenParity cells aliveColor deadColor cwL cwT cellPx sf cf
      vpSize pixelOff hq hw32 hh32 hLen32 cx cy hcx hcy cellX cellY hCellX hCellY
      hCellXBounds hCellYBounds
  exact ⟨hDrag, hTouch, cropped, cropEndSt, canvasEndSt, skslCacheEndSt, skslDrawEndSt,
    hCropRun, hCanvasRun, hSkslCacheRun, hSkslDrawRun, hCropAt, hAlive⟩

end UiCells.KotlinJvmVerification

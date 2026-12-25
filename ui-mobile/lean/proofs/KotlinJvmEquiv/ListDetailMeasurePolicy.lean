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

import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiMobile.KotlinJvmVerification

open UiMobile.KotlinJvmBytecode

set_option maxRecDepth 8000

/-! ### Self-Contained Semantics & Hooks for `ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1` (3 programs) -/

private abbrev ldmpClsPolicy : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1"
private abbrev ldmpClsAnchors : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ContinuousDraggableAnchors"

/-- Layout keys for `ListAndDetailLayoutTypes`. -/
inductive LdmpLayoutType where
  | startInsets
  | endInsets
  | list
  | detail
  | divider
  deriving DecidableEq, Repr, Inhabited

/-- Domain extension values for `ListDetailPaneScaffold` measure policy verification. -/
inductive LdmpExt where
  | unitObj
  | layoutType (t : LdmpLayoutType)
  | measureScope (density : Float32)
  | placementScope
  | measurableMap
  | measurable (t : LdmpLayoutType)
  | placeable (t : LdmpLayoutType) (width : UInt32) (constraints : UInt64)
  | draggableState (targetVal : Float32) (offset : Float32)
  | boxedFloat (v : Float32)
  | placementLambda (draggableWidth : Float32) (minPaneWidthPx : Float32) (constraints : UInt64)
  | measureResult (width : UInt32) (height : UInt32) (lambda : Jvm.JvmVal LdmpExt)
  deriving Inhabited

abbrev LdmpVal := Jvm.JvmVal LdmpExt

/-- Domain heap tracking constraints, measured widths, anchor updates, and placements. -/
structure LdmpHeap where
  maxWidthOf : UInt64 → UInt32 := fun c => (c >>> 32).toUInt32
  maxHeightOf : UInt64 → UInt32 := fun c => c.toUInt32
  copyConstraints : UInt64 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 :=
    fun c minW maxW _minH _maxH mask =>
      let effMaxW := if (mask &&& 2) != 0 then (c >>> 32).toUInt32 else maxW
      let effMinW := if (mask &&& 1) != 0 then 0 else minW
      let _ := effMinW
      (effMaxW.toUInt64 <<< 32) ||| (c &&& 0xffffffff)
  measureWidth : LdmpLayoutType → UInt64 → UInt32 := fun _ c => (c >>> 32).toUInt32
  closestAnchorVal : Option Float32 := some (Float32.ofBits 0x3f000000)
  roundToIntFn : Float32 → UInt32 := fun _ => 100
  updatedAnchors : Option (Float32 × Float32) := none
  placements : List (LdmpLayoutType × UInt32 × UInt32) := []
  deriving Inhabited

abbrev LdmpState := Jvm.JvmState LdmpExt LdmpHeap

def ldmpInitState (slots : List (Nat × LdmpVal))
    (hp : LdmpHeap := {}) (jh : Jvm.JvmHeap LdmpExt := {}) : LdmpState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def ldmpIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/ui/mobile/component/ContinuousDraggableAnchors",
      "androidx/compose/foundation/gestures/DraggableAnchors" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def ldmpCheckCast (cls : String) (v : LdmpVal) : Option LdmpVal :=
  match cls, v with
  | "androidx/compose/ui/layout/Measurable", .ext (.measurable _) => some v
  | "java/lang/Number", .ext (.boxedFloat _) => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def ldmpCoerceAtLeast (x minVal : Float32) : Float32 :=
  if x < minVal then minVal else x

/-- JVM hooks for `ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1`. -/
def ldmpHooks : Jvm.JvmHooks LdmpExt LdmpHeap where
  isSubtypeOf := ldmpIsSubtypeOf
  checkCast := ldmpCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$StartInsets", "INSTANCE" =>
      some (.ext (.layoutType .startInsets))
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$EndInsets", "INSTANCE" =>
      some (.ext (.layoutType .endInsets))
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$List", "INSTANCE" =>
      some (.ext (.layoutType .list))
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$Detail", "INSTANCE" =>
      some (.ext (.layoutType .detail))
    | "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes$Divider", "INSTANCE" =>
      some (.ext (.layoutType .divider))
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      match st.stack with
      | .ext .measurableMap :: .i64 c :: .f32 minPx :: .ext (.placeable .startInsets _ _) ::
          .ext (.draggableState _ _) :: .f32 dragW :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.placementLambda dragW minPx c) :: rest })
      | _ => .inr none
    else .inr none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/ui/mobile/component/ContinuousDraggableAnchors",
        "<init>", "(FF)V", .f32 maxV :: .f32 minV :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr
        (.instance ldmpClsAnchors [("min", .f32 minV), ("max", .f32 maxV)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance cls [("message", .str msg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/collections/MapsKt", "getValue", "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.layoutType t) :: .ext .measurableMap :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.measurable t) :: rest })
    | "androidx/compose/ui/unit/Constraints", "copy-Zbe2FdA$default", "(JIIIIILjava/lang/Object;)J",
        _default :: maskV :: maxHV :: minHV :: maxWV :: minWV :: .i64 c :: rest =>
      match minWV.asI32?, maxWV.asI32?, minHV.asI32?, maxHV.asI32?, maskV.asI32? with
      | some minW, some maxW, some minH, some maxH, some mask =>
        let c' := st.heap.copyConstraints c minW maxW minH maxH mask
        .inl (some { st with pc := st.pc + 1, stack := .i64 c' :: rest })
      | _, _, _, _, _ => .inr none
    | "androidx/compose/ui/unit/Constraints", "getMaxWidth-impl", "(J)I", .i64 c :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.maxWidthOf c) :: rest })
    | "androidx/compose/ui/unit/Constraints", "getMaxHeight-impl", "(J)I", .i64 c :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.maxHeightOf c) :: rest })
    | "androidx/compose/ui/layout/MeasureScope", "layout$default",
        "(Landroidx/compose/ui/layout/MeasureScope;IILjava/util/Map;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Landroidx/compose/ui/layout/MeasureResult;",
        _default :: _mask :: lam :: _align :: hV :: wV :: .ext (.measureScope _) :: rest =>
      match wV.asI32?, hV.asI32? with
      | some w, some h =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.measureResult w h lam) :: rest })
      | _, _ => .inr none
    | "kotlin/ranges/RangesKt", "coerceAtLeast", "(FF)F", .f32 minV :: .f32 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 (ldmpCoerceAtLeast x minV) :: rest })
    | "kotlin/math/MathKt", "roundToInt", "(F)I", .f32 f :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.roundToIntFn f) :: rest })
    | "androidx/compose/ui/layout/Placeable$PlacementScope", "placeRelative$default",
        "(Landroidx/compose/ui/layout/Placeable$PlacementScope;Landroidx/compose/ui/layout/Placeable;IIFILjava/lang/Object;)V",
        _default :: _mask :: _z :: yV :: xV :: .ext (.placeable t _ _) :: .ext .placementScope :: rest =>
      match xV.asI32?, yV.asI32? with
      | some x, some y =>
        let hp' := { st.heap with placements := st.heap.placements ++ [(t, x, y)] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/layout/Placeable", "getWidth", "()I",
        .ext (.placeable _ w _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
    | "androidx/compose/foundation/gestures/AnchoredDraggableState", "getTargetValue", "()Ljava/lang/Object;",
        .ext (.draggableState tv _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat tv) :: rest })
    | "androidx/compose/foundation/gestures/AnchoredDraggableState", "updateAnchors",
        "(Landroidx/compose/foundation/gestures/DraggableAnchors;Ljava/lang/Object;)V",
        _tv :: anchorsRef :: .ext (.draggableState _ _) :: rest =>
      match st.jvmHeap.readField? anchorsRef "min", st.jvmHeap.readField? anchorsRef "max" with
      | some (.f32 mn), some (.f32 mx) =>
        let hp' := { st.heap with updatedAnchors := some (mn, mx) }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "androidx/compose/foundation/gestures/AnchoredDraggableState", "getAnchors",
        "()Landroidx/compose/foundation/gestures/DraggableAnchors;",
        .ext (.draggableState _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .heapRef 0 :: rest })
    | "androidx/compose/foundation/gestures/AnchoredDraggableState", "requireOffset", "()F",
        .ext (.draggableState _ off) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 off :: rest })
    | "java/lang/Number", "floatValue", "()F", .ext (.boxedFloat f) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
    | "java/lang/Object", "toString", "()Ljava/lang/String;", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/layout/Measurable", "measure-BRTryo0", "(J)Landroidx/compose/ui/layout/Placeable;",
        .i64 c :: .ext (.measurable t) :: rest =>
      let w := st.heap.measureWidth t c
      .inl (some { st with pc := st.pc + 1, stack := .ext (.placeable t w c) :: rest })
    | "androidx/compose/ui/layout/MeasureScope", "toPx-0680j_4", "(F)F",
        .f32 dp :: .ext (.measureScope d) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 (dp * d) :: rest })
    | "androidx/compose/foundation/gestures/DraggableAnchors", "closestAnchor", "(F)Ljava/lang/Object;",
        .f32 _ :: .heapRef _ :: rest =>
      let ret := match st.heap.closestAnchorVal with
        | some v => .ext (.boxedFloat v)
        | none => .null
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
    | _, _, _, _ => .inr none

/-! ### Proofs for All 3 `ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1` Programs -/

theorem listDetailMeasurePolicy_init_equiv (minPaneWidth targetVal offset : Float32) (hp : LdmpHeap) :
    let jh0 : Jvm.JvmHeap LdmpExt := { objects := #[.instance ldmpClsPolicy []] }
    ∃ endSt,
      Jvm.runJvmRes ldmpHooks 15 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_init_prog
        (ldmpInitState
          [(0, .heapRef 0), (1, .f32 minPaneWidth), (2, .ext (.draggableState targetVal offset))]
          hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$minPaneWidth" = some (.f32 minPaneWidth) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$anchoredDraggableState" =
        some (.ext (.draggableState targetVal offset)) := by
  jvm_prove

theorem listDetailMeasurePolicy_measure_equiv
    (minPaneWidth density targetVal offset : Float32) (constraints : UInt64) (hp : LdmpHeap) :
    let jh0 : Jvm.JvmHeap LdmpExt :=
      { objects := #[.instance ldmpClsPolicy
          [("$minPaneWidth", .f32 minPaneWidth),
           ("$anchoredDraggableState", .ext (.draggableState targetVal offset))]] }
    let startC := hp.copyConstraints constraints 0 0 0 0 14
    let startW := hp.measureWidth .startInsets startC
    let endW := hp.measureWidth .endInsets startC
    let maxW := hp.maxWidthOf constraints
    let maxH := hp.maxHeightOf constraints
    let minPx := minPaneWidth * density
    let dragW := Jvm.i32ToFloat32 (maxW - startW - endW) - minPx * Jvm.i32ToFloat32 2
    ∃ endSt,
      Jvm.runJvmRes ldmpHooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_prog
        (ldmpInitState
          [(0, .heapRef 0), (1, .ext (.measureScope density)),
           (2, .ext .measurableMap), (3, .i64 constraints)]
          hp jh0) =
        some (.ext (.measureResult maxW maxH (.ext (.placementLambda dragW minPx constraints))), endSt) := by
  jvm_prove

theorem listDetailMeasurePolicy_placement_lambda_equiv
    (dragW minPx targetVal offset anchorFrac : Float32)
    (startW listW dividerW : UInt32) (constraints : UInt64) (hp : LdmpHeap) :
    let hp0 : LdmpHeap :=
      { hp with
        closestAnchorVal := some anchorFrac
        roundToIntFn := fun _ => listW
        measureWidth := fun t c =>
          match t with
          | .divider => dividerW
          | _ => hp.measureWidth t c }
    ∃ endSt,
      Jvm.runJvmRes ldmpHooks 140
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_3p2s80s_lambda_0_prog
        (ldmpInitState
          [(0, .f32 dragW),
           (1, .ext (.draggableState targetVal offset)),
           (2, .ext (.placeable .startInsets startW constraints)),
           (3, .f32 minPx),
           (4, .i64 constraints),
           (6, .ext .measurableMap),
           (7, .ext .placementScope)]
          hp0 {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.updatedAnchors = some (Float32.ofBits 0, ldmpCoerceAtLeast dragW (Float32.ofBits 0)) ∧
      endSt.heap.placements =
        hp.placements ++
          [(.list, 0, 0),
           (.detail, listW, 0),
           (.divider, listW - UInt32.ofBitVec (dividerW.toBitVec.sdiv (2 : UInt32).toBitVec), 0)] := by
  have hAssoc :
      hp.placements ++
          [(.list, 0, 0),
           (.detail, listW, 0),
           (.divider, listW - UInt32.ofBitVec (dividerW.toBitVec.sdiv (2 : UInt32).toBitVec), 0)] =
        ((hp.placements ++ [(.list, 0, 0)]) ++ [(.detail, listW, 0)]) ++
          [(.divider, listW - UInt32.ofBitVec (dividerW.toBitVec.sdiv (2 : UInt32).toBitVec), 0)] := by
    simp
  rw [hAssoc]
  jvm_prove

end UiMobile.KotlinJvmVerification

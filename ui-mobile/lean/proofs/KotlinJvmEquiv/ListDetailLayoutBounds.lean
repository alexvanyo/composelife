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

import ComposeLayout
import Jvm.Proofs
import Jvm.Semantics
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiMobile.KotlinJvmVerification

open UiMobile.KotlinJvmBytecode
open ComposeJvm.Layout

set_option maxRecDepth 8000

/-!
# Layout Bounds & Hit-Testing Verification for `ListDetailPaneScaffold`

Executes the real lifted JVM bytecode of
`ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1.measure-3p2s80s` and its placement lambda
`measure_3p2s80s$lambda$0` against `ComposeJvm.Layout` (`LayoutRect`, `PlacedNode`, `hitTest`,
`TextMetricsOracle`, `ValidTextMetrics`) to prove symbolic geometry, containment, horizontal
coverage, clean pointer hit-test routing, and parametric text bounds invariants for all valid
`(windowW, windowH, dividerW, dragOffset)`.
-/

private abbrev ldBoundsClsPolicy : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1"
private abbrev ldBoundsClsAnchors : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ContinuousDraggableAnchors"

/-- Layout keys for `ListAndDetailLayoutTypes`. -/
inductive LdBoundsLayoutType where
  | startInsets
  | endInsets
  | list
  | detail
  | divider
  deriving DecidableEq, Repr, Inhabited

/-- Canonical `PlacedNode` tag for each `ListAndDetailLayoutTypes` slot. -/
def ldBoundsTag : LdBoundsLayoutType → String
  | .startInsets => "StartInsets"
  | .endInsets => "EndInsets"
  | .list => "List"
  | .detail => "Detail"
  | .divider => "Divider"

/-- Domain extension values for `ListDetailPaneScaffold` layout-bounds verification. -/
inductive LdBoundsExt where
  | unitObj
  | layoutType (t : LdBoundsLayoutType)
  | measureScope (density : Float32)
  | placementScope
  | measurableMap
  | measurable (t : LdBoundsLayoutType)
  | placeable (t : LdBoundsLayoutType) (width : UInt32) (height : UInt32) (constraints : UInt64)
  | draggableState (targetVal : Float32) (offset : Float32)
  | boxedFloat (v : Float32)
  | placementLambda (draggableWidth : Float32) (targetVal : Float32) (offset : Float32)
      (startW : UInt32) (minPaneWidthPx : Float32) (constraints : UInt64)
  | measureResult (width : UInt32) (height : UInt32) (lambda : Jvm.JvmVal LdBoundsExt)
  deriving Inhabited

abbrev LdBoundsVal := Jvm.JvmVal LdBoundsExt

/-- Pack `(maxWidth, maxHeight)` into a Compose `Constraints` `UInt64` representation. -/
def ldBoundsPackConstraints (w h : UInt32) : UInt64 :=
  (w.toUInt64 <<< 32) ||| h.toUInt64

/-- Domain heap tracking measured child sizes and `ComposeJvm.Layout.PlacedNode` records emitted
    by `Placeable$PlacementScope.placeRelative$default`. -/
structure LdBoundsHeap where
  maxWidthOf : UInt64 → UInt32 := fun c => (c >>> 32).toUInt32
  maxHeightOf : UInt64 → UInt32 := fun c => c.toUInt32
  copyConstraints : UInt64 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 :=
    fun c _minW maxW _minH _maxH mask =>
      let effMaxW := if (mask &&& 2) != 0 then (c >>> 32).toUInt32 else maxW
      (effMaxW.toUInt64 <<< 32) ||| (c &&& 0xffffffff)
  measureSize : LdBoundsLayoutType → UInt64 → UInt32 × UInt32 :=
    fun _ c => ((c >>> 32).toUInt32, c.toUInt32)
  closestAnchorVal : Option Float32 := some (Float32.ofBits 0x3f000000)
  roundToIntFn : Float32 → UInt32 := fun _ => 100
  updatedAnchors : Option (Float32 × Float32) := none
  placedNodes : List PlacedNode := []
  deriving Inhabited

abbrev LdBoundsState := Jvm.JvmState LdBoundsExt LdBoundsHeap

def ldBoundsInitState (slots : List (Nat × LdBoundsVal))
    (hp : LdBoundsHeap := {}) (jh : Jvm.JvmHeap LdBoundsExt := {}) : LdBoundsState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def ldBoundsIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/ui/mobile/component/ContinuousDraggableAnchors",
      "androidx/compose/foundation/gestures/DraggableAnchors" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def ldBoundsCheckCast (cls : String) (v : LdBoundsVal) : Option LdBoundsVal :=
  match cls, v with
  | "androidx/compose/ui/layout/Measurable", .ext (.measurable _) => some v
  | "java/lang/Number", .ext (.boxedFloat _) => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def ldBoundsCoerceAtLeast (x minVal : Float32) : Float32 :=
  if x < minVal then minVal else x

/-- JVM hooks for `ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1` capturing full
    `ComposeJvm.Layout.PlacedNode` bounding rectangles on every `placeRelative` call. -/
def ldBoundsHooks : Jvm.JvmHooks LdBoundsExt LdBoundsHeap where
  isSubtypeOf := ldBoundsIsSubtypeOf
  checkCast := ldBoundsCheckCast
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
      | .ext .measurableMap :: .i64 c :: .f32 minPx :: .ext (.placeable .startInsets startW _ _) ::
          .ext (.draggableState tv off) :: .f32 dragW :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.placementLambda dragW tv off startW minPx c) :: rest
        })
      | _ => .inr none
    else .inr none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/ui/mobile/component/ContinuousDraggableAnchors",
        "<init>", "(FF)V", .f32 maxV :: .f32 minV :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr
        (.instance ldBoundsClsAnchors [("min", .f32 minV), ("max", .f32 maxV)])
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
      .inl (some { st with pc := st.pc + 1, stack := .f32 (ldBoundsCoerceAtLeast x minV) :: rest })
    | "kotlin/math/MathKt", "roundToInt", "(F)I", .f32 f :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.roundToIntFn f) :: rest })
    | "androidx/compose/ui/layout/Placeable$PlacementScope", "placeRelative$default",
        "(Landroidx/compose/ui/layout/Placeable$PlacementScope;Landroidx/compose/ui/layout/Placeable;IIFILjava/lang/Object;)V",
        _default :: _mask :: _z :: yV :: xV :: .ext (.placeable t w h _) :: .ext .placementScope :: rest =>
      match xV.asI32?, yV.asI32? with
      | some x, some y =>
        let node : PlacedNode :=
          { tag := ldBoundsTag t
            boundsInRoot := LayoutRect.ofOriginSize
              { x := (x.toNat : Int), y := (y.toNat : Int) }
              { width := (w.toNat : Int), height := (h.toNat : Int) }
            zIndex := 0 }
        let hp' := { st.heap with placedNodes := st.heap.placedNodes ++ [node] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/layout/Placeable", "getWidth", "()I",
        .ext (.placeable _ w _ _) :: rest =>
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
      let (w, h) := st.heap.measureSize t c
      .inl (some { st with pc := st.pc + 1, stack := .ext (.placeable t w h c) :: rest })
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

/-! ### Bit-Exact `Constraints` Packing & `UInt32` Arithmetic Helpers -/

private theorem ldBounds_pack_maxWidth (w h : UInt32) :
    ((ldBoundsPackConstraints w h) >>> 32).toUInt32 = w := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  have h1 : 32 + i < 64 := by omega
  have h2 : ¬ (32 + i < 32) := by omega
  have h3 : i < 64 := by omega
  simp [ldBoundsPackConstraints, h1, h2, h3, hi]

private theorem ldBounds_pack_maxHeight (w h : UInt32) :
    (ldBoundsPackConstraints w h).toUInt32 = h := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simp [ldBoundsPackConstraints]

private theorem ldBounds_pack_and_low32 (w h : UInt32) :
    (ldBoundsPackConstraints w h &&& 0xffffffff) = h.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  have h2 : (4294967295#64).toNat = 2 ^ 32 - 1 := by decide
  by_cases hlt : i < 32
  · have hmask : (4294967295#64)[i] = true := by
      rw [BitVec.getElem_eq_testBit_toNat, h2, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hlt
    simp [ldBoundsPackConstraints, hlt, hmask]
  · have hmask : (4294967295#64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, h2, Nat.testBit_two_pow_sub_one]
      exact decide_eq_false hlt
    have hlsb : h.toBitVec.getLsbD i = false := by
      change h.toBitVec.toNat.testBit i = false
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le h.toBitVec.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [ldBoundsPackConstraints, hlt, hmask, hlsb]

private theorem ldBounds_copy_mask12 (w h newW : UInt32) :
    ({} : LdBoundsHeap).copyConstraints (ldBoundsPackConstraints w h) newW newW 0 0 12 =
      ldBoundsPackConstraints newW h := by
  change (if ((12 : UInt32) &&& 2) != 0 then ((ldBoundsPackConstraints w h) >>> 32).toUInt32 else newW).toUInt64 <<< 32 |||
    (ldBoundsPackConstraints w h &&& 0xffffffff) = ldBoundsPackConstraints newW h
  have hmask : (((12 : UInt32) &&& 2) != 0) = false := by decide
  rw [hmask]
  simp only [Bool.false_eq_true, ↓reduceIte, ldBounds_pack_and_low32]
  rfl

private theorem ldBounds_u32_toNat_ofNat (n : Nat) (h : n < 2147483648) :
    (UInt32.ofNat n).toNat = n := by
  change n % 2 ^ 32 = n
  exact Nat.mod_eq_of_lt (by omega)

private theorem ldBounds_u32_sub_toNat (a b : Nat) (hle : b ≤ a) (ha : a < 2147483648) :
    ((UInt32.ofNat a) - (UInt32.ofNat b)).toNat = a - b := by
  rw [UInt32.toNat_sub_of_le]
  · rw [ldBounds_u32_toNat_ofNat a ha, ldBounds_u32_toNat_ofNat b (by omega)]
  · change (UInt32.ofNat b).toNat ≤ (UInt32.ofNat a).toNat
    rw [ldBounds_u32_toNat_ofNat a ha, ldBounds_u32_toNat_ofNat b (by omega)]
    exact hle

private theorem ldBounds_u32_sdiv2_toNat (d : Nat) (hd : d < 2147483648) :
    (UInt32.ofBitVec ((UInt32.ofNat d).toBitVec.sdiv (2 : UInt32).toBitVec)).toNat = d / 2 := by
  have hmsb_d : (UInt32.ofNat d).toBitVec.msb = false := by
    rw [BitVec.msb_eq_decide]
    have hlt : (UInt32.ofNat d).toBitVec.toNat < 2 ^ 31 := by
      change (UInt32.ofNat d).toNat < 2 ^ 31
      rw [ldBounds_u32_toNat_ofNat d hd]
      omega
    exact decide_eq_false (by omega)
  have hmsb_2 : (2 : UInt32).toBitVec.msb = false := by decide
  change ((UInt32.ofNat d).toBitVec.sdiv (2 : UInt32).toBitVec).toNat = d / 2
  rw [BitVec.sdiv, hmsb_d, hmsb_2]
  change (UInt32.ofNat d).toNat / 2 = d / 2
  rw [ldBounds_u32_toNat_ofNat d hd]

/-! ### Real Lifted Bytecode Execution Theorems -/

/-- Valid geometric parameters for `ListDetailPaneScaffold`: positive screen dimensions fitting
    in signed 32-bit integers, non-negative divider width fitting within the screen, and divider
    split position `dragOffset` keeping the centered divider handle within `[0, windowW]`. -/
structure LdBoundsValidParams (windowW windowH dividerW dragOffset : Int) : Prop where
  windowW_pos : 0 < windowW
  windowH_pos : 0 < windowH
  windowW_i32 : windowW < 2147483648
  windowH_i32 : windowH < 2147483648
  dividerW_nonneg : 0 ≤ dividerW
  dividerW_le_windowW : dividerW ≤ windowW
  dragOffset_ge_halfDiv : dividerW / 2 ≤ dragOffset
  dragOffset_le_max : dragOffset + (dividerW - dividerW / 2) ≤ windowW

/-- Concrete `LdBoundsHeap` matching `ListDetailPaneScaffold`'s child measurements:
    `StartInsets` measures to `(startW, windowH)`, `EndInsets` to `(endW, windowH)`,
    `List` and `Detail` measure to their exact `copy(minWidth = paneW, maxWidth = paneW)` bounds,
    and `Divider` measures to `(dividerW, windowH)`. -/
def ldBoundsMakeHeap (startW endW dividerW listW : UInt32) (anchorFrac : Float32) : LdBoundsHeap :=
  { closestAnchorVal := some anchorFrac
    roundToIntFn := fun _ => listW
    measureSize := fun t c =>
      match t with
      | .startInsets => (startW, c.toUInt32)
      | .endInsets => (endW, c.toUInt32)
      | .divider => (dividerW, c.toUInt32)
      | .list => ((c >>> 32).toUInt32, c.toUInt32)
      | .detail => ((c >>> 32).toUInt32, c.toUInt32) }

private theorem ldBounds_measure_raw
    (minPaneWidth density targetVal offset anchorFrac : Float32)
    (startW endW dividerW listW wU hU : UInt32) :
    let hp := ldBoundsMakeHeap startW endW dividerW listW anchorFrac
    let c := ldBoundsPackConstraints wU hU
    let jh0 : Jvm.JvmHeap LdBoundsExt :=
      { objects := #[.instance ldBoundsClsPolicy
          [("$minPaneWidth", .f32 minPaneWidth),
           ("$anchoredDraggableState", .ext (.draggableState targetVal offset))]] }
    let maxW := hp.maxWidthOf c
    let maxH := hp.maxHeightOf c
    let minPx := minPaneWidth * density
    let dragW := Jvm.i32ToFloat32 (maxW - startW - endW) - minPx * Jvm.i32ToFloat32 2
    ∃ endSt,
      Jvm.runJvmRes ldBoundsHooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_prog
        (ldBoundsInitState
          [(0, .heapRef 0), (1, .ext (.measureScope density)),
           (2, .ext .measurableMap), (3, .i64 c)]
          hp jh0) =
        some (.ext (.measureResult maxW maxH
          (.ext (.placementLambda dragW targetVal offset startW minPx c))), endSt) := by
  jvm_prove

private theorem ldBounds_placement_raw
    (dragW minPx targetVal offset anchorFrac : Float32)
    (startW endW dividerW listW wU hU : UInt32) :
    let hp := ldBoundsMakeHeap startW endW dividerW listW anchorFrac
    let c := ldBoundsPackConstraints wU hU
    let maxW := hp.maxWidthOf c
    let detailW := maxW - listW
    let listC := hp.copyConstraints c listW listW 0 0 12
    let detailC := hp.copyConstraints c detailW detailW 0 0 12
    let listNode : PlacedNode :=
      { tag := "List"
        boundsInRoot := LayoutRect.ofOriginSize
          { x := ((0 : UInt32).toNat : Int), y := ((0 : UInt32).toNat : Int) }
          { width := (((listC >>> 32).toUInt32).toNat : Int), height := ((listC.toUInt32).toNat : Int) }
        zIndex := 0 }
    let detailNode : PlacedNode :=
      { tag := "Detail"
        boundsInRoot := LayoutRect.ofOriginSize
          { x := (listW.toNat : Int), y := ((0 : UInt32).toNat : Int) }
          { width := (((detailC >>> 32).toUInt32).toNat : Int), height := ((detailC.toUInt32).toNat : Int) }
        zIndex := 0 }
    let divX : UInt32 := listW - UInt32.ofBitVec (dividerW.toBitVec.sdiv (2 : UInt32).toBitVec)
    let dividerNode : PlacedNode :=
      { tag := "Divider"
        boundsInRoot := LayoutRect.ofOriginSize
          { x := (divX.toNat : Int), y := ((0 : UInt32).toNat : Int) }
          { width := (dividerW.toNat : Int), height := ((c.toUInt32).toNat : Int) }
        zIndex := 0 }
    ∃ endSt,
      Jvm.runJvmRes ldBoundsHooks 140
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_3p2s80s_lambda_0_prog
        (ldBoundsInitState
          [(0, .f32 dragW),
           (1, .ext (.draggableState targetVal offset)),
           (2, .ext (.placeable .startInsets startW hU c)),
           (3, .f32 minPx),
           (4, .i64 c),
           (6, .ext .measurableMap),
           (7, .ext .placementScope)]
          hp {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.placedNodes = [listNode, detailNode, dividerNode] := by
  have hAssoc : ∀ (a b c : PlacedNode), [a, b, c] = (([] ++ [a]) ++ [b]) ++ [c] := by
    intro a b c; rfl
  simp only [hAssoc]
  jvm_prove

/-- Canonical screen rectangle `[0, windowW) × [0, windowH)`. -/
def ldBoundsScreenRect (windowW windowH : Int) : LayoutRect :=
  { left := 0, top := 0, right := windowW, bottom := windowH }

/-- Canonical List pane `LayoutRect` produced by the lifted bytecode. -/
def ldBoundsListRect (windowH dragOffset : Int) : LayoutRect :=
  { left := 0, top := 0, right := dragOffset, bottom := windowH }

/-- Canonical Detail pane `LayoutRect` produced by the lifted bytecode. -/
def ldBoundsDetailRect (windowW windowH dragOffset : Int) : LayoutRect :=
  { left := dragOffset, top := 0, right := windowW, bottom := windowH }

/-- Canonical Divider overlay `LayoutRect` produced by the lifted bytecode. -/
def ldBoundsDividerRect (windowH dividerW dragOffset : Int) : LayoutRect :=
  { left := dragOffset - dividerW / 2
    top := 0
    right := dragOffset - dividerW / 2 + dividerW
    bottom := windowH }

/-- Construct the full `PlacedNode` tree from the bytecode's `measureResult` size and
    emitted `placedNodes`. -/
def ldBoundsBuildRoot (measW measH : UInt32) (children : List PlacedNode) : PlacedNode :=
  { tag := "ListDetailPaneScaffold"
    boundsInRoot := LayoutRect.ofOriginSize
      { x := 0, y := 0 }
      { width := (measW.toNat : Int), height := (measH.toNat : Int) }
    zIndex := 0
    children := children }

private theorem ldBounds_rect_eq {l1 t1 r1 b1 l2 t2 r2 b2 : Int}
    (hl : l1 = l2) (ht : t1 = t2) (hr : r1 = r2) (hb : b1 = b2) :
    ({ left := l1, top := t1, right := r1, bottom := b1 } : LayoutRect) =
    { left := l2, top := t2, right := r2, bottom := b2 } := by
  subst hl ht hr hb; rfl

private theorem ldBounds_placedNode_eq {tag : String} {b1 b2 : LayoutRect} {z : Int} {ch : List PlacedNode}
    (hb : b1 = b2) :
    ({ tag := tag, boundsInRoot := b1, zIndex := z, children := ch } : PlacedNode) =
    { tag := tag, boundsInRoot := b2, zIndex := z, children := ch } := by
  subst hb; rfl

private theorem ldBounds_copy_mask12_heap (startW endW dividerW listW w h newW : UInt32) (anchorFrac : Float32) :
    (ldBoundsMakeHeap startW endW dividerW listW anchorFrac).copyConstraints
      (ldBoundsPackConstraints w h) newW newW 0 0 12 =
      ldBoundsPackConstraints newW h :=
  ldBounds_copy_mask12 w h newW

private theorem ldBounds_maxWidth_heap (startW endW dividerW listW w h : UInt32) (anchorFrac : Float32) :
    (ldBoundsMakeHeap startW endW dividerW listW anchorFrac).maxWidthOf (ldBoundsPackConstraints w h) = w :=
  ldBounds_pack_maxWidth w h

private theorem ldBounds_maxHeight_heap (startW endW dividerW listW w h : UInt32) (anchorFrac : Float32) :
    (ldBoundsMakeHeap startW endW dividerW listW anchorFrac).maxHeightOf (ldBoundsPackConstraints w h) = h :=
  ldBounds_pack_maxHeight w h

/-- **End-to-End Bytecode-to-LayoutRect Extraction Theorem**:
    Executes BOTH lifted `ListDetailPaneScaffold` bytecode programs (`measure-3p2s80s` followed
    by `measure_3p2s80s$lambda$0`) for ANY valid `(windowW, windowH, dividerW, dragOffset)` and
    proves the emitted `PlacedNode`s have exact bounding boxes `ldBoundsListRect`,
    `ldBoundsDetailRect`, and `ldBoundsDividerRect` inside `ldBoundsScreenRect`. -/
theorem listDetail_bytecode_extracts_bounds
    (windowW windowH dividerW dragOffset : Int)
    (hValid : LdBoundsValidParams windowW windowH dividerW dragOffset)
    (minPaneWidth density targetVal offset anchorFrac : Float32)
    (startW endW : UInt32) :
    let wU := UInt32.ofNat windowW.toNat
    let hU := UInt32.ofNat windowH.toNat
    let divU := UInt32.ofNat dividerW.toNat
    let listU := UInt32.ofNat dragOffset.toNat
    let hp := ldBoundsMakeHeap startW endW divU listU anchorFrac
    let c := ldBoundsPackConstraints wU hU
    let jh0 : Jvm.JvmHeap LdBoundsExt :=
      { objects := #[.instance ldBoundsClsPolicy
          [("$minPaneWidth", .f32 minPaneWidth),
           ("$anchoredDraggableState", .ext (.draggableState targetVal offset))]] }
    ∃ (measEndSt placeEndSt : LdBoundsState) (dragW minPx : Float32)
      (measW measH : UInt32) (listNode detailNode dividerNode : PlacedNode),
      Jvm.runJvmRes ldBoundsHooks 80
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_prog
        (ldBoundsInitState
          [(0, .heapRef 0), (1, .ext (.measureScope density)),
           (2, .ext .measurableMap), (3, .i64 c)]
          hp jh0) =
        some (.ext (.measureResult measW measH
          (.ext (.placementLambda dragW targetVal offset startW minPx c))), measEndSt) ∧
      Jvm.runJvmRes ldBoundsHooks 140
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_3p2s80s_lambda_0_prog
        (ldBoundsInitState
          [(0, .f32 dragW),
           (1, .ext (.draggableState targetVal offset)),
           (2, .ext (.placeable .startInsets startW hU c)),
           (3, .f32 minPx),
           (4, .i64 c),
           (6, .ext .measurableMap),
           (7, .ext .placementScope)]
          hp {}) =
        some (.ext .unitObj, placeEndSt) ∧
      (ldBoundsBuildRoot measW measH placeEndSt.heap.placedNodes).boundsInRoot =
        ldBoundsScreenRect windowW windowH ∧
      placeEndSt.heap.placedNodes = [listNode, detailNode, dividerNode] ∧
      listNode = { tag := "List", boundsInRoot := ldBoundsListRect windowH dragOffset, zIndex := 0 } ∧
      detailNode = { tag := "Detail", boundsInRoot := ldBoundsDetailRect windowW windowH dragOffset, zIndex := 0 } ∧
      dividerNode = { tag := "Divider", boundsInRoot := ldBoundsDividerRect windowH dividerW dragOffset, zIndex := 0 } := by
  intro wU hU divU listU hp c jh0
  have hW_pos := hValid.windowW_pos
  have hH_pos := hValid.windowH_pos
  have hW_i32 := hValid.windowW_i32
  have hH_i32 := hValid.windowH_i32
  have hD_nn := hValid.dividerW_nonneg
  have hD_le := hValid.dividerW_le_windowW
  have hO_lo := hValid.dragOffset_ge_halfDiv
  have hO_hi := hValid.dragOffset_le_max
  have hO_nn : 0 ≤ dragOffset := by omega
  have hO_le_W : dragOffset ≤ windowW := by omega
  have hwNat : wU.toNat = windowW.toNat := ldBounds_u32_toNat_ofNat windowW.toNat (by omega)
  have hhNat : hU.toNat = windowH.toNat := ldBounds_u32_toNat_ofNat windowH.toNat (by omega)
  have hdNat : divU.toNat = dividerW.toNat := ldBounds_u32_toNat_ofNat dividerW.toNat (by omega)
  have hlNat : listU.toNat = dragOffset.toNat := ldBounds_u32_toNat_ofNat dragOffset.toNat (by omega)
  have hdetailNat : (wU - listU).toNat = windowW.toNat - dragOffset.toNat :=
    ldBounds_u32_sub_toNat windowW.toNat dragOffset.toNat (by omega) (by omega)
  have hsdivNat : (UInt32.ofBitVec (divU.toBitVec.sdiv (2 : UInt32).toBitVec)).toNat = dividerW.toNat / 2 :=
    ldBounds_u32_sdiv2_toNat dividerW.toNat (by omega)
  have hdivXNat : (listU - UInt32.ofBitVec (divU.toBitVec.sdiv (2 : UInt32).toBitVec)).toNat =
      dragOffset.toNat - dividerW.toNat / 2 := by
    rw [UInt32.toNat_sub_of_le]
    · rw [hlNat, hsdivNat]
    · change (UInt32.ofBitVec (divU.toBitVec.sdiv (2 : UInt32).toBitVec)).toNat ≤ listU.toNat
      rw [hlNat, hsdivNat]
      omega
  obtain ⟨measEndSt, hMeas⟩ :=
    ldBounds_measure_raw minPaneWidth density targetVal offset anchorFrac startW endW divU listU wU hU
  obtain ⟨placeEndSt, hPlace, hPlaced⟩ :=
    ldBounds_placement_raw
      (Jvm.i32ToFloat32 (hp.maxWidthOf c - startW - endW) - (minPaneWidth * density) * Jvm.i32ToFloat32 2)
      (minPaneWidth * density) targetVal offset anchorFrac startW endW divU listU wU hU
  have hmaxW := ldBounds_maxWidth_heap startW endW divU listU wU hU anchorFrac
  have hmaxH := ldBounds_maxHeight_heap startW endW divU listU wU hU anchorFrac
  have hlistC := ldBounds_copy_mask12_heap startW endW divU listU wU hU listU anchorFrac
  have hdetailC := ldBounds_copy_mask12_heap startW endW divU listU wU hU (wU - listU) anchorFrac
  rw [hmaxW, hmaxH] at hMeas
  rw [hmaxW] at hPlace hPlaced
  rw [hlistC, hdetailC] at hPlaced
  rw [ldBounds_pack_maxWidth listU hU, ldBounds_pack_maxHeight listU hU] at hPlaced
  rw [ldBounds_pack_maxWidth (wU - listU) hU, ldBounds_pack_maxHeight (wU - listU) hU] at hPlaced
  rw [ldBounds_pack_maxHeight wU hU] at hPlaced
  refine ⟨measEndSt, placeEndSt,
    Jvm.i32ToFloat32 (wU - startW - endW) - (minPaneWidth * density) * Jvm.i32ToFloat32 2,
    minPaneWidth * density, wU, hU,
    { tag := "List", boundsInRoot := ldBoundsListRect windowH dragOffset, zIndex := 0 },
    { tag := "Detail", boundsInRoot := ldBoundsDetailRect windowW windowH dragOffset, zIndex := 0 },
    { tag := "Divider", boundsInRoot := ldBoundsDividerRect windowH dividerW dragOffset, zIndex := 0 },
    hMeas, hPlace, ?_, ?_, rfl, rfl, rfl⟩
  · unfold ldBoundsBuildRoot ldBoundsScreenRect LayoutRect.ofOriginSize
    dsimp only
    rw [hwNat, hhNat]
    exact ldBounds_rect_eq rfl rfl (by omega) (by omega)
  · rw [hPlaced]
    dsimp only [LayoutRect.ofOriginSize, ldBoundsListRect, ldBoundsDetailRect, ldBoundsDividerRect]
    rw [UInt32.toNat_zero, hlNat, hhNat, hdNat, hdetailNat, hdivXNat]
    refine List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, rfl⟩⟩⟩
    · exact ldBounds_placedNode_eq (ldBounds_rect_eq (by omega) (by omega) (by omega) (by omega))
    · exact ldBounds_placedNode_eq (ldBounds_rect_eq (by omega) (by omega) (by omega) (by omega))
    · exact ldBounds_placedNode_eq (ldBounds_rect_eq (by omega) (by omega) (by omega) (by omega))

/-! ### Required Symbolic Geometry, Containment, Coverage, Hit-Testing, and Parametric Text Theorems -/

/-- **(a) Disjoint Panes Theorem**:
    The bytecode-placed `"List"` and `"Detail"` pane bounding rectangles are ALWAYS disjoint
    (`listBounds.right ≤ detailBounds.left`). -/
theorem listDetail_panes_disjoint
    (windowW windowH dividerW dragOffset : Int)
    (hValid : LdBoundsValidParams windowW windowH dividerW dragOffset)
    (minPaneWidth density targetVal offset anchorFrac : Float32)
    (startW endW : UInt32) :
    ∃ (listNode detailNode _dividerNode : PlacedNode),
      (∃ measEndSt placeEndSt dragW minPx measW measH,
        let wU := UInt32.ofNat windowW.toNat
        let hU := UInt32.ofNat windowH.toNat
        let hp := ldBoundsMakeHeap startW endW (UInt32.ofNat dividerW.toNat) (UInt32.ofNat dragOffset.toNat) anchorFrac
        let c := ldBoundsPackConstraints wU hU
        let jh0 : Jvm.JvmHeap LdBoundsExt :=
          { objects := #[.instance ldBoundsClsPolicy
              [("$minPaneWidth", .f32 minPaneWidth),
               ("$anchoredDraggableState", .ext (.draggableState targetVal offset))]] }
        Jvm.runJvmRes ldBoundsHooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_prog
          (ldBoundsInitState [(0, .heapRef 0), (1, .ext (.measureScope density)),
            (2, .ext .measurableMap), (3, .i64 c)] hp jh0) =
          some (.ext (.measureResult measW measH
            (.ext (.placementLambda dragW targetVal offset startW minPx c))), measEndSt) ∧
        Jvm.runJvmRes ldBoundsHooks 140
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_3p2s80s_lambda_0_prog
          (ldBoundsInitState [(0, .f32 dragW), (1, .ext (.draggableState targetVal offset)),
            (2, .ext (.placeable .startInsets startW hU c)), (3, .f32 minPx), (4, .i64 c),
            (6, .ext .measurableMap), (7, .ext .placementScope)] hp {}) =
          some (.ext .unitObj, placeEndSt) ∧
        placeEndSt.heap.placedNodes = [listNode, detailNode, _dividerNode]) ∧
      listNode.boundsInRoot.right ≤ detailNode.boundsInRoot.left ∧
      listNode.boundsInRoot.disjoint detailNode.boundsInRoot := by
  obtain ⟨mSt, pSt, dragW, minPx, mW, mH, listN, detailN, divN, hM, hP, _, hNodes, hL, hD, _⟩ :=
    listDetail_bytecode_extracts_bounds windowW windowH dividerW dragOffset hValid
      minPaneWidth density targetVal offset anchorFrac startW endW
  refine ⟨listN, detailN, divN, ⟨mSt, pSt, dragW, minPx, mW, mH, hM, hP, hNodes⟩, ?_, ?_⟩
  · rw [hL, hD]; simp [ldBoundsListRect, ldBoundsDetailRect]
  · rw [hL, hD]; left; simp [ldBoundsListRect, ldBoundsDetailRect]

/-- **(b) Screen Containment Theorem**:
    The bytecode-placed `"List"`, `"Detail"`, and `"Divider"` bounds are ALL contained inside
    the screen rectangle `[0, windowW) × [0, windowH)`. -/
theorem listDetail_panes_containedIn_screen
    (windowW windowH dividerW dragOffset : Int)
    (hValid : LdBoundsValidParams windowW windowH dividerW dragOffset)
    (minPaneWidth density targetVal offset anchorFrac : Float32)
    (startW endW : UInt32) :
    let screen := ldBoundsScreenRect windowW windowH
    ∃ (listNode detailNode dividerNode : PlacedNode),
      (∃ measEndSt placeEndSt dragW minPx measW measH,
        let wU := UInt32.ofNat windowW.toNat
        let hU := UInt32.ofNat windowH.toNat
        let hp := ldBoundsMakeHeap startW endW (UInt32.ofNat dividerW.toNat) (UInt32.ofNat dragOffset.toNat) anchorFrac
        let c := ldBoundsPackConstraints wU hU
        let jh0 : Jvm.JvmHeap LdBoundsExt :=
          { objects := #[.instance ldBoundsClsPolicy
              [("$minPaneWidth", .f32 minPaneWidth),
               ("$anchoredDraggableState", .ext (.draggableState targetVal offset))]] }
        Jvm.runJvmRes ldBoundsHooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_prog
          (ldBoundsInitState [(0, .heapRef 0), (1, .ext (.measureScope density)),
            (2, .ext .measurableMap), (3, .i64 c)] hp jh0) =
          some (.ext (.measureResult measW measH
            (.ext (.placementLambda dragW targetVal offset startW minPx c))), measEndSt) ∧
        Jvm.runJvmRes ldBoundsHooks 140
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_3p2s80s_lambda_0_prog
          (ldBoundsInitState [(0, .f32 dragW), (1, .ext (.draggableState targetVal offset)),
            (2, .ext (.placeable .startInsets startW hU c)), (3, .f32 minPx), (4, .i64 c),
            (6, .ext .measurableMap), (7, .ext .placementScope)] hp {}) =
          some (.ext .unitObj, placeEndSt) ∧
        placeEndSt.heap.placedNodes = [listNode, detailNode, dividerNode]) ∧
      listNode.boundsInRoot.containedIn screen ∧
      detailNode.boundsInRoot.containedIn screen ∧
      dividerNode.boundsInRoot.containedIn screen := by
  intro screen
  obtain ⟨mSt, pSt, dragW, minPx, mW, mH, listN, detailN, divN, hM, hP, _, hNodes, hL, hD, hV⟩ :=
    listDetail_bytecode_extracts_bounds windowW windowH dividerW dragOffset hValid
      minPaneWidth density targetVal offset anchorFrac startW endW
  have hH_pos := hValid.windowH_pos
  have hD_nn := hValid.dividerW_nonneg
  have hO_lo := hValid.dragOffset_ge_halfDiv
  have hO_hi := hValid.dragOffset_le_max
  refine ⟨listN, detailN, divN, ⟨mSt, pSt, dragW, minPx, mW, mH, hM, hP, hNodes⟩, ?_, ?_, ?_⟩
  · rw [hL]; dsimp only [screen, LayoutRect.containedIn, ldBoundsListRect, ldBoundsScreenRect]; omega
  · rw [hD]; dsimp only [screen, LayoutRect.containedIn, ldBoundsDetailRect, ldBoundsScreenRect]; omega
  · rw [hV]; dsimp only [screen, LayoutRect.containedIn, ldBoundsDividerRect, ldBoundsScreenRect]; omega

/-- **(c) Full Horizontal Coverage Theorem**:
    The bytecode-placed `"List"` and `"Detail"` panes seamlessly tile `[0, windowW)` with zero
    gap and zero overflow:
    `listBounds.left = 0 ∧ detailBounds.right = windowW ∧ listBounds.width + detailBounds.width = windowW`. -/
theorem listDetail_fullHorizontalCoverage
    (windowW windowH dividerW dragOffset : Int)
    (hValid : LdBoundsValidParams windowW windowH dividerW dragOffset)
    (minPaneWidth density targetVal offset anchorFrac : Float32)
    (startW endW : UInt32) :
    ∃ (listNode detailNode _dividerNode : PlacedNode),
      (∃ measEndSt placeEndSt dragW minPx measW measH,
        let wU := UInt32.ofNat windowW.toNat
        let hU := UInt32.ofNat windowH.toNat
        let hp := ldBoundsMakeHeap startW endW (UInt32.ofNat dividerW.toNat) (UInt32.ofNat dragOffset.toNat) anchorFrac
        let c := ldBoundsPackConstraints wU hU
        let jh0 : Jvm.JvmHeap LdBoundsExt :=
          { objects := #[.instance ldBoundsClsPolicy
              [("$minPaneWidth", .f32 minPaneWidth),
               ("$anchoredDraggableState", .ext (.draggableState targetVal offset))]] }
        Jvm.runJvmRes ldBoundsHooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_prog
          (ldBoundsInitState [(0, .heapRef 0), (1, .ext (.measureScope density)),
            (2, .ext .measurableMap), (3, .i64 c)] hp jh0) =
          some (.ext (.measureResult measW measH
            (.ext (.placementLambda dragW targetVal offset startW minPx c))), measEndSt) ∧
        Jvm.runJvmRes ldBoundsHooks 140
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_3p2s80s_lambda_0_prog
          (ldBoundsInitState [(0, .f32 dragW), (1, .ext (.draggableState targetVal offset)),
            (2, .ext (.placeable .startInsets startW hU c)), (3, .f32 minPx), (4, .i64 c),
            (6, .ext .measurableMap), (7, .ext .placementScope)] hp {}) =
          some (.ext .unitObj, placeEndSt) ∧
        placeEndSt.heap.placedNodes = [listNode, detailNode, _dividerNode]) ∧
      listNode.boundsInRoot.left = 0 ∧
      detailNode.boundsInRoot.right = windowW ∧
      listNode.boundsInRoot.width + detailNode.boundsInRoot.width = windowW := by
  obtain ⟨mSt, pSt, dragW, minPx, mW, mH, listN, detailN, divN, hM, hP, _, hNodes, hL, hD, _⟩ :=
    listDetail_bytecode_extracts_bounds windowW windowH dividerW dragOffset hValid
      minPaneWidth density targetVal offset anchorFrac startW endW
  refine ⟨listN, detailN, divN, ⟨mSt, pSt, dragW, minPx, mW, mH, hM, hP, hNodes⟩, ?_, ?_, ?_⟩
  · rw [hL]; rfl
  · rw [hD]; rfl
  · rw [hL, hD]; unfold LayoutRect.width ldBoundsListRect ldBoundsDetailRect; dsimp only; omega

private theorem ldBounds_containsPointBool_false (r : LayoutRect) (x y : Int)
    (h : ¬ r.containsPoint x y) : r.containsPointBool x y = false := by
  cases hcb : r.containsPointBool x y with
  | false => rfl
  | true => exact absurd ((containsPointBool_eq_true_iff r x y).mp hcb) h

/-- **(d) Clean Pointer Hit-Testing Theorem**:
    On the `PlacedNode` tree constructed directly from the lifted `ListDetailPaneScaffold`
    bytecode:
    1. Tapping any `(x, y)` in `listBounds` outside `dividerBounds` hits `"List"`.
    2. Tapping any `(x, y)` in `detailBounds` outside `dividerBounds` hits `"Detail"`.
    3. No screen point `(x, y)` is contained in both `listBounds` and `detailBounds`. -/
theorem listDetail_hitTest_routes_cleanly
    (windowW windowH dividerW dragOffset : Int)
    (hValid : LdBoundsValidParams windowW windowH dividerW dragOffset)
    (minPaneWidth density targetVal offset anchorFrac : Float32)
    (startW endW : UInt32) :
    ∃ (rootNode listNode detailNode dividerNode : PlacedNode),
      (∃ measEndSt placeEndSt dragW minPx measW measH,
        let wU := UInt32.ofNat windowW.toNat
        let hU := UInt32.ofNat windowH.toNat
        let hp := ldBoundsMakeHeap startW endW (UInt32.ofNat dividerW.toNat) (UInt32.ofNat dragOffset.toNat) anchorFrac
        let c := ldBoundsPackConstraints wU hU
        let jh0 : Jvm.JvmHeap LdBoundsExt :=
          { objects := #[.instance ldBoundsClsPolicy
              [("$minPaneWidth", .f32 minPaneWidth),
               ("$anchoredDraggableState", .ext (.draggableState targetVal offset))]] }
        Jvm.runJvmRes ldBoundsHooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_prog
          (ldBoundsInitState [(0, .heapRef 0), (1, .ext (.measureScope density)),
            (2, .ext .measurableMap), (3, .i64 c)] hp jh0) =
          some (.ext (.measureResult measW measH
            (.ext (.placementLambda dragW targetVal offset startW minPx c))), measEndSt) ∧
        Jvm.runJvmRes ldBoundsHooks 140
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_3p2s80s_lambda_0_prog
          (ldBoundsInitState [(0, .f32 dragW), (1, .ext (.draggableState targetVal offset)),
            (2, .ext (.placeable .startInsets startW hU c)), (3, .f32 minPx), (4, .i64 c),
            (6, .ext .measurableMap), (7, .ext .placementScope)] hp {}) =
          some (.ext .unitObj, placeEndSt) ∧
        placeEndSt.heap.placedNodes = [listNode, detailNode, dividerNode] ∧
        rootNode = ldBoundsBuildRoot measW measH placeEndSt.heap.placedNodes) ∧
      (∀ x y : Int,
        listNode.boundsInRoot.containsPoint x y →
        ¬ dividerNode.boundsInRoot.containsPoint x y →
        hitTest x y rootNode = some "List") ∧
      (∀ x y : Int,
        detailNode.boundsInRoot.containsPoint x y →
        ¬ dividerNode.boundsInRoot.containsPoint x y →
        hitTest x y rootNode = some "Detail") ∧
      (∀ x y : Int,
        ¬ (listNode.boundsInRoot.containsPoint x y ∧ detailNode.boundsInRoot.containsPoint x y)) := by
  obtain ⟨mSt, pSt, dragW, minPx, mW, mH, listN, detailN, divN, hM, hP, hRootB, hNodes, hL, hD, hV⟩ :=
    listDetail_bytecode_extracts_bounds windowW windowH dividerW dragOffset hValid
      minPaneWidth density targetVal offset anchorFrac startW endW
  let rootN := ldBoundsBuildRoot mW mH pSt.heap.placedNodes
  have hDisj : listN.boundsInRoot.disjoint detailN.boundsInRoot := by
    rw [hL, hD]; left; simp [ldBoundsListRect, ldBoundsDetailRect]
  have hRootEq : rootN =
      { tag := "ListDetailPaneScaffold"
        boundsInRoot := ldBoundsScreenRect windowW windowH
        zIndex := 0
        children := [listN, detailN, divN] } := by
    have hcb : rootN.boundsInRoot = ldBoundsScreenRect windowW windowH := hRootB
    cases h : rootN with
    | mk tg br zi ch =>
      have htg : tg = "ListDetailPaneScaffold" := by
        have := congrArg PlacedNode.tag h; simpa [rootN, ldBoundsBuildRoot] using this.symm
      have hzi : zi = 0 := by
        have := congrArg PlacedNode.zIndex h; simpa [rootN, ldBoundsBuildRoot] using this.symm
      have hch : ch = [listN, detailN, divN] := by
        have := congrArg PlacedNode.children h
        simpa [rootN, ldBoundsBuildRoot, hNodes] using this.symm
      have hbr : br = ldBoundsScreenRect windowW windowH := by
        rw [← hcb, h]
      subst htg hzi hch hbr
      rfl
  have hListInScreen : listN.boundsInRoot.containedIn (ldBoundsScreenRect windowW windowH) := by
    have hD_nn := hValid.dividerW_nonneg
    have hO_lo := hValid.dragOffset_ge_halfDiv
    have hO_hi := hValid.dragOffset_le_max
    rw [hL]; unfold LayoutRect.containedIn ldBoundsListRect ldBoundsScreenRect; dsimp only; omega
  have hDetailInScreen : detailN.boundsInRoot.containedIn (ldBoundsScreenRect windowW windowH) := by
    have hD_nn := hValid.dividerW_nonneg
    have hO_lo := hValid.dragOffset_ge_halfDiv
    have hO_hi := hValid.dragOffset_le_max
    rw [hD]; unfold LayoutRect.containedIn ldBoundsDetailRect ldBoundsScreenRect; dsimp only; omega
  refine ⟨rootN, listN, detailN, divN,
    ⟨mSt, pSt, dragW, minPx, mW, mH, hM, hP, hNodes, rfl⟩, ?_, ?_, ?_⟩
  · intro x y hInList hNotDiv
    have hInScreen : (ldBoundsScreenRect windowW windowH).containsPoint x y :=
      containedIn_containsPoint _ _ hListInScreen x y hInList
    have hNotDetail : ¬ detailN.boundsInRoot.containsPoint x y :=
      fun hInDet => disjoint_no_shared_point _ _ hDisj x y ⟨hInList, hInDet⟩
    have hScreenB : (ldBoundsScreenRect windowW windowH).containsPointBool x y = true :=
      (containsPointBool_eq_true_iff _ x y).mpr hInScreen
    have hListB : listN.boundsInRoot.containsPointBool x y = true :=
      (containsPointBool_eq_true_iff _ x y).mpr hInList
    have hDetailB : detailN.boundsInRoot.containsPointBool x y = false :=
      ldBounds_containsPointBool_false _ x y hNotDetail
    have hDivB : divN.boundsInRoot.containsPointBool x y = false :=
      ldBounds_containsPointBool_false _ x y hNotDiv
    rw [hRootEq, hL, hD, hV]
    rw [hL] at hListB
    rw [hD] at hDetailB
    rw [hV] at hDivB
    dsimp only at hListB hDetailB hDivB
    simp [hitTest, hitTestChildren, hScreenB, hListB, hDetailB, hDivB]
  · intro x y hInDetail hNotDiv
    have hInScreen : (ldBoundsScreenRect windowW windowH).containsPoint x y :=
      containedIn_containsPoint _ _ hDetailInScreen x y hInDetail
    have hNotList : ¬ listN.boundsInRoot.containsPoint x y :=
      fun hInL => disjoint_no_shared_point _ _ hDisj x y ⟨hInL, hInDetail⟩
    have hScreenB : (ldBoundsScreenRect windowW windowH).containsPointBool x y = true :=
      (containsPointBool_eq_true_iff _ x y).mpr hInScreen
    have hListB : listN.boundsInRoot.containsPointBool x y = false :=
      ldBounds_containsPointBool_false _ x y hNotList
    have hDetailB : detailN.boundsInRoot.containsPointBool x y = true :=
      (containsPointBool_eq_true_iff _ x y).mpr hInDetail
    have hDivB : divN.boundsInRoot.containsPointBool x y = false :=
      ldBounds_containsPointBool_false _ x y hNotDiv
    rw [hRootEq, hL, hD, hV]
    rw [hL] at hListB
    rw [hD] at hDetailB
    rw [hV] at hDivB
    dsimp only at hListB hDetailB hDivB
    simp [hitTest, hitTestChildren, hScreenB, hListB, hDetailB, hDivB]
  · intro x y
    exact disjoint_no_shared_point _ _ hDisj x y

/-- **(e) Parametric Text Containment Theorem**:
    For ANY font/locale `TextMetricsOracle` satisfying `ValidTextMetrics oracle minLineHeight`,
    ANY `LayoutDir` (`ltr` or `rtl`), and ANY text leaf laid out inside the bytecode-produced
    List pane (`listBounds`), when its measured height fits `windowH`:
    1. Its placed bounding box is strictly `containedIn listBounds`, and
    2. It suffers zero horizontal or vertical clipping (its placed size equals the exact
       oracle-measured size). -/
theorem listDetail_parametricText_inBounds
    (windowW windowH dividerW dragOffset : Int)
    (hValid : LdBoundsValidParams windowW windowH dividerW dragOffset)
    (minPaneWidth density targetVal offset anchorFrac : Float32)
    (startW endW : UInt32)
    (oracle : TextMetricsOracle) (minLineHeight : Int)
    (hOracle : ValidTextMetrics oracle minLineHeight)
    (dir : LayoutDir) (textTag content : String)
    (hHeightFits : (oracle.measure content dragOffset).height ≤ windowH) :
    ∃ (listNode : PlacedNode),
      (∃ measEndSt placeEndSt dragW minPx measW measH detailNode dividerNode,
        let wU := UInt32.ofNat windowW.toNat
        let hU := UInt32.ofNat windowH.toNat
        let hp := ldBoundsMakeHeap startW endW (UInt32.ofNat dividerW.toNat) (UInt32.ofNat dragOffset.toNat) anchorFrac
        let c := ldBoundsPackConstraints wU hU
        let jh0 : Jvm.JvmHeap LdBoundsExt :=
          { objects := #[.instance ldBoundsClsPolicy
              [("$minPaneWidth", .f32 minPaneWidth),
               ("$anchoredDraggableState", .ext (.draggableState targetVal offset))]] }
        Jvm.runJvmRes ldBoundsHooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_prog
          (ldBoundsInitState [(0, .heapRef 0), (1, .ext (.measureScope density)),
            (2, .ext .measurableMap), (3, .i64 c)] hp jh0) =
          some (.ext (.measureResult measW measH
            (.ext (.placementLambda dragW targetVal offset startW minPx c))), measEndSt) ∧
        Jvm.runJvmRes ldBoundsHooks 140
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_3p2s80s_lambda_0_prog
          (ldBoundsInitState [(0, .f32 dragW), (1, .ext (.draggableState targetVal offset)),
            (2, .ext (.placeable .startInsets startW hU c)), (3, .f32 minPx), (4, .i64 c),
            (6, .ext .measurableMap), (7, .ext .placementScope)] hp {}) =
          some (.ext .unitObj, placeEndSt) ∧
        placeEndSt.heap.placedNodes = [listNode, detailNode, dividerNode]) ∧
      let listLooseC : Constraints :=
        { minWidth := 0
          maxWidth := listNode.boundsInRoot.width
          minHeight := 0
          maxHeight := listNode.boundsInRoot.height }
      let placedText :=
        (layoutNode oracle dir listLooseC (.textLeaf textTag content)).translate
          { x := listNode.boundsInRoot.left, y := listNode.boundsInRoot.top }
      placedText.boundsInRoot.containedIn listNode.boundsInRoot ∧
      placedText.boundsInRoot.width = (oracle.measure content dragOffset).width ∧
      placedText.boundsInRoot.height = (oracle.measure content dragOffset).height := by
  obtain ⟨mSt, pSt, dragW, minPx, mW, mH, listN, detailN, divN, hM, hP, _, hNodes, hL, _, _⟩ :=
    listDetail_bytecode_extracts_bounds windowW windowH dividerW dragOffset hValid
      minPaneWidth density targetVal offset anchorFrac startW endW
  have hD_nn := hValid.dividerW_nonneg
  have hO_lo := hValid.dragOffset_ge_halfDiv
  have hO_nn : 0 ≤ dragOffset := by omega
  have hH_pos := hValid.windowH_pos
  have hw_nn : 0 ≤ (oracle.measure content dragOffset).width :=
    hOracle.width_nonneg content dragOffset hO_nn
  have hw_le : (oracle.measure content dragOffset).width ≤ dragOffset :=
    hOracle.width_le_max content dragOffset hO_nn
  have hh_nn : 0 ≤ (oracle.measure content dragOffset).height :=
    hOracle.height_nonneg content dragOffset hO_nn
  refine ⟨listN, ⟨mSt, pSt, dragW, minPx, mW, mH, detailN, divN, hM, hP, hNodes⟩, ?_⟩
  rw [hL]
  dsimp only [ldBoundsListRect, LayoutRect.width, LayoutRect.height, layoutNode, layoutWithMods,
    Constraints.constrain, Constraints.constrainWidth, Constraints.constrainHeight,
    LayoutRect.ofOriginSize]
  simp only [PlacedNode.translate]
  have hsub0 : dragOffset - 0 = dragOffset := by omega
  have hsubH : windowH - 0 = windowH := by omega
  have hmax0 : max 0 dragOffset = dragOffset := by omega
  rw [hsub0, hsubH, hmax0]
  refine ⟨?_, ?_, ?_⟩
  · unfold LayoutRect.containedIn
    dsimp only
    omega
  · omega
  · omega

end UiMobile.KotlinJvmVerification

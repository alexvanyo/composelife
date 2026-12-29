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
import ComposeLife.ExternalDeps.Model
import ComposeLife.UiMobile.Contract
import Jvm.Proofs
import Jvm.Semantics
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiMobile.KotlinJvmVerification

open UiMobile.KotlinJvmBytecode
open ComposeJvm.Layout
open ComposeLife.ExternalDeps.Model

set_option maxRecDepth 8000

/-!
# Layout Bounds, Hit-Testing, & Contract Discharge for `ListDetailPaneScaffold`

Executes the real lifted JVM bytecode of
`ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1.measure-3p2s80s` and its placement lambda
`measure_3p2s80s$lambda$0` composed with real lifted `ContinuousDraggableAnchors.<init>` and
`ContinuousDraggableAnchors.closestAnchor` bytecode, full 4-field `Constraints`
(`minW, maxW, minH, maxH`), faithful `kotlin.math.MathKt.roundToInt` (rejecting `NaN`/non-finite
floats and never ignoring its argument), and signed 32-bit `placeRelative` coordinates across both
`LayoutDirectionModel.ltr` and `.rtl`:

1. `listDetail_bytecode_extracts_bounds`: End-to-end bytecode extraction of `rootNode`,
   `listNode`, `detailNode`, and `dividerNode` with exact `listDetailPlaceRelativeRect` bounds.
2. `listDetailMeasurePolicy_satisfies_contract`: Discharges
   `ComposeLife.UiMobile.Contract.ListDetailMeasurePolicyCalleeContract`.
3. `listDetail_panes_disjoint`: `"List"` and `"Detail"` panes are strictly disjoint across LTR & RTL.
4. `listDetail_panes_containedIn_screen`: `"List"`, `"Detail"`, and seam-straddling `"Divider"`
   bounds all lie inside `[0, windowW) × [0, windowH)`.
5. `listDetail_fullHorizontalCoverage`: `"List"` and `"Detail"` seamlessly tile `[0, windowW)`.
6. `listDetail_hitTest_routes_cleanly`: Clean pointer hit-test routing on the bytecode-emitted
   `PlacedNode` tree across both LTR and RTL.
7. `listDetail_parametricText_inBounds`: Parametric `TextMetricsOracle` text containment inside
   the bytecode-emitted `"List"` pane across all fonts, locales, and layout directions.
-/

private abbrev ldBoundsClsPolicy : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1"
private abbrev ldBoundsClsAnchors : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ContinuousDraggableAnchors"
private abbrev ldContractPlaceLambdaDesc : String :=
  "(FLandroidx/compose/foundation/gestures/AnchoredDraggableState;Landroidx/compose/ui/layout/Placeable;FJLjava/util/Map;)Lkotlin/jvm/functions/Function1;"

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

/-- Full 4-field Compose `Constraints` `(minW..maxW, minH..maxH)` for faithful `copy-Zbe2FdA$default`
    and `Measurable.measure-BRTryo0` clamping. -/
structure LdContractConstraints where
  minW : Int
  maxW : Int
  minH : Int
  maxH : Int
  deriving DecidableEq, Repr, Inhabited

def LdContractConstraints.constrainW (c : LdContractConstraints) (w : Int) : Int :=
  max c.minW (min c.maxW w)

def LdContractConstraints.constrainH (c : LdContractConstraints) (h : Int) : Int :=
  max c.minH (min c.maxH h)

private def ldContractIntToU32 (z : Int) : UInt32 :=
  UInt32.ofNat z.toNat

private def ldContractU32ToInt (u : UInt32) : Int :=
  u.toBitVec.toInt

/-- Domain extension values for the un-stubbed `ListDetailPaneScaffold` verification. -/
inductive LdContractExt where
  | unitObj
  | layoutType (t : LdBoundsLayoutType)
  | measureScope (density : Float32)
  | placementScope
  | measurableMap
  | measurable (t : LdBoundsLayoutType)
  | placeable (t : LdBoundsLayoutType) (width : UInt32) (height : UInt32)
  | draggableState (targetVal : Float32) (offset : Float32)
  | boxedFloat (v : Float32)
  | placementLambda (draggableWidth : Float32) (targetVal : Float32) (offset : Float32)
      (startW startH : UInt32) (minPaneWidthPx : Float32) (cHandle : UInt64)
  | measureResult (width : UInt32) (height : UInt32) (lambda : Jvm.JvmVal LdContractExt)
  deriving Inhabited

abbrev LdContractVal := Jvm.JvmVal LdContractExt

/-- Domain heap for the un-stubbed `ListDetailPaneScaffold` verification:
    - Stores a real `constraintsEnv` mapping `UInt64` handles to full 4-field `LdContractConstraints`.
    - Stores the real `ContinuousDraggableAnchors` heap reference written by `updateAnchors` and read
      by `getAnchors` (no hardcoded `closestAnchorVal` or dummy `.heapRef 0`).
    - Uses faithful `ComposeLife.UiMobile.Contract.listDetailRoundToInt?` (no `roundToIntFn` stub).
    - Uses signed 32-bit `toBitVec.toInt` coordinates in `placeRelative$default` (no unsigned wraparound). -/
structure LdContractHeap where
  constraintsEnv : List (UInt64 × LdContractConstraints) := []
  nextConstraintId : UInt64 := 1
  storedAnchorsRef : Option LdContractVal := none
  layoutDir : LayoutDirectionModel := .ltr
  parentWidth : Int := 0
  desiredSize : LdBoundsLayoutType → Int × Int := fun _ => (0, 0)
  placedNodes : List PlacedNode := []
  deriving Inhabited

abbrev LdContractState := Jvm.JvmState LdContractExt LdContractHeap

def ldContractInitState (slots : List (Nat × LdContractVal))
    (hp : LdContractHeap := {}) (jh : Jvm.JvmHeap LdContractExt := {}) : LdContractState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def ldContractLookupC (env : List (UInt64 × LdContractConstraints)) (cid : UInt64) :
    Option LdContractConstraints :=
  (env.find? (fun p => p.1 == cid)).map Prod.snd

private def ldContractAllocC (hp : LdContractHeap) (c : LdContractConstraints) :
    UInt64 × LdContractHeap :=
  let cid := hp.nextConstraintId
  (cid, { hp with constraintsEnv := (cid, c) :: hp.constraintsEnv, nextConstraintId := cid + 1 })

private def ldBoundsIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/ui/mobile/component/ContinuousDraggableAnchors",
      "androidx/compose/foundation/gestures/DraggableAnchors" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def ldContractCheckCast (cls : String) (v : LdContractVal) : Option LdContractVal :=
  match cls, v with
  | "androidx/compose/ui/layout/Measurable", .ext (.measurable _) => some v
  | "java/lang/Number", .ext (.boxedFloat _) => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

/-- Level-1 leaf hooks for executing real lifted `ContinuousDraggableAnchors.<init>` and
    `ContinuousDraggableAnchors.closestAnchor` bytecode. -/
def ldContractBaseHooks : Jvm.JvmHooks LdContractExt LdContractHeap where
  isSubtypeOf := ldBoundsIsSubtypeOf
  checkCast := ldContractCheckCast
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/ranges/RangesKt", "coerceIn", "(FFF)F", .f32 hi :: .f32 lo :: .f32 v :: rest =>
      if lo > hi then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := .f32 (ComposeLife.UiMobile.Contract.listDetailCoerceIn v lo hi) :: rest })
    | "java/lang/Float", "valueOf", "(F)Ljava/lang/Float;", .f32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat v) :: rest })
    | _, _, _, _ => .inr none

/-- Level-2 compositional hooks for `ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1`:
    - Matches exact `LambdaMetafactory` descriptor `ldContractPlaceLambdaDesc`.
    - Dispatches `ContinuousDraggableAnchors.<init>` to REAL lifted `ContinuousDraggableAnchors_init_prog`.
    - Wires `AnchoredDraggableState.updateAnchors` → `getAnchors` → REAL lifted
      `ContinuousDraggableAnchors_closestAnchor_prog`.
    - Dispatches `kotlin/math/MathKt.roundToInt` to faithful `listDetailRoundToInt?` (rejecting NaN /
      non-finite floats and never ignoring its argument).
    - Preserves all 4 fields of `Constraints` (`minW, maxW, minH, maxH`) in `copy-Zbe2FdA$default`
      and clamps every child measurement to incoming `Constraints`.
    - Uses signed 32-bit `toBitVec.toInt` coordinates in `placeRelative$default` with LTR/RTL mirroring. -/
def ldContractHooks : Jvm.JvmHooks LdContractExt LdContractHeap where
  isSubtypeOf := ldBoundsIsSubtypeOf
  checkCast := ldContractCheckCast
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
  stepInvokeDynamic st bsmKind _bsmArg desc :=
    if bsmKind == "LambdaMetafactory" && desc == ldContractPlaceLambdaDesc then
      match st.stack with
      | .ext .measurableMap :: .i64 cHandle :: .f32 minPx ::
          .ext (.placeable .startInsets startW startH) ::
          .ext (.draggableState tv off) :: .f32 dragW :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.placementLambda dragW tv off startW startH minPx cHandle) :: rest
        })
      | _ => .inr none
    else .inr none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/ui/mobile/component/ContinuousDraggableAnchors",
        "<init>", "(FF)V", .f32 maxV :: .f32 minV :: .heapRef addr :: rest =>
      let subSt := ldContractInitState [(0, .heapRef addr), (1, .f32 minV), (2, .f32 maxV)] st.heap st.jvmHeap
      match Jvm.runJvmResFast ldContractBaseHooks 20 ContinuousDraggableAnchors_init_prog 0
          ContinuousDraggableAnchors_init_prog subSt with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
      | _ => .inr none
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance cls [("message", .str msg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/jvm/internal/Intrinsics", "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V",
        _name :: _val :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/collections/MapsKt", "getValue", "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.layoutType t) :: .ext .measurableMap :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.measurable t) :: rest })
    | "androidx/compose/ui/unit/Constraints", "copy-Zbe2FdA$default", "(JIIIIILjava/lang/Object;)J",
        _default :: maskV :: maxHV :: minHV :: maxWV :: minWV :: .i64 cid :: rest =>
      match ldContractLookupC st.heap.constraintsEnv cid,
            minWV.asI32?, maxWV.asI32?, minHV.asI32?, maxHV.asI32?, maskV.asI32? with
      | some c, some mnW, some mxW, some mnH, some mxH, some mask =>
        let c' : LdContractConstraints :=
          { minW := if (mask &&& 1) != 0 then c.minW else ldContractU32ToInt mnW
            maxW := if (mask &&& 2) != 0 then c.maxW else ldContractU32ToInt mxW
            minH := if (mask &&& 4) != 0 then c.minH else ldContractU32ToInt mnH
            maxH := if (mask &&& 8) != 0 then c.maxH else ldContractU32ToInt mxH }
        let (cid', hp') := ldContractAllocC st.heap c'
        .inl (some { st with pc := st.pc + 1, stack := .i64 cid' :: rest, heap := hp' })
      | _, _, _, _, _, _ => .inr none
    | "androidx/compose/ui/unit/Constraints", "getMaxWidth-impl", "(J)I", .i64 cid :: rest =>
      match ldContractLookupC st.heap.constraintsEnv cid with
      | some c => .inl (some { st with pc := st.pc + 1, stack := .i32 (ldContractIntToU32 c.maxW) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Constraints", "getMaxHeight-impl", "(J)I", .i64 cid :: rest =>
      match ldContractLookupC st.heap.constraintsEnv cid with
      | some c => .inl (some { st with pc := st.pc + 1, stack := .i32 (ldContractIntToU32 c.maxH) :: rest })
      | none => .inr none
    | "androidx/compose/ui/layout/MeasureScope", "layout$default",
        "(Landroidx/compose/ui/layout/MeasureScope;IILjava/util/Map;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Landroidx/compose/ui/layout/MeasureResult;",
        _default :: _mask :: lam :: _align :: hV :: wV :: .ext (.measureScope _) :: rest =>
      match wV.asI32?, hV.asI32? with
      | some w, some h =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.measureResult w h lam) :: rest })
      | _, _ => .inr none
    | "kotlin/ranges/RangesKt", "coerceAtLeast", "(FF)F", .f32 minV :: .f32 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 (ComposeLife.UiMobile.Contract.listDetailCoerceAtLeast x minV) :: rest })
    | "kotlin/math/MathKt", "roundToInt", "(F)I", .f32 f :: rest =>
      match ComposeLife.UiMobile.Contract.listDetailRoundToInt? f with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
      | none => .inr none
    | "androidx/compose/ui/layout/Placeable$PlacementScope", "placeRelative$default",
        "(Landroidx/compose/ui/layout/Placeable$PlacementScope;Landroidx/compose/ui/layout/Placeable;IIFILjava/lang/Object;)V",
        _default :: _mask :: _z :: yV :: xV :: .ext (.placeable t w h) :: .ext .placementScope :: rest =>
      match xV.asI32?, yV.asI32? with
      | some x, some y =>
        let xInt := ldContractU32ToInt x
        let yInt := ldContractU32ToInt y
        let wInt := ldContractU32ToInt w
        let hInt := ldContractU32ToInt h
        let rect := ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect
          st.heap.layoutDir st.heap.parentWidth xInt yInt wInt hInt
        let node : PlacedNode := { tag := ldBoundsTag t, boundsInRoot := rect, zIndex := 0 }
        let hp' := { st.heap with placedNodes := st.heap.placedNodes ++ [node] }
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
      let hp' := { st.heap with storedAnchorsRef := some anchorsRef }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/foundation/gestures/AnchoredDraggableState", "getAnchors",
        "()Landroidx/compose/foundation/gestures/DraggableAnchors;",
        .ext (.draggableState _ _) :: rest =>
      match st.heap.storedAnchorsRef with
      | some anchorsRef => .inl (some { st with pc := st.pc + 1, stack := anchorsRef :: rest })
      | none => .inr none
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
        .i64 cid :: .ext (.measurable t) :: rest =>
      match ldContractLookupC st.heap.constraintsEnv cid with
      | some c =>
        let (wantW, wantH) := st.heap.desiredSize t
        let measW := ldContractIntToU32 (c.constrainW wantW)
        let measH := ldContractIntToU32 (c.constrainH wantH)
        .inl (some { st with pc := st.pc + 1, stack := .ext (.placeable t measW measH) :: rest })
      | none => .inr none
    | "androidx/compose/ui/layout/MeasureScope", "toPx-0680j_4", "(F)F",
        .f32 dp :: .ext (.measureScope d) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 (dp * d) :: rest })
    | "androidx/compose/foundation/gestures/DraggableAnchors", "closestAnchor", "(F)Ljava/lang/Object;",
        .f32 pos :: anchorsRef :: rest =>
      let subSt := ldContractInitState [(0, anchorsRef), (1, .f32 pos)] st.heap st.jvmHeap
      match Jvm.runJvmResFast ldContractBaseHooks 30 ContinuousDraggableAnchors_closestAnchor_prog 0
          ContinuousDraggableAnchors_closestAnchor_prog subSt with
      | some (ret, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
      | none => .inr none
    | _, _, _, _ => .inr none

/-! ### Signed 32-Bit Arithmetic & Canonical Geometry Helpers -/

private theorem ldContract_bmod_eq_self (z : Int)
    (hlo : -2147483648 ≤ z) (hhi : z < 2147483648) :
    z.bmod (2 ^ 32) = z := by
  unfold Int.bmod
  dsimp only
  split <;> omega

private theorem ldContract_u32ToInt_ofInt (z : Int) (h0 : 0 ≤ z) (hlt : z < 2147483648) :
    ldContractU32ToInt (ldContractIntToU32 z) = z := by
  unfold ldContractU32ToInt ldContractIntToU32
  have hbv : (UInt32.ofNat z.toNat).toBitVec = BitVec.ofInt 32 z := by
    have hz : z = ↑z.toNat := by omega
    rw [hz, BitVec.ofInt_natCast]
    rfl
  rw [hbv, BitVec.toInt_ofInt]
  exact ldContract_bmod_eq_self z (by omega) hlt

private theorem ldContract_sub_toInt (a b : Int)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hle : b ≤ a) (halt : a < 2147483648) :
    ldContractU32ToInt (ldContractIntToU32 a - ldContractIntToU32 b) = a - b := by
  have ha : (ldContractIntToU32 a).toBitVec.toInt = a := ldContract_u32ToInt_ofInt a ha0 halt
  have hb : (ldContractIntToU32 b).toBitVec.toInt = b := ldContract_u32ToInt_ofInt b hb0 (by omega)
  unfold ldContractU32ToInt
  rw [UInt32.toBitVec_sub, BitVec.toInt_sub, ha, hb]
  exact ldContract_bmod_eq_self (a - b) (by omega) (by omega)

private theorem ldContract_sdiv2_toInt (a : Int) (ha0 : 0 ≤ a) (halt : a < 2147483648) :
    ldContractU32ToInt (UInt32.ofBitVec ((ldContractIntToU32 a).toBitVec.sdiv (2 : UInt32).toBitVec)) = a / 2 := by
  unfold ldContractU32ToInt
  rw [UInt32.toBitVec_ofBitVec, BitVec.toInt_sdiv]
  have h1 : (ldContractIntToU32 a).toBitVec.toInt = a := ldContract_u32ToInt_ofInt a ha0 halt
  have h2 : ((2 : UInt32).toBitVec).toInt = 2 := by decide
  rw [h1, h2, Int.tdiv_eq_ediv_of_nonneg ha0]
  exact ldContract_bmod_eq_self (a / 2) (by omega) (by omega)

private theorem ldContract_divX_toInt (listPaneWidth dividerW : Int)
    (hL0 : 0 ≤ listPaneWidth) (hLlt : listPaneWidth < 2147483648)
    (hD0 : 0 ≤ dividerW) (hDlt : dividerW < 2147483648) :
    ldContractU32ToInt
      (ldContractIntToU32 listPaneWidth -
        UInt32.ofBitVec ((ldContractIntToU32 dividerW).toBitVec.sdiv (2 : UInt32).toBitVec)) =
      listPaneWidth - dividerW / 2 := by
  have hL : (ldContractIntToU32 listPaneWidth).toBitVec.toInt = listPaneWidth :=
    ldContract_u32ToInt_ofInt listPaneWidth hL0 hLlt
  have hD : (UInt32.ofBitVec ((ldContractIntToU32 dividerW).toBitVec.sdiv (2 : UInt32).toBitVec)).toBitVec.toInt =
      dividerW / 2 := ldContract_sdiv2_toInt dividerW hD0 hDlt
  unfold ldContractU32ToInt
  rw [UInt32.toBitVec_sub, BitVec.toInt_sub, hL, hD]
  exact ldContract_bmod_eq_self (listPaneWidth - dividerW / 2) (by omega) (by omega)

/-- Canonical screen rectangle `[0, windowW) × [0, windowH)`. -/
def ldBoundsScreenRect (windowW windowH : Int) : LayoutRect :=
  { left := 0, top := 0, right := windowW, bottom := windowH }

/-- Construct the full `PlacedNode` tree from the bytecode's measured size and emitted `placedNodes`. -/
def ldBoundsBuildRoot (measW measH : UInt32) (children : List PlacedNode) : PlacedNode :=
  { tag := "ListDetailPaneScaffold"
    boundsInRoot := LayoutRect.ofOriginSize
      { x := 0, y := 0 }
      { width := ldContractU32ToInt measW, height := ldContractU32ToInt measH }
    zIndex := 0
    children := children }

/-- Construct the initial `LdContractHeap` for `ListDetailPaneScaffold` under `(dir, windowW, windowH)`
    with desired child widths `(startInsets, endInsets, dividerW)` (clamped by `Constraints`). -/
def ldContractMakeHeap
    (dir : LayoutDirectionModel) (windowW windowH startInsets endInsets dividerW : Int) :
    LdContractHeap :=
  { constraintsEnv := [(0, { minW := 0, maxW := windowW, minH := 0, maxH := windowH })]
    nextConstraintId := 1
    storedAnchorsRef := none
    layoutDir := dir
    parentWidth := windowW
    desiredSize := fun t =>
      match t with
      | .startInsets => (startInsets, windowH)
      | .endInsets => (endInsets, windowH)
      | .divider => (dividerW, windowH)
      | .list => (windowW, windowH)
      | .detail => (windowW, windowH)
    placedNodes := [] }

/-- Concrete un-stubbed bytecode runner for `ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1`
    composed with real lifted `ContinuousDraggableAnchors.<init>` + `closestAnchor` bytecode,
    faithful `listDetailRoundToInt?`, full 4-field `Constraints`, and signed `placeRelative`
    coordinates. Notice `listPaneWidth` is NOT passed as an input: it is computed entirely by the
    JVM bytecode! -/
def ldBoundsInvokeMeasureAndPlace
    (dir : LayoutDirectionModel)
    (windowW windowH startInsets endInsets dividerW : Int)
    (minPaneWidth density targetVal offset : Float32) :
    Option ComposeLife.UiMobile.Contract.ListDetailPlacedRects :=
  let hp := ldContractMakeHeap dir windowW windowH startInsets endInsets dividerW
  let jh0 : Jvm.JvmHeap LdContractExt :=
    { objects := #[.instance ldBoundsClsPolicy
        [("$minPaneWidth", .f32 minPaneWidth),
         ("$anchoredDraggableState", .ext (.draggableState targetVal offset))]] }
  match Jvm.runJvmRes ldContractHooks 80
      ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_prog
      (ldContractInitState
        [(0, .heapRef 0), (1, .ext (.measureScope density)),
         (2, .ext .measurableMap), (3, .i64 0)]
        hp jh0) with
  | some (.ext (.measureResult measW measH
      (.ext (.placementLambda dragW tv off sw sh minPx cHandle))), measEndSt) =>
    match Jvm.runJvmRes ldContractHooks 140
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_3p2s80s_lambda_0_prog
        (ldContractInitState
          [(0, .f32 dragW),
           (1, .ext (.draggableState tv off)),
           (2, .ext (.placeable .startInsets sw sh)),
           (3, .f32 minPx),
           (4, .i64 cHandle),
           (6, .ext .measurableMap),
           (7, .ext .placementScope)]
          measEndSt.heap {}) with
    | some (.ext .unitObj, placeEndSt) =>
      match placeEndSt.heap.placedNodes with
      | [listNode, detailNode, dividerNode] =>
        some
          { measuredWidth := ldContractU32ToInt measW
            measuredHeight := ldContractU32ToInt measH
            listRect := listNode.boundsInRoot
            detailRect := detailNode.boundsInRoot
            dividerRect := dividerNode.boundsInRoot }
      | _ => none
    | _ => none
  | _ => none

private theorem ldContract_closestAnchor_eval
    (minV maxV offset : Float32) (hp : LdContractHeap)
    (hRange : ¬(minV > maxV)) :
    let jhAnchors : Jvm.JvmHeap LdContractExt :=
      { objects := #[.instance ldBoundsClsAnchors
          [("size", .i32 1),
           ("maxAnchoredDraggablePosition", .f32 maxV),
           ("minAnchoredDraggablePosition", .f32 minV)]] }
    let curFrac := (ComposeLife.UiMobile.Contract.listDetailCoerceIn offset minV maxV - minV) / (maxV - minV)
    Jvm.runJvmResFast ldContractBaseHooks 30 ContinuousDraggableAnchors_closestAnchor_prog 0
      ContinuousDraggableAnchors_closestAnchor_prog
      (ldContractInitState [(0, .heapRef 0), (1, .f32 offset)] hp jhAnchors) =
      some (.ext (.boxedFloat curFrac),
        ⟨16, [.ext (.boxedFloat curFrac)],
         (ldContractInitState [(0, .heapRef 0), (1, .f32 offset)] hp jhAnchors).locals,
         jhAnchors, hp⟩) := by
  intro jhAnchors curFrac
  let prog := ContinuousDraggableAnchors_closestAnchor_prog
  let st0 := ldContractInitState [(0, .heapRef 0), (1, .f32 offset)] hp jhAnchors
  let st5 : LdContractState :=
    ⟨5, [.f32 maxV, .f32 minV, .f32 offset], st0.locals, jhAnchors, hp⟩
  have hStep5 : Jvm.stepFastN ldContractBaseHooks 5 30 prog 0 prog st0 =
      some (25, 5, prog.drop 5, st5) := by jvm_rfl
  rw [Jvm.runJvmResFast_of_stepFastN ldContractBaseHooks 5 30 prog 0 prog st0 25 5 (prog.drop 5) st5 hStep5]
  have hDrop5 : prog.drop 5 = .invokestatic "kotlin/ranges/RangesKt" "coerceIn" "(FFF)F" :: prog.drop 6 := rfl
  rw [hDrop5]
  let st6 : LdContractState :=
    ⟨6, [.f32 (ComposeLife.UiMobile.Contract.listDetailCoerceIn offset minV maxV)], st0.locals, jhAnchors, hp⟩
  have hStep6 : Jvm.stepInstr ldContractBaseHooks
      (.invokestatic "kotlin/ranges/RangesKt" "coerceIn" "(FFF)F") st5 = Sum.inl (some st6) := by
    change (if minV > maxV then Sum.inr none else Sum.inl (some st6)) = Sum.inl (some st6)
    simp only [hRange, ↓reduceIte]
  rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := ldContractBaseHooks) rfl (fun h => by cases h.1) hStep6 rfl]
  jvm_rfl

/-! ### Un-Stubbed End-to-End Bytecode Extraction & Cross-Module Contract Discharge -/

/-- **End-to-End Bytecode-to-LayoutRect Extraction Theorem**:
    Executes BOTH lifted `ListDetailPaneScaffold` bytecode programs (`measure-3p2s80s` followed by
    `measure_3p2s80s$lambda$0`) composed with real lifted `ContinuousDraggableAnchors.<init>` and
    `ContinuousDraggableAnchors.closestAnchor` bytecode, faithful `listDetailRoundToInt?`, full
    4-field `Constraints`, and signed `placeRelative` coordinates across both
    `LayoutDirectionModel.ltr` and `.rtl`. -/
theorem listDetail_bytecode_extracts_bounds
    (dir : LayoutDirectionModel)
    (windowW windowH startInsets endInsets dividerW listPaneWidth : Int)
    (minPaneWidth density targetVal offset : Float32)
    (hValid : ComposeLife.UiMobile.Contract.ListDetailLayoutValidParams
      windowW windowH startInsets endInsets dividerW listPaneWidth minPaneWidth density offset) :
    let hp0 := ldContractMakeHeap dir windowW windowH startInsets endInsets dividerW
    let jh0 : Jvm.JvmHeap LdContractExt :=
      { objects := #[.instance ldBoundsClsPolicy
          [("$minPaneWidth", .f32 minPaneWidth),
           ("$anchoredDraggableState", .ext (.draggableState targetVal offset))]] }
    let listR := ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect dir windowW 0 0 listPaneWidth windowH
    let detailR := ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect dir windowW listPaneWidth 0 (windowW - listPaneWidth) windowH
    let divR := ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect dir windowW (listPaneWidth - dividerW / 2) 0 dividerW windowH
    ∃ (measEndSt placeEndSt : LdContractState) (dragW minPx : Float32)
      (measW measH sw sh : UInt32) (cHandle : UInt64)
      (listNode detailNode dividerNode : PlacedNode),
      Jvm.runJvmRes ldContractHooks 80
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_prog
        (ldContractInitState
          [(0, .heapRef 0), (1, .ext (.measureScope density)),
           (2, .ext .measurableMap), (3, .i64 0)]
          hp0 jh0) =
        some (.ext (.measureResult measW measH
          (.ext (.placementLambda dragW targetVal offset sw sh minPx cHandle))), measEndSt) ∧
      Jvm.runJvmRes ldContractHooks 140
        ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_3p2s80s_lambda_0_prog
        (ldContractInitState
          [(0, .f32 dragW),
           (1, .ext (.draggableState targetVal offset)),
           (2, .ext (.placeable .startInsets sw sh)),
           (3, .f32 minPx),
           (4, .i64 cHandle),
           (6, .ext .measurableMap),
           (7, .ext .placementScope)]
          measEndSt.heap {}) =
        some (.ext .unitObj, placeEndSt) ∧
      ldContractU32ToInt measW = windowW ∧
      ldContractU32ToInt measH = windowH ∧
      (ldBoundsBuildRoot measW measH placeEndSt.heap.placedNodes).boundsInRoot =
        ldBoundsScreenRect windowW windowH ∧
      placeEndSt.heap.placedNodes = [listNode, detailNode, dividerNode] ∧
      listNode = { tag := "List", boundsInRoot := listR, zIndex := 0 } ∧
      detailNode = { tag := "Detail", boundsInRoot := detailR, zIndex := 0 } ∧
      dividerNode = { tag := "Divider", boundsInRoot := divR, zIndex := 0 } := by
  have hW_pos := hValid.windowW_pos
  have hH_pos := hValid.windowH_pos
  have hW_i32 := hValid.windowW_i32
  have hH_i32 := hValid.windowH_i32
  have hS_nn := hValid.startInsets_nonneg
  have hE_nn := hValid.endInsets_nonneg
  have hIns_lt := hValid.insets_lt_windowW
  have hRange := hValid.anchors_range_valid
  have hRounded := hValid.roundToInt_eq
  have hD_nn := hValid.dividerW_nonneg
  have hD_le := hValid.dividerW_le_windowW
  have hO_lo := hValid.listPaneWidth_ge_halfDiv
  have hO_hi := hValid.listPaneWidth_le_max
  have hS_le_W : startInsets ≤ windowW := by omega
  have hE_le_W : endInsets ≤ windowW := by omega
  have hO_nn : 0 ≤ listPaneWidth := by omega
  have hO_le_W : listPaneWidth ≤ windowW := by omega
  let cScreen : LdContractConstraints :=
    { minW := 0, maxW := windowW, minH := 0, maxH := windowH }
  let hp0 := ldContractMakeHeap dir windowW windowH startInsets endInsets dividerW
  let jh0 : Jvm.JvmHeap LdContractExt :=
    { objects := #[.instance ldBoundsClsPolicy
        [("$minPaneWidth", .f32 minPaneWidth),
         ("$anchoredDraggableState", .ext (.draggableState targetVal offset))]] }
  have hStartW : cScreen.constrainW startInsets = startInsets := by
    unfold cScreen LdContractConstraints.constrainW; dsimp only; omega
  have hEndW : cScreen.constrainW endInsets = endInsets := by
    unfold cScreen LdContractConstraints.constrainW; dsimp only; omega
  have hDivW : cScreen.constrainW dividerW = dividerW := by
    unfold cScreen LdContractConstraints.constrainW; dsimp only; omega
  have hFullH : cScreen.constrainH windowH = windowH := by
    unfold cScreen LdContractConstraints.constrainH; dsimp only; omega
  have h0U : ldContractU32ToInt 0 = 0 := by decide
  have hWU : ldContractU32ToInt (ldContractIntToU32 windowW) = windowW :=
    ldContract_u32ToInt_ofInt windowW (by omega) hW_i32
  have hHU : ldContractU32ToInt (ldContractIntToU32 windowH) = windowH :=
    ldContract_u32ToInt_ofInt windowH (by omega) hH_i32
  have hDU : ldContractU32ToInt (ldContractIntToU32 dividerW) = dividerW :=
    ldContract_u32ToInt_ofInt dividerW hD_nn (by omega)
  have hLU : ldContractU32ToInt (ldContractIntToU32 listPaneWidth) = listPaneWidth :=
    ldContract_u32ToInt_ofInt listPaneWidth hO_nn (by omega)
  have hDetU : ldContractU32ToInt (ldContractIntToU32 windowW - ldContractIntToU32 listPaneWidth) =
      windowW - listPaneWidth :=
    ldContract_sub_toInt windowW listPaneWidth (by omega) hO_nn hO_le_W hW_i32
  have hDivXU :
      ldContractU32ToInt
        (ldContractIntToU32 listPaneWidth -
          UInt32.ofBitVec ((ldContractIntToU32 dividerW).toBitVec.sdiv (2 : UInt32).toBitVec)) =
        listPaneWidth - dividerW / 2 :=
    ldContract_divX_toInt listPaneWidth dividerW hO_nn (by omega) hD_nn (by omega)
  have hCopyStartC :
      ({ minW := ldContractU32ToInt 0, maxW := cScreen.maxW, minH := cScreen.minH, maxH := cScreen.maxH } :
        LdContractConstraints) = cScreen := by
    rw [h0U]
  let wU := ldContractIntToU32 windowW
  let hU := ldContractIntToU32 windowH
  let sU := ldContractIntToU32 startInsets
  let eU := ldContractIntToU32 endInsets
  let divU := ldContractIntToU32 dividerW
  let listU := ldContractIntToU32 listPaneWidth
  let minPx := minPaneWidth * density
  let dragW := ComposeLife.UiMobile.Contract.listDetailFreeSpaceF32 windowW startInsets endInsets minPaneWidth density
  let maxPos := ComposeLife.UiMobile.Contract.listDetailCoerceAtLeast dragW (Float32.ofBits 0)
  let curFrac :=
    (ComposeLife.UiMobile.Contract.listDetailCoerceIn offset (Float32.ofBits 0) maxPos - Float32.ofBits 0) /
    (maxPos - Float32.ofBits 0)
  let hpAfterMeas : LdContractHeap :=
    { hp0 with
      constraintsEnv := [(2, cScreen), (1, cScreen), (0, cScreen)]
      nextConstraintId := 3 }
  have hMeas :
      ∃ measEndSt,
        Jvm.runJvmRes ldContractHooks 80
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_prog
          (ldContractInitState
            [(0, .heapRef 0), (1, .ext (.measureScope density)),
             (2, .ext .measurableMap), (3, .i64 0)]
            hp0 jh0) =
          some (.ext (.measureResult wU hU
            (.ext (.placementLambda dragW targetVal offset sU hU minPx 0))), measEndSt) ∧
        measEndSt.heap = hpAfterMeas := by
    let rawC1 : LdContractConstraints :=
      { minW := ldContractU32ToInt 0, maxW := cScreen.maxW, minH := cScreen.minH, maxH := cScreen.maxH }
    let rawSW := ldContractIntToU32 (rawC1.constrainW startInsets)
    let rawSH := ldContractIntToU32 (rawC1.constrainH windowH)
    let rawEW := ldContractIntToU32 (rawC1.constrainW endInsets)
    let rawDragW := Jvm.i32ToFloat32 (wU - rawSW - rawEW) - minPx * Jvm.i32ToFloat32 2
    let rawHp : LdContractHeap :=
      { hp0 with
        constraintsEnv := [(2, rawC1), (1, rawC1), (0, cScreen)]
        nextConstraintId := 3 }
    have hRaw :
        ∃ measEndSt,
          Jvm.runJvmRes ldContractHooks 80
            ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_prog
            (ldContractInitState
              [(0, .heapRef 0), (1, .ext (.measureScope density)),
               (2, .ext .measurableMap), (3, .i64 0)]
              hp0 jh0) =
            some (.ext (.measureResult wU hU
              (.ext (.placementLambda rawDragW targetVal offset rawSW rawSH minPx 0))), measEndSt) ∧
          measEndSt.heap = rawHp :=
      Jvm.runJvmRes_exists_of_proj ldContractHooks 80 _ _ _ (fun s => s.heap) rawHp rfl (by jvm_rfl)
    have hEqC1 : rawC1 = cScreen := hCopyStartC
    have hEqSW : rawSW = sU := by dsimp only [rawSW, sU]; rw [hEqC1, hStartW]
    have hEqSH : rawSH = hU := by dsimp only [rawSH, hU]; rw [hEqC1, hFullH]
    have hEqEW : rawEW = eU := by dsimp only [rawEW, eU]; rw [hEqC1, hEndW]
    have hEqDrag : rawDragW = dragW := by
      dsimp only [rawDragW, dragW, ComposeLife.UiMobile.Contract.listDetailFreeSpaceF32, wU, sU, eU, minPx,
        ldContractIntToU32]
      rw [hEqSW, hEqEW]; rfl
    have hEqHp : rawHp = hpAfterMeas := by dsimp only [rawHp, hpAfterMeas]; rw [hEqC1]
    rcases hRaw with ⟨mSt, hm1, hm2⟩
    rw [hEqDrag, hEqSW, hEqSH] at hm1
    rw [hEqHp] at hm2
    exact ⟨mSt, hm1, hm2⟩
  let listR := ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect dir windowW 0 0 listPaneWidth windowH
  let detailR := ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect dir windowW listPaneWidth 0 (windowW - listPaneWidth) windowH
  let divR := ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect dir windowW (listPaneWidth - dividerW / 2) 0 dividerW windowH
  let listNode : PlacedNode := { tag := "List", boundsInRoot := listR, zIndex := 0 }
  let detailNode : PlacedNode := { tag := "Detail", boundsInRoot := detailR, zIndex := 0 }
  let dividerNode : PlacedNode := { tag := "Divider", boundsInRoot := divR, zIndex := 0 }
  have hPlace :
      ∃ placeEndSt,
        Jvm.runJvmRes ldContractHooks 140
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_3p2s80s_lambda_0_prog
          (ldContractInitState
            [(0, .f32 dragW),
             (1, .ext (.draggableState targetVal offset)),
             (2, .ext (.placeable .startInsets sU hU)),
             (3, .f32 minPx),
             (4, .i64 0),
             (6, .ext .measurableMap),
             (7, .ext .placementScope)]
            hpAfterMeas {}) =
          some (.ext .unitObj, placeEndSt) ∧
        placeEndSt.heap.placedNodes = [listNode, detailNode, dividerNode] := by
    let prog := ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_3p2s80s_lambda_0_prog
    let st0 := ldContractInitState
      [(0, .f32 dragW),
       (1, .ext (.draggableState targetVal offset)),
       (2, .ext (.placeable .startInsets sU hU)),
       (3, .f32 minPx),
       (4, .i64 0),
       (6, .ext .measurableMap),
       (7, .ext .placementScope)]
      hpAfterMeas {}
    let jhAnchors : Jvm.JvmHeap LdContractExt :=
      { objects := #[.instance ldBoundsClsAnchors
          [("size", .i32 1),
           ("maxAnchoredDraggablePosition", .f32 maxPos),
           ("minAnchoredDraggablePosition", .f32 (Float32.ofBits 0))]] }
    let hpAnchors : LdContractHeap :=
      { hpAfterMeas with storedAnchorsRef := some (.heapRef 0) }
    let locs24 : Nat → LdContractVal :=
      Jvm.setLocal (Jvm.setLocal st0.locals 8 (.f32 (Float32.ofBits 0))) 9 (.f32 maxPos)
    let st24 : LdContractState :=
      ⟨24, [.f32 offset, .heapRef 0], locs24, jhAnchors, hpAnchors⟩
    let listF : Float32 := Jvm.i32ToFloat32 sU + minPx + dragW * curFrac
    let locs50 : Nat → LdContractVal :=
      Jvm.setLocal (Jvm.setLocal locs24 10 (.f32 curFrac)) 11 (.f32 (dragW * curFrac))
    let st50 : LdContractState :=
      ⟨50, [.f32 listF], locs50, jhAnchors, hpAnchors⟩
    let rawListC : LdContractConstraints :=
      { minW := ldContractU32ToInt listU, maxW := ldContractU32ToInt listU,
        minH := cScreen.minH, maxH := cScreen.maxH }
    let rawDetC : LdContractConstraints :=
      { minW := ldContractU32ToInt (wU - listU), maxW := ldContractU32ToInt (wU - listU),
        minH := cScreen.minH, maxH := cScreen.maxH }
    let rawListW := ldContractIntToU32 (rawListC.constrainW windowW)
    let rawListH := ldContractIntToU32 (rawListC.constrainH windowH)
    let rawDetW := ldContractIntToU32 (rawDetC.constrainW windowW)
    let rawDetH := ldContractIntToU32 (rawDetC.constrainH windowH)
    let rawDivW := ldContractIntToU32 (cScreen.constrainW dividerW)
    let rawDivH := ldContractIntToU32 (cScreen.constrainH windowH)
    let rawDivX := listU - UInt32.ofBitVec (rawDivW.toBitVec.sdiv (2 : UInt32).toBitVec)
    let rawListNode : PlacedNode :=
      { tag := "List"
        boundsInRoot := ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect
          dir windowW (ldContractU32ToInt 0) (ldContractU32ToInt 0)
          (ldContractU32ToInt rawListW) (ldContractU32ToInt rawListH)
        zIndex := 0 }
    let rawDetNode : PlacedNode :=
      { tag := "Detail"
        boundsInRoot := ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect
          dir windowW (ldContractU32ToInt listU) (ldContractU32ToInt 0)
          (ldContractU32ToInt rawDetW) (ldContractU32ToInt rawDetH)
        zIndex := 0 }
    let rawDivNode : PlacedNode :=
      { tag := "Divider"
        boundsInRoot := ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect
          dir windowW (ldContractU32ToInt rawDivX) (ldContractU32ToInt 0)
          (ldContractU32ToInt rawDivW) (ldContractU32ToInt rawDivH)
        zIndex := 0 }
    have hRawListW : rawListW = listU := by
      dsimp only [rawListW, rawListC, LdContractConstraints.constrainW]
      rw [hLU]; congr 1; omega
    have hRawListH : rawListH = hU := by
      change ldContractIntToU32 (cScreen.constrainH windowH) = hU
      rw [hFullH]
    have hRawDetW : rawDetW = ldContractIntToU32 (windowW - listPaneWidth) := by
      dsimp only [rawDetW, rawDetC, LdContractConstraints.constrainW]
      rw [hDetU]; congr 1; omega
    have hRawDetH : rawDetH = hU := by
      change ldContractIntToU32 (cScreen.constrainH windowH) = hU
      rw [hFullH]
    have hRawDivW : rawDivW = divU := by
      dsimp only [rawDivW, divU]; rw [hDivW]
    have hRawDivH : rawDivH = hU := by
      dsimp only [rawDivH, hU]; rw [hFullH]
    have hNodesEq : (([] ++ [rawListNode]) ++ [rawDetNode]) ++ [rawDivNode] =
        [listNode, detailNode, dividerNode] := by
      have hDetInt : ldContractU32ToInt (ldContractIntToU32 (windowW - listPaneWidth)) =
          windowW - listPaneWidth :=
        ldContract_u32ToInt_ofInt (windowW - listPaneWidth) (by omega) (by omega)
      simp only [List.nil_append, List.cons_append, rawListNode, rawDetNode, rawDivNode,
        listNode, detailNode, dividerNode, listR, detailR, divR, rawDivX,
        hRawListW, hRawListH, hRawDetW, hRawDetH, hRawDivW, hRawDivH,
        listU, hU, divU, h0U, hLU, hHU, hDU, hDivXU, hDetInt]
    rw [← hNodesEq]
    apply Jvm.runJvmRes_exists_of_proj ldContractHooks 140 prog st0 (.ext .unitObj)
      (fun s => s.heap.placedNodes) ((([] ++ [rawListNode]) ++ [rawDetNode]) ++ [rawDivNode]) rfl
    have hStep24 : Jvm.stepFastN ldContractHooks 24 140 prog 0 prog st0 =
        some (116, 24, prog.drop 24, st24) := by jvm_rfl
    rw [Jvm.runJvmResFast_of_stepFastN ldContractHooks 24 140 prog 0 prog st0 116 24 (prog.drop 24) st24 hStep24]
    have hDrop24 : prog.drop 24 =
        .invokeinterface "androidx/compose/foundation/gestures/DraggableAnchors" "closestAnchor" "(F)Ljava/lang/Object;" ::
          prog.drop 25 := rfl
    rw [hDrop24]
    let st25 : LdContractState :=
      ⟨25, [.ext (.boxedFloat curFrac)], locs24, jhAnchors, hpAnchors⟩
    have hClosest := ldContract_closestAnchor_eval (Float32.ofBits 0) maxPos offset hpAnchors hRange
    have hStep25 : Jvm.stepInstr ldContractHooks
        (.invokeinterface "androidx/compose/foundation/gestures/DraggableAnchors" "closestAnchor" "(F)Ljava/lang/Object;")
        st24 = Sum.inl (some st25) := by
      change (match Jvm.runJvmResFast ldContractBaseHooks 30 ContinuousDraggableAnchors_closestAnchor_prog 0
          ContinuousDraggableAnchors_closestAnchor_prog
          (ldContractInitState [(0, .heapRef 0), (1, .f32 offset)] hpAnchors jhAnchors) with
        | some (ret, endSt) =>
          Sum.inl (some { st24 with pc := 25, stack := ret :: [], jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => Sum.inr none) = Sum.inl (some st25)
      rw [hClosest]
    rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := ldContractHooks) rfl (fun h => by cases h.1) hStep25 rfl]
    have hStep50 : Jvm.stepFastN ldContractHooks 16 115 prog 25 (prog.drop 25) st25 =
        some (99, 50, prog.drop 50, st50) := by jvm_rfl
    rw [Jvm.runJvmResFast_of_stepFastN ldContractHooks 16 115 prog 25 (prog.drop 25) st25 99 50 (prog.drop 50) st50 hStep50]
    have hDrop50 : prog.drop 50 = .invokestatic "kotlin/math/MathKt" "roundToInt" "(F)I" :: prog.drop 51 := rfl
    rw [hDrop50]
    let st51 : LdContractState :=
      ⟨51, [.i32 listU], locs50, jhAnchors, hpAnchors⟩
    have hListFEq : listF = ComposeLife.UiMobile.Contract.listDetailListPaneWidthF32
        windowW startInsets endInsets minPaneWidth density offset := rfl
    have hStep51 : Jvm.stepInstr ldContractHooks
        (.invokestatic "kotlin/math/MathKt" "roundToInt" "(F)I") st50 = Sum.inl (some st51) := by
      change (match ComposeLife.UiMobile.Contract.listDetailRoundToInt? listF with
        | some r => Sum.inl (some { st50 with pc := 51, stack := .i32 r :: [] })
        | none => Sum.inr none) = Sum.inl (some st51)
      rw [hListFEq, hRounded]
      rfl
    rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := ldContractHooks) rfl (fun h => by cases h.1) hStep51 rfl]
    jvm_rfl
  rcases hMeas with ⟨mSt, hMeasEq, hMeasHp⟩
  rcases hPlace with ⟨pSt, hPlaceEq, hPlacedEq⟩
  dsimp only
  refine ⟨mSt, pSt, dragW, minPx, wU, hU, sU, hU, 0, listNode, detailNode, dividerNode,
    hMeasEq, ?_, hWU, hHU, ?_, hPlacedEq, rfl, rfl, rfl⟩
  · rw [hMeasHp]; exact hPlaceEq
  · unfold ldBoundsBuildRoot ldBoundsScreenRect LayoutRect.ofOriginSize
    dsimp only
    rw [hWU, hHU, Int.zero_add, Int.zero_add]

/-- Un-stubbed cross-module contract discharge for `ListDetailPaneScaffold`'s two-pane `MeasurePolicy`
    (`ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1.measure-3p2s80s` +
    `measure_3p2s80s$lambda$0` composed with real lifted `ContinuousDraggableAnchors.<init>` +
    `closestAnchor`, faithful `listDetailRoundToInt?`, full 4-field `Constraints`, and signed
    `placeRelative` coordinates) across both `LayoutDirectionModel.ltr` and `.rtl`. -/
theorem listDetailMeasurePolicy_satisfies_contract :
    ComposeLife.UiMobile.Contract.ListDetailMeasurePolicyCalleeContract
      ldBoundsInvokeMeasureAndPlace := by
  intro dir windowW windowH startInsets endInsets dividerW listPaneWidth
    minPaneWidth density targetVal offset hValid
  have hH_pos := hValid.windowH_pos
  have hD_nn := hValid.dividerW_nonneg
  have hO_lo := hValid.listPaneWidth_ge_halfDiv
  have hO_hi := hValid.listPaneWidth_le_max
  obtain ⟨mSt, pSt, dragW, minPx, measW, measH, sw, sh, cH, listN, detailN, divN,
    hMeas, hPlace, hMW, hMH, hRoot, hPlaced, hL, hD, hV⟩ :=
    listDetail_bytecode_extracts_bounds dir windowW windowH startInsets endInsets dividerW listPaneWidth
      minPaneWidth density targetVal offset hValid
  let listR := ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect dir windowW 0 0 listPaneWidth windowH
  let detailR := ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect dir windowW listPaneWidth 0 (windowW - listPaneWidth) windowH
  let divR := ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect dir windowW (listPaneWidth - dividerW / 2) 0 dividerW windowH
  have hInvoke :
      ldBoundsInvokeMeasureAndPlace
        dir windowW windowH startInsets endInsets dividerW minPaneWidth density targetVal offset =
      some
        { measuredWidth := windowW
          measuredHeight := windowH
          listRect := listR
          detailRect := detailR
          dividerRect := divR } := by
    unfold ldBoundsInvokeMeasureAndPlace
    dsimp only
    rw [hMeas]
    dsimp only
    rw [hPlace]
    dsimp only
    rw [hPlaced, hL, hD, hV, hMW, hMH]
  clear hMeas hPlace hRoot hPlaced hL hD hV hMW hMH mSt pSt
  refine ⟨{ measuredWidth := windowW
            measuredHeight := windowH
            listRect := listR
            detailRect := detailR
            dividerRect := divR }, hInvoke, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases dir <;>
      unfold listR ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.containedIn LayoutRect.ofOriginSize <;>
      dsimp only <;> omega
  · cases dir <;>
      unfold detailR ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.containedIn LayoutRect.ofOriginSize <;>
      dsimp only <;> omega
  · cases dir <;>
      unfold divR ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.containedIn LayoutRect.ofOriginSize <;>
      dsimp only <;> omega
  · cases dir
    · left
      unfold listR detailR ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.ofOriginSize
      dsimp only; omega
    · right; left
      unfold listR detailR ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.ofOriginSize
      dsimp only; omega
  · intro hLtr; subst hLtr
    unfold listR detailR ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.ofOriginSize
    dsimp only; omega
  · intro hRtl; subst hRtl
    unfold listR detailR ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.ofOriginSize
    dsimp only; omega
  · cases dir <;>
      unfold listR detailR ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.width LayoutRect.ofOriginSize <;>
      dsimp only <;> omega

/-! ### Required Symbolic Geometry, Containment, Coverage, Hit-Testing, and Parametric Text Theorems -/

/-- **(a) Disjoint Panes Theorem**:
    The un-stubbed bytecode-placed `"List"` and `"Detail"` pane bounding rectangles are ALWAYS
    disjoint across both `.ltr` (`listRect.right ≤ detailRect.left`) and `.rtl`
    (`detailRect.right ≤ listRect.left`). -/
theorem listDetail_panes_disjoint
    (dir : LayoutDirectionModel)
    (windowW windowH startInsets endInsets dividerW listPaneWidth : Int)
    (minPaneWidth density targetVal offset : Float32)
    (hValid : ComposeLife.UiMobile.Contract.ListDetailLayoutValidParams
      windowW windowH startInsets endInsets dividerW listPaneWidth minPaneWidth density offset) :
    ∃ res,
      ldBoundsInvokeMeasureAndPlace
        dir windowW windowH startInsets endInsets dividerW minPaneWidth density targetVal offset =
        some res ∧
      res.listRect.disjoint res.detailRect ∧
      (dir = .ltr → res.listRect.right ≤ res.detailRect.left) ∧
      (dir = .rtl → res.detailRect.right ≤ res.listRect.left) := by
  obtain ⟨res, hInv, _, _, _, _, _, _, _, _, hDisj, hLtr, hRtl, _⟩ :=
    listDetailMeasurePolicy_satisfies_contract
      dir windowW windowH startInsets endInsets dividerW listPaneWidth
      minPaneWidth density targetVal offset hValid
  exact ⟨res, hInv, hDisj, hLtr, hRtl⟩

/-- **(b) Screen Containment Theorem**:
    The un-stubbed bytecode-placed `"List"`, `"Detail"`, and seam-straddling `"Divider"` bounds are
    ALL contained inside the screen rectangle `[0, windowW) × [0, windowH)` across both `.ltr` and
    `.rtl`. -/
theorem listDetail_panes_containedIn_screen
    (dir : LayoutDirectionModel)
    (windowW windowH startInsets endInsets dividerW listPaneWidth : Int)
    (minPaneWidth density targetVal offset : Float32)
    (hValid : ComposeLife.UiMobile.Contract.ListDetailLayoutValidParams
      windowW windowH startInsets endInsets dividerW listPaneWidth minPaneWidth density offset) :
    let screen := ldBoundsScreenRect windowW windowH
    ∃ res,
      ldBoundsInvokeMeasureAndPlace
        dir windowW windowH startInsets endInsets dividerW minPaneWidth density targetVal offset =
        some res ∧
      res.listRect.containedIn screen ∧
      res.detailRect.containedIn screen ∧
      res.dividerRect.containedIn screen := by
  obtain ⟨res, hInv, _, _, _, _, _, hL, hD, hV, _, _, _, _⟩ :=
    listDetailMeasurePolicy_satisfies_contract
      dir windowW windowH startInsets endInsets dividerW listPaneWidth
      minPaneWidth density targetVal offset hValid
  exact ⟨res, hInv, hL, hD, hV⟩

/-- **(c) Full Horizontal Coverage Theorem**:
    The un-stubbed bytecode-placed `"List"` and `"Detail"` panes seamlessly tile `[0, windowW)` with
    zero gap and zero overflow across both `.ltr` and `.rtl`. -/
theorem listDetail_fullHorizontalCoverage
    (dir : LayoutDirectionModel)
    (windowW windowH startInsets endInsets dividerW listPaneWidth : Int)
    (minPaneWidth density targetVal offset : Float32)
    (hValid : ComposeLife.UiMobile.Contract.ListDetailLayoutValidParams
      windowW windowH startInsets endInsets dividerW listPaneWidth minPaneWidth density offset) :
    ∃ res,
      ldBoundsInvokeMeasureAndPlace
        dir windowW windowH startInsets endInsets dividerW minPaneWidth density targetVal offset =
        some res ∧
      (dir = .ltr → res.listRect.left = 0 ∧ res.detailRect.right = windowW) ∧
      (dir = .rtl → res.detailRect.left = 0 ∧ res.listRect.right = windowW) ∧
      res.listRect.width + res.detailRect.width = windowW := by
  obtain ⟨res, hInv, _, _, hListEq, hDetEq, _, _, _, _, _, _, _, hTile⟩ :=
    listDetailMeasurePolicy_satisfies_contract
      dir windowW windowH startInsets endInsets dividerW listPaneWidth
      minPaneWidth density targetVal offset hValid
  refine ⟨res, hInv, ?_, ?_, hTile⟩
  · intro hLtr; subst hLtr
    rw [hListEq, hDetEq]
    unfold ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.ofOriginSize
    dsimp only; omega
  · intro hRtl; subst hRtl
    rw [hListEq, hDetEq]
    unfold ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.ofOriginSize
    dsimp only; omega

private theorem ldBounds_containsPointBool_false (r : LayoutRect) (x y : Int)
    (h : ¬ r.containsPoint x y) : r.containsPointBool x y = false := by
  cases hcb : r.containsPointBool x y with
  | false => rfl
  | true => exact absurd ((containsPointBool_eq_true_iff r x y).mp hcb) h

/-- **(d) Clean Pointer Hit-Testing Theorem**:
    On the `PlacedNode` tree constructed directly from the un-stubbed lifted `ListDetailPaneScaffold`
    bytecode across both `.ltr` and `.rtl`:
    1. Tapping any `(x, y)` in `listNode.boundsInRoot` outside `dividerNode.boundsInRoot` hits `"List"`.
    2. Tapping any `(x, y)` in `detailNode.boundsInRoot` outside `dividerNode.boundsInRoot` hits `"Detail"`.
    3. No screen point `(x, y)` is contained in both `listNode.boundsInRoot` and `detailNode.boundsInRoot`. -/
theorem listDetail_hitTest_routes_cleanly
    (dir : LayoutDirectionModel)
    (windowW windowH startInsets endInsets dividerW listPaneWidth : Int)
    (minPaneWidth density targetVal offset : Float32)
    (hValid : ComposeLife.UiMobile.Contract.ListDetailLayoutValidParams
      windowW windowH startInsets endInsets dividerW listPaneWidth minPaneWidth density offset) :
    ∃ (rootNode listNode detailNode dividerNode : PlacedNode),
      (∃ measEndSt placeEndSt dragW minPx measW measH sw sh cHandle,
        let hp0 := ldContractMakeHeap dir windowW windowH startInsets endInsets dividerW
        let jh0 : Jvm.JvmHeap LdContractExt :=
          { objects := #[.instance ldBoundsClsPolicy
              [("$minPaneWidth", .f32 minPaneWidth),
               ("$anchoredDraggableState", .ext (.draggableState targetVal offset))]] }
        Jvm.runJvmRes ldContractHooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_prog
          (ldContractInitState [(0, .heapRef 0), (1, .ext (.measureScope density)),
            (2, .ext .measurableMap), (3, .i64 0)] hp0 jh0) =
          some (.ext (.measureResult measW measH
            (.ext (.placementLambda dragW targetVal offset sw sh minPx cHandle))), measEndSt) ∧
        Jvm.runJvmRes ldContractHooks 140
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_3p2s80s_lambda_0_prog
          (ldContractInitState [(0, .f32 dragW), (1, .ext (.draggableState targetVal offset)),
            (2, .ext (.placeable .startInsets sw sh)), (3, .f32 minPx), (4, .i64 cHandle),
            (6, .ext .measurableMap), (7, .ext .placementScope)] measEndSt.heap {}) =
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
  have hD_nn := hValid.dividerW_nonneg
  have hO_lo := hValid.listPaneWidth_ge_halfDiv
  have hO_hi := hValid.listPaneWidth_le_max
  obtain ⟨mSt, pSt, dragW, minPx, mW, mH, sw, sh, cH, listN, detailN, divN,
    hM, hP, _, _, hRootB, hNodes, hL, hD, hV⟩ :=
    listDetail_bytecode_extracts_bounds dir windowW windowH startInsets endInsets dividerW listPaneWidth
      minPaneWidth density targetVal offset hValid
  let rootN := ldBoundsBuildRoot mW mH pSt.heap.placedNodes
  have hDisj : listN.boundsInRoot.disjoint detailN.boundsInRoot := by
    rw [hL, hD]
    cases dir
    · left; unfold ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.ofOriginSize; dsimp only; omega
    · right; left; unfold ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.ofOriginSize; dsimp only; omega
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
    rw [hL]; cases dir <;>
      unfold ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.containedIn LayoutRect.ofOriginSize ldBoundsScreenRect <;>
      dsimp only <;> omega
  have hDetailInScreen : detailN.boundsInRoot.containedIn (ldBoundsScreenRect windowW windowH) := by
    rw [hD]; cases dir <;>
      unfold ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.containedIn LayoutRect.ofOriginSize ldBoundsScreenRect <;>
      dsimp only <;> omega
  refine ⟨rootN, listN, detailN, divN,
    ⟨mSt, pSt, dragW, minPx, mW, mH, sw, sh, cH, hM, hP, hNodes, rfl⟩, ?_, ?_, ?_⟩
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
    ANY `LayoutDirectionModel` (`ltr` or `rtl`) & `LayoutDir`, and ANY text leaf laid out inside
    the un-stubbed bytecode-produced List pane (`listNode.boundsInRoot`), when its measured height
    fits `windowH`:
    1. Its placed bounding box is strictly `containedIn listNode.boundsInRoot`, and
    2. It suffers zero horizontal or vertical clipping (its placed size equals the exact
       oracle-measured size). -/
theorem listDetail_parametricText_inBounds
    (dir : LayoutDirectionModel)
    (windowW windowH startInsets endInsets dividerW listPaneWidth : Int)
    (minPaneWidth density targetVal offset : Float32)
    (hValid : ComposeLife.UiMobile.Contract.ListDetailLayoutValidParams
      windowW windowH startInsets endInsets dividerW listPaneWidth minPaneWidth density offset)
    (oracle : TextMetricsOracle) (minLineHeight : Int)
    (hOracle : ValidTextMetrics oracle minLineHeight)
    (textDir : LayoutDir) (textTag content : String)
    (hHeightFits : (oracle.measure content listPaneWidth).height ≤ windowH) :
    ∃ (listNode : PlacedNode),
      (∃ measEndSt placeEndSt dragW minPx measW measH sw sh cHandle detailNode dividerNode,
        let hp0 := ldContractMakeHeap dir windowW windowH startInsets endInsets dividerW
        let jh0 : Jvm.JvmHeap LdContractExt :=
          { objects := #[.instance ldBoundsClsPolicy
              [("$minPaneWidth", .f32 minPaneWidth),
               ("$anchoredDraggableState", .ext (.draggableState targetVal offset))]] }
        Jvm.runJvmRes ldContractHooks 80 ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_prog
          (ldContractInitState [(0, .heapRef 0), (1, .ext (.measureScope density)),
            (2, .ext .measurableMap), (3, .i64 0)] hp0 jh0) =
          some (.ext (.measureResult measW measH
            (.ext (.placementLambda dragW targetVal offset sw sh minPx cHandle))), measEndSt) ∧
        Jvm.runJvmRes ldContractHooks 140
          ListDetailPaneScaffoldKt_ListDetailPaneScaffold_1_2_1_measure_3p2s80s_lambda_0_prog
          (ldContractInitState [(0, .f32 dragW), (1, .ext (.draggableState targetVal offset)),
            (2, .ext (.placeable .startInsets sw sh)), (3, .f32 minPx), (4, .i64 cHandle),
            (6, .ext .measurableMap), (7, .ext .placementScope)] measEndSt.heap {}) =
          some (.ext .unitObj, placeEndSt) ∧
        placeEndSt.heap.placedNodes = [listNode, detailNode, dividerNode]) ∧
      let listLooseC : Constraints :=
        { minWidth := 0
          maxWidth := listNode.boundsInRoot.width
          minHeight := 0
          maxHeight := listNode.boundsInRoot.height }
      let placedText :=
        (layoutNode oracle textDir listLooseC (.textLeaf textTag content)).translate
          { x := listNode.boundsInRoot.left, y := listNode.boundsInRoot.top }
      placedText.boundsInRoot.containedIn listNode.boundsInRoot ∧
      placedText.boundsInRoot.width = (oracle.measure content listPaneWidth).width ∧
      placedText.boundsInRoot.height = (oracle.measure content listPaneWidth).height := by
  obtain ⟨mSt, pSt, dragW, minPx, mW, mH, sw, sh, cH, listN, detailN, divN,
    hM, hP, _, _, _, hNodes, hL, _, _⟩ :=
    listDetail_bytecode_extracts_bounds dir windowW windowH startInsets endInsets dividerW listPaneWidth
      minPaneWidth density targetVal offset hValid
  have hD_nn := hValid.dividerW_nonneg
  have hO_lo := hValid.listPaneWidth_ge_halfDiv
  have hO_nn : 0 ≤ listPaneWidth := by omega
  have hH_pos := hValid.windowH_pos
  have hw_nn : 0 ≤ (oracle.measure content listPaneWidth).width :=
    hOracle.width_nonneg content listPaneWidth hO_nn
  have hw_le : (oracle.measure content listPaneWidth).width ≤ listPaneWidth :=
    hOracle.width_le_max content listPaneWidth hO_nn
  have hh_nn : 0 ≤ (oracle.measure content listPaneWidth).height :=
    hOracle.height_nonneg content listPaneWidth hO_nn
  refine ⟨listN, ⟨mSt, pSt, dragW, minPx, mW, mH, sw, sh, cH, detailN, divN, hM, hP, hNodes⟩, ?_⟩
  have hWidthEq : listN.boundsInRoot.width = listPaneWidth := by
    rw [hL]; cases dir <;>
      unfold ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.width LayoutRect.ofOriginSize <;>
      dsimp only <;> omega
  have hHeightEq : listN.boundsInRoot.height = windowH := by
    rw [hL]; cases dir <;>
      unfold ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.height LayoutRect.ofOriginSize <;>
      dsimp only <;> omega
  have hRightEq : listN.boundsInRoot.right = listN.boundsInRoot.left + listPaneWidth := by
    rw [hL]; cases dir <;>
      unfold ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.ofOriginSize <;>
      dsimp only <;> omega
  have hBotEq : listN.boundsInRoot.bottom = listN.boundsInRoot.top + windowH := by
    rw [hL]; cases dir <;>
      unfold ComposeLife.UiMobile.Contract.listDetailPlaceRelativeRect LayoutRect.ofOriginSize <;>
      dsimp only <;> omega
  dsimp only [layoutNode, layoutWithMods, Constraints.constrain, Constraints.constrainWidth,
    Constraints.constrainHeight, LayoutRect.ofOriginSize]
  simp only [PlacedNode.translate]
  rw [hWidthEq, hHeightEq]
  have hmax0 : max 0 listPaneWidth = listPaneWidth := by omega
  rw [hmax0]
  refine ⟨?_, ?_, ?_⟩
  · unfold LayoutRect.containedIn
    dsimp only
    omega
  · unfold LayoutRect.width; dsimp only; omega
  · unfold LayoutRect.height; dsimp only; omega

end UiMobile.KotlinJvmVerification

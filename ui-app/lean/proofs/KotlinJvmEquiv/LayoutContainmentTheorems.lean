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
import ComposeLife.ExternalDeps.Contract
import ComposeLife.ExternalDeps.Model
import ComposeLife.UiApp.InteractiveUniverseModel
import ComposeLife.UiApp.NavigationModel
import ComposeLife.UiMobile.Contract
import ComposeLife.UiMobile.Model
import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.ComposeLifeAppEntryEquiv

namespace UiApp.KotlinJvmVerification

open UiApp.KotlinJvmBytecode
open ComposeJvm.Layout
open ComposeLife.ExternalDeps.Model
open ComposeLife.ExternalDeps.Contract
open ComposeLife.UiMobile.Contract
open UiMobile.SceneStrategiesModel
open ComposeLife.UiApp.InteractiveUniverseModel
open ComposeLife.UiApp.NavigationModel
open Preferences.Model

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-!
# Window-Size-Universal Layout Containment & Non-Overlap Theorems (`:ui-app`)

Directly verifies geometric containment (`withinBounds`) and non-overlap (`disjoint`) over the
real lifted JVM bytecode of `:ui-app`, combined with `:ui-mobile` (`ComposeLife.UiMobile.Contract`)
and `:lean-external-deps` (`ComposeLife.ExternalDeps.Contract`):

1. **`InteractiveCellUniverseOverlay`**
   (`InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1.measure-3p2s80s` &
   `measure_3p2s80s$lambda$0`):
   - Arbitrary valid `Constraints` (`0 ≤ minW ≤ maxW`, `0 ≤ minH ≤ maxH`), both
     `isActionCardTopCard ∈ {false, true}`, both `wide ∈ {false, true}`, and both
     `LayoutDirectionModel ∈ {.ltr, .rtl}`.
   - Covers both the fits-on-screen branch (`infoH + actionH - topH - botH ≤ maxH`) and the
     overflow single-top-card branch (`infoH + actionH - topH - botH > maxH`).
2. **`CellUniverseActionCard`**
   (`CellUniverseActionCardKt$CellUniverseActionCard$4$1$2$1.measure-3p2s80s` &
   `measure_3p2s80s$lambda$0`):
   - Arbitrary valid `Constraints` with exact `ConstraintsKt.offset-NN6Ew-U$default` and
     `Constraints.copy-Zbe2FdA$default` propagation, collapsed & expanded states across all 3
     inline tabs (`InlineTab.speed`, `.edit`, `.settings`), and both `LayoutDirectionModel`s.
   - Proves measured card size respects `[minW, maxW] × [minH, maxH]`, and the control row,
     expanded content pane, and navigation bar lie strictly within `[0, cardW] × [0, cardH]` and
     are pairwise `disjoint`.
3. **Full-Screen `ListDetailPaneScaffold` Containment & Two-Pane Non-Overlap**:
   - Executes real lifted `ComposeLifeUiNavigation$FullscreenSettingsList.<init>` /
     `FullscreenSettingsDetail.<init>` visibility computation (using
     `ComposeLife.ExternalDeps.Contract.stepVerifiedComposeUnitStatic`) and
     `ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$lambda$1$0`, combined with
     `ComposeLife.UiMobile.Contract.ListDetailSceneStrategyCalleeContract`, proving single-pane
     and two-pane containment plus strict LTR/RTL two-pane non-overlap across all `WindowSizeClass`es.
4. **Master Theorem (`app_windowSizeUniversal_layout_containment_and_nonOverlap`)**:
   - Combines all three guarantees over arbitrary valid viewport dimensions `(W, H)` and
     `LayoutDirectionModel`.
-/

/-! ## Section 1: Geometric Predicates & `LayoutDirectionModel`-Aware Placement -/

/-- Axis-aligned 2D integer pixel rectangle `[left, right] × [top, bottom]`. -/
structure Rect2D where
  left : Int
  top : Int
  right : Int
  bottom : Int
  deriving DecidableEq, Repr, Inhabited

/-- Construct a `Rect2D` from top-left origin `(x, y)` and extent `(w, h)`. -/
def Rect2D.ofOriginSize (x y w h : Int) : Rect2D :=
  { left := x, top := y, right := x + w, bottom := y + h }

/-- Convert a `ComposeJvm.Layout.LayoutRect` into a `Rect2D`. -/
def Rect2D.ofLayoutRect (r : LayoutRect) : Rect2D :=
  { left := r.left, top := r.top, right := r.right, bottom := r.bottom }

/-- Horizontal width of `r`. -/
def Rect2D.width (r : Rect2D) : Int :=
  r.right - r.left

/-- Vertical height of `r`. -/
def Rect2D.height (r : Rect2D) : Int :=
  r.bottom - r.top

/-- `r` is non-degenerate and lies strictly within `[0, parentW] × [0, parentH]`. -/
def withinBounds (parentW parentH : Int) (r : Rect2D) : Prop :=
  0 ≤ r.left ∧ 0 ≤ r.top ∧ r.right ≤ parentW ∧ r.bottom ≤ parentH ∧
  r.left ≤ r.right ∧ r.top ≤ r.bottom

/-- Two axis-aligned rectangles have disjoint interiors (zero overlap). -/
def disjoint (a b : Rect2D) : Prop :=
  a.right ≤ b.left ∨ b.right ≤ a.left ∨ a.bottom ≤ b.top ∨ b.bottom ≤ a.top

theorem disjoint_symm_rect2D {a b : Rect2D} (h : disjoint a b) : disjoint b a := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Signed 32-bit JVM `int` exclusive upper bound (`2^31`). -/
def lctI32Limit : Int := 2147483648

/-- Exact mathematical `Constraints` tuple `(minW..maxW, minH..maxH)`. -/
structure LctConstraints where
  minW : Int
  maxW : Int
  minH : Int
  maxH : Int
  deriving DecidableEq, Repr, Inhabited

/-- Well-formed, non-overflowing Compose `Constraints`. -/
def LctConstraints.Valid (c : LctConstraints) : Prop :=
  0 ≤ c.minW ∧ c.minW ≤ c.maxW ∧ c.maxW < lctI32Limit ∧
  0 ≤ c.minH ∧ c.minH ≤ c.maxH ∧ c.maxH < lctI32Limit

/-- Exact Jetpack Compose `Constraints.offset(horizontal, vertical)` for finite bounds. -/
def LctConstraints.offset (c : LctConstraints) (dh dv : Int) : LctConstraints :=
  { minW := max 0 (c.minW + dh)
    maxW := max 0 (c.maxW + dh)
    minH := max 0 (c.minH + dv)
    maxH := max 0 (c.maxH + dv) }

/-- Exact Jetpack Compose `Constraints.copy(minWidth = newMinW)`. -/
def LctConstraints.copyMinWidth (c : LctConstraints) (newMinW : Int) : LctConstraints :=
  { c with minW := newMinW }

/-- Clamp a desired width into `c`. -/
def LctConstraints.constrainW (c : LctConstraints) (w : Int) : Int :=
  max c.minW (min c.maxW w)

/-- Clamp a desired height into `c`. -/
def LctConstraints.constrainH (c : LctConstraints) (h : Int) : Int :=
  max c.minH (min c.maxH h)

/-- Exact Jetpack Compose `Placeable.PlacementScope.placeRelative(x, y)` rectangle in root space:
    - In `.ltr`: placed at `(x, y)`.
    - In `.rtl`: mirrored horizontally inside `parentW` to `(parentW - w - x, y)`. -/
def lctPlaceRelativeRect (dir : LayoutDirectionModel) (parentW x y w h : Int) : Rect2D :=
  match dir with
  | .ltr => Rect2D.ofOriginSize x y w h
  | .rtl => Rect2D.ofOriginSize (parentW - w - x) y w h

/-- `placeRelative` preserves `withinBounds` for BOTH `ltr` and `rtl`. -/
theorem withinBounds_placeRelative
    (dir : LayoutDirectionModel) (parentW parentH x y w h : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (hxr : x + w ≤ parentW) (hyb : y + h ≤ parentH) :
    withinBounds parentW parentH (lctPlaceRelativeRect dir parentW x y w h) := by
  cases dir <;> unfold lctPlaceRelativeRect withinBounds Rect2D.ofOriginSize <;> dsimp only <;> omega

/-- Convert a non-negative `Int` in `[0, 2^31)` to a JVM `UInt32`. -/
def lctIntToU32 (z : Int) : UInt32 :=
  UInt32.ofNat z.toNat

/-- Interpret a JVM `UInt32` as a signed 32-bit two's-complement `Int`. -/
def lctU32ToInt (u : UInt32) : Int :=
  u.toBitVec.toInt

/-- Signed 32-bit `java.lang.Math.max(int, int)`. -/
def lctSignedMax32 (a b : UInt32) : UInt32 :=
  if a.toBitVec.slt b.toBitVec then b else a

/-! ## Section 2: Self-Contained JVM Domain & Strict 2-Level Hooks (`Lct*` / `lct*`) -/

private abbrev lctClsOverlay11 : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1"
private abbrev lctClsActionCardMeasure : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$2$1"
private abbrev lctClsAnimatable : String :=
  "androidx/compose/animation/core/Animatable"
private abbrev lctClsUiNavList : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList"
private abbrev lctClsUiNavDetail : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsDetail"

/-- Layout keys for `InteractiveCellUniverseOverlayLayoutTypes`. -/
inductive LctOverlaySlot where
  | topInsets
  | bottomInsets
  | infoCard
  | actionCard
  deriving DecidableEq, Repr, Inhabited

/-- Layout keys for `CellUniverseActionCardLayoutTypes`. -/
inductive LctActionCardSlot where
  | actionControlRow
  | navContainer
  deriving DecidableEq, Repr, Inhabited

/-- Captured arguments produced by `InteractiveCellUniverseOverlay$1$1.measure`. -/
structure LctOverlayCapture where
  topW : UInt32
  topH : UInt32
  bottomW : UInt32
  bottomH : UInt32
  cHandle : UInt64
  infoW : UInt32
  infoH : UInt32
  actionW : UInt32
  actionH : UInt32
  wide : Bool
  tall : Bool
  infoSlotId : Nat
  actionSlotId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Captured arguments produced by `CellUniverseActionCard$4$1$2$1.measure`. -/
structure LctActionCardCapture where
  rowW : UInt32
  rowH : UInt32
  navW : UInt32
  navH : UInt32
  totalW : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Captured placement lambda payload stored in a `MeasureResult`. -/
inductive LctPlacementLambda where
  | overlay (cap : LctOverlayCapture)
  | actionCard (cap : LctActionCardCapture)
  deriving DecidableEq, Repr, Inhabited

/-- Domain extension values for layout containment verification. -/
inductive LctExt where
  | unitObj
  | overlayKey (slot : LctOverlaySlot)
  | actionCardKey (slot : LctActionCardSlot)
  | measureScope
  | placementScope
  | overlayMeasurableMap
  | actionCardMeasurableMap
  | overlayMeasurable (slot : LctOverlaySlot)
  | actionCardMeasurable (slot : LctActionCardSlot)
  | overlayPlaceable (slot : LctOverlaySlot) (w h : UInt32)
  | actionCardPlaceable (slot : LctActionCardSlot) (w h : UInt32)
  | placementLambda (payload : LctPlacementLambda)
  | measureResult (w h : UInt32) (payload : LctPlacementLambda)
  | mutableState (slotId : Nat)
  | boxedFloat (v : Float32)
  | floatCompanion
  | vectorConverter
  | coroutineScope (id : Nat)
  | overlayState (id : Nat)
  | windowSizeClass (wide tall : Bool)
  | navSettingsListObj
  | navSettingsDetailObj
  deriving DecidableEq, Repr, Inhabited

abbrev LctVal := Jvm.JvmVal LctExt

/-- Domain heap tracking exact `LctConstraints` handles, measured constraints, `LayoutDirectionModel`,
    and exact `Rect2D` placements emitted by JVM `place$default` / `placeRelative$default`. -/
structure LctHeap where
  stateSlots : List (Nat × LctVal) := []
  constraintsEnv : List (UInt64 × LctConstraints) := []
  nextConstraintId : UInt64 := 1
  layoutDir : LayoutDirectionModel := .ltr
  parentWidth : Int := 0
  minIntrinsicH : LctActionCardSlot → UInt32 → UInt32 := fun _ _ => 48
  overlayMeasureFn : LctOverlaySlot → LctConstraints → UInt32 × UInt32 :=
    fun _ _ => (0, 0)
  actionCardMeasureFn : LctActionCardSlot → LctConstraints → UInt32 × UInt32 :=
    fun _ _ => (0, 0)
  measuredActionCardConstraints : List (LctActionCardSlot × LctConstraints) := []
  overlayPlaced : List (LctOverlaySlot × Rect2D) := []
  actionCardPlaced : List (LctActionCardSlot × Rect2D) := []
  isActionCardTop : Bool := true
  dpCompare : Float32 → Float32 → UInt32 := fun _ _ => 0
  deriving Inhabited

abbrev LctState := Jvm.JvmState LctExt LctHeap

def lctInit (slots : List (Nat × LctVal))
    (hp : LctHeap := {}) (jh : Jvm.JvmHeap LctExt := {}) : LctState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def lctGetSlot (slots : List (Nat × LctVal)) (id : Nat) : Option LctVal :=
  (slots.find? (fun p => p.1 == id)).map Prod.snd

private def lctSetSlot (slots : List (Nat × LctVal)) (id : Nat) (v : LctVal) :
    List (Nat × LctVal) :=
  (id, v) :: slots.filter (fun p => p.1 != id)

private def lctLookupC (env : List (UInt64 × LctConstraints)) (cid : UInt64) :
    Option LctConstraints :=
  (env.find? (fun p => p.1 == cid)).map Prod.snd

private def lctAllocC (hp : LctHeap) (c : LctConstraints) : UInt64 × LctHeap :=
  let cid := hp.nextConstraintId
  (cid, { hp with constraintsEnv := (cid, c) :: hp.constraintsEnv, nextConstraintId := cid + 1 })

private def lctLerp (startVal stopVal : UInt32) (fraction : Float32) : UInt32 :=
  if fraction == Float32.ofBits 0 then startVal
  else if fraction == Float32.ofBits 0x3f800000 then stopVal
  else startVal

private def lctBeqExt : LctExt → LctExt → Bool
  | .unitObj, .unitObj => true
  | _, _ => false

private def lctBeqRefExt : LctExt → LctExt → Option Bool
  | .unitObj, .unitObj => some true
  | _, _ => none

private def lctExtInstanceOf (cls : String) (e : LctExt) : Bool :=
  cls == "java/lang/Object" ||
  match e with
  | .overlayMeasurable _ | .actionCardMeasurable _ => cls == "androidx/compose/ui/layout/Measurable"
  | .mutableState _ => cls == "androidx/compose/runtime/MutableState" || cls == "androidx/compose/runtime/State"
  | .boxedFloat _ => cls == "java/lang/Number" || cls == "java/lang/Float"
  | .coroutineScope _ => cls == "kotlinx/coroutines/CoroutineScope"
  | _ => false

private def lctExtCheckCast (cls : String) (e : LctExt) : Option LctVal :=
  if lctExtInstanceOf cls e then some (.ext e) else none

private def lctIsSubtypeOf (sub sup : String) : Bool :=
  sub == sup || sup == "java/lang/Object" ||
  match sub, sup with
  | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$FullscreenSettingsList",
      "com/alexvanyo/composelife/ui/mobile/component/ListDetailInfo" => true
  | _, _ => Jvm.defaultIsSubtypeOf sub sup

private def lctMkHooks
    (runInvokeStatic : LctState → String → String → String →
      Option (Option LctState ⊕ Option LctVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks LctExt LctHeap where
  isSubtypeOf := lctIsSubtypeOf
  beqExt := lctBeqExt
  beqRefExt := lctBeqRefExt
  extDisjointFromHeap := fun _ => false
  checkInstanceOf := Jvm.defaultCheckInstanceOf lctExtInstanceOf
  checkCast := Jvm.defaultCheckCast lctExtCheckCast
  resolveStatic st cls field _desc :=
    match cls with
    | "kotlin/Unit" =>
      match field with
      | "INSTANCE" => some (.ext .unitObj)
      | _ => none
    | "kotlin/jvm/internal/FloatCompanionObject" =>
      match field with
      | "INSTANCE" => some (.ext .floatCompanion)
      | _ => none
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$TopInsets" =>
      match field with
      | "INSTANCE" => some (.ext (.overlayKey .topInsets))
      | _ => none
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$BottomInsets" =>
      match field with
      | "INSTANCE" => some (.ext (.overlayKey .bottomInsets))
      | _ => none
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseInfoCard" =>
      match field with
      | "INSTANCE" => some (.ext (.overlayKey .infoCard))
      | _ => none
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseActionCard" =>
      match field with
      | "INSTANCE" => some (.ext (.overlayKey .actionCard))
      | _ => none
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$ActionControlRow" =>
      match field with
      | "INSTANCE" => some (.ext (.actionCardKey .actionControlRow))
      | _ => none
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$NavContainer" =>
      match field with
      | "INSTANCE" => some (.ext (.actionCardKey .navContainer))
      | _ => none
    | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind _bsmArg desc :=
    if bsmKind == "LambdaMetafactory" then
      if desc == "(Landroidx/compose/ui/layout/Placeable;Landroidx/compose/ui/layout/Placeable;I)Lkotlin/jvm/functions/Function1;" then
        match st.stack with
        | wV :: .ext (.actionCardPlaceable .navContainer navW navH) ::
            .ext (.actionCardPlaceable .actionControlRow rowW rowH) :: rest =>
          match wV.asI32? with
          | some totalW =>
            let cap : LctActionCardCapture :=
              { rowW := rowW, rowH := rowH, navW := navW, navH := navH, totalW := totalW }
            .inl (some { st with pc := st.pc + 1, stack := .ext (.placementLambda (.actionCard cap)) :: rest })
          | none => .inr none
        | _ => .inr none
      else if desc == "(Landroidx/compose/ui/layout/Placeable;Landroidx/compose/ui/layout/Placeable;JLandroidx/compose/ui/layout/Placeable;Landroidx/compose/ui/layout/Placeable;Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseState;Lkotlinx/coroutines/CoroutineScope;Landroidx/window/core/layout/WindowSizeClass;Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/MutableState;)Lkotlin/jvm/functions/Function1;" then
        match st.stack with
        | .ext (.mutableState actSlot) :: .ext (.mutableState infoSlot) ::
            .ext (.windowSizeClass wide tall) ::
            .ext (.coroutineScope _) :: .ext (.overlayState _) ::
            .ext (.overlayPlaceable .actionCard actW actH) ::
            .ext (.overlayPlaceable .infoCard infoW infoH) ::
            .i64 cHandle ::
            .ext (.overlayPlaceable .bottomInsets botW botH) ::
            .ext (.overlayPlaceable .topInsets topW topH) :: rest =>
          let cap : LctOverlayCapture :=
            { topW := topW, topH := topH, bottomW := botW, bottomH := botH,
              cHandle := cHandle, infoW := infoW, infoH := infoH,
              actionW := actW, actionH := actH, wide := wide, tall := tall,
              infoSlotId := infoSlot, actionSlotId := actSlot }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.placementLambda (.overlay cap)) :: rest })
        | _ => .inr none
      else .inr none
    else .inr none
  stepInvokeSpecial st cls method desc :=
    match cls with
    | "java/lang/Object" =>
      match method, desc, st.stack with
      | "<init>", "()V", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "androidx/compose/animation/core/Animatable" =>
      match method, desc, st.stack with
      | "<init>",
          "(Ljava/lang/Object;Landroidx/compose/animation/core/TwoWayConverter;Ljava/lang/Object;Ljava/lang/String;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
          _def :: _mask :: _lbl :: _vis :: _conv :: .ext (.boxedFloat initF) :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.setFast addr
          (.instance lctClsAnimatable [("value", .f32 initF), ("targetValue", .f32 initF)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match runInvokeStatic st cls method desc with
    | some r => r
    | none =>
      match stepVerifiedComposeUnitStatic st cls method desc with
      | some r => r
      | none =>
        match cls with
        | "kotlin/jvm/internal/Intrinsics" =>
          match method, desc, st.stack with
          | "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V", _name :: _val :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest })
          | _, _, _ => .inr none
        | "kotlin/collections/MapsKt" =>
          match method, desc, st.stack with
          | "getValue", "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;",
              .ext (.actionCardKey t) :: .ext .actionCardMeasurableMap :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.actionCardMeasurable t) :: rest })
          | "getValue", "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;",
              .ext (.overlayKey t) :: .ext .overlayMeasurableMap :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.overlayMeasurable t) :: rest })
          | _, _, _ => .inr none
        | "androidx/compose/ui/unit/Constraints" =>
          match method, desc, st.stack with
          | "getMaxWidth-impl", "(J)I", .i64 cid :: rest =>
            match lctLookupC st.heap.constraintsEnv cid with
            | some c =>
              .inl (some { st with pc := st.pc + 1, stack := .i32 (lctIntToU32 c.maxW) :: rest })
            | none => .inr none
          | "getMaxHeight-impl", "(J)I", .i64 cid :: rest =>
            match lctLookupC st.heap.constraintsEnv cid with
            | some c =>
              .inl (some { st with pc := st.pc + 1, stack := .i32 (lctIntToU32 c.maxH) :: rest })
            | none => .inr none
          | "copy-Zbe2FdA$default", "(JIIIIILjava/lang/Object;)J",
              _def :: maskV :: maxHV :: minHV :: maxWV :: minWV :: .i64 cid :: rest =>
            match lctLookupC st.heap.constraintsEnv cid,
                  maskV.asI32?, minWV.asI32?, maxWV.asI32?, minHV.asI32?, maxHV.asI32? with
            | some c, some mask, some mnW, some mxW, some mnH, some mxH =>
              let c' : LctConstraints :=
                { minW := if (mask &&& 1) != 0 then c.minW else lctU32ToInt mnW
                  maxW := if (mask &&& 2) != 0 then c.maxW else lctU32ToInt mxW
                  minH := if (mask &&& 4) != 0 then c.minH else lctU32ToInt mnH
                  maxH := if (mask &&& 8) != 0 then c.maxH else lctU32ToInt mxH }
              let (cid', hp') := lctAllocC st.heap c'
              .inl (some { st with pc := st.pc + 1, stack := .i64 cid' :: rest, heap := hp' })
            | _, _, _, _, _, _ => .inr none
          | _, _, _ => .inr none
        | "androidx/compose/ui/unit/ConstraintsKt" =>
          match method, desc, st.stack with
          | "offset-NN6Ew-U$default", "(JIIILjava/lang/Object;)J",
              _def :: maskV :: vertV :: horizV :: .i64 cid :: rest =>
            match lctLookupC st.heap.constraintsEnv cid, maskV.asI32?, horizV.asI32?, vertV.asI32? with
            | some c, some mask, some hU, some vU =>
              let dh : Int := if (mask &&& 1) != 0 then 0 else lctU32ToInt hU
              let dv : Int := if (mask &&& 2) != 0 then 0 else lctU32ToInt vU
              let (cid', hp') := lctAllocC st.heap (c.offset dh dv)
              .inl (some { st with pc := st.pc + 1, stack := .i64 cid' :: rest, heap := hp' })
            | _, _, _, _ => .inr none
          | _, _, _ => .inr none
        | "java/lang/Math" =>
          match method, desc, st.stack with
          | "max", "(II)I", bV :: aV :: rest =>
            match aV.asI32?, bV.asI32? with
            | some a, some b =>
              .inl (some { st with pc := st.pc + 1, stack := .i32 (lctSignedMax32 a b) :: rest })
            | _, _ => .inr none
          | _, _, _ => .inr none
        | "androidx/compose/ui/layout/MeasureScope" =>
          match method, desc, st.stack with
          | "layout$default",
              "(Landroidx/compose/ui/layout/MeasureScope;IILjava/util/Map;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Landroidx/compose/ui/layout/MeasureResult;",
              _def :: _mask :: .ext (.placementLambda payload) :: _align :: hV :: wV :: .ext .measureScope :: rest =>
            match wV.asI32?, hV.asI32? with
            | some w, some h =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.measureResult w h payload) :: rest })
            | _, _ => .inr none
          | _, _, _ => .inr none
        | "androidx/compose/ui/layout/Placeable$PlacementScope" =>
          match method, desc, st.stack with
          | "place$default",
              "(Landroidx/compose/ui/layout/Placeable$PlacementScope;Landroidx/compose/ui/layout/Placeable;IIFILjava/lang/Object;)V",
              _def :: _mask :: _z :: yV :: xV :: .ext (.overlayPlaceable t pw ph) :: .ext .placementScope :: rest =>
            match xV.asI32?, yV.asI32? with
            | some x, some y =>
              let rect := Rect2D.ofOriginSize (lctU32ToInt x) (lctU32ToInt y) (lctU32ToInt pw) (lctU32ToInt ph)
              let hp' := { st.heap with overlayPlaced := (t, rect) :: st.heap.overlayPlaced }
              .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
            | _, _ => .inr none
          | "placeRelative$default",
              "(Landroidx/compose/ui/layout/Placeable$PlacementScope;Landroidx/compose/ui/layout/Placeable;IIFILjava/lang/Object;)V",
              _def :: _mask :: _z :: yV :: xV :: .ext (.actionCardPlaceable t pw ph) :: .ext .placementScope :: rest =>
            match xV.asI32?, yV.asI32? with
            | some x, some y =>
              let rect := lctPlaceRelativeRect st.heap.layoutDir st.heap.parentWidth
                (lctU32ToInt x) (lctU32ToInt y) (lctU32ToInt pw) (lctU32ToInt ph)
              let hp' := { st.heap with actionCardPlaced := (t, rect) :: st.heap.actionCardPlaced }
              .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
            | _, _ => .inr none
          | _, _, _ => .inr none
        | "java/lang/Float" =>
          match method, desc, st.stack with
          | "valueOf", "(F)Ljava/lang/Float;", .f32 f :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
          | _, _, _ => .inr none
        | "androidx/compose/animation/core/VectorConvertersKt" =>
          match method, desc, st.stack with
          | "getVectorConverter",
              "(Lkotlin/jvm/internal/FloatCompanionObject;)Landroidx/compose/animation/core/TwoWayConverter;",
              .ext .floatCompanion :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .vectorConverter :: rest })
          | _, _, _ => .inr none
        | "androidx/compose/ui/util/MathHelpersKt" =>
          match method, desc, st.stack with
          | "lerp", "(IIF)I", .f32 frac :: stopV :: startV :: rest =>
            match startV.asI32?, stopV.asI32? with
            | some sv, some ev =>
              .inl (some { st with pc := st.pc + 1, stack := .i32 (lctLerp sv ev frac) :: rest })
            | _, _ => .inr none
          | _, _, _ => .inr none
        | "androidx/compose/ui/unit/DpSize" =>
          match method, desc, st.stack with
          | "getWidth-D9Ej5fM", "(J)F", .i64 packed :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .f32 (unpackHighF32 packed) :: rest })
          | _, _, _ => .inr none
        | "androidx/compose/ui/unit/Dp" =>
          match method, desc, st.stack with
          | "compareTo-0680j_4", "(FF)I", .f32 b :: .f32 a :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.dpCompare a b) :: rest })
          | _, _, _ => .inr none
        | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls with
    | "androidx/compose/ui/layout/Placeable" =>
      match method, desc, st.stack with
      | "getWidth", "()I", .ext (.overlayPlaceable _ w _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
      | "getHeight", "()I", .ext (.overlayPlaceable _ _ h) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | "getWidth", "()I", .ext (.actionCardPlaceable _ w _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
      | "getHeight", "()I", .ext (.actionCardPlaceable _ _ h) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/animation/core/Animatable" =>
      match method, desc, st.stack with
      | "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "value" with
        | some (.f32 f) => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
        | _ => .inr none
      | "getTargetValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "targetValue" with
        | some (.f32 f) => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
        | _ => .inr none
      | _, _, _ => .inr none
    | "java/lang/Number" =>
      match method, desc, st.stack with
      | "floatValue", "()F", .ext (.boxedFloat f) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
      | _, _, _ => .inr none
    | "androidx/window/core/layout/WindowSizeClass" =>
      match method, desc, st.stack with
      | "isWidthAtLeastBreakpoint", "(I)Z", _bp :: .ext (.windowSizeClass wide _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .bool wide :: rest })
      | "isHeightAtLeastBreakpoint", "(I)Z", _bp :: .ext (.windowSizeClass _ tall) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .bool tall :: rest })
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls with
    | "androidx/compose/ui/layout/Measurable" =>
      match method, desc, st.stack with
      | "minIntrinsicHeight", "(I)I", wV :: .ext (.actionCardMeasurable t) :: rest =>
        match wV.asI32? with
        | some w =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.minIntrinsicH t w) :: rest })
        | none => .inr none
      | "measure-BRTryo0", "(J)Landroidx/compose/ui/layout/Placeable;",
          .i64 cid :: .ext (.overlayMeasurable t) :: rest =>
        match lctLookupC st.heap.constraintsEnv cid with
        | some c =>
          let (w, h) := st.heap.overlayMeasureFn t c
          .inl (some { st with pc := st.pc + 1, stack := .ext (.overlayPlaceable t w h) :: rest })
        | none => .inr none
      | "measure-BRTryo0", "(J)Landroidx/compose/ui/layout/Placeable;",
          .i64 cid :: .ext (.actionCardMeasurable t) :: rest =>
        match lctLookupC st.heap.constraintsEnv cid with
        | some c =>
          let (w, h) := st.heap.actionCardMeasureFn t c
          let hp' := { st.heap with
            measuredActionCardConstraints := (t, c) :: st.heap.measuredActionCardConstraints }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.actionCardPlaceable t w h) :: rest, heap := hp' })
        | none => .inr none
      | _, _, _ => .inr none
    | "androidx/compose/runtime/State" =>
      match method, desc, st.stack with
      | "getValue", "()Ljava/lang/Object;", .ext (.mutableState sid) :: rest =>
        match lctGetSlot st.heap.stateSlots sid with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | "androidx/compose/runtime/MutableState" =>
      match method, desc, st.stack with
      | "getValue", "()Ljava/lang/Object;", .ext (.mutableState sid) :: rest =>
        match lctGetSlot st.heap.stateSlots sid with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "setValue", "(Ljava/lang/Object;)V", v :: .ext (.mutableState sid) :: rest =>
        let hp' := { st.heap with stateSlots := lctSetSlot st.heap.stateSlots sid v }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseState" =>
      match method, desc, st.stack with
      | "isActionCardTopCard", "()Z", .ext (.overlayState _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.isActionCardTop :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/ui/mobile/component/ListDetailInfo" =>
      match method, desc, st.stack with
      | "isListVisible", "()Z", .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "isListVisible" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "isDetailVisible", "()Z", .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "isDetailVisible" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | _ => .inr none

/-- Base hooks for leaf programs in `LayoutContainmentTheorems`. -/
def lctBaseHooks : Jvm.JvmHooks LctExt LctHeap := lctMkHooks

/-- Compositional hooks dispatching `InteractiveCellUniverseOverlayKt`'s Animatable state-delegate
    accessors to their real lifted bytecode. -/
def lctHooks1 : Jvm.JvmHooks LctExt LctHeap :=
  lctMkHooks (runInvokeStatic := fun st cls method desc =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt" =>
      match method, desc, st.stack with
      | "access$InteractiveCellUniverseOverlay$lambda$1",
          "(Landroidx/compose/runtime/MutableState;)Landroidx/compose/animation/core/Animatable;",
          ms :: rest =>
        let subSt := lctInit [(0, ms)] st.heap st.jvmHeap
        match Jvm.runJvmResFast lctBaseHooks 20
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_1_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_1_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "access$InteractiveCellUniverseOverlay$lambda$2",
          "(Landroidx/compose/runtime/MutableState;Landroidx/compose/animation/core/Animatable;)V",
          anim :: ms :: rest =>
        let subSt := lctInit [(0, ms), (1, anim)] st.heap st.jvmHeap
        match Jvm.runJvmResFast lctBaseHooks 20
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_2_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_2_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "access$InteractiveCellUniverseOverlay$lambda$4",
          "(Landroidx/compose/runtime/MutableState;)Landroidx/compose/animation/core/Animatable;",
          ms :: rest =>
        let subSt := lctInit [(0, ms)] st.heap st.jvmHeap
        match Jvm.runJvmResFast lctBaseHooks 20
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_4_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_4_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "access$InteractiveCellUniverseOverlay$lambda$5",
          "(Landroidx/compose/runtime/MutableState;Landroidx/compose/animation/core/Animatable;)V",
          anim :: ms :: rest =>
        let subSt := lctInit [(0, ms), (1, anim)] st.heap st.jvmHeap
        match Jvm.runJvmResFast lctBaseHooks 20
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_5_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_5_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _ => none
    | _ => none)

/-! ## Section 3: Signed 32-Bit Arithmetic & Branch Helper Lemmas -/

private theorem lct_bmod_eq_self (z : Int)
    (hlo : -lctI32Limit ≤ z) (hhi : z < lctI32Limit) :
    z.bmod (2 ^ 32) = z := by
  unfold lctI32Limit at *
  unfold Int.bmod
  dsimp only
  split <;> omega

private theorem lct_u32_toBitVec_ofNat (z : Int) (h0 : 0 ≤ z) :
    (lctIntToU32 z).toBitVec = BitVec.ofInt 32 z := by
  unfold lctIntToU32
  have hz : z = ↑z.toNat := by omega
  rw [hz, BitVec.ofInt_natCast]
  rfl

private theorem lct_u32ToInt_ofInt (z : Int) (h0 : 0 ≤ z) (hlt : z < lctI32Limit) :
    lctU32ToInt (lctIntToU32 z) = z := by
  unfold lctU32ToInt
  rw [lct_u32_toBitVec_ofNat z h0, BitVec.toInt_ofInt]
  exact lct_bmod_eq_self z (by unfold lctI32Limit at *; omega) hlt

private theorem lct_neg_toInt (z : Int) (h0 : 0 ≤ z) (hlt : z < lctI32Limit) :
    lctU32ToInt (-lctIntToU32 z) = -z := by
  have hz : (lctIntToU32 z).toBitVec.toInt = z := lct_u32ToInt_ofInt z h0 hlt
  unfold lctU32ToInt
  rw [UInt32.toBitVec_neg, BitVec.toInt_neg, hz]
  exact lct_bmod_eq_self (-z) (by unfold lctI32Limit at *; omega) (by unfold lctI32Limit at *; omega)

private theorem lct_add_toInt (a b : Int)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hsum : a + b < lctI32Limit) :
    lctU32ToInt (lctIntToU32 a + lctIntToU32 b) = a + b := by
  have ha : (lctIntToU32 a).toBitVec.toInt = a :=
    lct_u32ToInt_ofInt a ha0 (by unfold lctI32Limit at *; omega)
  have hb : (lctIntToU32 b).toBitVec.toInt = b :=
    lct_u32ToInt_ofInt b hb0 (by unfold lctI32Limit at *; omega)
  unfold lctU32ToInt
  rw [UInt32.toBitVec_add, BitVec.toInt_add, ha, hb]
  exact lct_bmod_eq_self (a + b) (by unfold lctI32Limit at *; omega) hsum

private theorem lct_sub_toInt (a b : Int)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hle : b ≤ a) (halt : a < lctI32Limit) :
    lctU32ToInt (lctIntToU32 a - lctIntToU32 b) = a - b := by
  have ha : (lctIntToU32 a).toBitVec.toInt = a := lct_u32ToInt_ofInt a ha0 halt
  have hb : (lctIntToU32 b).toBitVec.toInt = b := lct_u32ToInt_ofInt b hb0 (by omega)
  unfold lctU32ToInt
  rw [UInt32.toBitVec_sub, BitVec.toInt_sub, ha, hb]
  exact lct_bmod_eq_self (a - b) (by unfold lctI32Limit at *; omega) (by unfold lctI32Limit at *; omega)

private theorem lct_neg_add_toInt (a b : Int)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (halt : a < lctI32Limit) (hblt : b < lctI32Limit) :
    lctU32ToInt (-lctIntToU32 a + lctIntToU32 b) = -a + b := by
  have hna : (-lctIntToU32 a).toBitVec.toInt = -a := lct_neg_toInt a ha0 halt
  have hb : (lctIntToU32 b).toBitVec.toInt = b := lct_u32ToInt_ofInt b hb0 hblt
  unfold lctU32ToInt
  rw [UInt32.toBitVec_add, BitVec.toInt_add, hna, hb]
  exact lct_bmod_eq_self (-a + b) (by unfold lctI32Limit at *; omega) (by unfold lctI32Limit at *; omega)

private theorem lct_signedMax32_toInt (a b : Int)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (halt : a < lctI32Limit) (hblt : b < lctI32Limit) :
    lctU32ToInt (lctSignedMax32 (lctIntToU32 a) (lctIntToU32 b)) = max a b := by
  unfold lctSignedMax32
  have ha := lct_u32ToInt_ofInt a ha0 halt
  have hb := lct_u32ToInt_ofInt b hb0 hblt
  unfold lctU32ToInt at ha hb ⊢
  rw [BitVec.slt_eq_decide]
  split <;> rename_i hlt
  · rw [ha, hb] at hlt; rw [hb]; simp only [decide_eq_true_eq] at hlt; omega
  · rw [ha, hb] at hlt; rw [ha]; simp only [decide_eq_true_eq] at hlt; omega

private theorem lct_signedMax32_eq_intToU32 (a b : Int)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (halt : a < lctI32Limit) (hblt : b < lctI32Limit) :
    lctSignedMax32 (lctIntToU32 a) (lctIntToU32 b) = lctIntToU32 (max a b) := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toInt_eq
  have h1 := lct_signedMax32_toInt a b ha0 hb0 halt hblt
  have h2 := lct_u32ToInt_ofInt (max a b) (by omega) (by omega)
  unfold lctU32ToInt at h1 h2
  rw [h1, h2]

private theorem lct_signedSdiv2_toInt (a : Int)
    (ha0 : 0 ≤ a) (halt : a < lctI32Limit) :
    lctU32ToInt (UInt32.ofBitVec ((lctIntToU32 a).toBitVec.sdiv (2 : UInt32).toBitVec)) = a / 2 := by
  unfold lctU32ToInt
  rw [UInt32.toBitVec_ofBitVec, BitVec.toInt_sdiv]
  have h1 : (lctIntToU32 a).toBitVec.toInt = a := lct_u32ToInt_ofInt a ha0 halt
  have h2 : ((2 : UInt32).toBitVec).toInt = 2 := by decide
  rw [h1, h2, Int.tdiv_eq_ediv_of_nonneg ha0]
  exact lct_bmod_eq_self (a / 2) (by unfold lctI32Limit at *; omega) (by unfold lctI32Limit at *; omega)

private theorem lct_signedSdiv2_sub_toInt (a b : Int)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hle : b ≤ a) (halt : a < lctI32Limit) :
    lctU32ToInt
      (UInt32.ofBitVec ((lctIntToU32 a - lctIntToU32 b).toBitVec.sdiv (2 : UInt32).toBitVec)) =
      (a - b) / 2 := by
  have heq : lctIntToU32 a - lctIntToU32 b = lctIntToU32 (a - b) := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toInt_eq
    have h1 := lct_sub_toInt a b ha0 hb0 hle halt
    have h2 := lct_u32ToInt_ofInt (a - b) (by omega) (by unfold lctI32Limit at *; omega)
    unfold lctU32ToInt at h1 h2
    rw [h1, h2]
  rw [heq]
  exact lct_signedSdiv2_toInt (a - b) (by omega) (by unfold lctI32Limit at *; omega)

private theorem lct_overlay_diff_toInt
    (topH botH infoH actionH : Int)
    (h0T : 0 ≤ topH) (h0B : 0 ≤ botH) (h0IH : 0 ≤ infoH) (h0AH : 0 ≤ actionH)
    (hSumIH : infoH + actionH < lctI32Limit)
    (hSumTB : topH + botH < lctI32Limit) :
    (lctIntToU32 infoH + lctIntToU32 actionH - lctIntToU32 topH - lctIntToU32 botH).toBitVec.toInt =
      infoH + actionH - topH - botH := by
  have hSum : (lctIntToU32 infoH + lctIntToU32 actionH).toBitVec.toInt = infoH + actionH :=
    lct_add_toInt infoH actionH h0IH h0AH hSumIH
  have hT : (lctIntToU32 topH).toBitVec.toInt = topH :=
    lct_u32ToInt_ofInt topH h0T (by unfold lctI32Limit at *; omega)
  have hB : (lctIntToU32 botH).toBitVec.toInt = botH :=
    lct_u32ToInt_ofInt botH h0B (by unfold lctI32Limit at *; omega)
  have hSub1 : (lctIntToU32 infoH + lctIntToU32 actionH - lctIntToU32 topH).toBitVec.toInt =
      infoH + actionH - topH := by
    rw [UInt32.toBitVec_sub, BitVec.toInt_sub, hSum, hT]
    exact lct_bmod_eq_self _ (by unfold lctI32Limit at *; omega) (by unfold lctI32Limit at *; omega)
  rw [UInt32.toBitVec_sub, BitVec.toInt_sub, hSub1, hB]
  exact lct_bmod_eq_self _ (by unfold lctI32Limit at *; omega) (by unfold lctI32Limit at *; omega)

private theorem lct_overlay_slt_eq
    (maxH topH botH infoH actionH : Int)
    (h0H : 0 ≤ maxH) (h0T : 0 ≤ topH) (h0B : 0 ≤ botH)
    (h0IH : 0 ≤ infoH) (h0AH : 0 ≤ actionH)
    (hHlt : maxH < lctI32Limit)
    (hSumIH : infoH + actionH < lctI32Limit)
    (hSumTB : topH + botH < lctI32Limit) :
    (lctIntToU32 maxH).toBitVec.slt
      (lctIntToU32 infoH + lctIntToU32 actionH - lctIntToU32 topH - lctIntToU32 botH).toBitVec =
      decide (maxH < infoH + actionH - topH - botH) := by
  rw [BitVec.slt_eq_decide]
  have hL : (lctIntToU32 maxH).toBitVec.toInt = maxH := lct_u32ToInt_ofInt maxH h0H hHlt
  rw [hL, lct_overlay_diff_toInt topH botH infoH actionH h0T h0B h0IH h0AH hSumIH hSumTB]

private theorem lct_runJvmResFast_if_icmpgt_fallthrough
    {Ext Heap : Type} {hooks : Jvm.JvmHooks Ext Heap}
    {f1 pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {srest : List (Jvm.JvmVal Ext)}
    {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap}
    (h : b.toBitVec.slt a.toBitVec = false) :
    Jvm.runJvmResFast hooks (f1 + 1) prog pc (.if_icmpgt target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons hooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem lct_runJvmResFast_if_icmpgt_taken
    {Ext Heap : Type} {hooks : Jvm.JvmHooks Ext Heap}
    {f1 pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {srest : List (Jvm.JvmVal Ext)}
    {locs : Nat → Jvm.JvmVal Ext} {jh : Jvm.JvmHeap Ext} {hp : Heap}
    (h : b.toBitVec.slt a.toBitVec = true) :
    Jvm.runJvmResFast hooks (f1 + 1) prog pc (.if_icmpgt target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons hooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

/-! ## Section 4: Theorem 1 — `InteractiveCellUniverseOverlay` Universal Containment & Non-Overlap -/

/-- Initial JVM state for `InteractiveCellUniverseOverlay$1$1.measure-3p2s80s` over arbitrary `c`. -/
def lctOverlayMeasureInit
    (c : LctConstraints) (topW topH botW botH infoW infoH actionW actionH : Int)
    (wide tall isActionCardTop : Bool) (dir : LayoutDirectionModel) : LctState :=
  let jh : Jvm.JvmHeap LctExt :=
    { objects := #[.instance lctClsOverlay11
        [("$interactiveCellUniverseState", .ext (.overlayState 0)),
         ("$scope", .ext (.coroutineScope 0)),
         ("$windowSizeClass", .ext (.windowSizeClass wide tall)),
         ("$infoCardAnimatable$delegate", .ext (.mutableState 0)),
         ("$actionCardAnimatable$delegate", .ext (.mutableState 1))]] }
  let hp : LctHeap :=
    { constraintsEnv := [(0, c)]
      layoutDir := dir
      isActionCardTop := isActionCardTop
      overlayMeasureFn := fun slot _ =>
        match slot with
        | .topInsets => (lctIntToU32 topW, lctIntToU32 topH)
        | .bottomInsets => (lctIntToU32 botW, lctIntToU32 botH)
        | .infoCard => (lctIntToU32 infoW, lctIntToU32 infoH)
        | .actionCard => (lctIntToU32 actionW, lctIntToU32 actionH) }
  lctInit
    [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext .overlayMeasurableMap), (3, .i64 0)]
    hp jh

/-- Expected captured placement-lambda arguments from `InteractiveCellUniverseOverlay$1$1.measure`. -/
def lctOverlayCaptured
    (topW topH botW botH infoW infoH actionW actionH : Int)
    (wide tall : Bool) : LctOverlayCapture :=
  { topW := lctIntToU32 topW
    topH := lctIntToU32 topH
    bottomW := lctIntToU32 botW
    bottomH := lctIntToU32 botH
    cHandle := 0
    infoW := lctIntToU32 infoW
    infoH := lctIntToU32 infoH
    actionW := lctIntToU32 actionW
    actionH := lctIntToU32 actionH
    wide := wide
    tall := tall
    infoSlotId := 0
    actionSlotId := 1 }

/-- Initial JVM state for `InteractiveCellUniverseOverlay$1$1.measure_3p2s80s$lambda$0`. -/
def lctOverlayPlaceInit
    (c : LctConstraints) (cap : LctOverlayCapture)
    (isActionCardTop : Bool) (dir : LayoutDirectionModel) : LctState :=
  let hp : LctHeap :=
    { stateSlots := [(cap.infoSlotId, .null), (cap.actionSlotId, .null)]
      constraintsEnv := [(0, c)]
      layoutDir := dir
      parentWidth := c.maxW
      isActionCardTop := isActionCardTop
      overlayPlaced := [] }
  lctInit
    [(0, .ext (.overlayPlaceable .topInsets cap.topW cap.topH)),
     (1, .ext (.overlayPlaceable .bottomInsets cap.bottomW cap.bottomH)),
     (2, .i64 cap.cHandle),
     (4, .ext (.overlayPlaceable .infoCard cap.infoW cap.infoH)),
     (5, .ext (.overlayPlaceable .actionCard cap.actionW cap.actionH)),
     (6, .ext (.overlayState 0)),
     (7, .ext (.coroutineScope 0)),
     (8, .ext (.windowSizeClass cap.wide cap.tall)),
     (9, .ext (.mutableState cap.infoSlotId)),
     (10, .ext (.mutableState cap.actionSlotId)),
     (11, .ext .placementScope)]
    hp {}

/-- **Theorem 1a (`overlay_universal_constraints_containment_and_nonOverlap`)**:
    Directly over the real lifted JVM bytecode of
    `InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1.measure-3p2s80s` and
    `measure_3p2s80s$lambda$0`, for **arbitrary** valid `Constraints` (`0 ≤ minW ≤ maxW`,
    `0 ≤ minH ≤ maxH`), arbitrary `isActionCardTopCard ∈ {false, true}`, arbitrary
    `wide ∈ {false, true}`, and arbitrary `LayoutDirectionModel ∈ {.ltr, .rtl}`, whenever both
    cards fit under the exact Kotlin bytecode condition
    `infoH + actionH - topH - botH ≤ c.maxH` and all children fit within `[0, c.maxW] × [0, c.maxH]`:
    1. Container size `(w, h) = (c.maxW, c.maxH)` satisfies `c.minW ≤ w ≤ c.maxW` and
       `c.minH ≤ h ≤ c.maxH`.
    2. Every placed overlay element (cell universe background, top spacer, bottom spacer, info card,
       action card) lies strictly `withinBounds w h`.
    3. Under the exact Kotlin inset-free body condition (`botH ≤ infoH ∧ topH ≤ actionH`),
       the visible inset-adjusted info & action card bodies are strictly `disjoint`.
    4. Whenever the full cards fit vertically (`infoH + actionH ≤ h`) OR side-by-side in wide mode
       (`wide = true ∧ infoW + actionW ≤ w`), their full placed rectangles satisfy
       `disjoint infoRect actionRect`. -/
theorem overlay_universal_constraints_containment_and_nonOverlap
    (c : LctConstraints) (hcValid : c.Valid)
    (cellW cellH topW topH botW botH infoW infoH actionW actionH : Int)
    (wide tall isActionCardTop : Bool) (dir : LayoutDirectionModel)
    (h0CW : 0 ≤ cellW) (hCW : cellW ≤ c.maxW)
    (h0CH : 0 ≤ cellH) (hCH : cellH ≤ c.maxH)
    (h0TW : 0 ≤ topW) (hTW : topW ≤ c.maxW)
    (h0TH : 0 ≤ topH) (hTH : topH ≤ c.maxH)
    (h0BW : 0 ≤ botW) (hBW : botW ≤ c.maxW)
    (h0BH : 0 ≤ botH) (hBH : botH ≤ c.maxH)
    (h0IW : 0 ≤ infoW) (hIW : infoW ≤ c.maxW)
    (h0IH : 0 ≤ infoH) (hIH : infoH ≤ c.maxH)
    (h0AW : 0 ≤ actionW) (hAW : actionW ≤ c.maxW)
    (h0AH : 0 ≤ actionH) (hAH : actionH ≤ c.maxH)
    (hSumIH : infoH + actionH < lctI32Limit)
    (hSumTB : topH + botH < lctI32Limit)
    (hFit : infoH + actionH - topH - botH ≤ c.maxH) :
    let cap := lctOverlayCaptured topW topH botW botH infoW infoH actionW actionH wide tall
    let w := c.maxW
    let h := c.maxH
    let cellUniverseRect := Rect2D.ofOriginSize 0 0 cellW cellH
    let topSpacerRect := Rect2D.ofOriginSize 0 0 topW topH
    let bottomSpacerRect := Rect2D.ofOriginSize 0 (h - botH) botW botH
    let infoRect := Rect2D.ofOriginSize 0 0 infoW infoH
    let actionRect := Rect2D.ofOriginSize
      (if wide then w - actionW else (w - actionW) / 2) (h - actionH) actionW actionH
    ∃ measureEndSt placeEndSt,
      Jvm.runJvmRes lctBaseHooks 80
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_prog
        (lctOverlayMeasureInit c topW topH botW botH infoW infoH actionW actionH wide tall isActionCardTop dir) =
        some (.ext (.measureResult (lctIntToU32 w) (lctIntToU32 h) (.overlay cap)), measureEndSt) ∧
      Jvm.runJvmRes lctHooks1 260
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_3p2s80s_lambda_0_prog
        (lctOverlayPlaceInit c cap isActionCardTop dir) =
        some (.ext .unitObj, placeEndSt) ∧
      placeEndSt.heap.overlayPlaced.reverse =
        [ (.topInsets, topSpacerRect),
          (.bottomInsets, bottomSpacerRect),
          (.infoCard, infoRect),
          (.actionCard, actionRect) ] ∧
      (c.minW ≤ w ∧ w ≤ c.maxW ∧ c.minH ≤ h ∧ h ≤ c.maxH) ∧
      withinBounds w h cellUniverseRect ∧
      withinBounds w h topSpacerRect ∧
      withinBounds w h bottomSpacerRect ∧
      withinBounds w h infoRect ∧
      withinBounds w h actionRect ∧
      (botH ≤ infoH → topH ≤ actionH →
        disjoint
          (Rect2D.ofOriginSize 0 0 infoW (infoH - botH))
          (Rect2D.ofOriginSize
            (if wide then w - actionW else (w - actionW) / 2)
            (h - actionH + topH) actionW (actionH - topH))) ∧
      (infoH + actionH ≤ h → disjoint infoRect actionRect) ∧
      (wide = true → infoW + actionW ≤ w → disjoint infoRect actionRect) := by
  rcases hcValid with ⟨h0MinW, hMinMaxW, hMaxWlt, h0MinH, hMinMaxH, hMaxHlt⟩
  have h0MaxW : 0 ≤ c.maxW := by omega
  have h0MaxH : 0 ≤ c.maxH := by omega
  dsimp only
  have hMeasure :
      ∃ measureEndSt,
        Jvm.runJvmRes lctBaseHooks 80
          InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_prog
          (lctOverlayMeasureInit c topW topH botW botH infoW infoH actionW actionH wide tall isActionCardTop dir) =
          some (.ext (.measureResult (lctIntToU32 c.maxW) (lctIntToU32 c.maxH)
            (.overlay (lctOverlayCaptured topW topH botW botH infoW infoH actionW actionH wide tall))),
            measureEndSt) :=
    Jvm.runJvmRes_exists_of_fast lctBaseHooks 80 _ _ _ rfl (by jvm_rfl)
  have hNotGt :
      (lctIntToU32 c.maxH).toBitVec.slt
        (lctIntToU32 infoH + lctIntToU32 actionH - lctIntToU32 topH - lctIntToU32 botH).toBitVec = false := by
    rw [lct_overlay_slt_eq c.maxH topH botH infoH actionH h0MaxH h0TH h0BH h0IH h0AH hMaxHlt hSumIH hSumTB]
    simp only [decide_eq_false_iff_not]
    omega
  have h0U : lctU32ToInt 0 = 0 := by decide
  have hTWU : lctU32ToInt (lctIntToU32 topW) = topW := lct_u32ToInt_ofInt topW h0TW (by omega)
  have hTHU : lctU32ToInt (lctIntToU32 topH) = topH := lct_u32ToInt_ofInt topH h0TH (by omega)
  have hBWU : lctU32ToInt (lctIntToU32 botW) = botW := lct_u32ToInt_ofInt botW h0BW (by omega)
  have hBHU : lctU32ToInt (lctIntToU32 botH) = botH := lct_u32ToInt_ofInt botH h0BH (by omega)
  have hIWU : lctU32ToInt (lctIntToU32 infoW) = infoW := lct_u32ToInt_ofInt infoW h0IW (by omega)
  have hIHU : lctU32ToInt (lctIntToU32 infoH) = infoH := lct_u32ToInt_ofInt infoH h0IH (by omega)
  have hAWU : lctU32ToInt (lctIntToU32 actionW) = actionW := lct_u32ToInt_ofInt actionW h0AW (by omega)
  have hAHU : lctU32ToInt (lctIntToU32 actionH) = actionH := lct_u32ToInt_ofInt actionH h0AH (by omega)
  have hBotY : lctU32ToInt (lctIntToU32 c.maxH - lctIntToU32 botH) = c.maxH - botH :=
    lct_sub_toInt c.maxH botH h0MaxH h0BH hBH hMaxHlt
  have hActY : lctU32ToInt (lctIntToU32 c.maxH - lctIntToU32 actionH) = c.maxH - actionH :=
    lct_sub_toInt c.maxH actionH h0MaxH h0AH hAH hMaxHlt
  have hActXWide : lctU32ToInt (lctIntToU32 c.maxW - lctIntToU32 actionW) = c.maxW - actionW :=
    lct_sub_toInt c.maxW actionW h0MaxW h0AW hAW hMaxWlt
  have hActXCompact :
      lctU32ToInt
        (UInt32.ofBitVec ((lctIntToU32 c.maxW - lctIntToU32 actionW).toBitVec.sdiv (2 : UInt32).toBitVec)) =
      (c.maxW - actionW) / 2 :=
    lct_signedSdiv2_sub_toInt c.maxW actionW h0MaxW h0AW hAW hMaxWlt
  let prog := InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_3p2s80s_lambda_0_prog
  let rawTop : LctOverlaySlot × Rect2D :=
    (.topInsets, Rect2D.ofOriginSize (lctU32ToInt 0) (lctU32ToInt 0)
      (lctU32ToInt (lctIntToU32 topW)) (lctU32ToInt (lctIntToU32 topH)))
  let rawBot : LctOverlaySlot × Rect2D :=
    (.bottomInsets, Rect2D.ofOriginSize (lctU32ToInt 0) (lctU32ToInt (lctIntToU32 c.maxH - lctIntToU32 botH))
      (lctU32ToInt (lctIntToU32 botW)) (lctU32ToInt (lctIntToU32 botH)))
  let rawInfo : LctOverlaySlot × Rect2D :=
    (.infoCard, Rect2D.ofOriginSize (lctU32ToInt 0) (lctU32ToInt 0)
      (lctU32ToInt (lctIntToU32 infoW)) (lctU32ToInt (lctIntToU32 infoH)))
  have hPlace :
      ∃ placeEndSt,
        Jvm.runJvmRes lctHooks1 260 prog
          (lctOverlayPlaceInit c (lctOverlayCaptured topW topH botW botH infoW infoH actionW actionH wide tall)
            isActionCardTop dir) =
          some (.ext .unitObj, placeEndSt) ∧
        placeEndSt.heap.overlayPlaced.reverse =
          [ (.topInsets, Rect2D.ofOriginSize 0 0 topW topH),
            (.bottomInsets, Rect2D.ofOriginSize 0 (c.maxH - botH) botW botH),
            (.infoCard, Rect2D.ofOriginSize 0 0 infoW infoH),
            (.actionCard, Rect2D.ofOriginSize
              (if wide then c.maxW - actionW else (c.maxW - actionW) / 2)
              (c.maxH - actionH) actionW actionH) ] := by
    cases wide
    · let cap := lctOverlayCaptured topW topH botW botH infoW infoH actionW actionH false tall
      let st0 := lctOverlayPlaceInit c cap isActionCardTop dir
      let st40 : LctState :=
        { pc := 40
          stack :=
            [.i32 (lctIntToU32 c.maxH),
             .i32 (lctIntToU32 infoH + lctIntToU32 actionH - lctIntToU32 topH - lctIntToU32 botH)]
          locals := Jvm.setLocal (Jvm.setLocal st0.locals 12 (.i32 0)) 13 (.i32 0)
          jvmHeap := {}
          heap := { st0.heap with overlayPlaced := [rawBot, rawTop] } }
      let rawAct : LctOverlaySlot × Rect2D :=
        (.actionCard, Rect2D.ofOriginSize
          (lctU32ToInt (UInt32.ofBitVec ((lctIntToU32 c.maxW - lctIntToU32 actionW).toBitVec.sdiv (2 : UInt32).toBitVec)))
          (lctU32ToInt (lctIntToU32 c.maxH - lctIntToU32 actionH))
          (lctU32ToInt (lctIntToU32 actionW)) (lctU32ToInt (lctIntToU32 actionH)))
      have hRawEq : [rawTop, rawBot, rawInfo, rawAct] =
          [ (.topInsets, Rect2D.ofOriginSize 0 0 topW topH),
            (.bottomInsets, Rect2D.ofOriginSize 0 (c.maxH - botH) botW botH),
            (.infoCard, Rect2D.ofOriginSize 0 0 infoW infoH),
            (.actionCard, Rect2D.ofOriginSize
              (if false then c.maxW - actionW else (c.maxW - actionW) / 2)
              (c.maxH - actionH) actionW actionH) ] := by
        simp only [rawTop, rawBot, rawInfo, rawAct, h0U, hTWU, hTHU, hBWU, hBHU, hIWU, hIHU,
          hAWU, hAHU, hBotY, hActY, hActXCompact, Bool.false_eq_true, ↓reduceIte]
      rw [← hRawEq]
      apply Jvm.runJvmRes_exists_of_proj lctHooks1 260 prog st0 (.ext .unitObj)
        (fun s => s.heap.overlayPlaced.reverse) [rawTop, rawBot, rawInfo, rawAct] rfl
      have hStep40 : Jvm.stepFastN lctHooks1 40 260 prog 0 prog st0 = some (220, 40, prog.drop 40, st40) := by
        jvm_rfl
      rw [Jvm.runJvmResFast_of_stepFastN lctHooks1 40 260 prog 0 prog st0 220 40 (prog.drop 40) st40 hStep40]
      have hDrop40 : prog.drop 40 = .if_icmpgt 46 :: prog.drop 41 := rfl
      rw [hDrop40, lct_runJvmResFast_if_icmpgt_fallthrough (h := hNotGt)]
      jvm_rfl
    · let cap := lctOverlayCaptured topW topH botW botH infoW infoH actionW actionH true tall
      let st0 := lctOverlayPlaceInit c cap isActionCardTop dir
      let st40 : LctState :=
        { pc := 40
          stack :=
            [.i32 (lctIntToU32 c.maxH),
             .i32 (lctIntToU32 infoH + lctIntToU32 actionH - lctIntToU32 topH - lctIntToU32 botH)]
          locals := Jvm.setLocal (Jvm.setLocal st0.locals 12 (.i32 0)) 13 (.i32 0)
          jvmHeap := {}
          heap := { st0.heap with overlayPlaced := [rawBot, rawTop] } }
      let rawAct : LctOverlaySlot × Rect2D :=
        (.actionCard, Rect2D.ofOriginSize
          (lctU32ToInt (lctIntToU32 c.maxW - lctIntToU32 actionW))
          (lctU32ToInt (lctIntToU32 c.maxH - lctIntToU32 actionH))
          (lctU32ToInt (lctIntToU32 actionW)) (lctU32ToInt (lctIntToU32 actionH)))
      have hRawEq : [rawTop, rawBot, rawInfo, rawAct] =
          [ (.topInsets, Rect2D.ofOriginSize 0 0 topW topH),
            (.bottomInsets, Rect2D.ofOriginSize 0 (c.maxH - botH) botW botH),
            (.infoCard, Rect2D.ofOriginSize 0 0 infoW infoH),
            (.actionCard, Rect2D.ofOriginSize
              (if true then c.maxW - actionW else (c.maxW - actionW) / 2)
              (c.maxH - actionH) actionW actionH) ] := by
        simp only [rawTop, rawBot, rawInfo, rawAct, h0U, hTWU, hTHU, hBWU, hBHU, hIWU, hIHU,
          hAWU, hAHU, hBotY, hActY, hActXWide, ↓reduceIte]
      rw [← hRawEq]
      apply Jvm.runJvmRes_exists_of_proj lctHooks1 260 prog st0 (.ext .unitObj)
        (fun s => s.heap.overlayPlaced.reverse) [rawTop, rawBot, rawInfo, rawAct] rfl
      have hStep40 : Jvm.stepFastN lctHooks1 40 260 prog 0 prog st0 = some (220, 40, prog.drop 40, st40) := by
        jvm_rfl
      rw [Jvm.runJvmResFast_of_stepFastN lctHooks1 40 260 prog 0 prog st0 220 40 (prog.drop 40) st40 hStep40]
      have hDrop40 : prog.drop 40 = .if_icmpgt 46 :: prog.drop 41 := rfl
      rw [hDrop40, lct_runJvmResFast_if_icmpgt_fallthrough (h := hNotGt)]
      jvm_rfl
  rcases hMeasure with ⟨mSt, hmEq⟩
  rcases hPlace with ⟨pSt, hpEq, hPlaced⟩
  refine ⟨mSt, pSt, hmEq, hpEq, hPlaced, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · unfold withinBounds Rect2D.ofOriginSize; dsimp only; omega
  · unfold withinBounds Rect2D.ofOriginSize; dsimp only; omega
  · unfold withinBounds Rect2D.ofOriginSize; dsimp only; omega
  · unfold withinBounds Rect2D.ofOriginSize; dsimp only; omega
  · unfold withinBounds Rect2D.ofOriginSize; cases wide <;> dsimp only <;> omega
  · intro _ _
    unfold disjoint Rect2D.ofOriginSize; dsimp only
    right; right; left; omega
  · intro hVert
    unfold disjoint Rect2D.ofOriginSize; dsimp only
    right; right; left; omega
  · intro hWide hHoriz
    subst hWide
    unfold disjoint Rect2D.ofOriginSize; simp only [↓reduceIte]
    left; omega

/-- **Theorem 1b (`overlay_overflow_topCard_containment_and_nonOverlap`)**:
    Over the **overflow branch** (`infoH + actionH - topH - botH > c.maxH`) of the real lifted
    `InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1` measure & placement
    bytecode, for arbitrary valid `c : LctConstraints`, BOTH `isActionCardTopCard ∈ {false, true}`,
    BOTH `wide ∈ {false, true}`, and BOTH `LayoutDirectionModel ∈ {.ltr, .rtl}`:
    - Container size satisfies `c.minW ≤ w ≤ c.maxW` and `c.minH ≤ h ≤ c.maxH`.
    - Spacers (`TopInsets`, `BottomInsets`) and cell universe lie strictly `withinBounds w h`.
    - When `isActionCardTopCard = true`, the action card stays strictly `withinBounds w h`, the
      info card is placed off-screen at `y = -infoH + botH`, and whenever `botH + actionH ≤ h`,
      `disjoint infoRect actionRect`.
    - When `isActionCardTopCard = false`, the info card stays strictly `withinBounds w h`, the
      action card is placed off-screen at `y = h - topH`, and whenever `infoH + topH ≤ h`,
      `disjoint infoRect actionRect`. -/
theorem overlay_overflow_topCard_containment_and_nonOverlap
    (c : LctConstraints) (hcValid : c.Valid)
    (cellW cellH topW topH botW botH infoW infoH actionW actionH : Int)
    (wide tall isActionCardTop : Bool) (dir : LayoutDirectionModel)
    (h0CW : 0 ≤ cellW) (hCW : cellW ≤ c.maxW)
    (h0CH : 0 ≤ cellH) (hCH : cellH ≤ c.maxH)
    (h0TW : 0 ≤ topW) (hTW : topW ≤ c.maxW)
    (h0TH : 0 ≤ topH) (hTH : topH ≤ c.maxH)
    (h0BW : 0 ≤ botW) (hBW : botW ≤ c.maxW)
    (h0BH : 0 ≤ botH) (hBH : botH ≤ c.maxH)
    (h0IW : 0 ≤ infoW) (hIW : infoW ≤ c.maxW)
    (h0IH : 0 ≤ infoH) (hIH : infoH ≤ c.maxH)
    (h0AW : 0 ≤ actionW) (hAW : actionW ≤ c.maxW)
    (h0AH : 0 ≤ actionH) (hAH : actionH ≤ c.maxH)
    (hSumIH : infoH + actionH < lctI32Limit)
    (hSumTB : topH + botH < lctI32Limit)
    (hOverflow : c.maxH < infoH + actionH - topH - botH) :
    let cap := lctOverlayCaptured topW topH botW botH infoW infoH actionW actionH wide tall
    let w := c.maxW
    let h := c.maxH
    let cellUniverseRect := Rect2D.ofOriginSize 0 0 cellW cellH
    let topSpacerRect := Rect2D.ofOriginSize 0 0 topW topH
    let bottomSpacerRect := Rect2D.ofOriginSize 0 (h - botH) botW botH
    let infoRect := Rect2D.ofOriginSize 0 (if isActionCardTop then -infoH + botH else 0) infoW infoH
    let actionRect := Rect2D.ofOriginSize
      (if wide then w - actionW else (w - actionW) / 2)
      (if isActionCardTop then h - actionH else h - topH) actionW actionH
    ∃ measureEndSt placeEndSt,
      Jvm.runJvmRes lctBaseHooks 80
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_prog
        (lctOverlayMeasureInit c topW topH botW botH infoW infoH actionW actionH wide tall isActionCardTop dir) =
        some (.ext (.measureResult (lctIntToU32 w) (lctIntToU32 h) (.overlay cap)), measureEndSt) ∧
      Jvm.runJvmRes lctHooks1 260
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_3p2s80s_lambda_0_prog
        (lctOverlayPlaceInit c cap isActionCardTop dir) =
        some (.ext .unitObj, placeEndSt) ∧
      placeEndSt.heap.overlayPlaced.reverse =
        [ (.topInsets, topSpacerRect),
          (.bottomInsets, bottomSpacerRect),
          (.infoCard, infoRect),
          (.actionCard, actionRect) ] ∧
      (c.minW ≤ w ∧ w ≤ c.maxW ∧ c.minH ≤ h ∧ h ≤ c.maxH) ∧
      withinBounds w h cellUniverseRect ∧
      withinBounds w h topSpacerRect ∧
      withinBounds w h bottomSpacerRect ∧
      (isActionCardTop = true →
        withinBounds w h actionRect ∧ (botH + actionH ≤ h → disjoint infoRect actionRect)) ∧
      (isActionCardTop = false →
        withinBounds w h infoRect ∧ (infoH + topH ≤ h → disjoint infoRect actionRect)) := by
  rcases hcValid with ⟨h0MinW, hMinMaxW, hMaxWlt, h0MinH, hMinMaxH, hMaxHlt⟩
  have h0MaxW : 0 ≤ c.maxW := by omega
  have h0MaxH : 0 ≤ c.maxH := by omega
  dsimp only
  have hMeasure :
      ∃ measureEndSt,
        Jvm.runJvmRes lctBaseHooks 80
          InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_prog
          (lctOverlayMeasureInit c topW topH botW botH infoW infoH actionW actionH wide tall isActionCardTop dir) =
          some (.ext (.measureResult (lctIntToU32 c.maxW) (lctIntToU32 c.maxH)
            (.overlay (lctOverlayCaptured topW topH botW botH infoW infoH actionW actionH wide tall))),
            measureEndSt) :=
    Jvm.runJvmRes_exists_of_fast lctBaseHooks 80 _ _ _ rfl (by jvm_rfl)
  have hIsGt :
      (lctIntToU32 c.maxH).toBitVec.slt
        (lctIntToU32 infoH + lctIntToU32 actionH - lctIntToU32 topH - lctIntToU32 botH).toBitVec = true := by
    rw [lct_overlay_slt_eq c.maxH topH botH infoH actionH h0MaxH h0TH h0BH h0IH h0AH hMaxHlt hSumIH hSumTB]
    simp only [decide_eq_true_eq]
    omega
  have h0U : lctU32ToInt 0 = 0 := by decide
  have hTWU : lctU32ToInt (lctIntToU32 topW) = topW := lct_u32ToInt_ofInt topW h0TW (by omega)
  have hTHU : lctU32ToInt (lctIntToU32 topH) = topH := lct_u32ToInt_ofInt topH h0TH (by omega)
  have hBWU : lctU32ToInt (lctIntToU32 botW) = botW := lct_u32ToInt_ofInt botW h0BW (by omega)
  have hBHU : lctU32ToInt (lctIntToU32 botH) = botH := lct_u32ToInt_ofInt botH h0BH (by omega)
  have hIWU : lctU32ToInt (lctIntToU32 infoW) = infoW := lct_u32ToInt_ofInt infoW h0IW (by omega)
  have hIHU : lctU32ToInt (lctIntToU32 infoH) = infoH := lct_u32ToInt_ofInt infoH h0IH (by omega)
  have hAWU : lctU32ToInt (lctIntToU32 actionW) = actionW := lct_u32ToInt_ofInt actionW h0AW (by omega)
  have hAHU : lctU32ToInt (lctIntToU32 actionH) = actionH := lct_u32ToInt_ofInt actionH h0AH (by omega)
  have hBotY : lctU32ToInt (lctIntToU32 c.maxH - lctIntToU32 botH) = c.maxH - botH :=
    lct_sub_toInt c.maxH botH h0MaxH h0BH hBH hMaxHlt
  have hActYOn : lctU32ToInt (lctIntToU32 c.maxH - lctIntToU32 actionH) = c.maxH - actionH :=
    lct_sub_toInt c.maxH actionH h0MaxH h0AH hAH hMaxHlt
  have hActYOff : lctU32ToInt (lctIntToU32 c.maxH - lctIntToU32 topH) = c.maxH - topH :=
    lct_sub_toInt c.maxH topH h0MaxH h0TH hTH hMaxHlt
  have hInfoYOff : lctU32ToInt (-lctIntToU32 infoH + lctIntToU32 botH) = -infoH + botH :=
    lct_neg_add_toInt infoH botH h0IH h0BH (by omega) (by omega)
  have hActXWide : lctU32ToInt (lctIntToU32 c.maxW - lctIntToU32 actionW) = c.maxW - actionW :=
    lct_sub_toInt c.maxW actionW h0MaxW h0AW hAW hMaxWlt
  have hActXCompact :
      lctU32ToInt
        (UInt32.ofBitVec ((lctIntToU32 c.maxW - lctIntToU32 actionW).toBitVec.sdiv (2 : UInt32).toBitVec)) =
      (c.maxW - actionW) / 2 :=
    lct_signedSdiv2_sub_toInt c.maxW actionW h0MaxW h0AW hAW hMaxWlt
  let prog := InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_3p2s80s_lambda_0_prog
  let rawTop : LctOverlaySlot × Rect2D :=
    (.topInsets, Rect2D.ofOriginSize (lctU32ToInt 0) (lctU32ToInt 0)
      (lctU32ToInt (lctIntToU32 topW)) (lctU32ToInt (lctIntToU32 topH)))
  let rawBot : LctOverlaySlot × Rect2D :=
    (.bottomInsets, Rect2D.ofOriginSize (lctU32ToInt 0) (lctU32ToInt (lctIntToU32 c.maxH - lctIntToU32 botH))
      (lctU32ToInt (lctIntToU32 botW)) (lctU32ToInt (lctIntToU32 botH)))
  have hPlace :
      ∃ placeEndSt,
        Jvm.runJvmRes lctHooks1 260 prog
          (lctOverlayPlaceInit c (lctOverlayCaptured topW topH botW botH infoW infoH actionW actionH wide tall)
            isActionCardTop dir) =
          some (.ext .unitObj, placeEndSt) ∧
        placeEndSt.heap.overlayPlaced.reverse =
          [ (.topInsets, Rect2D.ofOriginSize 0 0 topW topH),
            (.bottomInsets, Rect2D.ofOriginSize 0 (c.maxH - botH) botW botH),
            (.infoCard, Rect2D.ofOriginSize 0 (if isActionCardTop then -infoH + botH else 0) infoW infoH),
            (.actionCard, Rect2D.ofOriginSize
              (if wide then c.maxW - actionW else (c.maxW - actionW) / 2)
              (if isActionCardTop then c.maxH - actionH else c.maxH - topH) actionW actionH) ] := by
    cases isActionCardTop <;> cases wide
    · let cap := lctOverlayCaptured topW topH botW botH infoW infoH actionW actionH false tall
      let st0 := lctOverlayPlaceInit c cap false dir
      let st40 : LctState :=
        { pc := 40
          stack :=
            [.i32 (lctIntToU32 c.maxH),
             .i32 (lctIntToU32 infoH + lctIntToU32 actionH - lctIntToU32 topH - lctIntToU32 botH)]
          locals := Jvm.setLocal (Jvm.setLocal st0.locals 12 (.i32 0)) 13 (.i32 0)
          jvmHeap := {}
          heap := { st0.heap with overlayPlaced := [rawBot, rawTop] } }
      let rawInfo : LctOverlaySlot × Rect2D :=
        (.infoCard, Rect2D.ofOriginSize (lctU32ToInt 0) (lctU32ToInt 0)
          (lctU32ToInt (lctIntToU32 infoW)) (lctU32ToInt (lctIntToU32 infoH)))
      let rawAct : LctOverlaySlot × Rect2D :=
        (.actionCard, Rect2D.ofOriginSize
          (lctU32ToInt (UInt32.ofBitVec ((lctIntToU32 c.maxW - lctIntToU32 actionW).toBitVec.sdiv (2 : UInt32).toBitVec)))
          (lctU32ToInt (lctIntToU32 c.maxH - lctIntToU32 topH))
          (lctU32ToInt (lctIntToU32 actionW)) (lctU32ToInt (lctIntToU32 actionH)))
      have hRawEq : [rawTop, rawBot, rawInfo, rawAct] =
          [ (.topInsets, Rect2D.ofOriginSize 0 0 topW topH),
            (.bottomInsets, Rect2D.ofOriginSize 0 (c.maxH - botH) botW botH),
            (.infoCard, Rect2D.ofOriginSize 0 0 infoW infoH),
            (.actionCard, Rect2D.ofOriginSize ((c.maxW - actionW) / 2) (c.maxH - topH) actionW actionH) ] := by
        simp only [rawTop, rawBot, rawInfo, rawAct, h0U, hTWU, hTHU, hBWU, hBHU, hIWU, hIHU,
          hAWU, hAHU, hBotY, hActYOff, hActXCompact]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hRawEq]
      apply Jvm.runJvmRes_exists_of_proj lctHooks1 260 prog st0 (.ext .unitObj)
        (fun s => s.heap.overlayPlaced.reverse) [rawTop, rawBot, rawInfo, rawAct] rfl
      have hStep40 : Jvm.stepFastN lctHooks1 40 260 prog 0 prog st0 = some (220, 40, prog.drop 40, st40) := by
        jvm_rfl
      rw [Jvm.runJvmResFast_of_stepFastN lctHooks1 40 260 prog 0 prog st0 220 40 (prog.drop 40) st40 hStep40]
      have hDrop40 : prog.drop 40 = .if_icmpgt 46 :: prog.drop 41 := rfl
      rw [hDrop40, lct_runJvmResFast_if_icmpgt_taken (h := hIsGt)]
      jvm_rfl
    · let cap := lctOverlayCaptured topW topH botW botH infoW infoH actionW actionH true tall
      let st0 := lctOverlayPlaceInit c cap false dir
      let st40 : LctState :=
        { pc := 40
          stack :=
            [.i32 (lctIntToU32 c.maxH),
             .i32 (lctIntToU32 infoH + lctIntToU32 actionH - lctIntToU32 topH - lctIntToU32 botH)]
          locals := Jvm.setLocal (Jvm.setLocal st0.locals 12 (.i32 0)) 13 (.i32 0)
          jvmHeap := {}
          heap := { st0.heap with overlayPlaced := [rawBot, rawTop] } }
      let rawInfo : LctOverlaySlot × Rect2D :=
        (.infoCard, Rect2D.ofOriginSize (lctU32ToInt 0) (lctU32ToInt 0)
          (lctU32ToInt (lctIntToU32 infoW)) (lctU32ToInt (lctIntToU32 infoH)))
      let rawAct : LctOverlaySlot × Rect2D :=
        (.actionCard, Rect2D.ofOriginSize
          (lctU32ToInt (lctIntToU32 c.maxW - lctIntToU32 actionW))
          (lctU32ToInt (lctIntToU32 c.maxH - lctIntToU32 topH))
          (lctU32ToInt (lctIntToU32 actionW)) (lctU32ToInt (lctIntToU32 actionH)))
      have hRawEq : [rawTop, rawBot, rawInfo, rawAct] =
          [ (.topInsets, Rect2D.ofOriginSize 0 0 topW topH),
            (.bottomInsets, Rect2D.ofOriginSize 0 (c.maxH - botH) botW botH),
            (.infoCard, Rect2D.ofOriginSize 0 0 infoW infoH),
            (.actionCard, Rect2D.ofOriginSize (c.maxW - actionW) (c.maxH - topH) actionW actionH) ] := by
        simp only [rawTop, rawBot, rawInfo, rawAct, h0U, hTWU, hTHU, hBWU, hBHU, hIWU, hIHU,
          hAWU, hAHU, hBotY, hActYOff, hActXWide]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hRawEq]
      apply Jvm.runJvmRes_exists_of_proj lctHooks1 260 prog st0 (.ext .unitObj)
        (fun s => s.heap.overlayPlaced.reverse) [rawTop, rawBot, rawInfo, rawAct] rfl
      have hStep40 : Jvm.stepFastN lctHooks1 40 260 prog 0 prog st0 = some (220, 40, prog.drop 40, st40) := by
        jvm_rfl
      rw [Jvm.runJvmResFast_of_stepFastN lctHooks1 40 260 prog 0 prog st0 220 40 (prog.drop 40) st40 hStep40]
      have hDrop40 : prog.drop 40 = .if_icmpgt 46 :: prog.drop 41 := rfl
      rw [hDrop40, lct_runJvmResFast_if_icmpgt_taken (h := hIsGt)]
      jvm_rfl
    · let cap := lctOverlayCaptured topW topH botW botH infoW infoH actionW actionH false tall
      let st0 := lctOverlayPlaceInit c cap true dir
      let st40 : LctState :=
        { pc := 40
          stack :=
            [.i32 (lctIntToU32 c.maxH),
             .i32 (lctIntToU32 infoH + lctIntToU32 actionH - lctIntToU32 topH - lctIntToU32 botH)]
          locals := Jvm.setLocal (Jvm.setLocal st0.locals 12 (.i32 0)) 13 (.i32 0)
          jvmHeap := {}
          heap := { st0.heap with overlayPlaced := [rawBot, rawTop] } }
      let rawInfo : LctOverlaySlot × Rect2D :=
        (.infoCard, Rect2D.ofOriginSize (lctU32ToInt 0) (lctU32ToInt (-lctIntToU32 infoH + lctIntToU32 botH))
          (lctU32ToInt (lctIntToU32 infoW)) (lctU32ToInt (lctIntToU32 infoH)))
      let rawAct : LctOverlaySlot × Rect2D :=
        (.actionCard, Rect2D.ofOriginSize
          (lctU32ToInt (UInt32.ofBitVec ((lctIntToU32 c.maxW - lctIntToU32 actionW).toBitVec.sdiv (2 : UInt32).toBitVec)))
          (lctU32ToInt (lctIntToU32 c.maxH - lctIntToU32 actionH))
          (lctU32ToInt (lctIntToU32 actionW)) (lctU32ToInt (lctIntToU32 actionH)))
      have hRawEq : [rawTop, rawBot, rawInfo, rawAct] =
          [ (.topInsets, Rect2D.ofOriginSize 0 0 topW topH),
            (.bottomInsets, Rect2D.ofOriginSize 0 (c.maxH - botH) botW botH),
            (.infoCard, Rect2D.ofOriginSize 0 (-infoH + botH) infoW infoH),
            (.actionCard, Rect2D.ofOriginSize ((c.maxW - actionW) / 2) (c.maxH - actionH) actionW actionH) ] := by
        simp only [rawTop, rawBot, rawInfo, rawAct, h0U, hTWU, hTHU, hBWU, hBHU, hIWU, hIHU,
          hAWU, hAHU, hBotY, hInfoYOff, hActYOn, hActXCompact]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hRawEq]
      apply Jvm.runJvmRes_exists_of_proj lctHooks1 260 prog st0 (.ext .unitObj)
        (fun s => s.heap.overlayPlaced.reverse) [rawTop, rawBot, rawInfo, rawAct] rfl
      have hStep40 : Jvm.stepFastN lctHooks1 40 260 prog 0 prog st0 = some (220, 40, prog.drop 40, st40) := by
        jvm_rfl
      rw [Jvm.runJvmResFast_of_stepFastN lctHooks1 40 260 prog 0 prog st0 220 40 (prog.drop 40) st40 hStep40]
      have hDrop40 : prog.drop 40 = .if_icmpgt 46 :: prog.drop 41 := rfl
      rw [hDrop40, lct_runJvmResFast_if_icmpgt_taken (h := hIsGt)]
      jvm_rfl
    · let cap := lctOverlayCaptured topW topH botW botH infoW infoH actionW actionH true tall
      let st0 := lctOverlayPlaceInit c cap true dir
      let st40 : LctState :=
        { pc := 40
          stack :=
            [.i32 (lctIntToU32 c.maxH),
             .i32 (lctIntToU32 infoH + lctIntToU32 actionH - lctIntToU32 topH - lctIntToU32 botH)]
          locals := Jvm.setLocal (Jvm.setLocal st0.locals 12 (.i32 0)) 13 (.i32 0)
          jvmHeap := {}
          heap := { st0.heap with overlayPlaced := [rawBot, rawTop] } }
      let rawInfo : LctOverlaySlot × Rect2D :=
        (.infoCard, Rect2D.ofOriginSize (lctU32ToInt 0) (lctU32ToInt (-lctIntToU32 infoH + lctIntToU32 botH))
          (lctU32ToInt (lctIntToU32 infoW)) (lctU32ToInt (lctIntToU32 infoH)))
      let rawAct : LctOverlaySlot × Rect2D :=
        (.actionCard, Rect2D.ofOriginSize
          (lctU32ToInt (lctIntToU32 c.maxW - lctIntToU32 actionW))
          (lctU32ToInt (lctIntToU32 c.maxH - lctIntToU32 actionH))
          (lctU32ToInt (lctIntToU32 actionW)) (lctU32ToInt (lctIntToU32 actionH)))
      have hRawEq : [rawTop, rawBot, rawInfo, rawAct] =
          [ (.topInsets, Rect2D.ofOriginSize 0 0 topW topH),
            (.bottomInsets, Rect2D.ofOriginSize 0 (c.maxH - botH) botW botH),
            (.infoCard, Rect2D.ofOriginSize 0 (-infoH + botH) infoW infoH),
            (.actionCard, Rect2D.ofOriginSize (c.maxW - actionW) (c.maxH - actionH) actionW actionH) ] := by
        simp only [rawTop, rawBot, rawInfo, rawAct, h0U, hTWU, hTHU, hBWU, hBHU, hIWU, hIHU,
          hAWU, hAHU, hBotY, hInfoYOff, hActYOn, hActXWide]
      simp only [↓reduceIte]
      rw [← hRawEq]
      apply Jvm.runJvmRes_exists_of_proj lctHooks1 260 prog st0 (.ext .unitObj)
        (fun s => s.heap.overlayPlaced.reverse) [rawTop, rawBot, rawInfo, rawAct] rfl
      have hStep40 : Jvm.stepFastN lctHooks1 40 260 prog 0 prog st0 = some (220, 40, prog.drop 40, st40) := by
        jvm_rfl
      rw [Jvm.runJvmResFast_of_stepFastN lctHooks1 40 260 prog 0 prog st0 220 40 (prog.drop 40) st40 hStep40]
      have hDrop40 : prog.drop 40 = .if_icmpgt 46 :: prog.drop 41 := rfl
      rw [hDrop40, lct_runJvmResFast_if_icmpgt_taken (h := hIsGt)]
      jvm_rfl
  rcases hMeasure with ⟨mSt, hmEq⟩
  rcases hPlace with ⟨pSt, hpEq, hPlaced⟩
  refine ⟨mSt, pSt, hmEq, hpEq, hPlaced, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · unfold withinBounds Rect2D.ofOriginSize; dsimp only; omega
  · unfold withinBounds Rect2D.ofOriginSize; dsimp only; omega
  · unfold withinBounds Rect2D.ofOriginSize; dsimp only; omega
  · intro hTop
    subst hTop
    refine ⟨?_, ?_⟩
    · unfold withinBounds Rect2D.ofOriginSize; cases wide <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · intro hDisjH
      unfold disjoint Rect2D.ofOriginSize; simp only [↓reduceIte]
      right; right; left; omega
  · intro hNotTop
    subst hNotTop
    refine ⟨?_, ?_⟩
    · unfold withinBounds Rect2D.ofOriginSize; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · intro hDisjH
      unfold disjoint Rect2D.ofOriginSize; simp only [Bool.false_eq_true, ↓reduceIte]
      right; right; left; omega

/-! ## Section 5: Theorem 2 — `CellUniverseActionCard` Universal Containment & Non-Overlap -/

/-- Canonical tag for the expanded inline content pane (`Speed` / `Edit` / `Settings`). -/
def lctInlineTabTag : InlineTab → String
  | .speed => "InlineSpeedPane"
  | .edit => "InlineEditPane"
  | .settings => "InlineSettingsPane"

/-- Placed rectangle of a horizontally centered child inside `NavContainer` (matching
    `Column(horizontalAlignment = Alignment.CenterHorizontally)` in `CellUniverseActionCard.kt:232`)
    for both `LayoutDirectionModel.ltr` and `.rtl`. -/
def lctCenteredChildRect
    (dir : LayoutDirectionModel) (parentLeft parentW childY childW childH : Int) : Rect2D :=
  let relX := (parentW - childW) / 2
  let absX := match dir with
    | .ltr => parentLeft + relX
    | .rtl => parentLeft + (parentW - childW - relX)
  Rect2D.ofOriginSize absX childY childW childH

/-- Initial JVM state for `CellUniverseActionCard$4$1$2$1.measure-3p2s80s` over arbitrary valid
    `Constraints`, propagating exact `Constraints.offset(vertical = -minIntrinsicHeight)` and
    `Constraints.copy(minWidth = navW)`. -/
def lctActionCardMeasureInit
    (c : LctConstraints) (minRowH wantRowW wantRowH wantNavW wantNavH : Int)
    (dir : LayoutDirectionModel) : LctState :=
  let jh : Jvm.JvmHeap LctExt :=
    { objects := #[.instance lctClsActionCardMeasure []] }
  let hp : LctHeap :=
    { constraintsEnv := [(0, c)]
      nextConstraintId := 1
      layoutDir := dir
      minIntrinsicH := fun _ _ => lctIntToU32 minRowH
      actionCardMeasureFn := fun slot effC =>
        match slot with
        | .navContainer =>
          (lctIntToU32 (effC.constrainW wantNavW), lctIntToU32 (effC.constrainH wantNavH))
        | .actionControlRow =>
          (lctIntToU32 (effC.constrainW wantRowW), lctIntToU32 (effC.constrainH wantRowH)) }
  lctInit
    [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext .actionCardMeasurableMap), (3, .i64 0)]
    hp jh

/-- Initial JVM state for `CellUniverseActionCard$4$1$2$1.measure_3p2s80s$lambda$0` with
    `LayoutDirectionModel`-aware `placeRelative`. -/
def lctActionCardPlaceInit
    (cap : LctActionCardCapture) (parentW : Int) (dir : LayoutDirectionModel) : LctState :=
  let hp : LctHeap :=
    { layoutDir := dir
      parentWidth := parentW
      actionCardPlaced := [] }
  lctInit
    [(0, .ext (.actionCardPlaceable .actionControlRow cap.rowW cap.rowH)),
     (1, .ext (.actionCardPlaceable .navContainer cap.navW cap.navH)),
     (2, .i32 cap.totalW),
     (3, .ext .placementScope)]
    hp {}

/-- **Theorem 2 (`actionCard_universal_constraints_containment_and_nonOverlap`)**:
    Directly over the real lifted JVM bytecode of
    `CellUniverseActionCardKt$CellUniverseActionCard$4$1$2$1.measure-3p2s80s` and
    `measure_3p2s80s$lambda$0`, for **arbitrary** valid `Constraints` (`0 ≤ minW ≤ maxW`,
    `0 ≤ minH ≤ maxH`), arbitrary expansion state `isExpanded ∈ {false, true}`, all 3 inline tabs
    `tab ∈ {InlineTab.speed, InlineTab.edit, InlineTab.settings}`, and both
    `LayoutDirectionModel ∈ {.ltr, .rtl}`:
    1. Bytecode propagates exact `navC = c.offset 0 (-minRowH)` to `NavContainer` and
       `rowC = c.copyMinWidth navW` to `ActionControlRow`.
    2. Measured card size `(cardW, cardH)` satisfies `c.minW ≤ cardW ≤ c.maxW` and
       `c.minH ≤ cardH ≤ c.maxH`.
    3. The control row (`controlRowRect`), navigation container (`navContainerRect`), expanded
       content pane (`contentPaneRect`, for `Speed` / `Edit` / `Settings`), and navigation bar
       (`navBarRect`) all lie strictly `withinBounds cardW cardH` (in both LTR and RTL).
    4. `controlRowRect`, `contentPaneRect`, and `navBarRect` occupy **pairwise disjoint** vertical
       bands (`disjoint` proved for all 3 pairs!). -/
theorem actionCard_universal_constraints_containment_and_nonOverlap
    (c : LctConstraints) (hcValid : c.Valid)
    (isExpanded : Bool) (_tab : InlineTab) (dir : LayoutDirectionModel)
    (minRowH wantRowW wantRowH paneW paneH navBarW navBarH : Int)
    (hMinRowLo : c.minH ≤ minRowH) (hMinRowHi : minRowH ≤ c.maxH)
    (hWantRowH : wantRowH ≤ minRowH)
    (h0PaneW : 0 ≤ paneW) (h0PaneH : 0 ≤ paneH)
    (h0NavBarW : 0 ≤ navBarW) (h0NavBarH : 0 ≤ navBarH)
    (hExpandedFitsW : isExpanded = true → paneW ≤ c.maxW ∧ navBarW ≤ c.maxW)
    (hExpandedFitsH : isExpanded = true → paneH + navBarH ≤ c.maxH - minRowH) :
    let effPaneW := if isExpanded then paneW else 0
    let effPaneH := if isExpanded then paneH else 0
    let effNavBarW := if isExpanded then navBarW else 0
    let effNavBarH := if isExpanded then navBarH else 0
    let wantNavW := max effPaneW effNavBarW
    let wantNavH := effPaneH + effNavBarH
    let navC := c.offset 0 (-minRowH)
    let navW := navC.constrainW wantNavW
    let navH := navC.constrainH wantNavH
    let rowC := c.copyMinWidth navW
    let rowW := rowC.constrainW wantRowW
    let rowH := rowC.constrainH wantRowH
    let cardW := max rowW navW
    let cardH := rowH + navH
    let cap : LctActionCardCapture :=
      { rowW := lctIntToU32 rowW
        rowH := lctIntToU32 rowH
        navW := lctIntToU32 navW
        navH := lctIntToU32 navH
        totalW := lctIntToU32 cardW }
    let controlRowRect := lctPlaceRelativeRect dir cardW 0 0 rowW rowH
    let navContainerRect := lctPlaceRelativeRect dir cardW ((cardW - navW) / 2) rowH navW navH
    let contentPaneRect := lctCenteredChildRect dir navContainerRect.left navW rowH effPaneW effPaneH
    let navBarRect := lctCenteredChildRect dir navContainerRect.left navW (rowH + effPaneH) effNavBarW effNavBarH
    ∃ measureEndSt placeEndSt,
      Jvm.runJvmRes lctBaseHooks 80
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_prog
        (lctActionCardMeasureInit c minRowH wantRowW wantRowH wantNavW wantNavH dir) =
        some (.ext (.measureResult (lctIntToU32 cardW) (lctIntToU32 cardH) (.actionCard cap)), measureEndSt) ∧
      measureEndSt.heap.measuredActionCardConstraints.reverse =
        [ (.navContainer, navC), (.actionControlRow, rowC) ] ∧
      Jvm.runJvmRes lctBaseHooks 40
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_3p2s80s_lambda_0_prog
        (lctActionCardPlaceInit cap cardW dir) =
        some (.ext .unitObj, placeEndSt) ∧
      placeEndSt.heap.actionCardPlaced.reverse =
        [ (.actionControlRow, controlRowRect), (.navContainer, navContainerRect) ] ∧
      (c.minW ≤ cardW ∧ cardW ≤ c.maxW ∧ c.minH ≤ cardH ∧ cardH ≤ c.maxH) ∧
      withinBounds cardW cardH controlRowRect ∧
      withinBounds cardW cardH navContainerRect ∧
      withinBounds cardW cardH contentPaneRect ∧
      withinBounds cardW cardH navBarRect ∧
      disjoint controlRowRect contentPaneRect ∧
      disjoint controlRowRect navBarRect ∧
      disjoint contentPaneRect navBarRect := by
  rcases hcValid with ⟨h0MinW, hMinMaxW, hMaxWlt, h0MinH, hMinMaxH, hMaxHlt⟩
  have h0MinRowH : 0 ≤ minRowH := by omega
  have hMinRowHlt : minRowH < lctI32Limit := by omega
  intro effPaneW effPaneH effNavBarW effNavBarH wantNavW wantNavH
    navC navW navH rowC rowW rowH cardW cardH cap
    controlRowRect navContainerRect contentPaneRect navBarRect
  have hEffPaneW0 : 0 ≤ effPaneW := by dsimp only [effPaneW]; split <;> omega
  have hEffPaneH0 : 0 ≤ effPaneH := by dsimp only [effPaneH]; split <;> omega
  have hEffNavBarW0 : 0 ≤ effNavBarW := by dsimp only [effNavBarW]; split <;> omega
  have hEffNavBarH0 : 0 ≤ effNavBarH := by dsimp only [effNavBarH]; split <;> omega
  have hEffFitsW : effPaneW ≤ c.maxW ∧ effNavBarW ≤ c.maxW := by
    dsimp only [effPaneW, effNavBarW]
    cases isExpanded
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]; exact hExpandedFitsW rfl
  have hEffFitsH : effPaneH + effNavBarH ≤ c.maxH - minRowH := by
    dsimp only [effPaneH, effNavBarH]
    cases isExpanded
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]; exact hExpandedFitsH rfl
  have hNavC_fields :
      navC.minW = c.minW ∧ navC.maxW = c.maxW ∧
      navC.minH = 0 ∧ navC.maxH = c.maxH - minRowH := by
    unfold navC LctConstraints.offset
    dsimp only
    omega
  have hNavW_bounds : c.minW ≤ navW ∧ navW ≤ c.maxW ∧ effPaneW ≤ navW ∧ effNavBarW ≤ navW := by
    have h1 : navW = max navC.minW (min navC.maxW wantNavW) := rfl
    rcases hNavC_fields with ⟨h1', h2', _, _⟩
    rw [h1', h2'] at h1
    dsimp only [wantNavW] at h1
    omega
  have hNavH_bounds : 0 ≤ navH ∧ navH = effPaneH + effNavBarH ∧ navH ≤ c.maxH - minRowH := by
    have h1 : navH = max navC.minH (min navC.maxH wantNavH) := rfl
    rcases hNavC_fields with ⟨_, _, h3', h4'⟩
    rw [h3', h4'] at h1
    dsimp only [wantNavH] at h1
    omega
  have hRowW_bounds : navW ≤ rowW ∧ rowW ≤ c.maxW := by
    have h1 : rowW = max rowC.minW (min rowC.maxW wantRowW) := rfl
    unfold rowC LctConstraints.copyMinWidth at h1
    dsimp only at h1
    omega
  have hRowH_bounds : c.minH ≤ rowH ∧ rowH ≤ minRowH ∧ rowH ≤ c.maxH := by
    have h1 : rowH = max rowC.minH (min rowC.maxH wantRowH) := rfl
    unfold rowC LctConstraints.copyMinWidth at h1
    dsimp only at h1
    omega
  have h0NavW : 0 ≤ navW := by omega
  have h0NavH : 0 ≤ navH := by omega
  have h0RowW : 0 ≤ rowW := by omega
  have h0RowH : 0 ≤ rowH := by omega
  have hNavWlt : navW < lctI32Limit := by omega
  have hRowWlt : rowW < lctI32Limit := by omega
  have hCardHlt : rowH + navH < lctI32Limit := by omega
  have hNegMinRowH : lctU32ToInt (-lctIntToU32 minRowH) = -minRowH :=
    lct_neg_toInt minRowH h0MinRowH hMinRowHlt
  have hNavWU32 : lctU32ToInt (lctIntToU32 navW) = navW :=
    lct_u32ToInt_ofInt navW h0NavW hNavWlt
  have hCardW_u32 : lctSignedMax32 (lctIntToU32 rowW) (lctIntToU32 navW) = lctIntToU32 cardW :=
    lct_signedMax32_eq_intToU32 rowW navW h0RowW h0NavW hRowWlt hNavWlt
  have hCardH_u32 : lctIntToU32 rowH + lctIntToU32 navH = lctIntToU32 cardH := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toInt_eq
    have h1 := lct_add_toInt rowH navH h0RowH h0NavH hCardHlt
    have h2 := lct_u32ToInt_ofInt cardH (by omega) (by omega)
    unfold lctU32ToInt at h1 h2
    rw [h1, h2]
  have hMeasure :
      ∃ measureEndSt,
        Jvm.runJvmRes lctBaseHooks 80
          CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_prog
          (lctActionCardMeasureInit c minRowH wantRowW wantRowH wantNavW wantNavH dir) =
          some (.ext (.measureResult (lctIntToU32 cardW) (lctIntToU32 cardH)
            (.actionCard { rowW := lctIntToU32 rowW, rowH := lctIntToU32 rowH,
                           navW := lctIntToU32 navW, navH := lctIntToU32 navH,
                           totalW := lctIntToU32 cardW })), measureEndSt) ∧
        measureEndSt.heap.measuredActionCardConstraints.reverse =
          [ (.navContainer, navC), (.actionControlRow, rowC) ] := by
    let rawNavC := c.offset 0 (lctU32ToInt (-lctIntToU32 minRowH))
    let rawNavW := rawNavC.constrainW wantNavW
    let rawNavH := rawNavC.constrainH wantNavH
    let rawRowC : LctConstraints :=
      { minW := lctU32ToInt (lctIntToU32 rawNavW), maxW := c.maxW, minH := c.minH, maxH := c.maxH }
    let rawRowW := rawRowC.constrainW wantRowW
    let rawRowH := rawRowC.constrainH wantRowH
    let rawCardW := lctSignedMax32 (lctIntToU32 rawRowW) (lctIntToU32 rawNavW)
    let rawCardH := lctIntToU32 rawRowH + lctIntToU32 rawNavH
    let rawCap : LctActionCardCapture :=
      { rowW := lctIntToU32 rawRowW, rowH := lctIntToU32 rawRowH,
        navW := lctIntToU32 rawNavW, navH := lctIntToU32 rawNavH,
        totalW := rawCardW }
    have hRaw :
        ∃ measureEndSt,
          Jvm.runJvmRes lctBaseHooks 80
            CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_prog
            (lctActionCardMeasureInit c minRowH wantRowW wantRowH wantNavW wantNavH dir) =
            some (.ext (.measureResult rawCardW rawCardH (.actionCard rawCap)), measureEndSt) ∧
          measureEndSt.heap.measuredActionCardConstraints.reverse =
            [ (.navContainer, rawNavC), (.actionControlRow, rawRowC) ] :=
      Jvm.runJvmRes_exists_of_proj lctBaseHooks 80 _ _ _
        (fun s => s.heap.measuredActionCardConstraints.reverse)
        [ (.navContainer, rawNavC), (.actionControlRow, rawRowC) ] rfl (by jvm_rfl)
    have hNavCEq : rawNavC = navC := by dsimp only [rawNavC, navC]; rw [hNegMinRowH]
    have hRowCEq : rawRowC = rowC := by
      dsimp only [rawRowC, rawNavW, rowC, LctConstraints.copyMinWidth]
      rw [hNavCEq, hNavWU32]
    have hRetEq :
        LctExt.measureResult rawCardW rawCardH (.actionCard rawCap) =
        LctExt.measureResult (lctIntToU32 cardW) (lctIntToU32 cardH)
          (.actionCard { rowW := lctIntToU32 rowW, rowH := lctIntToU32 rowH,
                         navW := lctIntToU32 navW, navH := lctIntToU32 navH,
                         totalW := lctIntToU32 cardW }) := by
      dsimp only [rawCardW, rawCardH, rawCap, rawRowW, rawRowH, rawNavW, rawNavH]
      rw [hNavCEq, hRowCEq]
      change LctExt.measureResult (lctSignedMax32 (lctIntToU32 rowW) (lctIntToU32 navW))
        (lctIntToU32 rowH + lctIntToU32 navH)
        (.actionCard { rowW := lctIntToU32 rowW, rowH := lctIntToU32 rowH,
                       navW := lctIntToU32 navW, navH := lctIntToU32 navH,
                       totalW := lctSignedMax32 (lctIntToU32 rowW) (lctIntToU32 navW) }) = _
      rw [hCardW_u32, hCardH_u32]
    rcases hRaw with ⟨mSt, hm1, hm2⟩
    rw [hRetEq] at hm1
    rw [hNavCEq, hRowCEq] at hm2
    exact ⟨mSt, hm1, hm2⟩
  have h0U : lctU32ToInt 0 = 0 := by decide
  have hRWU : lctU32ToInt (lctIntToU32 rowW) = rowW := lct_u32ToInt_ofInt rowW h0RowW hRowWlt
  have hRHU : lctU32ToInt (lctIntToU32 rowH) = rowH := lct_u32ToInt_ofInt rowH h0RowH (by omega)
  have hNWU : lctU32ToInt (lctIntToU32 navW) = navW := lct_u32ToInt_ofInt navW h0NavW hNavWlt
  have hNHU : lctU32ToInt (lctIntToU32 navH) = navH := lct_u32ToInt_ofInt navH h0NavH (by omega)
  have hNavX :
      lctU32ToInt (UInt32.ofBitVec ((lctIntToU32 cardW - lctIntToU32 navW).toBitVec.sdiv (2 : UInt32).toBitVec)) =
      (cardW - navW) / 2 :=
    lct_signedSdiv2_sub_toInt cardW navW (by omega) h0NavW (by omega) (by omega)
  have hPlace :
      ∃ placeEndSt,
        Jvm.runJvmRes lctBaseHooks 40
          CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_3p2s80s_lambda_0_prog
          (lctActionCardPlaceInit cap cardW dir) =
          some (.ext .unitObj, placeEndSt) ∧
        placeEndSt.heap.actionCardPlaced.reverse =
          [ (.actionControlRow, lctPlaceRelativeRect dir cardW 0 0 rowW rowH),
            (.navContainer, lctPlaceRelativeRect dir cardW ((cardW - navW) / 2) rowH navW navH) ] := by
    let rawRow : LctActionCardSlot × Rect2D :=
      (.actionControlRow, lctPlaceRelativeRect dir cardW (lctU32ToInt 0) (lctU32ToInt 0)
        (lctU32ToInt (lctIntToU32 rowW)) (lctU32ToInt (lctIntToU32 rowH)))
    let rawNav : LctActionCardSlot × Rect2D :=
      (.navContainer, lctPlaceRelativeRect dir cardW
        (lctU32ToInt (UInt32.ofBitVec ((lctIntToU32 cardW - lctIntToU32 navW).toBitVec.sdiv (2 : UInt32).toBitVec)))
        (lctU32ToInt (lctIntToU32 rowH))
        (lctU32ToInt (lctIntToU32 navW)) (lctU32ToInt (lctIntToU32 navH)))
    have hRawEq : [rawRow, rawNav] =
        [ (.actionControlRow, lctPlaceRelativeRect dir cardW 0 0 rowW rowH),
          (.navContainer, lctPlaceRelativeRect dir cardW ((cardW - navW) / 2) rowH navW navH) ] := by
      simp only [rawRow, rawNav, h0U, hRWU, hRHU, hNWU, hNHU, hNavX]
    rw [← hRawEq]
    exact Jvm.runJvmRes_exists_of_proj lctBaseHooks 40
      CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_3p2s80s_lambda_0_prog
      (lctActionCardPlaceInit cap cardW dir) (.ext .unitObj)
      (fun s => s.heap.actionCardPlaced.reverse) [rawRow, rawNav] rfl (by jvm_rfl)
  rcases hMeasure with ⟨mSt, hm1, hm2⟩
  rcases hPlace with ⟨pSt, hp1, hp2⟩
  refine ⟨mSt, pSt, hm1, hm2, hp1, hp2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · exact withinBounds_placeRelative dir cardW cardH 0 0 rowW rowH
      (Int.le_refl 0) (Int.le_refl 0) h0RowW h0RowH (by omega) (by omega)
  · exact withinBounds_placeRelative dir cardW cardH ((cardW - navW) / 2) rowH navW navH
      (by omega) h0RowH h0NavW h0NavH (by omega) (by omega)
  · cases dir <;> unfold contentPaneRect navContainerRect lctCenteredChildRect lctPlaceRelativeRect
      withinBounds Rect2D.ofOriginSize <;> dsimp only <;> omega
  · cases dir <;> unfold navBarRect navContainerRect lctCenteredChildRect lctPlaceRelativeRect
      withinBounds Rect2D.ofOriginSize <;> dsimp only <;> omega
  · cases dir <;> unfold controlRowRect contentPaneRect navContainerRect disjoint
      lctCenteredChildRect lctPlaceRelativeRect Rect2D.ofOriginSize <;>
      dsimp only <;> right <;> right <;> left <;> omega
  · cases dir <;> unfold controlRowRect navBarRect navContainerRect disjoint
      lctCenteredChildRect lctPlaceRelativeRect Rect2D.ofOriginSize <;>
      dsimp only <;> right <;> right <;> left <;> omega
  · cases dir <;> unfold contentPaneRect navBarRect navContainerRect disjoint
      lctCenteredChildRect lctPlaceRelativeRect Rect2D.ofOriginSize <;>
      dsimp only <;> right <;> right <;> left <;> omega

/-! ## Section 6: Theorem 3 — Full-Screen `ListDetailPaneScaffold` Containment & Two-Pane Non-Overlap -/

/-- Exact JVM visibility computation of `ComposeLifeUiNavigation$FullscreenSettingsList` and
    `ComposeLifeUiNavigation$FullscreenSettingsDetail` over their real lifted bytecode (using
    `ComposeLife.ExternalDeps.Contract.stepVerifiedComposeUnitStatic` for `Dp.constructor-impl`). -/
theorem fullscreenSettings_visibility_bytecode_equiv
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 isDetailPresent : Bool)
    (windowSizePacked : UInt64) :
    let w : WindowMetrics :=
      { widthAtLeastMedium := widthAtLeastMedium
        heightAtLeastMedium := heightAtLeastMedium
        widthAtLeast1200 := widthAtLeast1200 }
    let hp : LctHeap :=
      { dpCompare := fun _ _ => if widthAtLeast1200 then 0 else UInt32.ofNat (2 ^ 32 - 1) }
    let jh0 : Jvm.JvmHeap LctExt :=
      { objects := #[.instance lctClsUiNavList [], .instance lctClsUiNavDetail []] }
    ∃ stList stListVis stListDetVis stDetail stDetListVis stDetDetVis,
      Jvm.runJvmRes lctBaseHooks 90 ComposeLifeUiNavigation_FullscreenSettingsList_init_prog
        (lctInit [(0, .heapRef 0), (1, .ext .navSettingsListObj),
                  (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
                  (3, .i64 windowSizePacked),
                  (5, .i32 (if isDetailPresent then 1 else 0))] hp jh0) =
        some (.unit, stList) ∧
      Jvm.runJvmRes lctBaseHooks 15 ComposeLifeUiNavigation_FullscreenSettingsList_isListVisible_prog
        (lctInit [(0, .heapRef 0)] stList.heap stList.jvmHeap) =
        some (.i32 (if settingsIsListVisible w isDetailPresent then 1 else 0), stListVis) ∧
      Jvm.runJvmRes lctBaseHooks 15 ComposeLifeUiNavigation_FullscreenSettingsList_isDetailVisible_prog
        (lctInit [(0, .heapRef 0)] stList.heap stList.jvmHeap) =
        some (.i32 (if settingsIsDetailVisible w isDetailPresent then 1 else 0), stListDetVis) ∧
      Jvm.runJvmRes lctBaseHooks 60 ComposeLifeUiNavigation_FullscreenSettingsDetail_init_prog
        (lctInit [(0, .heapRef 1), (1, .ext .navSettingsDetailObj),
                  (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
                  (3, .i64 windowSizePacked), (5, .heapRef 0)] stList.heap stList.jvmHeap) =
        some (.unit, stDetail) ∧
      Jvm.runJvmRes lctBaseHooks 20 ComposeLifeUiNavigation_FullscreenSettingsDetail_isListVisible_prog
        (lctInit [(0, .heapRef 1)] stDetail.heap stDetail.jvmHeap) =
        some (.i32 (if settingsIsListVisible w isDetailPresent then 1 else 0), stDetListVis) ∧
      Jvm.runJvmRes lctBaseHooks 20 ComposeLifeUiNavigation_FullscreenSettingsDetail_isDetailVisible_prog
        (lctInit [(0, .heapRef 1)] stDetail.heap stDetail.jvmHeap) =
        some (.i32 (if settingsIsDetailVisible w isDetailPresent then 1 else 0), stDetDetVis) := by
  intro w hp jh0
  let listVisVal : LctVal := .i32 (if settingsIsListVisible w isDetailPresent then 1 else 0)
  let detVisVal : LctVal := .i32 (if settingsIsDetailVisible w isDetailPresent then 1 else 0)
  let dialogVal : LctVal := .i32 (if settingsIsDialog w then 1 else 0)
  let listObj : Jvm.HeapObj LctExt :=
    .instance lctClsUiNavList
      [("isDialog", dialogVal),
       ("isListVisible", listVisVal),
       ("isDetailVisible", detVisVal),
       ("windowSizeClass", .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
       ("nav", .ext .navSettingsListObj)]
  let detailObj : Jvm.HeapObj LctExt :=
    .instance lctClsUiNavDetail
      [("isDialog", dialogVal),
       ("nav", .ext .navSettingsDetailObj),
       ("$$delegate_0", .heapRef 0)]
  let jhList : Jvm.JvmHeap LctExt := { objects := #[listObj, .instance lctClsUiNavDetail []] }
  let jhDetail : Jvm.JvmHeap LctExt := { objects := #[listObj, detailObj] }
  have h1 :
      ∃ stList,
        Jvm.runJvmRes lctBaseHooks 90 ComposeLifeUiNavigation_FullscreenSettingsList_init_prog
          (lctInit [(0, .heapRef 0), (1, .ext .navSettingsListObj),
                    (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
                    (3, .i64 windowSizePacked),
                    (5, .i32 (if isDetailPresent then 1 else 0))] hp jh0) =
          some (.unit, stList) ∧
        stList.heap = hp ∧ stList.jvmHeap = jhList := by
    cases widthAtLeastMedium <;> cases heightAtLeastMedium <;> cases widthAtLeast1200 <;>
      cases isDetailPresent <;> jvm_prove
  rcases h1 with ⟨stList, hListInit, hListHp, hListJh⟩
  have h2 :
      ∃ stListVis,
        Jvm.runJvmRes lctBaseHooks 15 ComposeLifeUiNavigation_FullscreenSettingsList_isListVisible_prog
          (lctInit [(0, .heapRef 0)] hp jhList) =
          some (.i32 (if settingsIsListVisible w isDetailPresent then 1 else 0), stListVis) := by
    cases widthAtLeastMedium <;> cases heightAtLeastMedium <;> cases widthAtLeast1200 <;>
      cases isDetailPresent <;> jvm_prove
  have h3 :
      ∃ stListDetVis,
        Jvm.runJvmRes lctBaseHooks 15 ComposeLifeUiNavigation_FullscreenSettingsList_isDetailVisible_prog
          (lctInit [(0, .heapRef 0)] hp jhList) =
          some (.i32 (if settingsIsDetailVisible w isDetailPresent then 1 else 0), stListDetVis) := by
    cases widthAtLeastMedium <;> cases heightAtLeastMedium <;> cases widthAtLeast1200 <;>
      cases isDetailPresent <;> jvm_prove
  have h4 :
      ∃ stDetail,
        Jvm.runJvmRes lctBaseHooks 60 ComposeLifeUiNavigation_FullscreenSettingsDetail_init_prog
          (lctInit [(0, .heapRef 1), (1, .ext .navSettingsDetailObj),
                    (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
                    (3, .i64 windowSizePacked), (5, .heapRef 0)] hp jhList) =
          some (.unit, stDetail) ∧
        stDetail.heap = hp ∧ stDetail.jvmHeap = jhDetail := by
    cases widthAtLeastMedium <;> cases heightAtLeastMedium <;> cases widthAtLeast1200 <;>
      cases isDetailPresent <;> jvm_prove
  rcases h2 with ⟨stListVis, hLV⟩
  rcases h3 with ⟨stListDetVis, hDV⟩
  rcases h4 with ⟨stDetail, hDetInit, hDetHp, hDetJh⟩
  have h5 :
      ∃ stDetListVis,
        Jvm.runJvmRes lctBaseHooks 20 ComposeLifeUiNavigation_FullscreenSettingsDetail_isListVisible_prog
          (lctInit [(0, .heapRef 1)] hp jhDetail) =
          some (.i32 (if settingsIsListVisible w isDetailPresent then 1 else 0), stDetListVis) := by
    cases widthAtLeastMedium <;> cases heightAtLeastMedium <;> cases widthAtLeast1200 <;>
      cases isDetailPresent <;> jvm_prove
  have h6 :
      ∃ stDetDetVis,
        Jvm.runJvmRes lctBaseHooks 20 ComposeLifeUiNavigation_FullscreenSettingsDetail_isDetailVisible_prog
          (lctInit [(0, .heapRef 1)] hp jhDetail) =
          some (.i32 (if settingsIsDetailVisible w isDetailPresent then 1 else 0), stDetDetVis) := by
    cases widthAtLeastMedium <;> cases heightAtLeastMedium <;> cases widthAtLeast1200 <;>
      cases isDetailPresent <;> jvm_prove
  rcases h5 with ⟨stDetListVis, hDLV⟩
  rcases h6 with ⟨stDetDetVis, hDDV⟩
  refine ⟨stList, stListVis, stListDetVis, stDetail, stDetListVis, stDetDetVis, hListInit, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hListHp, hListJh]; exact hLV
  · rw [hListHp, hListJh]; exact hDV
  · rw [hListHp, hListJh]; exact hDetInit
  · rw [hDetHp, hDetJh]; exact hDLV
  · rw [hDetHp, hDetJh]; exact hDDV

/-- Exact placed `(listRect, detailRect)` produced by `ListDetailPaneScaffold`'s two-pane
    `placeRelative(0, 0)` and `placeRelative(listPaneW, 0)` layout in `[0, W] × [0, H]` under
    `dir : LayoutDirectionModel`. -/
def lctListDetailTwoPaneRects (dir : LayoutDirectionModel) (W H listPaneW : Int) : Rect2D × Rect2D :=
  (lctPlaceRelativeRect dir W 0 0 listPaneW H,
   lctPlaceRelativeRect dir W listPaneW 0 (W - listPaneW) H)

/-- Exact placed single-pane rectangle in `[0, W] × [0, H]` for compact `WindowSizeClass`. -/
def lctSinglePaneRect (W H : Int) : Rect2D :=
  Rect2D.ofOriginSize 0 0 W H

/-- **Theorem 3 (`listDetailPaneScaffold_fullScreen_containment_and_twoPane_nonOverlap`)**:
    Combines:
    - Real lifted `ComposeLifeUiNavigation$FullscreenSettingsList.<init>` &
      `FullscreenSettingsDetail.<init>` visibility computation (via
      `ComposeLife.ExternalDeps.Contract.stepVerifiedComposeUnitStatic`),
    - Real lifted `ComposeLifeAppKt$ComposeLifeAppUiWithLoadedPreferences$lambda$1$0`
      (wiring `DialogSceneStrategy(ListDetailSceneStrategy then SinglePaneSceneStrategy)` into
      `rememberSceneState` and `MaterialPredictiveNavDisplay`),
    - `ComposeLife.UiMobile.Contract.ListDetailSceneStrategyCalleeContract`, and
    - `ComposeLife.ExternalDeps.Model.LayoutDirectionModel` (`ltr` / `rtl`):
    Across ALL `WindowSizeClass`es (compact single-pane `widthAtLeastMedium = false` vs
    medium/expanded two-pane `widthAtLeastMedium = true`) and BOTH `LayoutDirectionModel`s:
    1. In compact mode (`widthAtLeastMedium = false`), `ListDetailSceneStrategy` falls back to
       `SinglePaneSceneStrategy` (`none`) and the active pane occupies `[0, W] × [0, H]`
       (`withinBounds W H`).
    2. In medium/expanded mode (`widthAtLeastMedium = true`), `ListDetailSceneStrategy` produces a
       `ListDetailPaneScene` via `ListDetailSceneStrategyCalleeContract`, both `listRect` and
       `detailRect` lie strictly `withinBounds W H`, they are strictly `disjoint`, and
       - in `.ltr`: `listRect.right ≤ detailRect.left`,
       - in `.rtl`: `detailRect.right ≤ listRect.left`! -/
theorem listDetailPaneScaffold_fullScreen_containment_and_twoPane_nonOverlap
    {Ext : Type}
    (readListDetailScene : Jvm.JvmHeap Ext → Nat →
      Option (ListDetailPaneSceneModel × List NavEntryModel))
    (invokeListDetailCalc : List NavEntryModel → String →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext))
    (hListDetailContract : ListDetailSceneStrategyCalleeContract readListDetailScene invokeListDetailCalc)
    (W H listPaneW : Int)
    (h0W : 0 ≤ W) (h0H : 0 ≤ H) (h0LP : 0 ≤ listPaneW) (hLP : listPaneW ≤ W)
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 isDetailPresent : Bool)
    (windowSizePacked : UInt64)
    (dir : LayoutDirectionModel)
    (prefs : LoadedPreferencesModel) (canBack clip : Bool) (trans : CaeTransitionState) :
    let w : WindowMetrics :=
      { widthAtLeastMedium := widthAtLeastMedium
        heightAtLeastMedium := heightAtLeastMedium
        widthAtLeast1200 := widthAtLeast1200 }
    let listVis := settingsIsListVisible w isDetailPresent
    let detailVis := settingsIsDetailVisible w isDetailPresent
    let listEntry : NavEntryModel :=
      { contentKey := "SettingsList", listVisible := some listVis, detailVisible := some detailVis }
    let detailEntry : NavEntryModel :=
      { contentKey := "SettingsDetail", listVisible := some listVis, detailVisible := some detailVis }
    let entries : List NavEntryModel := [listEntry, detailEntry]
    let (listRect, detailRect) := lctListDetailTwoPaneRects dir W H listPaneW
    let singleRect := lctSinglePaneRect W H
    let curScene : CaeScene := { clsTag := "ListDetailScene", keyTag := "Settings" }
    let prevScene : CaeScene := { clsTag := "SinglePaneScene", keyTag := "CellUniverse" }
    let curInfo : CaeNavEventInfo := { sceneCls := "ListDetailScene", sceneKey := "Settings" }
    let prevInfo : CaeNavEventInfo := { sceneCls := "SinglePaneScene", sceneKey := "CellUniverse" }
    let hpNav : CaeHeap := { defaultScene := curScene, defaultPreviousScenes := [prevScene] }
    let p := setEnableWindowShapeClipping prefs clip
    let hpVis : LctHeap :=
      { dpCompare := fun _ _ => if widthAtLeast1200 then 0 else UInt32.ofNat (2 ^ 32 - 1) }
    let jhVis : Jvm.JvmHeap LctExt :=
      { objects := #[.instance lctClsUiNavList [], .instance lctClsUiNavDetail []] }
    (∃ stList stListVis stListDetVis stDetail stDetListVis stDetDetVis,
      Jvm.runJvmRes lctBaseHooks 90 ComposeLifeUiNavigation_FullscreenSettingsList_init_prog
        (lctInit [(0, .heapRef 0), (1, .ext .navSettingsListObj),
                  (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
                  (3, .i64 windowSizePacked),
                  (5, .i32 (if isDetailPresent then 1 else 0))] hpVis jhVis) =
        some (.unit, stList) ∧
      Jvm.runJvmRes lctBaseHooks 15 ComposeLifeUiNavigation_FullscreenSettingsList_isListVisible_prog
        (lctInit [(0, .heapRef 0)] stList.heap stList.jvmHeap) =
        some (.i32 (if listVis then 1 else 0), stListVis) ∧
      Jvm.runJvmRes lctBaseHooks 15 ComposeLifeUiNavigation_FullscreenSettingsList_isDetailVisible_prog
        (lctInit [(0, .heapRef 0)] stList.heap stList.jvmHeap) =
        some (.i32 (if detailVis then 1 else 0), stListDetVis) ∧
      Jvm.runJvmRes lctBaseHooks 60 ComposeLifeUiNavigation_FullscreenSettingsDetail_init_prog
        (lctInit [(0, .heapRef 1), (1, .ext .navSettingsDetailObj),
                  (2, .ext (.windowSizeClass widthAtLeastMedium heightAtLeastMedium)),
                  (3, .i64 windowSizePacked), (5, .heapRef 0)] stList.heap stList.jvmHeap) =
        some (.unit, stDetail) ∧
      Jvm.runJvmRes lctBaseHooks 20 ComposeLifeUiNavigation_FullscreenSettingsDetail_isListVisible_prog
        (lctInit [(0, .heapRef 1)] stDetail.heap stDetail.jvmHeap) =
        some (.i32 (if listVis then 1 else 0), stDetListVis) ∧
      Jvm.runJvmRes lctBaseHooks 20 ComposeLifeUiNavigation_FullscreenSettingsDetail_isDetailVisible_prog
        (lctInit [(0, .heapRef 1)] stDetail.heap stDetail.jvmHeap) =
        some (.i32 (if detailVis then 1 else 0), stDetDetVis)) ∧
    (∃ appEndSt,
      Jvm.runJvmRes caeHooks 360 ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_lambda_1_0_prog
        (caeInit [(0, .ext (.appLoaded 7 canBack)), (1, .ext (.navEventInfo curInfo)),
                  (2, .ext (.navEventDispatcher 1 [curInfo] 0 trans)), (3, .ext (.prefsHolder p)),
                  (4, .ext (.detailPane 2)), (5, .ext (.cellUniversePane 1)),
                  (6, .ext (.windowSizeClass 3)), (7, .ext .composer), (8, .i32 0)] {} hpNav) =
        some (.ext .unitObj, appEndSt) ∧
      appEndSt.heap.uiEvents =
        [.rememberSceneState (.dialog (.chain .listDetail .singlePane)),
         .navigationBackHandler curInfo [prevInfo] canBack,
         .materialPredictiveNavDisplay trans clip]) ∧
    (widthAtLeastMedium = false →
      (∃ jh', invokeListDetailCalc entries "onBack" = some (.null, jh')) ∧
      withinBounds W H singleRect) ∧
    (widthAtLeastMedium = true →
      (∃ expected addr jh',
        listDetailSceneStrategyCalculate entries "onBack" = some expected ∧
        invokeListDetailCalc entries "onBack" = some (.heapRef addr, jh') ∧
        readListDetailScene jh' addr = some (expected, [listEntry, detailEntry])) ∧
      withinBounds W H listRect ∧
      withinBounds W H detailRect ∧
      disjoint listRect detailRect ∧
      (dir = .ltr → listRect.right ≤ detailRect.left) ∧
      (dir = .rtl → detailRect.right ≤ listRect.left)) := by
  dsimp only
  have hVis := fullscreenSettings_visibility_bytecode_equiv
    widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 isDetailPresent windowSizePacked
  have hApp := cae_loadedUi_navDisplay_matching_info_equiv prefs canBack clip trans
  refine ⟨hVis, hApp, ?_, ?_⟩
  · intro hCompact
    subst hCompact
    have hContract := hListDetailContract
      [{ contentKey := "SettingsList",
         listVisible := some (settingsIsListVisible { widthAtLeastMedium := false, heightAtLeastMedium, widthAtLeast1200 } isDetailPresent),
         detailVisible := some (settingsIsDetailVisible { widthAtLeastMedium := false, heightAtLeastMedium, widthAtLeast1200 } isDetailPresent) },
       { contentKey := "SettingsDetail",
         listVisible := some (settingsIsListVisible { widthAtLeastMedium := false, heightAtLeastMedium, widthAtLeast1200 } isDetailPresent),
         detailVisible := some (settingsIsDetailVisible { widthAtLeastMedium := false, heightAtLeastMedium, widthAtLeast1200 } isDetailPresent) }]
      "onBack" (by simp)
    have hNone :
        listDetailSceneStrategyCalculate
          [{ contentKey := "SettingsList",
             listVisible := some (settingsIsListVisible { widthAtLeastMedium := false, heightAtLeastMedium, widthAtLeast1200 } isDetailPresent),
             detailVisible := some (settingsIsDetailVisible { widthAtLeastMedium := false, heightAtLeastMedium, widthAtLeast1200 } isDetailPresent) },
           { contentKey := "SettingsDetail",
             listVisible := some (settingsIsListVisible { widthAtLeastMedium := false, heightAtLeastMedium, widthAtLeast1200 } isDetailPresent),
             detailVisible := some (settingsIsDetailVisible { widthAtLeastMedium := false, heightAtLeastMedium, widthAtLeast1200 } isDetailPresent) }]
          "onBack" = none := by
      cases isDetailPresent <;> rfl
    rw [hNone] at hContract
    refine ⟨hContract, ?_⟩
    unfold lctSinglePaneRect withinBounds Rect2D.ofOriginSize
    dsimp only
    omega
  · intro hWide
    subst hWide
    have hContract := hListDetailContract
      [{ contentKey := "SettingsList",
         listVisible := some (settingsIsListVisible { widthAtLeastMedium := true, heightAtLeastMedium, widthAtLeast1200 } isDetailPresent),
         detailVisible := some (settingsIsDetailVisible { widthAtLeastMedium := true, heightAtLeastMedium, widthAtLeast1200 } isDetailPresent) },
       { contentKey := "SettingsDetail",
         listVisible := some (settingsIsListVisible { widthAtLeastMedium := true, heightAtLeastMedium, widthAtLeast1200 } isDetailPresent),
         detailVisible := some (settingsIsDetailVisible { widthAtLeastMedium := true, heightAtLeastMedium, widthAtLeast1200 } isDetailPresent) }]
      "onBack" (by simp)
    have hVisL :
        settingsIsListVisible { widthAtLeastMedium := true, heightAtLeastMedium, widthAtLeast1200 } isDetailPresent = true := by
      cases isDetailPresent <;> rfl
    have hVisD :
        settingsIsDetailVisible { widthAtLeastMedium := true, heightAtLeastMedium, widthAtLeast1200 } isDetailPresent = true := by
      cases isDetailPresent <;> rfl
    let le : NavEntryModel :=
      { contentKey := "SettingsList", listVisible := some true, detailVisible := some true }
    let de : NavEntryModel :=
      { contentKey := "SettingsDetail", listVisible := some true, detailVisible := some true }
    let expected : ListDetailPaneSceneModel :=
      { key := "SettingsList", listEntry := le, detailEntry := de, previousEntries := [], onBackButtonPressed := "onBack" }
    have hSome : listDetailSceneStrategyCalculate [le, de] "onBack" = some expected := rfl
    simp only [hVisL, hVisD] at hContract ⊢
    rw [hSome] at hContract
    rcases hContract with ⟨addr, jh', hInv, hRead⟩
    refine ⟨⟨expected, addr, jh', hSome, hInv, hRead⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact withinBounds_placeRelative dir W H 0 0 listPaneW H
        (Int.le_refl 0) (Int.le_refl 0) h0LP h0H (by omega) (by omega)
    · exact withinBounds_placeRelative dir W H listPaneW 0 (W - listPaneW) H
        h0LP (Int.le_refl 0) (by omega) h0H (by omega) (by omega)
    · cases dir
      · unfold lctListDetailTwoPaneRects lctPlaceRelativeRect disjoint Rect2D.ofOriginSize
        dsimp only; left; omega
      · unfold lctListDetailTwoPaneRects lctPlaceRelativeRect disjoint Rect2D.ofOriginSize
        dsimp only; right; left; omega
    · intro hLtr; subst hLtr
      unfold lctListDetailTwoPaneRects lctPlaceRelativeRect Rect2D.ofOriginSize
      dsimp only; omega
    · intro hRtl; subst hRtl
      unfold lctListDetailTwoPaneRects lctPlaceRelativeRect Rect2D.ofOriginSize
      dsimp only; omega

/-! ## Section 7: Master Window-Size-Universal Layout Containment Theorem -/

/-- **Master Theorem (`app_windowSizeUniversal_layout_containment_and_nonOverlap`)**:
    For **arbitrary** valid viewport dimensions `(W, H)` (`0 ≤ W < 2^31`, `0 ≤ H < 2^31`),
    arbitrary `LayoutDirectionModel` (`dir ∈ {.ltr, .rtl}`), arbitrary `WindowSizeClass`
    (`widthAtLeastMedium`, `heightAtLeastMedium`, `widthAtLeast1200`), arbitrary overlay top-card
    state (`isActionCardTop`), arbitrary action-card expansion state (`isExpanded`), and all 3
    inline action-card tabs (`tab ∈ {.speed, .edit, .settings}`), directly over the real lifted JVM
    bytecode of `:ui-app` combined with `ComposeLife.UiMobile.Contract` and
    `ComposeLife.ExternalDeps.Contract`:
    1. **`InteractiveCellUniverseOverlay`**: container size matches `(W, H)` within constraints,
       all overlay elements (cell universe, top/bottom spacers, info card, action card) lie
       strictly `withinBounds W H`, and `infoRect` & `actionRect` are strictly `disjoint`.
    2. **`CellUniverseActionCard`**: container size `(cardW, cardH)` lies within incoming
       `[cCard.minW, cCard.maxW] × [cCard.minH, cCard.maxH]`, and the control row, expanded
       content pane (`Speed` / `Edit` / `Settings`), and navigation bar all lie strictly
       `withinBounds cardW cardH` and are **pairwise disjoint**.
    3. **Full-Screen `ListDetailPaneScaffold` (`ComposeLifeAppUiWithLoadedPreferences`)**:
       in compact mode (`widthAtLeastMedium = false`), single-pane fallback stays `withinBounds W H`;
       in medium/expanded mode (`widthAtLeastMedium = true`), `ListDetailPaneScene` is produced and
       `listRect` & `detailRect` stay `withinBounds W H` and strictly `disjoint`
       (`listRect.right ≤ detailRect.left` in LTR, `detailRect.right ≤ listRect.left` in RTL). -/
theorem app_windowSizeUniversal_layout_containment_and_nonOverlap
    {Ext : Type}
    (readListDetailScene : Jvm.JvmHeap Ext → Nat →
      Option (ListDetailPaneSceneModel × List NavEntryModel))
    (invokeListDetailCalc : List NavEntryModel → String →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext))
    (hListDetailContract : ListDetailSceneStrategyCalleeContract readListDetailScene invokeListDetailCalc)
    (W H : Int) (h0W : 0 ≤ W) (hWlt : W < lctI32Limit) (h0H : 0 ≤ H) (hHlt : H < lctI32Limit)
    (dir : LayoutDirectionModel)
    (widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 isDetailPresent : Bool)
    (windowSizePacked : UInt64)
    (isActionCardTop isExpanded : Bool) (tab : InlineTab)
    -- Overlay element dimensions fitting in viewport `[0, W] × [0, H]`
    (topH botH infoW infoH actionW actionH : Int)
    (h0TH : 0 ≤ topH) (hTH : topH ≤ H) (h0BH : 0 ≤ botH) (hBH : botH ≤ H)
    (h0IW : 0 ≤ infoW) (hIW : infoW ≤ W) (h0IH : 0 ≤ infoH)
    (h0AW : 0 ≤ actionW) (hAW : actionW ≤ W) (h0AH : 0 ≤ actionH)
    (hSumTB : topH + botH < lctI32Limit)
    (hOverlayCardsFitVert : infoH + actionH ≤ H)
    -- Action card constraints & child dimensions
    (cCard : LctConstraints) (hcCardValid : cCard.Valid)
    (minRowH wantRowW wantRowH paneW paneH navBarW navBarH : Int)
    (hMinRowLo : cCard.minH ≤ minRowH) (hMinRowHi : minRowH ≤ cCard.maxH)
    (hWantRowH : wantRowH ≤ minRowH)
    (h0PaneW : 0 ≤ paneW) (h0PaneH : 0 ≤ paneH)
    (h0NavBarW : 0 ≤ navBarW) (h0NavBarH : 0 ≤ navBarH)
    (hExpandedFitsW : isExpanded = true → paneW ≤ cCard.maxW ∧ navBarW ≤ cCard.maxW)
    (hExpandedFitsH : isExpanded = true → paneH + navBarH ≤ cCard.maxH - minRowH)
    -- Two-pane split width inside `[0, W]`
    (listPaneW : Int) (h0LP : 0 ≤ listPaneW) (hLP : listPaneW ≤ W)
    -- Loaded preferences & navigation event state
    (prefs : LoadedPreferencesModel) (canBack clip : Bool) (trans : CaeTransitionState) :
    -- 1. InteractiveCellUniverseOverlay containment & non-overlap
    (let cScreen : LctConstraints := { minW := 0, maxW := W, minH := 0, maxH := H }
     let cap := lctOverlayCaptured W topH W botH infoW infoH actionW actionH widthAtLeastMedium heightAtLeastMedium
     let cellUniverseRect := Rect2D.ofOriginSize 0 0 W H
     let topSpacerRect := Rect2D.ofOriginSize 0 0 W topH
     let bottomSpacerRect := Rect2D.ofOriginSize 0 (H - botH) W botH
     let infoRect := Rect2D.ofOriginSize 0 0 infoW infoH
     let actionRect := Rect2D.ofOriginSize
       (if widthAtLeastMedium then W - actionW else (W - actionW) / 2) (H - actionH) actionW actionH
     ∃ mSt pSt,
       Jvm.runJvmRes lctBaseHooks 80
         InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_prog
         (lctOverlayMeasureInit cScreen W topH W botH infoW infoH actionW actionH
           widthAtLeastMedium heightAtLeastMedium isActionCardTop dir) =
         some (.ext (.measureResult (lctIntToU32 W) (lctIntToU32 H) (.overlay cap)), mSt) ∧
       Jvm.runJvmRes lctHooks1 260
         InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_3p2s80s_lambda_0_prog
         (lctOverlayPlaceInit cScreen cap isActionCardTop dir) =
         some (.ext .unitObj, pSt) ∧
       withinBounds W H cellUniverseRect ∧
       withinBounds W H topSpacerRect ∧
       withinBounds W H bottomSpacerRect ∧
       withinBounds W H infoRect ∧
       withinBounds W H actionRect ∧
       disjoint infoRect actionRect) ∧
    -- 2. CellUniverseActionCard containment & pairwise non-overlap
    (let effPaneW := if isExpanded then paneW else 0
     let effPaneH := if isExpanded then paneH else 0
     let effNavBarW := if isExpanded then navBarW else 0
     let effNavBarH := if isExpanded then navBarH else 0
     let wantNavW := max effPaneW effNavBarW
     let wantNavH := effPaneH + effNavBarH
     let navC := cCard.offset 0 (-minRowH)
     let navW := navC.constrainW wantNavW
     let navH := navC.constrainH wantNavH
     let rowC := cCard.copyMinWidth navW
     let rowW := rowC.constrainW wantRowW
     let rowH := rowC.constrainH wantRowH
     let cardW := max rowW navW
     let cardH := rowH + navH
     let cap : LctActionCardCapture :=
       { rowW := lctIntToU32 rowW, rowH := lctIntToU32 rowH,
         navW := lctIntToU32 navW, navH := lctIntToU32 navH,
         totalW := lctIntToU32 cardW }
     let controlRowRect := lctPlaceRelativeRect dir cardW 0 0 rowW rowH
     let navContainerRect := lctPlaceRelativeRect dir cardW ((cardW - navW) / 2) rowH navW navH
     let contentPaneRect := lctCenteredChildRect dir navContainerRect.left navW rowH effPaneW effPaneH
     let navBarRect := lctCenteredChildRect dir navContainerRect.left navW (rowH + effPaneH) effNavBarW effNavBarH
     ∃ mSt pSt,
       Jvm.runJvmRes lctBaseHooks 80
         CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_prog
         (lctActionCardMeasureInit cCard minRowH wantRowW wantRowH wantNavW wantNavH dir) =
         some (.ext (.measureResult (lctIntToU32 cardW) (lctIntToU32 cardH) (.actionCard cap)), mSt) ∧
       Jvm.runJvmRes lctBaseHooks 40
         CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_3p2s80s_lambda_0_prog
         (lctActionCardPlaceInit cap cardW dir) =
         some (.ext .unitObj, pSt) ∧
       (cCard.minW ≤ cardW ∧ cardW ≤ cCard.maxW ∧ cCard.minH ≤ cardH ∧ cardH ≤ cCard.maxH) ∧
       withinBounds cardW cardH controlRowRect ∧
       withinBounds cardW cardH navContainerRect ∧
       withinBounds cardW cardH contentPaneRect ∧
       withinBounds cardW cardH navBarRect ∧
       disjoint controlRowRect contentPaneRect ∧
       disjoint controlRowRect navBarRect ∧
       disjoint contentPaneRect navBarRect) ∧
    -- 3. Full-Screen ListDetailPaneScaffold containment & LTR/RTL two-pane non-overlap
    (let (listRect, detailRect) := lctListDetailTwoPaneRects dir W H listPaneW
     let singleRect := lctSinglePaneRect W H
     let w : WindowMetrics :=
       { widthAtLeastMedium := widthAtLeastMedium
         heightAtLeastMedium := heightAtLeastMedium
         widthAtLeast1200 := widthAtLeast1200 }
     let listVis := settingsIsListVisible w isDetailPresent
     let detailVis := settingsIsDetailVisible w isDetailPresent
     let listEntry : NavEntryModel :=
       { contentKey := "SettingsList", listVisible := some listVis, detailVisible := some detailVis }
     let detailEntry : NavEntryModel :=
       { contentKey := "SettingsDetail", listVisible := some listVis, detailVisible := some detailVis }
     let entries : List NavEntryModel := [listEntry, detailEntry]
     (widthAtLeastMedium = false →
       (∃ jh', invokeListDetailCalc entries "onBack" = some (.null, jh')) ∧
       withinBounds W H singleRect) ∧
     (widthAtLeastMedium = true →
       (∃ expected addr jh',
         listDetailSceneStrategyCalculate entries "onBack" = some expected ∧
         invokeListDetailCalc entries "onBack" = some (.heapRef addr, jh') ∧
         readListDetailScene jh' addr = some (expected, [listEntry, detailEntry])) ∧
       withinBounds W H listRect ∧
       withinBounds W H detailRect ∧
       disjoint listRect detailRect ∧
       (dir = .ltr → listRect.right ≤ detailRect.left) ∧
       (dir = .rtl → detailRect.right ≤ listRect.left))) := by
  have hScreenValid : LctConstraints.Valid { minW := 0, maxW := W, minH := 0, maxH := H } :=
    ⟨Int.le_refl 0, h0W, hWlt, Int.le_refl 0, h0H, hHlt⟩
  have h1 := overlay_universal_constraints_containment_and_nonOverlap
    { minW := 0, maxW := W, minH := 0, maxH := H } hScreenValid
    W H W topH W botH infoW infoH actionW actionH
    widthAtLeastMedium heightAtLeastMedium isActionCardTop dir
    h0W (Int.le_refl W) h0H (Int.le_refl H)
    h0W (Int.le_refl W) h0TH hTH h0W (Int.le_refl W) h0BH hBH
    h0IW hIW h0IH (by dsimp only; omega) h0AW hAW h0AH (by dsimp only; omega)
    (by omega) hSumTB (by dsimp only; omega)
  have h2 := actionCard_universal_constraints_containment_and_nonOverlap
    cCard hcCardValid isExpanded tab dir
    minRowH wantRowW wantRowH paneW paneH navBarW navBarH
    hMinRowLo hMinRowHi hWantRowH
    h0PaneW h0PaneH h0NavBarW h0NavBarH hExpandedFitsW hExpandedFitsH
  have h3 := listDetailPaneScaffold_fullScreen_containment_and_twoPane_nonOverlap
    readListDetailScene invokeListDetailCalc hListDetailContract
    W H listPaneW h0W h0H h0LP hLP
    widthAtLeastMedium heightAtLeastMedium widthAtLeast1200 isDetailPresent
    windowSizePacked dir prefs canBack clip trans
  refine ⟨?_, ?_, ?_⟩
  · rcases h1 with ⟨mSt, pSt, hm, hp, _, _, hCell, hTop, hBot, hInfo, hAct, _, hDisjVert, _⟩
    exact ⟨mSt, pSt, hm, hp, hCell, hTop, hBot, hInfo, hAct, hDisjVert hOverlayCardsFitVert⟩
  · rcases h2 with ⟨mSt, pSt, hm, _, hp, _, hCardBounds, hRow, hNav, hPane, hBar, hD1, hD2, hD3⟩
    exact ⟨mSt, pSt, hm, hp, hCardBounds, hRow, hNav, hPane, hBar, hD1, hD2, hD3⟩
  · rcases h3 with ⟨_, _, hCompact, hTwoPane⟩
    exact ⟨hCompact, hTwoPane⟩

end UiApp.KotlinJvmVerification

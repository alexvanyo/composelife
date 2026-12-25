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
import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open ComposeJvm.Layout

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-!
# Screen-Space Layout Bounds & Hit-Testing Proofs over Real Lifted ComposeLife Bytecode

Connects `ComposeJvm.Layout` (`LayoutRect`, `PlacedNode`, `hitTest`, `TextMetricsOracle`,
`ValidTextMetrics`) directly to the real lifted JVM bytecode of ComposeLife's two
`SealedEnumMeasurePolicy` implementations in `:ui-app`:

1. **`InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1`**
   (`_measure_prog` + `_measure_3p2s80s_lambda_0_prog`):
   - `overlay_hud_cards_disjoint`: HUD info card and action card are strictly disjoint whenever
     they fit vertically (`infoH + actionH + topInset + bottomInset ≤ windowH`).
   - `overlay_hud_cards_in_screen`: Both HUD cards stay strictly within `[0, windowW) × [0, windowH)`
     across both compact (`wide = false`) and medium/expanded (`wide = true`) window widths.
   - `overlay_hitTest_routes_info_and_action`: Reverse-draw-order hit-testing routes taps inside
     `infoCardBounds` to `"CellUniverseInfoCard"`, taps inside `actionCardBounds` to
     `"CellUniverseActionCard"`, and never routes any screen point to both.
   - `overlay_parametricText_fits_in_cards`: For ANY `TextMetricsOracle` satisfying
     `ValidTextMetrics`, text laid out inside `CellUniverseInfoCard` stays bounded within
     `infoCardBounds`, within the screen, and disjoint from `actionCardBounds`.

2. **`CellUniverseActionCardKt$CellUniverseActionCard$4$1$2$1`**
   (`_measure_prog` + `_measure_3p2s80s_lambda_0_prog`):
   - `actionCard_controlRow_navContainer_disjoint`: `ActionControlRow` and `NavContainer` never
     overlap (`actionControlRowBounds.bottom ≤ navContainerBounds.top`).
   - `actionCard_children_in_card`: Both `ActionControlRow` and `NavContainer` are strictly
     contained inside the `CellUniverseActionCard` bounding box.
   - `actionCard_controlRow_meetsMinTouchTarget`: When `ActionControlRow` is measured with
     `width ≥ 48 * density` and `height ≥ 48 * density`, its placed bounding box satisfies
     `meetsMinTouchTarget (48 * density)`.
-/

/-! ### Self-Contained JVM Domain & Hooks (`OvlBounds*` / `ovlBounds*`) -/

private abbrev ovlBoundsClsActionCardMeasure : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$2$1"
private abbrev ovlBoundsClsOverlay11 : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1"
private abbrev ovlBoundsClsAnimatable : String :=
  "androidx/compose/animation/core/Animatable"

/-- Signed 32-bit JVM `int` exclusive upper bound (`2^31`). -/
def ovlBoundsI32Limit : Int := 2147483648

/-- Convert a non-negative `Int` in `[0, 2^31)` to a JVM `UInt32`. -/
def ovlBoundsIntToU32 (z : Int) : UInt32 :=
  UInt32.ofNat z.toNat

/-- Interpret a JVM `UInt32` as a signed 32-bit two's-complement `Int`. -/
def ovlBoundsU32ToInt (u : UInt32) : Int :=
  u.toBitVec.toInt

/-- Pack `(maxWidth, maxHeight)` into a 64-bit `Constraints` value (`(maxW <<< 32) ||| maxH`). -/
def ovlBoundsPackConstraints (maxW maxH : UInt32) : UInt64 :=
  (maxW.toUInt64 <<< 32) ||| maxH.toUInt64

/-- Layout keys for `CellUniverseActionCardLayoutTypes`. -/
inductive OvlBoundsActionCardLayoutType where
  | actionControlRow
  | navContainer
  deriving DecidableEq, Repr, Inhabited

/-- Layout keys for `InteractiveCellUniverseOverlayLayoutTypes`. -/
inductive OvlBoundsOverlayLayoutType where
  | topInsets
  | bottomInsets
  | infoCard
  | actionCard
  deriving DecidableEq, Repr, Inhabited

/-- Canonical `PlacedNode` tag for each `InteractiveCellUniverseOverlayLayoutTypes` slot. -/
def ovlBoundsOverlayTag : OvlBoundsOverlayLayoutType → String
  | .topInsets => "TopInsets"
  | .bottomInsets => "BottomInsets"
  | .infoCard => "CellUniverseInfoCard"
  | .actionCard => "CellUniverseActionCard"

/-- Canonical `PlacedNode` tag for each `CellUniverseActionCardLayoutTypes` slot. -/
def ovlBoundsActionCardTag : OvlBoundsActionCardLayoutType → String
  | .actionControlRow => "ActionControlRow"
  | .navContainer => "NavContainer"

/-- Captured arguments produced by `InteractiveCellUniverseOverlay$1$1.measure` for its placement lambda. -/
structure OvlBoundsOverlayPlaceCapture where
  topW : UInt32
  topH : UInt32
  bottomW : UInt32
  bottomH : UInt32
  constraints : UInt64
  infoW : UInt32
  infoH : UInt32
  actionW : UInt32
  actionH : UInt32
  wide : Bool
  infoSlotId : Nat
  actionSlotId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Captured arguments produced by `CellUniverseActionCard$4$1$2$1.measure` for its placement lambda. -/
structure OvlBoundsActionCardPlaceCapture where
  rowW : UInt32
  rowH : UInt32
  navW : UInt32
  navH : UInt32
  totalW : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Captured placement lambda payload stored inside a `MeasureResult`. -/
inductive OvlBoundsPlacementLambda where
  | overlay (cap : OvlBoundsOverlayPlaceCapture)
  | actionCard (cap : OvlBoundsActionCardPlaceCapture)
  deriving DecidableEq, Repr, Inhabited

/-- Domain extension values for layout-bounds verification of overlay and action-card measure policies. -/
inductive OvlBoundsExt where
  | unitObj
  | actionCardKey (t : OvlBoundsActionCardLayoutType)
  | overlayKey (t : OvlBoundsOverlayLayoutType)
  | measureScope
  | placementScope
  | actionCardMeasurableMap
  | overlayMeasurableMap
  | actionCardMeasurable (t : OvlBoundsActionCardLayoutType)
  | overlayMeasurable (t : OvlBoundsOverlayLayoutType)
  | actionCardPlaceable (t : OvlBoundsActionCardLayoutType) (width : UInt32) (height : UInt32)
  | overlayPlaceable (t : OvlBoundsOverlayLayoutType) (width : UInt32) (height : UInt32)
  | placementLambda (payload : OvlBoundsPlacementLambda)
  | measureResult (width : UInt32) (height : UInt32) (payload : OvlBoundsPlacementLambda)
  | mutableState (slotId : Nat)
  | boxedFloat (v : Float32)
  | floatCompanion
  | vectorConverter
  | coroutineScope (id : Nat)
  | overlayState (id : Nat)
  | windowSizeClass (wide : Bool)
  deriving DecidableEq, Repr, Inhabited

abbrev OvlBoundsVal := Jvm.JvmVal OvlBoundsExt

/-- Domain heap recording real `ComposeJvm.Layout.PlacedNode` entries emitted by JVM `place` calls. -/
structure OvlBoundsHeap where
  stateSlots : List (Nat × OvlBoundsVal) := []
  maxWidthOf : UInt64 → UInt32 := fun c => (c >>> 32).toUInt32
  maxHeightOf : UInt64 → UInt32 := fun c => c.toUInt32
  minIntrinsicH : OvlBoundsActionCardLayoutType → UInt32 → UInt32 := fun _ _ => 48
  actionCardSize : OvlBoundsActionCardLayoutType → UInt64 → UInt32 × UInt32 :=
    fun t _ => match t with | .actionControlRow => (200, 48) | .navContainer => (160, 120)
  overlaySize : OvlBoundsOverlayLayoutType → UInt64 → UInt32 × UInt32 :=
    fun t _ =>
      match t with
      | .topInsets => (800, 24)
      | .bottomInsets => (800, 32)
      | .infoCard => (180, 100)
      | .actionCard => (220, 140)
  overlayPlacedNodes : List PlacedNode := []
  actionCardPlacedNodes : List PlacedNode := []
  isActionCardTop : Bool := true
  deriving Inhabited

abbrev OvlBoundsState := Jvm.JvmState OvlBoundsExt OvlBoundsHeap

def ovlBoundsInit (slots : List (Nat × OvlBoundsVal))
    (hp : OvlBoundsHeap := {}) (jh : Jvm.JvmHeap OvlBoundsExt := {}) : OvlBoundsState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def ovlBoundsGetSlot (slots : List (Nat × OvlBoundsVal)) (id : Nat) : Option OvlBoundsVal :=
  (slots.find? (fun p => p.1 == id)).map Prod.snd

private def ovlBoundsSetSlot (slots : List (Nat × OvlBoundsVal)) (id : Nat) (v : OvlBoundsVal) :
    List (Nat × OvlBoundsVal) :=
  (id, v) :: slots.filter (fun p => p.1 != id)

def ovlBoundsSignedMax32 (a b : UInt32) : UInt32 :=
  if a.toBitVec.slt b.toBitVec then b else a

def ovlBoundsSignedSdiv2 (a : UInt32) : UInt32 :=
  UInt32.ofBitVec (a.toBitVec.sdiv (2 : UInt32).toBitVec)

private def ovlBoundsLerp (startVal stopVal : UInt32) (fraction : Float32) : UInt32 :=
  if fraction == Float32.ofBits 0 then startVal
  else if fraction == Float32.ofBits 0x3f800000 then stopVal
  else startVal

private def ovlBoundsBeqExt : OvlBoundsExt → OvlBoundsExt → Bool
  | .unitObj, .unitObj => true
  | _, _ => false

private def ovlBoundsBeqRefExt : OvlBoundsExt → OvlBoundsExt → Option Bool
  | .unitObj, .unitObj => some true
  | _, _ => none

private def ovlBoundsExtInstanceOf (cls : String) (e : OvlBoundsExt) : Bool :=
  cls == "java/lang/Object" ||
  match e with
  | .actionCardMeasurable _ | .overlayMeasurable _ => cls == "androidx/compose/ui/layout/Measurable"
  | .mutableState _ => cls == "androidx/compose/runtime/MutableState" || cls == "androidx/compose/runtime/State"
  | .boxedFloat _ => cls == "java/lang/Number" || cls == "java/lang/Float"
  | .coroutineScope _ => cls == "kotlinx/coroutines/CoroutineScope"
  | _ => false

private def ovlBoundsExtCheckCast (cls : String) (e : OvlBoundsExt) : Option OvlBoundsVal :=
  if ovlBoundsExtInstanceOf cls e then some (.ext e) else none

private def ovlBoundsMkHooks
    (runInvokeStatic : OvlBoundsState → String → String → String →
      Option (Option OvlBoundsState ⊕ Option OvlBoundsVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks OvlBoundsExt OvlBoundsHeap where
  isSubtypeOf := Jvm.defaultIsSubtypeOf
  beqExt := ovlBoundsBeqExt
  beqRefExt := ovlBoundsBeqRefExt
  extDisjointFromHeap := fun _ => false
  checkInstanceOf := Jvm.defaultCheckInstanceOf ovlBoundsExtInstanceOf
  checkCast := Jvm.defaultCheckCast ovlBoundsExtCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$ActionControlRow",
        "INSTANCE" =>
      some (.ext (.actionCardKey .actionControlRow))
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$NavContainer",
        "INSTANCE" =>
      some (.ext (.actionCardKey .navContainer))
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$TopInsets", "INSTANCE" =>
      some (.ext (.overlayKey .topInsets))
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$BottomInsets", "INSTANCE" =>
      some (.ext (.overlayKey .bottomInsets))
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseInfoCard",
        "INSTANCE" =>
      some (.ext (.overlayKey .infoCard))
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseActionCard",
        "INSTANCE" =>
      some (.ext (.overlayKey .actionCard))
    | "kotlin/jvm/internal/FloatCompanionObject", "INSTANCE" => some (.ext .floatCompanion)
    | _, _ => st.jvmHeap.getStatic? cls field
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
            let cap : OvlBoundsActionCardPlaceCapture :=
              { rowW := rowW, rowH := rowH, navW := navW, navH := navH, totalW := totalW }
            .inl (some { st with pc := st.pc + 1, stack := .ext (.placementLambda (.actionCard cap)) :: rest })
          | none => .inr none
        | _ => .inr none
      else if desc == "(Landroidx/compose/ui/layout/Placeable;Landroidx/compose/ui/layout/Placeable;JLandroidx/compose/ui/layout/Placeable;Landroidx/compose/ui/layout/Placeable;Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseState;Lkotlinx/coroutines/CoroutineScope;Landroidx/window/core/layout/WindowSizeClass;Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/MutableState;)Lkotlin/jvm/functions/Function1;" then
        match st.stack with
        | .ext (.mutableState actSlot) :: .ext (.mutableState infoSlot) :: .ext (.windowSizeClass wide) ::
            .ext (.coroutineScope _) :: .ext (.overlayState _) ::
            .ext (.overlayPlaceable .actionCard actW actH) ::
            .ext (.overlayPlaceable .infoCard infoW infoH) ::
            .i64 c ::
            .ext (.overlayPlaceable .bottomInsets botW botH) ::
            .ext (.overlayPlaceable .topInsets topW topH) :: rest =>
          let cap : OvlBoundsOverlayPlaceCapture :=
            { topW := topW, topH := topH, bottomW := botW, bottomH := botH,
              constraints := c, infoW := infoW, infoH := infoH,
              actionW := actW, actionH := actH, wide := wide,
              infoSlotId := infoSlot, actionSlotId := actSlot }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.placementLambda (.overlay cap)) :: rest })
        | _ => .inr none
      else .inr none
    else .inr none
  stepInvokeSpecial st cls method _desc :=
    match method, st.stack with
    | "<init>", stk =>
      match cls, stk with
      | "androidx/compose/animation/core/Animatable",
          _def :: _mask :: _lbl :: _vis :: _conv :: .ext (.boxedFloat initF) :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.setFast addr
          (.instance ovlBoundsClsAnimatable [("value", .f32 initF), ("targetValue", .f32 initF)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match runInvokeStatic st cls method desc with
    | some r => r
    | none =>
      match Jvm.composeStdStaticStep st method with
      | some r => r
      | none =>
        match method, st.stack with
        | "getValue", .ext (.actionCardKey t) :: .ext .actionCardMeasurableMap :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.actionCardMeasurable t) :: rest })
        | "getValue", .ext (.overlayKey t) :: .ext .overlayMeasurableMap :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.overlayMeasurable t) :: rest })
        | "getMaxWidth-impl", .i64 c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.maxWidthOf c) :: rest })
        | "getMaxHeight-impl", .i64 c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.maxHeightOf c) :: rest })
        | "offset-NN6Ew-U$default", _def :: _mask :: _vert :: _horiz :: .i64 c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | "copy-Zbe2FdA$default", _def :: _mask :: _maxH :: _minH :: _maxW :: _minW :: .i64 c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | "max", bV :: aV :: rest =>
          match aV.asI32?, bV.asI32? with
          | some a, some b =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (ovlBoundsSignedMax32 a b) :: rest })
          | _, _ => .inr none
        | "layout$default",
            _def :: _mask :: .ext (.placementLambda payload) :: _align :: hV :: wV :: .ext .measureScope :: rest =>
          match wV.asI32?, hV.asI32? with
          | some w, some h =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.measureResult w h payload) :: rest })
          | _, _ => .inr none
        | "placeRelative$default",
            _def :: _mask :: _z :: yV :: xV :: .ext (.actionCardPlaceable t pw ph) :: .ext .placementScope :: rest =>
          match xV.asI32?, yV.asI32? with
          | some x, some y =>
            let node : PlacedNode :=
              { tag := ovlBoundsActionCardTag t
                boundsInRoot := LayoutRect.ofOriginSize
                  { x := ovlBoundsU32ToInt x, y := ovlBoundsU32ToInt y }
                  { width := ovlBoundsU32ToInt pw, height := ovlBoundsU32ToInt ph }
                zIndex := 0
                children := [] }
            let hp' := { st.heap with actionCardPlacedNodes := node :: st.heap.actionCardPlacedNodes }
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
          | _, _ => .inr none
        | "place$default",
            _def :: _mask :: _z :: yV :: xV :: .ext (.overlayPlaceable t pw ph) :: .ext .placementScope :: rest =>
          match xV.asI32?, yV.asI32? with
          | some x, some y =>
            let node : PlacedNode :=
              { tag := ovlBoundsOverlayTag t
                boundsInRoot := LayoutRect.ofOriginSize
                  { x := ovlBoundsU32ToInt x, y := ovlBoundsU32ToInt y }
                  { width := ovlBoundsU32ToInt pw, height := ovlBoundsU32ToInt ph }
                zIndex := 0
                children := [] }
            let hp' := { st.heap with overlayPlacedNodes := node :: st.heap.overlayPlacedNodes }
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
          | _, _ => .inr none
        | "valueOf", .f32 f :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
        | "getVectorConverter", .ext .floatCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .vectorConverter :: rest })
        | "lerp", .f32 frac :: stopV :: startV :: rest =>
          match startV.asI32?, stopV.asI32? with
          | some sv, some ev =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (ovlBoundsLerp sv ev frac) :: rest })
          | _, _ => .inr none
        | _, _ => .inr none
  stepInvokeVirtual st _cls method _desc :=
    match method, st.stack with
    | "getWidth", .ext (.actionCardPlaceable _ w _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
    | "getHeight", .ext (.actionCardPlaceable _ _ h) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
    | "getWidth", .ext (.overlayPlaceable _ w _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
    | "getHeight", .ext (.overlayPlaceable _ _ h) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
    | "getValue", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "value" with
      | some (.f32 f) => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
      | _ => .inr none
    | "getTargetValue", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "targetValue" with
      | some (.f32 f) => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
      | _ => .inr none
    | "floatValue", .ext (.boxedFloat f) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
    | "isWidthAtLeastBreakpoint", _bp :: .ext (.windowSizeClass wide) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool wide :: rest })
    | _, _ => .inr none
  stepInvokeInterface st _cls method _desc :=
    match method, st.stack with
    | "minIntrinsicHeight", wV :: .ext (.actionCardMeasurable t) :: rest =>
      match wV.asI32? with
      | some w =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.minIntrinsicH t w) :: rest })
      | none => .inr none
    | "measure-BRTryo0", .i64 c :: .ext (.actionCardMeasurable t) :: rest =>
      let (w, h) := st.heap.actionCardSize t c
      .inl (some { st with pc := st.pc + 1, stack := .ext (.actionCardPlaceable t w h) :: rest })
    | "measure-BRTryo0", .i64 c :: .ext (.overlayMeasurable t) :: rest =>
      let (w, h) := st.heap.overlaySize t c
      .inl (some { st with pc := st.pc + 1, stack := .ext (.overlayPlaceable t w h) :: rest })
    | "getValue", .ext (.mutableState sid) :: rest =>
      match ovlBoundsGetSlot st.heap.stateSlots sid with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "setValue", v :: .ext (.mutableState sid) :: rest =>
      let hp' := { st.heap with stateSlots := ovlBoundsSetSlot st.heap.stateSlots sid v }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "isActionCardTopCard", .ext (.overlayState _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.isActionCardTop :: rest })
    | _, _ => .inr none

/-- Base hooks for leaf measure-policy programs. -/
def ovlBoundsBaseHooks : Jvm.JvmHooks OvlBoundsExt OvlBoundsHeap := ovlBoundsMkHooks

/-- Compositional hooks dispatching the overlay's Animatable state-delegate accessors to their real lifted bytecode. -/
def ovlBoundsHooks1 : Jvm.JvmHooks OvlBoundsExt OvlBoundsHeap :=
  ovlBoundsMkHooks (runInvokeStatic := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt",
        "access$InteractiveCellUniverseOverlay$lambda$1",
        "(Landroidx/compose/runtime/MutableState;)Landroidx/compose/animation/core/Animatable;",
        ms :: rest =>
      let subSt := ovlBoundsInit [(0, ms)] st.heap st.jvmHeap
      match Jvm.runJvmResFast ovlBoundsBaseHooks 20
          InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_1_prog 0
          InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_1_prog subSt with
      | some (ret, endSt) =>
        some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
      | _ => some (.inr none)
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt",
        "access$InteractiveCellUniverseOverlay$lambda$2",
        "(Landroidx/compose/runtime/MutableState;Landroidx/compose/animation/core/Animatable;)V",
        anim :: ms :: rest =>
      let subSt := ovlBoundsInit [(0, ms), (1, anim)] st.heap st.jvmHeap
      match Jvm.runJvmResFast ovlBoundsBaseHooks 20
          InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_2_prog 0
          InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_2_prog subSt with
      | some (.unit, endSt) =>
        some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
      | _ => some (.inr none)
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt",
        "access$InteractiveCellUniverseOverlay$lambda$4",
        "(Landroidx/compose/runtime/MutableState;)Landroidx/compose/animation/core/Animatable;",
        ms :: rest =>
      let subSt := ovlBoundsInit [(0, ms)] st.heap st.jvmHeap
      match Jvm.runJvmResFast ovlBoundsBaseHooks 20
          InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_4_prog 0
          InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_4_prog subSt with
      | some (ret, endSt) =>
        some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
      | _ => some (.inr none)
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt",
        "access$InteractiveCellUniverseOverlay$lambda$5",
        "(Landroidx/compose/runtime/MutableState;Landroidx/compose/animation/core/Animatable;)V",
        anim :: ms :: rest =>
      let subSt := ovlBoundsInit [(0, ms), (1, anim)] st.heap st.jvmHeap
      match Jvm.runJvmResFast ovlBoundsBaseHooks 20
          InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_5_prog 0
          InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_5_prog subSt with
      | some (.unit, endSt) =>
        some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
      | _ => some (.inr none)
    | _, _, _, _ => none)

/-! ### Bit-Vector & Signed 32-Bit Arithmetic Helper Lemmas (Zero `bv_decide`) -/

private theorem ovlBounds_unpack_maxW (w h : UInt32) :
    ((ovlBoundsPackConstraints w h) >>> 32).toUInt32 = w := by
  unfold ovlBoundsPackConstraints
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : 32 + i < 64 := by omega
  have h2 : ¬ (32 + i < 32) := by omega
  simp [UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, hi, h1, h2]

private theorem ovlBounds_unpack_maxH (w h : UInt32) :
    (ovlBoundsPackConstraints w h).toUInt32 = h := by
  unfold ovlBoundsPackConstraints
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, hi]

private theorem ovlBounds_bmod_eq_self (z : Int)
    (hlo : -ovlBoundsI32Limit ≤ z) (hhi : z < ovlBoundsI32Limit) :
    z.bmod (2 ^ 32) = z := by
  unfold ovlBoundsI32Limit at *
  unfold Int.bmod
  dsimp only
  split <;> omega

private theorem ovlBounds_u32_toBitVec_ofNat (z : Int) (h0 : 0 ≤ z) :
    (ovlBoundsIntToU32 z).toBitVec = BitVec.ofInt 32 z := by
  unfold ovlBoundsIntToU32
  have hz : z = ↑z.toNat := by omega
  rw [hz, BitVec.ofInt_natCast]
  rfl

private theorem ovlBounds_u32ToInt_ofInt (z : Int) (h0 : 0 ≤ z) (hlt : z < ovlBoundsI32Limit) :
    ovlBoundsU32ToInt (ovlBoundsIntToU32 z) = z := by
  unfold ovlBoundsU32ToInt
  rw [ovlBounds_u32_toBitVec_ofNat z h0, BitVec.toInt_ofInt]
  exact ovlBounds_bmod_eq_self z (by unfold ovlBoundsI32Limit at *; omega) hlt

private theorem ovlBounds_add_toInt (a b : Int)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hsum : a + b < ovlBoundsI32Limit) :
    ovlBoundsU32ToInt (ovlBoundsIntToU32 a + ovlBoundsIntToU32 b) = a + b := by
  have ha : (ovlBoundsIntToU32 a).toBitVec.toInt = a :=
    ovlBounds_u32ToInt_ofInt a ha0 (by unfold ovlBoundsI32Limit at *; omega)
  have hb : (ovlBoundsIntToU32 b).toBitVec.toInt = b :=
    ovlBounds_u32ToInt_ofInt b hb0 (by unfold ovlBoundsI32Limit at *; omega)
  unfold ovlBoundsU32ToInt
  rw [UInt32.toBitVec_add, BitVec.toInt_add, ha, hb]
  exact ovlBounds_bmod_eq_self (a + b) (by unfold ovlBoundsI32Limit at *; omega) hsum

private theorem ovlBounds_sub_toInt (a b : Int)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hle : b ≤ a) (halt : a < ovlBoundsI32Limit) :
    ovlBoundsU32ToInt (ovlBoundsIntToU32 a - ovlBoundsIntToU32 b) = a - b := by
  have ha : (ovlBoundsIntToU32 a).toBitVec.toInt = a :=
    ovlBounds_u32ToInt_ofInt a ha0 halt
  have hb : (ovlBoundsIntToU32 b).toBitVec.toInt = b :=
    ovlBounds_u32ToInt_ofInt b hb0 (by omega)
  unfold ovlBoundsU32ToInt
  rw [UInt32.toBitVec_sub, BitVec.toInt_sub, ha, hb]
  exact ovlBounds_bmod_eq_self (a - b) (by unfold ovlBoundsI32Limit at *; omega)
    (by unfold ovlBoundsI32Limit at *; omega)

private theorem ovlBounds_signedMax32_toInt (a b : Int)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (halt : a < ovlBoundsI32Limit) (hblt : b < ovlBoundsI32Limit) :
    ovlBoundsU32ToInt (ovlBoundsSignedMax32 (ovlBoundsIntToU32 a) (ovlBoundsIntToU32 b)) = max a b := by
  unfold ovlBoundsSignedMax32
  have ha := ovlBounds_u32ToInt_ofInt a ha0 halt
  have hb := ovlBounds_u32ToInt_ofInt b hb0 hblt
  unfold ovlBoundsU32ToInt at ha hb ⊢
  rw [BitVec.slt_eq_decide]
  split <;> rename_i hlt
  · rw [ha, hb] at hlt
    rw [hb]
    simp only [decide_eq_true_eq] at hlt
    omega
  · rw [ha, hb] at hlt
    rw [ha]
    simp only [decide_eq_true_eq] at hlt
    omega

private theorem ovlBounds_signedSdiv2_toInt (a : Int)
    (ha0 : 0 ≤ a) (halt : a < ovlBoundsI32Limit) :
    ovlBoundsU32ToInt (UInt32.ofBitVec ((ovlBoundsIntToU32 a).toBitVec.sdiv (2 : UInt32).toBitVec)) = a / 2 := by
  unfold ovlBoundsU32ToInt
  rw [UInt32.toBitVec_ofBitVec, BitVec.toInt_sdiv]
  have h1 : (ovlBoundsIntToU32 a).toBitVec.toInt = a := ovlBounds_u32ToInt_ofInt a ha0 halt
  have h2 : ((2 : UInt32).toBitVec).toInt = 2 := by decide
  rw [h1, h2, Int.tdiv_eq_ediv_of_nonneg ha0]
  exact ovlBounds_bmod_eq_self (a / 2) (by unfold ovlBoundsI32Limit at *; omega)
    (by unfold ovlBoundsI32Limit at *; omega)

private theorem ovlBounds_signedSdiv2_sub_toInt (a b : Int)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hle : b ≤ a) (halt : a < ovlBoundsI32Limit) :
    ovlBoundsU32ToInt
      (UInt32.ofBitVec ((ovlBoundsIntToU32 a - ovlBoundsIntToU32 b).toBitVec.sdiv (2 : UInt32).toBitVec)) =
      (a - b) / 2 := by
  have heq : ovlBoundsIntToU32 a - ovlBoundsIntToU32 b = ovlBoundsIntToU32 (a - b) := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toInt_eq
    have h1 := ovlBounds_sub_toInt a b ha0 hb0 hle halt
    have h2 := ovlBounds_u32ToInt_ofInt (a - b) (by omega) (by unfold ovlBoundsI32Limit at *; omega)
    unfold ovlBoundsU32ToInt at h1 h2
    rw [h1, h2]
  rw [heq]
  exact ovlBounds_signedSdiv2_toInt (a - b) (by omega) (by unfold ovlBoundsI32Limit at *; omega)

private theorem ovlBounds_overlay_fits_slt_false
    (windowW windowH topInset bottomInset infoH actionH : Int)
    (h0H : 0 ≤ windowH) (h0T : 0 ≤ topInset) (h0B : 0 ≤ bottomInset)
    (h0IH : 0 ≤ infoH) (h0AH : 0 ≤ actionH)
    (hHlt : windowH < ovlBoundsI32Limit)
    (hFit : infoH + actionH + topInset + bottomInset ≤ windowH) :
    ((ovlBoundsPackConstraints (ovlBoundsIntToU32 windowW) (ovlBoundsIntToU32 windowH)).toUInt32).toBitVec.slt
      ((ovlBoundsIntToU32 infoH + ovlBoundsIntToU32 actionH -
        ovlBoundsIntToU32 topInset - ovlBoundsIntToU32 bottomInset).toBitVec) = false := by
  rw [ovlBounds_unpack_maxH]
  rw [BitVec.slt_eq_decide]
  have hL : (ovlBoundsIntToU32 windowH).toBitVec.toInt = windowH :=
    ovlBounds_u32ToInt_ofInt windowH h0H hHlt
  have hSum : (ovlBoundsIntToU32 infoH + ovlBoundsIntToU32 actionH).toBitVec.toInt = infoH + actionH :=
    ovlBounds_add_toInt infoH actionH h0IH h0AH (by unfold ovlBoundsI32Limit at *; omega)
  have hT : (ovlBoundsIntToU32 topInset).toBitVec.toInt = topInset :=
    ovlBounds_u32ToInt_ofInt topInset h0T (by omega)
  have hB : (ovlBoundsIntToU32 bottomInset).toBitVec.toInt = bottomInset :=
    ovlBounds_u32ToInt_ofInt bottomInset h0B (by omega)
  have hSub1 : (ovlBoundsIntToU32 infoH + ovlBoundsIntToU32 actionH -
      ovlBoundsIntToU32 topInset).toBitVec.toInt = infoH + actionH - topInset := by
    rw [UInt32.toBitVec_sub, BitVec.toInt_sub, hSum, hT]
    exact ovlBounds_bmod_eq_self _ (by unfold ovlBoundsI32Limit at *; omega)
      (by unfold ovlBoundsI32Limit at *; omega)
  have hR : (ovlBoundsIntToU32 infoH + ovlBoundsIntToU32 actionH -
      ovlBoundsIntToU32 topInset - ovlBoundsIntToU32 bottomInset).toBitVec.toInt =
      infoH + actionH - topInset - bottomInset := by
    rw [UInt32.toBitVec_sub, BitVec.toInt_sub, hSub1, hB]
    exact ovlBounds_bmod_eq_self _ (by unfold ovlBoundsI32Limit at *; omega)
      (by unfold ovlBoundsI32Limit at *; omega)
  rw [hL, hR]
  simp only [decide_eq_false_iff_not]
  omega

/-- Generic `if_icmpgt` fallthrough lemma for `Jvm.runJvmResFast`. -/
private theorem ovlBounds_runJvmResFast_if_icmpgt_fallthrough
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

/-! ### Part 1: `InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1` -/

/-- Initial JVM state for executing `InteractiveCellUniverseOverlay$1$1.measure`. -/
def ovlBoundsOverlayMeasureInit
    (windowW windowH topInset bottomInset infoW infoH actionW actionH : Int)
    (wide : Bool) : OvlBoundsState :=
  let wW := ovlBoundsIntToU32 windowW
  let wH := ovlBoundsIntToU32 windowH
  let c := ovlBoundsPackConstraints wW wH
  let jh : Jvm.JvmHeap OvlBoundsExt :=
    { objects := #[.instance ovlBoundsClsOverlay11
        [("$interactiveCellUniverseState", .ext (.overlayState 0)),
         ("$scope", .ext (.coroutineScope 0)),
         ("$windowSizeClass", .ext (.windowSizeClass wide)),
         ("$infoCardAnimatable$delegate", .ext (.mutableState 0)),
         ("$actionCardAnimatable$delegate", .ext (.mutableState 1))]] }
  let hp : OvlBoundsHeap :=
    { overlaySize := fun t _ =>
        match t with
        | .topInsets => (wW, ovlBoundsIntToU32 topInset)
        | .bottomInsets => (wW, ovlBoundsIntToU32 bottomInset)
        | .infoCard => (ovlBoundsIntToU32 infoW, ovlBoundsIntToU32 infoH)
        | .actionCard => (ovlBoundsIntToU32 actionW, ovlBoundsIntToU32 actionH) }
  ovlBoundsInit
    [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext .overlayMeasurableMap), (3, .i64 c)]
    hp jh

/-- Expected captured placement-lambda arguments produced by `InteractiveCellUniverseOverlay$1$1.measure`. -/
def ovlBoundsOverlayCaptured
    (windowW windowH topInset bottomInset infoW infoH actionW actionH : Int)
    (wide : Bool) : OvlBoundsOverlayPlaceCapture :=
  let wW := ovlBoundsIntToU32 windowW
  let wH := ovlBoundsIntToU32 windowH
  { topW := wW
    topH := ovlBoundsIntToU32 topInset
    bottomW := wW
    bottomH := ovlBoundsIntToU32 bottomInset
    constraints := ovlBoundsPackConstraints wW wH
    infoW := ovlBoundsIntToU32 infoW
    infoH := ovlBoundsIntToU32 infoH
    actionW := ovlBoundsIntToU32 actionW
    actionH := ovlBoundsIntToU32 actionH
    wide := wide
    infoSlotId := 0
    actionSlotId := 1 }

/-- Initial JVM state for executing `InteractiveCellUniverseOverlay$1$1.measure_3p2s80s$lambda$0`
    on the exact captured payload returned by `_measure_prog`. -/
def ovlBoundsOverlayPlaceInit (cap : OvlBoundsOverlayPlaceCapture) : OvlBoundsState :=
  let hp : OvlBoundsHeap :=
    { stateSlots := [(cap.infoSlotId, .null), (cap.actionSlotId, .null)]
      overlayPlacedNodes := [] }
  ovlBoundsInit
    [(0, .ext (.overlayPlaceable .topInsets cap.topW cap.topH)),
     (1, .ext (.overlayPlaceable .bottomInsets cap.bottomW cap.bottomH)),
     (2, .i64 cap.constraints),
     (4, .ext (.overlayPlaceable .infoCard cap.infoW cap.infoH)),
     (5, .ext (.overlayPlaceable .actionCard cap.actionW cap.actionH)),
     (6, .ext (.overlayState 0)),
     (7, .ext (.coroutineScope 0)),
     (8, .ext (.windowSizeClass cap.wide)),
     (9, .ext (.mutableState cap.infoSlotId)),
     (10, .ext (.mutableState cap.actionSlotId)),
     (11, .ext .placementScope)]
    hp {}

/-- Build the root `PlacedNode` tree of `InteractiveCellUniverseOverlay` from the real JVM
    measure result `(rootW, rootH)` and the `PlacedNode` list emitted by `place$default`. -/
def ovlBoundsOverlayPlacedTree (rootW rootH : UInt32) (hp : OvlBoundsHeap) : PlacedNode :=
  { tag := "InteractiveCellUniverseOverlay"
    boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 }
      { width := ovlBoundsU32ToInt rootW, height := ovlBoundsU32ToInt rootH }
    zIndex := 0
    children := hp.overlayPlacedNodes.reverse }

/-- Exact execution of BOTH `InteractiveCellUniverseOverlay$1$1._measure_prog` and
    `_measure_3p2s80s_lambda_0_prog` for arbitrary screen & card dimensions fitting vertically,
    extracting the exact `PlacedNode` tree and `infoCardBounds` / `actionCardBounds : LayoutRect`. -/
theorem overlay_bytecode_placedTree_exec
    (windowW windowH topInset bottomInset infoW infoH actionW actionH : Int)
    (wide : Bool)
    (h0W : 0 ≤ windowW) (h0H : 0 ≤ windowH)
    (h0T : 0 ≤ topInset) (h0B : 0 ≤ bottomInset)
    (h0IW : 0 ≤ infoW) (h0IH : 0 ≤ infoH)
    (h0AW : 0 ≤ actionW) (h0AH : 0 ≤ actionH)
    (hWlt : windowW < ovlBoundsI32Limit) (hHlt : windowH < ovlBoundsI32Limit)
    (hIW : infoW ≤ windowW) (hAW : actionW ≤ windowW)
    (hFit : infoH + actionH + topInset + bottomInset ≤ windowH) :
    let cap := ovlBoundsOverlayCaptured windowW windowH topInset bottomInset infoW infoH actionW actionH wide
    let rootW := ovlBoundsIntToU32 windowW
    let rootH := ovlBoundsIntToU32 windowH
    ∃ measureEndSt placeEndSt overlayTree infoCardBounds actionCardBounds,
      Jvm.runJvmRes ovlBoundsBaseHooks 80
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_prog
        (ovlBoundsOverlayMeasureInit windowW windowH topInset bottomInset infoW infoH actionW actionH wide) =
        some (.ext (.measureResult rootW rootH (.overlay cap)), measureEndSt) ∧
      Jvm.runJvmRes ovlBoundsHooks1 260
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_3p2s80s_lambda_0_prog
        (ovlBoundsOverlayPlaceInit cap) =
        some (.ext .unitObj, placeEndSt) ∧
      overlayTree = ovlBoundsOverlayPlacedTree rootW rootH placeEndSt.heap ∧
      overlayTree.boundsInRoot =
        LayoutRect.ofOriginSize { x := 0, y := 0 } { width := windowW, height := windowH } ∧
      overlayTree.children =
        [ { tag := "TopInsets"
            boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 }
              { width := windowW, height := topInset }
            zIndex := 0, children := [] },
          { tag := "BottomInsets"
            boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := windowH - bottomInset }
              { width := windowW, height := bottomInset }
            zIndex := 0, children := [] },
          { tag := "CellUniverseInfoCard"
            boundsInRoot := infoCardBounds
            zIndex := 0, children := [] },
          { tag := "CellUniverseActionCard"
            boundsInRoot := actionCardBounds
            zIndex := 0, children := [] } ] ∧
      (overlayTree.findByTag? "CellUniverseInfoCard").map PlacedNode.boundsInRoot = some infoCardBounds ∧
      (overlayTree.findByTag? "CellUniverseActionCard").map PlacedNode.boundsInRoot = some actionCardBounds ∧
      infoCardBounds = LayoutRect.ofOriginSize { x := 0, y := 0 } { width := infoW, height := infoH } ∧
      actionCardBounds = LayoutRect.ofOriginSize
        { x := if wide then windowW - actionW else (windowW - actionW) / 2,
          y := windowH - actionH }
        { width := actionW, height := actionH } := by
  dsimp only
  have hMaxW : ((ovlBoundsPackConstraints (ovlBoundsIntToU32 windowW) (ovlBoundsIntToU32 windowH)) >>> 32).toUInt32 =
      ovlBoundsIntToU32 windowW :=
    ovlBounds_unpack_maxW _ _
  have hMaxH : (ovlBoundsPackConstraints (ovlBoundsIntToU32 windowW) (ovlBoundsIntToU32 windowH)).toUInt32 =
      ovlBoundsIntToU32 windowH :=
    ovlBounds_unpack_maxH _ _
  have hNotGt :
      ((ovlBoundsPackConstraints (ovlBoundsIntToU32 windowW) (ovlBoundsIntToU32 windowH)).toUInt32).toBitVec.slt
        ((ovlBoundsIntToU32 infoH + ovlBoundsIntToU32 actionH -
          ovlBoundsIntToU32 topInset - ovlBoundsIntToU32 bottomInset).toBitVec) = false :=
    ovlBounds_overlay_fits_slt_false windowW windowH topInset bottomInset infoH actionH
      h0H h0T h0B h0IH h0AH hHlt hFit
  have hMeasure :
      ∃ measureEndSt,
        Jvm.runJvmRes ovlBoundsBaseHooks 80
          InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_prog
          (ovlBoundsOverlayMeasureInit windowW windowH topInset bottomInset infoW infoH actionW actionH wide) =
          some (.ext (.measureResult (ovlBoundsIntToU32 windowW) (ovlBoundsIntToU32 windowH)
            (.overlay (ovlBoundsOverlayCaptured windowW windowH topInset bottomInset infoW infoH actionW actionH wide))),
            measureEndSt) := by
    let c := ovlBoundsPackConstraints (ovlBoundsIntToU32 windowW) (ovlBoundsIntToU32 windowH)
    have hRaw :
        ∃ measureEndSt,
          Jvm.runJvmRes ovlBoundsBaseHooks 80
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_prog
            (ovlBoundsOverlayMeasureInit windowW windowH topInset bottomInset infoW infoH actionW actionH wide) =
            some (.ext (.measureResult (c >>> 32).toUInt32 c.toUInt32
              (.overlay (ovlBoundsOverlayCaptured windowW windowH topInset bottomInset infoW infoH actionW actionH wide))),
              measureEndSt) :=
      Jvm.runJvmRes_exists_of_fast ovlBoundsBaseHooks 80 _ _ _ rfl (by jvm_rfl)
    dsimp only [c] at hRaw
    rw [hMaxW, hMaxH] at hRaw
    exact hRaw
  have hPlace :
      ∃ placeEndSt,
        Jvm.runJvmRes ovlBoundsHooks1 260
          InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_3p2s80s_lambda_0_prog
          (ovlBoundsOverlayPlaceInit
            (ovlBoundsOverlayCaptured windowW windowH topInset bottomInset infoW infoH actionW actionH wide)) =
          some (.ext .unitObj, placeEndSt) ∧
        placeEndSt.heap.overlayPlacedNodes.reverse =
          [ { tag := "TopInsets"
              boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 }
                { width := windowW, height := topInset }
              zIndex := 0, children := [] },
            { tag := "BottomInsets"
              boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := windowH - bottomInset }
                { width := windowW, height := bottomInset }
              zIndex := 0, children := [] },
            { tag := "CellUniverseInfoCard"
              boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 }
                { width := infoW, height := infoH }
              zIndex := 0, children := [] },
            { tag := "CellUniverseActionCard"
              boundsInRoot := LayoutRect.ofOriginSize
                { x := if wide then windowW - actionW else (windowW - actionW) / 2,
                  y := windowH - actionH }
                { width := actionW, height := actionH }
              zIndex := 0, children := [] } ] := by
    have h0U : ovlBoundsU32ToInt 0 = 0 := by decide
    have hWinW : ovlBoundsU32ToInt (ovlBoundsIntToU32 windowW) = windowW :=
      ovlBounds_u32ToInt_ofInt windowW h0W hWlt
    have hTopH : ovlBoundsU32ToInt (ovlBoundsIntToU32 topInset) = topInset :=
      ovlBounds_u32ToInt_ofInt topInset h0T (by omega)
    have hBotH : ovlBoundsU32ToInt (ovlBoundsIntToU32 bottomInset) = bottomInset :=
      ovlBounds_u32ToInt_ofInt bottomInset h0B (by omega)
    have hInfoW : ovlBoundsU32ToInt (ovlBoundsIntToU32 infoW) = infoW :=
      ovlBounds_u32ToInt_ofInt infoW h0IW (by omega)
    have hInfoH : ovlBoundsU32ToInt (ovlBoundsIntToU32 infoH) = infoH :=
      ovlBounds_u32ToInt_ofInt infoH h0IH (by omega)
    have hActW : ovlBoundsU32ToInt (ovlBoundsIntToU32 actionW) = actionW :=
      ovlBounds_u32ToInt_ofInt actionW h0AW (by omega)
    have hActH : ovlBoundsU32ToInt (ovlBoundsIntToU32 actionH) = actionH :=
      ovlBounds_u32ToInt_ofInt actionH h0AH (by omega)
    have hBotY : ovlBoundsU32ToInt (ovlBoundsIntToU32 windowH - ovlBoundsIntToU32 bottomInset) =
        windowH - bottomInset :=
      ovlBounds_sub_toInt windowH bottomInset h0H h0B (by omega) hHlt
    have hActY : ovlBoundsU32ToInt (ovlBoundsIntToU32 windowH - ovlBoundsIntToU32 actionH) =
        windowH - actionH :=
      ovlBounds_sub_toInt windowH actionH h0H h0AH (by omega) hHlt
    have hActXWide : ovlBoundsU32ToInt (ovlBoundsIntToU32 windowW - ovlBoundsIntToU32 actionW) =
        windowW - actionW :=
      ovlBounds_sub_toInt windowW actionW h0W h0AW hAW hWlt
    have hActXCompact :
        ovlBoundsU32ToInt
          (UInt32.ofBitVec ((ovlBoundsIntToU32 windowW - ovlBoundsIntToU32 actionW).toBitVec.sdiv (2 : UInt32).toBitVec)) =
        (windowW - actionW) / 2 :=
      ovlBounds_signedSdiv2_sub_toInt windowW actionW h0W h0AW hAW hWlt
    let prog := InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_3p2s80s_lambda_0_prog
    let c := ovlBoundsPackConstraints (ovlBoundsIntToU32 windowW) (ovlBoundsIntToU32 windowH)
    let rawTop : PlacedNode :=
      { tag := "TopInsets"
        boundsInRoot := LayoutRect.ofOriginSize
          { x := ovlBoundsU32ToInt 0, y := ovlBoundsU32ToInt 0 }
          { width := ovlBoundsU32ToInt (ovlBoundsIntToU32 windowW), height := ovlBoundsU32ToInt (ovlBoundsIntToU32 topInset) }
        zIndex := 0, children := [] }
    let rawBot : PlacedNode :=
      { tag := "BottomInsets"
        boundsInRoot := LayoutRect.ofOriginSize
          { x := ovlBoundsU32ToInt 0, y := ovlBoundsU32ToInt (c.toUInt32 - ovlBoundsIntToU32 bottomInset) }
          { width := ovlBoundsU32ToInt (ovlBoundsIntToU32 windowW), height := ovlBoundsU32ToInt (ovlBoundsIntToU32 bottomInset) }
        zIndex := 0, children := [] }
    let rawInfo : PlacedNode :=
      { tag := "CellUniverseInfoCard"
        boundsInRoot := LayoutRect.ofOriginSize
          { x := ovlBoundsU32ToInt 0, y := ovlBoundsU32ToInt 0 }
          { width := ovlBoundsU32ToInt (ovlBoundsIntToU32 infoW), height := ovlBoundsU32ToInt (ovlBoundsIntToU32 infoH) }
        zIndex := 0, children := [] }
    cases wide
    · let cap := ovlBoundsOverlayCaptured windowW windowH topInset bottomInset infoW infoH actionW actionH false
      let st0 := ovlBoundsOverlayPlaceInit cap
      let st40 : OvlBoundsState :=
        { pc := 40
          stack :=
            [.i32 c.toUInt32,
             .i32 (ovlBoundsIntToU32 infoH + ovlBoundsIntToU32 actionH -
                   ovlBoundsIntToU32 topInset - ovlBoundsIntToU32 bottomInset)]
          locals := Jvm.setLocal (Jvm.setLocal st0.locals 12 (.i32 0)) 13 (.i32 0)
          jvmHeap := {}
          heap := { st0.heap with overlayPlacedNodes := [rawBot, rawTop] } }
      let rawAct : PlacedNode :=
        { tag := "CellUniverseActionCard"
          boundsInRoot := LayoutRect.ofOriginSize
            { x := ovlBoundsU32ToInt
                (UInt32.ofBitVec (((c >>> 32).toUInt32 - ovlBoundsIntToU32 actionW).toBitVec.sdiv (2 : UInt32).toBitVec)),
              y := ovlBoundsU32ToInt (c.toUInt32 - ovlBoundsIntToU32 actionH) }
            { width := ovlBoundsU32ToInt (ovlBoundsIntToU32 actionW), height := ovlBoundsU32ToInt (ovlBoundsIntToU32 actionH) }
          zIndex := 0, children := [] }
      have hRawEq : [rawTop, rawBot, rawInfo, rawAct] =
          [ { tag := "TopInsets"
              boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 }
                { width := windowW, height := topInset }
              zIndex := 0, children := [] },
            { tag := "BottomInsets"
              boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := windowH - bottomInset }
                { width := windowW, height := bottomInset }
              zIndex := 0, children := [] },
            { tag := "CellUniverseInfoCard"
              boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 }
                { width := infoW, height := infoH }
              zIndex := 0, children := [] },
            { tag := "CellUniverseActionCard"
              boundsInRoot := LayoutRect.ofOriginSize
                { x := if false then windowW - actionW else (windowW - actionW) / 2,
                  y := windowH - actionH }
                { width := actionW, height := actionH }
              zIndex := 0, children := [] } ] := by
        simp only [rawTop, rawBot, rawInfo, rawAct, c, hMaxW, hMaxH, h0U, hWinW, hTopH, hBotH,
          hInfoW, hInfoH, hActW, hActH, hBotY, hActY, hActXCompact, Bool.false_eq_true, ↓reduceIte]
      rw [← hRawEq]
      apply Jvm.runJvmRes_exists_of_proj ovlBoundsHooks1 260 prog st0 (.ext .unitObj)
        (fun s => s.heap.overlayPlacedNodes.reverse) [rawTop, rawBot, rawInfo, rawAct] rfl
      have hStep40 :
          Jvm.stepFastN ovlBoundsHooks1 40 260 prog 0 prog st0 =
            some (220, 40, prog.drop 40, st40) := by
        jvm_rfl
      rw [Jvm.runJvmResFast_of_stepFastN ovlBoundsHooks1 40 260 prog 0 prog st0 220 40 (prog.drop 40) st40 hStep40]
      have hDrop40 : prog.drop 40 = .if_icmpgt 46 :: prog.drop 41 := rfl
      rw [hDrop40, ovlBounds_runJvmResFast_if_icmpgt_fallthrough (h := hNotGt)]
      jvm_rfl
    · let cap := ovlBoundsOverlayCaptured windowW windowH topInset bottomInset infoW infoH actionW actionH true
      let st0 := ovlBoundsOverlayPlaceInit cap
      let st40 : OvlBoundsState :=
        { pc := 40
          stack :=
            [.i32 c.toUInt32,
             .i32 (ovlBoundsIntToU32 infoH + ovlBoundsIntToU32 actionH -
                   ovlBoundsIntToU32 topInset - ovlBoundsIntToU32 bottomInset)]
          locals := Jvm.setLocal (Jvm.setLocal st0.locals 12 (.i32 0)) 13 (.i32 0)
          jvmHeap := {}
          heap := { st0.heap with overlayPlacedNodes := [rawBot, rawTop] } }
      let rawAct : PlacedNode :=
        { tag := "CellUniverseActionCard"
          boundsInRoot := LayoutRect.ofOriginSize
            { x := ovlBoundsU32ToInt ((c >>> 32).toUInt32 - ovlBoundsIntToU32 actionW),
              y := ovlBoundsU32ToInt (c.toUInt32 - ovlBoundsIntToU32 actionH) }
            { width := ovlBoundsU32ToInt (ovlBoundsIntToU32 actionW), height := ovlBoundsU32ToInt (ovlBoundsIntToU32 actionH) }
          zIndex := 0, children := [] }
      have hRawEq : [rawTop, rawBot, rawInfo, rawAct] =
          [ { tag := "TopInsets"
              boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 }
                { width := windowW, height := topInset }
              zIndex := 0, children := [] },
            { tag := "BottomInsets"
              boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := windowH - bottomInset }
                { width := windowW, height := bottomInset }
              zIndex := 0, children := [] },
            { tag := "CellUniverseInfoCard"
              boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 }
                { width := infoW, height := infoH }
              zIndex := 0, children := [] },
            { tag := "CellUniverseActionCard"
              boundsInRoot := LayoutRect.ofOriginSize
                { x := if true then windowW - actionW else (windowW - actionW) / 2,
                  y := windowH - actionH }
                { width := actionW, height := actionH }
              zIndex := 0, children := [] } ] := by
        simp only [rawTop, rawBot, rawInfo, rawAct, c, hMaxW, hMaxH, h0U, hWinW, hTopH, hBotH,
          hInfoW, hInfoH, hActW, hActH, hBotY, hActY, hActXWide, ↓reduceIte]
      rw [← hRawEq]
      apply Jvm.runJvmRes_exists_of_proj ovlBoundsHooks1 260 prog st0 (.ext .unitObj)
        (fun s => s.heap.overlayPlacedNodes.reverse) [rawTop, rawBot, rawInfo, rawAct] rfl
      have hStep40 :
          Jvm.stepFastN ovlBoundsHooks1 40 260 prog 0 prog st0 =
            some (220, 40, prog.drop 40, st40) := by
        jvm_rfl
      rw [Jvm.runJvmResFast_of_stepFastN ovlBoundsHooks1 40 260 prog 0 prog st0 220 40 (prog.drop 40) st40 hStep40]
      have hDrop40 : prog.drop 40 = .if_icmpgt 46 :: prog.drop 41 := rfl
      rw [hDrop40, ovlBounds_runJvmResFast_if_icmpgt_fallthrough (h := hNotGt)]
      jvm_rfl
  rcases hMeasure with ⟨measureEndSt, hmEq⟩
  rcases hPlace with ⟨placeEndSt, hpEq, hNodes⟩
  let tree := ovlBoundsOverlayPlacedTree (ovlBoundsIntToU32 windowW) (ovlBoundsIntToU32 windowH) placeEndSt.heap
  let infoB := LayoutRect.ofOriginSize { x := 0, y := 0 } { width := infoW, height := infoH }
  let actB := LayoutRect.ofOriginSize
    { x := if wide then windowW - actionW else (windowW - actionW) / 2,
      y := windowH - actionH }
    { width := actionW, height := actionH }
  refine ⟨measureEndSt, placeEndSt, tree, infoB, actB, hmEq, hpEq, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp only [tree, ovlBoundsOverlayPlacedTree,
      ovlBounds_u32ToInt_ofInt windowW h0W hWlt, ovlBounds_u32ToInt_ofInt windowH h0H hHlt]
  · exact hNodes
  · simp only [tree, ovlBoundsOverlayPlacedTree, hNodes, PlacedNode.findByTag?, PlacedNode.findByTag?.go]
    rfl
  · simp only [tree, ovlBoundsOverlayPlacedTree, hNodes, PlacedNode.findByTag?, PlacedNode.findByTag?.go]
    rfl

/-- **(1a) HUD Non-Overlap (`overlay_hud_cards_disjoint`)**:
    Whenever `InteractiveCellUniverseOverlay`'s cards fit vertically
    (`infoH + actionH + topInset + bottomInset ≤ windowH`, with non-negative dimensions &
    `infoW ≤ windowW`, `actionW ≤ windowW`), the real lifted measure & placement bytecode produces
    `infoCardBounds` and `actionCardBounds` satisfying `infoCardBounds.bottom ≤ actionCardBounds.top`
    and `infoCardBounds.disjoint actionCardBounds`. -/
theorem overlay_hud_cards_disjoint
    (windowW windowH topInset bottomInset infoW infoH actionW actionH : Int)
    (wide : Bool)
    (h0W : 0 ≤ windowW) (h0H : 0 ≤ windowH)
    (h0T : 0 ≤ topInset) (h0B : 0 ≤ bottomInset)
    (h0IW : 0 ≤ infoW) (h0IH : 0 ≤ infoH)
    (h0AW : 0 ≤ actionW) (h0AH : 0 ≤ actionH)
    (hWlt : windowW < ovlBoundsI32Limit) (hHlt : windowH < ovlBoundsI32Limit)
    (hIW : infoW ≤ windowW) (hAW : actionW ≤ windowW)
    (hFit : infoH + actionH + topInset + bottomInset ≤ windowH) :
    let cap := ovlBoundsOverlayCaptured windowW windowH topInset bottomInset infoW infoH actionW actionH wide
    ∃ measureEndSt placeEndSt overlayTree infoCardBounds actionCardBounds,
      Jvm.runJvmRes ovlBoundsBaseHooks 80
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_prog
        (ovlBoundsOverlayMeasureInit windowW windowH topInset bottomInset infoW infoH actionW actionH wide) =
        some (.ext (.measureResult (ovlBoundsIntToU32 windowW) (ovlBoundsIntToU32 windowH) (.overlay cap)),
          measureEndSt) ∧
      Jvm.runJvmRes ovlBoundsHooks1 260
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_3p2s80s_lambda_0_prog
        (ovlBoundsOverlayPlaceInit cap) =
        some (.ext .unitObj, placeEndSt) ∧
      overlayTree = ovlBoundsOverlayPlacedTree (ovlBoundsIntToU32 windowW) (ovlBoundsIntToU32 windowH) placeEndSt.heap ∧
      (overlayTree.findByTag? "CellUniverseInfoCard").map PlacedNode.boundsInRoot = some infoCardBounds ∧
      (overlayTree.findByTag? "CellUniverseActionCard").map PlacedNode.boundsInRoot = some actionCardBounds ∧
      infoCardBounds.bottom ≤ actionCardBounds.top ∧
      infoCardBounds.disjoint actionCardBounds := by
  rcases overlay_bytecode_placedTree_exec windowW windowH topInset bottomInset infoW infoH actionW actionH wide
      h0W h0H h0T h0B h0IW h0IH h0AW h0AH hWlt hHlt hIW hAW hFit with
    ⟨mSt, pSt, tree, infoB, actB, hm, hp, htree, _, _, hfindI, hfindA, hinfoEq, hactEq⟩
  refine ⟨mSt, pSt, tree, infoB, actB, hm, hp, htree, hfindI, hfindA, ?_, ?_⟩
  · rw [hinfoEq, hactEq]
    unfold LayoutRect.ofOriginSize
    dsimp only
    omega
  · rw [hinfoEq, hactEq]
    unfold LayoutRect.disjoint LayoutRect.ofOriginSize
    dsimp only
    right; right; left
    omega

/-- **(1b) Strict Screen Containment (`overlay_hud_cards_in_screen`)**:
    Under the real lifted measure & placement bytecode of `InteractiveCellUniverseOverlay$1$1`,
    both `infoCardBounds` and `actionCardBounds` are strictly `containedIn` the screen
    `[0, windowW) × [0, windowH)` for both compact and wide layouts. -/
theorem overlay_hud_cards_in_screen
    (windowW windowH topInset bottomInset infoW infoH actionW actionH : Int)
    (wide : Bool)
    (h0W : 0 ≤ windowW) (h0H : 0 ≤ windowH)
    (h0T : 0 ≤ topInset) (h0B : 0 ≤ bottomInset)
    (h0IW : 0 ≤ infoW) (h0IH : 0 ≤ infoH)
    (h0AW : 0 ≤ actionW) (h0AH : 0 ≤ actionH)
    (hWlt : windowW < ovlBoundsI32Limit) (hHlt : windowH < ovlBoundsI32Limit)
    (hIW : infoW ≤ windowW) (hAW : actionW ≤ windowW)
    (hFit : infoH + actionH + topInset + bottomInset ≤ windowH) :
    let cap := ovlBoundsOverlayCaptured windowW windowH topInset bottomInset infoW infoH actionW actionH wide
    let screenRect := LayoutRect.ofOriginSize { x := 0, y := 0 } { width := windowW, height := windowH }
    ∃ measureEndSt placeEndSt overlayTree infoCardBounds actionCardBounds,
      Jvm.runJvmRes ovlBoundsBaseHooks 80
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_prog
        (ovlBoundsOverlayMeasureInit windowW windowH topInset bottomInset infoW infoH actionW actionH wide) =
        some (.ext (.measureResult (ovlBoundsIntToU32 windowW) (ovlBoundsIntToU32 windowH) (.overlay cap)),
          measureEndSt) ∧
      Jvm.runJvmRes ovlBoundsHooks1 260
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_3p2s80s_lambda_0_prog
        (ovlBoundsOverlayPlaceInit cap) =
        some (.ext .unitObj, placeEndSt) ∧
      overlayTree = ovlBoundsOverlayPlacedTree (ovlBoundsIntToU32 windowW) (ovlBoundsIntToU32 windowH) placeEndSt.heap ∧
      overlayTree.boundsInRoot = screenRect ∧
      (overlayTree.findByTag? "CellUniverseInfoCard").map PlacedNode.boundsInRoot = some infoCardBounds ∧
      (overlayTree.findByTag? "CellUniverseActionCard").map PlacedNode.boundsInRoot = some actionCardBounds ∧
      infoCardBounds.containedIn screenRect ∧
      actionCardBounds.containedIn screenRect := by
  rcases overlay_bytecode_placedTree_exec windowW windowH topInset bottomInset infoW infoH actionW actionH wide
      h0W h0H h0T h0B h0IW h0IH h0AW h0AH hWlt hHlt hIW hAW hFit with
    ⟨mSt, pSt, tree, infoB, actB, hm, hp, htree, hrootB, _, hfindI, hfindA, hinfoEq, hactEq⟩
  refine ⟨mSt, pSt, tree, infoB, actB, hm, hp, htree, hrootB, hfindI, hfindA, ?_, ?_⟩
  · rw [hinfoEq]
    unfold LayoutRect.containedIn LayoutRect.ofOriginSize
    dsimp only
    omega
  · rw [hactEq]
    unfold LayoutRect.containedIn LayoutRect.ofOriginSize
    cases wide <;> dsimp only <;> omega

/-- **(1c) Hit-Test Routing (`overlay_hitTest_routes_info_and_action`)**:
    On the `PlacedNode` tree emitted by the real lifted `InteractiveCellUniverseOverlay$1$1`
    measure & placement bytecode, tapping any point `(x, y)` inside `infoCardBounds` hits
    `"CellUniverseInfoCard"`, tapping any point inside `actionCardBounds` hits
    `"CellUniverseActionCard"`, and no screen point hits both. -/
theorem overlay_hitTest_routes_info_and_action
    (windowW windowH topInset bottomInset infoW infoH actionW actionH : Int)
    (wide : Bool)
    (h0W : 0 ≤ windowW) (h0H : 0 ≤ windowH)
    (h0T : 0 ≤ topInset) (h0B : 0 ≤ bottomInset)
    (h0IW : 0 ≤ infoW) (h0IH : 0 ≤ infoH)
    (h0AW : 0 ≤ actionW) (h0AH : 0 ≤ actionH)
    (hWlt : windowW < ovlBoundsI32Limit) (hHlt : windowH < ovlBoundsI32Limit)
    (hIW : infoW ≤ windowW) (hAW : actionW ≤ windowW)
    (hFit : infoH + actionH + topInset + bottomInset ≤ windowH) :
    let cap := ovlBoundsOverlayCaptured windowW windowH topInset bottomInset infoW infoH actionW actionH wide
    ∃ measureEndSt placeEndSt overlayTree infoCardBounds actionCardBounds,
      Jvm.runJvmRes ovlBoundsBaseHooks 80
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_prog
        (ovlBoundsOverlayMeasureInit windowW windowH topInset bottomInset infoW infoH actionW actionH wide) =
        some (.ext (.measureResult (ovlBoundsIntToU32 windowW) (ovlBoundsIntToU32 windowH) (.overlay cap)),
          measureEndSt) ∧
      Jvm.runJvmRes ovlBoundsHooks1 260
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_3p2s80s_lambda_0_prog
        (ovlBoundsOverlayPlaceInit cap) =
        some (.ext .unitObj, placeEndSt) ∧
      overlayTree = ovlBoundsOverlayPlacedTree (ovlBoundsIntToU32 windowW) (ovlBoundsIntToU32 windowH) placeEndSt.heap ∧
      (overlayTree.findByTag? "CellUniverseInfoCard").map PlacedNode.boundsInRoot = some infoCardBounds ∧
      (overlayTree.findByTag? "CellUniverseActionCard").map PlacedNode.boundsInRoot = some actionCardBounds ∧
      (∀ x y : Int, infoCardBounds.containsPoint x y → hitTest x y overlayTree = some "CellUniverseInfoCard") ∧
      (∀ x y : Int, actionCardBounds.containsPoint x y → hitTest x y overlayTree = some "CellUniverseActionCard") ∧
      (∀ x y : Int, ¬(infoCardBounds.containsPoint x y ∧ actionCardBounds.containsPoint x y)) := by
  rcases overlay_bytecode_placedTree_exec windowW windowH topInset bottomInset infoW infoH actionW actionH wide
      h0W h0H h0T h0B h0IW h0IH h0AW h0AH hWlt hHlt hIW hAW hFit with
    ⟨mSt, pSt, tree, infoB, actB, hm, hp, htree, hrootB, hKids, hfindI, hfindA, hinfoEq, hactEq⟩
  have hDisj : infoB.disjoint actB := by
    rw [hinfoEq, hactEq]
    unfold LayoutRect.disjoint LayoutRect.ofOriginSize
    dsimp only
    right; right; left
    omega
  have hInfoSub : infoB.containedIn tree.boundsInRoot := by
    rw [hrootB, hinfoEq]
    unfold LayoutRect.containedIn LayoutRect.ofOriginSize
    dsimp only
    omega
  have hActSub : actB.containedIn tree.boundsInRoot := by
    rw [hrootB, hactEq]
    unfold LayoutRect.containedIn LayoutRect.ofOriginSize
    cases wide <;> dsimp only <;> omega
  let topN : PlacedNode :=
    { tag := "TopInsets"
      boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 } { width := windowW, height := topInset }
      zIndex := 0, children := [] }
  let botN : PlacedNode :=
    { tag := "BottomInsets"
      boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := windowH - bottomInset }
        { width := windowW, height := bottomInset }
      zIndex := 0, children := [] }
  have hHitChildStep : ∀ (n : PlacedNode) (x y : Int) (best : Option (Int × String)),
      n.zIndex = 0 →
      (best = none ∨ ∃ s, best = some (0, s)) →
      let res :=
        match hitTest x y n with
        | some hitTag =>
          match best with
          | none => some (n.zIndex, hitTag)
          | some (bz, _) => if bz ≤ n.zIndex then some (n.zIndex, hitTag) else best
        | none => best
      res = none ∨ ∃ s, res = some (0, s) := by
    intro n x y best hnZ hBest
    dsimp only
    cases hitTest x y n with
    | none => exact hBest
    | some t =>
      rcases hBest with rfl | ⟨s, rfl⟩
      · right; exact ⟨t, by simp [hnZ]⟩
      · right; exact ⟨t, by simp [hnZ]⟩
  have hHitStepEq : ∀ (x y : Int) (best : Option (Int × String)) (c : PlacedNode) (cs : List PlacedNode),
      hitTestChildren x y best (c :: cs) =
      hitTestChildren x y
        (match hitTest x y c with
         | some hitTag =>
           match best with
           | none => some (c.zIndex, hitTag)
           | some (bz, _) => if bz ≤ c.zIndex then some (c.zIndex, hitTag) else best
         | none => best)
        cs := fun _ _ _ _ _ => rfl
  refine ⟨mSt, pSt, tree, infoB, actB, hm, hp, htree, hfindI, hfindA, ?_, ?_, ?_⟩
  · intro x y hPtInfo
    have hPtRoot : tree.boundsInRoot.containsPoint x y :=
      containedIn_containsPoint infoB tree.boundsInRoot hInfoSub x y hPtInfo
    have hNotAct : ¬ actB.containsPoint x y := fun hPtAct =>
      disjoint_no_shared_point infoB actB hDisj x y ⟨hPtInfo, hPtAct⟩
    have hRootBool : tree.boundsInRoot.containsPointBool x y = true :=
      (containsPointBool_eq_true_iff _ _ _).mpr hPtRoot
    have hInfoBool : infoB.containsPointBool x y = true :=
      (containsPointBool_eq_true_iff _ _ _).mpr hPtInfo
    have hActBool : actB.containsPointBool x y = false := by
      cases h : actB.containsPointBool x y with
      | false => rfl
      | true => exact False.elim (hNotAct ((containsPointBool_eq_true_iff _ _ _).mp h))
    have hHitInfo :
        hitTest x y { tag := "CellUniverseInfoCard", boundsInRoot := infoB, zIndex := 0, children := [] } =
          some "CellUniverseInfoCard" := by
      simp [hitTest, hInfoBool, hitTestChildren]
    have hHitAct :
        hitTest x y { tag := "CellUniverseActionCard", boundsInRoot := actB, zIndex := 0, children := [] } =
          none := by
      simp [hitTest, hActBool]
    cases tree with
    | mk rtag rbounds rz rchildren =>
      dsimp only at hKids hRootBool
      rw [hKids]
      change (if !rbounds.containsPointBool x y then none else
        match hitTestChildren x y none
          [topN, botN,
           { tag := "CellUniverseInfoCard", boundsInRoot := infoB, zIndex := 0, children := [] },
           { tag := "CellUniverseActionCard", boundsInRoot := actB, zIndex := 0, children := [] }] with
        | some (_, hitTag) => some hitTag
        | none => some rtag) = some "CellUniverseInfoCard"
      rw [hRootBool]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hHitStepEq, hHitStepEq]
      have h1 := hHitChildStep topN x y none rfl (Or.inl rfl)
      have h2 := hHitChildStep botN x y _ rfl h1
      rcases h2 with h2Eq | ⟨s, h2Eq⟩
      · rw [h2Eq, hHitStepEq, hHitInfo, hHitStepEq, hHitAct]
        rfl
      · rw [h2Eq, hHitStepEq, hHitInfo]
        simp only [Int.le_refl, ↓reduceIte]
        rw [hHitStepEq, hHitAct]
        rfl
  · intro x y hPtAct
    have hPtRoot : tree.boundsInRoot.containsPoint x y :=
      containedIn_containsPoint actB tree.boundsInRoot hActSub x y hPtAct
    have hRootBool : tree.boundsInRoot.containsPointBool x y = true :=
      (containsPointBool_eq_true_iff _ _ _).mpr hPtRoot
    have hActBool : actB.containsPointBool x y = true :=
      (containsPointBool_eq_true_iff _ _ _).mpr hPtAct
    have hHitAct :
        hitTest x y { tag := "CellUniverseActionCard", boundsInRoot := actB, zIndex := 0, children := [] } =
          some "CellUniverseActionCard" := by
      simp [hitTest, hActBool, hitTestChildren]
    cases tree with
    | mk rtag rbounds rz rchildren =>
      dsimp only at hKids hRootBool
      rw [hKids]
      change (if !rbounds.containsPointBool x y then none else
        match hitTestChildren x y none
          [topN, botN,
           { tag := "CellUniverseInfoCard", boundsInRoot := infoB, zIndex := 0, children := [] },
           { tag := "CellUniverseActionCard", boundsInRoot := actB, zIndex := 0, children := [] }] with
        | some (_, hitTag) => some hitTag
        | none => some rtag) = some "CellUniverseActionCard"
      rw [hRootBool]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hHitStepEq, hHitStepEq, hHitStepEq]
      have h1 := hHitChildStep topN x y none rfl (Or.inl rfl)
      have h2 := hHitChildStep botN x y _ rfl h1
      have h3 := hHitChildStep
        { tag := "CellUniverseInfoCard", boundsInRoot := infoB, zIndex := 0, children := [] }
        x y _ rfl h2
      rcases h3 with h3Eq | ⟨s, h3Eq⟩
      · rw [h3Eq, hHitStepEq, hHitAct]
        rfl
      · rw [h3Eq, hHitStepEq, hHitAct]
        simp only [Int.le_refl, ↓reduceIte]
        rfl
  · intro x y
    exact disjoint_no_shared_point infoB actB hDisj x y

/-- **(1d) Parametric Text Metrics (`overlay_parametricText_fits_in_cards`)**:
    For ANY `TextMetricsOracle` satisfying `ValidTextMetrics oracle minLineHeight`, ANY string
    `text`, ANY `LayoutDir` (`ltr` / `rtl`), and ANY `Alignment2D`, text content laid out inside
    `CellUniverseInfoCard` (via `ComposeJvm.Layout.layoutNode`) and placed at the root origin
    produced by the real lifted `InteractiveCellUniverseOverlay$1$1` measure & placement bytecode
    stays strictly bounded within `infoCardBounds`, within the screen, and disjoint from
    `actionCardBounds`. -/
theorem overlay_parametricText_fits_in_cards
    (oracle : TextMetricsOracle) (minLineHeight : Int)
    (hValid : ValidTextMetrics oracle minLineHeight)
    (text : String) (dir : LayoutDir) (alignment : Alignment2D)
    (windowW windowH topInset bottomInset infoW infoH actionW actionH : Int)
    (wide : Bool)
    (h0W : 0 ≤ windowW) (h0H : 0 ≤ windowH)
    (h0T : 0 ≤ topInset) (h0B : 0 ≤ bottomInset)
    (h0IW : 0 ≤ infoW) (h0IH : 0 ≤ infoH)
    (h0AW : 0 ≤ actionW) (h0AH : 0 ≤ actionH)
    (hWlt : windowW < ovlBoundsI32Limit) (hHlt : windowH < ovlBoundsI32Limit)
    (hIW : infoW ≤ windowW) (hAW : actionW ≤ windowW)
    (hFit : infoH + actionH + topInset + bottomInset ≤ windowH) :
    let cap := ovlBoundsOverlayCaptured windowW windowH topInset bottomInset infoW infoH actionW actionH wide
    let screenRect := LayoutRect.ofOriginSize { x := 0, y := 0 } { width := windowW, height := windowH }
    let cardContentNode : LayoutNode :=
      .container "CellUniverseInfoCardContent" (.box alignment)
        [.textLeaf "InfoCardText" text 0 []] 0 []
    ∃ measureEndSt placeEndSt overlayTree infoCardBounds actionCardBounds placedCard placedText,
      Jvm.runJvmRes ovlBoundsBaseHooks 80
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_prog
        (ovlBoundsOverlayMeasureInit windowW windowH topInset bottomInset infoW infoH actionW actionH wide) =
        some (.ext (.measureResult (ovlBoundsIntToU32 windowW) (ovlBoundsIntToU32 windowH) (.overlay cap)),
          measureEndSt) ∧
      Jvm.runJvmRes ovlBoundsHooks1 260
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_3p2s80s_lambda_0_prog
        (ovlBoundsOverlayPlaceInit cap) =
        some (.ext .unitObj, placeEndSt) ∧
      overlayTree = ovlBoundsOverlayPlacedTree (ovlBoundsIntToU32 windowW) (ovlBoundsIntToU32 windowH) placeEndSt.heap ∧
      (overlayTree.findByTag? "CellUniverseInfoCard").map PlacedNode.boundsInRoot = some infoCardBounds ∧
      (overlayTree.findByTag? "CellUniverseActionCard").map PlacedNode.boundsInRoot = some actionCardBounds ∧
      placedCard =
        (layoutNode oracle dir (Constraints.fixed infoCardBounds.width infoCardBounds.height) cardContentNode).translate
          { x := infoCardBounds.left, y := infoCardBounds.top } ∧
      placedCard.findByTag? "InfoCardText" = some placedText ∧
      placedText.boundsInRoot.containedIn infoCardBounds ∧
      placedText.boundsInRoot.containedIn screenRect ∧
      placedText.boundsInRoot.disjoint actionCardBounds := by
  rcases overlay_bytecode_placedTree_exec windowW windowH topInset bottomInset infoW infoH actionW actionH wide
      h0W h0H h0T h0B h0IW h0IH h0AW h0AH hWlt hHlt hIW hAW hFit with
    ⟨mSt, pSt, tree, infoB, actB, hm, hp, htree, _, _, hfindI, hfindA, hinfoEq, hactEq⟩
  let cardContentNode : LayoutNode :=
    .container "CellUniverseInfoCardContent" (.box alignment)
      [.textLeaf "InfoCardText" text 0 []] 0 []
  let placedCard :=
    (layoutNode oracle dir (Constraints.fixed infoB.width infoB.height) cardContentNode).translate
      { x := infoB.left, y := infoB.top }
  let looseC : Constraints :=
    { minWidth := 0, maxWidth := infoW, minHeight := 0, maxHeight := infoH }
  have hLooseWf : looseC.WellFormed := ⟨Int.le_refl 0, h0IW, Int.le_refl 0, h0IH⟩
  let rawSz := oracle.measure text (max 0 infoW)
  let textSz := looseC.constrain rawSz
  have _hRawW0 : 0 ≤ rawSz.width := hValid.width_nonneg text (max 0 infoW) (by omega)
  have _hRawH0 : 0 ≤ rawSz.height := hValid.height_nonneg text (max 0 infoW) (by omega)
  have hTextWB : 0 ≤ textSz.width ∧ textSz.width ≤ infoW :=
    constrainWidth_bounds looseC hLooseWf rawSz.width
  have hTextHB : 0 ≤ textSz.height ∧ textSz.height ≤ infoH :=
    constrainHeight_bounds looseC hLooseWf rawSz.height
  let cardSz : LayoutSize := { width := infoW, height := infoH }
  let alignOff := align2D alignment textSz cardSz dir
  let placedText : PlacedNode :=
    { tag := "InfoCardText"
      boundsInRoot := LayoutRect.ofOriginSize alignOff textSz
      zIndex := 0
      children := [] }
  have hCardEq : placedCard =
      { tag := "CellUniverseInfoCardContent"
        boundsInRoot := infoB
        zIndex := 0
        children := [placedText] } := by
    have hMaxW :
        max infoW (min infoW (max 0 (max 0 (min infoW (oracle.measure text (max 0 infoW)).width)))) = infoW := by
      omega
    have hMaxH :
        max infoH (min infoH (max 0 (max 0 (min infoH (oracle.measure text (max 0 infoW)).height)))) = infoH := by
      omega
    simp only [placedCard, cardContentNode, layoutNode, layoutWithMods, layoutBoxChildren,
      List.foldl, List.map, Constraints.fixed, Constraints.constrain, Constraints.constrainWidth,
      Constraints.constrainHeight, PlacedNode.translate, LayoutRect.ofOriginSize,
      LayoutRect.width, LayoutRect.height, hinfoEq, placedText, alignOff, cardSz, textSz, rawSz, looseC,
      Int.sub_zero, Int.zero_add, Int.add_zero, hMaxW, hMaxH]
    simp only [Int.add_comm]
  have hFindText : placedCard.findByTag? "InfoCardText" = some placedText := by
    rw [hCardEq]
    simp only [PlacedNode.findByTag?, PlacedNode.findByTag?.go]
    rfl
  have hTextInInfo : placedText.boundsInRoot.containedIn infoB := by
    rw [hinfoEq]
    exact box_align_in_bounds alignment textSz cardSz dir hTextWB.1 hTextHB.1 hTextWB.2 hTextHB.2
  have hInfoInScreen : infoB.containedIn
      (LayoutRect.ofOriginSize { x := 0, y := 0 } { width := windowW, height := windowH }) := by
    rw [hinfoEq]
    unfold LayoutRect.containedIn LayoutRect.ofOriginSize
    dsimp only
    omega
  have hTextInScreen : placedText.boundsInRoot.containedIn
      (LayoutRect.ofOriginSize { x := 0, y := 0 } { width := windowW, height := windowH }) :=
    containedIn_trans _ _ _ hTextInInfo hInfoInScreen
  have hTextDisjAct : placedText.boundsInRoot.disjoint actB := by
    rcases hTextInInfo with ⟨_, _, _, hBotLe⟩
    rw [hinfoEq] at hBotLe
    rw [hactEq]
    unfold LayoutRect.disjoint LayoutRect.ofOriginSize at *
    dsimp only at *
    right; right; left
    omega
  refine ⟨mSt, pSt, tree, infoB, actB, placedCard, placedText,
    hm, hp, htree, hfindI, hfindA, rfl, hFindText, hTextInInfo, hTextInScreen, hTextDisjAct⟩

/-! ### Part 2: `CellUniverseActionCardKt$CellUniverseActionCard$4$1$2$1` -/

/-- Initial JVM state for executing `CellUniverseActionCard$4$1$2$1.measure`. -/
def ovlBoundsActionCardMeasureInit
    (constraints : UInt64) (rowW rowH navW navH : Int) : OvlBoundsState :=
  let jh : Jvm.JvmHeap OvlBoundsExt :=
    { objects := #[.instance ovlBoundsClsActionCardMeasure []] }
  let hp : OvlBoundsHeap :=
    { actionCardSize := fun t _ =>
        match t with
        | .actionControlRow => (ovlBoundsIntToU32 rowW, ovlBoundsIntToU32 rowH)
        | .navContainer => (ovlBoundsIntToU32 navW, ovlBoundsIntToU32 navH) }
  ovlBoundsInit
    [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext .actionCardMeasurableMap), (3, .i64 constraints)]
    hp jh

/-- Expected captured placement-lambda arguments produced by `CellUniverseActionCard$4$1$2$1.measure`. -/
def ovlBoundsActionCardCaptured (rowW rowH navW navH : Int) : OvlBoundsActionCardPlaceCapture :=
  let rW := ovlBoundsIntToU32 rowW
  let nW := ovlBoundsIntToU32 navW
  { rowW := rW
    rowH := ovlBoundsIntToU32 rowH
    navW := nW
    navH := ovlBoundsIntToU32 navH
    totalW := ovlBoundsSignedMax32 rW nW }

/-- Initial JVM state for executing `CellUniverseActionCard$4$1$2$1.measure_3p2s80s$lambda$0`
    on the exact captured payload returned by `_measure_prog`. -/
def ovlBoundsActionCardPlaceInit (cap : OvlBoundsActionCardPlaceCapture) : OvlBoundsState :=
  let hp : OvlBoundsHeap := { actionCardPlacedNodes := [] }
  ovlBoundsInit
    [(0, .ext (.actionCardPlaceable .actionControlRow cap.rowW cap.rowH)),
     (1, .ext (.actionCardPlaceable .navContainer cap.navW cap.navH)),
     (2, .i32 cap.totalW),
     (3, .ext .placementScope)]
    hp {}

/-- Build the `PlacedNode` tree of `CellUniverseActionCard` from the real JVM measure result
    `(cardW, cardH)` and the `PlacedNode` list emitted by `placeRelative$default`. -/
def ovlBoundsActionCardPlacedTree (cardW cardH : UInt32) (hp : OvlBoundsHeap) : PlacedNode :=
  { tag := "CellUniverseActionCard"
    boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 }
      { width := ovlBoundsU32ToInt cardW, height := ovlBoundsU32ToInt cardH }
    zIndex := 0
    children := hp.actionCardPlacedNodes.reverse }

/-- Exact execution of BOTH `CellUniverseActionCard$4$1$2$1._measure_prog` and
    `_measure_3p2s80s_lambda_0_prog` for arbitrary non-negative child dimensions,
    extracting the exact `PlacedNode` tree, `actionControlRowBounds`, and `navContainerBounds`. -/
theorem actionCard_bytecode_placedTree_exec
    (constraints : UInt64) (rowW rowH navW navH : Int)
    (h0RW : 0 ≤ rowW) (h0RH : 0 ≤ rowH) (h0NW : 0 ≤ navW) (h0NH : 0 ≤ navH)
    (hRWlt : rowW < ovlBoundsI32Limit) (hNWlt : navW < ovlBoundsI32Limit)
    (hSumHlt : rowH + navH < ovlBoundsI32Limit) :
    let cap := ovlBoundsActionCardCaptured rowW rowH navW navH
    let cardW := ovlBoundsSignedMax32 (ovlBoundsIntToU32 rowW) (ovlBoundsIntToU32 navW)
    let cardH := ovlBoundsIntToU32 rowH + ovlBoundsIntToU32 navH
    ∃ measureEndSt placeEndSt cardTree actionControlRowBounds navContainerBounds,
      Jvm.runJvmRes ovlBoundsBaseHooks 80
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_prog
        (ovlBoundsActionCardMeasureInit constraints rowW rowH navW navH) =
        some (.ext (.measureResult cardW cardH (.actionCard cap)), measureEndSt) ∧
      Jvm.runJvmRes ovlBoundsBaseHooks 40
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_3p2s80s_lambda_0_prog
        (ovlBoundsActionCardPlaceInit cap) =
        some (.ext .unitObj, placeEndSt) ∧
      cardTree = ovlBoundsActionCardPlacedTree cardW cardH placeEndSt.heap ∧
      cardTree.boundsInRoot =
        LayoutRect.ofOriginSize { x := 0, y := 0 } { width := max rowW navW, height := rowH + navH } ∧
      (cardTree.findByTag? "ActionControlRow").map PlacedNode.boundsInRoot = some actionControlRowBounds ∧
      (cardTree.findByTag? "NavContainer").map PlacedNode.boundsInRoot = some navContainerBounds ∧
      actionControlRowBounds =
        LayoutRect.ofOriginSize { x := 0, y := 0 } { width := rowW, height := rowH } ∧
      navContainerBounds =
        LayoutRect.ofOriginSize { x := (max rowW navW - navW) / 2, y := rowH }
          { width := navW, height := navH } := by
  dsimp only
  have hMeasure :
      ∃ measureEndSt,
        Jvm.runJvmRes ovlBoundsBaseHooks 80
          CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_prog
          (ovlBoundsActionCardMeasureInit constraints rowW rowH navW navH) =
          some (.ext (.measureResult
            (ovlBoundsSignedMax32 (ovlBoundsIntToU32 rowW) (ovlBoundsIntToU32 navW))
            (ovlBoundsIntToU32 rowH + ovlBoundsIntToU32 navH)
            (.actionCard (ovlBoundsActionCardCaptured rowW rowH navW navH))), measureEndSt) := by
    exact Jvm.runJvmRes_exists_of_fast ovlBoundsBaseHooks 80 _ _ _ rfl (by jvm_rfl)
  have hCardWInt :
      ovlBoundsU32ToInt (ovlBoundsSignedMax32 (ovlBoundsIntToU32 rowW) (ovlBoundsIntToU32 navW)) =
      max rowW navW :=
    ovlBounds_signedMax32_toInt rowW navW h0RW h0NW hRWlt hNWlt
  have hCardHInt :
      ovlBoundsU32ToInt (ovlBoundsIntToU32 rowH + ovlBoundsIntToU32 navH) = rowH + navH :=
    ovlBounds_add_toInt rowH navH h0RH h0NH hSumHlt
  have hCardWU32 :
      ovlBoundsSignedMax32 (ovlBoundsIntToU32 rowW) (ovlBoundsIntToU32 navW) =
      ovlBoundsIntToU32 (max rowW navW) := by
    apply UInt32.eq_of_toBitVec_eq
    unfold ovlBoundsSignedMax32
    have hRWInt : (ovlBoundsIntToU32 rowW).toBitVec.toInt = rowW :=
      ovlBounds_u32ToInt_ofInt rowW h0RW hRWlt
    have hNWInt : (ovlBoundsIntToU32 navW).toBitVec.toInt = navW :=
      ovlBounds_u32ToInt_ofInt navW h0NW hNWlt
    rw [BitVec.slt_eq_decide, hRWInt, hNWInt]
    split <;> rename_i hlt
    · simp only [decide_eq_true_eq] at hlt
      have : max rowW navW = navW := by omega
      rw [this]
    · simp only [decide_eq_true_eq] at hlt
      have : max rowW navW = rowW := by omega
      rw [this]
  have hNavX :
      ovlBoundsU32ToInt
        (UInt32.ofBitVec
          ((ovlBoundsSignedMax32 (ovlBoundsIntToU32 rowW) (ovlBoundsIntToU32 navW) -
            ovlBoundsIntToU32 navW).toBitVec.sdiv (2 : UInt32).toBitVec)) =
      (max rowW navW - navW) / 2 := by
    rw [hCardWU32]
    exact ovlBounds_signedSdiv2_sub_toInt (max rowW navW) navW (by omega) h0NW (by omega) (by omega)
  have hPlace :
      ∃ placeEndSt,
        Jvm.runJvmRes ovlBoundsBaseHooks 40
          CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_3p2s80s_lambda_0_prog
          (ovlBoundsActionCardPlaceInit (ovlBoundsActionCardCaptured rowW rowH navW navH)) =
          some (.ext .unitObj, placeEndSt) ∧
        placeEndSt.heap.actionCardPlacedNodes.reverse =
          [ { tag := "ActionControlRow"
              boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 }
                { width := rowW, height := rowH }
              zIndex := 0, children := [] },
            { tag := "NavContainer"
              boundsInRoot := LayoutRect.ofOriginSize { x := (max rowW navW - navW) / 2, y := rowH }
                { width := navW, height := navH }
              zIndex := 0, children := [] } ] := by
    have h0U : ovlBoundsU32ToInt 0 = 0 := by decide
    have hRW : ovlBoundsU32ToInt (ovlBoundsIntToU32 rowW) = rowW :=
      ovlBounds_u32ToInt_ofInt rowW h0RW hRWlt
    have hRH : ovlBoundsU32ToInt (ovlBoundsIntToU32 rowH) = rowH :=
      ovlBounds_u32ToInt_ofInt rowH h0RH (by omega)
    have hNW : ovlBoundsU32ToInt (ovlBoundsIntToU32 navW) = navW :=
      ovlBounds_u32ToInt_ofInt navW h0NW hNWlt
    have hNH : ovlBoundsU32ToInt (ovlBoundsIntToU32 navH) = navH :=
      ovlBounds_u32ToInt_ofInt navH h0NH (by omega)
    let rawRow : PlacedNode :=
      { tag := "ActionControlRow"
        boundsInRoot := LayoutRect.ofOriginSize
          { x := ovlBoundsU32ToInt 0, y := ovlBoundsU32ToInt 0 }
          { width := ovlBoundsU32ToInt (ovlBoundsIntToU32 rowW), height := ovlBoundsU32ToInt (ovlBoundsIntToU32 rowH) }
        zIndex := 0, children := [] }
    let rawNav : PlacedNode :=
      { tag := "NavContainer"
        boundsInRoot := LayoutRect.ofOriginSize
          { x := ovlBoundsU32ToInt
              (UInt32.ofBitVec
                ((ovlBoundsSignedMax32 (ovlBoundsIntToU32 rowW) (ovlBoundsIntToU32 navW) -
                  ovlBoundsIntToU32 navW).toBitVec.sdiv (2 : UInt32).toBitVec)),
            y := ovlBoundsU32ToInt (ovlBoundsIntToU32 rowH) }
          { width := ovlBoundsU32ToInt (ovlBoundsIntToU32 navW), height := ovlBoundsU32ToInt (ovlBoundsIntToU32 navH) }
        zIndex := 0, children := [] }
    have hRawEq : [rawRow, rawNav] =
        [ { tag := "ActionControlRow"
            boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 }
              { width := rowW, height := rowH }
            zIndex := 0, children := [] },
          { tag := "NavContainer"
            boundsInRoot := LayoutRect.ofOriginSize { x := (max rowW navW - navW) / 2, y := rowH }
              { width := navW, height := navH }
            zIndex := 0, children := [] } ] := by
      simp only [rawRow, rawNav, h0U, hRW, hRH, hNW, hNH, hNavX]
    rw [← hRawEq]
    exact Jvm.runJvmRes_exists_of_proj ovlBoundsBaseHooks 40
      CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_3p2s80s_lambda_0_prog
      (ovlBoundsActionCardPlaceInit (ovlBoundsActionCardCaptured rowW rowH navW navH))
      (.ext .unitObj) (fun s => s.heap.actionCardPlacedNodes.reverse) [rawRow, rawNav] rfl (by jvm_rfl)
  rcases hMeasure with ⟨mSt, hmEq⟩
  rcases hPlace with ⟨pSt, hpEq, hNodes⟩
  let cardW := ovlBoundsSignedMax32 (ovlBoundsIntToU32 rowW) (ovlBoundsIntToU32 navW)
  let cardH := ovlBoundsIntToU32 rowH + ovlBoundsIntToU32 navH
  let tree := ovlBoundsActionCardPlacedTree cardW cardH pSt.heap
  let rowB := LayoutRect.ofOriginSize { x := 0, y := 0 } { width := rowW, height := rowH }
  let navB := LayoutRect.ofOriginSize { x := (max rowW navW - navW) / 2, y := rowH }
    { width := navW, height := navH }
  refine ⟨mSt, pSt, tree, rowB, navB, hmEq, hpEq, rfl, ?_, ?_, ?_, rfl, rfl⟩
  · simp only [tree, ovlBoundsActionCardPlacedTree, cardW, cardH, hCardWInt, hCardHInt]
  · simp only [tree, ovlBoundsActionCardPlacedTree, hNodes, PlacedNode.findByTag?, PlacedNode.findByTag?.go]
    rfl
  · simp only [tree, ovlBoundsActionCardPlacedTree, hNodes, PlacedNode.findByTag?, PlacedNode.findByTag?.go]
    rfl

/-- **(2a) Non-Overlap (`actionCard_controlRow_navContainer_disjoint`)**:
    Under the real lifted `CellUniverseActionCard$4$1$2$1` measure & placement bytecode,
    `actionControlRowBounds` and `navContainerBounds` are always strictly disjoint
    (`actionControlRowBounds.bottom ≤ navContainerBounds.top`). -/
theorem actionCard_controlRow_navContainer_disjoint
    (constraints : UInt64) (rowW rowH navW navH : Int)
    (h0RW : 0 ≤ rowW) (h0RH : 0 ≤ rowH) (h0NW : 0 ≤ navW) (h0NH : 0 ≤ navH)
    (hRWlt : rowW < ovlBoundsI32Limit) (hNWlt : navW < ovlBoundsI32Limit)
    (hSumHlt : rowH + navH < ovlBoundsI32Limit) :
    let cap := ovlBoundsActionCardCaptured rowW rowH navW navH
    let cardW := ovlBoundsSignedMax32 (ovlBoundsIntToU32 rowW) (ovlBoundsIntToU32 navW)
    let cardH := ovlBoundsIntToU32 rowH + ovlBoundsIntToU32 navH
    ∃ measureEndSt placeEndSt cardTree actionControlRowBounds navContainerBounds,
      Jvm.runJvmRes ovlBoundsBaseHooks 80
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_prog
        (ovlBoundsActionCardMeasureInit constraints rowW rowH navW navH) =
        some (.ext (.measureResult cardW cardH (.actionCard cap)), measureEndSt) ∧
      Jvm.runJvmRes ovlBoundsBaseHooks 40
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_3p2s80s_lambda_0_prog
        (ovlBoundsActionCardPlaceInit cap) =
        some (.ext .unitObj, placeEndSt) ∧
      cardTree = ovlBoundsActionCardPlacedTree cardW cardH placeEndSt.heap ∧
      (cardTree.findByTag? "ActionControlRow").map PlacedNode.boundsInRoot = some actionControlRowBounds ∧
      (cardTree.findByTag? "NavContainer").map PlacedNode.boundsInRoot = some navContainerBounds ∧
      actionControlRowBounds.bottom ≤ navContainerBounds.top ∧
      actionControlRowBounds.disjoint navContainerBounds := by
  rcases actionCard_bytecode_placedTree_exec constraints rowW rowH navW navH
      h0RW h0RH h0NW h0NH hRWlt hNWlt hSumHlt with
    ⟨mSt, pSt, tree, rowB, navB, hm, hp, htree, _, hfindR, hfindN, hrowEq, hnavEq⟩
  refine ⟨mSt, pSt, tree, rowB, navB, hm, hp, htree, hfindR, hfindN, ?_, ?_⟩
  · rw [hrowEq, hnavEq]
    unfold LayoutRect.ofOriginSize
    dsimp only
    omega
  · rw [hrowEq, hnavEq]
    have h := column_twoChildren_disjoint 0 rowW rowH ((max rowW navW - navW) / 2) navW navH 0 (Int.le_refl 0)
    simpa only [Int.add_zero] using h

/-- **(2b) Card Containment (`actionCard_children_in_card`)**:
    Under the real lifted `CellUniverseActionCard$4$1$2$1` measure & placement bytecode,
    both `actionControlRowBounds` and `navContainerBounds` are strictly `containedIn`
    the `CellUniverseActionCard` bounding box. -/
theorem actionCard_children_in_card
    (constraints : UInt64) (rowW rowH navW navH : Int)
    (h0RW : 0 ≤ rowW) (h0RH : 0 ≤ rowH) (h0NW : 0 ≤ navW) (h0NH : 0 ≤ navH)
    (hRWlt : rowW < ovlBoundsI32Limit) (hNWlt : navW < ovlBoundsI32Limit)
    (hSumHlt : rowH + navH < ovlBoundsI32Limit) :
    let cap := ovlBoundsActionCardCaptured rowW rowH navW navH
    let cardW := ovlBoundsSignedMax32 (ovlBoundsIntToU32 rowW) (ovlBoundsIntToU32 navW)
    let cardH := ovlBoundsIntToU32 rowH + ovlBoundsIntToU32 navH
    ∃ measureEndSt placeEndSt cardTree actionControlRowBounds navContainerBounds,
      Jvm.runJvmRes ovlBoundsBaseHooks 80
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_prog
        (ovlBoundsActionCardMeasureInit constraints rowW rowH navW navH) =
        some (.ext (.measureResult cardW cardH (.actionCard cap)), measureEndSt) ∧
      Jvm.runJvmRes ovlBoundsBaseHooks 40
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_3p2s80s_lambda_0_prog
        (ovlBoundsActionCardPlaceInit cap) =
        some (.ext .unitObj, placeEndSt) ∧
      cardTree = ovlBoundsActionCardPlacedTree cardW cardH placeEndSt.heap ∧
      (cardTree.findByTag? "ActionControlRow").map PlacedNode.boundsInRoot = some actionControlRowBounds ∧
      (cardTree.findByTag? "NavContainer").map PlacedNode.boundsInRoot = some navContainerBounds ∧
      actionControlRowBounds.containedIn cardTree.boundsInRoot ∧
      navContainerBounds.containedIn cardTree.boundsInRoot := by
  rcases actionCard_bytecode_placedTree_exec constraints rowW rowH navW navH
      h0RW h0RH h0NW h0NH hRWlt hNWlt hSumHlt with
    ⟨mSt, pSt, tree, rowB, navB, hm, hp, htree, hrootB, hfindR, hfindN, hrowEq, hnavEq⟩
  refine ⟨mSt, pSt, tree, rowB, navB, hm, hp, htree, hfindR, hfindN, ?_, ?_⟩
  · rw [hrowEq, hrootB]
    unfold LayoutRect.containedIn LayoutRect.ofOriginSize
    dsimp only
    omega
  · rw [hnavEq, hrootB]
    unfold LayoutRect.containedIn LayoutRect.ofOriginSize
    dsimp only
    omega

/-- **(2c) ≥48dp Touch-Target Guarantee (`actionCard_controlRow_meetsMinTouchTarget`)**:
    When `ActionControlRow` is measured with `width ≥ 48 * density` and `height ≥ 48 * density`,
    the placed `actionControlRowBounds` emitted by the real lifted `CellUniverseActionCard$4$1$2$1`
    measure & placement bytecode satisfies `actionControlRowBounds.meetsMinTouchTarget (48 * density)`. -/
theorem actionCard_controlRow_meetsMinTouchTarget
    (constraints : UInt64) (density rowW rowH navW navH : Int)
    (h0D : 0 ≤ density)
    (hRWmin : 48 * density ≤ rowW) (hRHmin : 48 * density ≤ rowH)
    (h0NW : 0 ≤ navW) (h0NH : 0 ≤ navH)
    (hRWlt : rowW < ovlBoundsI32Limit) (hNWlt : navW < ovlBoundsI32Limit)
    (hSumHlt : rowH + navH < ovlBoundsI32Limit) :
    let cap := ovlBoundsActionCardCaptured rowW rowH navW navH
    let cardW := ovlBoundsSignedMax32 (ovlBoundsIntToU32 rowW) (ovlBoundsIntToU32 navW)
    let cardH := ovlBoundsIntToU32 rowH + ovlBoundsIntToU32 navH
    ∃ measureEndSt placeEndSt cardTree actionControlRowBounds,
      Jvm.runJvmRes ovlBoundsBaseHooks 80
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_prog
        (ovlBoundsActionCardMeasureInit constraints rowW rowH navW navH) =
        some (.ext (.measureResult cardW cardH (.actionCard cap)), measureEndSt) ∧
      Jvm.runJvmRes ovlBoundsBaseHooks 40
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_3p2s80s_lambda_0_prog
        (ovlBoundsActionCardPlaceInit cap) =
        some (.ext .unitObj, placeEndSt) ∧
      cardTree = ovlBoundsActionCardPlacedTree cardW cardH placeEndSt.heap ∧
      (cardTree.findByTag? "ActionControlRow").map PlacedNode.boundsInRoot = some actionControlRowBounds ∧
      actionControlRowBounds.meetsMinTouchTarget (48 * density) := by
  have h0RW : 0 ≤ rowW := by omega
  have h0RH : 0 ≤ rowH := by omega
  rcases actionCard_bytecode_placedTree_exec constraints rowW rowH navW navH
      h0RW h0RH h0NW h0NH hRWlt hNWlt hSumHlt with
    ⟨mSt, pSt, tree, rowB, _navB, hm, hp, htree, _, hfindR, _, hrowEq, _⟩
  refine ⟨mSt, pSt, tree, rowB, hm, hp, htree, hfindR, ?_⟩
  rw [hrowEq]
  unfold LayoutRect.meetsMinTouchTarget LayoutRect.width LayoutRect.height LayoutRect.ofOriginSize
  dsimp only
  omega

end UiApp.KotlinJvmVerification

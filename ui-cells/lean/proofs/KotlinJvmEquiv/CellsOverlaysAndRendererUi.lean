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
import ComposeJvmSemantics
import KotlinJvmBytecode

namespace UiCells.KotlinJvmVerification
open UiCells.KotlinJvmBytecode
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- Renderer implementation chosen by `NonInteractableCells_skikoKt`. -/
inductive CellsRendererKind where
  | coil
  | sksl
  | canvas
  deriving DecidableEq, Repr, Inhabited

/-- Pure specification of desktop/skiko renderer selection:
    thumbnails always use `Coil`, non-thumbnails use `SKSL` unless `disableAGSL` is true (then `Canvas`). -/
def expectedCellsRenderer (disableAGSL isThumbnail : Bool) : CellsRendererKind :=
  if isThumbnail then .coil
  else if !disableAGSL then .sksl
  else .canvas

/-- Domain extension for `SelectingBoxKt` and `NonInteractableCells_skikoKt`.
    `imageLoader`, `prefsHolder`, and `gameState` carry concrete object identity IDs modeling
    reference-identity implementations (`RealImageLoader`, `LoadedComposeLifePreferencesHolder`,
    `MutableGameOfLifeStateImpl` / `ImmutableGameOfLifeState`, none of which override `Any.equals`);
    `cellWindow` models `value class CellWindow(val intRect: IntRect)` with its 4 `Int32` bounds. -/
inductive CellsOverlayUserExt where
  | imageLoader (id : Nat)
  | prefsHolder (id : Nat)
  | prefsObj
  | gameState (id : Nat)
  | cellWindow (left top right bottom : Int32)
  | shapeObj
  | implType (k : CellsRendererKind)
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap tracking `SelectingBox` draw call parameters (color, alpha, strokeWidth, intervals, phase)
    and `NonInteractableCells` renderer dispatch. -/
structure CellsOverlayUserHeap where
  disableAGSL : Bool := false
  rectColor : Option UInt64 := none
  rectAlpha : Option Float32 := none
  dashedColor : Option UInt64 := none
  dashedStrokeWidth : Option Float32 := none
  dashedIntervals : Option (List Float32) := none
  dashedPhase : Option Float32 := none
  dispatchedRenderer : Option CellsRendererKind := none
  deriving DecidableEq, Repr, Inhabited

abbrev CellsOverlayExt := ComposeExt CellsOverlayUserExt
abbrev CellsOverlayHeap := ComposeHeap CellsOverlayUserExt CellsOverlayUserHeap
abbrev CellsOverlayVal := Jvm.JvmVal CellsOverlayExt

def selBoxLam00Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectingBoxKt.SelectingBox_iJQMabo$lambda$0$0:(JLandroidx/compose/ui/graphics/drawscope/DrawScope;)Lkotlin/Unit;"

/-- Compose JVM hooks for `SelectingBoxKt` and `NonInteractableCells_skikoKt`:
    preserves `alpha` on `drawRect`, `strokeWidth`/`intervals`/`phase` on `drawSymmetricDashedRect`,
    renderer arguments (`scaledCellDpSize`, `pixelOffsetFromCenter`) on emitted renderer nodes,
    and exact `recomposeArgs`. -/
private def cellsOverlayDescArity (cls method desc : String) : Option Nat :=
  match method with
  | "<init>" | "endDefaults" | "endReplaceGroup" | "endRestartGroup" | "getDefaultsInvalid"
  | "getDisableAGSL" | "getEmpty" | "getPreferences" | "getSecondary-0d7_KjU"
  | "isTraceInProgress" | "rememberedValue" | "skipToGroupEnd" | "startDefaults"
  | "traceEventEnd" => some 0
  | "changed" | "changedInstance" | "constructor-impl" | "getCurrentShape"
  | "sourceInformationMarkerEnd" | "startReplaceGroup" | "startRestartGroup"
  | "throwNoWhenBranchMatchedException" | "toPx-0680j_4" | "updateChangedFlags"
  | "updateRememberedValue" | "updateScope" => some 1
  | "areEqual" | "checkNotNullParameter" | "getColorScheme" | "shouldExecute"
  | "sourceInformation" => some 2
  | "sourceInformationMarkerStart" => some 3
  | "Canvas" | "computeImplementationType" | "fillMaxSize$default"
  | "traceEventStart" => some 4
  | "SelectingBox-iJQMabo" => some 5
  | "drawSymmetricDashedRect-3IgeMak$default" => some 8
  | "CanvasNonInteractableCells-LZQHP4Q" | "SKSLNonInteractableCells-LZQHP4Q" => some 9
  | "CoilNonInteractableCells-UfhJqbk" | "drawRect-n-J9OG0$default" => some 10
  | "PlatformNonInteractableCells-eFsUips" => some 12
  | "LambdaMetafactory" =>
    if cls == "<invokedynamic-packed>" then
      match desc with
      | "(J)Lkotlin/jvm/functions/Function1;" => some 17
      | "(Landroidx/compose/ui/Modifier;JII)Lkotlin/jvm/functions/Function2;" => some 66
      | _ => some 178
    else none
  | _ => none

def cellsOverlayHooks
    (runComputeImpl : List CellsOverlayVal → Jvm.JvmHeap CellsOverlayExt → CellsOverlayHeap →
      Option (Option CellsOverlayVal × Jvm.JvmHeap CellsOverlayExt × CellsOverlayHeap) := fun _ _ _ => none) :
    Jvm.JvmHooks CellsOverlayExt CellsOverlayHeap :=
  mkComposeHooks
    (userEqualsModeled := fun
      | .implType _ | .cellWindow _ _ _ _
      | .imageLoader _ | .prefsHolder _ | .gameState _ => true
      | .prefsObj | .shapeObj => false)
    (userRefEq? := fun a b =>
      match a, b with
      | .implType k1, .implType k2 => some (k1 == k2)
      | .imageLoader i1, .imageLoader i2 => some (i1 == i2)
      | .prefsHolder i1, .prefsHolder i2 => some (i1 == i2)
      | .gameState i1, .gameState i2 => some (i1 == i2)
      | _, _ => none)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .implType _, "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType" => some (.ext (.user u))
      | _, _ => none)
    (descArity := cellsOverlayDescArity)
    (userGetStatic := fun _ cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType$Coil", "INSTANCE" =>
        some (.ext (.user (.implType .coil)))
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType$SKSL", "INSTANCE" =>
        some (.ext (.user (.implType .sksl)))
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType$Canvas", "INSTANCE" =>
        some (.ext (.user (.implType .canvas)))
      | _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "getPreferences",
          [.ext (.user (.prefsHolder _))] =>
        some (some (.ext (.user .prefsObj)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getDisableAGSL",
          [.ext (.user .prefsObj)] =>
        some (some (.i32 (if st.heap.user.disableAGSL then 1 else 0)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/ui/graphics/drawscope/DrawScope", "drawRect-n-J9OG0$default",
          [.ext .drawScope, .i64 color, _, _, .f32 alpha, _, _, _, .i32 defaultMask, marker] =>
        if !marker.isNull || (defaultMask &&& 1) != 0 then none
        else
          -- Bit 3 (8) selects default `alpha = 1.0f`.
          let effAlpha : Float32 := if (defaultMask &&& 8) != 0 then (1.0 : Float32) else alpha
          some (none, st.jvmHeap,
            { st.heap with user := { st.heap.user with rectColor := some color, rectAlpha := some effAlpha } })
      | "com/alexvanyo/composelife/ui/cells/DashedDrawingKt", "drawSymmetricDashedRect-3IgeMak$default",
          [.ext .drawScope, .i64 color, .f32 strokeW, .heapRef arrAddr, .f32 phase, _, .i32 defaultMask, marker] =>
        -- Bits 0..3 correspond to verified args (color, strokeWidth, intervals, phase).
        if !marker.isNull || (defaultMask &&& 15) != 0 then none
        else
          let intervals? : Option (List Float32) :=
            match st.jvmHeap.get? arrAddr with
            | some (.floatArray arr) => some arr.toList
            | _ => none
          match intervals? with
          | some ivs =>
            some (none, st.jvmHeap,
              { st.heap with
                user := { st.heap.user with
                  dashedColor := some color
                  dashedStrokeWidth := some strokeW
                  dashedIntervals := some ivs
                  dashedPhase := some phase } })
          | none => none
      | "com/alexvanyo/composelife/ui/cells/SelectingBoxKt", "SelectingBox-iJQMabo", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesKt", "getCurrentShape",
          [.ext (.user .prefsObj)] =>
        some (some (.ext (.user .shapeObj)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt", "computeImplementationType", args =>
        runComputeImpl args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt", "CoilNonInteractableCells-UfhJqbk",
          [.ext (.user (.imageLoader _)), .ext (.user (.gameState _)), .f32 dpSize,
           .ext (.user (.cellWindow _ _ _ _)), .ext (.user .shapeObj), .i64 pixelOff, modVal,
           .ext .composer, .i32 _, .i32 dfltMask] =>
        if (dfltMask &&& 31) != 0 then none
        else match extractDefaultedMods? dfltMask 32 modVal with
        | some ms =>
          let props := [("scaledCellDpSize", toString dpSize.toBits), ("pixelOffset", toString pixelOff)]
          some (none, st.jvmHeap,
            emitNode { st.heap with user := { st.heap.user with dispatchedRenderer := some .coil } }
              (.custom "CoilNonInteractableCells" props ms []))
        | none => none
      | "com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt", "SKSLNonInteractableCells-LZQHP4Q",
          [.ext (.user (.gameState _)), .f32 dpSize, .ext (.user (.cellWindow _ _ _ _)),
           .ext (.user .shapeObj), .i64 pixelOff, modVal, .ext .composer, .i32 _, .i32 dfltMask] =>
        if (dfltMask &&& 31) != 0 then none
        else match extractDefaultedMods? dfltMask 32 modVal with
        | some ms =>
          let props := [("scaledCellDpSize", toString dpSize.toBits), ("pixelOffset", toString pixelOff)]
          some (none, st.jvmHeap,
            emitNode { st.heap with user := { st.heap.user with dispatchedRenderer := some .sksl } }
              (.custom "SKSLNonInteractableCells" props ms []))
        | none => none
      | "com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt", "CanvasNonInteractableCells-LZQHP4Q",
          [.ext (.user (.gameState _)), .f32 dpSize, .ext (.user (.cellWindow _ _ _ _)),
           .ext (.user .shapeObj), .i64 pixelOff, modVal, .ext .composer, .i32 _, .i32 dfltMask] =>
        if (dfltMask &&& 31) != 0 then none
        else match extractDefaultedMods? dfltMask 32 modVal with
        | some ms =>
          let props := [("scaledCellDpSize", toString dpSize.toBits), ("pixelOffset", toString pixelOff)]
          some (none, st.jvmHeap,
            emitNode { st.heap with user := { st.heap.user with dispatchedRenderer := some .canvas } }
              (.custom "CanvasNonInteractableCells" props ms []))
        | none => none
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt", "PlatformNonInteractableCells-eFsUips", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | _, _, _ => none)

/-- Base hooks for `SelectingBox` and `computeImplementationType` leaf methods. -/
def cellsOverlayBaseHooks : Jvm.JvmHooks CellsOverlayExt CellsOverlayHeap :=
  cellsOverlayHooks

/-- Hooks for `PlatformNonInteractableCells` that execute lifted `computeImplementationType` bytecode directly. -/
def cellsOverlayPlatformHooks : Jvm.JvmHooks CellsOverlayExt CellsOverlayHeap :=
  cellsOverlayHooks (evalLiftedStatic cellsOverlayBaseHooks 60 NonInteractableCells_skikoKt_computeImplementationType_prog)

/-! ### `SelectingBoxKt` Theorems -/

private def runSelectingBoxCheck (useDefaultColor : Bool) (customColor : UInt64) :
    Option (Jvm.JvmVal CellsOverlayExt × List UiNode × Bool × Option (List (Jvm.JvmVal CellsOverlayExt))) :=
  let defMask : UInt32 := if useDefaultColor then 2 else 0
  match Jvm.runJvmResFast cellsOverlayBaseHooks 220 SelectingBoxKt_SelectingBox_prog 0
      SelectingBoxKt_SelectingBox_prog
      (initComposeState
        [(0, .ext (.modifier [])), (1, .i64 customColor),
         (3, .ext .composer), (4, .i32 0), (5, .i32 defMask)]) with
  | some (ret, endSt) =>
    some (ret, endSt.heap.rootNodes, endSt.heap.updateScopeLambda.isSome,
      endSt.heap.lambdas.findSome? fun (_, t, cs) => if t == selBoxLam00Sig then some cs else none)
  | none => none

/-- `SelectingBox` emits a `fillMaxSize` `Canvas`, captures the resolved `selectionColor`
    (`MaterialTheme.colorScheme.secondary` when defaulted, else symbolic `customColor`) into its `onDraw` closure,
    and registers an `updateScope` recomposition lambda. -/
theorem selectingBox_ui_tree_equiv (useDefaultColor : Bool) (customColor : UInt64) :
    let defMask : UInt32 := if useDefaultColor then 2 else 0
    let expectedColor : UInt64 := if useDefaultColor then 0xFF625B7100000000 else customColor
    ∃ endSt,
      Jvm.runJvmRes cellsOverlayBaseHooks 220 SelectingBoxKt_SelectingBox_prog
        (initComposeState
          [(0, .ext (.modifier [])), (1, .i64 customColor),
           (3, .ext .composer), (4, .i32 0), (5, .i32 defMask)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.canvas selBoxLam00Sig [.fillMaxSize none]] ∧
      endSt.heap.updateScopeLambda.isSome = true ∧
      hasCapturedLambda endSt.heap selBoxLam00Sig [.i64 expectedColor] = true := by
  have hcheck : runSelectingBoxCheck useDefaultColor customColor =
      some (.unit, [.canvas selBoxLam00Sig [.fillMaxSize none]], true,
        some [.i64 (if useDefaultColor then 0xFF625B7100000000 else customColor)]) := by
    cases useDefaultColor <;> rfl
  unfold runSelectingBoxCheck at hcheck
  cases hr : Jvm.runJvmResFast cellsOverlayBaseHooks 220 SelectingBoxKt_SelectingBox_prog 0
      SelectingBoxKt_SelectingBox_prog
      (initComposeState
        [(0, .ext (.modifier [])), (1, .i64 customColor),
         (3, .ext .composer), (4, .i32 0), (5, .i32 (if useDefaultColor then 2 else 0))]) with
  | none => simp [hr] at hcheck
  | some p =>
    cases p with
    | mk r endSt =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at hcheck
      rcases hcheck with ⟨rfl, h1, h2, h3⟩
      have hcap : hasCapturedLambda endSt.heap selBoxLam00Sig
          [.i64 (if useDefaultColor then 0xFF625B7100000000 else customColor)] = true := by
        obtain ⟨⟨id, t, cs⟩, hmem, hfind⟩ := List.exists_of_findSome?_eq_some h3
        split at hfind
        · rename_i ht
          cases hfind
          unfold hasCapturedLambda
          rw [List.any_eq_true]
          exact ⟨(id, t, _), hmem, by simp [ht, ComposeJvm.beqJvmValList, Jvm.JvmVal.beqVal]⟩
        · cases hfind
      exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl hr, h1, h2, hcap⟩

/-- `SelectingBox`'s `onDraw` lambda draws the filled rect with `alpha = 0.2f` (`0x3e4ccccd`) AND the
    symmetric dashed rect with `strokeWidth = 2.dp`, `intervals = [24.dp, 24.dp]`, `phase = 12.dp`;
    `lambda$1` forwards exact parameters + `updateChangedFlags (changed ||| 1)` + `defMask`. -/
theorem selectingBox_draw_and_recompose_equiv (color : UInt64) (changed defMask : UInt32) :
    (∃ endSt,
      Jvm.runJvmRes cellsOverlayBaseHooks 80 SelectingBoxKt_SelectingBox_iJQMabo_lambda_0_0_prog
        (initComposeState [(0, .i64 color), (2, .ext .drawScope)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.rectColor = some color ∧
      endSt.heap.user.rectAlpha = some (Float32.ofBits 1045220557) ∧
      endSt.heap.user.dashedColor = some color ∧
      endSt.heap.user.dashedStrokeWidth = some (Jvm.i32ToFloat32 2) ∧
      endSt.heap.user.dashedIntervals = some [Jvm.i32ToFloat32 24, Jvm.i32ToFloat32 24] ∧
      endSt.heap.user.dashedPhase = some (Jvm.i32ToFloat32 12)) ∧
    (∃ endSt,
      Jvm.runJvmRes cellsOverlayBaseHooks 30 SelectingBoxKt_SelectingBox_iJQMabo_lambda_1_prog
        (initComposeState
          [(0, .ext (.modifier [])), (1, .i64 color), (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.modifier []), .i64 color, .ext .composer,
          .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) :=
  ⟨⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-! ### `NonInteractableCells_skikoKt` Theorems -/

/-- `computeImplementationType` selects `Coil` for thumbnails, `SKSL` when AGSL is enabled, and `Canvas` when disabled. -/
theorem nonInteractable_computeImplType_equiv (disableAGSL isThumbnail : Bool) :
    Jvm.runJvm cellsOverlayBaseHooks 60 NonInteractableCells_skikoKt_computeImplementationType_prog
      (initComposeState
        [(0, .ext (.user .prefsObj)), (1, .i32 (if isThumbnail then 1 else 0)), (2, .ext .composer), (3, .i32 0)]
        { user := { disableAGSL := disableAGSL } }) =
      some (.ext (.user (.implType (expectedCellsRenderer disableAGSL isThumbnail)))) := by
  cases disableAGSL <;> cases isThumbnail <;> rfl

/-- `PlatformNonInteractableCells` dispatches to the exact renderer chosen by `computeImplementationType`,
    forwarding symbolic `dpSize : Float32` and `pixelOff : UInt64`. -/
theorem nonInteractable_platform_dispatch_equiv (disableAGSL isThumbnail : Bool)
    (dpSize : Float32) (pixelOff : UInt64) :
    let props := [("scaledCellDpSize", toString dpSize.toBits), ("pixelOffset", toString pixelOff)]
    let expectedNode : UiNode :=
      match expectedCellsRenderer disableAGSL isThumbnail with
      | .coil => .custom "CoilNonInteractableCells" props [] []
      | .sksl => .custom "SKSLNonInteractableCells" props [] []
      | .canvas => .custom "CanvasNonInteractableCells" props [] []
    ∃ endSt,
      Jvm.runJvmRes cellsOverlayPlatformHooks 450 NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog
        (initComposeState
          [(0, .ext (.user (.imageLoader 0))), (1, .ext (.user (.prefsHolder 0))),
           (2, .ext (.user (.gameState 0))), (3, .f32 dpSize),
           (4, .ext (.user (.cellWindow 0 0 0 0))), (5, .i64 pixelOff),
           (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.modifier [])),
           (9, .i32 0), (10, .ext .composer), (11, .i32 0), (12, .i32 0)]
          { user := { disableAGSL := disableAGSL } }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [expectedNode] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases disableAGSL <;> cases isThumbnail <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

/-- `isSharedElementForCellsSupported` always returns `true` on desktop/skiko, and `lambda$0` forwards exact
    arguments + `updateChangedFlags (changed ||| 1)` + `defMask`. -/
theorem nonInteractable_sharedElement_and_recompose_equiv (isThumbnail : Bool)
    (dpSize : Float32) (pixelOff : UInt64) (inOverlay : Bool) (changed defMask : UInt32) :
    Jvm.runJvm cellsOverlayBaseHooks 40 NonInteractableCells_skikoKt_isSharedElementForCellsSupported_prog
      (initComposeState
        [(0, .ext (.user .prefsObj)), (1, .i32 (if isThumbnail then 1 else 0)), (2, .ext .composer), (3, .i32 0)]) =
      some (.i32 1) ∧
    (∃ endSt,
      Jvm.runJvmRes cellsOverlayBaseHooks 40 NonInteractableCells_skikoKt_PlatformNonInteractableCells_eFsUips_lambda_0_prog
        (initComposeState
          [(0, .ext (.user (.imageLoader 0))), (1, .ext (.user (.prefsHolder 0))),
           (2, .ext (.user (.gameState 0))), (3, .f32 dpSize),
           (4, .ext (.user (.cellWindow 0 0 0 0))), (5, .i64 pixelOff),
           (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.modifier [])),
           (9, .i32 (if inOverlay then 1 else 0)),
           (10, .i32 changed), (11, .i32 defMask), (12, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.imageLoader 0)), .ext (.user (.prefsHolder 0)), .ext (.user (.gameState 0)),
          .f32 dpSize, .ext (.user (.cellWindow 0 0 0 0)), .i64 pixelOff,
          .i32 (if isThumbnail then 1 else 0), .ext (.modifier []),
          .i32 (if inOverlay then 1 else 0), .ext .composer,
          .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) := by
  cases isThumbnail <;> cases inOverlay <;> exact ⟨rfl, ⟨_, rfl, rfl, rfl⟩⟩

private def selectingBoxRunTwoPass (useDefaultColor : Bool) :
    Option (CellsOverlayVal × CellsOverlayVal × Bool × List UiNode) :=
  let defMask : UInt32 := if useDefaultColor then 2 else 0
  let st0 := initComposeState
    [(0, .ext (.modifier [])), (1, .i64 0xFF12345600000000),
     (3, .ext .composer), (4, .i32 0), (5, .i32 defMask)]
  match Jvm.runJvmResFast cellsOverlayBaseHooks 220 SelectingBoxKt_SelectingBox_prog 0
      SelectingBoxKt_SelectingBox_prog st0 with
  | none => none
  | some (r1, st1) =>
    let st1' := initComposeState
      [(0, .ext (.modifier [])), (1, .i64 0xFF12345600000000),
       (3, .ext .composer), (4, .i32 0), (5, .i32 defMask)]
      (beginRecomposeHeap st1.heap) st1.jvmHeap
    match Jvm.runJvmResFast cellsOverlayBaseHooks 220 SelectingBoxKt_SelectingBox_prog 0
        SelectingBoxKt_SelectingBox_prog st1' with
    | none => none
    | some (r2, st2) => some (r1, r2, st2.heap.skipped, st2.heap.rootNodes)

/-- Two-pass recomposition skipping soundness for `SelectingBox`:
    recomposing with unchanged inputs skips via `skipToGroupEnd` and emits no nodes. -/
theorem selectingBox_skipping_soundness (useDefaultColor : Bool) :
    let defMask : UInt32 := if useDefaultColor then 2 else 0
    ∃ st1 st2,
      Jvm.runJvmRes cellsOverlayBaseHooks 220 SelectingBoxKt_SelectingBox_prog
        (initComposeState
          [(0, .ext (.modifier [])), (1, .i64 0xFF12345600000000),
           (3, .ext .composer), (4, .i32 0), (5, .i32 defMask)]) = some (.unit, st1) ∧
      Jvm.runJvmRes cellsOverlayBaseHooks 220 SelectingBoxKt_SelectingBox_prog
        (initComposeState
          [(0, .ext (.modifier [])), (1, .i64 0xFF12345600000000),
           (3, .ext .composer), (4, .i32 0), (5, .i32 defMask)]
          (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧
      st2.heap.rootNodes = [] := by
  have heval : selectingBoxRunTwoPass useDefaultColor = some (.unit, .unit, true, []) := by
    cases useDefaultColor <;> rfl
  unfold selectingBoxRunTwoPass at heval
  dsimp only at heval ⊢
  cases h1 : Jvm.runJvmResFast cellsOverlayBaseHooks 220 SelectingBoxKt_SelectingBox_prog 0
      SelectingBoxKt_SelectingBox_prog
      (initComposeState
        [(0, .ext (.modifier [])), (1, .i64 0xFF12345600000000),
         (3, .ext .composer), (4, .i32 0), (5, .i32 (if useDefaultColor then 2 else 0))]) with
  | none => simp [h1] at heval
  | some p1 =>
    rcases p1 with ⟨r1, st1⟩
    simp only [h1] at heval
    cases h2 : Jvm.runJvmResFast cellsOverlayBaseHooks 220 SelectingBoxKt_SelectingBox_prog 0
        SelectingBoxKt_SelectingBox_prog
        (initComposeState
          [(0, .ext (.modifier [])), (1, .i64 0xFF12345600000000),
           (3, .ext .composer), (4, .i32 0), (5, .i32 (if useDefaultColor then 2 else 0))]
          (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => simp [h2] at heval
    | some p2 =>
      rcases p2 with ⟨r2, st2⟩
      simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, hsk, hrn⟩
      exact ⟨st1, st2,
        Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl h1,
        Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl h2,
        hsk, hrn⟩

private def platformNonInteractableRunTwoPass (disableAGSL isThumbnail : Bool) :
    Option (CellsOverlayVal × CellsOverlayVal × Bool × List UiNode) :=
  let mkSt (hp : CellsOverlayHeap) (jh : Jvm.JvmHeap CellsOverlayExt) :=
    initComposeState
      [(0, .ext (.user (.imageLoader 0))), (1, .ext (.user (.prefsHolder 0))),
       (2, .ext (.user (.gameState 0))), (3, .f32 16.0),
       (4, .ext (.user (.cellWindow 0 0 0 0))), (5, .i64 0),
       (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.modifier [])),
       (9, .i32 0), (10, .ext .composer), (11, .i32 0), (12, .i32 0)]
      hp jh
  match Jvm.runJvmResFast cellsOverlayPlatformHooks 450
      NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog 0
      NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog
      (mkSt { user := { disableAGSL := disableAGSL } } {}) with
  | none => none
  | some (r1, st1) =>
    match Jvm.runJvmResFast cellsOverlayPlatformHooks 450
        NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog 0
        NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog
        (mkSt (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => none
    | some (r2, st2) => some (r1, r2, st2.heap.skipped, st2.heap.rootNodes)

/-- Two-pass recomposition skipping soundness for `PlatformNonInteractableCells`:
    recomposing with unchanged inputs skips via `skipToGroupEnd` and emits no nodes. -/
theorem platformNonInteractableCells_skipping_soundness (disableAGSL isThumbnail : Bool) :
    let mkSt (hp : CellsOverlayHeap) (jh : Jvm.JvmHeap CellsOverlayExt) :=
      initComposeState
        [(0, .ext (.user (.imageLoader 0))), (1, .ext (.user (.prefsHolder 0))),
         (2, .ext (.user (.gameState 0))), (3, .f32 16.0),
         (4, .ext (.user (.cellWindow 0 0 0 0))), (5, .i64 0),
         (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.modifier [])),
         (9, .i32 0), (10, .ext .composer), (11, .i32 0), (12, .i32 0)]
        hp jh
    ∃ st1 st2,
      Jvm.runJvmRes cellsOverlayPlatformHooks 450
        NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog
        (mkSt { user := { disableAGSL := disableAGSL } } {}) = some (.unit, st1) ∧
      Jvm.runJvmRes cellsOverlayPlatformHooks 450
        NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog
        (mkSt (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧
      st2.heap.rootNodes = [] := by
  have heval : platformNonInteractableRunTwoPass disableAGSL isThumbnail = some (.unit, .unit, true, []) := by
    cases disableAGSL <;> cases isThumbnail <;> rfl
  unfold platformNonInteractableRunTwoPass at heval
  dsimp only at heval ⊢
  cases h1 : Jvm.runJvmResFast cellsOverlayPlatformHooks 450
      NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog 0
      NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog
      (initComposeState
        [(0, .ext (.user (.imageLoader 0))), (1, .ext (.user (.prefsHolder 0))),
         (2, .ext (.user (.gameState 0))), (3, .f32 16.0),
         (4, .ext (.user (.cellWindow 0 0 0 0))), (5, .i64 0),
         (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.modifier [])),
         (9, .i32 0), (10, .ext .composer), (11, .i32 0), (12, .i32 0)]
        { user := { disableAGSL := disableAGSL } } {}) with
  | none => simp [h1] at heval
  | some p1 =>
    rcases p1 with ⟨r1, st1⟩
    simp only [h1] at heval
    cases h2 : Jvm.runJvmResFast cellsOverlayPlatformHooks 450
        NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog 0
        NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog
        (initComposeState
          [(0, .ext (.user (.imageLoader 0))), (1, .ext (.user (.prefsHolder 0))),
           (2, .ext (.user (.gameState 0))), (3, .f32 16.0),
           (4, .ext (.user (.cellWindow 0 0 0 0))), (5, .i64 0),
           (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.modifier [])),
           (9, .i32 0), (10, .ext .composer), (11, .i32 0), (12, .i32 0)]
          (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => simp [h2] at heval
    | some p2 =>
      rcases p2 with ⟨r2, st2⟩
      simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, hsk, hrn⟩
      exact ⟨st1, st2,
        Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl h1,
        Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl h2,
        hsk, hrn⟩

end UiCells.KotlinJvmVerification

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

/-- Domain extension for `SelectingBoxKt` and `NonInteractableCells_skikoKt`. -/
inductive CellsOverlayUserExt where
  | imageLoader
  | prefsHolder
  | prefsObj
  | gameState
  | cellWindow
  | shapeObj
  | implType (k : CellsRendererKind)
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap tracking `SelectingBox` draw calls and `NonInteractableCells` renderer dispatch. -/
structure CellsOverlayUserHeap where
  disableAGSL : Bool := false
  rectColor : Option UInt64 := none
  dashedColor : Option UInt64 := none
  dispatchedRenderer : Option CellsRendererKind := none
  recomposeCalls : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev CellsOverlayExt := ComposeExt CellsOverlayUserExt
abbrev CellsOverlayHeap := ComposeHeap CellsOverlayUserExt CellsOverlayUserHeap
abbrev CellsOverlayVal := Jvm.JvmVal CellsOverlayExt

private def selBoxLam00Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectingBoxKt.SelectingBox_iJQMabo$lambda$0$0:(JLandroidx/compose/ui/graphics/drawscope/DrawScope;)Lkotlin/Unit;"

private def selBoxLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectingBoxKt.SelectingBox_iJQMabo$lambda$1:(Landroidx/compose/ui/Modifier;JIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def nonIntLam0Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt.PlatformNonInteractableCells_eFsUips$lambda$0:(Lcoil3/ImageLoader;Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;JZLandroidx/compose/ui/Modifier;ZIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def cellsOverlayUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "com/alexvanyo/composelife/ui/cells/DashedDrawingKt", "drawSymmetricDashedRect-3IgeMak$default" => some 8
  | "com/alexvanyo/composelife/ui/cells/SelectingBoxKt", "SelectingBox-iJQMabo" => some 5
  | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "getPreferences" => some 0
  | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getDisableAGSL" => some 0
  | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesKt", "getCurrentShape" => some 1
  | "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt", "computeImplementationType" => some 4
  | "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt", "PlatformNonInteractableCells-eFsUips" => some 12
  | "com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt", "CanvasNonInteractableCells-LZQHP4Q" => some 9
  | "com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt", "SKSLNonInteractableCells-LZQHP4Q" => some 9
  | "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt", "CoilNonInteractableCells-UfhJqbk" => some 10
  | "LambdaMetafactory", m =>
    if m == selBoxLam00Sig then some 1
    else if m == selBoxLam1Sig then some 4
    else if m == nonIntLam0Sig then some 11
    else none
  | _, _ => none

/-- Compose JVM hooks for `SelectingBoxKt` and `NonInteractableCells_skikoKt`. -/
def cellsOverlayHooks (computeImpl : Bool → Bool → CellsRendererKind) :
    Jvm.JvmHooks CellsOverlayExt CellsOverlayHeap :=
  mkComposeHooks
    (userCheckCast := fun cls u =>
      match u, cls with
      | .implType _, "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType" => some (.ext (.user u))
      | _, _ => none)
    (userArity := cellsOverlayUserArity)
    (userGetStatic := fun _ cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType$Coil", "INSTANCE" =>
        some (.ext (.user (.implType .coil)))
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType$SKSL", "INSTANCE" =>
        some (.ext (.user (.implType .sksl)))
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType$Canvas", "INSTANCE" =>
        some (.ext (.user (.implType .canvas)))
      | _, _ => none)
    (userInvokeInterface := fun st cls method _ _ =>
      match cls, method with
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", "getPreferences" =>
        some (some (.ext (.user .prefsObj)), st.jvmHeap, st.heap)
      | _, _ => none)
    (userInvokeVirtual := fun st cls method _ _ =>
      match cls, method with
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getDisableAGSL" =>
        some (some (.i32 (if st.heap.user.disableAGSL then 1 else 0)), st.jvmHeap, st.heap)
      | _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/ui/graphics/drawscope/DrawScope", "drawRect-n-J9OG0$default",
          _ :: .i64 color :: _ =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with rectColor := some color } })
      | "com/alexvanyo/composelife/ui/cells/DashedDrawingKt", "drawSymmetricDashedRect-3IgeMak$default",
          _ :: .i64 color :: _ =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with dashedColor := some color } })
      | "com/alexvanyo/composelife/ui/cells/SelectingBoxKt", "SelectingBox-iJQMabo", _ =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesKt", "getCurrentShape", _ =>
        some (some (.ext (.user .shapeObj)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt", "computeImplementationType",
          [_, isThumbVal, _, _] =>
        let k := computeImpl st.heap.user.disableAGSL (extractBool isThumbVal)
        some (some (.ext (.user (.implType k))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt", "CoilNonInteractableCells-UfhJqbk", _ =>
        some (none, st.jvmHeap,
          emitNode { st.heap with user := { st.heap.user with dispatchedRenderer := some .coil } }
            (.custom "CoilNonInteractableCells" [] [] []))
      | "com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt", "SKSLNonInteractableCells-LZQHP4Q", _ =>
        some (none, st.jvmHeap,
          emitNode { st.heap with user := { st.heap.user with dispatchedRenderer := some .sksl } }
            (.custom "SKSLNonInteractableCells" [] [] []))
      | "com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt", "CanvasNonInteractableCells-LZQHP4Q", _ =>
        some (none, st.jvmHeap,
          emitNode { st.heap with user := { st.heap.user with dispatchedRenderer := some .canvas } }
            (.custom "CanvasNonInteractableCells" [] [] []))
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt", "PlatformNonInteractableCells-eFsUips", _ =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | _, _, _ => none)

/-- Base hooks for `SelectingBox` and `computeImplementationType` leaf methods. -/
def cellsOverlayBaseHooks : Jvm.JvmHooks CellsOverlayExt CellsOverlayHeap :=
  cellsOverlayHooks expectedCellsRenderer

/-! ### `SelectingBoxKt` Theorems -/

private def runSelectingBoxCheck (useDefaultColor : Bool) :
    Option (Jvm.JvmVal CellsOverlayExt × List UiNode × Bool × Bool) :=
  let defMask : UInt32 := if useDefaultColor then 2 else 0
  let expectedColor : UInt64 := if useDefaultColor then 0xFF625B71 else 0xFF123456
  match Jvm.runJvmResFast cellsOverlayBaseHooks 220 SelectingBoxKt_SelectingBox_prog 0
      SelectingBoxKt_SelectingBox_prog
      (initComposeState
        [(0, .ext (.modifier [])), (1, .i64 0xFF123456),
         (3, .ext .composer), (4, .i32 0), (5, .i32 defMask)]) with
  | some (ret, endSt) =>
    some (ret, endSt.heap.rootNodes, endSt.heap.updateScopeLambda.isSome,
      hasCapturedLambda endSt.heap selBoxLam00Sig [.i64 expectedColor])
  | none => none

/-- `SelectingBox` emits a `fillMaxSize` `Canvas`, captures the resolved `selectionColor`
    (`MaterialTheme.colorScheme.secondary` when defaulted, else the caller color) into its `onDraw` closure,
    and registers an `updateScope` recomposition lambda. -/
theorem selectingBox_ui_tree_equiv (useDefaultColor : Bool) :
    let defMask : UInt32 := if useDefaultColor then 2 else 0
    let expectedColor : UInt64 := if useDefaultColor then 0xFF625B71 else 0xFF123456
    ∃ endSt,
      Jvm.runJvmRes cellsOverlayBaseHooks 220 SelectingBoxKt_SelectingBox_prog
        (initComposeState
          [(0, .ext (.modifier [])), (1, .i64 0xFF123456),
           (3, .ext .composer), (4, .i32 0), (5, .i32 defMask)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.canvas selBoxLam00Sig [.fillMaxSize none]] ∧
      endSt.heap.updateScopeLambda.isSome = true ∧
      hasCapturedLambda endSt.heap selBoxLam00Sig [.i64 expectedColor] = true := by
  have hcheck : runSelectingBoxCheck useDefaultColor =
      some (.unit, [.canvas selBoxLam00Sig [.fillMaxSize none]], true, true) := by
    cases useDefaultColor <;> rfl
  unfold runSelectingBoxCheck at hcheck
  cases hr : Jvm.runJvmResFast cellsOverlayBaseHooks 220 SelectingBoxKt_SelectingBox_prog 0
      SelectingBoxKt_SelectingBox_prog
      (initComposeState
        [(0, .ext (.modifier [])), (1, .i64 0xFF123456),
         (3, .ext .composer), (4, .i32 0), (5, .i32 (if useDefaultColor then 2 else 0))]) with
  | none => simp [hr] at hcheck
  | some p =>
    cases p with
    | mk r endSt =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at hcheck
      rcases hcheck with ⟨rfl, h1, h2, h3⟩
      exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl hr, h1, h2, h3⟩

/-- `SelectingBox`'s `onDraw` lambda draws both the filled rect and the symmetric dashed rect
    with `selectionColor`, and `lambda$1` recomposes `SelectingBox`. -/
theorem selectingBox_draw_and_recompose_equiv (color : UInt64) :
    (∃ endSt,
      Jvm.runJvmRes cellsOverlayBaseHooks 80 SelectingBoxKt_SelectingBox_iJQMabo_lambda_0_0_prog
        (initComposeState [(0, .i64 color), (2, .ext .drawScope)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.rectColor = some color ∧
      endSt.heap.user.dashedColor = some color) ∧
    (∃ endSt,
      Jvm.runJvmRes cellsOverlayBaseHooks 30 SelectingBoxKt_SelectingBox_iJQMabo_lambda_1_prog
        (initComposeState
          [(0, .ext (.modifier [])), (1, .i64 color), (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) :=
  ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-! ### `NonInteractableCells_skikoKt` Theorems -/

/-- `computeImplementationType` selects `Coil` for thumbnails, `SKSL` when AGSL is enabled, and `Canvas` when disabled. -/
theorem nonInteractable_computeImplType_equiv (disableAGSL isThumbnail : Bool) :
    Jvm.runJvm cellsOverlayBaseHooks 60 NonInteractableCells_skikoKt_computeImplementationType_prog
      (initComposeState
        [(0, .ext (.user .prefsObj)), (1, .i32 (if isThumbnail then 1 else 0)), (2, .ext .composer), (3, .i32 0)]
        { user := { disableAGSL := disableAGSL } }) =
      some (.ext (.user (.implType (expectedCellsRenderer disableAGSL isThumbnail)))) := by
  cases disableAGSL <;> cases isThumbnail <;> rfl

/-- `PlatformNonInteractableCells` dispatches to the exact renderer chosen by `computeImplementationType`. -/
theorem nonInteractable_platform_dispatch_equiv (disableAGSL isThumbnail : Bool) :
    let expectedNode : UiNode :=
      match expectedCellsRenderer disableAGSL isThumbnail with
      | .coil => .custom "CoilNonInteractableCells" [] [] []
      | .sksl => .custom "SKSLNonInteractableCells" [] [] []
      | .canvas => .custom "CanvasNonInteractableCells" [] [] []
    ∃ endSt,
      Jvm.runJvmRes cellsOverlayBaseHooks 450 NonInteractableCells_skikoKt_PlatformNonInteractableCells_prog
        (initComposeState
          [(0, .ext (.user .imageLoader)), (1, .ext (.user .prefsHolder)),
           (2, .ext (.user .gameState)), (3, .f32 (Float32.ofBits 0x41200000)),
           (4, .ext (.user .cellWindow)), (5, .i64 0),
           (7, .i32 (if isThumbnail then 1 else 0)), (8, .ext (.modifier [])),
           (9, .i32 0), (10, .ext .composer), (11, .i32 0), (12, .i32 0)]
          { user := { disableAGSL := disableAGSL } }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [expectedNode] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases disableAGSL <;> cases isThumbnail <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

/-- `isSharedElementForCellsSupported` always returns `true` on desktop/skiko, and `lambda$0` recomposes. -/
theorem nonInteractable_sharedElement_and_recompose_equiv (isThumbnail : Bool) :
    Jvm.runJvm cellsOverlayBaseHooks 40 NonInteractableCells_skikoKt_isSharedElementForCellsSupported_prog
      (initComposeState
        [(0, .ext (.user .prefsObj)), (1, .i32 (if isThumbnail then 1 else 0)), (2, .ext .composer), (3, .i32 0)]) =
      some (.i32 1) ∧
    (∃ endSt,
      Jvm.runJvmRes cellsOverlayBaseHooks 40 NonInteractableCells_skikoKt_PlatformNonInteractableCells_eFsUips_lambda_0_prog
        (initComposeState
          [(0, .ext (.user .imageLoader)), (1, .ext (.user .prefsHolder)),
           (2, .ext (.user .gameState)), (3, .f32 (Float32.ofBits 0x41200000)),
           (4, .ext (.user .cellWindow)), (5, .i64 0),
           (7, .i32 0), (8, .ext (.modifier [])), (9, .i32 0),
           (10, .i32 0), (11, .i32 0), (12, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) := by
  cases isThumbnail <;> exact ⟨rfl, ⟨_, rfl, rfl⟩⟩

end UiCells.KotlinJvmVerification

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
set_option maxHeartbeats 2500000

/-- Domain extension for `TransientSelectingBoxOverlayKt`. -/
inductive TransSelUserExt where
  | selState (rectId : Nat)
  | rect (id : Nat)
  | cellWindow (topLeft : UInt64)
  | boxedOffset (packed : UInt64)
  | boxedIntOffset (packed : UInt64)
  | density
  | graphicsLayerScope (sizePacked : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap for `TransientSelectingBoxOverlayKt`. -/
structure TransSelUserHeap where
  rectTopLeft : UInt64 := 0
  rectTopRight : UInt64 := 0
  rectBottomRight : UInt64 := 0
  rectBottomLeft : UInt64 := 0
  translatedRectId : Nat := 1
  lastTranslatedOffset : Option UInt64 := none
  lastMulOffset : Option (UInt64 × Float32) := none
  mulResult : UInt64 := 0
  roundResult : UInt64 := 0
  lastRoundedOffset : Option UInt64 := none
  fn0Result : UInt64 := 0
  translationX : Option Float32 := none
  translationY : Option Float32 := none
  activeMovableKey : Option Nat := none
  recomposeCalls : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev TransSelExt := ComposeExt TransSelUserExt
abbrev TransSelHeap := ComposeHeap TransSelUserExt TransSelUserHeap

private def transSelLam000Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay_0ghyQm8$lambda$0$0$0:(Landroidx/compose/ui/geometry/Rect;F)Landroidx/compose/ui/geometry/Offset;"
private def transSelLam010Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay_0ghyQm8$lambda$0$1$0:(Landroidx/compose/ui/geometry/Rect;F)Landroidx/compose/ui/geometry/Offset;"
private def transSelLam020Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay_0ghyQm8$lambda$0$2$0:(Landroidx/compose/ui/geometry/Rect;F)Landroidx/compose/ui/geometry/Offset;"
private def transSelLam030Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay_0ghyQm8$lambda$0$3$0:(Landroidx/compose/ui/geometry/Rect;F)Landroidx/compose/ui/geometry/Offset;"
private def transSelLam040Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay_0ghyQm8$lambda$0$4$0:(Landroidx/compose/ui/geometry/Rect;F)Landroidx/compose/ui/geometry/Offset;"
private def transSelLam050Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay_0ghyQm8$lambda$0$5$0:(Landroidx/compose/ui/geometry/Rect;F)Landroidx/compose/ui/geometry/Offset;"
private def transSelLam060Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay_0ghyQm8$lambda$0$6$0:(Landroidx/compose/ui/geometry/Rect;F)Landroidx/compose/ui/geometry/Offset;"
private def transSelLam070Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay_0ghyQm8$lambda$0$7$0:(Landroidx/compose/ui/geometry/Rect;F)Landroidx/compose/ui/geometry/Offset;"
private def transSelLam0800Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay_0ghyQm8$lambda$0$8$0$0:(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/unit/Density;)Landroidx/compose/ui/unit/IntOffset;"
private def transSelLam0810Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay_0ghyQm8$lambda$0$8$1$0:(Landroidx/compose/ui/graphics/GraphicsLayerScope;)Lkotlin/Unit;"
private def transSelLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt.TransientSelectingBoxOverlay_0ghyQm8$lambda$1:(Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;FLandroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def transSelUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox", "getRect" => some 0
  | "com/alexvanyo/composelife/model/CellWindow", "getTopLeft-nOcc-ac" => some 1
  | "androidx/compose/ui/unit/IntOffset", "getX-impl" => some 1
  | "androidx/compose/ui/unit/IntOffset", "getY-impl" => some 1
  | "androidx/compose/ui/unit/IntOffset", "box-impl" => some 1
  | "androidx/compose/ui/unit/IntOffsetKt", "round-k-4lQ0M" => some 1
  | "androidx/compose/ui/geometry/Offset", "constructor-impl" => some 1
  | "androidx/compose/ui/geometry/Offset", "times-tuRUvjQ" => some 2
  | "androidx/compose/ui/geometry/Offset", "box-impl" => some 1
  | "androidx/compose/ui/geometry/Offset", "unbox-impl" => some 0
  | "androidx/compose/ui/geometry/Rect", "translate-k-4lQ0M" => some 1
  | "androidx/compose/ui/geometry/Rect", "getTopLeft-F1C5BW0" => some 0
  | "androidx/compose/ui/geometry/Rect", "getTopRight-F1C5BW0" => some 0
  | "androidx/compose/ui/geometry/Rect", "getBottomRight-F1C5BW0" => some 0
  | "androidx/compose/ui/geometry/Rect", "getBottomLeft-F1C5BW0" => some 0
  | "java/lang/Float", "intBitsToFloat" => some 1
  | "java/lang/Float", "floatToRawIntBits" => some 1
  | "androidx/compose/ui/graphics/GraphicsLayerScope", "getSize-NH-jbRc" => some 0
  | "androidx/compose/ui/graphics/GraphicsLayerScope", "setTranslationX" => some 1
  | "androidx/compose/ui/graphics/GraphicsLayerScope", "setTranslationY" => some 1
  | "androidx/compose/ui/graphics/GraphicsLayerModifierKt", "graphicsLayer" => some 2
  | "androidx/compose/foundation/layout/OffsetKt", "offset" => some 2
  | "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt", "boxLayoutByHandles" => some 5
  | "com/alexvanyo/composelife/ui/cells/SelectingBoxKt", "SelectingBox-iJQMabo" => some 5
  | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt", "SelectionHandle-FNF3uiM" => some 6
  | "com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt",
      "TransientSelectingBoxOverlay-0ghyQm8" => some 7
  | "kotlin/collections/CollectionsKt", "throwIndexOverflow" => some 0
  | "kotlin/jvm/functions/Function0", "invoke" => some 0
  | "androidx/compose/runtime/Composer", "startMovableGroup" => some 2
  | "androidx/compose/runtime/Composer", "endMovableGroup" => some 0
  | _, _ => none

/-- Compose JVM hooks for `TransientSelectingBoxOverlayKt`. -/
def transSelHooks : Jvm.JvmHooks TransSelExt TransSelHeap :=
  mkComposeHooks
    (isSubtypeOf := fun sub sup =>
      sub == sup ||
      ((sub == "java/util/List" || sub == "java/util/ArrayList") &&
        (sup == "java/lang/Iterable" || sup == "java/util/List" || sup == "java/util/Collection")) ||
      sup == "java/lang/Object")
    (userCheckCast := fun cls u =>
      match u, cls with
      | .boxedOffset _, "androidx/compose/ui/geometry/Offset" => some (.ext (.user u))
      | _, _ => none)
    (userArity := transSelUserArity)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox", "getRect",
          [.ext (.user (.selState rId))] =>
        some (some (.ext (.user (.rect rId))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/geometry/Rect", "translate-k-4lQ0M", [.ext (.user (.rect _)), .i64 off] =>
        some (some (.ext (.user (.rect st.heap.user.translatedRectId))), st.jvmHeap,
          { st.heap with user := { st.heap.user with lastTranslatedOffset := some off } })
      | "androidx/compose/ui/geometry/Rect", "getTopLeft-F1C5BW0", [.ext (.user (.rect _))] =>
        some (some (.i64 st.heap.user.rectTopLeft), st.jvmHeap, st.heap)
      | "androidx/compose/ui/geometry/Rect", "getTopRight-F1C5BW0", [.ext (.user (.rect _))] =>
        some (some (.i64 st.heap.user.rectTopRight), st.jvmHeap, st.heap)
      | "androidx/compose/ui/geometry/Rect", "getBottomRight-F1C5BW0", [.ext (.user (.rect _))] =>
        some (some (.i64 st.heap.user.rectBottomRight), st.jvmHeap, st.heap)
      | "androidx/compose/ui/geometry/Rect", "getBottomLeft-F1C5BW0", [.ext (.user (.rect _))] =>
        some (some (.i64 st.heap.user.rectBottomLeft), st.jvmHeap, st.heap)
      | "androidx/compose/ui/geometry/Offset", "unbox-impl", [.ext (.user (.boxedOffset p))] =>
        some (some (.i64 p), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/runtime/Composer", "startMovableGroup", [_, _, .boxedInt k] =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with activeMovableKey := some k.toNat } })
      | "androidx/compose/runtime/Composer", "endMovableGroup", [_] =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with activeMovableKey := none } })
      | "kotlin/jvm/functions/Function0", "invoke", [.ext (.lambda _ _)] =>
        some (some (.ext (.user (.boxedOffset st.heap.user.fn0Result))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/graphics/GraphicsLayerScope", "getSize-NH-jbRc",
          [.ext (.user (.graphicsLayerScope sz))] =>
        some (some (.i64 sz), st.jvmHeap, st.heap)
      | "androidx/compose/ui/graphics/GraphicsLayerScope", "setTranslationX",
          [.ext (.user (.graphicsLayerScope _)), .f32 tx] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with translationX := some tx } })
      | "androidx/compose/ui/graphics/GraphicsLayerScope", "setTranslationY",
          [.ext (.user (.graphicsLayerScope _)), .f32 ty] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with translationY := some ty } })
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "java/lang/Float", "intBitsToFloat", [.i32 bits] =>
        some (some (.f32 (Float32.ofBits bits)), st.jvmHeap, st.heap)
      | "java/lang/Float", "floatToRawIntBits", [.f32 f] =>
        some (some (.i32 f.toBits), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getTopLeft-nOcc-ac", [.ext (.user (.cellWindow tl))] =>
        some (some (.i64 tl), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getX-impl", [.i64 packed] =>
        some (some (.i32 (packed >>> 32).toUInt32), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getY-impl", [.i64 packed] =>
        some (some (.i32 packed.toUInt32), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "box-impl", [.i64 packed] =>
        some (some (.ext (.user (.boxedIntOffset packed))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffsetKt", "round-k-4lQ0M", [.i64 off] =>
        some (some (.i64 st.heap.user.roundResult), st.jvmHeap,
          { st.heap with user := { st.heap.user with lastRoundedOffset := some off } })
      | "androidx/compose/ui/geometry/Offset", "constructor-impl", [.i64 packed] =>
        some (some (.i64 packed), st.jvmHeap, st.heap)
      | "androidx/compose/ui/geometry/Offset", "times-tuRUvjQ", [.i64 off, .f32 s] =>
        some (some (.i64 st.heap.user.mulResult), st.jvmHeap,
          { st.heap with user := { st.heap.user with lastMulOffset := some (off, s) } })
      | "androidx/compose/ui/geometry/Offset", "box-impl", [.i64 packed] =>
        some (some (.ext (.user (.boxedOffset packed))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt", "boxLayoutByHandles",
          [modVal, .ext (.lambda _ _), .ext (.lambda _ _), .ext (.lambda _ _), .ext (.lambda _ _)] =>
        match extractMods? modVal with
        | some ms => some (some (.ext (.modifier (ms ++ [.custom "boxLayoutByHandles" []]))), st.jvmHeap, st.heap)
        | none => none
      | "androidx/compose/foundation/layout/OffsetKt", "offset", [modVal, .ext (.lambda _ _)] =>
        match extractMods? modVal with
        | some ms => some (some (.ext (.modifier (ms ++ [.custom "offset" []]))), st.jvmHeap, st.heap)
        | none => none
      | "androidx/compose/ui/graphics/GraphicsLayerModifierKt", "graphicsLayer", [modVal, .ext (.lambda _ _)] =>
        match extractMods? modVal with
        | some ms => some (some (.ext (.modifier (ms ++ [.custom "graphicsLayer" []]))), st.jvmHeap, st.heap)
        | none => none
      | "com/alexvanyo/composelife/ui/cells/SelectingBoxKt", "SelectingBox-iJQMabo",
          [modVal, _, _, _, _] =>
        match extractMods? modVal with
        | some ms =>
          let node : UiNode := .custom "SelectingBox" [] ms []
          some (none, st.jvmHeap, emitNode st.heap node)
        | none => none
      | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt", "SelectionHandle-FNF3uiM",
          [.i32 isActive, modVal, _, _, _, _] =>
        match extractMods? modVal with
        | some ms =>
          let keyProp := match st.heap.user.activeMovableKey with
            | some k => [("key", toString k)]
            | none => []
          let node : UiNode := .custom "SelectionHandle"
            ([("isActive", if isActive != 0 then "true" else "false")] ++ keyProp) ms []
          some (none, st.jvmHeap, emitNode st.heap node)
        | none => none
      | "com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt",
          "TransientSelectingBoxOverlay-0ghyQm8", [_, _, _, _, _, _, _] =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | _, _, _ => none)

private theorem transientSelectingBoxOverlay_ui_raw :
    runComposeUiClean transSelHooks 1300 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_prog
      (initComposeState
        [ (0, .ext (.user (.selState 0))),
          (1, .f32 0),
          (2, .ext (.user (.cellWindow 0))),
          (3, .ext (.modifier [])),
          (4, .ext .composer),
          (5, .i32 0),
          (6, .i32 0) ]) =
      some (.unit,
        [ .layout "Box" []
            [ .custom "SelectingBox" [] [.fillMaxSize none, .custom "boxLayoutByHandles" []] [],
              .custom "SelectionHandle" [("isActive", "false"), ("key", "0")]
                [.custom "offset" [], .custom "graphicsLayer" []] [],
              .custom "SelectionHandle" [("isActive", "false"), ("key", "1")]
                [.custom "offset" [], .custom "graphicsLayer" []] [],
              .custom "SelectionHandle" [("isActive", "true"), ("key", "2")]
                [.custom "offset" [], .custom "graphicsLayer" []] [],
              .custom "SelectionHandle" [("isActive", "false"), ("key", "3")]
                [.custom "offset" [], .custom "graphicsLayer" []] [] ] ],
        false, true) := rfl

/-- Main UI equivalence theorem for `TransientSelectingBoxOverlay`:
    Emits a `Box` containing 1 `SelectingBox` (with `fillMaxSize` + `boxLayoutByHandles`)
    followed by 4 keyed `SelectionHandle`s (keys 0..3) where ONLY handle 2 is active (`isActive = true`)
    and handles 0, 1, 3 are inactive (`isActive = false`). -/
theorem transientSelectingBoxOverlay_ui_equiv :
    ∃ endSt,
      Jvm.runJvmRes transSelHooks 1300 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_prog
        (initComposeState
          [ (0, .ext (.user (.selState 0))),
            (1, .f32 0),
            (2, .ext (.user (.cellWindow 0))),
            (3, .ext (.modifier [])),
            (4, .ext .composer),
            (5, .i32 0),
            (6, .i32 0) ]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [ .layout "Box" []
            [ .custom "SelectingBox" [] [.fillMaxSize none, .custom "boxLayoutByHandles" []] [],
              .custom "SelectionHandle" [("isActive", "false"), ("key", "0")]
                [.custom "offset" [], .custom "graphicsLayer" []] [],
              .custom "SelectionHandle" [("isActive", "false"), ("key", "1")]
                [.custom "offset" [], .custom "graphicsLayer" []] [],
              .custom "SelectionHandle" [("isActive", "true"), ("key", "2")]
                [.custom "offset" [], .custom "graphicsLayer" []] [],
              .custom "SelectionHandle" [("isActive", "false"), ("key", "3")]
                [.custom "offset" [], .custom "graphicsLayer" []] [] ] ] :=
  runComposeUiClean_ui rfl transientSelectingBoxOverlay_ui_raw

/-- Handle offset calculators 0 & 4 return `selectionRect.topLeft * scaledCellPixelSize`. -/
theorem transientSelectingBoxOverlay_topLeft_lambdas_equiv
    (rId : Nat) (tl mulRes : UInt64) (scale : Float32) :
    (∃ endSt,
      Jvm.runJvmRes transSelHooks 30
        TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_0_0_prog
        (initComposeState [(0, .ext (.user (.rect rId))), (1, .f32 scale)]
          { user := { rectTopLeft := tl, mulResult := mulRes } }) =
        some (.ext (.user (.boxedOffset mulRes)), endSt) ∧
      endSt.heap.user.lastMulOffset = some (tl, scale)) ∧
    (∃ endSt,
      Jvm.runJvmRes transSelHooks 30
        TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_4_0_prog
        (initComposeState [(0, .ext (.user (.rect rId))), (1, .f32 scale)]
          { user := { rectTopLeft := tl, mulResult := mulRes } }) =
        some (.ext (.user (.boxedOffset mulRes)), endSt) ∧
      endSt.heap.user.lastMulOffset = some (tl, scale)) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- Handle offset calculators 1 & 5 return `selectionRect.topRight * scaledCellPixelSize`. -/
theorem transientSelectingBoxOverlay_topRight_lambdas_equiv
    (rId : Nat) (tr mulRes : UInt64) (scale : Float32) :
    (∃ endSt,
      Jvm.runJvmRes transSelHooks 30
        TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_1_0_prog
        (initComposeState [(0, .ext (.user (.rect rId))), (1, .f32 scale)]
          { user := { rectTopRight := tr, mulResult := mulRes } }) =
        some (.ext (.user (.boxedOffset mulRes)), endSt) ∧
      endSt.heap.user.lastMulOffset = some (tr, scale)) ∧
    (∃ endSt,
      Jvm.runJvmRes transSelHooks 30
        TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_5_0_prog
        (initComposeState [(0, .ext (.user (.rect rId))), (1, .f32 scale)]
          { user := { rectTopRight := tr, mulResult := mulRes } }) =
        some (.ext (.user (.boxedOffset mulRes)), endSt) ∧
      endSt.heap.user.lastMulOffset = some (tr, scale)) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- Handle offset calculators 2 & 6 return `selectionRect.bottomRight * scaledCellPixelSize`. -/
theorem transientSelectingBoxOverlay_bottomRight_lambdas_equiv
    (rId : Nat) (br mulRes : UInt64) (scale : Float32) :
    (∃ endSt,
      Jvm.runJvmRes transSelHooks 30
        TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_2_0_prog
        (initComposeState [(0, .ext (.user (.rect rId))), (1, .f32 scale)]
          { user := { rectBottomRight := br, mulResult := mulRes } }) =
        some (.ext (.user (.boxedOffset mulRes)), endSt) ∧
      endSt.heap.user.lastMulOffset = some (br, scale)) ∧
    (∃ endSt,
      Jvm.runJvmRes transSelHooks 30
        TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_6_0_prog
        (initComposeState [(0, .ext (.user (.rect rId))), (1, .f32 scale)]
          { user := { rectBottomRight := br, mulResult := mulRes } }) =
        some (.ext (.user (.boxedOffset mulRes)), endSt) ∧
      endSt.heap.user.lastMulOffset = some (br, scale)) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- Handle offset calculators 3 & 7 return `selectionRect.bottomLeft * scaledCellPixelSize`. -/
theorem transientSelectingBoxOverlay_bottomLeft_lambdas_equiv
    (rId : Nat) (bl mulRes : UInt64) (scale : Float32) :
    (∃ endSt,
      Jvm.runJvmRes transSelHooks 30
        TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_3_0_prog
        (initComposeState [(0, .ext (.user (.rect rId))), (1, .f32 scale)]
          { user := { rectBottomLeft := bl, mulResult := mulRes } }) =
        some (.ext (.user (.boxedOffset mulRes)), endSt) ∧
      endSt.heap.user.lastMulOffset = some (bl, scale)) ∧
    (∃ endSt,
      Jvm.runJvmRes transSelHooks 30
        TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_7_0_prog
        (initComposeState [(0, .ext (.user (.rect rId))), (1, .f32 scale)]
          { user := { rectBottomLeft := bl, mulResult := mulRes } }) =
        some (.ext (.user (.boxedOffset mulRes)), endSt) ∧
      endSt.heap.user.lastMulOffset = some (bl, scale)) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- `Modifier.offset` lambda invokes `offsetCalculator()` and rounds the resulting `Offset`. -/
theorem transientSelectingBoxOverlay_offset_lambda_equiv (offVal roundRes : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes transSelHooks 30
        TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_8_0_0_prog
        (initComposeState [(0, .ext (.lambda transSelLam000Sig 0)), (1, .ext (.user .density))]
          { user := { fn0Result := offVal, roundResult := roundRes } }) =
        some (.ext (.user (.boxedIntOffset roundRes)), endSt) ∧
      endSt.heap.user.lastRoundedOffset = some offVal :=
  ⟨_, rfl, rfl⟩

/-- `Modifier.graphicsLayer` lambda centers the handle by setting
    `translationX = -size.width / 2f` and `translationY = -size.height / 2f`. -/
theorem transientSelectingBoxOverlay_graphicsLayer_lambda_equiv (sizePacked : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes transSelHooks 60
        TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_8_1_0_prog
        (initComposeState [(0, .ext (.user (.graphicsLayerScope sizePacked)))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.translationX =
        some (-(Float32.ofBits (UInt64.ofBitVec (sizePacked.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32) /
          Float32.ofBits 1073741824) ∧
      endSt.heap.user.translationY =
        some (-(Float32.ofBits (sizePacked &&& 4294967295).toUInt32) / Float32.ofBits 1073741824) :=
  ⟨_, rfl, rfl, rfl⟩

/-- Recompose lambda delegates to `TransientSelectingBoxOverlay-0ghyQm8`. -/
theorem transientSelectingBoxOverlay_recompose_lambda_equiv
    (rectId : Nat) (scale : Float32) (topLeft : UInt64) (mods : List ModAttr) :
    ∃ endSt,
      Jvm.runJvmRes transSelHooks 30
        TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_1_prog
        (initComposeState
          [ (0, .ext (.user (.selState rectId))),
            (1, .f32 scale),
            (2, .ext (.user (.cellWindow topLeft))),
            (3, .ext (.modifier mods)),
            (4, .i32 0),
            (5, .i32 0),
            (6, .ext .composer),
            (7, .i32 0) ]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1 :=
  ⟨_, rfl, rfl⟩

end UiCells.KotlinJvmVerification

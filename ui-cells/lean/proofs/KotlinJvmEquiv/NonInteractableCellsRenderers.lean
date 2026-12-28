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
import ComposeJvmSemantics
import KotlinJvmBytecode

namespace UiCells.KotlinJvmVerification
open UiCells.KotlinJvmBytecode
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-! ### Shared Bitwise & Formatting Helpers -/

private def nicrPackF32Pair (x y : Float32) : UInt64 :=
  (x.toBits.toUInt64 <<< 32) ||| y.toBits.toUInt64

private def nicrUnpackHiF32 (p : UInt64) : Float32 :=
  Float32.ofBits (p >>> 32).toUInt32

private def nicrUnpackLoF32 (p : UInt64) : Float32 :=
  Float32.ofBits p.toUInt32

private def nicrPackU32Pair (x y : UInt32) : UInt64 :=
  (x.toUInt64 <<< 32) ||| y.toUInt64

private theorem nicr_lshr32_toUInt32 (x : UInt64) :
    (UInt64.ofBitVec (x.toBitVec.sshiftRight 32)).toUInt32 = (x >>> 32).toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, UInt64.toBitVec_ofNat,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight]
  have hsh : (32#64 % 64) = 32#64 := by decide
  rw [hsh]
  change (decide (i < 32) && (!decide (64 ≤ i) && if 32 + i < 64 then x.toBitVec.getLsbD (32 + i) else x.toBitVec.msb)) =
    (decide (i < 32) && (x.toBitVec >>> (32 : Nat)).getLsbD i)
  rw [BitVec.getLsbD_ushiftRight]
  have hnot : ¬(64 ≤ i) := by omega
  simp only [hi, hnot, decide_true, decide_false, Bool.not_false, Bool.true_and, Nat.add_comm]
  have hlt : i + 32 < 64 := by omega
  simp [hlt]

private theorem nicr_land32_toUInt32 (x : UInt64) :
    (x &&& (4294967295 : UInt64)).toUInt32 = x.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_and, UInt64.toBitVec_ofNat,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  have hmask : (4294967295#64).getLsbD i = true := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    have h4 : (4294967295#64).toNat = 2 ^ 32 - 1 := by decide
    rw [h4, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  simp [hi, hmask]

private theorem nicr_i2l_pack (a b : UInt32) :
    ((UInt64.ofBitVec (a.toBitVec.signExtend 64)) <<< (32 : UInt64) |||
      (UInt64.ofBitVec (b.toBitVec.signExtend 64) &&& (4294967295 : UInt64))) =
    (a.toUInt64 <<< (32 : UInt64) ||| b.toUInt64) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_and,
    UInt64.toBitVec_ofNat, UInt32.toBitVec_toUInt64, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  have hsh : (32#64 % 64) = 32#64 := by decide
  rw [hsh]
  change (((a.toBitVec.signExtend 64 <<< (32 : Nat)).getLsbD i) ||
      (decide (i < 64) && if i < 32 then b.toBitVec.getLsbD i else b.toBitVec.msb) &&
      (4294967295#64).getLsbD i) =
    (((a.toBitVec.setWidth 64 <<< (32 : Nat)).getLsbD i) || decide (i < 64) && b.toBitVec.getLsbD i)
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  by_cases hlt : i < 32
  · have hmask : (4294967295#64).getLsbD i = true := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      have h4 : (4294967295#64).toNat = 2 ^ 32 - 1 := by decide
      rw [h4, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hlt
    rw [hmask]
    simp [hi, hlt]
  · have hmask : (4294967295#64).getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      have h4 : (4294967295#64).toNat = 2 ^ 32 - 1 := by decide
      rw [h4, Nat.testBit_two_pow_sub_one]
      exact decide_eq_false hlt
    rw [hmask]
    have hge : 32 ≤ i := by omega
    have hsub : i - 32 < 32 := by omega
    have hsub64 : i - 32 < 64 := by omega
    simp [hi, hlt, hge, hsub, hsub64]

private def nicrFoldCharsAppend : List Char → String → String
  | [], acc => acc
  | c :: cs, acc => String.singleton c ++ nicrFoldCharsAppend cs acc

private theorem nicrFoldCharsAppend_eq (cs : List Char) (acc : String) :
    nicrFoldCharsAppend cs acc = String.ofList cs ++ acc := by
  induction cs with
  | nil => simp [nicrFoldCharsAppend]
  | cons c cs ih =>
    simp only [nicrFoldCharsAppend, ih]
    have hsing : String.singleton c = String.ofList [c] := rfl
    rw [hsing, ← String.append_assoc]
    congr 1
    exact (@String.ofList_append [c] cs).symm

private def nicrColorAlpha (c : UInt64) : Float32 :=
  Jvm.i32ToFloat32 ((c >>> 56) &&& 0xFF).toUInt32 / (255.0 : Float32)

private def nicrColorRed (c : UInt64) : Float32 :=
  Jvm.i32ToFloat32 ((c >>> 48) &&& 0xFF).toUInt32 / (255.0 : Float32)

private def nicrColorGreen (c : UInt64) : Float32 :=
  Jvm.i32ToFloat32 ((c >>> 40) &&& 0xFF).toUInt32 / (255.0 : Float32)

private def nicrColorBlue (c : UInt64) : Float32 :=
  Jvm.i32ToFloat32 ((c >>> 32) &&& 0xFF).toUInt32 / (255.0 : Float32)

private def nicrColorToArgb (c : UInt64) : UInt32 :=
  (c >>> 32).toUInt32

private def nicrColorToStr (c : UInt64) : String :=
  "Color(" ++ toString c ++ ")"

private def nicrCellWindowToStr (l t r b : UInt32) : String :=
  "CellWindow(" ++ toString l ++ "," ++ toString t ++ "," ++ toString r ++ "," ++ toString b ++ ")"

private def nicrFloatToStr (f : Float32) : String :=
  "Float#" ++ toString f.toBits

/-- Compact domain extension shared by Canvas, Coil, and SKSL Compose renderers. -/
private inductive NicrUserExt where
  | sentinel (name : String)
  | tagged (kind val : String)
  | handle (kind : String) (id : Nat)
  | painterState (kind : String) (key? : Option String)
  | boxedI64 (kind : String) (packed : UInt64)
  | u32Quad (kind : String) (a b c d : UInt32)
  | f32Quad (kind : String) (a b c d : Float32)
  | imgReq (built dataPresent sizeOrig scaleFill : Bool) (placeholderKey : Option String)
  | coilModel (cellStateId : Nat) (densityVal : Float32) (layoutDir : String)
      (aliveColor deadColor : UInt64) (cwLeft cwTop cwRight cwBottom : UInt32)
      (scaledCellPx sizeFrac cornerFrac : Float32)
  deriving DecidableEq, Repr, Inhabited

private structure NicrDrawnRoundRect where
  color : UInt64
  topLeft : UInt64
  size : UInt64
  cornerRadius : UInt64
  deriving DecidableEq, Repr, Inhabited

private inductive NicrUniformVal where
  | i1 (a : UInt32)
  | i2 (a b : UInt32)
  | f1 (a : Float32)
  | f2 (a b : Float32)
  | f4 (a b c d : Float32)
  deriving DecidableEq, Repr, Inhabited

private structure NicrDrawCellsCall where
  cellStateId : Nat
  aliveColor : UInt64
  deadColor : UInt64
  cwLeft : UInt32
  cwTop : UInt32
  cwRight : UInt32
  cwBottom : UInt32
  px : Float32
  sizeFrac : Float32
  cornerFrac : Float32
  deriving DecidableEq, Repr, Inhabited

private structure NicrUserHeap where
  densityVal : Float32 := (2.0 : Float32)
  layoutDir : String := "Ltr"
  aliveCellColor : UInt64 := 0xFF00000000000000
  deadCellColor : UInt64 := 0xFFFFFFFF00000000
  aliveCells : List UInt64 := []
  translationX : Option Float32 := none
  translationY : Option Float32 := none
  drawnBgColor : Option UInt64 := none
  drawnRoundRects : List NicrDrawnRoundRect := []
  drawCellsCalls : List NicrDrawCellsCall := []
  drawnBrushRect : Option String := none
  stateMaps : List (Nat × List (String × Nat)) := []
  nextStateMapId : Nat := 1
  shaderUniforms : List (String × NicrUniformVal) := []
  shaderChildren : List (String × String) := []
  bitmapClearColor : Option UInt32 := none
  bitmapErasedRects : List (UInt32 × UInt32 × UInt32 × UInt32 × UInt32) := []
  lastAsyncImageReq : Option (Bool × Bool × Bool × Option String) := none
  deriving DecidableEq, Repr, Inhabited

private abbrev NicrExt := ComposeExt NicrUserExt
private abbrev NicrHeap := ComposeHeap NicrUserExt NicrUserHeap
private abbrev NicrVal := Jvm.JvmVal NicrExt

private abbrev NicrCallFn :=
  List NicrVal → Jvm.JvmHeap NicrExt → NicrHeap →
    Option (Option NicrVal × Jvm.JvmHeap NicrExt × NicrHeap)

private def nicrNoCall : NicrCallFn := fun _ _ _ => none

private def nicrUserRefEq? : NicrUserExt → NicrUserExt → Option Bool
  | .sentinel s1, .sentinel s2 => some (s1 == s2)
  | .tagged k1 v1, .tagged k2 v2 => some (k1 == k2 && v1 == v2)
  | .handle k1 i1, .handle k2 i2 => some (k1 == k2 && i1 == i2)
  | .painterState k1 v1, .painterState k2 v2 => some (k1 == k2 && v1 == v2)
  | .boxedI64 k1 p1, .boxedI64 k2 p2 => some (k1 == k2 && p1 == p2)
  | .u32Quad k1 a1 b1 c1 d1, .u32Quad k2 a2 b2 c2 d2 =>
    some (k1 == k2 && a1 == a2 && b1 == b2 && c1 == c2 && d1 == d2)
  | .f32Quad k1 a1 b1 c1 d1, .f32Quad k2 a2 b2 c2 d2 =>
    some (k1 == k2 && a1 == a2 && b1 == b2 && c1 == c2 && d1 == d2)
  | _, _ => none

private def nicrMapLookup (maps : List (Nat × List (String × Nat))) (mid : Nat) (k : String) : Option Nat :=
  match maps.find? (fun p => p.1 == mid) with
  | some (_, entries) => (entries.find? (fun e => e.1 == k)).map Prod.snd
  | none => none

private def nicrMapClear (maps : List (Nat × List (String × Nat))) (mid : Nat) :
    List (Nat × List (String × Nat)) :=
  maps.map fun (id, entries) => if id == mid then (id, []) else (id, entries)

private def nicrMapPut (maps : List (Nat × List (String × Nat))) (mid : Nat) (k : String) (sid : Nat) :
    List (Nat × List (String × Nat)) :=
  if maps.any (fun p => p.1 == mid) then
    maps.map fun (id, entries) =>
      if id == mid then (id, (k, sid) :: entries.filter (fun e => e.1 != k))
      else (id, entries)
  else
    (mid, [(k, sid)]) :: maps

private def nicrFormatConcat (_jh : Jvm.JvmHeap NicrExt) (_hp : NicrHeap) : NicrVal → Option String
  | .f32 f => some (nicrFloatToStr f)
  | .ext (.user (.handle "CellState" id)) => some ("CellState#" ++ toString id)
  | .ext (.user (.tagged "LayoutDirection" ld)) => some ld
  | .ext (.user (.f32Quad "RoundRectangle" sf cf _ _)) =>
    some ("RoundRectangle(" ++ nicrFloatToStr sf ++ "," ++ nicrFloatToStr cf ++ ")")
  | _ => none

/-! ### 1. `CanvasNonInteractableCellsKt` (5 programs) -/

private def nicrCanvasLam10Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt.CanvasNonInteractableCells_LZQHP4Q$lambda$1$0:(JLandroidx/compose/ui/graphics/GraphicsLayerScope;)Lkotlin/Unit;"

private def nicrCanvasLam20Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt.CanvasNonInteractableCells_LZQHP4Q$lambda$2$0:(Lcom/alexvanyo/composelife/model/GameOfLifeState;JJLandroidx/compose/ui/unit/IntRect;FLcom/alexvanyo/composelife/preferences/CurrentShape;Landroidx/compose/ui/graphics/drawscope/DrawScope;)Lkotlin/Unit;"

private def nicrDescArity (cls method desc : String) : Option Nat :=
  match method with
  | "build" | "clear" | "component1" | "component2" | "endRestartGroup" | "getAliveColor-0d7_KjU"
  | "getArgb8888-_sVssgQ" | "getBottomCenter-F1C5BW0" | "getBottomLeft-F1C5BW0"
  | "getBottomRight-F1C5BW0" | "getCellState" | "getCellWindow-wpbbTek"
  | "getCenterLeft-F1C5BW0" | "getCenterRight-F1C5BW0" | "getCornerFraction"
  | "getDeadColor-0d7_KjU" | "getDefaultBlendMode-0nO6VwU" | "getDefaultCap-KaPHkGw"
  | "getDensity" | "getEmpty" | "getKey" | "getLayoutDirection" | "getLocalDensity"
  | "getLocalLayoutDirection" | "getLocalPlatformContext" | "getMemoryCacheKey" | "getNone"
  | "getResult" | "getScaledCellPixelSize" | "getShape" | "getSize-NH-jbRc" | "getSizeFraction"
  | "getTopCenter-F1C5BW0" | "getTopLeft-F1C5BW0" | "getTopRight-F1C5BW0"
  | "getTransparent-0d7_KjU" | "getValue" | "getWhite-0d7_KjU" | "hasNext" | "isTraceInProgress"
  | "iterator" | "mutableStateMapOf" | "next" | "rememberedValue" | "skipToGroupEnd"
  | "traceEventEnd" | "unbox-impl" => some 0
  | "CoilNonInteractableCells_UfhJqbk$lambda$2" | "CoilNonInteractableCells_UfhJqbk$lambda$5"
  | "ShaderBrush" | "asComposeShader" | "asSkiaBitmap" | "box-impl" | "cacheKey" | "changed"
  | "changedInstance" | "constructor-impl" | "consume" | "data" | "floatToRawIntBits" | "get"
  | "getAliveCellsInWindow-buPXSGY" | "getAlpha-impl" | "getBlue-impl" | "getGreen-impl"
  | "getHeight-impl" | "getLeft-impl" | "getRed-impl" | "getTop-impl" | "getTopLeft-nOcc-ac"
  | "getWidth-impl" | "getX-impl" | "getY-impl" | "intBitsToFloat" | "listOf" | "makeForShader"
  | "onDrawWithContent" | "placeholderMemoryCacheKey" | "scale" | "setTranslationX"
  | "setTranslationY" | "setValue" | "size" | "sourceInformationMarkerEnd" | "startRestartGroup"
  | "throwNoWhenBranchMatchedException" | "toArgb-8_81llA" | "toPx-0680j_4" | "toRect-uvyYCjk"
  | "toString-impl" | "updateChangedFlags" | "updateRememberedValue" | "updateScope" => some 1
  | "CoilNonInteractableCells_UfhJqbk$lambda$3" | "CoilNonInteractableCells_UfhJqbk$lambda$6"
  | "areEqual" | "checkNotNullParameter" | "child" | "dashPathEffect" | "drawWithCache"
  | "getAliveCellColor" | "getDeadCellColor" | "graphicsLayer" | "minus-qkQi6aY" | "plus-MK-Hz9U"
  | "put" | "shouldExecute" | "sourceInformation" | "times-7Ah8Wj8" | "times-tuRUvjQ"
  | "to" => some 2
  | "Spacer" | "requiredSize-VpY3zN4" | "sourceInformationMarkerStart" => some 3
  | "Canvas" | "makeShader-mTDiogE$default" | "makeXYWH" | "mutableStateOf$default"
  | "traceEventStart" => some 4
  | "drawSymmetricDashedRect-3IgeMak" => some 6
  | "ImageBitmap-x__-hDU$default" | "drawCells-mJuAut0"
  | "makeShader-lLMeGNU$default" => some 7
  | "CanvasNonInteractableCells-LZQHP4Q" | "SKSLNonInteractableCells-LZQHP4Q"
  | "drawLine-NGM6Ib0" => some 9
  | "CoilNonInteractableCells-UfhJqbk" | "drawRect-AsUm42w$default"
  | "drawRect-n-J9OG0$default" => some 10
  | "drawDashedLine-mmPjGJo" | "drawRoundRect-u-Aw5IA$default" => some 11
  | "drawDashedLine-mmPjGJo$default" => some 13
  | "AsyncImage-sKDTAoQ" => some 16
  | "erase" => some (if desc == "(I)Lorg/jetbrains/skia/Bitmap;" then 1 else 2)
  | "uniform" =>
    match desc with
    | "(Ljava/lang/String;F)V" | "(Ljava/lang/String;I)V" => some 2
    | "(Ljava/lang/String;FF)V" | "(Ljava/lang/String;II)V" => some 3
    | _ => some 5
  | "<init>" =>
    if cls == "kotlin/KotlinNothingValueException" then some 0
    else if cls == "com/alexvanyo/composelife/ui/cells/CellsCoilModel" then some 9
    else some 1
  | "LambdaMetafactory" =>
    if cls == "<invokedynamic-packed>" then
      match desc with
      | "(J)Lkotlin/jvm/functions/Function1;"
      | "(Landroidx/compose/ui/graphics/ShaderBrush;)Lkotlin/jvm/functions/Function1;" => some 17
      | "(Ljava/util/Map;JLandroidx/compose/runtime/MutableState;Landroidx/compose/runtime/MutableState;)Lkotlin/jvm/functions/Function1;" => some 65
      | "(Lcom/alexvanyo/composelife/model/GameOfLifeState;JJLandroidx/compose/ui/unit/IntRect;FLcom/alexvanyo/composelife/preferences/CurrentShape;)Lkotlin/jvm/functions/Function1;" => some 97
      | "(Lcom/alexvanyo/composelife/model/GameOfLifeState;FLandroidx/compose/ui/unit/IntRect;Lcom/alexvanyo/composelife/preferences/CurrentShape;JLandroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 130
      | "(Lorg/jetbrains/skia/RuntimeShaderBuilder;Lcom/alexvanyo/composelife/preferences/CurrentShape;JJLandroidx/compose/ui/unit/IntRect;JFLorg/jetbrains/skia/Bitmap;Lcom/alexvanyo/composelife/model/GameOfLifeState;)Lkotlin/jvm/functions/Function1;" => some 145
      | _ => some 146
    else none
  | _ => none

private def nicrMkCanvasHooks (runDrawCells : NicrCallFn := nicrNoCall) :
    Jvm.JvmHooks NicrExt NicrHeap :=
  mkComposeHooks
    (userEqualsModeled := fun _ => true)
    (userRefEq? := nicrUserRefEq?)
    (userInstanceOf := fun u cls =>
      match u, cls with
      | .f32Quad "RoundRectangle" _ _ _ _, "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" => true
      | _, _ => false)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .sentinel "LocalDensity", "androidx/compose/runtime/CompositionLocal"
      | .f32Quad "Density" _ _ _ _, "androidx/compose/ui/unit/Density"
      | .f32Quad "RoundRectangle" _ _ _ _, "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle"
      | .boxedI64 "IntOffset" _, "androidx/compose/ui/unit/IntOffset" =>
        some (.ext (.user u))
      | _, _ => none)
    (descArity := nicrDescArity)
    (userGetStatic := fun _ cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "INSTANCE" =>
        some (.ext (.user (.sentinel "ComposeLifeTheme")))
      | _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/runtime/Composer", "consume",
          [.ext .composer, .ext (.user (.sentinel "LocalDensity"))] =>
        some (some (.ext (.user (.f32Quad "Density" st.heap.user.densityVal 0 0 0))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/Density", "toPx-0680j_4",
          [.ext (.user (.f32Quad "Density" d _ _ _)), .f32 dp] =>
        some (some (.f32 (dp * d)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/GameOfLifeState", "getCellState",
          [.ext (.user (.handle "GameState" id))] =>
        some (some (.ext (.user (.handle "CellState" id))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/graphics/GraphicsLayerScope", "setTranslationX",
          [.ext (.user (.sentinel "GraphicsLayerScope")), .f32 x] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with translationX := some x } })
      | "androidx/compose/ui/graphics/GraphicsLayerScope", "setTranslationY",
          [.ext (.user (.sentinel "GraphicsLayerScope")), .f32 y] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with translationY := some y } })
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method desc args =>
      match cls, method, desc, args with
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "getAliveCellColor",
          "(Landroidx/compose/runtime/Composer;I)J",
          [.ext (.user (.sentinel "ComposeLifeTheme")), .ext .composer, .i32 _] =>
        some (some (.i64 st.heap.user.aliveCellColor), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "getDeadCellColor",
          "(Landroidx/compose/runtime/Composer;I)J",
          [.ext (.user (.sentinel "ComposeLifeTheme")), .ext .composer, .i32 _] =>
        some (some (.i64 st.heap.user.deadCellColor), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellState", "getAliveCellsInWindow-buPXSGY",
          "(Landroidx/compose/ui/unit/IntRect;)Ljava/lang/Iterable;",
          [.ext (.user (.handle "CellState" _)), .ext (.user (.u32Quad "CellWindow" _ _ _ _))] =>
        let elems : Array NicrVal :=
          (st.heap.user.aliveCells.map fun p => .ext (.user (.boxedI64 "IntOffset" p))).toArray
        let (arrAddr, jh1) := st.jvmHeap.alloc (.objArray "androidx/compose/ui/unit/IntOffset" elems)
        let (listAddr, jh2) := jh1.alloc (.instance "java/util/List" [("arr", .heapRef arrAddr)])
        some (some (.heapRef listAddr), jh2, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "unbox-impl", "()J",
          [.ext (.user (.boxedI64 "IntOffset" p))] =>
        some (some (.i64 p), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getSizeFraction", "()F",
          [.ext (.user (.f32Quad "RoundRectangle" sf _ _ _))] =>
        some (some (.f32 sf), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getCornerFraction", "()F",
          [.ext (.user (.f32Quad "RoundRectangle" _ cf _ _))] =>
        some (some (.f32 cf), st.jvmHeap, st.heap)
      | _, _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/ui/platform/CompositionLocalsKt", "getLocalDensity", [] =>
        some (some (.ext (.user (.sentinel "LocalDensity"))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/graphics/GraphicsLayerModifierKt", "graphicsLayer", [modVal, lamVal] =>
        match extractMods? modVal, extractStr? lamVal with
        | some ms, some lamNm =>
          some (some (.ext (.modifier (ms ++ [.custom "graphicsLayer" [lamNm]]))), st.jvmHeap, st.heap)
        | _, _ => none
      | "androidx/compose/foundation/layout/SizeKt", "requiredSize-VpY3zN4", [modVal, .f32 w, .f32 h] =>
        (extractMods? modVal).map fun ms =>
          (some (.ext (.modifier (ms ++ [.custom "requiredSize" [toString w.toBits, toString h.toBits]]))),
            st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getWidth-impl",
          [.ext (.user (.u32Quad "CellWindow" l _ r _))] =>
        some (some (.i32 (r - l)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getHeight-impl",
          [.ext (.user (.u32Quad "CellWindow" _ t _ b))] =>
        some (some (.i32 (b - t)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getTopLeft-nOcc-ac",
          [.ext (.user (.u32Quad "CellWindow" l t _ _))] =>
        some (some (.i64 (nicrPackU32Pair l t)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getX-impl", [.i64 p] =>
        some (some (.i32 (p >>> 32).toUInt32), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getY-impl", [.i64 p] =>
        some (some (.i32 p.toUInt32), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "minus-qkQi6aY", [.i64 a, .i64 b] =>
        let dx := (a >>> 32).toUInt32 - (b >>> 32).toUInt32
        let dy := a.toUInt32 - b.toUInt32
        some (some (.i64 (nicrPackU32Pair dx dy)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/geometry/Offset", "times-tuRUvjQ", [.i64 o, .f32 s] =>
        some (some (.i64 (nicrPackF32Pair (nicrUnpackHiF32 o * s) (nicrUnpackLoF32 o * s))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/geometry/Offset", "plus-MK-Hz9U", [.i64 a, .i64 b] =>
        some (some (.i64 (nicrPackF32Pair (nicrUnpackHiF32 a + nicrUnpackHiF32 b)
          (nicrUnpackLoF32 a + nicrUnpackLoF32 b))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/geometry/Size", "constructor-impl", [.i64 sz] =>
        some (some (.i64 sz), st.jvmHeap, st.heap)
      | "androidx/compose/ui/graphics/drawscope/DrawScope", "drawRect-n-J9OG0$default",
          [.ext .drawScope, .i64 color, _, _, _, _, _, _, .i32 dfltMask, marker] =>
        if !marker.isNull || (dfltMask &&& 1) != 0 then none
        else some (none, st.jvmHeap, { st.heap with user := { st.heap.user with drawnBgColor := some color } })
      | "androidx/compose/ui/graphics/drawscope/DrawScope", "drawRoundRect-u-Aw5IA$default",
          [.ext .drawScope, .i64 color, .i64 topLeft, .i64 size, .i64 cr, _, _, _, _, .i32 dfltMask, marker] =>
        if !marker.isNull || (dfltMask &&& 15) != 0 then none
        else
          let rr : NicrDrawnRoundRect := { color := color, topLeft := topLeft, size := size, cornerRadius := cr }
          some (none, st.jvmHeap,
            { st.heap with user := { st.heap.user with drawnRoundRects := st.heap.user.drawnRoundRects ++ [rr] } })
      | "com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt", "CanvasNonInteractableCells-LZQHP4Q", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | "com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt", "drawCells-mJuAut0", _ =>
        runDrawCells args st.jvmHeap st.heap
      | _, _, _ => none)

private def nicrCanvasBaseHooks : Jvm.JvmHooks NicrExt NicrHeap := nicrMkCanvasHooks

private def nicrCanvasHooks : Jvm.JvmHooks NicrExt NicrHeap :=
  nicrMkCanvasHooks (fun args jh hp =>
    match args with
    | [.ext .drawScope, .ext (.user (.handle "CellState" csId)), .i64 ac, .i64 dc,
       .ext (.user (.u32Quad "CellWindow" l t r b)), .f32 px,
       .ext (.user (.f32Quad "RoundRectangle" sf cf _ _))] =>
      let call : NicrDrawCellsCall :=
        { cellStateId := csId, aliveColor := ac, deadColor := dc,
          cwLeft := l, cwTop := t, cwRight := r, cwBottom := b,
          px := px, sizeFrac := sf, cornerFrac := cf }
      some (none, jh, { hp with user := { hp.user with drawCellsCalls := hp.user.drawCellsCalls ++ [call] } })
    | _ => none)

private def nicrJvmPackF32Pair (x y : Float32) : UInt64 :=
  (UInt64.ofBitVec (x.toBits.toBitVec.signExtend 64) <<< (32 : UInt64)) |||
    (UInt64.ofBitVec (y.toBits.toBitVec.signExtend 64) &&& (4294967295 : UInt64))

private theorem nicrJvmPackF32Pair_eq (x y : Float32) :
    nicrJvmPackF32Pair x y = nicrPackF32Pair x y :=
  nicr_i2l_pack x.toBits y.toBits

private def nicrExpectedRoundRectWith (pack : Float32 → Float32 → UInt64)
    (aliveColor : UInt64) (left top cellX cellY : UInt32)
    (px sizeFrac cornerFrac : Float32) : NicrDrawnRoundRect :=
  let relOff : UInt64 :=
    pack (Jvm.i32ToFloat32 (cellX - left)) (Jvm.i32ToFloat32 (cellY - top))
  let scaledOff : UInt64 := nicrPackF32Pair (nicrUnpackHiF32 relOff * px) (nicrUnpackLoF32 relOff * px)
  let pad : Float32 := px * ((1.0 : Float32) - sizeFrac) / (2.0 : Float32)
  let padOff : UInt64 := pack pad pad
  let topLeft : UInt64 :=
    nicrPackF32Pair (nicrUnpackHiF32 scaledOff + nicrUnpackHiF32 padOff)
      (nicrUnpackLoF32 scaledOff + nicrUnpackLoF32 padOff)
  let baseSz : UInt64 := pack px px
  let sz : UInt64 := nicrPackF32Pair (nicrUnpackHiF32 baseSz * sizeFrac) (nicrUnpackLoF32 baseSz * sizeFrac)
  let r := px * sizeFrac * cornerFrac
  { color := aliveColor, topLeft := topLeft, size := sz, cornerRadius := pack r r }

private def nicrExpectedRoundRect (aliveColor : UInt64) (left top cellX cellY : UInt32)
    (px sizeFrac cornerFrac : Float32) : NicrDrawnRoundRect :=
  nicrExpectedRoundRectWith nicrPackF32Pair aliveColor left top cellX cellY px sizeFrac cornerFrac

private theorem nicrExpectedRoundRect_eq_jvm (aliveColor : UInt64) (left top cellX cellY : UInt32)
    (px sizeFrac cornerFrac : Float32) :
    nicrExpectedRoundRect aliveColor left top cellX cellY px sizeFrac cornerFrac =
    nicrExpectedRoundRectWith nicrJvmPackF32Pair aliveColor left top cellX cellY px sizeFrac cornerFrac := by
  unfold nicrExpectedRoundRect nicrExpectedRoundRectWith
  simp only [nicrJvmPackF32Pair_eq]

/-- `CanvasNonInteractableCells` emits a `Canvas` with `graphicsLayer` + `requiredSize(dp * w, dp * h)` modifiers,
    captures `pixelOffsetFromCenter` in `lambda$1$0` and `(gameState, aliveColor, deadColor, cellWindow, px, shape)`
    in `lambda$2$0`, and registers an `updateScope` recomposition closure. -/
theorem canvasNonInteractableCells_ui_tree_equiv (useDefaultMod : Bool) (dpSize : Float32)
    (pixelOff aliveColor deadColor : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes nicrCanvasBaseHooks 450 CanvasNonInteractableCellsKt_CanvasNonInteractableCells_prog
        (initComposeState
          [(0, .ext (.user (.handle "GameState" 0))), (1, .f32 dpSize),
           (2, .ext (.user (.u32Quad "CellWindow" 1 2 5 8))),
           (3, .ext (.user (.f32Quad "RoundRectangle" (0.8 : Float32) (0.25 : Float32) 0 0))),
           (4, .i64 pixelOff), (6, .ext (.modifier [])), (7, .ext .composer), (8, .i32 0),
           (9, .i32 (if useDefaultMod then 32 else 0))]
          { user := { densityVal := (2.0 : Float32), aliveCellColor := aliveColor, deadCellColor := deadColor } }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.canvas nicrCanvasLam20Sig
          [.custom "graphicsLayer" [nicrCanvasLam10Sig],
           .custom "requiredSize"
             [toString (dpSize * Jvm.i32ToFloat32 4 + (0.0 : Float32)).toBits,
              toString (dpSize * Jvm.i32ToFloat32 6 + (0.0 : Float32)).toBits]]] ∧
      endSt.heap.updateScopeLambda.isSome = true ∧
      (endSt.heap.lambdas.findSome? fun (_, t, cs) => if t == nicrCanvasLam10Sig then some cs else none) =
        some [.i64 pixelOff] ∧
      (endSt.heap.lambdas.findSome? fun (_, t, cs) => if t == nicrCanvasLam20Sig then some cs else none) =
        some [.ext (.user (.handle "GameState" 0)), .i64 aliveColor, .i64 deadColor,
              .ext (.user (.u32Quad "CellWindow" 1 2 5 8)), .f32 (dpSize * (2.0 : Float32)),
              .ext (.user (.f32Quad "RoundRectangle" (0.8 : Float32) (0.25 : Float32) 0 0))] := by
  cases useDefaultMod <;> jvm_prove

/-- `drawCells` fills the background with `deadColor` and draws one `RoundRectangle` per alive cell
    in `cellWindow` with exact `(topLeft, size, cornerRadius)` geometry (empty and non-empty windows). -/
theorem canvasDrawCells_equiv (aliveColor deadColor : UInt64) (px sizeFrac cornerFrac : Float32) :
    (∃ endSt,
      Jvm.runJvmRes nicrCanvasBaseHooks 100 CanvasNonInteractableCellsKt_drawCells_prog
        (initComposeState
          [(0, .ext .drawScope), (1, .ext (.user (.handle "CellState" 0))),
           (2, .i64 aliveColor), (4, .i64 deadColor),
           (6, .ext (.user (.u32Quad "CellWindow" 10 20 15 25))), (7, .f32 px),
           (8, .ext (.user (.f32Quad "RoundRectangle" sizeFrac cornerFrac 0 0)))]
          { user := { aliveCells := [] } }) = some (.unit, endSt) ∧
      endSt.heap.user.drawnBgColor = some deadColor ∧
      endSt.heap.user.drawnRoundRects = []) ∧
    (∃ endSt,
      Jvm.runJvmRes nicrCanvasBaseHooks 320 CanvasNonInteractableCellsKt_drawCells_prog
        (initComposeState
          [(0, .ext .drawScope), (1, .ext (.user (.handle "CellState" 0))),
           (2, .i64 aliveColor), (4, .i64 deadColor),
           (6, .ext (.user (.u32Quad "CellWindow" 10 20 15 25))), (7, .f32 px),
           (8, .ext (.user (.f32Quad "RoundRectangle" sizeFrac cornerFrac 0 0)))]
          { user := { aliveCells := [nicrPackU32Pair 11 22] } }) =
        some (.unit, endSt) ∧
      endSt.heap.user.drawnBgColor = some deadColor ∧
      endSt.heap.user.drawnRoundRects =
        [nicrExpectedRoundRect aliveColor 10 20 11 22 px sizeFrac cornerFrac]) := by
  constructor
  · jvm_prove
  · rw [nicrExpectedRoundRect_eq_jvm]
    jvm_prove

/-- `CanvasNonInteractableCells`'s `graphicsLayer` lambda negates both X and Y coordinates of `pixelOffsetFromCenter`. -/
theorem canvasNonInteractableCells_graphicsLayer_equiv (pixelOff : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes nicrCanvasBaseHooks 60
        CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_1_0_prog
        (initComposeState [(0, .i64 pixelOff), (2, .ext (.user (.sentinel "GraphicsLayerScope")))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.translationX = some (-nicrUnpackHiF32 pixelOff) ∧
      endSt.heap.user.translationY = some (-nicrUnpackLoF32 pixelOff) := by
  dsimp only [nicrUnpackHiF32, nicrUnpackLoF32]
  rw [← nicr_lshr32_toUInt32 pixelOff, ← nicr_land32_toUInt32 pixelOff]
  jvm_prove

/-- `CanvasNonInteractableCells`'s `onDraw` lambda fetches `gameOfLifeState.cellState` and invokes `drawCells`. -/
theorem canvasNonInteractableCells_onDraw_equiv (aliveColor deadColor : UInt64) (px sizeFrac cornerFrac : Float32) :
    ∃ endSt,
      Jvm.runJvmRes nicrCanvasHooks 40
        CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_2_0_prog
        (initComposeState
          [(0, .ext (.user (.handle "GameState" 0))), (1, .i64 aliveColor), (3, .i64 deadColor),
           (5, .ext (.user (.u32Quad "CellWindow" 2 3 8 9))), (6, .f32 px),
           (7, .ext (.user (.f32Quad "RoundRectangle" sizeFrac cornerFrac 0 0))),
           (8, .ext .drawScope)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.drawCellsCalls =
        [{ cellStateId := 0, aliveColor := aliveColor, deadColor := deadColor,
           cwLeft := 2, cwTop := 3, cwRight := 8, cwBottom := 9,
           px := px, sizeFrac := sizeFrac, cornerFrac := cornerFrac }] := by
  jvm_prove

/-- `CanvasNonInteractableCells`'s recomposition lambda forwards exact arguments + `updateChangedFlags (changed ||| 1)`. -/
theorem canvasNonInteractableCells_recompose_equiv (dpSize : Float32) (pixelOff : UInt64)
    (changed defMask : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes nicrCanvasBaseHooks 30
        CanvasNonInteractableCellsKt_CanvasNonInteractableCells_LZQHP4Q_lambda_3_prog
        (initComposeState
          [(0, .ext (.user (.handle "GameState" 0))), (1, .f32 dpSize),
           (2, .ext (.user (.u32Quad "CellWindow" 0 0 4 4))),
           (3, .ext (.user (.f32Quad "RoundRectangle" (1.0 : Float32) (0.0 : Float32) 0 0))),
           (4, .i64 pixelOff), (6, .ext (.modifier [])), (7, .i32 changed), (8, .i32 defMask),
           (9, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.handle "GameState" 0)), .f32 dpSize,
          .ext (.user (.u32Quad "CellWindow" 0 0 4 4)),
          .ext (.user (.f32Quad "RoundRectangle" (1.0 : Float32) (0.0 : Float32) 0 0)),
          .i64 pixelOff, .ext (.modifier []), .ext .composer,
          .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]] := by
  jvm_prove

/-! ### 2. `CoilNonInteractableCellsKt` (9 programs) -/

private def nicrCoilLam90Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt.CoilNonInteractableCells_UfhJqbk$lambda$9$0:(Ljava/util/Map;JLandroidx/compose/runtime/MutableState;Landroidx/compose/runtime/MutableState;Landroidx/compose/ui/graphics/GraphicsLayerScope;)Lkotlin/Unit;"

private def nicrCoilLam100Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt.CoilNonInteractableCells_UfhJqbk$lambda$10$0:(Ljava/util/Map;JLandroidx/compose/runtime/MutableState;Landroidx/compose/runtime/MutableState;Lcoil3/compose/AsyncImagePainter$State;)Lkotlin/Unit;"

private def nicrMkCoilHooks
    (runCacheKey : NicrCallFn := nicrNoCall)
    (runCoilLam2 : NicrCallFn := nicrNoCall)
    (runCoilLam3 : NicrCallFn := nicrNoCall)
    (runCoilLam5 : NicrCallFn := nicrNoCall)
    (runCoilLam6 : NicrCallFn := nicrNoCall) :
    Jvm.JvmHooks NicrExt NicrHeap :=
  let base : Jvm.JvmHooks NicrExt NicrHeap := mkComposeHooks
    (userEqualsModeled := fun _ => true)
    (userRefEq? := nicrUserRefEq?)
    (userInstanceOf := fun u cls =>
      match u, cls with
      | .painterState "Error" _, "coil3/compose/AsyncImagePainter$State$Error" => true
      | .painterState "Loading" _, "coil3/compose/AsyncImagePainter$State$Loading" => true
      | .painterState "Success" _, "coil3/compose/AsyncImagePainter$State$Success" => true
      | _, _ => false)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .sentinel "LocalDensity", "androidx/compose/runtime/CompositionLocal"
      | .sentinel "LocalLayoutDirection", "androidx/compose/runtime/CompositionLocal"
      | .sentinel "LocalPlatformContext", "androidx/compose/runtime/CompositionLocal"
      | .sentinel "PlatformContext", "coil3/PlatformContext"
      | .sentinel "ContentScaleNone", "androidx/compose/ui/layout/ContentScale"
      | .f32Quad "Density" _ _ _ _, "androidx/compose/ui/unit/Density"
      | .tagged "LayoutDirection" _, "androidx/compose/ui/unit/LayoutDirection"
      | .tagged "MemoryCacheKey" _, "coil3/memory/MemoryCache$Key"
      | .handle "StateMap" _, "androidx/compose/runtime/snapshots/SnapshotStateMap"
      | .handle "StateMap" _, "java/util/Map"
      | .boxedI64 "Offset" _, "androidx/compose/ui/geometry/Offset"
      | .painterState "Empty" _, "coil3/compose/AsyncImagePainter$State"
      | .painterState "Loading" _, "coil3/compose/AsyncImagePainter$State"
      | .painterState "Error" _, "coil3/compose/AsyncImagePainter$State"
      | .painterState "Success" _, "coil3/compose/AsyncImagePainter$State"
      | .painterState "Success" _, "coil3/compose/AsyncImagePainter$State$Success" =>
        some (.ext (.user u))
      | _, _ => none)
    (descArity := nicrDescArity)
    (userGetStatic := fun _ cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "INSTANCE" =>
        some (.ext (.user (.sentinel "ComposeLifeTheme")))
      | "coil3/compose/AsyncImagePainter$State$Empty", "INSTANCE" =>
        some (.ext (.user (.painterState "Empty" none)))
      | "coil3/size/Size", "ORIGINAL" =>
        some (.ext (.user (.sentinel "CoilSizeOriginal")))
      | "coil3/size/Scale", "FILL" =>
        some (.ext (.user (.sentinel "CoilScaleFill")))
      | "androidx/compose/ui/layout/ContentScale", "Companion" =>
        some (.ext (.user (.sentinel "ContentScaleCompanion")))
      | _, _ => none)
    (userInvokeSpecial := fun st cls method desc args =>
      match cls, method, desc, args with
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "<init>",
          "(Lcom/alexvanyo/composelife/model/CellState;Landroidx/compose/ui/unit/Density;Landroidx/compose/ui/unit/LayoutDirection;JJLandroidx/compose/ui/unit/IntRect;FLcom/alexvanyo/composelife/preferences/CurrentShape;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
          [_, .ext (.user (.handle "CellState" csId)), .ext (.user (.f32Quad "Density" dVal _ _ _)),
           .ext (.user (.tagged "LayoutDirection" ld)), .i64 ac, .i64 dc,
           .ext (.user (.u32Quad "CellWindow" l t r b)), .f32 px,
           .ext (.user (.f32Quad "RoundRectangle" sf cf _ _)), .null] =>
        some (some (.ext (.user (.coilModel csId dVal ld ac dc l t r b px sf cf))), st.jvmHeap, st.heap)
      | "coil3/request/ImageRequest$Builder", "<init>", "(Lcoil3/PlatformContext;)V",
          [_, .ext (.user (.sentinel "PlatformContext"))] =>
        some (some (.ext (.user (.imgReq false false false false none))), st.jvmHeap, st.heap)
      | _, _, _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/runtime/Composer", "consume",
          [.ext .composer, .ext (.user (.sentinel "LocalDensity"))] =>
        some (some (.ext (.user (.f32Quad "Density" st.heap.user.densityVal 0 0 0))), st.jvmHeap, st.heap)
      | "androidx/compose/runtime/Composer", "consume",
          [.ext .composer, .ext (.user (.sentinel "LocalLayoutDirection"))] =>
        some (some (.ext (.user (.tagged "LayoutDirection" st.heap.user.layoutDir))), st.jvmHeap, st.heap)
      | "androidx/compose/runtime/Composer", "consume",
          [.ext .composer, .ext (.user (.sentinel "LocalPlatformContext"))] =>
        some (some (.ext (.user (.sentinel "PlatformContext"))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/Density", "toPx-0680j_4",
          [.ext (.user (.f32Quad "Density" d _ _ _)), .f32 dp] =>
        some (some (.f32 (dp * d)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/Density", "getDensity",
          [.ext (.user (.f32Quad "Density" d _ _ _))] =>
        some (some (.f32 d), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/GameOfLifeState", "getCellState",
          [.ext (.user (.handle "GameState" id))] =>
        some (some (.ext (.user (.handle "CellState" id))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/graphics/GraphicsLayerScope", "setTranslationX",
          [.ext (.user (.sentinel "GraphicsLayerScope")), .f32 x] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with translationX := some x } })
      | "androidx/compose/ui/graphics/GraphicsLayerScope", "setTranslationY",
          [.ext (.user (.sentinel "GraphicsLayerScope")), .f32 y] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with translationY := some y } })
      | "java/util/Map", "get", [.ext (.user (.handle "StateMap" mid)), .str k] =>
        let res : NicrVal :=
          match nicrMapLookup st.heap.user.stateMaps mid k with
          | some sid => .ext (.stateRef sid)
          | none => .null
        some (some res, st.jvmHeap, st.heap)
      | "java/util/Map", "clear", [.ext (.user (.handle "StateMap" mid))] =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with stateMaps := nicrMapClear st.heap.user.stateMaps mid } })
      | "java/util/Map", "put", [.ext (.user (.handle "StateMap" mid)), .str k, .ext (.stateRef sid)] =>
        let prev : NicrVal :=
          match nicrMapLookup st.heap.user.stateMaps mid k with
          | some oldSid => .ext (.stateRef oldSid)
          | none => .null
        some (some prev, st.jvmHeap,
          { st.heap with user := { st.heap.user with stateMaps := nicrMapPut st.heap.user.stateMaps mid k sid } })
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method desc args =>
      match cls, method, desc, args with
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "getAliveCellColor",
          "(Landroidx/compose/runtime/Composer;I)J",
          [.ext (.user (.sentinel "ComposeLifeTheme")), .ext .composer, .i32 _] =>
        some (some (.i64 st.heap.user.aliveCellColor), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "getDeadCellColor",
          "(Landroidx/compose/runtime/Composer;I)J",
          [.ext (.user (.sentinel "ComposeLifeTheme")), .ext .composer, .i32 _] =>
        some (some (.i64 st.heap.user.deadCellColor), st.jvmHeap, st.heap)
      | "androidx/compose/ui/geometry/Offset", "unbox-impl", "()J",
          [.ext (.user (.boxedI64 "Offset" p))] =>
        some (some (.i64 p), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "getCellState",
          "()Lcom/alexvanyo/composelife/model/CellState;",
          [.ext (.user (.coilModel csId _ _ _ _ _ _ _ _ _ _ _))] =>
        some (some (.ext (.user (.handle "CellState" csId))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "getDensity",
          "()Landroidx/compose/ui/unit/Density;",
          [.ext (.user (.coilModel _ d _ _ _ _ _ _ _ _ _ _))] =>
        some (some (.ext (.user (.f32Quad "Density" d 0 0 0))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "getLayoutDirection",
          "()Landroidx/compose/ui/unit/LayoutDirection;",
          [.ext (.user (.coilModel _ _ ld _ _ _ _ _ _ _ _ _))] =>
        some (some (.ext (.user (.tagged "LayoutDirection" ld))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "getAliveColor-0d7_KjU", "()J",
          [.ext (.user (.coilModel _ _ _ ac _ _ _ _ _ _ _ _))] =>
        some (some (.i64 ac), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "getDeadColor-0d7_KjU", "()J",
          [.ext (.user (.coilModel _ _ _ _ dc _ _ _ _ _ _ _))] =>
        some (some (.i64 dc), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "getCellWindow-wpbbTek",
          "()Landroidx/compose/ui/unit/IntRect;",
          [.ext (.user (.coilModel _ _ _ _ _ l t r b _ _ _))] =>
        some (some (.ext (.user (.u32Quad "CellWindow" l t r b))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "getScaledCellPixelSize", "()F",
          [.ext (.user (.coilModel _ _ _ _ _ _ _ _ _ px _ _))] =>
        some (some (.f32 px), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "getShape",
          "()Lcom/alexvanyo/composelife/preferences/CurrentShape;",
          [.ext (.user (.coilModel _ _ _ _ _ _ _ _ _ _ sf cf))] =>
        some (some (.ext (.user (.f32Quad "RoundRectangle" sf cf 0 0))), st.jvmHeap, st.heap)
      | "androidx/compose/runtime/snapshots/SnapshotStateMap", "get",
          "(Ljava/lang/Object;)Ljava/lang/Object;",
          [.ext (.user (.handle "StateMap" mid)), .str k] =>
        let res : NicrVal :=
          match nicrMapLookup st.heap.user.stateMaps mid k with
          | some sid => .ext (.stateRef sid)
          | none => .null
        some (some res, st.jvmHeap, st.heap)
      | "coil3/request/ImageRequest$Builder", "data",
          "(Ljava/lang/Object;)Lcoil3/request/ImageRequest$Builder;",
          [.ext (.user (.imgReq false _ so sf pk)), _] =>
        some (some (.ext (.user (.imgReq false true so sf pk))), st.jvmHeap, st.heap)
      | "coil3/request/ImageRequest$Builder", "size",
          "(Lcoil3/size/Size;)Lcoil3/request/ImageRequest$Builder;",
          [.ext (.user (.imgReq false dp _ sf pk)), .ext (.user (.sentinel "CoilSizeOriginal"))] =>
        some (some (.ext (.user (.imgReq false dp true sf pk))), st.jvmHeap, st.heap)
      | "coil3/request/ImageRequest$Builder", "scale",
          "(Lcoil3/size/Scale;)Lcoil3/request/ImageRequest$Builder;",
          [.ext (.user (.imgReq false dp so _ pk)), .ext (.user (.sentinel "CoilScaleFill"))] =>
        some (some (.ext (.user (.imgReq false dp so true pk))), st.jvmHeap, st.heap)
      | "coil3/request/ImageRequest$Builder", "placeholderMemoryCacheKey",
          "(Lcoil3/memory/MemoryCache$Key;)Lcoil3/request/ImageRequest$Builder;",
          [.ext (.user (.imgReq false dp so sf _)), keyVal] =>
        let pk? : Option (Option String) :=
          match keyVal with
          | .null => some none
          | .ext (.user (.tagged "MemoryCacheKey" k)) => some (some k)
          | _ => none
        pk?.map fun pk => (some (.ext (.user (.imgReq false dp so sf pk))), st.jvmHeap, st.heap)
      | "coil3/request/ImageRequest$Builder", "build", "()Lcoil3/request/ImageRequest;",
          [.ext (.user (.imgReq false dp so sf pk))] =>
        some (some (.ext (.user (.imgReq true dp so sf pk))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/layout/ContentScale$Companion", "getNone",
          "()Landroidx/compose/ui/layout/FixedScale;",
          [.ext (.user (.sentinel "ContentScaleCompanion"))] =>
        some (some (.ext (.user (.sentinel "ContentScaleNone"))), st.jvmHeap, st.heap)
      | "coil3/memory/MemoryCache$Key", "getKey", "()Ljava/lang/String;",
          [.ext (.user (.tagged "MemoryCacheKey" k))] =>
        some (some (.str k), st.jvmHeap, st.heap)
      | "coil3/compose/AsyncImagePainter$State$Success", "getResult", "()Lcoil3/request/SuccessResult;",
          [.ext (.user (.painterState "Success" k?))] =>
        some (some (.ext (.user (.painterState "SuccessResult" k?))), st.jvmHeap, st.heap)
      | "coil3/request/SuccessResult", "getMemoryCacheKey", "()Lcoil3/memory/MemoryCache$Key;",
          [.ext (.user (.painterState "SuccessResult" k?))] =>
        let v : NicrVal :=
          match k? with
          | some k => .ext (.user (.tagged "MemoryCacheKey" k))
          | none => .null
        some (some v, st.jvmHeap, st.heap)
      | _, _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/ui/platform/CompositionLocalsKt", "getLocalDensity", [] =>
        some (some (.ext (.user (.sentinel "LocalDensity"))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/platform/CompositionLocalsKt", "getLocalLayoutDirection", [] =>
        some (some (.ext (.user (.sentinel "LocalLayoutDirection"))), st.jvmHeap, st.heap)
      | "coil3/compose/LocalPlatformContext_nonAndroidKt", "getLocalPlatformContext", [] =>
        some (some (.ext (.user (.sentinel "LocalPlatformContext"))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/graphics/GraphicsLayerModifierKt", "graphicsLayer", [modVal, lamVal] =>
        match extractMods? modVal, extractStr? lamVal with
        | some ms, some lamNm =>
          some (some (.ext (.modifier (ms ++ [.custom "graphicsLayer" [lamNm]]))), st.jvmHeap, st.heap)
        | _, _ => none
      | "androidx/compose/foundation/layout/SizeKt", "requiredSize-VpY3zN4", [modVal, .f32 w, .f32 h] =>
        (extractMods? modVal).map fun ms =>
          (some (.ext (.modifier (ms ++ [.custom "requiredSize" [toString w.toBits, toString h.toBits]]))),
            st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getWidth-impl",
          [.ext (.user (.u32Quad "CellWindow" l _ r _))] =>
        some (some (.i32 (r - l)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getHeight-impl",
          [.ext (.user (.u32Quad "CellWindow" _ t _ b))] =>
        some (some (.i32 (b - t)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "toString-impl",
          [.ext (.user (.u32Quad "CellWindow" l t r b))] =>
        some (some (.str (nicrCellWindowToStr l t r b)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/geometry/Offset", "box-impl", [.i64 p] =>
        some (some (.ext (.user (.boxedI64 "Offset" p))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/graphics/Color", "toString-impl", [.i64 c] =>
        some (some (.str (nicrColorToStr c)), st.jvmHeap, st.heap)
      | "androidx/compose/runtime/SnapshotStateKt", "mutableStateMapOf", [] =>
        let mid := st.heap.user.nextStateMapId
        let hp' :=
          { st.heap with
            user :=
              { st.heap.user with
                stateMaps := (mid, []) :: st.heap.user.stateMaps
                nextStateMapId := mid + 1 } }
        some (some (.ext (.user (.handle "StateMap" mid))), st.jvmHeap, hp')
      | "coil3/compose/AsyncImageKt", "AsyncImage-sKDTAoQ",
          [.ext (.user (.imgReq true dp so sf pk)), descVal, .ext (.user (.handle "ImageLoader" _)),
           modVal, _, onStateVal, _, .ext (.user (.sentinel "ContentScaleNone")),
           _, _, _, _, .ext .composer, .i32 _, .i32 _, .i32 _] =>
        match extractMods? modVal, extractStr? onStateVal with
        | some ms, some onStateNm =>
          let props :=
            [("contentDescriptionNull", if descVal.isNull then "true" else "false"),
             ("contentScale", "None"),
             ("onState", onStateNm)]
          let hp' :=
            emitNode
              { st.heap with user := { st.heap.user with lastAsyncImageReq := some (dp, so, sf, pk) } }
              (.custom "AsyncImage" props ms [])
          some (none, st.jvmHeap, hp')
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt", "CoilNonInteractableCells-UfhJqbk", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt", "cacheKey", _ =>
        runCacheKey args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt", "CoilNonInteractableCells_UfhJqbk$lambda$2", _ =>
        runCoilLam2 args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt", "CoilNonInteractableCells_UfhJqbk$lambda$3", _ =>
        runCoilLam3 args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt", "CoilNonInteractableCells_UfhJqbk$lambda$5", _ =>
        runCoilLam5 args st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt", "CoilNonInteractableCells_UfhJqbk$lambda$6", _ =>
        runCoilLam6 args st.jvmHeap st.heap
      | _, _, _ => none)
  { base with formatConcatArgExt := nicrFormatConcat }

private def nicrCoilBaseHooks : Jvm.JvmHooks NicrExt NicrHeap := nicrMkCoilHooks

private def nicrCoilReadState : NicrCallFn := fun args jh hp =>
  match args with
  | [.ext (.stateRef sid)] =>
    (Compose.readMutableState hp.composer sid).map fun (v, comp') => (some v, jh, { hp with composer := comp' })
  | _ => none

private def nicrCoilWriteState : NicrCallFn := fun args jh hp =>
  match args with
  | [.ext (.stateRef sid), newVal] =>
    (Compose.writeMutableState (fun _ _ => false) hp.composer sid newVal).map fun comp' =>
      (none, jh, { hp with composer := comp' })
  | _ => none

private def nicrCoilUiHooks : Jvm.JvmHooks NicrExt NicrHeap :=
  nicrMkCoilHooks
    (runCacheKey := fun args jh hp =>
      match args with
      | [.ext (.user (.coilModel csId _ _ _ _ _ _ _ _ _ _ _))] =>
        some (some (.str ("CellsCoilModel#" ++ toString csId)), jh, hp)
      | _ => none)
    (runCoilLam5 := nicrCoilReadState)

private def nicrCoilHooks : Jvm.JvmHooks NicrExt NicrHeap :=
  nicrMkCoilHooks
    (runCoilLam2 := nicrCoilReadState)
    (runCoilLam3 := nicrCoilWriteState)
    (runCoilLam5 := nicrCoilReadState)
    (runCoilLam6 := nicrCoilWriteState)

/-- `CoilNonInteractableCells` builds a `CellsCoilModel`, remembers painter/cache state & offset map,
    runs `cacheKey` & lifted `lambda$5`, constructs an `ImageRequest` (`ORIGINAL` + `FILL` + `placeholderMemoryCacheKey`),
    emits `AsyncImage` with `graphicsLayer` + `requiredSize` modifiers, and registers `updateScope`. -/
theorem coilNonInteractableCells_ui_tree_equiv (useDefaultMod : Bool) (dpSize : Float32) (pixelOff : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes nicrCoilUiHooks 750 CoilNonInteractableCellsKt_CoilNonInteractableCells_prog
        (initComposeState
          [(0, .ext (.user (.handle "ImageLoader" 0))), (1, .ext (.user (.handle "GameState" 0))),
           (2, .f32 dpSize), (3, .ext (.user (.u32Quad "CellWindow" 0 0 3 5))),
           (4, .ext (.user (.f32Quad "RoundRectangle" (0.75 : Float32) (0.5 : Float32) 0 0))),
           (5, .i64 pixelOff), (7, .ext (.modifier [])), (8, .ext .composer), (9, .i32 0),
           (10, .i32 (if useDefaultMod then 32 else 0))]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "AsyncImage"
          [("contentDescriptionNull", "true"), ("contentScale", "None"), ("onState", nicrCoilLam100Sig)]
          [.custom "graphicsLayer" [nicrCoilLam90Sig],
           .custom "requiredSize"
             [toString (dpSize * Jvm.i32ToFloat32 3 + (0.0 : Float32)).toBits,
              toString (dpSize * Jvm.i32ToFloat32 5 + (0.0 : Float32)).toBits]]
          []] ∧
      endSt.heap.updateScopeLambda.isSome = true ∧
      endSt.heap.user.lastAsyncImageReq = some (true, true, true, none) := by
  cases useDefaultMod <;> jvm_prove

private def nicrExpectedCacheKey (aliveColor deadColor : UInt64)
    (densityVal scaledCellPx sizeFrac cornerFrac : Float32) : String :=
  "com.alexvanyo.composelife.CellsCoilModel(cellState: CellState#7, density: " ++
  nicrFloatToStr densityVal ++ ", layoutDirection: Ltr, aliveColor: " ++
  nicrColorToStr aliveColor ++ ", deadColor: " ++ nicrColorToStr deadColor ++
  ", cellWindow: " ++ nicrCellWindowToStr 1 2 6 8 ++
  ", scaledCellPixelSize: " ++ nicrFloatToStr scaledCellPx ++
  ", shape: RoundRectangle(" ++ nicrFloatToStr sizeFrac ++ "," ++ nicrFloatToStr cornerFrac ++ "))"

private def nicrCacheKeyRaw (aliveColor deadColor : UInt64)
    (densityVal scaledCellPx sizeFrac cornerFrac : Float32) : String :=
  nicrFoldCharsAppend "com.alexvanyo.composelife.CellsCoilModel(cellState: ".toList
    ("CellState#7" ++
      nicrFoldCharsAppend ", density: ".toList
        (nicrFloatToStr densityVal ++
          nicrFoldCharsAppend ", layoutDirection: ".toList
            ("Ltr" ++
              nicrFoldCharsAppend ", aliveColor: ".toList
                (nicrColorToStr aliveColor ++
                  nicrFoldCharsAppend ", deadColor: ".toList
                    (nicrColorToStr deadColor ++
                      nicrFoldCharsAppend ", cellWindow: ".toList
                        (nicrCellWindowToStr 1 2 6 8 ++
                          nicrFoldCharsAppend ", scaledCellPixelSize: ".toList
                            (nicrFloatToStr scaledCellPx ++
                              nicrFoldCharsAppend ", shape: ".toList
                                (("RoundRectangle(" ++ nicrFloatToStr sizeFrac ++ "," ++
                                    nicrFloatToStr cornerFrac ++ ")") ++
                                  nicrFoldCharsAppend ")".toList ""))))))))

private theorem nicrCacheKeyRaw_eq (aliveColor deadColor : UInt64)
    (densityVal scaledCellPx sizeFrac cornerFrac : Float32) :
    nicrCacheKeyRaw aliveColor deadColor densityVal scaledCellPx sizeFrac cornerFrac =
    nicrExpectedCacheKey aliveColor deadColor densityVal scaledCellPx sizeFrac cornerFrac := by
  unfold nicrCacheKeyRaw nicrExpectedCacheKey
  simp only [nicrFoldCharsAppend_eq, String.ofList_toList, String.append_empty, String.append_assoc]
  rfl

private def nicrCacheKeyHooks : Jvm.JvmHooks NicrExt NicrHeap :=
  { formatConcatArgExt := nicrFormatConcat
    stepInvokeInterface := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "androidx/compose/ui/unit/Density", "getDensity", "()F",
          .ext (.user (.f32Quad "Density" d _ _ _)) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 d :: rest })
      | _, _, _, _ => .inr none
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "getCellState",
          "()Lcom/alexvanyo/composelife/model/CellState;",
          .ext (.user (.coilModel csId _ _ _ _ _ _ _ _ _ _ _)) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.user (.handle "CellState" csId)) :: rest })
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "getDensity",
          "()Landroidx/compose/ui/unit/Density;",
          .ext (.user (.coilModel _ d _ _ _ _ _ _ _ _ _ _)) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.user (.f32Quad "Density" d 0 0 0)) :: rest })
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "getLayoutDirection",
          "()Landroidx/compose/ui/unit/LayoutDirection;",
          .ext (.user (.coilModel _ _ ld _ _ _ _ _ _ _ _ _)) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.user (.tagged "LayoutDirection" ld)) :: rest })
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "getAliveColor-0d7_KjU", "()J",
          .ext (.user (.coilModel _ _ _ ac _ _ _ _ _ _ _ _)) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 ac :: rest })
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "getDeadColor-0d7_KjU", "()J",
          .ext (.user (.coilModel _ _ _ _ dc _ _ _ _ _ _ _)) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 dc :: rest })
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "getCellWindow-wpbbTek",
          "()Landroidx/compose/ui/unit/IntRect;",
          .ext (.user (.coilModel _ _ _ _ _ l t r b _ _ _)) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.user (.u32Quad "CellWindow" l t r b)) :: rest })
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "getScaledCellPixelSize", "()F",
          .ext (.user (.coilModel _ _ _ _ _ _ _ _ _ px _ _)) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 px :: rest })
      | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "getShape",
          "()Lcom/alexvanyo/composelife/preferences/CurrentShape;",
          .ext (.user (.coilModel _ _ _ _ _ _ _ _ _ _ sf cf)) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.user (.f32Quad "RoundRectangle" sf cf 0 0)) :: rest })
      | _, _, _, _ => .inr none
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "androidx/compose/ui/graphics/Color", "toString-impl", "(J)Ljava/lang/String;",
          .i64 c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str (nicrColorToStr c) :: rest })
      | "com/alexvanyo/composelife/model/CellWindow", "toString-impl",
          "(Landroidx/compose/ui/unit/IntRect;)Ljava/lang/String;",
          .ext (.user (.u32Quad "CellWindow" l t r b)) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str (nicrCellWindowToStr l t r b) :: rest })
      | _, _, _, _ => .inr none }

/-- `CellsCoilModel.cacheKey()` formats all 8 model fields via `makeConcatWithConstants`. -/
theorem coilCacheKey_equiv (aliveColor deadColor : UInt64) (densityVal scaledCellPx sizeFrac cornerFrac : Float32) :
    ∃ endSt,
      Jvm.runJvmRes nicrCacheKeyHooks 40 CoilNonInteractableCellsKt_cacheKey_prog
        (initComposeState
          [(0, .ext (.user (.coilModel 7 densityVal "Ltr" aliveColor deadColor 1 2 6 8
            scaledCellPx sizeFrac cornerFrac)))]) =
        some (.str (nicrExpectedCacheKey aliveColor deadColor densityVal scaledCellPx sizeFrac cornerFrac), endSt) := by
  rw [← nicrCacheKeyRaw_eq]
  jvm_prove

private inductive NicrPainterTag where
  | empty | loading | error | success
  deriving DecidableEq

private def nicrPainterOfTag (k : String) : NicrPainterTag → NicrVal
  | .empty => .ext (.user (.painterState "Empty" none))
  | .loading => .ext (.user (.painterState "Loading" none))
  | .error => .ext (.user (.painterState "Error" none))
  | .success => .ext (.user (.painterState "Success" (some k)))

private def nicrHeapWithTwoStates (v0 v1 : NicrVal) (maps : List (Nat × List (String × Nat)) := []) : NicrHeap :=
  let (_, c1) := Compose.allocMutableState {} v0
  let (_, c2) := Compose.allocMutableState c1 v1
  { composer := c2, user := { stateMaps := maps } }

/-- Delegate getter `CoilNonInteractableCells_UfhJqbk$lambda$2` reads `AsyncImagePainter.State` from `MutableState`. -/
theorem coilStateDelegate_get_equiv (tag : NicrPainterTag) (keyStr : String) :
    let stVal := nicrPainterOfTag keyStr tag
    ∃ endSt,
      Jvm.runJvmRes nicrCoilBaseHooks 30
        CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_2_prog
        (initComposeState [(0, .ext (.stateRef 0))] (nicrHeapWithTwoStates stVal .null)) =
        some (stVal, endSt) := by
  cases tag <;> dsimp only [nicrPainterOfTag] <;> jvm_prove

/-- Delegate setter `CoilNonInteractableCells_UfhJqbk$lambda$3` writes `AsyncImagePainter.State` to `MutableState`. -/
theorem coilStateDelegate_set_equiv (tag : NicrPainterTag) (keyStr : String) :
    let newVal := nicrPainterOfTag keyStr tag
    ∃ endSt,
      Jvm.runJvmRes nicrCoilBaseHooks 30
        CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_3_prog
        (initComposeState [(0, .ext (.stateRef 0)), (1, newVal)]
          (nicrHeapWithTwoStates (.ext (.user (.painterState "Empty" none))) .null)) =
        some (.unit, endSt) ∧
      (Compose.readMutableState endSt.heap.composer 0).map Prod.fst = some newVal := by
  cases tag <;> dsimp only [nicrPainterOfTag] <;> jvm_prove

/-- Delegate getter `CoilNonInteractableCells_UfhJqbk$lambda$5` reads nullable `MemoryCache.Key` from `MutableState`. -/
theorem coilPrevCacheKeyDelegate_get_equiv (hasKey : Bool) (keyStr : String) :
    ∃ endSt,
      Jvm.runJvmRes nicrCoilBaseHooks 30
        CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_5_prog
        (initComposeState [(0, .ext (.stateRef 1))]
          (nicrHeapWithTwoStates (.ext (.user (.painterState "Empty" none)))
            (if hasKey then .ext (.user (.tagged "MemoryCacheKey" keyStr)) else .null))) =
        some (if hasKey then .ext (.user (.tagged "MemoryCacheKey" keyStr)) else .null, endSt) := by
  cases hasKey <;> jvm_prove

/-- Delegate setter `CoilNonInteractableCells_UfhJqbk$lambda$6` writes nullable `MemoryCache.Key` to `MutableState`. -/
theorem coilPrevCacheKeyDelegate_set_equiv (hasKey : Bool) (keyStr : String) :
    ∃ endSt,
      Jvm.runJvmRes nicrCoilBaseHooks 30
        CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_6_prog
        (initComposeState
          [(0, .ext (.stateRef 1)),
           (1, if hasKey then .ext (.user (.tagged "MemoryCacheKey" keyStr)) else .null)]
          (nicrHeapWithTwoStates (.ext (.user (.painterState "Empty" none))) .null)) =
        some (.unit, endSt) ∧
      (Compose.readMutableState endSt.heap.composer 1).map Prod.fst =
        some (if hasKey then .ext (.user (.tagged "MemoryCacheKey" keyStr)) else .null) := by
  cases hasKey <;> jvm_prove

private def nicrLoadingHitHeap (cachedOff : UInt64) : NicrHeap :=
  let (_, c1) := Compose.allocMutableState {} (.ext (.user (.painterState "Loading" none)))
  let (_, c2) := Compose.allocMutableState c1 (.ext (.user (.tagged "MemoryCacheKey" "prev")))
  let (_, c3) := Compose.allocMutableState c2 (.ext (.user (.boxedI64 "Offset" cachedOff)))
  { composer := c3, user := { stateMaps := [(1, [("prev", 2)])] } }

/-- `CoilNonInteractableCells`'s `graphicsLayer` lambda (`lambda$9$0`) leaves translation unset on `Empty`/`Error`
    or `Loading` cache miss, uses `-cachedOffset` on `Loading` cache hit, and uses `-pixelOffset` on `Success`. -/
theorem coilGraphicsLayer_equiv (pixelOff cachedOff : UInt64) :
    let slots : List (Nat × NicrVal) :=
      [(0, .ext (.user (.handle "StateMap" 1))), (1, .i64 pixelOff),
       (3, .ext (.stateRef 0)), (4, .ext (.stateRef 1)),
       (5, .ext (.user (.sentinel "GraphicsLayerScope")))]
    (∃ endSt,
      Jvm.runJvmRes nicrCoilHooks 160
        CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_9_0_prog
        (initComposeState slots (nicrHeapWithTwoStates (.ext (.user (.painterState "Empty" none))) .null [(1, [])])) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.translationX = none ∧ endSt.heap.user.translationY = none) ∧
    (∃ endSt,
      Jvm.runJvmRes nicrCoilHooks 160
        CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_9_0_prog
        (initComposeState slots (nicrHeapWithTwoStates (.ext (.user (.painterState "Error" none))) .null [(1, [])])) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.translationX = none ∧ endSt.heap.user.translationY = none) ∧
    (∃ endSt,
      Jvm.runJvmRes nicrCoilHooks 160
        CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_9_0_prog
        (initComposeState slots (nicrHeapWithTwoStates (.ext (.user (.painterState "Loading" none))) .null [(1, [])])) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.translationX = none ∧ endSt.heap.user.translationY = none) ∧
    (∃ endSt,
      Jvm.runJvmRes nicrCoilHooks 160
        CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_9_0_prog
        (initComposeState slots (nicrLoadingHitHeap cachedOff)) = some (.ext .unitObj, endSt) ∧
      endSt.heap.user.translationX = some (-nicrUnpackHiF32 cachedOff) ∧
      endSt.heap.user.translationY = some (-nicrUnpackLoF32 cachedOff)) ∧
    (∃ endSt,
      Jvm.runJvmRes nicrCoilHooks 160
        CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_9_0_prog
        (initComposeState slots
          (nicrHeapWithTwoStates (.ext (.user (.painterState "Success" (some "k")))) .null [(1, [])])) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.translationX = some (-nicrUnpackHiF32 pixelOff) ∧
      endSt.heap.user.translationY = some (-nicrUnpackLoF32 pixelOff)) := by
  dsimp only [nicrUnpackHiF32, nicrUnpackLoF32]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · rw [← nicr_lshr32_toUInt32 cachedOff, ← nicr_land32_toUInt32 cachedOff]
    jvm_prove
  · rw [← nicr_lshr32_toUInt32 pixelOff, ← nicr_land32_toUInt32 pixelOff]
    jvm_prove

/-- `CoilNonInteractableCells`'s `onState` lambda (`lambda$10$0`) updates `state`, leaves cache untouched on
    `Empty`/`Loading`, clears `previousCacheKey` and offset map on `Error`, and replaces them on `Success`. -/
theorem coilOnState_equiv (pixelOff : UInt64) :
    let initHp : NicrHeap :=
      nicrHeapWithTwoStates
        (.ext (.user (.painterState "Empty" none)))
        (.ext (.user (.tagged "MemoryCacheKey" "old")))
        [(1, [("old", 99)])]
    let mkSlots (stVal : NicrVal) : List (Nat × NicrVal) :=
      [(0, .ext (.user (.handle "StateMap" 1))), (1, .i64 pixelOff),
       (3, .ext (.stateRef 0)), (4, .ext (.stateRef 1)), (5, stVal)]
    (∃ endSt,
      Jvm.runJvmRes nicrCoilHooks 100
        CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_10_0_prog
        (initComposeState (mkSlots (.ext (.user (.painterState "Loading" none)))) initHp) =
        some (.ext .unitObj, endSt) ∧
      (Compose.readMutableState endSt.heap.composer 0).map Prod.fst =
        some (.ext (.user (.painterState "Loading" none))) ∧
      (Compose.readMutableState endSt.heap.composer 1).map Prod.fst =
        some (.ext (.user (.tagged "MemoryCacheKey" "old"))) ∧
      endSt.heap.user.stateMaps = [(1, [("old", 99)])]) ∧
    (∃ endSt,
      Jvm.runJvmRes nicrCoilHooks 100
        CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_10_0_prog
        (initComposeState (mkSlots (.ext (.user (.painterState "Error" none)))) initHp) =
        some (.ext .unitObj, endSt) ∧
      (Compose.readMutableState endSt.heap.composer 0).map Prod.fst =
        some (.ext (.user (.painterState "Error" none))) ∧
      (Compose.readMutableState endSt.heap.composer 1).map Prod.fst = some .null ∧
      endSt.heap.user.stateMaps = [(1, [])]) ∧
    (∃ endSt,
      Jvm.runJvmRes nicrCoilHooks 100
        CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_10_0_prog
        (initComposeState (mkSlots (.ext (.user (.painterState "Success" (some "newKey"))))) initHp) =
        some (.ext .unitObj, endSt) ∧
      (Compose.readMutableState endSt.heap.composer 0).map Prod.fst =
        some (.ext (.user (.painterState "Success" (some "newKey")))) ∧
      (Compose.readMutableState endSt.heap.composer 1).map Prod.fst =
        some (.ext (.user (.tagged "MemoryCacheKey" "newKey"))) ∧
      endSt.heap.user.stateMaps = [(1, [("newKey", 2)])] ∧
      (Compose.readMutableState endSt.heap.composer 2).map Prod.fst =
        some (.ext (.user (.boxedI64 "Offset" pixelOff)))) ∧
    (∃ endSt,
      Jvm.runJvmRes nicrCoilHooks 100
        CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_10_0_prog
        (initComposeState (mkSlots (.ext (.user (.painterState "Success" none)))) initHp) =
        some (.ext .unitObj, endSt) ∧
      (Compose.readMutableState endSt.heap.composer 1).map Prod.fst = some .null ∧
      endSt.heap.user.stateMaps = [(1, [])]) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- `CoilNonInteractableCells`'s recomposition lambda (`lambda$11`) forwards exact arguments + `updateChangedFlags`. -/
theorem coilNonInteractableCells_recompose_equiv (dpSize : Float32) (pixelOff : UInt64)
    (changed defMask : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes nicrCoilBaseHooks 30
        CoilNonInteractableCellsKt_CoilNonInteractableCells_UfhJqbk_lambda_11_prog
        (initComposeState
          [(0, .ext (.user (.handle "ImageLoader" 0))), (1, .ext (.user (.handle "GameState" 0))),
           (2, .f32 dpSize), (3, .ext (.user (.u32Quad "CellWindow" 0 0 4 4))),
           (4, .ext (.user (.f32Quad "RoundRectangle" (1.0 : Float32) (0.0 : Float32) 0 0))),
           (5, .i64 pixelOff), (7, .ext (.modifier [])),
           (8, .i32 changed), (9, .i32 defMask), (10, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.handle "ImageLoader" 0)), .ext (.user (.handle "GameState" 0)),
          .f32 dpSize, .ext (.user (.u32Quad "CellWindow" 0 0 4 4)),
          .ext (.user (.f32Quad "RoundRectangle" (1.0 : Float32) (0.0 : Float32) 0 0)),
          .i64 pixelOff, .ext (.modifier []), .ext .composer,
          .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]] := by
  jvm_prove

/-! ### 3. `DashedDrawingKt` (2 programs) & `DashedDrawing_nonAndroidKt` (2 programs) -/

private inductive NicrDashedExt where
  | drawScope
  | pathEffectComp
  | strokeComp
  | drawScopeComp
  | boxedOffset (packed : UInt64)
  | rect (l t r b : Float32)
  | dashPathEffect (intervals : List Float32) (phase : Float32)
  deriving DecidableEq, Repr, Inhabited

private structure NicrDrawnLine where
  color : UInt64
  start : UInt64
  endPt : UInt64
  strokeWidth : Float32
  cap : UInt32
  intervals : List Float32
  phase : Float32
  alpha : Float32
  colorFilterNull : Bool
  blendMode : UInt32
  deriving DecidableEq, Repr, Inhabited

private structure NicrSymRectCall where
  color : UInt64
  strokeWidth : Float32
  intervals : List Float32
  phase : Float32
  left : Float32
  top : Float32
  right : Float32
  bottom : Float32
  deriving DecidableEq, Repr, Inhabited

private structure NicrDashedHeap where
  drawScopeSize : UInt64 := nicrPackF32Pair (100.0 : Float32) (80.0 : Float32)
  drawnLines : List NicrDrawnLine := []
  symRectCalls : List NicrSymRectCall := []
  deriving DecidableEq, Repr, Inhabited

private abbrev NicrDashedVal := Jvm.JvmVal NicrDashedExt
private abbrev NicrDashedState := Jvm.JvmState NicrDashedExt NicrDashedHeap

private def initDashedState (slots : List (Nat × NicrDashedVal))
    (hp : NicrDashedHeap := {}) (jh : Jvm.JvmHeap NicrDashedExt := {}) : NicrDashedState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private abbrev NicrDashedCallFn :=
  List NicrDashedVal → Jvm.JvmHeap NicrDashedExt → NicrDashedHeap →
    Option (Jvm.JvmHeap NicrDashedExt × NicrDashedHeap)

private def nicrDashedNoCall : NicrDashedCallFn := fun _ _ _ => none

private def nicrEvalDashedVoid (hooks : Jvm.JvmHooks NicrDashedExt NicrDashedHeap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) : NicrDashedCallFn :=
  fun args jh hp =>
    let st0 := Jvm.initJvmState (argsToLocalSlots args) (.i32 0) hp jh
    match Jvm.runJvmResFast hooks fuel prog 0 prog st0 with
    | some (_, endSt) => some (endSt.jvmHeap, endSt.heap)
    | none => none

private def nicrMkDashedHooks
    (runDrawDashedLine : NicrDashedCallFn := nicrDashedNoCall)
    (runDrawDashedLineDefault : NicrDashedCallFn := nicrDashedNoCall)
    (runDrawSymDashedRect : NicrDashedCallFn := nicrDashedNoCall) :
    Jvm.JvmHooks NicrDashedExt NicrDashedHeap :=
  { checkCast := fun cls v =>
      match v, cls with
      | .ext (.boxedOffset p), "androidx/compose/ui/geometry/Offset" => some (.ext (.boxedOffset p))
      | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
    resolveStatic := fun _ cls field _ =>
      match cls, field with
      | "androidx/compose/ui/graphics/PathEffect", "Companion" => some (.ext .pathEffectComp)
      | "androidx/compose/ui/graphics/drawscope/Stroke", "Companion" => some (.ext .strokeComp)
      | "androidx/compose/ui/graphics/drawscope/DrawScope", "Companion" => some (.ext .drawScopeComp)
      | _, _ => none
    stepInvokeInterface := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "androidx/compose/ui/graphics/drawscope/DrawScope", "getSize-NH-jbRc", "()J",
          .ext .drawScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.drawScopeSize :: rest })
      | "androidx/compose/ui/graphics/drawscope/DrawScope", "drawLine-NGM6Ib0",
          "(JJJFILandroidx/compose/ui/graphics/PathEffect;FLandroidx/compose/ui/graphics/ColorFilter;I)V",
          .i32 bm :: cf :: .f32 alpha :: .ext (.dashPathEffect ivs ph) :: .i32 cap :: .f32 sw ::
            .i64 endPt :: .i64 start :: .i64 color :: .ext .drawScope :: rest =>
        let entry : NicrDrawnLine :=
          { color := color, start := start, endPt := endPt, strokeWidth := sw,
            cap := cap, intervals := ivs, phase := ph, alpha := alpha,
            colorFilterNull := cf.isNull, blendMode := bm }
        .inl (some { st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with drawnLines := st.heap.drawnLines ++ [entry] } })
      | _, _, _, _ => .inr none
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "androidx/compose/ui/geometry/Offset", "unbox-impl", "()J",
          .ext (.boxedOffset p) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
      | "androidx/compose/ui/geometry/Rect", "getTopLeft-F1C5BW0", "()J",
          .ext (.rect l t _ _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (nicrPackF32Pair l t) :: rest })
      | "androidx/compose/ui/geometry/Rect", "getTopRight-F1C5BW0", "()J",
          .ext (.rect _ t r _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (nicrPackF32Pair r t) :: rest })
      | "androidx/compose/ui/geometry/Rect", "getBottomLeft-F1C5BW0", "()J",
          .ext (.rect l _ _ b) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (nicrPackF32Pair l b) :: rest })
      | "androidx/compose/ui/geometry/Rect", "getBottomRight-F1C5BW0", "()J",
          .ext (.rect _ _ r b) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (nicrPackF32Pair r b) :: rest })
      | "androidx/compose/ui/geometry/Rect", "getTopCenter-F1C5BW0", "()J",
          .ext (.rect l t r _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (nicrPackF32Pair (l + (r - l) / (2.0 : Float32)) t) :: rest })
      | "androidx/compose/ui/geometry/Rect", "getBottomCenter-F1C5BW0", "()J",
          .ext (.rect l _ r b) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (nicrPackF32Pair (l + (r - l) / (2.0 : Float32)) b) :: rest })
      | "androidx/compose/ui/geometry/Rect", "getCenterLeft-F1C5BW0", "()J",
          .ext (.rect l t _ b) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (nicrPackF32Pair l (t + (b - t) / (2.0 : Float32))) :: rest })
      | "androidx/compose/ui/geometry/Rect", "getCenterRight-F1C5BW0", "()J",
          .ext (.rect _ t r b) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (nicrPackF32Pair r (t + (b - t) / (2.0 : Float32))) :: rest })
      | "kotlin/Pair", "component1", "()Ljava/lang/Object;", .pair a _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := a :: rest })
      | "kotlin/Pair", "component2", "()Ljava/lang/Object;", .pair _ b :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := b :: rest })
      | "androidx/compose/ui/graphics/PathEffect$Companion", "dashPathEffect",
          "([FF)Landroidx/compose/ui/graphics/PathEffect;",
          .f32 ph :: .heapRef arrAddr :: .ext .pathEffectComp :: rest =>
        match st.jvmHeap.get? arrAddr with
        | some (.floatArray elems) =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.dashPathEffect elems.toList ph) :: rest })
        | _ => .inr none
      | "androidx/compose/ui/graphics/drawscope/Stroke$Companion", "getDefaultCap-KaPHkGw", "()I",
          .ext .strokeComp :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "androidx/compose/ui/graphics/drawscope/DrawScope$Companion", "getDefaultBlendMode-0nO6VwU", "()I",
          .ext .drawScopeComp :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 3 :: rest })
      | _, _, _, _ => .inr none
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "androidx/compose/ui/geometry/Offset", "box-impl", "(J)Landroidx/compose/ui/geometry/Offset;",
          .i64 p :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset p) :: rest })
      | "kotlin/TuplesKt", "to", "(Ljava/lang/Object;Ljava/lang/Object;)Lkotlin/Pair;",
          b :: a :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
      | "androidx/compose/ui/geometry/SizeKt", "toRect-uvyYCjk", "(J)Landroidx/compose/ui/geometry/Rect;",
          .i64 sz :: rest =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext (.rect (0.0 : Float32) (0.0 : Float32) (nicrUnpackHiF32 sz) (nicrUnpackLoF32 sz)) :: rest })
      | "com/alexvanyo/composelife/ui/cells/DashedDrawing_nonAndroidKt", "drawDashedLine-mmPjGJo",
          "(Landroidx/compose/ui/graphics/drawscope/DrawScope;JJJ[FFFIFLandroidx/compose/ui/graphics/ColorFilter;I)V",
          a10 :: a9 :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
        match runDrawDashedLine [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] st.jvmHeap st.heap with
        | some (jh', hp') => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/cells/DashedDrawing_nonAndroidKt", "drawDashedLine-mmPjGJo$default",
          "(Landroidx/compose/ui/graphics/drawscope/DrawScope;JJJ[FFFIFLandroidx/compose/ui/graphics/ColorFilter;IILjava/lang/Object;)V",
          a12 :: a11 :: a10 :: a9 :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
        match runDrawDashedLineDefault [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] st.jvmHeap st.heap with
        | some (jh', hp') => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/cells/DashedDrawingKt", "drawSymmetricDashedRect-3IgeMak",
          "(Landroidx/compose/ui/graphics/drawscope/DrawScope;JF[FFLandroidx/compose/ui/geometry/Rect;)V",
          a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
        match runDrawSymDashedRect [a0, a1, a2, a3, a4, a5] st.jvmHeap st.heap with
        | some (jh', hp') => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' })
        | none => .inr none
      | _, _, _, _ => .inr none }

private def nicrDashedBaseHooks : Jvm.JvmHooks NicrDashedExt NicrDashedHeap := nicrMkDashedHooks

private def nicrDashedDefaultHooks : Jvm.JvmHooks NicrDashedExt NicrDashedHeap :=
  nicrMkDashedHooks
    (runDrawDashedLine := fun args jh hp =>
      match args with
      | [.ext .drawScope, .i64 color, .i64 start, .i64 endPt, .heapRef arrAddr,
         .f32 phase, .f32 strokeW, .i32 cap, .f32 alpha, cf, .i32 blendMode] =>
        match jh.get? arrAddr with
        | some (.floatArray elems) =>
          let entry : NicrDrawnLine :=
            { color := color, start := start, endPt := endPt, strokeWidth := strokeW,
              cap := cap, intervals := elems.toList, phase := phase, alpha := alpha,
              colorFilterNull := cf.isNull, blendMode := blendMode }
          some (jh, { hp with drawnLines := hp.drawnLines ++ [entry] })
        | _ => none
      | _ => none)

private def nicrDashedRectHooks : Jvm.JvmHooks NicrDashedExt NicrDashedHeap :=
  nicrMkDashedHooks
    (runDrawDashedLineDefault :=
      nicrEvalDashedVoid nicrDashedDefaultHooks 80 DashedDrawing_nonAndroidKt_drawDashedLine_mmPjGJo_default_prog)

private def nicrDashedRectDefaultHooks : Jvm.JvmHooks NicrDashedExt NicrDashedHeap :=
  nicrMkDashedHooks
    (runDrawSymDashedRect := fun args jh hp =>
      match args with
      | [.ext .drawScope, .i64 color, .f32 strokeW, .heapRef arrAddr, .f32 phase, .ext (.rect l t r b)] =>
        match jh.get? arrAddr with
        | some (.floatArray elems) =>
          let call : NicrSymRectCall :=
            { color := color, strokeWidth := strokeW, intervals := elems.toList, phase := phase,
              left := l, top := t, right := r, bottom := b }
          some (jh, { hp with symRectCalls := hp.symRectCalls ++ [call] })
        | _ => none
      | _ => none)

private def nicrExpectedDashedRectLines (color : UInt64) (strokeW : Float32) (ivs : List Float32)
    (phase : Float32) (l t r b : Float32) : List NicrDrawnLine :=
  let mx := l + (r - l) / (2.0 : Float32)
  let my := t + (b - t) / (2.0 : Float32)
  let tl := nicrPackF32Pair l t
  let tr := nicrPackF32Pair r t
  let bl := nicrPackF32Pair l b
  let br := nicrPackF32Pair r b
  let tc := nicrPackF32Pair mx t
  let bc := nicrPackF32Pair mx b
  let cl := nicrPackF32Pair l my
  let cr := nicrPackF32Pair r my
  let mk (s e : UInt64) : NicrDrawnLine :=
    { color := color, start := s, endPt := e, strokeWidth := strokeW,
      cap := 0, intervals := ivs, phase := phase, alpha := (1.0 : Float32),
      colorFilterNull := true, blendMode := 3 }
  [mk tc tl, mk tc tr, mk cl tl, mk cl bl, mk bc bl, mk bc br, mk cr tr, mk cr br]

/-- `drawDashedLine` constructs `PathEffect.dashPathEffect(intervals, phase)` and invokes `DrawScope.drawLine`. -/
theorem drawDashedLine_equiv (color startPt endPt : UInt64) (phase strokeW alpha : Float32)
    (cap blendMode : UInt32) (iv0 iv1 : Float32) :
    ∃ endSt,
      Jvm.runJvmRes nicrDashedBaseHooks 40 DashedDrawing_nonAndroidKt_drawDashedLine_prog
        (initDashedState
          [(0, .ext .drawScope), (1, .i64 color), (3, .i64 startPt), (5, .i64 endPt),
           (7, .heapRef 0), (8, .f32 phase), (9, .f32 strokeW), (10, .i32 cap),
           (11, .f32 alpha), (12, .null), (13, .i32 blendMode)]
          {} { objects := #[.floatArray #[iv0, iv1]] }) =
        some (.unit, endSt) ∧
      endSt.heap.drawnLines =
        [{ color := color, start := startPt, endPt := endPt, strokeWidth := strokeW,
           cap := cap, intervals := [iv0, iv1], phase := phase, alpha := alpha,
           colorFilterNull := true, blendMode := blendMode }] := by
  jvm_prove

private inductive NicrDashedMaskCase where
  | noneDefault | allDefault | onlyPhase | onlyStroke | onlyCap | onlyAlpha | onlyCf | onlyBlend | rectCallerMask
  deriving DecidableEq

private def nicrDashedMaskBits : NicrDashedMaskCase → UInt32
  | .noneDefault => 0
  | .allDefault => 1008
  | .onlyPhase => 16
  | .onlyStroke => 32
  | .onlyCap => 64
  | .onlyAlpha => 128
  | .onlyCf => 256
  | .onlyBlend => 512
  | .rectCallerMask => 960

/-- `drawDashedLine$default` resolves all 6 optional parameter masks (phase=16, strokeWidth=32, cap=64,
    alpha=128, colorFilter=256, blendMode=512, none=0, all=1008, and `drawSymmetricDashedRect`'s mask=960)
    before delegating to `drawDashedLine`. -/
theorem drawDashedLine_default_equiv (mc : NicrDashedMaskCase)
    (color startPt endPt : UInt64) (phase strokeW alpha : Float32) (cap blendMode : UInt32) (iv0 iv1 : Float32) :
    let mask := nicrDashedMaskBits mc
    ∃ endSt,
      Jvm.runJvmRes nicrDashedDefaultHooks 80 DashedDrawing_nonAndroidKt_drawDashedLine_mmPjGJo_default_prog
        (initDashedState
          [(0, .ext .drawScope), (1, .i64 color), (3, .i64 startPt), (5, .i64 endPt),
           (7, .heapRef 0), (8, .f32 phase), (9, .f32 strokeW), (10, .i32 cap),
           (11, .f32 alpha), (12, .null), (13, .i32 blendMode), (14, .i32 mask), (15, .null)]
          {} { objects := #[.floatArray #[iv0, iv1]] }) =
        some (.unit, endSt) ∧
      endSt.heap.drawnLines =
        [{ color := color, start := startPt, endPt := endPt,
           strokeWidth := if (mask &&& 32) != 0 then (0.0 : Float32) else strokeW,
           cap := if (mask &&& 64) != 0 then 0 else cap, intervals := [iv0, iv1],
           phase := if (mask &&& 16) != 0 then (0.0 : Float32) else phase,
           alpha := if (mask &&& 128) != 0 then (1.0 : Float32) else alpha,
           colorFilterNull := true,
           blendMode := if (mask &&& 512) != 0 then 3 else blendMode }] := by
  cases mc <;> dsimp only [nicrDashedMaskBits] <;> jvm_prove

/-- `drawSymmetricDashedRect` draws all 8 symmetric half-edge dashed line segments from side midpoints
    to corners, executing lifted `drawDashedLine$default` → `drawDashedLine`. -/
theorem drawSymmetricDashedRect_equiv (color : UInt64) (strokeW phase l t r b iv0 iv1 : Float32) :
    ∃ endSt,
      Jvm.runJvmRes nicrDashedRectHooks 500 DashedDrawingKt_drawSymmetricDashedRect_prog
        (initDashedState
          [(0, .ext .drawScope), (1, .i64 color), (3, .f32 strokeW),
           (4, .heapRef 0), (5, .f32 phase), (6, .ext (.rect l t r b))]
          {} { objects := #[.floatArray #[iv0, iv1]] }) =
        some (.unit, endSt) ∧
      endSt.heap.drawnLines = nicrExpectedDashedRectLines color strokeW [iv0, iv1] phase l t r b := by
  jvm_prove

/-- `drawSymmetricDashedRect$default` resolves default `phase = 0f` (mask bit 8) and default
    `rect = size.toRect()` (mask bit 16) before delegating to `drawSymmetricDashedRect`. -/
theorem drawSymmetricDashedRect_default_equiv (dPhase dRect : Bool) (color : UInt64)
    (strokeW phase l t r b iv0 iv1 : Float32) (vpSize : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes nicrDashedRectDefaultHooks 40 DashedDrawingKt_drawSymmetricDashedRect_3IgeMak_default_prog
        (initDashedState
          [(0, .ext .drawScope), (1, .i64 color), (3, .f32 strokeW), (4, .heapRef 0),
           (5, .f32 phase), (6, .ext (.rect l t r b)),
           (7, .i32 ((if dPhase then 8 else 0) ||| (if dRect then 16 else 0))), (8, .null)]
          { drawScopeSize := vpSize } { objects := #[.floatArray #[iv0, iv1]] }) =
        some (.unit, endSt) ∧
      endSt.heap.symRectCalls =
        [{ color := color, strokeWidth := strokeW, intervals := [iv0, iv1],
           phase := if dPhase then (0.0 : Float32) else phase,
           left := if dRect then (0.0 : Float32) else l,
           top := if dRect then (0.0 : Float32) else t,
           right := if dRect then nicrUnpackHiF32 vpSize else r,
           bottom := if dRect then nicrUnpackLoF32 vpSize else b }] := by
  cases dPhase <;> cases dRect <;> jvm_prove

/-! ### 4. `SKSLNonInteractableCellsKt` (5 programs) -/

private def nicrExpectedSkslShaderSrc : String :=
  "    // The cell shader, as a mask.\n    uniform shader cells;\n    \n    // The color of an alive cell\n    layout(color) uniform float4 aliveColor;\n    \n    // The background (dead) color\n    layout(color) uniform float4 deadColor;\n    \n    // The size of the cell window\n    uniform int2 cellWindowSize;\n    \n    // The pixel size of a single cell\n    uniform float scaledCellPixelSize;\n    \n    // The pixel translation of the center cell from the center\n    uniform float2 pixelOffsetFromCenter;\n\n    // The type of shape to draw for an alive cell\n    uniform int shapeType;\n    \n    // The size of the rectangle\n    uniform float sizeFraction;\n    \n    // The size of the corner\n    uniform float cornerFraction;\n    \n    // The size of the viewport\n    uniform float2 size;\n    \n    float roundRectangleSDF(float2 centerPosition, float2 size, float radius) {\n        return length(max(abs(centerPosition) - size + radius, 0.0)) - radius;\n    }\n\n    float4 roundRectangleCell(float2 offsetFromCenter) {\n        float distance = roundRectangleSDF(\n            offsetFromCenter - float2(0.5),\n            float2(sizeFraction / 2.0),\n            cornerFraction * sizeFraction\n        );\n        \n        if (distance <= 0.0) {\n            return aliveColor;\n        } else {\n            return deadColor;\n        }\n    }\n    \n    float4 main(float2 fragCoord) {\n        float2 cellWindowPixelSize = scaledCellPixelSize * float2(cellWindowSize);\n        float2 offsetFromCellWindow = (size - cellWindowPixelSize) / 2.0 - pixelOffsetFromCenter;\n        float2 cellCoordinates = (fragCoord - offsetFromCellWindow) / scaledCellPixelSize;\n        \n        if (cells.eval(cellCoordinates).r != 0.0) {\n            if (shapeType == 0) {\n                return roundRectangleCell(fract(cellCoordinates));\n            } else {\n                return aliveColor;\n            }\n        } else {\n            return deadColor;\n        }\n    }"

private def nicrSkslLam40Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt.SKSLNonInteractableCells_LZQHP4Q$lambda$4$0:(Lorg/jetbrains/skia/RuntimeShaderBuilder;Lcom/alexvanyo/composelife/preferences/CurrentShape;JJLandroidx/compose/ui/unit/IntRect;JFLorg/jetbrains/skia/Bitmap;Lcom/alexvanyo/composelife/model/GameOfLifeState;Landroidx/compose/ui/draw/CacheDrawScope;)Landroidx/compose/ui/draw/DrawResult;"

private def nicrSkslLam401Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt.SKSLNonInteractableCells_LZQHP4Q$lambda$4$0$1:(Landroidx/compose/ui/graphics/ShaderBrush;Landroidx/compose/ui/graphics/drawscope/ContentDrawScope;)Lkotlin/Unit;"

private def nicrSkslHooks : Jvm.JvmHooks NicrExt NicrHeap :=
  mkComposeHooks
    (userEqualsModeled := fun _ => true)
    (userRefEq? := nicrUserRefEq?)
    (userInstanceOf := fun u cls =>
      match u, cls with
      | .f32Quad "RoundRectangle" _ _ _ _, "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" => true
      | _, _ => false)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .sentinel "LocalDensity", "androidx/compose/runtime/CompositionLocal"
      | .sentinel "ContentDrawScope", "androidx/compose/ui/graphics/drawscope/DrawScope"
      | .f32Quad "Density" _ _ _ _, "androidx/compose/ui/unit/Density"
      | .f32Quad "RoundRectangle" _ _ _ _, "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle"
      | .tagged "RuntimeEffect" _, "org/jetbrains/skia/RuntimeEffect"
      | .tagged "ShaderBrush" _, "androidx/compose/ui/graphics/Brush"
      | .handle "RuntimeShaderBuilder" _, "org/jetbrains/skia/RuntimeShaderBuilder"
      | .u32Quad "SkiaBitmap" _ _ _ _, "org/jetbrains/skia/Bitmap"
      | .boxedI64 "IntOffset" _, "androidx/compose/ui/unit/IntOffset" =>
        some (.ext (.user u))
      | _, _ => none)
    (descArity := nicrDescArity)
    (userGetStatic := fun st cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "INSTANCE" =>
        some (.ext (.user (.sentinel "ComposeLifeTheme")))
      | "androidx/compose/ui/graphics/ImageBitmapConfig", "Companion" =>
        some (.ext (.user (.sentinel "ImageBitmapConfigCompanion")))
      | "org/jetbrains/skia/RuntimeEffect", "Companion" =>
        some (.ext (.user (.sentinel "RuntimeEffectCompanion")))
      | "org/jetbrains/skia/IRect", "Companion" =>
        some (.ext (.user (.sentinel "IRectCompanion")))
      | _, _ => st.jvmHeap.getStatic? cls field)
    (userInvokeSpecial := fun st cls method desc args =>
      match cls, method, desc, args with
      | "org/jetbrains/skia/RuntimeShaderBuilder", "<init>", "(Lorg/jetbrains/skia/RuntimeEffect;)V",
          [_, .ext (.user (.tagged "RuntimeEffect" _))] =>
        some (some (.ext (.user (.handle "RuntimeShaderBuilder" 1))), st.jvmHeap, st.heap)
      | _, _, _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/runtime/Composer", "consume",
          [.ext .composer, .ext (.user (.sentinel "LocalDensity"))] =>
        some (some (.ext (.user (.f32Quad "Density" st.heap.user.densityVal 0 0 0))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/Density", "toPx-0680j_4",
          [.ext (.user (.f32Quad "Density" d _ _ _)), .f32 dp] =>
        some (some (.f32 (dp * d)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/GameOfLifeState", "getCellState",
          [.ext (.user (.handle "GameState" id))] =>
        some (some (.ext (.user (.handle "CellState" id))), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method desc args =>
      match cls, method, desc, args with
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "getAliveCellColor",
          "(Landroidx/compose/runtime/Composer;I)J",
          [.ext (.user (.sentinel "ComposeLifeTheme")), .ext .composer, .i32 _] =>
        some (some (.i64 st.heap.user.aliveCellColor), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "getDeadCellColor",
          "(Landroidx/compose/runtime/Composer;I)J",
          [.ext (.user (.sentinel "ComposeLifeTheme")), .ext .composer, .i32 _] =>
        some (some (.i64 st.heap.user.deadCellColor), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellState", "getAliveCellsInWindow-buPXSGY",
          "(Landroidx/compose/ui/unit/IntRect;)Ljava/lang/Iterable;",
          [.ext (.user (.handle "CellState" _)), .ext (.user (.u32Quad "CellWindow" _ _ _ _))] =>
        let elems : Array NicrVal :=
          (st.heap.user.aliveCells.map fun p => .ext (.user (.boxedI64 "IntOffset" p))).toArray
        let (arrAddr, jh1) := st.jvmHeap.alloc (.objArray "androidx/compose/ui/unit/IntOffset" elems)
        let (listAddr, jh2) := jh1.alloc (.instance "java/util/List" [("arr", .heapRef arrAddr)])
        some (some (.heapRef listAddr), jh2, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "unbox-impl", "()J",
          [.ext (.user (.boxedI64 "IntOffset" p))] =>
        some (some (.i64 p), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getSizeFraction", "()F",
          [.ext (.user (.f32Quad "RoundRectangle" sf _ _ _))] =>
        some (some (.f32 sf), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getCornerFraction", "()F",
          [.ext (.user (.f32Quad "RoundRectangle" _ cf _ _))] =>
        some (some (.f32 cf), st.jvmHeap, st.heap)
      | "org/jetbrains/skia/RuntimeEffect$Companion", "makeForShader",
          "(Ljava/lang/String;)Lorg/jetbrains/skia/RuntimeEffect;",
          [.ext (.user (.sentinel "RuntimeEffectCompanion")), .str src] =>
        some (some (.ext (.user (.tagged "RuntimeEffect" src))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/graphics/ImageBitmapConfig$Companion", "getArgb8888-_sVssgQ", "()I",
          [.ext (.user (.sentinel "ImageBitmapConfigCompanion"))] =>
        some (some (.i32 0), st.jvmHeap, st.heap)
      | "androidx/compose/ui/draw/CacheDrawScope", "getSize-NH-jbRc", "()J",
          [.ext (.user (.boxedI64 "CacheDrawScope" vpSize))] =>
        some (some (.i64 vpSize), st.jvmHeap, st.heap)
      | "androidx/compose/ui/draw/CacheDrawScope", "onDrawWithContent",
          "(Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/draw/DrawResult;",
          [.ext (.user (.boxedI64 "CacheDrawScope" _)), lamVal] =>
        (extractStr? lamVal).map fun nm =>
          (some (.ext (.user (.tagged "DrawResult" nm))), st.jvmHeap, st.heap)
      | "org/jetbrains/skia/RuntimeShaderBuilder", "uniform", "(Ljava/lang/String;I)V",
          [.ext (.user (.handle "RuntimeShaderBuilder" _)), .str nm, .i32 a] =>
        some (none, st.jvmHeap,
          { st.heap with user :=
            { st.heap.user with shaderUniforms := st.heap.user.shaderUniforms ++ [(nm, .i1 a)] } })
      | "org/jetbrains/skia/RuntimeShaderBuilder", "uniform", "(Ljava/lang/String;II)V",
          [.ext (.user (.handle "RuntimeShaderBuilder" _)), .str nm, .i32 a, .i32 b] =>
        some (none, st.jvmHeap,
          { st.heap with user :=
            { st.heap.user with shaderUniforms := st.heap.user.shaderUniforms ++ [(nm, .i2 a b)] } })
      | "org/jetbrains/skia/RuntimeShaderBuilder", "uniform", "(Ljava/lang/String;F)V",
          [.ext (.user (.handle "RuntimeShaderBuilder" _)), .str nm, .f32 a] =>
        some (none, st.jvmHeap,
          { st.heap with user :=
            { st.heap.user with shaderUniforms := st.heap.user.shaderUniforms ++ [(nm, .f1 a)] } })
      | "org/jetbrains/skia/RuntimeShaderBuilder", "uniform", "(Ljava/lang/String;FF)V",
          [.ext (.user (.handle "RuntimeShaderBuilder" _)), .str nm, .f32 a, .f32 b] =>
        some (none, st.jvmHeap,
          { st.heap with user :=
            { st.heap.user with shaderUniforms := st.heap.user.shaderUniforms ++ [(nm, .f2 a b)] } })
      | "org/jetbrains/skia/RuntimeShaderBuilder", "uniform", "(Ljava/lang/String;FFFF)V",
          [.ext (.user (.handle "RuntimeShaderBuilder" _)), .str nm, .f32 a, .f32 b, .f32 c, .f32 d] =>
        some (none, st.jvmHeap,
          { st.heap with user :=
            { st.heap.user with shaderUniforms := st.heap.user.shaderUniforms ++ [(nm, .f4 a b c d)] } })
      | "org/jetbrains/skia/RuntimeShaderBuilder", "child",
          "(Ljava/lang/String;Lorg/jetbrains/skia/Shader;)V",
          [.ext (.user (.handle "RuntimeShaderBuilder" _)), .str nm, .ext (.user (.tagged "SkiaShader" shTag))] =>
        some (none, st.jvmHeap,
          { st.heap with user :=
            { st.heap.user with shaderChildren := st.heap.user.shaderChildren ++ [(nm, shTag)] } })
      | "androidx/compose/ui/graphics/Color$Companion", "getTransparent-0d7_KjU", "()J",
          [.ext .colorCompanion] =>
        some (some (.i64 0), st.jvmHeap, st.heap)
      | "androidx/compose/ui/graphics/Color$Companion", "getWhite-0d7_KjU", "()J",
          [.ext .colorCompanion] =>
        some (some (.i64 0xFFFFFFFF00000000), st.jvmHeap, st.heap)
      | "org/jetbrains/skia/IRect$Companion", "makeXYWH", "(IIII)Lorg/jetbrains/skia/IRect;",
          [.ext (.user (.sentinel "IRectCompanion")), .i32 x, .i32 y, .i32 w, .i32 h] =>
        some (some (.ext (.user (.u32Quad "IRect" x y w h))), st.jvmHeap, st.heap)
      | "org/jetbrains/skia/Bitmap", "erase", "(I)Lorg/jetbrains/skia/Bitmap;",
          [bmp@(.ext (.user (.u32Quad "SkiaBitmap" _ _ _ _))), .i32 argb] =>
        some (some bmp, st.jvmHeap,
          { st.heap with user := { st.heap.user with bitmapClearColor := some argb, bitmapErasedRects := [] } })
      | "org/jetbrains/skia/Bitmap", "erase", "(ILorg/jetbrains/skia/IRect;)Lorg/jetbrains/skia/Bitmap;",
          [bmp@(.ext (.user (.u32Quad "SkiaBitmap" _ _ _ _))), .i32 argb,
           .ext (.user (.u32Quad "IRect" x y w h))] =>
        some (some bmp, st.jvmHeap,
          { st.heap with user :=
            { st.heap.user with
              bitmapErasedRects := st.heap.user.bitmapErasedRects ++ [(argb, x, y, w, h)] } })
      | _, _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/ui/platform/CompositionLocalsKt", "getLocalDensity", [] =>
        some (some (.ext (.user (.sentinel "LocalDensity"))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/draw/DrawModifierKt", "drawWithCache", [modVal, lamVal] =>
        match extractMods? modVal, extractStr? lamVal with
        | some ms, some lamNm =>
          some (some (.ext (.modifier (ms ++ [.custom "drawWithCache" [lamNm]]))), st.jvmHeap, st.heap)
        | _, _ => none
      | "com/alexvanyo/composelife/model/CellWindow", "getLeft-impl",
          [.ext (.user (.u32Quad "CellWindow" l _ _ _))] =>
        some (some (.i32 l), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getTop-impl",
          [.ext (.user (.u32Quad "CellWindow" _ t _ _))] =>
        some (some (.i32 t), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getWidth-impl",
          [.ext (.user (.u32Quad "CellWindow" l _ r _))] =>
        some (some (.i32 (r - l)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getHeight-impl",
          [.ext (.user (.u32Quad "CellWindow" _ t _ b))] =>
        some (some (.i32 (b - t)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getX-impl", [.i64 p] =>
        some (some (.i32 (p >>> 32).toUInt32), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getY-impl", [.i64 p] =>
        some (some (.i32 p.toUInt32), st.jvmHeap, st.heap)
      | "androidx/compose/ui/graphics/Color", "getRed-impl", [.i64 c] =>
        if (c &&& 0x3F) == 0 then some (some (.f32 (nicrColorRed c)), st.jvmHeap, st.heap) else none
      | "androidx/compose/ui/graphics/Color", "getGreen-impl", [.i64 c] =>
        if (c &&& 0x3F) == 0 then some (some (.f32 (nicrColorGreen c)), st.jvmHeap, st.heap) else none
      | "androidx/compose/ui/graphics/Color", "getBlue-impl", [.i64 c] =>
        if (c &&& 0x3F) == 0 then some (some (.f32 (nicrColorBlue c)), st.jvmHeap, st.heap) else none
      | "androidx/compose/ui/graphics/Color", "getAlpha-impl", [.i64 c] =>
        if (c &&& 0x3F) == 0 then some (some (.f32 (nicrColorAlpha c)), st.jvmHeap, st.heap) else none
      | "androidx/compose/ui/graphics/ColorKt", "toArgb-8_81llA", [.i64 c] =>
        if (c &&& 0x3F) == 0 then some (some (.i32 (nicrColorToArgb c)), st.jvmHeap, st.heap) else none
      | "androidx/compose/ui/graphics/drawscope/DrawScope", "drawRect-AsUm42w$default",
          [.ext (.user (.sentinel "ContentDrawScope")), .ext (.user (.tagged "ShaderBrush" bTag)),
           _, _, _, _, _, _, .i32 dfltMask, marker] =>
        if !marker.isNull || (dfltMask &&& 1) != 0 then none
        else some (none, st.jvmHeap, { st.heap with user := { st.heap.user with drawnBrushRect := some bTag } })
      | "androidx/compose/ui/graphics/ImageBitmapKt", "ImageBitmap-x__-hDU$default",
          [.i32 w, .i32 h, .i32 cfg, _, _, .i32 dfltMask, marker] =>
        if !marker.isNull || (dfltMask &&& 7) != 0 then none
        else some (some (.ext (.user (.u32Quad "ImageBitmap" w h cfg 0))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/graphics/SkiaImageAsset_skikoKt", "asSkiaBitmap",
          [.ext (.user (.u32Quad "ImageBitmap" w h cfg _))] =>
        some (some (.ext (.user (.u32Quad "SkiaBitmap" w h cfg 0))), st.jvmHeap, st.heap)
      | "org/jetbrains/skia/Bitmap", "makeShader-lLMeGNU$default",
          [.ext (.user (.u32Quad "SkiaBitmap" w h _ _)), _, _, _, _, .i32 _, marker] =>
        if !marker.isNull then none
        else
          let tag := "bitmapShader:" ++ toString w ++ "x" ++ toString h
          some (some (.ext (.user (.tagged "SkiaShader" tag))), st.jvmHeap, st.heap)
      | "org/jetbrains/skia/RuntimeShaderBuilder", "makeShader-mTDiogE$default",
          [.ext (.user (.handle "RuntimeShaderBuilder" id)), _, .i32 _, marker] =>
        if !marker.isNull then none
        else some (some (.ext (.user (.tagged "SkiaShader" ("runtimeShader#" ++ toString id)))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/graphics/SkiaShader_skikoKt", "asComposeShader",
          [.ext (.user (.tagged "SkiaShader" tag))] =>
        some (some (.ext (.user (.tagged "ComposeShader" tag))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/graphics/BrushKt", "ShaderBrush",
          [.ext (.user (.tagged "ComposeShader" tag))] =>
        some (some (.ext (.user (.tagged "ShaderBrush" tag))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt", "SKSLNonInteractableCells-LZQHP4Q", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | _, _, _ => none)

/-- `SKSLNonInteractableCellsKt.<clinit>` initializes the static `SHADER_SRC` field with the AGSL/SKSL source. -/
theorem skslClinit_shaderSrc_equiv :
    ∃ endSt,
      Jvm.runJvmRes nicrSkslHooks 10 SKSLNonInteractableCellsKt_clinit_prog
        (initComposeState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt" "SHADER_SRC" =
        some (.str nicrExpectedSkslShaderSrc) := by
  jvm_prove

/-- `SKSLNonInteractableCells` creates the `RuntimeEffect`, `RuntimeShaderBuilder`, and `cellBitmap`,
    attaches `drawWithCache(lambda$4$0)` to a `Spacer`, and registers `updateScope`. -/
theorem skslNonInteractableCells_ui_tree_equiv (useDefaultMod : Bool) (dpSize : Float32) (pixelOff : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes nicrSkslHooks 550 SKSLNonInteractableCellsKt_SKSLNonInteractableCells_prog
        (initComposeState
          [(0, .ext (.user (.handle "GameState" 0))), (1, .f32 dpSize),
           (2, .ext (.user (.u32Quad "CellWindow" 0 0 8 6))),
           (3, .ext (.user (.f32Quad "RoundRectangle" (0.9 : Float32) (0.2 : Float32) 0 0))),
           (4, .i64 pixelOff), (6, .ext (.modifier [])), (7, .ext .composer), (8, .i32 0),
           (9, .i32 (if useDefaultMod then 32 else 0))]
          { user := {} }
          (({} : Jvm.JvmHeap NicrExt).setStatic
            "com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt" "SHADER_SRC"
            (.str nicrExpectedSkslShaderSrc))) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.spacer [.custom "drawWithCache" [nicrSkslLam40Sig]]] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases useDefaultMod <;> jvm_prove

/-- `SKSLNonInteractableCells`'s `onDrawWithContent` lambda (`lambda$4$0$1`) fills the draw scope with `ShaderBrush`. -/
theorem skslOnDrawWithContent_equiv (brushTag : String) :
    ∃ endSt,
      Jvm.runJvmRes nicrSkslHooks 30
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_1_prog
        (initComposeState
          [(0, .ext (.user (.tagged "ShaderBrush" brushTag))),
           (1, .ext (.user (.sentinel "ContentDrawScope")))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.drawnBrushRect = some brushTag := by
  jvm_prove

private def nicrExpectedSkslUniforms (vpSize : UInt64) (sizeFrac cornerFrac : Float32)
    (aliveColor deadColor : UInt64) (cwW cwH : UInt32) (pixelOff : UInt64) (scaledPx : Float32) :
    List (String × NicrUniformVal) :=
  [("size", .f2 (nicrUnpackHiF32 vpSize) (nicrUnpackLoF32 vpSize)),
   ("shapeType", .i1 0),
   ("sizeFraction", .f1 sizeFrac),
   ("cornerFraction", .f1 cornerFrac),
   ("aliveColor", .f4 (nicrColorRed aliveColor) (nicrColorGreen aliveColor)
     (nicrColorBlue aliveColor) (nicrColorAlpha aliveColor)),
   ("deadColor", .f4 (nicrColorRed deadColor) (nicrColorGreen deadColor)
     (nicrColorBlue deadColor) (nicrColorAlpha deadColor)),
   ("cellWindowSize", .i2 cwW cwH),
   ("pixelOffsetFromCenter", .f2 (nicrUnpackHiF32 pixelOff) (nicrUnpackLoF32 pixelOff)),
   ("scaledCellPixelSize", .f1 scaledPx)]

/-- `SKSLNonInteractableCells`'s `drawWithCache` lambda (`lambda$4$0`) populates all 9 shader uniforms,
    clears the cell mask bitmap to Transparent, writes 1×1 White pixels at `(cell.x - left, cell.y - top)`
    for every alive cell in `cellWindow`, binds the `"cells"` child shader, and returns `onDrawWithContent`. -/
theorem skslDrawWithCache_equiv (vpSize : UInt64) (sizeFrac cornerFrac scaledPx : Float32) (pixelOff : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes nicrSkslHooks 350
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_4_0_prog
        (initComposeState
          [(0, .ext (.user (.handle "RuntimeShaderBuilder" 1))),
           (1, .ext (.user (.f32Quad "RoundRectangle" sizeFrac cornerFrac 0 0))),
           (2, .i64 0xFF11223300000000), (4, .i64 0xFF44556600000000),
           (6, .ext (.user (.u32Quad "CellWindow" 5 10 13 16))),
           (7, .i64 pixelOff), (9, .f32 scaledPx),
           (10, .ext (.user (.u32Quad "SkiaBitmap" 8 6 0 0))),
           (11, .ext (.user (.handle "GameState" 0))),
           (12, .ext (.user (.boxedI64 "CacheDrawScope" vpSize)))]
          { user := { aliveCells := [nicrPackU32Pair 6 11] } }) =
        some (.ext (.user (.tagged "DrawResult" nicrSkslLam401Sig)), endSt) ∧
      endSt.heap.user.shaderUniforms =
        nicrExpectedSkslUniforms vpSize sizeFrac cornerFrac
          0xFF11223300000000 0xFF44556600000000 8 6 pixelOff scaledPx ∧
      endSt.heap.user.bitmapClearColor = some 0 ∧
      endSt.heap.user.bitmapErasedRects = [(0xFFFFFFFF, 1, 1, 1, 1)] ∧
      endSt.heap.user.shaderChildren = [("cells", "bitmapShader:8x6")] ∧
      hasCapturedLambda endSt.heap nicrSkslLam401Sig
        [.ext (.user (.tagged "ShaderBrush" "runtimeShader#1"))] = true := by
  dsimp only [nicrExpectedSkslUniforms, nicrUnpackHiF32, nicrUnpackLoF32]
  rw [← nicr_lshr32_toUInt32 vpSize, ← nicr_land32_toUInt32 vpSize,
      ← nicr_lshr32_toUInt32 pixelOff, ← nicr_land32_toUInt32 pixelOff]
  jvm_prove

/-- `SKSLNonInteractableCells`'s recomposition lambda (`lambda$5`) forwards exact arguments + `updateChangedFlags`. -/
theorem skslNonInteractableCells_recompose_equiv (dpSize : Float32) (pixelOff : UInt64)
    (changed defMask : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes nicrSkslHooks 30
        SKSLNonInteractableCellsKt_SKSLNonInteractableCells_LZQHP4Q_lambda_5_prog
        (initComposeState
          [(0, .ext (.user (.handle "GameState" 0))), (1, .f32 dpSize),
           (2, .ext (.user (.u32Quad "CellWindow" 0 0 4 4))),
           (3, .ext (.user (.f32Quad "RoundRectangle" (1.0 : Float32) (0.0 : Float32) 0 0))),
           (4, .i64 pixelOff), (6, .ext (.modifier [])), (7, .i32 changed), (8, .i32 defMask),
           (9, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.handle "GameState" 0)), .f32 dpSize,
          .ext (.user (.u32Quad "CellWindow" 0 0 4 4)),
          .ext (.user (.f32Quad "RoundRectangle" (1.0 : Float32) (0.0 : Float32) 0 0)),
          .i64 pixelOff, .ext (.modifier []), .ext .composer,
          .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]] := by
  jvm_prove

end UiCells.KotlinJvmVerification

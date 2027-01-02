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


import proofs.KotlinJvmEquiv.SelectingBoxOverlaysBase

namespace UiCells.KotlinJvmVerification

open UiCells.KotlinJvmBytecode

set_option maxRecDepth 32000
set_option maxHeartbeats 800000

/-! ### 1. `FixedSelectingBoxOverlayKt$FixedSelectingBoxOverlay$1$1$1$1` (5 programs) -/

theorem fixedSelectingBoxOverlay_animEffect_equiv :
    let jh0 : Jvm.JvmHeap SboExt :=
      { objects := #[.instance sboClsAnimatable [],
                     .instance sboClsAnimEffect [("$animatable", .heapRef 0), ("label", .i32 0)]] }
    let jhL1 : Jvm.JvmHeap SboExt :=
      { objects := #[.instance sboClsAnimatable [],
                     .instance sboClsAnimEffect [("$animatable", .heapRef 0), ("label", .i32 1)]] }
    let jhBad : Jvm.JvmHeap SboExt :=
      { objects := #[.instance sboClsAnimatable [],
                     .instance sboClsAnimEffect [("$animatable", .heapRef 0), ("label", .i32 7)]] }
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_init_prog
      (initSboState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.continuation 1))] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes sboL1Hooks 25 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_create_prog
      (initSboState [(0, .heapRef 1), (1, .ext .coroScope), (2, .ext (.continuation 2))] {} jh0) =
      some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 50 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_invokeSuspend_prog
      (initSboState [(0, .heapRef 1), (1, .ext .unitObj)] { animateSuspends := true } jh0) =
      some (.ext .coroSuspended, s) ∧
      s.heap.animateTargets = [0] ∧
      s.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 50 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_invokeSuspend_prog
      (initSboState [(0, .heapRef 1), (1, .ext .unitObj)] {} jhL1) = some (.ext .unitObj, s)) ∧
    (∃ s, Jvm.runJvmResWithHandlers sboBaseHooks [] (fun _ _ => none) 50
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_invokeSuspend_prog
      (initSboState [(0, .heapRef 1), (1, .ext .unitObj)] {} jhBad) = some (.thrown (.heapRef 2), s)) ∧
    (∃ s, Jvm.runJvmRes sboL2Hooks 30 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_invoke_prog
      (initSboState [(0, .heapRef 1), (1, .ext .coroScope), (2, .ext (.continuation 2))]
        { animateSuspends := true } jh0) = some (.ext .coroSuspended, s) ∧
      s.heap.animateTargets = [0]) ∧
    (∃ s, Jvm.runJvmRes sboL3Hooks 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_1_1_1_1_invoke_1_prog
      (initSboState [(0, .heapRef 1), (1, .ext .coroScope), (2, .ext (.continuation 2))]
        { animateSuspends := true } jh0) = some (.ext .coroSuspended, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 2. `FixedSelectingBoxOverlayKt.getInitialHandles` & All 13 Lambdas (14 programs) -/

theorem fixedSelectingBoxOverlay_getInitialHandles_equiv
    (tl tr br bl : UInt64) (topLeft : UInt64) (w h : UInt32) :
    let jhPrev : Jvm.JvmHeap SboExt :=
      { objects := #[
          .instance sboClsTransientBox [("rect", .ext (.rect tl tr br bl))],
          .instance sboClsFixedBox
            [("topLeft", .i64 topLeft), ("width", .i32 w), ("height", .i32 h),
             ("previousTransientSelectingBox", .heapRef 0)]] }
    let jhDirect : Jvm.JvmHeap SboExt :=
      { objects := #[
          .instance sboClsFixedBox
            [("topLeft", .i64 topLeft), ("width", .i32 w), ("height", .i32 h),
             ("previousTransientSelectingBox", .null)]] }
    -- Branch 1: previousTransientSelectingBox != null -> exact 4 rect corners
    (∃ s, Jvm.runJvmRes sboBaseHooks 340 FixedSelectingBoxOverlayKt_getInitialHandles_prog
      (initSboState [(0, .heapRef 1)] {} jhPrev) = some (.heapRef 3, s) ∧
      Jvm.extractListArray? s.jvmHeap 3 =
        some #[.ext (.boxedOffset tl), .ext (.boxedOffset tr), .ext (.boxedOffset br), .ext (.boxedOffset bl)]) ∧
    -- Branch 2: previousTransientSelectingBox == null -> exact 4 IntOffset-to-Offset corners
    (∃ s, Jvm.runJvmRes sboBaseHooks 340 FixedSelectingBoxOverlayKt_getInitialHandles_prog
      (initSboState [(0, .heapRef 0)] {} jhDirect) = some (.heapRef 2, s) ∧
      Jvm.extractListArray? s.jvmHeap 2 =
        some #[.ext (.boxedOffset (sboIntOffsetToOffset topLeft)),
               .ext (.boxedOffset (sboIntOffsetToOffset (sboPlusIntOffset topLeft (sboPackIntOffset w 0)))),
               .ext (.boxedOffset (sboIntOffsetToOffset (sboPlusIntOffset topLeft (sboPackIntOffset w h)))),
               .ext (.boxedOffset (sboIntOffsetToOffset (sboPlusIntOffset topLeft (sboPackIntOffset 0 h))))]) := by
  dsimp only
  constructor
  · jvm_prove
  · jvm_prove

private def sboLam0420Locs (rest : Nat → SboVal) : Nat → SboVal
  | 2 => .ext (.listRef 0)
  | 3 => .i32 0
  | k => rest k

theorem fixedSelectingBoxOverlay_lambdas_equiv
    (curIo packed off roundedOff sizePacked : UInt64) (hRound : sboRoundOffset? off = some roundedOff)
    (b : Bool) (sc : Float32) :
    let jh0 : Jvm.JvmHeap SboExt :=
      { objects := #[
          .instance sboClsAnchoredState
            [("currentValue", .ext (.boxedIntOffset curIo)),
             ("targetValue", .ext (.boxedIntOffset curIo))],
          .instance sboClsHandleState [("state", .heapRef 0)],
          .instance sboClsSelHandleState
            [("state", .heapRef 1), ("offsetCalculator", .ext (.offsetCalcFn off))]] }
    let hpList : SboHeap :=
      { lists := [(0, [.ext (.mutState 0)])], nextListId := 1,
        mutStateVals := [(0, .ext (.confirmFn b))], nextMutStateId := 1 }
    -- Placeholder confirm lambda always returns true (1)
    (∃ s, Jvm.runJvmRes sboBaseHooks 10 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_1_0_0_prog
      (initSboState [(0, .ext (.boxedIntOffset 0))] {} {}) = some (.i32 1, s)) ∧
    -- Saver.save packs currentValue (x, y) into Long via packInts
    (∃ s, Jvm.runJvmRes sboBaseHooks 45 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_0_0_prog
      (initSboState [(0, .ext .saver), (1, .heapRef 0)] {} jh0) =
      some (.boxedLong (sboPackIntOffset (curIo >>> 32).toUInt32 curIo.toUInt32), s)) ∧
    -- confirmValueChange delegators ($lambda$0$4$1$0$0 and $lambda$0$4$2$0$0)
    (∃ s, Jvm.runJvmRes sboBaseHooks 25 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_1_0_0_prog
      (initSboState [(0, .ext (.listRef 0)), (1, .i32 0), (2, .ext (.boxedIntOffset 0))] hpList {}) =
      some (.i32 (if b then 1 else 0), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 25 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_2_0_0_prog
      (initSboState [(0, .ext (.listRef 0)), (1, .i32 0), (2, .ext (.boxedIntOffset 0))] hpList {}) =
      some (.i32 (if b then 1 else 0), s)) ∧
    -- Saver.restore unpacks packed Long into IntOffset and creates AnchoredDraggable2DState
    (∃ s, Jvm.runJvmRes sboBaseHooks 70 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_1_0_prog
      (initSboState [(0, .ext (.listRef 0)), (1, .i32 0), (2, .i64 packed)] hpList {}) =
      some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "initialValue" =
        some (.ext (.boxedIntOffset (sboPackIntOffset (sboUnpackHi packed) (sboUnpackLo packed))))) ∧
    -- rememberSaveable init rounds initialHandleOffset (via real IEEE-754 rounding) and creates AnchoredDraggable2DState
    (∃ s, Jvm.runJvmRes sboBaseHooks 30 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_2_0_prog
      (initSboState [(0, .i64 off), (2, .ext (.listRef 0)), (3, .i32 0)] hpList {}) =
      some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "initialValue" = some (.ext (.boxedIntOffset roundedOff))) ∧
    -- isDragged / isHovered / isPressed state readers
    (∃ s, Jvm.runJvmRes sboBaseHooks 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_1_prog
      (initSboState [(0, .ext (.boolState b))] {} {}) = some (.i32 (if b then 1 else 0), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_2_prog
      (initSboState [(0, .ext (.boolState b))] {} {}) = some (.i32 (if b then 1 else 0), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_3_prog
      (initSboState [(0, .ext (.boolState b))] {} {}) = some (.i32 (if b then 1 else 0), s)) ∧
    -- Handle .offset lambda rounds offsetCalculator() via real IEEE-754 rounding
    (∃ s, Jvm.runJvmRes sboBaseHooks 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_4_0_prog
      (initSboState [(0, .heapRef 2), (1, .ext .density)] {} jh0) = some (.ext (.boxedIntOffset roundedOff), s)) ∧
    -- Handle .graphicsLayer lambda centers by (-width/2f, -height/2f)
    (∃ s, Jvm.runJvmRes sboBaseHooks 70 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_5_0_prog
      (initSboState [(0, .ext (.graphicsLayerScope sizePacked))] {} {}) =
      some (.ext .unitObj, s) ∧
      s.heap.translationX = some ((-Float32.ofBits (sboUnpackHi sizePacked)) / Float32.ofBits 0x40000000) ∧
      s.heap.translationY = some ((-Float32.ofBits (sboUnpackLo sizePacked)) / Float32.ofBits 0x40000000)) ∧
    -- Handle .semantics lambda sets contentDescription from Strings.SelectingBoxHandle(targetValue.x, y)
    (∃ s, Jvm.runJvmRes sboBaseHooks 35 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_6_0_prog
      (initSboState [(0, .heapRef 2), (1, .ext .paramStrResolver), (2, .ext .semanticsReceiver)] {} jh0) =
      some (.ext .unitObj, s) ∧
      s.heap.contentDesc = some ("Handle(" ++ toString (curIo >>> 32).toUInt32 ++ "," ++
        toString curIo.toUInt32 ++ ")")) ∧
    -- Recompose lambda
    (∃ s, Jvm.runJvmRes sboBaseHooks 25 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_1_prog
      (initSboState [(0, .ext (.sessionValue 0)), (1, .ext .setSelectionFn), (2, .ext .getCellStateFn),
        (3, .f32 sc), (4, .ext (.cellWindow 0)), (5, .ext (.modifier [])),
        (6, .i32 0), (7, .i32 0), (8, .ext (.composer true)), (9, .i32 0)] {} {}) =
      some (.ext .unitObj, s) ∧
      s.heap.recomposeCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · cases b <;> jvm_prove
  · cases b <;> jvm_prove
  · jvm_prove
  · -- $lambda$0$4$2$0: step to PC 3 (`IntOffsetKt.round-k-4lQ0M`), rewrite `hRound`, finish
    let hpList : SboHeap :=
      { lists := [(0, [.ext (.mutState 0)])], nextListId := 1,
        mutStateVals := [(0, .ext (.confirmFn b))], nextMutStateId := 1 }
    have ⟨locs3, h0_3, hL3⟩ := sbo_stepUntil_proj sboBaseHooks 3 30
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_2_0_prog 0
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_2_0_prog
      (initSboState [(0, .i64 off), (2, .ext (.listRef 0)), (3, .i32 0)] hpList {})
      27 [.i64 off, .heapRef 0, .heapRef 0]
      { objects := #[.instance sboClsAnchoredState []] } hpList
      (fun l => (l 2, l 3)) (.ext (.listRef 0), .i32 0) (by jvm_rfl)
    simp only [Prod.mk.injEq] at hL3
    have hLocEq : locs3 = sboLam0420Locs locs3 := by
      funext k; match k with | 2 => exact hL3.1 | 3 => exact hL3.2 | 0 | 1 | _ + 4 => rfl
    rw [hLocEq] at h0_3
    have hdrop3 :
        FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_2_0_prog.drop 3 =
        .invokestatic "androidx/compose/ui/unit/IntOffsetKt" "round-k-4lQ0M" "(J)J" ::
        FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_2_0_prog.drop 4 := rfl
    have hRd := sbo_step_roundOffset (fuel := 26) (pc := 3)
      (prog := FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_2_0_prog)
      (rest := FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_2_0_prog.drop 4)
      hRound (srest := [.heapRef 0, .heapRef 0]) (locs := sboLam0420Locs locs3)
      (jh := { objects := #[.instance sboClsAnchoredState []] }) (hp := hpList)
    have ⟨endSt, hFin, hInit⟩ := sbo_finish_proj sboBaseHooks 26
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_2_0_prog 4
      (FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_2_0_prog.drop 4)
      ⟨4, [.i64 roundedOff, .heapRef 0, .heapRef 0], sboLam0420Locs locs3,
        { objects := #[.instance sboClsAnchoredState []] }, hpList⟩
      (.heapRef 0) (fun s => s.jvmHeap.readField? (.heapRef 0) "initialValue")
      (some (.ext (.boxedIntOffset roundedOff))) (by jvm_rfl)
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 sboBaseHooks 30 _ _ _ rfl
      (h0_3.trans (by rw [hdrop3]; exact hRd.trans hFin)), hInit⟩
  · cases b <;> jvm_prove
  · cases b <;> jvm_prove
  · cases b <;> jvm_prove
  · -- $lambda$0$8$4$0: step to PC 8 (`IntOffsetKt.round-k-4lQ0M`), rewrite `hRound`, finish
    let jh0 : Jvm.JvmHeap SboExt :=
      { objects := #[
          .instance sboClsAnchoredState
            [("currentValue", .ext (.boxedIntOffset curIo)),
             ("targetValue", .ext (.boxedIntOffset curIo))],
          .instance sboClsHandleState [("state", .heapRef 0)],
          .instance sboClsSelHandleState
            [("state", .heapRef 1), ("offsetCalculator", .ext (.offsetCalcFn off))]] }
    have ⟨locs8, h0_8, _⟩ := sbo_stepUntil_proj sboBaseHooks 8 20
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_4_0_prog 0
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_4_0_prog
      (initSboState [(0, .heapRef 2), (1, .ext .density)] {} jh0)
      12 [.i64 off] jh0 {} (fun _ => ()) () (by jvm_rfl)
    have hdrop8 :
        FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_4_0_prog.drop 8 =
        .invokestatic "androidx/compose/ui/unit/IntOffsetKt" "round-k-4lQ0M" "(J)J" ::
        FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_4_0_prog.drop 9 := rfl
    have hRd := sbo_step_roundOffset (fuel := 11) (pc := 8)
      (prog := FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_4_0_prog)
      (rest := FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_4_0_prog.drop 9)
      hRound (srest := []) (locs := locs8) (jh := jh0) (hp := {})
    have ⟨endSt, hFin, _⟩ := sbo_finish_proj sboBaseHooks 11
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_4_0_prog 9
      (FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_4_0_prog.drop 9)
      ⟨9, [.i64 roundedOff], locs8, jh0, {}⟩ (.ext (.boxedIntOffset roundedOff)) (fun _ => ()) () (by jvm_rfl)
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 sboBaseHooks 20 _ _ _ rfl
      (h0_8.trans (by rw [hdrop8]; exact hRd.trans hFin))⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-! ### 3. `FixedSelectingBoxOverlay` Composable (Warm Recomposition & Skip; Cold Path in `SelectingBoxOverlaysColdEquiv`) -/

theorem fixedSelectingBoxOverlay_composable_equiv (sc : Float32) :
    let jh0 : Jvm.JvmHeap SboExt :=
      { objects := #[
          .instance sboClsFixedBox
            [("topLeft", .i64 0), ("width", .i32 4), ("height", .i32 5),
             ("previousTransientSelectingBox", .null)],
          .instance sboClsGridAnchors [],
          .instance sboClsAnimatable [],
          .instance sboClsAnimEffect [],
          .instance sboClsAnchoredState [("targetValue", .ext (.boxedIntOffset 0))],
          .instance sboClsHandleState [("state", .heapRef 4)],
          .instance sboClsSelHandleState
            [("state", .heapRef 5), ("confirmValueChange", .ext (.confirmFn true)),
             ("offsetCalculator", .ext (.offsetCalcFn 0))]] }
    let rq : List SboVal :=
      [ .heapRef 1,
        .ext (.mutState 0), .ext (.mutState 1), .ext (.mutState 2), .ext (.mutState 3),
        .ext .coroScope,
        .heapRef 2, .heapRef 2, .heapRef 2, .heapRef 2,
        .heapRef 3, .heapRef 3, .heapRef 3, .heapRef 3,
        .ext (.lambda "save" 0), .ext (.lambda "rest" 0), .ext (.lambda "init" 0),
        .ext (.lambda "save" 0), .ext (.lambda "rest" 0), .ext (.lambda "init" 0),
        .ext (.lambda "save" 0), .ext (.lambda "rest" 0), .ext (.lambda "init" 0),
        .ext (.lambda "save" 0), .ext (.lambda "rest" 0), .ext (.lambda "init" 0),
        .heapRef 5, .heapRef 5, .heapRef 5, .heapRef 5,
        .ext (.listRef 0),
        .ext (.interactionSource 0), .ext (.lambda "o" 0), .ext (.lambda "g" 0), .ext (.lambda "s" 0),
        .ext (.interactionSource 1), .ext (.lambda "o" 0), .ext (.lambda "g" 0), .ext (.lambda "s" 0),
        .ext (.interactionSource 2), .ext (.lambda "o" 0), .ext (.lambda "g" 0), .ext (.lambda "s" 0),
        .ext (.interactionSource 3), .ext (.lambda "o" 0), .ext (.lambda "g" 0), .ext (.lambda "s" 0) ]
    let hpFlags : SboHeap :=
      { lists := [(0, [.heapRef 6, .heapRef 6, .heapRef 6, .heapRef 6])], nextListId := 1,
        draggedFlags := [true, false, false, false],
        hoveredFlags := [false, true, false, false],
        pressedFlags := [false, false, false, true],
        rememberQueue := rq }
    -- Warm active path (with real lifted `getInitialHandles` & `$lambda$0$8$1/2/3`)
    (∃ s, Jvm.runJvmRes sboFastListL1Hooks 3600 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog
      (initSboState [(0, .ext (.sessionValue 0)), (1, .ext .setSelectionFn), (2, .ext .getCellStateFn),
        (3, .f32 sc), (4, .ext (.cellWindow 0)), (5, .null),
        (6, .ext (.composer true)), (7, .i32 0), (8, .i32 32)] hpFlags jh0) =
      some (.unit, s) ∧
      s.heap.launchedEffects = 4 ∧
      s.heap.anchorUpdates = 4 ∧
      s.heap.selectingBoxMods = some ["fillMaxSize", "boxLayoutByHandles", "cellStateDragAndDropSource"] ∧
      s.heap.handlesActive = [true, true, false, true] ∧
      s.heap.handlesMods = List.replicate 4 ["offset", "graphicsLayer", "anchoredDraggable2D", "semantics"] ∧
      s.heap.updateScopeCalls = 1) ∧
    -- Skip path
    (∃ s, Jvm.runJvmRes sboFastListL1Hooks 220 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog
      (initSboState [(0, .ext (.sessionValue 0)), (1, .ext .setSelectionFn), (2, .ext .getCellStateFn),
        (3, .f32 sc), (4, .ext (.cellWindow 0)), (5, .ext (.modifier [])),
        (6, .ext (.composer false)), (7, .i32 0), (8, .i32 0)] {} jh0) =
      some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.selectingBoxMods = none ∧
      s.heap.handlesActive = []) := by
  dsimp only
  constructor
  · rw [sbo_fixedOverlay_runJvmRes_eq]
    jvm_prove
  · rw [sbo_fixedOverlay_runJvmRes_eq]
    jvm_prove

/-! ### 4. `TransientSelectingBoxOverlayKt` (12 programs) & W3-C5 Concrete Witnesses -/

theorem transientSelectingBoxOverlay_lambdas_equiv
    (tl tr br bl : UInt64) (sc : Float32) (off roundedOff sizePacked : UInt64)
    (hRound : sboRoundOffset? off = some roundedOff) :
    let r : SboVal := .ext (.rect tl tr br bl)
    -- 8 corner offset calculators (4 for list + 4 for boxLayoutByHandles)
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_0_0_prog
      (initSboState [(0, r), (1, .f32 sc)] {} {}) = some (.ext (.boxedOffset (sboScaleOffset tl sc)), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_1_0_prog
      (initSboState [(0, r), (1, .f32 sc)] {} {}) = some (.ext (.boxedOffset (sboScaleOffset tr sc)), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_2_0_prog
      (initSboState [(0, r), (1, .f32 sc)] {} {}) = some (.ext (.boxedOffset (sboScaleOffset br sc)), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_3_0_prog
      (initSboState [(0, r), (1, .f32 sc)] {} {}) = some (.ext (.boxedOffset (sboScaleOffset bl sc)), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_4_0_prog
      (initSboState [(0, r), (1, .f32 sc)] {} {}) = some (.ext (.boxedOffset (sboScaleOffset tl sc)), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_5_0_prog
      (initSboState [(0, r), (1, .f32 sc)] {} {}) = some (.ext (.boxedOffset (sboScaleOffset tr sc)), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_6_0_prog
      (initSboState [(0, r), (1, .f32 sc)] {} {}) = some (.ext (.boxedOffset (sboScaleOffset br sc)), s)) ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 15 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_7_0_prog
      (initSboState [(0, r), (1, .f32 sc)] {} {}) = some (.ext (.boxedOffset (sboScaleOffset bl sc)), s)) ∧
    -- .offset lambda rounds offsetCalculator() via real IEEE-754 rounding
    (∃ s, Jvm.runJvmRes sboBaseHooks 20 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_8_0_0_prog
      (initSboState [(0, .ext (.offsetCalcFn off)), (1, .ext .density)] {} {}) =
      some (.ext (.boxedIntOffset roundedOff), s)) ∧
    -- .graphicsLayer lambda centers by (-width/2f, -height/2f)
    (∃ s, Jvm.runJvmRes sboBaseHooks 70 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_8_1_0_prog
      (initSboState [(0, .ext (.graphicsLayerScope sizePacked))] {} {}) =
      some (.ext .unitObj, s) ∧
      s.heap.translationX = some ((-Float32.ofBits (sboUnpackHi sizePacked)) / Float32.ofBits 0x40000000) ∧
      s.heap.translationY = some ((-Float32.ofBits (sboUnpackLo sizePacked)) / Float32.ofBits 0x40000000)) ∧
    -- Recompose lambda
    (∃ s, Jvm.runJvmRes sboBaseHooks 25 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_1_prog
      (initSboState [(0, .heapRef 0), (1, .f32 sc), (2, .ext (.cellWindow 0)), (3, .ext (.modifier [])),
        (4, .i32 0), (5, .i32 0), (6, .ext (.composer true)), (7, .i32 0)] {} {}) =
      some (.ext .unitObj, s) ∧
      s.heap.recomposeCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · -- $lambda$0$8$0$0: step to PC 7 (`IntOffsetKt.round-k-4lQ0M`), rewrite `hRound`, finish
    have ⟨locs7, h0_7, _⟩ := sbo_stepUntil_proj sboBaseHooks 7 20
      TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_8_0_0_prog 0
      TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_8_0_0_prog
      (initSboState [(0, .ext (.offsetCalcFn off)), (1, .ext .density)] {} {})
      13 [.i64 off] {} {} (fun _ => ()) () (by jvm_rfl)
    have hdrop7 :
        TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_8_0_0_prog.drop 7 =
        .invokestatic "androidx/compose/ui/unit/IntOffsetKt" "round-k-4lQ0M" "(J)J" ::
        TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_8_0_0_prog.drop 8 := rfl
    have hRd := sbo_step_roundOffset (fuel := 12) (pc := 7)
      (prog := TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_8_0_0_prog)
      (rest := TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_8_0_0_prog.drop 8)
      hRound (srest := []) (locs := locs7) (jh := {}) (hp := {})
    have ⟨endSt, hFin, _⟩ := sbo_finish_proj sboBaseHooks 12
      TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_8_0_0_prog 8
      (TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_8_0_0_prog.drop 8)
      ⟨8, [.i64 roundedOff], locs7, {}, {}⟩ (.ext (.boxedIntOffset roundedOff)) (fun _ => ()) () (by jvm_rfl)
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 sboBaseHooks 20 _ _ _ rfl
      (h0_7.trans (by rw [hdrop7]; exact hRd.trans hFin))⟩
  · jvm_prove
  · jvm_prove

theorem transientSelectingBoxOverlay_composable_equiv (sc : Float32) (tl tr br bl cwTopLeft : UInt64) :
    let jh0 : Jvm.JvmHeap SboExt :=
      { objects := #[.instance sboClsTransientBox [("rect", .ext (.rect tl tr br bl))]] }
    -- Active path: SelectingBox + 4 handles with ONLY handle index 2 active ([false, false, true, false])
    (∃ s, Jvm.runJvmRes sboBaseHooks 1800 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_prog
      (initSboState [(0, .heapRef 0), (1, .f32 sc), (2, .ext (.cellWindow cwTopLeft)), (3, .null),
        (4, .ext (.composer true)), (5, .i32 0), (6, .i32 8)] {} jh0) =
      some (.unit, s) ∧
      s.heap.selectingBoxMods = some ["fillMaxSize", "boxLayoutByHandles"] ∧
      s.heap.handlesActive = [false, false, true, false] ∧
      s.heap.handlesMods = List.replicate 4 ["offset", "graphicsLayer"] ∧
      s.heap.updateScopeCalls = 1) ∧
    -- Skip path
    (∃ s, Jvm.runJvmRes sboBaseHooks 200 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_prog
      (initSboState [(0, .heapRef 0), (1, .f32 sc), (2, .ext (.cellWindow cwTopLeft)), (3, .ext (.modifier [])),
        (4, .ext (.composer false)), (5, .i32 0), (6, .i32 0)] {} jh0) =
      some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.selectingBoxMods = none ∧
      s.heap.handlesActive = []) := by
  dsimp only
  constructor
  · jvm_prove
  · jvm_prove

/-- **W3-C5 Concrete Witness 1 (`selectingBoxOverlays_rectTranslate_witness`)**:
    1. Verifies `Rect(l=1f, t=2f, r=5f, b=7f).translate(dx=3f, dy=-4f) = Rect(4f, -2f, 8f, 3f)`
       and `Rect(10f, 20f, 30f, 40f).translate(-3f, -5f) = Rect(7f, 15f, 27f, 35f)`
       (exact IEEE-754 addition `sboPlusOffset`, strictly `≠ sboMinusOffset`!).
    2. Executes REAL lifted `TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_prog` on
       `Rect(10f, 20f, 30f, 40f)` and `cellWindow.topLeft = IntOffset(3, 5)`: because the bytecode
       computes `-cellWindow.topLeft.toOffset()` (sign-bit XOR `0x8000000080000000`) BEFORE calling
       `Rect.translate-k-4lQ0M`, additive `Rect.translate` (`sboPlusOffset`) translates every corner
       by `negTopLeft = sboIntOffsetToOffset (sboPackIntOffset 3 5) ^^^ 9223372039002259456`
       (shifting `(10f, 20f, 30f, 40f)` to `(7f, 15f, 27f, 35f)`, not `(13f, 25f, 33f, 45f)`!). -/
theorem selectingBoxOverlays_rectTranslate_witness :
    let f1  := Float32.ofBits 0x3f800000  -- 1.0f
    let f2  := Float32.ofBits 0x40000000  -- 2.0f
    let f3  := Float32.ofBits 0x40400000  -- 3.0f
    let f4  := Float32.ofBits 0x40800000  -- 4.0f
    let f5  := Float32.ofBits 0x40a00000  -- 5.0f
    let f7  := Float32.ofBits 0x40e00000  -- 7.0f
    let f8  := Float32.ofBits 0x41000000  -- 8.0f
    let fm2 := Float32.ofBits 0xc0000000  -- -2.0f
    let fm3 := Float32.ofBits 0xc0400000  -- -3.0f
    let fm4 := Float32.ofBits 0xc0800000  -- -4.0f
    let fm5 := Float32.ofBits 0xc0a00000  -- -5.0f
    let d   := sboPackOffset f3 fm4
    let dNeg := sboPackOffset fm3 fm5
    let f10 := Float32.ofBits 0x41200000  -- 10.0f
    let f15 := Float32.ofBits 0x41700000  -- 15.0f
    let f20 := Float32.ofBits 0x41a00000  -- 20.0f
    let f27 := Float32.ofBits 0x41d80000  -- 27.0f
    let f30 := Float32.ofBits 0x41f00000  -- 30.0f
    let f35 := Float32.ofBits 0x420c0000  -- 35.0f
    let f40 := Float32.ofBits 0x42200000  -- 40.0f
    let tl  := sboPackOffset f10 f20
    let tr  := sboPackOffset f30 f20
    let br  := sboPackOffset f30 f40
    let bl  := sboPackOffset f10 f40
    let negTopLeft := sboIntOffsetToOffset (sboPackIntOffset 3 5) ^^^ 9223372039002259456
    let jh0 : Jvm.JvmHeap SboExt :=
      { objects := #[.instance sboClsTransientBox [("rect", .ext (.rect tl tr br bl))]] }
    sboPlusOffset (sboPackOffset f1 f2) d = sboPackOffset f4 fm2 ∧
    sboPlusOffset (sboPackOffset f5 f2) d = sboPackOffset f8 fm2 ∧
    sboPlusOffset (sboPackOffset f5 f7) d = sboPackOffset f8 f3 ∧
    sboPlusOffset (sboPackOffset f1 f7) d = sboPackOffset f4 f3 ∧
    sboPlusOffset (sboPackOffset f1 f2) d ≠ sboMinusOffset (sboPackOffset f1 f2) d ∧
    sboPlusOffset tl dNeg = sboPackOffset f7 f15 ∧
    sboPlusOffset tr dNeg = sboPackOffset f27 f15 ∧
    sboPlusOffset br dNeg = sboPackOffset f27 f35 ∧
    sboPlusOffset bl dNeg = sboPackOffset f7 f35 ∧
    (∃ s, Jvm.runJvmRes sboBaseHooks 1800 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_prog
      (initSboState [(0, .heapRef 0), (1, .f32 f10), (2, .ext (.cellWindow (sboPackIntOffset 3 5))),
        (3, .null), (4, .ext (.composer true)), (5, .i32 0), (6, .i32 8)] {} jh0) =
      some (.unit, s) ∧
      s.heap.lastTranslatedRect = some
        (sboPlusOffset tl negTopLeft, sboPlusOffset tr negTopLeft,
         sboPlusOffset br negTopLeft, sboPlusOffset bl negTopLeft)) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, ?_⟩
  jvm_prove

/-- **W3-C5 Concrete Witness 2 (`selectingBoxOverlays_roundOffset_concrete_witness`)**:
    Executes REAL lifted `.offset` and `rememberSaveable` init lambdas on concrete non-integer
    `Float32` offsets, proving genuine float-to-int rounding (`1.6f → 2`, `-2.6f → -3`, `0.6f → 1`,
    `0.4f → 0`) instead of an identity hook! -/
theorem selectingBoxOverlays_roundOffset_concrete_witness :
    let off16m26 := sboPackOffset (Float32.ofBits 0x3fcccccd) (Float32.ofBits 0xc0266666) -- (1.6f, -2.6f)
    let off0604  := sboPackOffset (Float32.ofBits 0x3f19999a) (Float32.ofBits 0x3ecccccd) -- (0.6f, 0.4f)
    let exp2m3   := sboPackIntOffset 2 0xFFFFFFFD -- IntOffset(2, -3)
    let exp10    := sboPackIntOffset 1 0          -- IntOffset(1, 0)
    let jh1 : Jvm.JvmHeap SboExt :=
      { objects := #[
          .instance sboClsSelHandleState [("offsetCalculator", .ext (.offsetCalcFn off16m26))]] }
    let hpList : SboHeap :=
      { lists := [(0, [.ext (.mutState 0)])], nextListId := 1,
        mutStateVals := [(0, .ext (.confirmFn true))], nextMutStateId := 1 }
    -- Fixed .offset lambda: (1.6f, -2.6f) -> IntOffset(2, -3)
    (∃ s, Jvm.runJvmRes sboBaseHooks 20 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_8_4_0_prog
      (initSboState [(0, .heapRef 0), (1, .ext .density)] {} jh1) =
      some (.ext (.boxedIntOffset exp2m3), s)) ∧
    -- Transient .offset lambda: (0.6f, 0.4f) -> IntOffset(1, 0)
    (∃ s, Jvm.runJvmRes sboBaseHooks 20 TransientSelectingBoxOverlayKt_TransientSelectingBoxOverlay_0ghyQm8_lambda_0_8_0_0_prog
      (initSboState [(0, .ext (.offsetCalcFn off0604)), (1, .ext .density)] {} {}) =
      some (.ext (.boxedIntOffset exp10), s)) ∧
    -- Fixed rememberSaveable init lambda: (1.6f, -2.6f) -> initialValue = IntOffset(2, -3)
    (∃ s, Jvm.runJvmRes sboBaseHooks 30 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_L6O1Gz0_lambda_0_4_2_0_prog
      (initSboState [(0, .i64 off16m26), (2, .ext (.listRef 0)), (3, .i32 0)] hpList {}) =
      some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "initialValue" = some (.ext (.boxedIntOffset exp2m3))) ∧
    exp2m3 ≠ off16m26 ∧
    exp10 ≠ off0604 := by
  dsimp only
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove

end UiCells.KotlinJvmVerification

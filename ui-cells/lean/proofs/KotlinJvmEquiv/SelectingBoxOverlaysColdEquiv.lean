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

/-!
# Genuine Cold / Cache-Miss Composition Proof for `FixedSelectingBoxOverlay` (W3-C5)

Separated into a sibling file so the 4,500-step cold composition trace (`rememberQueue := []`,
where EVERY `remember` slot misses and executes its cold initializer) compiles cleanly well
under `-M4096` alongside `SelectingBoxOverlaysEquiv`'s warm + skip + static exact-descriptor
verification.
-/

private abbrev sboColdClsFixedBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox"
private abbrev sboColdClsTransientBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox"
private abbrev sboColdClsHandleState : String :=
  "com/alexvanyo/composelife/ui/cells/HandleState"
private abbrev sboColdClsSelHandleState : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"

private def sboCold1420Locs (rest : Nat → SboVal) : Nat → SboVal
  | 0 => .ext (.sessionValue 1)
  | 1 => .ext .setSelectionFn
  | 2 => .ext .getCellStateFn
  | 3 => .f32 (Float32.ofBits 0x41200000)
  | 4 => .ext (.cellWindow 0)
  | 5 => .ext (.modifier [])
  | 6 => .ext (.composer true)
  | 7 => .i32 0
  | 8 => .i32 32
  | 13 => .ext (.composer true)
  | 19 => .ext (.composer true)
  | 26 => .ext (.composer true)
  | 32 => .ext (.composer true)
  | 35 => .ext (.composer true)
  | 51 => .ext .paramStrResolver
  | 52 => .heapRef 32
  | 54 => .i32 0
  | k => rest k

private def sboCold1420Hp (base : SboHeap) : SboHeap :=
  { base with
    draggedFlags := [true, false, false, false]
    hoveredFlags := [false, true, false, false]
    pressedFlags := [false, false, false, true]
    rememberQueue := []
    nextInteractionId := 0
    coldInteractionSourcesCreated := 0
    selectingBoxMods := some ["fillMaxSize", "boxLayoutByHandles", "cellStateDragAndDropSource"]
    handlesActive := []
    handlesMods := []
    updateScopeCalls := 0 }

private def sboCold1420MidObjs : List (Jvm.HeapObj SboExt) :=
  let sc := Float32.ofBits 0x41200000
  [ .instance sboColdClsHandleState [("state", .heapRef 16)],
    .instance sboColdClsHandleState [("state", .heapRef 18)],
    .instance sboColdClsHandleState [("state", .heapRef 20)],
    .instance sboColdClsHandleState [("state", .heapRef 22)],
    .objArray sboColdClsSelHandleState #[.heapRef 28, .heapRef 29, .heapRef 30, .heapRef 31],
    .instance sboColdClsSelHandleState
      [("state", .heapRef 23), ("scaledCellPixelSize", .f32 sc),
       ("confirmValueChange", .ext (.confirmFn true)), ("offsetCalculator", .ext (.offsetCalcFn 0))],
    .instance sboColdClsSelHandleState
      [("state", .heapRef 24), ("scaledCellPixelSize", .f32 sc),
       ("confirmValueChange", .ext (.confirmFn true)), ("offsetCalculator", .ext (.offsetCalcFn 0))],
    .instance sboColdClsSelHandleState
      [("state", .heapRef 25), ("scaledCellPixelSize", .f32 sc),
       ("confirmValueChange", .ext (.confirmFn true)), ("offsetCalculator", .ext (.offsetCalcFn 0))],
    .instance sboColdClsSelHandleState
      [("state", .heapRef 26), ("scaledCellPixelSize", .f32 sc),
       ("confirmValueChange", .ext (.confirmFn true)), ("offsetCalculator", .ext (.offsetCalcFn 0))],
    .instance "java/util/List" [("arr", .heapRef 27)] ]

private theorem sboCold_array34_eq_of_mid (a : Array (Jvm.HeapObj SboExt))
    (hSz : a.size = 34) (hMid : (a.toList.drop 23).take 10 = sboCold1420MidObjs) :
    ∃ (o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o33 :
        Jvm.HeapObj SboExt),
      a = Array.mk (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: o8 :: o9 :: o10 :: o11 ::
        o12 :: o13 :: o14 :: o15 :: o16 :: o17 :: o18 :: o19 :: o20 :: o21 :: o22 ::
        (sboCold1420MidObjs ++ [o33])) := by
  cases a with
  | mk l =>
    match l, hSz, hMid with
    | o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: o8 :: o9 :: o10 :: o11 ::
      o12 :: o13 :: o14 :: o15 :: o16 :: o17 :: o18 :: o19 :: o20 :: o21 :: o22 ::
      m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: [o33], _, hM =>
      have hms : [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9] = sboCold1420MidObjs := hM
      refine ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17,
        o18, o19, o20, o21, o22, o33, ?_⟩
      rw [← hms]
      rfl

private def sboColdSc : Float32 := Float32.ofBits 0x41200000
private def sboColdF06 : Float32 := Float32.ofBits 0x3f19999a
private def sboColdF14 : Float32 := Float32.ofBits 0x3fb33333
private def sboColdF36 : Float32 := Float32.ofBits 0x40666666
private def sboColdF44 : Float32 := Float32.ofBits 0x408ccccd

private def sboColdExpAnims : List UInt64 :=
  [sboMinusOffset (sboPackOffset sboColdF06 sboColdF14) (sboIntOffsetToOffset (sboPackIntOffset 1 1)),
   sboMinusOffset (sboPackOffset sboColdF36 sboColdF14) (sboIntOffsetToOffset (sboPackIntOffset 4 1)),
   sboMinusOffset (sboPackOffset sboColdF36 sboColdF44) (sboIntOffsetToOffset (sboPackIntOffset 4 4)),
   sboMinusOffset (sboPackOffset sboColdF06 sboColdF44) (sboIntOffsetToOffset (sboPackIntOffset 1 4))]

private def sboColdJhInit : Jvm.JvmHeap SboExt :=
  { objects := #[
      .instance sboColdClsTransientBox
        [("rect", .ext (.rect
          (sboPackOffset sboColdF06 sboColdF14) (sboPackOffset sboColdF36 sboColdF14)
          (sboPackOffset sboColdF36 sboColdF44) (sboPackOffset sboColdF06 sboColdF44)))],
      .instance sboColdClsFixedBox
        [("topLeft", .i64 (sboPackIntOffset 1 1)), ("width", .i32 3), ("height", .i32 3),
         ("previousTransientSelectingBox", .heapRef 0)]] }

private def sboColdHpInit : SboHeap :=
  { draggedFlags := [true, false, false, false],
    hoveredFlags := [false, true, false, false],
    pressedFlags := [false, false, false, true],
    rememberQueue := [] }

private def sboColdStInit : SboState :=
  initSboState [(0, .ext (.sessionValue 1)), (1, .ext .setSelectionFn), (2, .ext .getCellStateFn),
    (3, .f32 sboColdSc), (4, .ext (.cellWindow 0)), (5, .null),
    (6, .ext (.composer true)), (7, .i32 0), (8, .i32 32)] sboColdHpInit sboColdJhInit

private theorem sboCold_chunk1 :
    (Jvm.stepFastUntil sboFastExecL1Hooks 1420 4500
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog 0
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog sboColdStInit).map (fun (r, is, s) =>
        (r, is, s.pc, s.stack, s.jvmHeap.objects.size, (s.jvmHeap.objects.toList.drop 23).take 10, s.jvmHeap.statics,
         (s.locals 0, s.locals 1, s.locals 2, s.locals 3, s.locals 4, s.locals 5, s.locals 6, s.locals 7,
          s.locals 8, s.locals 13, s.locals 19, s.locals 26, s.locals 32, s.locals 35,
          s.locals 51, s.locals 52, s.locals 54),
         (s.heap.coldGridAnchorsCreated, s.heap.coldAnimatablesInitial, s.heap.launchedEffects,
          s.heap.anchorUpdates, s.heap.coldHandleStatesCreated, s.heap.coldSelHandleStatesCreated),
         (s.heap.draggedFlags, s.heap.hoveredFlags, s.heap.pressedFlags, s.heap.rememberQueue,
          s.heap.nextInteractionId, s.heap.coldInteractionSourcesCreated, s.heap.selectingBoxMods,
          s.heap.handlesActive, s.heap.handlesMods, s.heap.updateScopeCalls))) =
    some (1315, FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog.drop 1420, 1420, [], 34, sboCold1420MidObjs, [],
      (.ext (.sessionValue 1), .ext .setSelectionFn, .ext .getCellStateFn, .f32 sboColdSc,
       .ext (.cellWindow 0), .ext (.modifier []), .ext (.composer true), .i32 0,
       .i32 32, .ext (.composer true), .ext (.composer true), .ext (.composer true),
       .ext (.composer true), .ext (.composer true), .ext .paramStrResolver, .heapRef 32, .i32 0),
      (1, sboColdExpAnims, 4, 4, 4, 4),
      ([true, false, false, false], [false, true, false, false], [false, false, false, true], [],
       0, 0, some ["fillMaxSize", "boxLayoutByHandles", "cellStateDragAndDropSource"], [], [], 0)) := by
  jvm_rfl

private theorem sboCold_chunk2
    (locs1 : Nat → SboVal) (hp1 : SboHeap)
    (o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o33 :
      Jvm.HeapObj SboExt) :
    (Jvm.runJvmResFast sboFastExecL1Hooks 1315
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog 1420
      (FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog.drop 1420)
      ⟨1420, [], sboCold1420Locs locs1,
       { objects := Array.mk (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: o8 :: o9 :: o10 ::
          o11 :: o12 :: o13 :: o14 :: o15 :: o16 :: o17 :: o18 :: o19 :: o20 :: o21 :: o22 ::
          (sboCold1420MidObjs ++ [o33])), statics := [] },
       sboCold1420Hp hp1⟩).map (fun (v, s) =>
        (v, (s.heap.coldGridAnchorsCreated, s.heap.coldAnimatablesInitial, s.heap.launchedEffects,
             s.heap.anchorUpdates, s.heap.coldHandleStatesCreated, s.heap.coldSelHandleStatesCreated,
             s.heap.coldInteractionSourcesCreated, s.heap.selectingBoxMods, s.heap.handlesActive,
             s.heap.handlesMods, s.heap.updateScopeCalls))) =
    some (.unit,
      (hp1.coldGridAnchorsCreated, hp1.coldAnimatablesInitial, hp1.launchedEffects,
       hp1.anchorUpdates, hp1.coldHandleStatesCreated, hp1.coldSelHandleStatesCreated,
       4, some ["fillMaxSize", "boxLayoutByHandles", "cellStateDragAndDropSource"],
       [true, true, false, true],
       List.replicate 4 ["offset", "graphicsLayer", "anchoredDraggable2D", "semantics"], 1)) := by
  jvm_rfl

/-- **Cold / Cache-Miss Composition Proof (`fixedSelectingBoxOverlay_cold_composition_equiv`)**:
    Executes REAL lifted `FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog` with an EMPTY
    `rememberQueue := []` (genuine cold / cache-miss composition where EVERY `remember` slot
    misses and executes its initializer!) AND with `sboFastListL1Hooks` (executing REAL lifted
    `getInitialHandles_prog`, `$1$1$1$1.<init>`, and `$lambda$0$8$1`/`$2`/`$3` with exact JVM
    descriptors and ZERO stubs!):
    On a concrete fractional `previousTransientSelectingBox` with `Rect(0.6f, 1.4f, 3.6f, 4.4f)`:
    - Real lifted `getInitialHandles_prog` extracts the exact 4 fractional corners.
    - Real `IntOffsetKt.round-k-4lQ0M` (`sboRoundOffset?`) rounds them inside the Lean kernel to
      `(1, 1), (4, 1), (4, 4), (1, 4)` (not floor `(0, 1), (3, 1), (3, 4), (0, 4)`!).
    - Every cold initializer executes: 1 `GridDraggableAnchors2d`, 4 `Animatable`s initialized with
      the exact fractional residues `offset - offset.round().toOffset()`, 4 `LaunchedEffect`s,
      4 `updateAnchors` calls, 4 `HandleState`s, 4 `SelectionDraggableHandleState`s,
      4 `MutableInteractionSource`s, `SelectingBox`, and 4 `SelectionHandle`s with active flags
      `[true, true, false, true]` and `updateScopeCalls = 1`. -/
theorem fixedSelectingBoxOverlay_cold_composition_equiv :
    let sc : Float32 := Float32.ofBits 0x41200000 -- 10.0f
    let f06 := Float32.ofBits 0x3f19999a -- 0.6f
    let f14 := Float32.ofBits 0x3fb33333 -- 1.4f
    let f36 := Float32.ofBits 0x40666666 -- 3.6f
    let f44 := Float32.ofBits 0x408ccccd -- 4.4f
    let jhFromTransient : Jvm.JvmHeap SboExt :=
      { objects := #[
          .instance sboColdClsTransientBox
            [("rect", .ext (.rect
              (sboPackOffset f06 f14) (sboPackOffset f36 f14)
              (sboPackOffset f36 f44) (sboPackOffset f06 f44)))],
          .instance sboColdClsFixedBox
            [("topLeft", .i64 (sboPackIntOffset 1 1)), ("width", .i32 3), ("height", .i32 3),
             ("previousTransientSelectingBox", .heapRef 0)]] }
    let hpCold : SboHeap :=
      { draggedFlags := [true, false, false, false],
        hoveredFlags := [false, true, false, false],
        pressedFlags := [false, false, false, true],
        rememberQueue := [] }
    ∃ s, Jvm.runJvmRes sboFastListL1Hooks 4500 FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog
      (initSboState [(0, .ext (.sessionValue 1)), (1, .ext .setSelectionFn), (2, .ext .getCellStateFn),
        (3, .f32 sc), (4, .ext (.cellWindow 0)), (5, .null),
        (6, .ext (.composer true)), (7, .i32 0), (8, .i32 32)] hpCold jhFromTransient) =
      some (.unit, s) ∧
      s.heap.coldGridAnchorsCreated = 1 ∧
      s.heap.coldAnimatablesInitial =
        [sboMinusOffset (sboPackOffset f06 f14) (sboIntOffsetToOffset (sboPackIntOffset 1 1)),
         sboMinusOffset (sboPackOffset f36 f14) (sboIntOffsetToOffset (sboPackIntOffset 4 1)),
         sboMinusOffset (sboPackOffset f36 f44) (sboIntOffsetToOffset (sboPackIntOffset 4 4)),
         sboMinusOffset (sboPackOffset f06 f44) (sboIntOffsetToOffset (sboPackIntOffset 1 4))] ∧
      s.heap.launchedEffects = 4 ∧
      s.heap.anchorUpdates = 4 ∧
      s.heap.coldHandleStatesCreated = 4 ∧
      s.heap.coldSelHandleStatesCreated = 4 ∧
      s.heap.coldInteractionSourcesCreated = 4 ∧
      s.heap.selectingBoxMods = some ["fillMaxSize", "boxLayoutByHandles", "cellStateDragAndDropSource"] ∧
      s.heap.handlesActive = [true, true, false, true] ∧
      s.heap.handlesMods = List.replicate 4 ["offset", "graphicsLayer", "anchoredDraggable2D", "semantics"] ∧
      s.heap.updateScopeCalls = 1 := by
  dsimp only
  rw [sbo_fixedOverlay_runJvmRes_eq]
  have hChunk1 := sboCold_chunk1
  cases hStep1 : Jvm.stepFastUntil sboFastExecL1Hooks 1420 4500
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog 0
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog sboColdStInit with
  | none => simp [hStep1] at hChunk1
  | some p1 =>
    rcases p1 with ⟨rem1, is1, s1⟩
    rcases s1 with ⟨pc1, stk1, locs1, jh1, hp1⟩
    simp only [hStep1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hChunk1
    rcases hChunk1 with ⟨hrem1, his1, hpc1, hstk1, hjhSz, hjhMid, hjhStat, hLocs, hCold1, hHp1⟩
    have hRun1 := Jvm.runJvmResFast_of_stepFastUntil sboFastExecL1Hooks 1420 4500
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog 0
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog sboColdStInit rem1 is1 ⟨pc1, stk1, locs1, jh1, hp1⟩ hStep1
    subst hrem1 his1 hpc1 hstk1
    rcases hLocs with ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl13, hl19, hl26, hl32, hl35, hl51, hl52, hl54⟩
    rcases hCold1 with ⟨hcGrid, hcAnims, hcLaunch, hcAnch, hcHS, hcSHS⟩
    rcases hHp1 with ⟨hDrag, hHov, hPres, hRq, hNextInt, hCis, hSbm, hHa, hHm, hUpd⟩
    have hLocEq : locs1 = sboCold1420Locs locs1 := by
      funext k
      match k with
      | 0 => exact hl0 | 1 => exact hl1 | 2 => exact hl2 | 3 => exact hl3
      | 4 => exact hl4 | 5 => exact hl5 | 6 => exact hl6 | 7 => exact hl7
      | 8 => exact hl8 | 13 => exact hl13 | 19 => exact hl19 | 26 => exact hl26
      | 32 => exact hl32 | 35 => exact hl35 | 51 => exact hl51 | 52 => exact hl52
      | 54 => exact hl54
      | 9 | 10 | 11 | 12 | 14 | 15 | 16 | 17 | 18 | 20 | 21 | 22 | 23 | 24 | 25
      | 27 | 28 | 29 | 30 | 31 | 33 | 34 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43
      | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 53 | _ + 55 => rfl
    have hHpEq : hp1 = sboCold1420Hp hp1 := by
      rcases hp1 with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16,
        f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30⟩
      dsimp only at hDrag hHov hPres hRq hNextInt hCis hSbm hHa hHm hUpd
      subst hDrag hHov hPres hRq hNextInt hCis hSbm hHa hHm hUpd
      rfl
    obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18,
            o19, o20, o21, o22, o33, hJhObjs⟩ := sboCold_array34_eq_of_mid jh1.objects hjhSz hjhMid
    have hJhEq : jh1 = { objects := Array.mk (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: o8 ::
        o9 :: o10 :: o11 :: o12 :: o13 :: o14 :: o15 :: o16 :: o17 :: o18 :: o19 :: o20 :: o21 ::
        o22 :: (sboCold1420MidObjs ++ [o33])), statics := [] } := by
      cases jh1; dsimp only at hJhObjs hjhStat; rw [hJhObjs, hjhStat]
    rw [hLocEq, hHpEq, hJhEq] at hRun1
    have ⟨endSt, hChunk2, hPost⟩ := sbo_finish_proj sboFastExecL1Hooks 1315
      FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog 1420
      (FixedSelectingBoxOverlayKt_FixedSelectingBoxOverlay_prog.drop 1420)
      ⟨1420, [], sboCold1420Locs locs1,
       { objects := Array.mk (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: o8 :: o9 :: o10 ::
          o11 :: o12 :: o13 :: o14 :: o15 :: o16 :: o17 :: o18 :: o19 :: o20 :: o21 :: o22 ::
          (sboCold1420MidObjs ++ [o33])), statics := [] },
       sboCold1420Hp hp1⟩
      .unit
      (fun s => (s.heap.coldGridAnchorsCreated, s.heap.coldAnimatablesInitial, s.heap.launchedEffects,
        s.heap.anchorUpdates, s.heap.coldHandleStatesCreated, s.heap.coldSelHandleStatesCreated,
        s.heap.coldInteractionSourcesCreated, s.heap.selectingBoxMods, s.heap.handlesActive,
        s.heap.handlesMods, s.heap.updateScopeCalls))
      (hp1.coldGridAnchorsCreated, hp1.coldAnimatablesInitial, hp1.launchedEffects,
       hp1.anchorUpdates, hp1.coldHandleStatesCreated, hp1.coldSelHandleStatesCreated,
       4, some ["fillMaxSize", "boxLayoutByHandles", "cellStateDragAndDropSource"],
       [true, true, false, true],
       List.replicate 4 ["offset", "graphicsLayer", "anchoredDraggable2D", "semantics"], 1)
      (sboCold_chunk2 locs1 hp1 o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o33)
    simp only [Prod.mk.injEq] at hPost
    rcases hPost with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 sboFastExecL1Hooks 4500 _ _ _ rfl (hRun1.trans hChunk2),
      p1.trans hcGrid, p2.trans hcAnims, p3.trans hcLaunch, p4.trans hcAnch,
      p5.trans hcHS, p6.trans hcSHS, p7, p8, p9, p10, p11⟩

end UiCells.KotlinJvmVerification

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

import Jvm.Semantics
import LayoutAnchorsJvmSemantics
import KotlinJvmBytecode
import models.LayoutAndAnchorsModel
import theorems.LayoutAndAnchorsModelTheorems

namespace UiCommon.KotlinJvmVerification

open UiCommon.LayoutAnchorsJvmSemantics
open UiCommon.KotlinJvmBytecode
open UiCommon.LayoutAnchorsModel

set_option maxRecDepth 4000

/-! ### `LayoutDirectionAwareScopeExtensionsKt` (all 12 Rect & IntRect corner delegations) -/

theorem layoutDir_rect_corners_equiv (rtl : Bool) (rid : Nat) (hp : LayHeap) :
    let st := initLayJvmState [(0, .ext (.scope rtl)), (1, .ext (.rect rid))] hp {}
    Jvm.runJvm layBaseHooks 20 LayoutDirectionAwareScopeExtensionsKt_getTopStart_prog st =
      some (.i64 (hp.rectCorner "topStart" rid rtl)) ∧
    Jvm.runJvm layBaseHooks 20 LayoutDirectionAwareScopeExtensionsKt_getTopEnd_prog st =
      some (.i64 (hp.rectCorner "topEnd" rid rtl)) ∧
    Jvm.runJvm layBaseHooks 20 LayoutDirectionAwareScopeExtensionsKt_getCenterStart_prog st =
      some (.i64 (hp.rectCorner "centerStart" rid rtl)) ∧
    Jvm.runJvm layBaseHooks 20 LayoutDirectionAwareScopeExtensionsKt_getCenterEnd_prog st =
      some (.i64 (hp.rectCorner "centerEnd" rid rtl)) ∧
    Jvm.runJvm layBaseHooks 20 LayoutDirectionAwareScopeExtensionsKt_getBottomStart_prog st =
      some (.i64 (hp.rectCorner "bottomStart" rid rtl)) ∧
    Jvm.runJvm layBaseHooks 20 LayoutDirectionAwareScopeExtensionsKt_getBottomEnd_prog st =
      some (.i64 (hp.rectCorner "bottomEnd" rid rtl)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem layoutDir_intRect_corners_equiv (rtl : Bool) (rid : Nat) (hp : LayHeap) :
    let st := initLayJvmState [(0, .ext (.scope rtl)), (1, .ext (.intRect rid))] hp {}
    Jvm.runJvm layBaseHooks 20 LayoutDirectionAwareScopeExtensionsKt_getTopStart_1_prog st =
      some (.i64 (hp.intRectCorner "topStart" rid rtl)) ∧
    Jvm.runJvm layBaseHooks 20 LayoutDirectionAwareScopeExtensionsKt_getTopEnd_1_prog st =
      some (.i64 (hp.intRectCorner "topEnd" rid rtl)) ∧
    Jvm.runJvm layBaseHooks 20 LayoutDirectionAwareScopeExtensionsKt_getCenterStart_1_prog st =
      some (.i64 (hp.intRectCorner "centerStart" rid rtl)) ∧
    Jvm.runJvm layBaseHooks 20 LayoutDirectionAwareScopeExtensionsKt_getCenterEnd_1_prog st =
      some (.i64 (hp.intRectCorner "centerEnd" rid rtl)) ∧
    Jvm.runJvm layBaseHooks 20 LayoutDirectionAwareScopeExtensionsKt_getBottomStart_1_prog st =
      some (.i64 (hp.intRectCorner "bottomStart" rid rtl)) ∧
    Jvm.runJvm layBaseHooks 20 LayoutDirectionAwareScopeExtensionsKt_getBottomEnd_1_prog st =
      some (.i64 (hp.intRectCorner "bottomEnd" rid rtl)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### `PlaceableExtensionsKt` & `LayoutCoordinatesExtensionsKt` -/

private theorem i2l_packIntSize (w h : UInt32) :
    (UInt64.ofBitVec (w.toBitVec.signExtend 64) <<< 32 |||
      UInt64.ofBitVec (h.toBitVec.signExtend 64) &&& 4294967295) = packIntSize w h := by
  unfold packIntSize
  cases w with | ofBitVec wb =>
  cases h with | ofBitVec hb =>
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  by_cases hlt : i < 32
  · have hmask : (4294967295#64)[i] = true := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 32 - 1) i = true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hlt
    simp [hlt, hmask, BitVec.getElem_signExtend]
  · have hmask : (4294967295#64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 32 - 1) i = false
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_false hlt
    have hsub : i - 32 < 32 := by omega
    simp [hlt, hmask, hsub, BitVec.getElem_signExtend]

theorem placeable_getSize_equiv (w h : UInt32) (hp : LayHeap) :
    Jvm.runJvm layBaseHooks 35 PlaceableExtensionsKt_getSize_prog
      (initLayJvmState [(0, .ext (.placeable w h))] hp {}) =
    some (.i64 (packIntSize w h)) := by
  have hstep :
      Jvm.runJvm layBaseHooks 35 PlaceableExtensionsKt_getSize_prog
        (initLayJvmState [(0, .ext (.placeable w h))] hp {}) =
      some (.i64 (UInt64.ofBitVec (w.toBitVec.signExtend 64) <<< 32 |||
        UInt64.ofBitVec (h.toBitVec.signExtend 64) &&& 4294967295)) := rfl
  rw [hstep, i2l_packIntSize]

theorem layoutCoordinates_realBoundsInParent_equiv (pos sz : UInt64) (hp : LayHeap) :
    Jvm.runJvm layBaseHooks 20 LayoutCoordinatesExtensionsKt_realBoundsInParent_prog
      (initLayJvmState [(0, .ext (.layoutCoords pos sz))] hp {}) =
    some (.ext (.rectFromPosSize pos (hp.intSizeToSize sz))) := rfl

/-! ### `DraggableAnchors2DConfig` -/

theorem anchorsConfig_init_equiv (hp : LayHeap) :
    let jh : Jvm.JvmHeap LayExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/DraggableAnchors2DConfig" []] }
    ∃ endSt,
      Jvm.runJvmRes layBaseHooks 20 DraggableAnchors2DConfig_init_prog
        (initLayJvmState [(0, .heapRef 0)] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "anchors" = some (.heapRef 1) :=
  ⟨_, rfl, rfl⟩

theorem anchorsConfig_getAnchors_and_clinit_equiv (xs : List (Nat × UInt64)) (hp : LayHeap) :
    let jh : Jvm.JvmHeap LayExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/DraggableAnchors2DConfig"
          [("anchors", .ext (.anchorMap xs))]] }
    Jvm.runJvm layBaseHooks 10 DraggableAnchors2DConfig_getAnchors_ComposeLife_ui_common_prog
      (initLayJvmState [(0, .heapRef 0)] hp jh) = some (.ext (.anchorMap xs)) ∧
    (∃ endSt,
      Jvm.runJvmRes layBaseHooks 10 DraggableAnchors2DConfig_clinit_prog (initLayJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/DraggableAnchors2DConfig" "$stable" =
        some (.i32 8)) :=
  ⟨rfl, _, rfl, rfl⟩

theorem anchorsConfig_at_equiv (xs : List (Nat × UInt64)) (k : Nat) (o : UInt64) (hp : LayHeap) :
    let jh : Jvm.JvmHeap LayExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/DraggableAnchors2DConfig" [("anchors", .heapRef 1)],
          .instance "java/util/LinkedHashMap" [("entries", .ext (.anchorMap xs))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes layBaseHooks 20 DraggableAnchors2DConfig_at_prog
        (initLayJvmState [(0, .heapRef 0), (1, .ext (.anchorKey k)), (2, .i64 o)] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 1 "entries" =
        some (.ext (.anchorMap (linkedHashMapPut xs k o))) := by
  dsimp only
  let st0 := initLayJvmState [(0, .heapRef 0), (1, .ext (.anchorKey k)), (2, .i64 o)] hp
    { objects := #[
        .instance "com/alexvanyo/composelife/ui/util/DraggableAnchors2DConfig" [("anchors", .heapRef 1)],
        .instance "java/util/LinkedHashMap" [("entries", .ext (.anchorMap xs))]
      ] }
  let jh' : Jvm.JvmHeap LayExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/ui/util/DraggableAnchors2DConfig" [("anchors", .heapRef 1)],
        .instance "java/util/LinkedHashMap" [("entries", .ext (.anchorMap (linkedHashMapPut xs k o)))]
      ] }
  let prev : LVal := match xs.lookup k with | some old => .ext (.boxedOffset old) | none => .null
  have h1 : Jvm.runJvmRes layBaseHooks 20 DraggableAnchors2DConfig_at_prog st0 =
      Jvm.runJvmRes layBaseHooks 14 DraggableAnchors2DConfig_at_prog
        { st0 with pc := 6, stack := [prev], jvmHeap := jh' } := rfl
  change ∃ endSt, Jvm.runJvmRes layBaseHooks 20 DraggableAnchors2DConfig_at_prog st0 =
      some (.unit, endSt) ∧ getField? endSt.jvmHeap 1 "entries" =
      some (.ext (.anchorMap (linkedHashMapPut xs k o)))
  rw [h1]
  dsimp only [prev]
  cases xs.lookup k <;> exact ⟨_, rfl, rfl⟩

/-! ### `MapDraggableAnchors2D` -/

private def mkMapAnchorsHeap (xs : List (Nat × UInt64)) : Jvm.JvmHeap LayExt :=
  { objects := #[.instance "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D"
      [("anchors", .ext (.anchorMap xs))]] }

theorem mapAnchors_init_equiv (xs : List (Nat × UInt64)) (hp : LayHeap) :
    let jh : Jvm.JvmHeap LayExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D" []] }
    ∃ endSt,
      Jvm.runJvmRes layBaseHooks 20 MapDraggableAnchors2D_init_prog
        (initLayJvmState [(0, .heapRef 0), (1, .ext (.anchorMap xs))] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "anchors" = some (.ext (.anchorMap xs)) :=
  ⟨_, rfl, rfl⟩

theorem mapAnchors_positionOf_equiv (xs : List (Nat × UInt64)) (k : Nat) (hp : LayHeap) :
    Jvm.runJvm layBaseHooks 25 MapDraggableAnchors2D_positionOf_prog
      (initLayJvmState [(0, .heapRef 0), (1, .ext (.anchorKey k))] hp (mkMapAnchorsHeap xs)) =
    some (.i64 (positionOf xs hp.offsetUnspecified k)) := by
  unfold positionOf
  cases hl : xs.lookup k with
  | none =>
    have hstep :
        Jvm.runJvm layBaseHooks 25 MapDraggableAnchors2D_positionOf_prog
          (initLayJvmState [(0, .heapRef 0), (1, .ext (.anchorKey k))] hp (mkMapAnchorsHeap xs)) =
        Jvm.runJvm layBaseHooks 21 MapDraggableAnchors2D_positionOf_prog
          { initLayJvmState [(0, .heapRef 0), (1, .ext (.anchorKey k))] hp (mkMapAnchorsHeap xs) with
            pc := 4,
            stack := [match xs.lookup k with | some o => .ext (.boxedOffset o) | none => .null] } := rfl
    rw [hstep, hl]; rfl
  | some o =>
    have hstep :
        Jvm.runJvm layBaseHooks 25 MapDraggableAnchors2D_positionOf_prog
          (initLayJvmState [(0, .heapRef 0), (1, .ext (.anchorKey k))] hp (mkMapAnchorsHeap xs)) =
        Jvm.runJvm layBaseHooks 21 MapDraggableAnchors2D_positionOf_prog
          { initLayJvmState [(0, .heapRef 0), (1, .ext (.anchorKey k))] hp (mkMapAnchorsHeap xs) with
            pc := 4,
            stack := [match xs.lookup k with | some o => .ext (.boxedOffset o) | none => .null] } := rfl
    rw [hstep, hl]; rfl

theorem mapAnchors_hasPositionFor_equiv (xs : List (Nat × UInt64)) (k : Nat) (hp : LayHeap) :
    Jvm.runJvm layBaseHooks 15 MapDraggableAnchors2D_hasPositionFor_prog
      (initLayJvmState [(0, .heapRef 0), (1, .ext (.anchorKey k))] hp (mkMapAnchorsHeap xs)) =
    some (.bool (hasPositionFor xs k)) := rfl

theorem mapAnchors_getSize_equiv (xs : List (Nat × UInt64)) (hp : LayHeap) :
    Jvm.runJvm layBaseHooks 10 MapDraggableAnchors2D_getSize_prog
      (initLayJvmState [(0, .heapRef 0)] hp (mkMapAnchorsHeap xs)) =
    some (.i32 (UInt32.ofNat xs.length)) := rfl

theorem mapAnchors_closestAnchor_empty_equiv (pos : UInt64) (hp : LayHeap) :
    Jvm.runJvm layBaseHooks 30 MapDraggableAnchors2D_closestAnchor_prog
      (initLayJvmState [(0, .heapRef 0), (1, .i64 pos)] hp (mkMapAnchorsHeap [])) =
    some .null := rfl

theorem mapAnchors_closestAnchor_singleton_equiv (k : Nat) (o pos : UInt64) (hp : LayHeap) :
    Jvm.runJvm layBaseHooks 40 MapDraggableAnchors2D_closestAnchor_prog
      (initLayJvmState [(0, .heapRef 0), (1, .i64 pos)] hp (mkMapAnchorsHeap [(k, o)])) =
    some (.ext (.anchorKey k)) := rfl

/-- Pure functional loop matching `MapDraggableAnchors2D.closestAnchor`'s `minByOrNull` scan. -/
def closestAnchorScan (hp : LayHeap) (pos : UInt64) (bestK : Nat) (bestDist : Float32) :
    List (Nat × UInt64) → Nat
  | [] => bestK
  | (k, o) :: rest =>
    let d := hp.offsetDistSq (hp.offsetMinus pos o)
    let cmp := Jvm.floatCompare bestDist d
    if cmp.toBitVec.sle 0#32 then
      closestAnchorScan hp pos bestK bestDist rest
    else
      closestAnchorScan hp pos k d rest

/-- Pure model of `MapDraggableAnchors2D.closestAnchor` over arbitrary anchor lists. -/
def closestAnchorModel (hp : LayHeap) (pos : UInt64) : List (Nat × UInt64) → Option Nat
  | [] => none
  | [(k, _)] => some k
  | (k0, o0) :: rest =>
    some (closestAnchorScan hp pos k0 (hp.offsetDistSq (hp.offsetMinus pos o0)) rest)

private def mkIterHeap (origXs rem : List (Nat × UInt64)) : Jvm.JvmHeap LayExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D" [("anchors", .ext (.anchorMap origXs))],
      .instance "Iter" [("rem", .ext (.entryIter rem))]
    ] }

private def closestLocs (pos : UInt64) (bestK : Nat) (bestO : UInt64) (bestDist : Float32)
    (extra : Nat → LVal) : Nat → LVal :=
  setLocal (setLocal (setLocal (setLocal extra 1 (.i64 pos)) 5 (.heapRef 1))
    6 (.ext (.mapEntry bestK bestO))) 7 (.f32 bestDist)

private theorem closestLocs_eq (pos : UInt64) (bestK : Nat) (bestO : UInt64) (bestDist : Float32)
    (locs : Nat → LVal)
    (h1 : locs 1 = .i64 pos) (h5 : locs 5 = .heapRef 1)
    (h6 : locs 6 = .ext (.mapEntry bestK bestO)) (h7 : locs 7 = .f32 bestDist) :
    locs = closestLocs pos bestK bestO bestDist locs := by
  funext i
  unfold closestLocs setLocal
  by_cases hi7 : i = 7
  · subst hi7; simp [h7]
  · by_cases hi6 : i = 6
    · subst hi6; simp [h6]
    · by_cases hi5 : i = 5
      · subst hi5; simp [h5]
      · by_cases hi1 : i = 1
        · subst hi1; simp [h1]
        · simp [hi7, hi6, hi5, hi1]

private theorem closestAnchor_step_body (hp : LayHeap) (pos : UInt64) (origXs rest : List (Nat × UInt64))
    (k : Nat) (o : UInt64) (bestK : Nat) (bestO : UInt64) (bestDist : Float32)
    (extra : Nat → LVal) (f : Nat) :
    let locs := closestLocs pos bestK bestO bestDist extra
    let d := hp.offsetDistSq (hp.offsetMinus pos o)
    let locs1 := setLocal (setLocal (setLocal (setLocal locs 8 (.ext (.mapEntry k o))) 9 (.ext (.mapEntry k o)))
      10 (.i32 0)) 9 (.f32 d)
    Jvm.runJvm layBaseHooks (f + 19) MapDraggableAnchors2D_closestAnchor_prog
      ⟨34, [], locs, mkIterHeap origXs ((k, o) :: rest), hp⟩ =
    Jvm.runJvm layBaseHooks f MapDraggableAnchors2D_closestAnchor_prog
      ⟨53, [.i32 (Jvm.floatCompare bestDist d)], locs1, mkIterHeap origXs rest, hp⟩ := rfl

private theorem layRunJvm_ifle (f pc target : Nat) (cmp : UInt32) (stk : List LVal)
    (locs : Nat → LVal) (jh : Jvm.JvmHeap LayExt) (hp : LayHeap)
    (hget : MapDraggableAnchors2D_closestAnchor_prog[pc]? = some (.ifle target)) :
    Jvm.runJvm layBaseHooks (f + 1) MapDraggableAnchors2D_closestAnchor_prog
      ⟨pc, .i32 cmp :: stk, locs, jh, hp⟩ =
    Jvm.runJvm layBaseHooks f MapDraggableAnchors2D_closestAnchor_prog
      ⟨if cmp.toBitVec.sle 0#32 then target else pc + 1, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvm
  rw [hget]
  dsimp only [Jvm.JvmVal.asI32?, layBaseHooks]
  cases cmp.toBitVec.sle 0#32 <;> rfl

private theorem layRunJvm_ifne (f pc target : Nat) (b : Bool) (stk : List LVal)
    (locs : Nat → LVal) (jh : Jvm.JvmHeap LayExt) (hp : LayHeap)
    (hget : MapDraggableAnchors2D_closestAnchor_prog[pc]? = some (.ifne target)) :
    Jvm.runJvm layBaseHooks (f + 1) MapDraggableAnchors2D_closestAnchor_prog
      ⟨pc, .bool b :: stk, locs, jh, hp⟩ =
    Jvm.runJvm layBaseHooks f MapDraggableAnchors2D_closestAnchor_prog
      ⟨if b then target else pc + 1, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvm
  rw [hget]
  dsimp only [Jvm.JvmVal.asI32?, layBaseHooks]
  rw [Jvm.defaultIteVal_eq_if]
  cases b <;> rfl

private theorem closestAnchor_step_branch_le (hp : LayHeap) (origXs rest : List (Nat × UInt64))
    (cmp : UInt32) (hcmp : cmp.toBitVec.sle 0#32 = true) (locs : Nat → LVal) (f : Nat) :
    Jvm.runJvm layBaseHooks (f + 1) MapDraggableAnchors2D_closestAnchor_prog
      ⟨53, [.i32 cmp], locs, mkIterHeap origXs rest, hp⟩ =
    Jvm.runJvm layBaseHooks f MapDraggableAnchors2D_closestAnchor_prog
      ⟨58, [], locs, mkIterHeap origXs rest, hp⟩ := by
  rw [layRunJvm_ifle _ 53 58 _ _ _ _ _ rfl, hcmp]
  rfl

private theorem closestAnchor_step_branch_gt (hp : LayHeap) (origXs rest : List (Nat × UInt64))
    (cmp : UInt32) (hcmp : cmp.toBitVec.sle 0#32 = false) (k : Nat) (o : UInt64) (d : Float32)
    (extra : Nat → LVal) (f : Nat) :
    let locs1 := setLocal (setLocal (setLocal (setLocal extra 8 (.ext (.mapEntry k o))) 9 (.ext (.mapEntry k o)))
      10 (.i32 0)) 9 (.f32 d)
    let locs2 := setLocal (setLocal locs1 6 (.ext (.mapEntry k o))) 7 (.f32 d)
    Jvm.runJvm layBaseHooks (f + 5) MapDraggableAnchors2D_closestAnchor_prog
      ⟨53, [.i32 cmp], locs1, mkIterHeap origXs rest, hp⟩ =
    Jvm.runJvm layBaseHooks f MapDraggableAnchors2D_closestAnchor_prog
      ⟨58, [], locs2, mkIterHeap origXs rest, hp⟩ := by
  dsimp only
  rw [layRunJvm_ifle (f + 4) 53 58 _ _ _ _ _ rfl, hcmp]
  rfl

private theorem closestAnchor_step_exit (hp : LayHeap) (pos : UInt64) (origXs : List (Nat × UInt64))
    (bestK : Nat) (bestO : UInt64) (bestDist : Float32) (extra : Nat → LVal) (f : Nat) :
    Jvm.runJvm layBaseHooks (f + 12) MapDraggableAnchors2D_closestAnchor_prog
      ⟨58, [], closestLocs pos bestK bestO bestDist extra, mkIterHeap origXs [], hp⟩ =
    some (.ext (.anchorKey bestK)) := by
  have h1 :
      Jvm.runJvm layBaseHooks (f + 12) MapDraggableAnchors2D_closestAnchor_prog
        ⟨58, [], closestLocs pos bestK bestO bestDist extra, mkIterHeap origXs [], hp⟩ =
      Jvm.runJvm layBaseHooks (f + 10) MapDraggableAnchors2D_closestAnchor_prog
        ⟨60, [.bool false], closestLocs pos bestK bestO bestDist extra, mkIterHeap origXs [], hp⟩ := rfl
  rw [h1, layRunJvm_ifne (f + 9) 60 34 false _ _ _ _ rfl]
  rfl

private theorem closestAnchor_step_cont (hp : LayHeap) (pos : UInt64) (origXs : List (Nat × UInt64))
    (k2 : Nat) (o2 : UInt64) (tl : List (Nat × UInt64))
    (bestK : Nat) (bestO : UInt64) (bestDist : Float32) (extra : Nat → LVal) (f : Nat) :
    Jvm.runJvm layBaseHooks (f + 3) MapDraggableAnchors2D_closestAnchor_prog
      ⟨58, [], closestLocs pos bestK bestO bestDist extra, mkIterHeap origXs ((k2, o2) :: tl), hp⟩ =
    Jvm.runJvm layBaseHooks f MapDraggableAnchors2D_closestAnchor_prog
      ⟨34, [], closestLocs pos bestK bestO bestDist extra, mkIterHeap origXs ((k2, o2) :: tl), hp⟩ := by
  have h1 :
      Jvm.runJvm layBaseHooks (f + 3) MapDraggableAnchors2D_closestAnchor_prog
        ⟨58, [], closestLocs pos bestK bestO bestDist extra, mkIterHeap origXs ((k2, o2) :: tl), hp⟩ =
      Jvm.runJvm layBaseHooks (f + 1) MapDraggableAnchors2D_closestAnchor_prog
        ⟨60, [.bool true], closestLocs pos bestK bestO bestDist extra, mkIterHeap origXs ((k2, o2) :: tl), hp⟩ := rfl
  rw [h1, layRunJvm_ifne f 60 34 true _ _ _ _ rfl]
  rfl

private theorem closestAnchor_loop_equiv (hp : LayHeap) (pos : UInt64) (origXs : List (Nat × UInt64)) :
    ∀ (rest : List (Nat × UInt64)) (k : Nat) (o : UInt64) (bestK : Nat) (bestO : UInt64) (bestDist : Float32)
      (extra : Nat → LVal) (fuel : Nat),
      28 * (rest.length + 1) + 12 ≤ fuel →
      Jvm.runJvm layBaseHooks fuel MapDraggableAnchors2D_closestAnchor_prog
        ⟨34, [], closestLocs pos bestK bestO bestDist extra, mkIterHeap origXs ((k, o) :: rest), hp⟩ =
        some (.ext (.anchorKey (closestAnchorScan hp pos bestK bestDist ((k, o) :: rest)))) := by
  intro rest
  induction rest with
  | nil =>
    intro k o bestK bestO bestDist extra fuel hf
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hf
    dsimp only [closestAnchorScan]
    let d := hp.offsetDistSq (hp.offsetMinus pos o)
    let locs := closestLocs pos bestK bestO bestDist extra
    let locs1 := setLocal (setLocal (setLocal (setLocal locs 8 (.ext (.mapEntry k o))) 9 (.ext (.mapEntry k o)))
      10 (.i32 0)) 9 (.f32 d)
    have hsplit : m + (28 * (List.length ([] : List (Nat × UInt64)) + 1) + 12) = (m + 21) + 19 := by simp
    rw [hsplit, closestAnchor_step_body]
    cases hcmp : (Jvm.floatCompare bestDist d).toBitVec.sle 0#32
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsplit2 : m + 21 = (m + 16) + 5 := by omega
      rw [hsplit2, closestAnchor_step_branch_gt hp origXs [] _ hcmp k o d locs (m + 16)]
      have heq := closestLocs_eq pos k o d (setLocal (setLocal locs1 6 (.ext (.mapEntry k o))) 7 (.f32 d))
        (by simp [locs1, locs, closestLocs, setLocal])
        (by simp [locs1, locs, closestLocs, setLocal])
        (by simp [setLocal]) (by simp [setLocal])
      rw [heq, show m + 16 = (m + 4) + 12 by omega]
      exact closestAnchor_step_exit hp pos origXs k o d _ (m + 4)
    · simp only [↓reduceIte]
      have hsplit2 : m + 21 = (m + 20) + 1 := by omega
      rw [hsplit2, closestAnchor_step_branch_le hp origXs [] _ hcmp locs1 (m + 20)]
      have heq := closestLocs_eq pos bestK bestO bestDist locs1
        (by simp [locs1, locs, closestLocs, setLocal])
        (by simp [locs1, locs, closestLocs, setLocal])
        (by simp [locs1, locs, closestLocs, setLocal])
        (by simp [locs1, locs, closestLocs, setLocal])
      rw [heq, show m + 20 = (m + 8) + 12 by omega]
      exact closestAnchor_step_exit hp pos origXs bestK bestO bestDist _ (m + 8)
  | cons hd tl ih =>
    rcases hd with ⟨k2, o2⟩
    intro k o bestK bestO bestDist extra fuel hf
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hf
    dsimp only [closestAnchorScan]
    let d := hp.offsetDistSq (hp.offsetMinus pos o)
    let locs := closestLocs pos bestK bestO bestDist extra
    let locs1 := setLocal (setLocal (setLocal (setLocal locs 8 (.ext (.mapEntry k o))) 9 (.ext (.mapEntry k o)))
      10 (.i32 0)) 9 (.f32 d)
    have hsplit : m + (28 * (((k2, o2) :: tl).length + 1) + 12) = (m + (28 * (tl.length + 1) + 21)) + 19 := by
      simp; omega
    rw [hsplit, closestAnchor_step_body]
    cases hcmp : (Jvm.floatCompare bestDist d).toBitVec.sle 0#32
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsplit2 : m + (28 * (tl.length + 1) + 21) = (m + (28 * (tl.length + 1) + 16)) + 5 := by omega
      rw [hsplit2, closestAnchor_step_branch_gt hp origXs ((k2, o2) :: tl) _ hcmp k o d locs _]
      have heq := closestLocs_eq pos k o d (setLocal (setLocal locs1 6 (.ext (.mapEntry k o))) 7 (.f32 d))
        (by simp [locs1, locs, closestLocs, setLocal])
        (by simp [locs1, locs, closestLocs, setLocal])
        (by simp [setLocal]) (by simp [setLocal])
      rw [heq, show m + (28 * (tl.length + 1) + 16) = (m + (28 * (tl.length + 1) + 13)) + 3 by omega,
        closestAnchor_step_cont]
      exact ih k2 o2 k o d _ _ (by omega)
    · simp only [↓reduceIte]
      have hsplit2 : m + (28 * (tl.length + 1) + 21) = (m + (28 * (tl.length + 1) + 20)) + 1 := by omega
      rw [hsplit2, closestAnchor_step_branch_le hp origXs ((k2, o2) :: tl) _ hcmp locs1 _]
      have heq := closestLocs_eq pos bestK bestO bestDist locs1
        (by simp [locs1, locs, closestLocs, setLocal])
        (by simp [locs1, locs, closestLocs, setLocal])
        (by simp [locs1, locs, closestLocs, setLocal])
        (by simp [locs1, locs, closestLocs, setLocal])
      rw [heq, show m + (28 * (tl.length + 1) + 20) = (m + (28 * (tl.length + 1) + 17)) + 3 by omega,
        closestAnchor_step_cont]
      exact ih k2 o2 bestK bestO bestDist _ _ (by omega)

private theorem closestAnchor_step_prefix (hp : LayHeap) (pos : UInt64)
    (k0 : Nat) (o0 : UInt64) (k1 : Nat) (o1 : UInt64) (tl : List (Nat × UInt64)) (f : Nat) :
    let origXs := (k0, o0) :: (k1, o1) :: tl
    let d0 := hp.offsetDistSq (hp.offsetMinus pos o0)
    let locs0 := (initLayJvmState [(0, .heapRef 0), (1, .i64 pos)] hp (mkMapAnchorsHeap origXs)).locals
    let locsPre :=
      setLocal
        (setLocal
          (setLocal
            (setLocal
              (setLocal (setLocal locs0 4 (.ext (.entrySet origXs))) 5 (.heapRef 1))
              6 (.ext (.mapEntry k0 o0)))
            7 (.ext (.mapEntry k0 o0)))
          8 (.i32 0))
        7 (.f32 d0)
    Jvm.runJvm layBaseHooks (f + 30) MapDraggableAnchors2D_closestAnchor_prog
      (initLayJvmState [(0, .heapRef 0), (1, .i64 pos)] hp (mkMapAnchorsHeap origXs)) =
    Jvm.runJvm layBaseHooks f MapDraggableAnchors2D_closestAnchor_prog
      ⟨34, [], locsPre, mkIterHeap origXs ((k1, o1) :: tl), hp⟩ := by
  dsimp only
  let origXs := (k0, o0) :: (k1, o1) :: tl
  let locs0 := (initLayJvmState [(0, .heapRef 0), (1, .i64 pos)] hp (mkMapAnchorsHeap origXs)).locals
  have h1 :
      Jvm.runJvm layBaseHooks (f + 30) MapDraggableAnchors2D_closestAnchor_prog
        (initLayJvmState [(0, .heapRef 0), (1, .i64 pos)] hp (mkMapAnchorsHeap origXs)) =
      Jvm.runJvm layBaseHooks (f + 20) MapDraggableAnchors2D_closestAnchor_prog
        ⟨10, [.bool true], setLocal (setLocal locs0 4 (.ext (.entrySet origXs))) 5 (.heapRef 1),
          mkIterHeap origXs origXs, hp⟩ := rfl
  rw [h1, layRunJvm_ifne (f + 19) 10 13 true _ _ _ _ rfl]
  have h2 :
      Jvm.runJvm layBaseHooks (f + 19) MapDraggableAnchors2D_closestAnchor_prog
        ⟨13, [], setLocal (setLocal locs0 4 (.ext (.entrySet origXs))) 5 (.heapRef 1),
          mkIterHeap origXs origXs, hp⟩ =
      Jvm.runJvm layBaseHooks (f + 14) MapDraggableAnchors2D_closestAnchor_prog
        ⟨18, [.bool true],
          setLocal (setLocal (setLocal locs0 4 (.ext (.entrySet origXs))) 5 (.heapRef 1))
            6 (.ext (.mapEntry k0 o0)),
          mkIterHeap origXs ((k1, o1) :: tl), hp⟩ := rfl
  change Jvm.runJvm layBaseHooks (f + 19) MapDraggableAnchors2D_closestAnchor_prog
        ⟨13, [], setLocal (setLocal locs0 4 (.ext (.entrySet origXs))) 5 (.heapRef 1),
          mkIterHeap origXs origXs, hp⟩ = _
  rw [h2, layRunJvm_ifne (f + 13) 18 21 true _ _ _ _ rfl]
  rfl

/-- Universal bytecode equivalence of `MapDraggableAnchors2D.closestAnchor` over arbitrary anchor lists
    (empty, singleton, and multi-anchor `≥ 2` lists via loop induction). -/
theorem mapAnchors_closestAnchor_equiv (xs : List (Nat × UInt64)) (pos : UInt64) (hp : LayHeap)
    (fuel : Nat) (hf : 30 * xs.length + 45 ≤ fuel) :
    Jvm.runJvm layBaseHooks fuel MapDraggableAnchors2D_closestAnchor_prog
      (initLayJvmState [(0, .heapRef 0), (1, .i64 pos)] hp (mkMapAnchorsHeap xs)) =
    some (match closestAnchorModel hp pos xs with | some k => .ext (.anchorKey k) | none => .null) := by
  cases xs with
  | nil =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hf
    rfl
  | cons p0 rest =>
    rcases p0 with ⟨k0, o0⟩
    cases rest with
    | nil =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hf
      rfl
    | cons p1 tl =>
      rcases p1 with ⟨k1, o1⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hf
      let d0 := hp.offsetDistSq (hp.offsetMinus pos o0)
      let origXs := (k0, o0) :: (k1, o1) :: tl
      let locs0 := (initLayJvmState [(0, .heapRef 0), (1, .i64 pos)] hp (mkMapAnchorsHeap origXs)).locals
      let locsPre :=
        setLocal
          (setLocal
            (setLocal
              (setLocal
                (setLocal (setLocal locs0 4 (.ext (.entrySet origXs))) 5 (.heapRef 1))
                6 (.ext (.mapEntry k0 o0)))
              7 (.ext (.mapEntry k0 o0)))
            8 (.i32 0))
          7 (.f32 d0)
      have hfuelSplit : m + (30 * origXs.length + 45) = (m + (30 * (tl.length + 1) + 45)) + 30 := by
        simp [origXs]; omega
      rw [hfuelSplit, closestAnchor_step_prefix]
      have heq := closestLocs_eq pos k0 o0 d0 locsPre rfl rfl rfl rfl
      change Jvm.runJvm layBaseHooks (m + (30 * (tl.length + 1) + 45)) MapDraggableAnchors2D_closestAnchor_prog
        ⟨34, [], locsPre, mkIterHeap origXs ((k1, o1) :: tl), hp⟩ = _
      rw [heq]
      exact closestAnchor_loop_equiv hp pos origXs tl k1 o1 k0 o0 d0 _ _ (by omega)

theorem mapAnchors_equals_refl_equiv (xs : List (Nat × UInt64)) (hp : LayHeap) :
    Jvm.runJvm layBaseHooks 15 MapDraggableAnchors2D_equals_prog
      (initLayJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp (mkMapAnchorsHeap xs)) =
    some (.i32 1) := rfl

theorem mapAnchors_equals_equiv (xs ys : List (Nat × UInt64)) (hp : LayHeap) :
    let jhTwo : Jvm.JvmHeap LayExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D" [("anchors", .ext (.anchorMap xs))],
          .instance "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D" [("anchors", .ext (.anchorMap ys))]
        ] }
    let jhWrong : Jvm.JvmHeap LayExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D" [("anchors", .ext (.anchorMap xs))],
          .instance "com/alexvanyo/composelife/ui/util/DraggableAnchors2DConfig" []
        ] }
    Jvm.runJvm layBaseHooks 20 MapDraggableAnchors2D_equals_prog
      (initLayJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp (mkMapAnchorsHeap xs)) = some (.i32 1) ∧
    Jvm.runJvm layBaseHooks 20 MapDraggableAnchors2D_equals_prog
      (initLayJvmState [(0, .heapRef 0), (1, .null)] hp (mkMapAnchorsHeap xs)) = some (.i32 0) ∧
    Jvm.runJvm layBaseHooks 20 MapDraggableAnchors2D_equals_prog
      (initLayJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jhWrong) = some (.i32 0) ∧
    Jvm.runJvm layBaseHooks 20 MapDraggableAnchors2D_equals_prog
      (initLayJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jhTwo) =
      some (.bool (anchorMapEq xs ys)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  let jhTwo : Jvm.JvmHeap LayExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D" [("anchors", .ext (.anchorMap xs))],
        .instance "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D" [("anchors", .ext (.anchorMap ys))]
      ] }
  let locs := (initLayJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jhTwo).locals
  have h1 :
      Jvm.runJvm layBaseHooks 20 MapDraggableAnchors2D_equals_prog
        (initLayJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jhTwo) =
      Jvm.runJvm layBaseHooks 18 MapDraggableAnchors2D_equals_prog
        ⟨2, [.heapRef 1, .heapRef 0], locs, jhTwo, hp⟩ := rfl
  rw [h1]
  have h2 :
      Jvm.runJvm layBaseHooks 18 MapDraggableAnchors2D_equals_prog
        ⟨2, [.heapRef 1, .heapRef 0], locs, jhTwo, hp⟩ =
      Jvm.runJvm layBaseHooks 17 MapDraggableAnchors2D_equals_prog
        ⟨5, [], locs, jhTwo, hp⟩ := by
    conv => lhs; unfold Jvm.runJvm
    simp only [MapDraggableAnchors2D_equals_prog, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Jvm.JvmVal.refEq?, layBaseHooks, Jvm.defaultIteVal_eq_if]
    rfl
  rw [h2]
  have h3 :
      Jvm.runJvm layBaseHooks 17 MapDraggableAnchors2D_equals_prog ⟨5, [], locs, jhTwo, hp⟩ =
      Jvm.runJvm layBaseHooks 15 MapDraggableAnchors2D_equals_prog ⟨7, [.i32 1], locs, jhTwo, hp⟩ := rfl
  rw [h3]
  have h4 :
      Jvm.runJvm layBaseHooks 15 MapDraggableAnchors2D_equals_prog ⟨7, [.i32 1], locs, jhTwo, hp⟩ =
      Jvm.runJvm layBaseHooks 14 MapDraggableAnchors2D_equals_prog ⟨10, [], locs, jhTwo, hp⟩ := by
    conv => lhs; unfold Jvm.runJvm
    simp only [MapDraggableAnchors2D_equals_prog, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Jvm.JvmVal.asI32?, layBaseHooks, Jvm.defaultIteVal_eq_if]
    rfl
  rw [h4]
  have h5 :
      Jvm.runJvm layBaseHooks 14 MapDraggableAnchors2D_equals_prog ⟨10, [], locs, jhTwo, hp⟩ =
      Jvm.runJvm layBaseHooks 9 MapDraggableAnchors2D_equals_prog
        ⟨15, [.ext (.anchorMap ys), .ext (.anchorMap xs)], locs, jhTwo, hp⟩ := rfl
  rw [h5]
  have hstep :
      Jvm.stepInstr layBaseHooks
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
        ⟨15, [.ext (.anchorMap ys), .ext (.anchorMap xs)], locs, jhTwo, hp⟩ =
      .inl (some ⟨16, [.bool (anchorMapEq xs ys)], locs, jhTwo, hp⟩) := by
    have hxs : (Jvm.JvmVal.ext (LayExt.anchorMap xs)).equalsModeled jhTwo (fun e => layBaseHooks.beqExt e e) = true := by
      simp [Jvm.JvmVal.equalsModeled, layBaseHooks, layBeqExt_anchorMap_refl]
    have hys : (Jvm.JvmVal.ext (LayExt.anchorMap ys)).equalsModeled jhTwo (fun e => layBaseHooks.beqExt e e) = true := by
      simp [Jvm.JvmVal.equalsModeled, layBaseHooks, layBeqExt_anchorMap_refl]
    have hs := Jvm.stepInstr_areEqual layBaseHooks (pc := 15) (stkRest := []) (locs := locs) (hp := hp) hxs hys
    have hbeq : Jvm.JvmVal.beqVal layBaseHooks.beqExt (.ext (.anchorMap xs)) (.ext (.anchorMap ys)) =
        anchorMapEq xs ys := rfl
    rw [hbeq] at hs
    exact hs
  have h15 : MapDraggableAnchors2D_equals_prog[15]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z") := rfl
  conv => lhs; unfold Jvm.runJvm
  rw [h15]
  dsimp only
  rw [hstep]
  rfl

/-- Verifies that `MapDraggableAnchors2D.equals` is order-independent on the underlying anchor map. -/
theorem mapAnchors_equals_order_independent (k1 k2 : Nat) (o1 o2 : UInt64) (hne : k1 ≠ k2) (hp : LayHeap) :
    let jhPerm : Jvm.JvmHeap LayExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D"
            [("anchors", .ext (.anchorMap [(k1, o1), (k2, o2)]))],
          .instance "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D"
            [("anchors", .ext (.anchorMap [(k2, o2), (k1, o1)]))]
        ] }
    Jvm.runJvm layBaseHooks 20 MapDraggableAnchors2D_equals_prog
      (initLayJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jhPerm) =
      some (.bool true) := by
  dsimp only
  have h := (mapAnchors_equals_equiv [(k1, o1), (k2, o2)] [(k2, o2), (k1, o1)] hp).2.2.2
  rw [h]
  congr 1
  congr 1
  rw [anchorMapEq_iff_lookup]
  intro k
  by_cases h1 : k = k1
  · subst h1
    have hne' : (k == k2) = false := beq_eq_false_iff_ne.mpr hne
    simp [List.lookup, hne']
  · have h1' : (k == k1) = false := beq_eq_false_iff_ne.mpr h1
    by_cases h2 : k = k2
    · subst h2; simp [List.lookup, h1']
    · have h2' : (k == k2) = false := beq_eq_false_iff_ne.mpr h2
      simp [List.lookup, h1', h2']

theorem mapAnchors_hashCode_equiv (xs : List (Nat × UInt64)) (hp : LayHeap) :
    Jvm.runJvm layBaseHooks 15 MapDraggableAnchors2D_hashCode_prog
      (initLayJvmState [(0, .heapRef 0)] hp (mkMapAnchorsHeap xs)) =
    some (.i32 (31 * hp.mapHash xs)) := rfl

theorem mapAnchors_toString_equiv (xs : List (Nat × UInt64)) (hp : LayHeap) :
    Jvm.runJvm layBaseHooks 15 MapDraggableAnchors2D_toString_prog
      (initLayJvmState [(0, .heapRef 0)] hp (mkMapAnchorsHeap xs)) =
    some (.str ("MapDraggableAnchors2D(" ++ hp.mapToString xs ++ ")")) := rfl

end UiCommon.KotlinJvmVerification

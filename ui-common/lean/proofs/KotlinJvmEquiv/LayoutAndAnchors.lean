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
        some (.ext (.anchorMap ((k, o) :: xs.filter (fun p => p.1 != k)))) :=
  ⟨_, rfl, rfl⟩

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

theorem mapAnchors_equals_refl_equiv (xs : List (Nat × UInt64)) (hp : LayHeap) :
    Jvm.runJvm layBaseHooks 15 MapDraggableAnchors2D_equals_prog
      (initLayJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp (mkMapAnchorsHeap xs)) =
    some (.i32 1) := rfl

theorem mapAnchors_hashCode_equiv (xs : List (Nat × UInt64)) (hp : LayHeap) :
    Jvm.runJvm layBaseHooks 15 MapDraggableAnchors2D_hashCode_prog
      (initLayJvmState [(0, .heapRef 0)] hp (mkMapAnchorsHeap xs)) =
    some (.i32 (31 * hp.mapHash xs)) := rfl

theorem mapAnchors_toString_halts (xs : List (Nat × UInt64)) (hp : LayHeap) :
    Jvm.runJvm layBaseHooks 15 MapDraggableAnchors2D_toString_prog
      (initLayJvmState [(0, .heapRef 0)] hp (mkMapAnchorsHeap xs)) = none := rfl

end UiCommon.KotlinJvmVerification

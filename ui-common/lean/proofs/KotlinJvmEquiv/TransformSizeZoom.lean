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
import Jvm.Proofs
import GestureUtilJvmSemantics
import KotlinJvmBytecode
import models.GestureAndUtilModel
import theorems.GestureAndUtilModelTheorems
import proofs.KotlinJvmEquiv.TransformGesture

namespace UiCommon.KotlinJvmVerification

open UiCommon.GestureUtilJvmSemantics
open UiCommon.KotlinJvmBytecode
open UiCommon.GestureAndUtilModel

set_option maxRecDepth 8000

/-! ### `calculateCentroidSize` & `$default` (2 methods, full loop induction) -/

private def cSizeFilterLocs (excluded : List UInt32) (useCurBoxed useCurrent : Bool) (centroid : UInt64)
    (extra : Nat → GVal) : Nat → GVal :=
  setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal extra
    1 (.ext (.pointerTypeSet excluded))) 2 (mkBoolVal useCurBoxed useCurrent))
    3 (.i64 centroid)) 5 (.f32 (Float32.ofBits 0))) 6 (.i32 0))
    10 (.heapRef 0)) 12 (.heapRef 1)

private theorem cSize_filter_step_nil (excluded : List UInt32) (useCurBoxed useCurrent : Bool)
    (centroid : UInt64) (acc : List PointerChange) (extra : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformLeafHooks (f + 3) CustomTransformGestureDetectorKt_calculateCentroidSize_prog 40
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 40)
      ⟨40, [], cSizeFilterLocs excluded useCurBoxed useCurrent centroid extra, mkFilterHeap acc [], hp⟩ =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_prog 62
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 62)
      ⟨62, [], cSizeFilterLocs excluded useCurBoxed useCurrent centroid extra, mkFilterHeap acc [], hp⟩ := rfl

private theorem cSize_filter_step_cons_40_to_56 (excluded : List UInt32) (useCurBoxed useCurrent : Bool)
    (centroid : UInt64) (c : PointerChange) (rest acc : List PointerChange)
    (extra : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    let locs := cSizeFilterLocs excluded useCurBoxed useCurrent centroid extra
    let locs56 := setLocal (setLocal (setLocal locs 13 (.ext (.pointerChange c)))
      14 (.ext (.pointerChange c))) 15 (.i32 0)
    Jvm.runJvmResFast transformLeafHooks (f + 16) CustomTransformGestureDetectorKt_calculateCentroidSize_prog 40
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 40)
      ⟨40, [], locs, mkFilterHeap acc (c :: rest), hp⟩ =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_prog 56
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 56)
      ⟨56, [.bool (excluded.contains c.pointerType)], locs56, mkFilterHeap acc rest, hp⟩ := rfl

private theorem cSize_filter_step_56_false (c : PointerChange) (rest acc : List PointerChange)
    (locs : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformLeafHooks (f + 6) CustomTransformGestureDetectorKt_calculateCentroidSize_prog 56
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 56)
      ⟨56, [.bool false], setLocal (setLocal locs 10 (.heapRef 0)) 13 (.ext (.pointerChange c)),
        mkFilterHeap acc rest, hp⟩ =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_prog 40
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 40)
      ⟨40, [], setLocal (setLocal locs 10 (.heapRef 0)) 13 (.ext (.pointerChange c)),
        mkFilterHeap (acc ++ [c]) rest, hp⟩ := rfl

private theorem cSize_filter_step_56_true (rest acc : List PointerChange)
    (locs : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformLeafHooks (f + 1) CustomTransformGestureDetectorKt_calculateCentroidSize_prog 56
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 56)
      ⟨56, [.bool true], locs, mkFilterHeap acc rest, hp⟩ =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_prog 40
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 40)
      ⟨40, [], locs, mkFilterHeap acc rest, hp⟩ := rfl

private theorem cSize_filter_loop (excluded : List UInt32) (useCurBoxed useCurrent : Bool)
    (centroid : UInt64) (hp : GestureHeap) :
    ∀ (rem acc : List PointerChange) (extra : Nat → GVal) (fuel : Nat),
      25 * rem.length + 10 ≤ fuel →
      ∃ locs' f',
        fuel - (25 * rem.length + 10) ≤ f' ∧
        locs' 2 = mkBoolVal useCurBoxed useCurrent ∧ locs' 3 = .i64 centroid ∧
        locs' 5 = .f32 (Float32.ofBits 0) ∧ locs' 6 = .i32 0 ∧ locs' 10 = .heapRef 0 ∧
        Jvm.runJvmResFast transformLeafHooks fuel CustomTransformGestureDetectorKt_calculateCentroidSize_prog 40
          (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 40)
          ⟨40, [], cSizeFilterLocs excluded useCurBoxed useCurrent centroid extra, mkFilterHeap acc rem, hp⟩ =
        Jvm.runJvmResFast transformLeafHooks f' CustomTransformGestureDetectorKt_calculateCentroidSize_prog 62
          (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 62)
          ⟨62, [], locs', mkFilterHeap (acc ++ filterPointerChanges excluded rem) [], hp⟩ := by
  intro rem
  induction rem with
  | nil =>
    intro acc extra fuel hfuel
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    refine ⟨cSizeFilterLocs excluded useCurBoxed useCurrent centroid extra, m + 7, by omega,
      rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [filterPointerChanges, List.filter_nil, List.append_nil, List.length_nil]
    rw [show m + (25 * 0 + 10) = (m + 7) + 3 by omega]
    exact cSize_filter_step_nil excluded useCurBoxed useCurrent centroid acc extra hp (m + 7)
  | cons c rest ih =>
    intro acc extra fuel hfuel
    have hsplit : fuel = ((fuel - 22) + 6) + 16 := by simp at hfuel; omega
    let locs := cSizeFilterLocs excluded useCurBoxed useCurrent centroid extra
    let locs56 := setLocal (setLocal (setLocal locs 13 (.ext (.pointerChange c)))
      14 (.ext (.pointerChange c))) 15 (.i32 0)
    have hlocs56Eq : locs56 = cSizeFilterLocs excluded useCurBoxed useCurrent centroid locs56 := by
      funext i; unfold cSizeFilterLocs setLocal
      by_cases hi12 : i = 12
      · subst hi12; rfl
      · by_cases hi10 : i = 10
        · subst hi10; simp [hi12, locs56, locs, cSizeFilterLocs, setLocal]
        · by_cases hi6 : i = 6
          · subst hi6; simp [hi12, hi10, locs56, locs, cSizeFilterLocs, setLocal]
          · by_cases hi5 : i = 5
            · subst hi5; simp [hi12, hi10, hi6, locs56, locs, cSizeFilterLocs, setLocal]
            · by_cases hi3 : i = 3
              · subst hi3; simp [hi12, hi10, hi6, hi5, locs56, locs, cSizeFilterLocs, setLocal]
              · by_cases hi2 : i = 2
                · subst hi2; simp [hi12, hi10, hi6, hi5, hi3, locs56, locs, cSizeFilterLocs, setLocal]
                · by_cases hi1 : i = 1
                  · subst hi1; simp [hi12, hi10, hi6, hi5, hi3, hi2, locs56, locs, cSizeFilterLocs, setLocal]
                  · simp [hi12, hi10, hi6, hi5, hi3, hi2, hi1]
    have hpre := cSize_filter_step_cons_40_to_56 excluded useCurBoxed useCurrent centroid c rest acc extra hp
      ((fuel - 22) + 6)
    rw [filterPointerChanges_cons]
    cases hcont : excluded.contains c.pointerType
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h56Wrap : locs56 = setLocal (setLocal locs56 10 (.heapRef 0)) 13 (.ext (.pointerChange c)) := by
        funext i; unfold setLocal
        by_cases hi13 : i = 13
        · subst hi13; simp [locs56, setLocal]
        · by_cases hi10 : i = 10
          · subst hi10; simp [hi13, locs56, locs, cSizeFilterLocs, setLocal]
          · simp [hi13, hi10]
      have h56 : Jvm.runJvmResFast transformLeafHooks ((fuel - 22) + 6)
          CustomTransformGestureDetectorKt_calculateCentroidSize_prog 56
          (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 56)
          ⟨56, [.bool false], locs56, mkFilterHeap acc rest, hp⟩ =
        Jvm.runJvmResFast transformLeafHooks (fuel - 22)
          CustomTransformGestureDetectorKt_calculateCentroidSize_prog 40
          (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 40)
          ⟨40, [], locs56, mkFilterHeap (acc ++ [c]) rest, hp⟩ := by
        rw [h56Wrap]
        exact cSize_filter_step_56_false c rest acc locs56 hp (fuel - 22)
      obtain ⟨locs', f', hf', h2, h3, h5, h6, h10, hrun⟩ :=
        ih (acc ++ [c]) locs56 (fuel - 22) (by simp at hfuel; omega)
      rw [← hlocs56Eq] at hrun
      refine ⟨locs', f', by simp at hfuel ⊢; omega, h2, h3, h5, h6, h10, ?_⟩
      rw [hsplit, hpre, hcont, h56, hrun, List.append_assoc, List.singleton_append]
    · simp only [↓reduceIte]
      have h56 := cSize_filter_step_56_true rest acc locs56 hp ((fuel - 22) + 5)
      obtain ⟨locs', f', hf', h2, h3, h5, h6, h10, hrun⟩ :=
        ih acc locs56 ((fuel - 22) + 5) (by simp at hfuel; omega)
      rw [← hlocs56Eq] at hrun
      refine ⟨locs', f', by simp at hfuel ⊢; omega, h2, h3, h5, h6, h10, ?_⟩
      rw [hsplit, hpre, hcont, show (fuel - 22) + 6 = ((fuel - 22) + 5) + 1 by omega, h56, hrun]

private def cSizeSumLocs (useCurBoxed useCurrent : Bool) (centroid : UInt64) (dist : Float32)
    (cnt : UInt32) (idx len : Nat) (extra : Nat → GVal) : Nat → GVal :=
  setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal extra
    2 (mkBoolVal useCurBoxed useCurrent)) 3 (.i64 centroid)) 5 (.f32 dist))
    6 (.i32 cnt)) 7 (.heapRef 0)) 9 (.i32 (UInt32.ofNat idx))) 10 (.i32 (UInt32.ofNat len))

private theorem cSize_sum_step_75_to_77 (useCurBoxed useCurrent : Bool) (centroid : UInt64)
    (dist : Float32) (cnt : UInt32) (idx len : Nat) (extra : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformLeafHooks (f + 2) CustomTransformGestureDetectorKt_calculateCentroidSize_prog 75
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 75)
      ⟨75, [], cSizeSumLocs useCurBoxed useCurrent centroid dist cnt idx len extra, jh, hp⟩ =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_prog 77
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 77)
      ⟨77, [.i32 (UInt32.ofNat len), .i32 (UInt32.ofNat idx)],
        cSizeSumLocs useCurBoxed useCurrent centroid dist cnt idx len extra, jh, hp⟩ := rfl

private theorem cSize_sum_step_116_to_end (dist : Float32) (cnt : UInt32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal (setLocal locs 5 (.f32 dist)) 6 (.i32 cnt)
    Jvm.runJvmResFast transformLeafHooks (f + 6) CustomTransformGestureDetectorKt_calculateCentroidSize_prog 116
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 116)
      ⟨116, [], locs', jh, hp⟩ =
    some (.f32 (dist / cnt.toInt32.toFloat.toFloat32),
      ⟨121, [.f32 (dist / cnt.toInt32.toFloat.toFloat32)], locs', jh, hp⟩) := rfl

private theorem cSize_sum_step_78_to_80 (useCurBoxed useCurrent : Bool) (centroid : UInt64)
    (dist : Float32) (cnt : UInt32) (idx len : Nat) (extra : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformLeafHooks (f + 2) CustomTransformGestureDetectorKt_calculateCentroidSize_prog 78
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 78)
      ⟨78, [], cSizeSumLocs useCurBoxed useCurrent centroid dist cnt idx len extra, jh, hp⟩ =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_prog 80
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 80)
      ⟨80, [.i32 (UInt32.ofNat idx), .heapRef 0],
        cSizeSumLocs useCurBoxed useCurrent centroid dist cnt idx len extra, jh, hp⟩ := rfl

private theorem cSize_sum_step_81_to_87 (ch : PointerChange) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs87 := setLocal (setLocal (setLocal locs 11 (.ext (.pointerChange ch)))
      12 (.ext (.pointerChange ch))) 13 (.i32 0)
    Jvm.runJvmResFast transformLeafHooks (f + 6) CustomTransformGestureDetectorKt_calculateCentroidSize_prog 81
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 81)
      ⟨81, [.ext (.pointerChange ch)], locs, jh, hp⟩ =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_prog 87
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 87)
      ⟨87, [], locs87, jh, hp⟩ := rfl

private theorem cSize_sum_step_87_notPressed (cid : UInt64) (cpt : UInt32) (cppr : Bool)
    (cpos cppos : UInt64) (ccons : Bool) (idx : UInt32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let ch : PointerChange := ⟨cid, cpt, false, cppr, cpos, cppos, ccons⟩
    let locs' := setLocal (setLocal locs 9 (.i32 idx)) 12 (.ext (.pointerChange ch))
    Jvm.runJvmResFast transformLeafHooks (f + 7) CustomTransformGestureDetectorKt_calculateCentroidSize_prog 87
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 87)
      ⟨87, [], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_prog 75
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 75)
      ⟨75, [], setLocal locs' 9 (.i32 (idx + 1)), jh, hp⟩ := rfl

private theorem cSize_sum_step_87_notPrevPressed (cid : UInt64) (cpt : UInt32)
    (cpos cppos : UInt64) (ccons : Bool) (idx : UInt32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let ch : PointerChange := ⟨cid, cpt, true, false, cpos, cppos, ccons⟩
    let locs' := setLocal (setLocal locs 9 (.i32 idx)) 12 (.ext (.pointerChange ch))
    Jvm.runJvmResFast transformLeafHooks (f + 10) CustomTransformGestureDetectorKt_calculateCentroidSize_prog 87
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 87)
      ⟨87, [], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_prog 75
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 75)
      ⟨75, [], setLocal locs' 9 (.i32 (idx + 1)), jh, hp⟩ := rfl

private theorem cSize_sum_step_87_bothPressed (useCurBoxed useCurrent : Bool) (centroid : UInt64)
    (dist : Float32) (cnt : UInt32) (cid : UInt64) (cpt : UInt32)
    (cpos cppos : UInt64) (ccons : Bool) (idx : UInt32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let ch : PointerChange := ⟨cid, cpt, true, true, cpos, cppos, ccons⟩
    let locs' := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs
      2 (mkBoolVal useCurBoxed useCurrent)) 3 (.i64 centroid)) 5 (.f32 dist))
      6 (.i32 cnt)) 9 (.i32 idx)) 12 (.ext (.pointerChange ch))
    let pos := if useCurrent then cpos else cppos
    let newDist := dist + hp.ops.distance (hp.ops.minus pos centroid)
    let locsNext := setLocal (setLocal (setLocal (setLocal locs' 14 (.i64 pos))
      5 (.f32 newDist)) 6 (.i32 (cnt + 1))) 9 (.i32 (idx + 1))
    Jvm.runJvmResFast transformLeafHooks (f + (if useCurrent then 27 else 26))
      CustomTransformGestureDetectorKt_calculateCentroidSize_prog 87
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 87)
      ⟨87, [], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_prog 75
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 75)
      ⟨75, [], locsNext, jh, hp⟩ := by
  cases useCurBoxed <;> cases useCurrent <;> rfl

private theorem cSize_sum_loop (filtered : List PointerChange) (useCurBoxed useCurrent : Bool)
    (centroid : UInt64) (hp : GestureHeap) (hlen : filtered.length < 2 ^ 31) :
    ∀ (rem : List PointerChange) (idx : Nat) (dist : Float32) (cnt : UInt32)
      (extra : Nat → GVal) (fuel : Nat),
      filtered.drop idx = rem →
      idx ≤ filtered.length →
      39 * rem.length + 12 ≤ fuel →
      ∃ endSt,
        Jvm.runJvmResFast transformLeafHooks fuel CustomTransformGestureDetectorKt_calculateCentroidSize_prog 75
          (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 75)
          ⟨75, [], cSizeSumLocs useCurBoxed useCurrent centroid dist cnt idx filtered.length extra,
            mkFilterHeap filtered [], hp⟩ =
        some (.f32 (let (d, c) := centroidSizeAccum hp.ops useCurrent centroid dist cnt rem
          d / c.toInt32.toFloat.toFloat32), endSt) ∧
        endSt.heap = hp := by
  intro rem
  induction rem with
  | nil =>
    intro idx dist cnt extra fuel hdrop hle hfuel
    have hidx : idx = filtered.length := by
      have := congrArg List.length hdrop; simp at this; omega
    subst hidx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    let locs := cSizeSumLocs useCurBoxed useCurrent centroid dist cnt filtered.length filtered.length extra
    have hd77 : CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 77 =
        .if_icmpge 116 :: CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 78 := rfl
    have hsle : (UInt32.ofNat filtered.length).toBitVec.sle (UInt32.ofNat filtered.length).toBitVec = true := by
      simp [BitVec.sle_eq_decide]
    have h77 := step_if_icmpge_resFast transformLeafHooks (m + 9)
      CustomTransformGestureDetectorKt_calculateCentroidSize_prog 77 116
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 78)
      (UInt32.ofNat filtered.length) (UInt32.ofNat filtered.length) [] locs (mkFilterHeap filtered []) hp
    rw [hsle] at h77
    simp only [↓reduceIte] at h77
    have hlocsWrap : locs = setLocal (setLocal locs 5 (.f32 dist)) 6 (.i32 cnt) := by
      funext i; unfold setLocal
      by_cases hi6 : i = 6
      · subst hi6; simp [locs, cSizeSumLocs, setLocal]
      · by_cases hi5 : i = 5
        · subst hi5; simp [hi6, locs, cSizeSumLocs, setLocal]
        · simp [hi6, hi5]
    refine ⟨⟨121, [.f32 (dist / cnt.toInt32.toFloat.toFloat32)],
      locs, mkFilterHeap filtered [], hp⟩, ?_, rfl⟩
    dsimp only [centroidSizeAccum]
    rw [show m + 12 = (m + 10) + 2 by omega]
    rw [cSize_sum_step_75_to_77 useCurBoxed useCurrent centroid dist cnt filtered.length filtered.length extra
      (mkFilterHeap filtered []) hp (m + 10)]
    rw [hd77, show m + 10 = (m + 9) + 1 by omega, h77]
    conv => lhs; rw [hlocsWrap]
    rw [show m + 9 = (m + 3) + 6 by omega,
      cSize_sum_step_116_to_end dist cnt locs (mkFilterHeap filtered []) hp (m + 3), ← hlocsWrap]
  | cons ch rest ih =>
    intro idx dist cnt extra fuel hdrop hle hfuel
    have hlt : idx < filtered.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hget : filtered[idx]? = some ch := by
      have h1 : (filtered.drop idx)[0]? = some ch := by rw [hdrop]; rfl
      simpa using h1
    have hidxNat : (UInt32.ofNat idx).toNat = idx := by
      simp [Nat.mod_eq_of_lt (show idx < 2 ^ 32 by omega)]
    have hdrop' : filtered.drop (idx + 1) = rest := by
      have h1 : filtered.drop (idx + 1) = (filtered.drop idx).tail := by rw [← List.drop_drop, List.drop_one]
      rw [h1, hdrop]; rfl
    have hsle := tr_ui32_sle_false hlt hlen
    have haddIdx : UInt32.ofNat idx + (1 : UInt32) = UInt32.ofNat (idx + 1) := by
      apply UInt32.toNat_inj.mp; simp [UInt32.toNat_add]
    let locs := cSizeSumLocs useCurBoxed useCurrent centroid dist cnt idx filtered.length extra
    have hsplit : fuel = ((fuel - 39) + 37) + 2 := by simp at hfuel; omega
    have hd77 : CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 77 =
        .if_icmpge 116 :: CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 78 := rfl
    have h77 := step_if_icmpge_resFast transformLeafHooks ((fuel - 39) + 36)
      CustomTransformGestureDetectorKt_calculateCentroidSize_prog 77 116
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 78)
      (UInt32.ofNat idx) (UInt32.ofNat filtered.length) [] locs (mkFilterHeap filtered []) hp
    rw [hsle] at h77
    simp only [Bool.false_eq_true, ↓reduceIte] at h77
    have hd80 : CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 80 =
        .invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;" ::
          CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 81 := rfl
    have hst80 : Jvm.stepInstr transformLeafHooks (.invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;")
        ⟨80, [.i32 (UInt32.ofNat idx), .heapRef 0], locs, mkFilterHeap filtered [], hp⟩ =
        match filtered[(UInt32.ofNat idx).toNat]? with
        | some ch' => .inl (some ⟨81, [.ext (.pointerChange ch')], locs, mkFilterHeap filtered [], hp⟩)
        | none => .inr none := rfl
    rw [hidxNat, hget] at hst80
    have h80 := tr_step_invokeinterface transformLeafHooks ((fuel - 39) + 33)
      CustomTransformGestureDetectorKt_calculateCentroidSize_prog 80
      "java/util/List" "get" "(I)Ljava/lang/Object;"
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 81)
      [.i32 (UInt32.ofNat idx), .heapRef 0] locs (mkFilterHeap filtered []) hp
      ⟨81, [.ext (.pointerChange ch)], locs, mkFilterHeap filtered [], hp⟩ hst80 rfl
    let locs87 := setLocal (setLocal (setLocal locs 11 (.ext (.pointerChange ch)))
      12 (.ext (.pointerChange ch))) 13 (.i32 0)
    have hpre87 :
        Jvm.runJvmResFast transformLeafHooks fuel CustomTransformGestureDetectorKt_calculateCentroidSize_prog 75
          (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 75)
          ⟨75, [], locs, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast transformLeafHooks ((fuel - 39) + 27)
          CustomTransformGestureDetectorKt_calculateCentroidSize_prog 87
          (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 87)
          ⟨87, [], locs87, mkFilterHeap filtered [], hp⟩ := by
      rw [hsplit]
      rw [cSize_sum_step_75_to_77 useCurBoxed useCurrent centroid dist cnt idx filtered.length extra
        (mkFilterHeap filtered []) hp ((fuel - 39) + 37)]
      rw [hd77, show (fuel - 39) + 37 = ((fuel - 39) + 36) + 1 by omega, h77]
      rw [show (fuel - 39) + 36 = ((fuel - 39) + 34) + 2 by omega]
      rw [cSize_sum_step_78_to_80 useCurBoxed useCurrent centroid dist cnt idx filtered.length extra
        (mkFilterHeap filtered []) hp ((fuel - 39) + 34)]
      rw [hd80, show (fuel - 39) + 34 = ((fuel - 39) + 33) + 1 by omega, h80]
      rw [show (fuel - 39) + 33 = ((fuel - 39) + 27) + 6 by omega]
      exact cSize_sum_step_81_to_87 ch locs (mkFilterHeap filtered []) hp ((fuel - 39) + 27)
    have hlocsSkipEq : setLocal locs87 9 (.i32 (UInt32.ofNat (idx + 1))) =
        cSizeSumLocs useCurBoxed useCurrent centroid dist cnt (idx + 1) filtered.length locs87 := by
      funext i; unfold cSizeSumLocs setLocal
      by_cases hi10 : i = 10
      · subst hi10; simp [locs87, locs, cSizeSumLocs, setLocal]
      · by_cases hi9 : i = 9
        · subst hi9; simp [hi10]
        · by_cases hi7 : i = 7
          · subst hi7; simp [hi10, hi9, locs87, locs, cSizeSumLocs, setLocal]
          · by_cases hi6 : i = 6
            · subst hi6; simp [hi10, hi9, hi7, locs87, locs, cSizeSumLocs, setLocal]
            · by_cases hi5 : i = 5
              · subst hi5; simp [hi10, hi9, hi7, hi6, locs87, locs, cSizeSumLocs, setLocal]
              · by_cases hi3 : i = 3
                · subst hi3; simp [hi10, hi9, hi7, hi6, hi5, locs87, locs, cSizeSumLocs, setLocal]
                · by_cases hi2 : i = 2
                  · subst hi2; simp [hi10, hi9, hi7, hi6, hi5, hi3, locs87, locs, cSizeSumLocs, setLocal]
                  · simp [hi10, hi9, hi7, hi6, hi5, hi3, hi2]
    have hlocs87Wrap2 : locs87 = setLocal (setLocal locs87 9 (.i32 (UInt32.ofNat idx))) 12 (.ext (.pointerChange ch)) := by
      funext i; unfold setLocal
      by_cases hi12 : i = 12
      · subst hi12; simp [locs87, setLocal]
      · by_cases hi9 : i = 9
        · subst hi9; simp [hi12, locs87, locs, cSizeSumLocs, setLocal]
        · simp [hi12, hi9]
    rcases ch with ⟨cid, cpt, cpr, cppr, cpos, cppos, ccons⟩
    dsimp only [centroidSizeAccum]
    cases cpr <;> cases cppr
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h87 : Jvm.runJvmResFast transformLeafHooks ((fuel - 39) + 27)
          CustomTransformGestureDetectorKt_calculateCentroidSize_prog 87
          (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 87)
          ⟨87, [], locs87, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast transformLeafHooks ((fuel - 39) + 20)
          CustomTransformGestureDetectorKt_calculateCentroidSize_prog 75
          (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 75)
          ⟨75, [], setLocal locs87 9 (.i32 (UInt32.ofNat idx + 1)), mkFilterHeap filtered [], hp⟩ := by
        rw [hlocs87Wrap2, show (fuel - 39) + 27 = ((fuel - 39) + 20) + 7 by omega]
        exact cSize_sum_step_87_notPressed cid cpt false cpos cppos ccons (UInt32.ofNat idx) locs87
          (mkFilterHeap filtered []) hp ((fuel - 39) + 20)
      obtain ⟨endSt, hrun, hhp⟩ :=
        ih (idx + 1) dist cnt locs87 ((fuel - 39) + 20) hdrop' (by omega) (by simp at hfuel; omega)
      refine ⟨endSt, ?_, hhp⟩
      rw [hpre87, h87, haddIdx, hlocsSkipEq]; exact hrun
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h87 : Jvm.runJvmResFast transformLeafHooks ((fuel - 39) + 27)
          CustomTransformGestureDetectorKt_calculateCentroidSize_prog 87
          (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 87)
          ⟨87, [], locs87, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast transformLeafHooks ((fuel - 39) + 20)
          CustomTransformGestureDetectorKt_calculateCentroidSize_prog 75
          (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 75)
          ⟨75, [], setLocal locs87 9 (.i32 (UInt32.ofNat idx + 1)), mkFilterHeap filtered [], hp⟩ := by
        rw [hlocs87Wrap2, show (fuel - 39) + 27 = ((fuel - 39) + 20) + 7 by omega]
        exact cSize_sum_step_87_notPressed cid cpt true cpos cppos ccons (UInt32.ofNat idx) locs87
          (mkFilterHeap filtered []) hp ((fuel - 39) + 20)
      obtain ⟨endSt, hrun, hhp⟩ :=
        ih (idx + 1) dist cnt locs87 ((fuel - 39) + 20) hdrop' (by omega) (by simp at hfuel; omega)
      refine ⟨endSt, ?_, hhp⟩
      rw [hpre87, h87, haddIdx, hlocsSkipEq]; exact hrun
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have h87 : Jvm.runJvmResFast transformLeafHooks ((fuel - 39) + 27)
          CustomTransformGestureDetectorKt_calculateCentroidSize_prog 87
          (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 87)
          ⟨87, [], locs87, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast transformLeafHooks ((fuel - 39) + 17)
          CustomTransformGestureDetectorKt_calculateCentroidSize_prog 75
          (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 75)
          ⟨75, [], setLocal locs87 9 (.i32 (UInt32.ofNat idx + 1)), mkFilterHeap filtered [], hp⟩ := by
        rw [hlocs87Wrap2, show (fuel - 39) + 27 = ((fuel - 39) + 17) + 10 by omega]
        exact cSize_sum_step_87_notPrevPressed cid cpt cpos cppos ccons (UInt32.ofNat idx) locs87
          (mkFilterHeap filtered []) hp ((fuel - 39) + 17)
      obtain ⟨endSt, hrun, hhp⟩ :=
        ih (idx + 1) dist cnt locs87 ((fuel - 39) + 17) hdrop' (by omega) (by simp at hfuel; omega)
      refine ⟨endSt, ?_, hhp⟩
      rw [hpre87, h87, haddIdx, hlocsSkipEq]; exact hrun
    · simp only [Bool.and_true, ↓reduceIte]
      let pos := if useCurrent then cpos else cppos
      let newDist := dist + hp.ops.distance (hp.ops.minus pos centroid)
      have hlocs87Wrap6 : locs87 =
          setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs87
            2 (mkBoolVal useCurBoxed useCurrent)) 3 (.i64 centroid)) 5 (.f32 dist))
            6 (.i32 cnt)) 9 (.i32 (UInt32.ofNat idx)))
            12 (.ext (.pointerChange ⟨cid, cpt, true, true, cpos, cppos, ccons⟩)) := by
        funext i; unfold setLocal
        by_cases hi12 : i = 12
        · subst hi12; simp [locs87, setLocal]
        · by_cases hi9 : i = 9
          · subst hi9; simp [hi12, locs87, locs, cSizeSumLocs, setLocal]
          · by_cases hi6 : i = 6
            · subst hi6; simp [hi12, hi9, locs87, locs, cSizeSumLocs, setLocal]
            · by_cases hi5 : i = 5
              · subst hi5; simp [hi12, hi9, hi6, locs87, locs, cSizeSumLocs, setLocal]
              · by_cases hi3 : i = 3
                · subst hi3; simp [hi12, hi9, hi6, hi5, locs87, locs, cSizeSumLocs, setLocal]
                · by_cases hi2 : i = 2
                  · subst hi2; simp [hi12, hi9, hi6, hi5, hi3, locs87, locs, cSizeSumLocs, setLocal]
                  · simp [hi12, hi9, hi6, hi5, hi3, hi2]
      have h87 : Jvm.runJvmResFast transformLeafHooks ((fuel - 39) + 27)
          CustomTransformGestureDetectorKt_calculateCentroidSize_prog 87
          (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 87)
          ⟨87, [], locs87, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast transformLeafHooks ((fuel - 39) + (if useCurrent then 0 else 1))
          CustomTransformGestureDetectorKt_calculateCentroidSize_prog 75
          (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 75)
          ⟨75, [], setLocal (setLocal (setLocal (setLocal locs87 14 (.i64 pos))
            5 (.f32 newDist)) 6 (.i32 (cnt + 1))) 9 (.i32 (UInt32.ofNat idx + 1)),
            mkFilterHeap filtered [], hp⟩ := by
        have hsp : (fuel - 39) + 27 = ((fuel - 39) + (if useCurrent then 0 else 1)) +
            (if useCurrent then 27 else 26) := by cases useCurrent <;> simp <;> omega
        rw [hsp, hlocs87Wrap6]
        exact cSize_sum_step_87_bothPressed useCurBoxed useCurrent centroid dist cnt cid cpt cpos cppos ccons
          (UInt32.ofNat idx) locs87 (mkFilterHeap filtered []) hp ((fuel - 39) + (if useCurrent then 0 else 1))
      have hlocsNextEq : setLocal (setLocal (setLocal (setLocal locs87 14 (.i64 pos))
          5 (.f32 newDist)) 6 (.i32 (cnt + 1))) 9 (.i32 (UInt32.ofNat (idx + 1))) =
          cSizeSumLocs useCurBoxed useCurrent centroid newDist (cnt + 1) (idx + 1) filtered.length
            (setLocal locs87 14 (.i64 pos)) := by
        funext i; unfold cSizeSumLocs setLocal
        by_cases hi10 : i = 10
        · subst hi10; simp [locs87, locs, cSizeSumLocs, setLocal]
        · by_cases hi9 : i = 9
          · subst hi9; simp [hi10]
          · by_cases hi7 : i = 7
            · subst hi7; simp [hi10, hi9, locs87, locs, cSizeSumLocs, setLocal]
            · by_cases hi6 : i = 6
              · subst hi6; simp [hi10, hi9, hi7]
              · by_cases hi5 : i = 5
                · subst hi5; simp [hi10, hi9, hi7, hi6]
                · by_cases hi3 : i = 3
                  · subst hi3; simp [hi10, hi9, hi7, hi6, hi5, locs87, locs, cSizeSumLocs, setLocal]
                  · by_cases hi2 : i = 2
                    · subst hi2; simp [hi10, hi9, hi7, hi6, hi5, hi3, locs87, locs, cSizeSumLocs, setLocal]
                    · simp [hi10, hi9, hi7, hi6, hi5, hi3, hi2]
      have hfNext : 39 * rest.length + 12 ≤ (fuel - 39) + (if useCurrent then 0 else 1) := by
        cases useCurrent <;> simp at hfuel ⊢ <;> omega
      obtain ⟨endSt, hrun, hhp⟩ :=
        ih (idx + 1) newDist (cnt + 1) (setLocal locs87 14 (.i64 pos))
          ((fuel - 39) + (if useCurrent then 0 else 1)) hdrop' (by omega) hfNext
      refine ⟨endSt, ?_, hhp⟩
      rw [hpre87, h87, haddIdx, hlocsNextEq]
      exact hrun

private theorem cSize_step_0_to_9 (changes : List PointerChange) (excluded : List UInt32)
    (useCurBoxed useCurrent : Bool) (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState
      [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
       (2, mkBoolVal useCurBoxed useCurrent)] hp {}
    Jvm.runJvmResFast transformLeafHooks (f + 9) CustomTransformGestureDetectorKt_calculateCentroidSize_prog 0
      CustomTransformGestureDetectorKt_calculateCentroidSize_prog st0 =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_prog 9
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 9)
      ⟨9, [mkBoolVal useCurBoxed useCurrent, .ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)],
        st0.locals, {}, hp⟩ := rfl

private theorem cSize_step_10_to_15 (centroid : UInt64) (locs : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformLeafHooks (f + 5) CustomTransformGestureDetectorKt_calculateCentroidSize_prog 10
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 10)
      ⟨10, [.i64 centroid], locs, {}, hp⟩ =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_prog 15
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 15)
      ⟨15, [.bool (centroid == hp.ops.unspecified)], setLocal locs 3 (.i64 centroid), {}, hp⟩ := rfl

private theorem cSize_step_15_true (locs : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformLeafHooks (f + 3) CustomTransformGestureDetectorKt_calculateCentroidSize_prog 15
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 15)
      ⟨15, [.bool true], locs, {}, hp⟩ =
    some (.f32 (Float32.ofBits 0), ⟨17, [.f32 (Float32.ofBits 0)], locs, {}, hp⟩) := rfl

private theorem cSize_step_15_false_to_40 (changes : List PointerChange) (locs : Nat → GVal)
    (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal locs 0 (.ext (.pointerEvent changes))
    let locs40 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      locs' 5 (.f32 (Float32.ofBits 0))) 6 (.i32 0)) 7 (.ext (.changeList changes)))
      8 (.i32 0)) 9 (.ext (.changeList changes))) 10 (.heapRef 0)) 11 (.i32 0)) 12 (.heapRef 1)
    Jvm.runJvmResFast transformLeafHooks (f + 23) CustomTransformGestureDetectorKt_calculateCentroidSize_prog 15
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 15)
      ⟨15, [.bool false], locs', {}, hp⟩ =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_prog 40
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 40)
      ⟨40, [], locs40, mkFilterHeap [] changes, hp⟩ := rfl

private theorem cSize_step_62_to_75 (filtered : List PointerChange) (locs : Nat → GVal)
    (hp : GestureHeap) (f : Nat) :
    let locs62' := setLocal locs 10 (.heapRef 0)
    let locs75 := setLocal (setLocal (setLocal (setLocal locs62' 7 (.heapRef 0)) 8 (.i32 0)) 9 (.i32 0))
      10 (.i32 (UInt32.ofNat filtered.length))
    Jvm.runJvmResFast transformLeafHooks (f + 13) CustomTransformGestureDetectorKt_calculateCentroidSize_prog 62
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 62)
      ⟨62, [], locs62', mkFilterHeap filtered [], hp⟩ =
    Jvm.runJvmResFast transformLeafHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_prog 75
      (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 75)
      ⟨75, [], locs75, mkFilterHeap filtered [], hp⟩ := rfl

private theorem calculateCentroidSize_resFast_equiv (changes : List PointerChange) (excluded : List UInt32)
    (useCurBoxed useCurrent : Bool) (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
    ∃ endSt,
      Jvm.runJvmResFast transformLeafHooks (65 * changes.length + 90)
        CustomTransformGestureDetectorKt_calculateCentroidSize_prog 0
        CustomTransformGestureDetectorKt_calculateCentroidSize_prog
        (initGestureJvmState
          [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
           (2, mkBoolVal useCurBoxed useCurrent)] hp {}) =
      some (.f32 (calculateCentroidSize hp.ops excluded useCurrent changes), endSt) ∧ endSt.heap = hp := by
  let st0 := initGestureJvmState
    [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
     (2, mkBoolVal useCurBoxed useCurrent)] hp {}
  have hd9 : CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 9 =
      .invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)J" ::
      CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 10 := rfl
  have hst9 := stepInstr_call_centroid_gen 9 changes excluded useCurBoxed useCurrent [] st0.locals {} hp hlen
  let centroid := calculateCentroid hp.ops excluded useCurrent changes
  have h9 := tr_step_invokestatic transformLeafHooks (65 * changes.length + 80)
    CustomTransformGestureDetectorKt_calculateCentroidSize_prog 9
    "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid"
    "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)J"
    (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 10)
    [mkBoolVal useCurBoxed useCurrent, .ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)]
    st0.locals {} hp ⟨10, [.i64 centroid], st0.locals, {}, hp⟩ hst9 rfl
  let locs15 := setLocal st0.locals 3 (.i64 centroid)
  have hpre15 :
      Jvm.runJvmResFast transformLeafHooks (65 * changes.length + 90)
        CustomTransformGestureDetectorKt_calculateCentroidSize_prog 0
        CustomTransformGestureDetectorKt_calculateCentroidSize_prog st0 =
      Jvm.runJvmResFast transformLeafHooks (65 * changes.length + 75)
        CustomTransformGestureDetectorKt_calculateCentroidSize_prog 15
        (CustomTransformGestureDetectorKt_calculateCentroidSize_prog.drop 15)
        ⟨15, [.bool (centroid == hp.ops.unspecified)], locs15, {}, hp⟩ := by
    rw [show 65 * changes.length + 90 = (65 * changes.length + 81) + 9 by omega]
    rw [cSize_step_0_to_9 changes excluded useCurBoxed useCurrent hp (65 * changes.length + 81)]
    rw [hd9, show 65 * changes.length + 81 = (65 * changes.length + 80) + 1 by omega, h9]
    rw [show 65 * changes.length + 80 = (65 * changes.length + 75) + 5 by omega]
    exact cSize_step_10_to_15 centroid st0.locals hp (65 * changes.length + 75)
  unfold calculateCentroidSize
  dsimp only
  cases heq : (centroid == hp.ops.unspecified)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlocs15Wrap : locs15 = setLocal locs15 0 (.ext (.pointerEvent changes)) := by
      funext i; unfold setLocal
      by_cases hi : i = 0
      · subst hi; simp [locs15, st0, initGestureJvmState, Jvm.initJvmState, setLocal]
      · simp [hi]
    let locs40Raw := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      locs15 5 (.f32 (Float32.ofBits 0))) 6 (.i32 0)) 7 (.ext (.changeList changes)))
      8 (.i32 0)) 9 (.ext (.changeList changes))) 10 (.heapRef 0)) 11 (.i32 0)) 12 (.heapRef 1)
    have hlocs40Eq : locs40Raw = cSizeFilterLocs excluded useCurBoxed useCurrent centroid locs40Raw := by
      funext i; unfold cSizeFilterLocs setLocal
      by_cases hi12 : i = 12
      · subst hi12; rfl
      · by_cases hi10 : i = 10
        · subst hi10; simp [hi12, locs40Raw, setLocal]
        · by_cases hi6 : i = 6
          · subst hi6; simp [hi12, hi10, locs40Raw, setLocal]
          · by_cases hi5 : i = 5
            · subst hi5; simp [hi12, hi10, hi6, locs40Raw, setLocal]
            · by_cases hi3 : i = 3
              · subst hi3; simp [hi12, hi10, hi6, hi5, locs40Raw, locs15, setLocal]
              · by_cases hi2 : i = 2
                · subst hi2; simp [hi12, hi10, hi6, hi5, hi3, locs40Raw, locs15, st0, initGestureJvmState, Jvm.initJvmState, setLocal]
                · by_cases hi1 : i = 1
                  · subst hi1; simp [hi12, hi10, hi6, hi5, hi3, hi2, locs40Raw, locs15, st0, initGestureJvmState, Jvm.initJvmState, setLocal]
                  · simp [hi12, hi10, hi6, hi5, hi3, hi2, hi1]
    obtain ⟨locs62, f62, hf62, h2, h3, h5, h6, h10, hrunF⟩ :=
      cSize_filter_loop excluded useCurBoxed useCurrent centroid hp changes [] locs40Raw
        (65 * changes.length + 52) (by omega)
    let filtered := filterPointerChanges excluded changes
    have hflen : filtered.length ≤ changes.length := List.length_filter_le _ _
    have hf62_ge : 39 * filtered.length + 12 + 13 ≤ f62 := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hf62_ge
    have h62Wrap : locs62 = setLocal locs62 10 (.heapRef 0) := by
      funext i; unfold setLocal
      by_cases hi10 : i = 10
      · subst hi10; exact h10
      · simp [hi10]
    let locs75 := setLocal (setLocal (setLocal (setLocal locs62 7 (.heapRef 0)) 8 (.i32 0)) 9 (.i32 0))
      10 (.i32 (UInt32.ofNat filtered.length))
    have h75Eq : locs75 =
        cSizeSumLocs useCurBoxed useCurrent centroid (Float32.ofBits 0) 0 0 filtered.length locs75 := by
      funext i; unfold cSizeSumLocs setLocal
      by_cases hi10 : i = 10
      · subst hi10; rfl
      · by_cases hi9 : i = 9
        · subst hi9; simp [hi10, locs75, setLocal]
        · by_cases hi7 : i = 7
          · subst hi7; simp [hi10, hi9, locs75, setLocal]
          · by_cases hi6 : i = 6
            · subst hi6; simp [hi10, hi9, hi7, locs75, setLocal, h6]
            · by_cases hi5 : i = 5
              · subst hi5; simp [hi10, hi9, hi7, hi6, locs75, setLocal, h5]
              · by_cases hi3 : i = 3
                · subst hi3; simp [hi10, hi9, hi7, hi6, hi5, locs75, setLocal, h3]
                · by_cases hi2 : i = 2
                  · subst hi2; simp [hi10, hi9, hi7, hi6, hi5, hi3, locs75, setLocal, h2]
                  · simp [hi10, hi9, hi7, hi6, hi5, hi3, hi2]
    obtain ⟨endSt, hsum, hhp⟩ :=
      cSize_sum_loop filtered useCurBoxed useCurrent centroid hp (by omega) filtered 0 (Float32.ofBits 0) 0
        locs75 (m + (39 * filtered.length + 12)) (by simp) (by omega) (by omega)
    refine ⟨endSt, ?_, hhp⟩
    rw [hpre15, heq, hlocs15Wrap, show 65 * changes.length + 75 = (65 * changes.length + 52) + 23 by omega]
    rw [cSize_step_15_false_to_40 changes locs15 hp (65 * changes.length + 52)]
    rw [← hlocs15Wrap]
    change Jvm.runJvmResFast transformLeafHooks (65 * changes.length + 52) _ 40 _
      ⟨40, [], locs40Raw, mkFilterHeap [] changes, hp⟩ = _
    rw [hlocs40Eq, hrunF]
    simp only [List.nil_append]
    rw [h62Wrap, show m + (39 * filtered.length + 12 + 13) = (m + (39 * filtered.length + 12)) + 13 by omega]
    rw [cSize_step_62_to_75 filtered locs62 hp (m + (39 * filtered.length + 12))]
    rw [← h62Wrap]
    change Jvm.runJvmResFast transformLeafHooks (m + (39 * filtered.length + 12)) _ 75 _
      ⟨75, [], locs75, mkFilterHeap filtered [], hp⟩ = _
    rw [h75Eq]
    exact hsum
  · simp only [↓reduceIte]
    refine ⟨⟨17, [.f32 (Float32.ofBits 0)], locs15, {}, hp⟩, ?_, rfl⟩
    rw [hpre15, heq, show 65 * changes.length + 75 = (65 * changes.length + 72) + 3 by omega]
    exact cSize_step_15_true locs15 hp (65 * changes.length + 72)

theorem customTransform_calculateCentroidSize_equiv (changes : List PointerChange) (excluded : List UInt32)
    (useCurrent : Bool) (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
    Jvm.runJvm transformLeafHooks (65 * changes.length + 90)
      CustomTransformGestureDetectorKt_calculateCentroidSize_prog
      (initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)), (2, .bool useCurrent)]
        hp {}) =
      some (.f32 (calculateCentroidSize hp.ops excluded useCurrent changes)) := by
  obtain ⟨endSt, hrun, _⟩ := calculateCentroidSize_resFast_equiv changes excluded true useCurrent hp hlen
  exact runJvm_of_resFast_exists transformLeafHooks trLeaf_hiteZ trLeaf_hiteNZ _ _ _ _ rfl ⟨endSt, hrun⟩

private theorem trMid_step_centroidSize_raw (pc : Nat) (ev excl useCur : GVal) (stk : List GVal)
    (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.stepInstr transformMidHooks
      (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroidSize"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)F")
      ⟨pc, useCur :: excl :: ev :: stk, locs, jh, hp⟩ =
    match Jvm.runJvmResFast transformLeafHooks (65 * eventChangesLen ev + 90)
        CustomTransformGestureDetectorKt_calculateCentroidSize_prog 0
        CustomTransformGestureDetectorKt_calculateCentroidSize_prog
        (initGestureJvmState [(0, ev), (1, excl), (2, useCur)] hp {}) with
    | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: stk, locs, jh, eSt.heap⟩)
    | none => .inr none := rfl

private theorem stepInstr_call_centroidSize_gen (pc : Nat) (changes : List PointerChange)
    (excluded : List UInt32) (useCurBoxed useCurrent : Bool) (stk : List GVal)
    (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap)
    (hlen : changes.length < 2 ^ 31) :
    Jvm.stepInstr transformMidHooks
      (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroidSize"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)F")
      ⟨pc, mkBoolVal useCurBoxed useCurrent :: .ext (.pointerTypeSet excluded) :: .ext (.pointerEvent changes) :: stk,
        locs, jh, hp⟩ =
    .inl (some ⟨pc + 1, .f32 (calculateCentroidSize hp.ops excluded useCurrent changes) :: stk, locs, jh, hp⟩) := by
  obtain ⟨endSt, hrun, hhp⟩ := calculateCentroidSize_resFast_equiv changes excluded useCurBoxed useCurrent hp hlen
  rw [trMid_step_centroidSize_raw]
  dsimp only [eventChangesLen]
  rw [hrun]; dsimp only; rw [hhp]

private theorem cSize_def_step_0_to_15_0 (changes : List PointerChange) (excluded : List UInt32)
    (useCurrent : Bool) (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState
      [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
       (2, .bool useCurrent), (3, .i32 0), (4, .null)] hp {}
    Jvm.runJvmResFast transformMidHooks (f + 11) CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog 0
      CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog st0 =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog 15
      (CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog.drop 15)
      ⟨15, [.bool useCurrent, .ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)],
        st0.locals, {}, hp⟩ := rfl

private theorem cSize_def_step_0_to_15_2 (changes : List PointerChange) (excluded : List UInt32)
    (useCurrent : Bool) (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState
      [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
       (2, .bool useCurrent), (3, .i32 2), (4, .null)] hp {}
    Jvm.runJvmResFast transformMidHooks (f + 13) CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog 0
      CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog st0 =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog 15
      (CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog.drop 15)
      ⟨15, [.i32 1, .ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)],
        setLocal st0.locals 2 (.i32 1), {}, hp⟩ := rfl

private theorem cSize_def_step_0_to_15_1 (changes : List PointerChange) (excluded : List UInt32)
    (useCurrent : Bool) (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState
      [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
       (2, .bool useCurrent), (3, .i32 1), (4, .null)] hp {}
    Jvm.runJvmResFast transformMidHooks (f + 13) CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog 0
      CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog st0 =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog 15
      (CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog.drop 15)
      ⟨15, [.bool useCurrent, .ext (.pointerTypeSet []), .ext (.pointerEvent changes)],
        setLocal st0.locals 1 (.ext (.pointerTypeSet [])), {}, hp⟩ := rfl

private theorem cSize_def_step_0_to_15_3 (changes : List PointerChange) (excluded : List UInt32)
    (useCurrent : Bool) (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState
      [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
       (2, .bool useCurrent), (3, .i32 3), (4, .null)] hp {}
    Jvm.runJvmResFast transformMidHooks (f + 15) CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog 0
      CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog st0 =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog 15
      (CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog.drop 15)
      ⟨15, [.i32 1, .ext (.pointerTypeSet []), .ext (.pointerEvent changes)],
        setLocal (setLocal st0.locals 1 (.ext (.pointerTypeSet []))) 2 (.i32 1), {}, hp⟩ := rfl

theorem customTransform_calculateCentroidSize_default_equiv (changes : List PointerChange) (excluded : List UInt32)
    (useCurrent useDefaultExcl useDefaultCur : Bool) (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
    let mask : UInt32 := (if useDefaultExcl then 1 else 0) ||| (if useDefaultCur then 2 else 0)
    let effExcl := if useDefaultExcl then [] else excluded
    let effCur := if useDefaultCur then true else useCurrent
    Jvm.runJvm transformMidHooks 30 CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog
      (initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
         (2, .bool useCurrent), (3, .i32 mask), (4, .null)] hp {}) =
      some (.f32 (calculateCentroidSize hp.ops effExcl effCur changes)) := by
  have hd15 : CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog.drop 15 =
      .invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroidSize"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)F" ::
      CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog.drop 16 := rfl
  have hd16 : CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog.drop 16 =
      .freturn :: CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog.drop 17 := rfl
  have hfast : ∃ endSt,
      Jvm.runJvmResFast transformMidHooks 30 CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog 0
        CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog
        (initGestureJvmState
          [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
           (2, .bool useCurrent),
           (3, .i32 ((if useDefaultExcl then 1 else 0) ||| (if useDefaultCur then 2 else 0))),
           (4, .null)] hp {}) =
      some (.f32 (calculateCentroidSize hp.ops (if useDefaultExcl then [] else excluded)
        (if useDefaultCur then true else useCurrent) changes), endSt) := by
    cases useDefaultExcl <;> cases useDefaultCur
    · let st0 := initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
         (2, .bool useCurrent), (3, .i32 0), (4, .null)] hp {}
      have hst := stepInstr_call_centroidSize_gen 15 changes excluded true useCurrent [] st0.locals {} hp hlen
      simp only [mkBoolVal, ↓reduceIte] at hst
      refine ⟨⟨16, [.f32 (calculateCentroidSize hp.ops excluded useCurrent changes)], st0.locals, {}, hp⟩, ?_⟩
      change Jvm.runJvmResFast transformMidHooks (19 + 11) _ 0 _ st0 = _
      rw [cSize_def_step_0_to_15_0 changes excluded useCurrent hp 19, hd15]
      rw [tr_step_invokestatic transformMidHooks 18 CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog 15
        _ _ _ _ _ _ _ _ _ hst rfl, hd16]
      exact step_freturn_resFast transformMidHooks 17 _ 16 _ _ [] st0.locals {} hp
    · let st0 := initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
         (2, .bool useCurrent), (3, .i32 2), (4, .null)] hp {}
      let locs15 := setLocal st0.locals 2 (.i32 1)
      have hst := stepInstr_call_centroidSize_gen 15 changes excluded false true [] locs15 {} hp hlen
      simp only [mkBoolVal, Bool.false_eq_true, ↓reduceIte] at hst
      refine ⟨⟨16, [.f32 (calculateCentroidSize hp.ops excluded true changes)], locs15, {}, hp⟩, ?_⟩
      change Jvm.runJvmResFast transformMidHooks (17 + 13) _ 0 _ st0 = _
      rw [cSize_def_step_0_to_15_2 changes excluded useCurrent hp 17, hd15]
      rw [tr_step_invokestatic transformMidHooks 16 CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog 15
        _ _ _ _ _ _ _ _ _ hst rfl, hd16]
      exact step_freturn_resFast transformMidHooks 15 _ 16 _ _ [] locs15 {} hp
    · let st0 := initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
         (2, .bool useCurrent), (3, .i32 1), (4, .null)] hp {}
      let locs15 := setLocal st0.locals 1 (.ext (.pointerTypeSet []))
      have hst := stepInstr_call_centroidSize_gen 15 changes [] true useCurrent [] locs15 {} hp hlen
      simp only [mkBoolVal, ↓reduceIte] at hst
      refine ⟨⟨16, [.f32 (calculateCentroidSize hp.ops [] useCurrent changes)], locs15, {}, hp⟩, ?_⟩
      change Jvm.runJvmResFast transformMidHooks (17 + 13) _ 0 _ st0 = _
      rw [cSize_def_step_0_to_15_1 changes excluded useCurrent hp 17, hd15]
      rw [tr_step_invokestatic transformMidHooks 16 CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog 15
        _ _ _ _ _ _ _ _ _ hst rfl, hd16]
      exact step_freturn_resFast transformMidHooks 15 _ 16 _ _ [] locs15 {} hp
    · let st0 := initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
         (2, .bool useCurrent), (3, .i32 3), (4, .null)] hp {}
      let locs15 := setLocal (setLocal st0.locals 1 (.ext (.pointerTypeSet []))) 2 (.i32 1)
      have hst := stepInstr_call_centroidSize_gen 15 changes [] false true [] locs15 {} hp hlen
      simp only [mkBoolVal, Bool.false_eq_true, ↓reduceIte] at hst
      refine ⟨⟨16, [.f32 (calculateCentroidSize hp.ops [] true changes)], locs15, {}, hp⟩, ?_⟩
      change Jvm.runJvmResFast transformMidHooks (15 + 15) _ 0 _ st0 = _
      rw [cSize_def_step_0_to_15_3 changes excluded useCurrent hp 15, hd15]
      rw [tr_step_invokestatic transformMidHooks 14 CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog 15
        _ _ _ _ _ _ _ _ _ hst rfl, hd16]
      exact step_freturn_resFast transformMidHooks 13 _ 16 _ _ [] locs15 {} hp
  exact runJvm_of_resFast_exists transformMidHooks trMid_hiteZ trMid_hiteNZ _ _ _ _ rfl hfast

/-! ### `calculateZoom` & `$default` (2 methods, universal) -/

private theorem zoom_step_0_to_9 (changes : List PointerChange) (excluded : List UInt32)
    (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded))] hp {}
    Jvm.runJvmResFast transformMidHooks (f + 9) CustomTransformGestureDetectorKt_calculateZoom_prog 0
      CustomTransformGestureDetectorKt_calculateZoom_prog st0 =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateZoom_prog 9
      (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 9)
      ⟨9, [.i32 1, .ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)], st0.locals, {}, hp⟩ := rfl

private theorem zoom_step_10_to_14 (changes : List PointerChange) (excluded : List UInt32)
    (curS : Float32) (locs : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal (setLocal locs 0 (.ext (.pointerEvent changes))) 1 (.ext (.pointerTypeSet excluded))
    Jvm.runJvmResFast transformMidHooks (f + 4) CustomTransformGestureDetectorKt_calculateZoom_prog 10
      (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 10)
      ⟨10, [.f32 curS], locs', {}, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateZoom_prog 14
      (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 14)
      ⟨14, [.i32 0, .ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)],
        setLocal locs' 2 (.f32 curS), {}, hp⟩ := rfl

private theorem zoom_step_15_to_19 (curS prevS : Float32) (locs : Nat → GVal)
    (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal locs 2 (.f32 curS)
    let cmpCur : UInt32 := if curS < Float32.ofBits 0 then 4294967295 else if curS == Float32.ofBits 0 then 0 else 1
    Jvm.runJvmResFast transformMidHooks (f + 4) CustomTransformGestureDetectorKt_calculateZoom_prog 15
      (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 15)
      ⟨15, [.f32 prevS], locs', {}, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateZoom_prog 19
      (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 19)
      ⟨19, [.i32 cmpCur], setLocal locs' 3 (.f32 prevS), {}, hp⟩ := rfl

private theorem step_ifeq_zoom (fuel : Nat) (prog : List JvmInstr) (pc target : Nat) (tail : List JvmInstr)
    (v : UInt32) (stk : List GVal) (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.runJvmResFast transformMidHooks (fuel + 1) prog pc (.ifeq target :: tail) ⟨pc, .i32 v :: stk, locs, jh, hp⟩ =
      if v == 0 then Jvm.runJvmResFast transformMidHooks fuel prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else Jvm.runJvmResFast transformMidHooks fuel prog (pc + 1) tail ⟨pc + 1, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  simp only [Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
  rfl

private theorem zoom_step_25_to_end (locs : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformMidHooks (f + 5) CustomTransformGestureDetectorKt_calculateZoom_prog 25
      (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 25)
      ⟨25, [], locs, {}, hp⟩ =
    some (.f32 (Float32.ofBits 1065353216), ⟨26, [.f32 (Float32.ofBits 1065353216)], locs, {}, hp⟩) := rfl

private theorem zoom_step_20_to_23 (prevS : Float32) (locs : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal locs 3 (.f32 prevS)
    let cmpPrev : UInt32 := if prevS < Float32.ofBits 0 then 4294967295 else if prevS == Float32.ofBits 0 then 0 else 1
    Jvm.runJvmResFast transformMidHooks (f + 3) CustomTransformGestureDetectorKt_calculateZoom_prog 20
      (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 20)
      ⟨20, [], locs', {}, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateZoom_prog 23
      (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 23)
      ⟨23, [.i32 cmpPrev], locs', {}, hp⟩ := rfl

private theorem zoom_step_24_to_end (locs : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformMidHooks (f + 5) CustomTransformGestureDetectorKt_calculateZoom_prog 24
      (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 24)
      ⟨24, [], locs, {}, hp⟩ =
    some (.f32 (Float32.ofBits 1065353216), ⟨26, [.f32 (Float32.ofBits 1065353216)], locs, {}, hp⟩) := rfl

private theorem zoom_step_27_to_end (curS prevS : Float32) (locs : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal (setLocal locs 2 (.f32 curS)) 3 (.f32 prevS)
    Jvm.runJvmResFast transformMidHooks (f + 6) CustomTransformGestureDetectorKt_calculateZoom_prog 27
      (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 27)
      ⟨27, [], locs', {}, hp⟩ =
    some (.f32 (curS / prevS), ⟨30, [.f32 (curS / prevS)], locs', {}, hp⟩) := rfl

private theorem calculateZoom_resFast_equiv (changes : List PointerChange) (excluded : List UInt32)
    (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
    ∃ endSt,
      Jvm.runJvmResFast transformMidHooks 60 CustomTransformGestureDetectorKt_calculateZoom_prog 0
        CustomTransformGestureDetectorKt_calculateZoom_prog
        (initGestureJvmState [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded))] hp {}) =
      some (.f32 (calculateZoom hp.ops excluded changes), endSt) ∧ endSt.heap = hp := by
  let st0 := initGestureJvmState [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded))] hp {}
  have hd9 : CustomTransformGestureDetectorKt_calculateZoom_prog.drop 9 =
      .invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroidSize"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)F" ::
      CustomTransformGestureDetectorKt_calculateZoom_prog.drop 10 := rfl
  have hst9 := stepInstr_call_centroidSize_gen 9 changes excluded false true [] st0.locals {} hp hlen
  let curS := calculateCentroidSize hp.ops excluded true changes
  have h9 := tr_step_invokestatic transformMidHooks 50 CustomTransformGestureDetectorKt_calculateZoom_prog 9
    _ _ _ (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 10)
    [.i32 1, .ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)]
    st0.locals {} hp ⟨10, [.f32 curS], st0.locals, {}, hp⟩ hst9 rfl
  have hst0Wrap : st0.locals =
      setLocal (setLocal st0.locals 0 (.ext (.pointerEvent changes))) 1 (.ext (.pointerTypeSet excluded)) := by
    funext i; unfold setLocal
    by_cases hi1 : i = 1
    · subst hi1; simp [st0, initGestureJvmState, Jvm.initJvmState, setLocal]
    · by_cases hi0 : i = 0
      · subst hi0; simp [hi1, st0, initGestureJvmState, Jvm.initJvmState, setLocal]
      · simp [hi1, hi0]
  let locs14 := setLocal st0.locals 2 (.f32 curS)
  have hd14 : CustomTransformGestureDetectorKt_calculateZoom_prog.drop 14 =
      .invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroidSize"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;Z)F" ::
      CustomTransformGestureDetectorKt_calculateZoom_prog.drop 15 := rfl
  have hst14 := stepInstr_call_centroidSize_gen 14 changes excluded false false [] locs14 {} hp hlen
  let prevS := calculateCentroidSize hp.ops excluded false changes
  have h14 := tr_step_invokestatic transformMidHooks 45 CustomTransformGestureDetectorKt_calculateZoom_prog 14
    _ _ _ (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 15)
    [.i32 0, .ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)]
    locs14 {} hp ⟨15, [.f32 prevS], locs14, {}, hp⟩ hst14 rfl
  let locs19 := setLocal locs14 3 (.f32 prevS)
  let cmpCur : UInt32 := if curS < Float32.ofBits 0 then 4294967295 else if curS == Float32.ofBits 0 then 0 else 1
  have hpre19 :
      Jvm.runJvmResFast transformMidHooks 60 CustomTransformGestureDetectorKt_calculateZoom_prog 0
        CustomTransformGestureDetectorKt_calculateZoom_prog st0 =
      Jvm.runJvmResFast transformMidHooks 41 CustomTransformGestureDetectorKt_calculateZoom_prog 19
        (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 19)
        ⟨19, [.i32 cmpCur], locs19, {}, hp⟩ := by
    rw [show (60 : Nat) = 51 + 9 by omega, zoom_step_0_to_9 changes excluded hp 51, hd9, h9]
    rw [hst0Wrap, show (50 : Nat) = 46 + 4 by omega, zoom_step_10_to_14 changes excluded curS st0.locals hp 46]
    rw [← hst0Wrap, hd14, h14]
    rw [show (45 : Nat) = 41 + 4 by omega]
    exact zoom_step_15_to_19 curS prevS st0.locals hp 41
  have hd19 : CustomTransformGestureDetectorKt_calculateZoom_prog.drop 19 =
      .ifeq 25 :: CustomTransformGestureDetectorKt_calculateZoom_prog.drop 20 := rfl
  have hcmpC := fcmpg_eq_zero_iff curS
  unfold calculateZoom; dsimp only
  cases hc0 : (curS == Float32.ofBits 0)
  · simp only [Bool.false_or]
    have hcc : (cmpCur == 0) = false := by rw [hcmpC, hc0]
    have h19 := step_ifeq_zoom 40 CustomTransformGestureDetectorKt_calculateZoom_prog 19 25
      (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 20) cmpCur [] locs19 {} hp
    rw [hcc] at h19
    simp only [Bool.false_eq_true, ↓reduceIte] at h19
    let cmpPrev : UInt32 := if prevS < Float32.ofBits 0 then 4294967295 else if prevS == Float32.ofBits 0 then 0 else 1
    have hd23 : CustomTransformGestureDetectorKt_calculateZoom_prog.drop 23 =
        .ifne 27 :: CustomTransformGestureDetectorKt_calculateZoom_prog.drop 24 := rfl
    have hcmpP := fcmpg_eq_zero_iff prevS
    cases hp0 : (prevS == Float32.ofBits 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcp : (cmpPrev == 0) = false := by rw [hcmpP, hp0]
      have h23 := step_ifne_resFast transformMidHooks rfl 36 CustomTransformGestureDetectorKt_calculateZoom_prog 23 27
        (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 24) cmpPrev [] locs19 {} hp
      rw [hcp] at h23
      simp only [Bool.false_eq_true, ↓reduceIte] at h23
      refine ⟨⟨30, [.f32 (curS / prevS)], locs19, {}, hp⟩, ?_, rfl⟩
      rw [hpre19, hd19, h19, show (40 : Nat) = 37 + 3 by omega, zoom_step_20_to_23 prevS locs14 hp 37, hd23, h23]
      rw [show (36 : Nat) = 30 + 6 by omega]
      exact zoom_step_27_to_end curS prevS st0.locals hp 30
    · simp only [↓reduceIte]
      have hcp : (cmpPrev == 0) = true := by rw [hcmpP, hp0]
      have h23 := step_ifne_resFast transformMidHooks rfl 36 CustomTransformGestureDetectorKt_calculateZoom_prog 23 27
        (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 24) cmpPrev [] locs19 {} hp
      rw [hcp] at h23
      simp only [↓reduceIte] at h23
      refine ⟨⟨26, [.f32 (Float32.ofBits 1065353216)], locs19, {}, hp⟩, ?_, rfl⟩
      rw [hpre19, hd19, h19, show (40 : Nat) = 37 + 3 by omega, zoom_step_20_to_23 prevS locs14 hp 37, hd23, h23]
      rw [show (36 : Nat) = 31 + 5 by omega]
      exact zoom_step_24_to_end locs19 hp 31
  · simp only [Bool.true_or, ↓reduceIte]
    have hcc : (cmpCur == 0) = true := by rw [hcmpC, hc0]
    have h19 := step_ifeq_zoom 40 CustomTransformGestureDetectorKt_calculateZoom_prog 19 25
      (CustomTransformGestureDetectorKt_calculateZoom_prog.drop 20) cmpCur [] locs19 {} hp
    rw [hcc] at h19
    simp only [↓reduceIte] at h19
    refine ⟨⟨26, [.f32 (Float32.ofBits 1065353216)], locs19, {}, hp⟩, ?_, rfl⟩
    rw [hpre19, hd19, h19, show (40 : Nat) = 35 + 5 by omega]
    exact zoom_step_25_to_end locs19 hp 35

theorem customTransform_calculateZoom_equiv (changes : List PointerChange) (excluded : List UInt32)
    (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
    Jvm.runJvm transformMidHooks 60 CustomTransformGestureDetectorKt_calculateZoom_prog
      (initGestureJvmState [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded))] hp {}) =
      some (.f32 (calculateZoom hp.ops excluded changes)) := by
  obtain ⟨endSt, hrun, _⟩ := calculateZoom_resFast_equiv changes excluded hp hlen
  exact runJvm_of_resFast_exists transformMidHooks trMid_hiteZ trMid_hiteNZ _ _ _ _ rfl ⟨endSt, hrun⟩

private theorem tr_step_zoom_raw (pc : Nat) (ev excl : GVal) (stk : List GVal)
    (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.stepInstr transformHooks
      (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateZoom"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)F")
      ⟨pc, excl :: ev :: stk, locs, jh, hp⟩ =
    match Jvm.runJvmResFast transformMidHooks 60 CustomTransformGestureDetectorKt_calculateZoom_prog 0
        CustomTransformGestureDetectorKt_calculateZoom_prog
        (initGestureJvmState [(0, ev), (1, excl)] hp {}) with
    | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: stk, locs, jh, eSt.heap⟩)
    | none => .inr none := rfl

private theorem zoom_def_step_0_to_8_0 (changes : List PointerChange) (excluded : List UInt32)
    (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState
      [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)), (2, .i32 0), (3, .null)] hp {}
    Jvm.runJvmResFast transformHooks (f + 6) CustomTransformGestureDetectorKt_calculateZoom_default_prog 0
      CustomTransformGestureDetectorKt_calculateZoom_default_prog st0 =
    Jvm.runJvmResFast transformHooks f CustomTransformGestureDetectorKt_calculateZoom_default_prog 8
      (CustomTransformGestureDetectorKt_calculateZoom_default_prog.drop 8)
      ⟨8, [.ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)], st0.locals, {}, hp⟩ := rfl

private theorem zoom_def_step_0_to_8_1 (changes : List PointerChange) (excluded : List UInt32)
    (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState
      [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)), (2, .i32 1), (3, .null)] hp {}
    Jvm.runJvmResFast transformHooks (f + 8) CustomTransformGestureDetectorKt_calculateZoom_default_prog 0
      CustomTransformGestureDetectorKt_calculateZoom_default_prog st0 =
    Jvm.runJvmResFast transformHooks f CustomTransformGestureDetectorKt_calculateZoom_default_prog 8
      (CustomTransformGestureDetectorKt_calculateZoom_default_prog.drop 8)
      ⟨8, [.ext (.pointerTypeSet []), .ext (.pointerEvent changes)],
        setLocal st0.locals 1 (.ext (.pointerTypeSet [])), {}, hp⟩ := rfl

theorem customTransform_calculateZoom_default_equiv (changes : List PointerChange) (excluded : List UInt32)
    (useDefault : Bool) (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
    let mask : UInt32 := if useDefault then 1 else 0
    let effExcl := if useDefault then [] else excluded
    Jvm.runJvm transformHooks 20 CustomTransformGestureDetectorKt_calculateZoom_default_prog
      (initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
         (2, .i32 mask), (3, .null)] hp {}) =
      some (.f32 (calculateZoom hp.ops effExcl changes)) := by
  have hd8 : CustomTransformGestureDetectorKt_calculateZoom_default_prog.drop 8 =
      .invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateZoom"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)F" ::
      CustomTransformGestureDetectorKt_calculateZoom_default_prog.drop 9 := rfl
  have hd9 : CustomTransformGestureDetectorKt_calculateZoom_default_prog.drop 9 =
      .freturn :: CustomTransformGestureDetectorKt_calculateZoom_default_prog.drop 10 := rfl
  have hfast : ∃ endSt,
      Jvm.runJvmResFast transformHooks 20 CustomTransformGestureDetectorKt_calculateZoom_default_prog 0
        CustomTransformGestureDetectorKt_calculateZoom_default_prog
        (initGestureJvmState
          [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
           (2, .i32 (if useDefault then 1 else 0)), (3, .null)] hp {}) =
      some (.f32 (calculateZoom hp.ops (if useDefault then [] else excluded) changes), endSt) := by
    cases useDefault
    · obtain ⟨endSt, hrun, _⟩ := calculateZoom_resFast_equiv changes excluded hp hlen
      let st0 := initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)), (2, .i32 0), (3, .null)] hp {}
      have hst : Jvm.stepInstr transformHooks
          (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateZoom"
            "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)F")
          ⟨8, [.ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)], st0.locals, {}, hp⟩ =
        .inl (some ⟨9, [.f32 (calculateZoom hp.ops excluded changes)], st0.locals, {}, endSt.heap⟩) := by
        rw [tr_step_zoom_raw, hrun]
      refine ⟨⟨9, [.f32 (calculateZoom hp.ops excluded changes)], st0.locals, {}, endSt.heap⟩, ?_⟩
      change Jvm.runJvmResFast transformHooks (14 + 6) _ 0 _ st0 = _
      rw [zoom_def_step_0_to_8_0 changes excluded hp 14, hd8]
      rw [tr_step_invokestatic transformHooks 13 CustomTransformGestureDetectorKt_calculateZoom_default_prog 8
        _ _ _ _ _ _ _ _ _ hst rfl, hd9]
      exact step_freturn_resFast transformHooks 12 _ 9 _ _ [] st0.locals {} endSt.heap
    · obtain ⟨endSt, hrun, _⟩ := calculateZoom_resFast_equiv changes [] hp hlen
      let st0 := initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)), (2, .i32 1), (3, .null)] hp {}
      let locs8 := setLocal st0.locals 1 (.ext (.pointerTypeSet []))
      have hst : Jvm.stepInstr transformHooks
          (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateZoom"
            "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)F")
          ⟨8, [.ext (.pointerTypeSet []), .ext (.pointerEvent changes)], locs8, {}, hp⟩ =
        .inl (some ⟨9, [.f32 (calculateZoom hp.ops [] changes)], locs8, {}, endSt.heap⟩) := by
        rw [tr_step_zoom_raw, hrun]
      refine ⟨⟨9, [.f32 (calculateZoom hp.ops [] changes)], locs8, {}, endSt.heap⟩, ?_⟩
      change Jvm.runJvmResFast transformHooks (12 + 8) _ 0 _ st0 = _
      rw [zoom_def_step_0_to_8_1 changes excluded hp 12, hd8]
      rw [tr_step_invokestatic transformHooks 11 CustomTransformGestureDetectorKt_calculateZoom_default_prog 8
        _ _ _ _ _ _ _ _ _ hst rfl, hd9]
      exact step_freturn_resFast transformHooks 10 _ 9 _ _ [] locs8 {} endSt.heap
  exact runJvm_of_resFast_exists transformHooks tr_hiteZ tr_hiteNZ _ _ _ _ rfl hfast

end UiCommon.KotlinJvmVerification

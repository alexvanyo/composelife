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

/-! ### `calculateRotation` & `$default` (2 methods, full 3-loop induction) -/

private theorem ui32_sle_2_eq_not_slt (c : UInt32) :
    (2 : UInt32).toBitVec.sle c.toBitVec = !(c.toBitVec.slt 2#32) := by
  rw [BitVec.sle_eq_decide, BitVec.slt_eq_decide]
  change decide (2 ≤ c.toBitVec.toInt) = !decide (c.toBitVec.toInt < 2)
  by_cases h : c.toBitVec.toInt < 2 <;> simp [h] <;> omega

private theorem fcmpl_ifle (va vb : Float32) :
    (if vb < va then (1 : UInt32) else if va == vb then 0 else 4294967295).toBitVec.sle 0#32 = !(vb < va) := by
  by_cases hlt : vb < va
  · simp only [hlt, ↓reduceIte]; decide
  · simp only [hlt, ↓reduceIte]; cases (va == vb) <;> decide

private theorem fcmpg_ifge (va vb : Float32) :
    (0#32).sle (if va < vb then (4294967295 : UInt32) else if va == vb then 0 else 1).toBitVec = !(va < vb) := by
  by_cases hlt : va < vb
  · simp only [hlt, ↓reduceIte]; decide
  · simp only [hlt, ↓reduceIte]; cases (va == vb) <;> decide

private theorem trMid_step_angle_raw (pc : Nat) (o : UInt64) (stk : List GVal)
    (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.stepInstr transformMidHooks
      (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "angle-k-4lQ0M" "(J)F")
      ⟨pc, .i64 o :: stk, locs, jh, hp⟩ =
    match Jvm.runJvmResFast gestureBaseHooks 140 CustomTransformGestureDetectorKt_angle_prog 0
        CustomTransformGestureDetectorKt_angle_prog (initGestureJvmState [(0, .i64 o)] hp {}) with
    | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: stk, locs, jh, eSt.heap⟩)
    | none => .inr none := rfl

private theorem stepInstr_call_angle (pc : Nat) (o : UInt64) (stk : List GVal)
    (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.stepInstr transformMidHooks
      (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "angle-k-4lQ0M" "(J)F")
      ⟨pc, .i64 o :: stk, locs, jh, hp⟩ =
    .inl (some ⟨pc + 1, .f32 (offsetAngle hp.atan2Fn o) :: stk, locs, jh, hp⟩) := by
  obtain ⟨endSt, hrun, hhp⟩ := angle_resFast_equiv o hp
  rw [trMid_step_angle_raw, hrun]; dsimp only; rw [hhp]

private theorem trMid_step_centroidDefault_raw (pc : Nat) (ev excl useCur mask obj : GVal) (stk : List GVal)
    (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.stepInstr transformMidHooks
      (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid$default"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;ZILjava/lang/Object;)J")
      ⟨pc, obj :: mask :: useCur :: excl :: ev :: stk, locs, jh, hp⟩ =
    match Jvm.runJvmResFast transformLeafHooks 30 CustomTransformGestureDetectorKt_calculateCentroid_default_prog 0
        CustomTransformGestureDetectorKt_calculateCentroid_default_prog
        (initGestureJvmState [(0, ev), (1, excl), (2, useCur), (3, mask), (4, obj)] hp {}) with
    | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: stk, locs, jh, eSt.heap⟩)
    | none => .inr none := rfl

private theorem stepInstr_call_centroid_default_empty (pc : Nat) (changes : List PointerChange)
    (useCurrent : Bool) (stk : List GVal) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
    Jvm.stepInstr transformMidHooks
      (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid$default"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;ZILjava/lang/Object;)J")
      ⟨pc, .null :: .i32 1 :: .i32 (if useCurrent then 1 else 0) :: .null :: .ext (.pointerEvent changes) :: stk,
        locs, jh, hp⟩ =
    .inl (some ⟨pc + 1, .i64 (calculateCentroid hp.ops [] useCurrent changes) :: stk, locs, jh, hp⟩) := by
  obtain ⟨endSt, hrun, hhp⟩ :=
    calculateCentroid_default_resFast_equiv changes [] .null false useCurrent true false hp hlen (by intro h; cases h)
  have hrun' : Jvm.runJvmResFast transformLeafHooks 30 CustomTransformGestureDetectorKt_calculateCentroid_default_prog 0
      CustomTransformGestureDetectorKt_calculateCentroid_default_prog
      (initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .null), (2, .i32 (if useCurrent then 1 else 0)),
         (3, .i32 1), (4, .null)] hp {}) =
      some (.i64 (calculateCentroid hp.ops [] useCurrent changes), endSt) := hrun
  rw [trMid_step_centroidDefault_raw, hrun']; dsimp only; rw [hhp]

private theorem tr_step_rot_raw (pc : Nat) (ev excl : GVal) (stk : List GVal)
    (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.stepInstr transformHooks
      (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateRotation"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)F")
      ⟨pc, excl :: ev :: stk, locs, jh, hp⟩ =
    match Jvm.runJvmResFast transformMidHooks (155 * eventChangesLen ev + 160)
        CustomTransformGestureDetectorKt_calculateRotation_prog 0
        CustomTransformGestureDetectorKt_calculateRotation_prog
        (initGestureJvmState [(0, ev), (1, excl)] hp {}) with
    | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: stk, locs, jh, eSt.heap⟩)
    | none => .inr none := rfl

/-! #### Loop 1: Filter excluded pointer types (PC 24..46) -/

private def rotFilterLocs (changes : List PointerChange) (excluded : List UInt32) (extra : Nat → GVal) : Nat → GVal :=
  setLocal (setLocal (setLocal (setLocal extra
    0 (.ext (.pointerEvent changes))) 1 (.ext (.pointerTypeSet excluded)))
    6 (.heapRef 0)) 8 (.heapRef 1)

private theorem rot_filter_step_nil (changes : List PointerChange) (excluded : List UInt32)
    (acc : List PointerChange) (extra : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformMidHooks (f + 3) CustomTransformGestureDetectorKt_calculateRotation_prog 24
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 24)
      ⟨24, [], rotFilterLocs changes excluded extra, mkFilterHeap acc [], hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 46
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 46)
      ⟨46, [], rotFilterLocs changes excluded extra, mkFilterHeap acc [], hp⟩ := rfl

private theorem rot_filter_step_cons_24_to_40 (changes : List PointerChange) (excluded : List UInt32)
    (ch : PointerChange) (rest acc : List PointerChange) (extra : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    let locs := rotFilterLocs changes excluded extra
    let locs40 := setLocal (setLocal (setLocal locs 9 (.ext (.pointerChange ch)))
      10 (.ext (.pointerChange ch))) 11 (.i32 0)
    Jvm.runJvmResFast transformMidHooks (f + 16) CustomTransformGestureDetectorKt_calculateRotation_prog 24
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 24)
      ⟨24, [], locs, mkFilterHeap acc (ch :: rest), hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 40
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 40)
      ⟨40, [.bool (excluded.contains ch.pointerType)], locs40, mkFilterHeap acc rest, hp⟩ := rfl

private theorem rot_filter_step_40_false (ch : PointerChange) (rest acc : List PointerChange)
    (locs : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal (setLocal locs 6 (.heapRef 0)) 9 (.ext (.pointerChange ch))
    Jvm.runJvmResFast transformMidHooks (f + 6) CustomTransformGestureDetectorKt_calculateRotation_prog 40
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 40)
      ⟨40, [.bool false], locs', mkFilterHeap acc rest, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 24
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 24)
      ⟨24, [], locs', mkFilterHeap (acc ++ [ch]) rest, hp⟩ := rfl

private theorem rot_filter_step_40_true (rest acc : List PointerChange)
    (locs : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformMidHooks (f + 1) CustomTransformGestureDetectorKt_calculateRotation_prog 40
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 40)
      ⟨40, [.bool true], locs, mkFilterHeap acc rest, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 24
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 24)
      ⟨24, [], locs, mkFilterHeap acc rest, hp⟩ := rfl

private theorem rot_filter_loop (changes : List PointerChange) (excluded : List UInt32) (hp : GestureHeap) :
    ∀ (rem acc : List PointerChange) (extra : Nat → GVal) (fuel : Nat),
      25 * rem.length + 10 ≤ fuel →
      ∃ locs' f',
        fuel - (25 * rem.length + 10) ≤ f' ∧
        locs' 0 = .ext (.pointerEvent changes) ∧ locs' 6 = .heapRef 0 ∧
        Jvm.runJvmResFast transformMidHooks fuel CustomTransformGestureDetectorKt_calculateRotation_prog 24
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 24)
          ⟨24, [], rotFilterLocs changes excluded extra, mkFilterHeap acc rem, hp⟩ =
        Jvm.runJvmResFast transformMidHooks f' CustomTransformGestureDetectorKt_calculateRotation_prog 46
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 46)
          ⟨46, [], locs', mkFilterHeap (acc ++ filterPointerChanges excluded rem) [], hp⟩ := by
  intro rem
  induction rem with
  | nil =>
    intro acc extra fuel hfuel
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    refine ⟨rotFilterLocs changes excluded extra, m + 7, by omega, rfl, rfl, ?_⟩
    simp only [filterPointerChanges, List.filter_nil, List.append_nil, List.length_nil]
    rw [show m + (25 * 0 + 10) = (m + 7) + 3 by omega]
    exact rot_filter_step_nil changes excluded acc extra hp (m + 7)
  | cons ch rest ih =>
    intro acc extra fuel hfuel
    have hsplit : fuel = ((fuel - 22) + 6) + 16 := by simp at hfuel; omega
    let locs := rotFilterLocs changes excluded extra
    let locs40 := setLocal (setLocal (setLocal locs 9 (.ext (.pointerChange ch)))
      10 (.ext (.pointerChange ch))) 11 (.i32 0)
    have hpre := rot_filter_step_cons_24_to_40 changes excluded ch rest acc extra hp ((fuel - 22) + 6)
    have hlocs40Eq : locs40 = rotFilterLocs changes excluded locs40 := by
      funext i; unfold rotFilterLocs setLocal
      by_cases hi8 : i = 8
      · subst hi8; rfl
      · by_cases hi6 : i = 6
        · subst hi6; simp [hi8, locs40, locs, rotFilterLocs, setLocal]
        · by_cases hi1 : i = 1
          · subst hi1; simp [hi8, hi6, locs40, locs, rotFilterLocs, setLocal]
          · by_cases hi0 : i = 0
            · subst hi0; simp [hi8, hi6, hi1, locs40, locs, rotFilterLocs, setLocal]
            · simp [hi8, hi6, hi1, hi0]
    rw [filterPointerChanges_cons]
    cases hcont : excluded.contains ch.pointerType
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h40Wrap : locs40 = setLocal (setLocal locs40 6 (.heapRef 0)) 9 (.ext (.pointerChange ch)) := by
        funext i; unfold setLocal
        by_cases hi9 : i = 9
        · subst hi9; simp [locs40, setLocal]
        · by_cases hi6 : i = 6
          · subst hi6; simp [hi9, locs40, locs, rotFilterLocs, setLocal]
          · simp [hi9, hi6]
      have h40 : Jvm.runJvmResFast transformMidHooks ((fuel - 22) + 6)
          CustomTransformGestureDetectorKt_calculateRotation_prog 40
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 40)
          ⟨40, [.bool false], locs40, mkFilterHeap acc rest, hp⟩ =
        Jvm.runJvmResFast transformMidHooks (fuel - 22)
          CustomTransformGestureDetectorKt_calculateRotation_prog 24
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 24)
          ⟨24, [], locs40, mkFilterHeap (acc ++ [ch]) rest, hp⟩ := by
        rw [h40Wrap]
        exact rot_filter_step_40_false ch rest acc locs40 hp (fuel - 22)
      obtain ⟨locs', f', hf', h0, h6, hrun⟩ := ih (acc ++ [ch]) locs40 (fuel - 22) (by simp at hfuel; omega)
      rw [← hlocs40Eq] at hrun
      refine ⟨locs', f', by simp at hfuel ⊢; omega, h0, h6, ?_⟩
      rw [hsplit, hpre, hcont, h40, hrun, List.append_assoc, List.singleton_append]
    · simp only [↓reduceIte]
      have h40 := rot_filter_step_40_true rest acc locs40 hp ((fuel - 22) + 5)
      obtain ⟨locs', f', hf', h0, h6, hrun⟩ := ih acc locs40 ((fuel - 22) + 5) (by simp at hfuel; omega)
      rw [← hlocs40Eq] at hrun
      refine ⟨locs', f', by simp at hfuel ⊢; omega, h0, h6, ?_⟩
      rw [hsplit, hpre, hcont, show (fuel - 22) + 6 = ((fuel - 22) + 5) + 1 by omega, h40, hrun]

/-! #### Loop 2: Count active pointers (PC 66..101) -/

private def rotCountLocs (changes : List PointerChange) (cnt : UInt32) (idx len : Nat)
    (extra : Nat → GVal) : Nat → GVal :=
  setLocal (setLocal (setLocal (setLocal (setLocal (setLocal extra
    0 (.ext (.pointerEvent changes))) 2 (.heapRef 0)) 6 (.i32 cnt))
    7 (.heapRef 0)) 9 (.i32 (UInt32.ofNat idx))) 10 (.i32 (UInt32.ofNat len))

private theorem rot_count_step_66_to_68 (changes : List PointerChange) (cnt : UInt32)
    (idx len : Nat) (extra : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformMidHooks (f + 2) CustomTransformGestureDetectorKt_calculateRotation_prog 66
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 66)
      ⟨66, [], rotCountLocs changes cnt idx len extra, jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 68
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 68)
      ⟨68, [.i32 (UInt32.ofNat len), .i32 (UInt32.ofNat idx)],
        rotCountLocs changes cnt idx len extra, jh, hp⟩ := rfl

private theorem rot_count_step_69_to_71 (changes : List PointerChange) (cnt : UInt32)
    (idx len : Nat) (extra : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformMidHooks (f + 2) CustomTransformGestureDetectorKt_calculateRotation_prog 69
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 69)
      ⟨69, [], rotCountLocs changes cnt idx len extra, jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 71
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 71)
      ⟨71, [.i32 (UInt32.ofNat idx), .heapRef 0],
        rotCountLocs changes cnt idx len extra, jh, hp⟩ := rfl

private theorem rot_count_step_72_to_84 (cnt : UInt32) (ch : PointerChange) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal locs 6 (.i32 cnt)
    let locs84 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs'
      11 (.ext (.pointerChange ch))) 12 (.ext (.pointerChange ch))) 13 (.i32 0))
      14 (.ext (.pointerChange ch))) 29 (.i32 cnt)) 15 (.i32 0)
    Jvm.runJvmResFast transformMidHooks (f + 12) CustomTransformGestureDetectorKt_calculateRotation_prog 72
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 72)
      ⟨72, [.ext (.pointerChange ch)], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 84
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 84)
      ⟨84, [], locs84, jh, hp⟩ := rfl

private theorem rot_count_step_84_to_66 (cid : UInt64) (cpt : UInt32) (cpr cppr : Bool)
    (cpos cppos : UInt64) (ccons : Bool) (cnt idx : UInt32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let ch : PointerChange := ⟨cid, cpt, cpr, cppr, cpos, cppos, ccons⟩
    let locs' := setLocal (setLocal (setLocal locs 9 (.i32 idx)) 14 (.ext (.pointerChange ch))) 29 (.i32 cnt)
    let inc : UInt32 := if cppr && cpr then 1 else 0
    let steps : Nat := if cppr then (if cpr then 16 else 15) else 12
    let locsNext := setLocal (setLocal (setLocal locs' 30 (.i32 inc)) 6 (.i32 (cnt + inc))) 9 (.i32 (idx + 1))
    Jvm.runJvmResFast transformMidHooks (f + steps) CustomTransformGestureDetectorKt_calculateRotation_prog 84
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 84)
      ⟨84, [], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 66
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 66)
      ⟨66, [], locsNext, jh, hp⟩ := by
  cases cppr <;> cases cpr <;> rfl

private theorem rot_count_loop (changes filtered : List PointerChange) (hp : GestureHeap)
    (hlen : filtered.length < 2 ^ 31) :
    ∀ (rem : List PointerChange) (idx : Nat) (cnt : UInt32) (extra : Nat → GVal) (fuel : Nat),
      filtered.drop idx = rem →
      idx ≤ filtered.length →
      36 * rem.length + 10 ≤ fuel →
      ∃ locs' f',
        fuel - (36 * rem.length + 10) ≤ f' ∧
        locs' 0 = .ext (.pointerEvent changes) ∧ locs' 2 = .heapRef 0 ∧
        locs' 6 = .i32 (countActivePointers cnt rem) ∧
        Jvm.runJvmResFast transformMidHooks fuel CustomTransformGestureDetectorKt_calculateRotation_prog 66
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 66)
          ⟨66, [], rotCountLocs changes cnt idx filtered.length extra, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast transformMidHooks f' CustomTransformGestureDetectorKt_calculateRotation_prog 101
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 101)
          ⟨101, [], locs', mkFilterHeap filtered [], hp⟩ := by
  intro rem
  induction rem with
  | nil =>
    intro idx cnt extra fuel hdrop hle hfuel
    have hidx : idx = filtered.length := by
      have := congrArg List.length hdrop; simp at this; omega
    subst hidx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    have hd68 : CustomTransformGestureDetectorKt_calculateRotation_prog.drop 68 =
        .if_icmpge 101 :: CustomTransformGestureDetectorKt_calculateRotation_prog.drop 69 := rfl
    have hsle : (UInt32.ofNat filtered.length).toBitVec.sle (UInt32.ofNat filtered.length).toBitVec = true := by
      simp [BitVec.sle_eq_decide]
    have h68 := step_if_icmpge_resFast transformMidHooks (m + 7)
      CustomTransformGestureDetectorKt_calculateRotation_prog 68 101
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 69)
      (UInt32.ofNat filtered.length) (UInt32.ofNat filtered.length) []
      (rotCountLocs changes cnt filtered.length filtered.length extra) (mkFilterHeap filtered []) hp
    rw [hsle] at h68; simp only [↓reduceIte] at h68
    refine ⟨rotCountLocs changes cnt filtered.length filtered.length extra, m + 7, by omega, rfl, rfl, rfl, ?_⟩
    rw [show m + 10 = (m + 8) + 2 by omega]
    rw [rot_count_step_66_to_68 changes cnt filtered.length filtered.length extra (mkFilterHeap filtered []) hp (m + 8)]
    rw [hd68, show m + 8 = (m + 7) + 1 by omega, h68]
  | cons ch rest ih =>
    intro idx cnt extra fuel hdrop hle hfuel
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
    let locs := rotCountLocs changes cnt idx filtered.length extra
    have hsplit : fuel = ((fuel - 36) + 34) + 2 := by simp at hfuel; omega
    have hd68 : CustomTransformGestureDetectorKt_calculateRotation_prog.drop 68 =
        .if_icmpge 101 :: CustomTransformGestureDetectorKt_calculateRotation_prog.drop 69 := rfl
    have h68 := step_if_icmpge_resFast transformMidHooks ((fuel - 36) + 33)
      CustomTransformGestureDetectorKt_calculateRotation_prog 68 101
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 69)
      (UInt32.ofNat idx) (UInt32.ofNat filtered.length) [] locs (mkFilterHeap filtered []) hp
    rw [hsle] at h68; simp only [Bool.false_eq_true, ↓reduceIte] at h68
    have hd71 : CustomTransformGestureDetectorKt_calculateRotation_prog.drop 71 =
        .invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;" ::
          CustomTransformGestureDetectorKt_calculateRotation_prog.drop 72 := rfl
    have hst71 : Jvm.stepInstr transformMidHooks (.invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;")
        ⟨71, [.i32 (UInt32.ofNat idx), .heapRef 0], locs, mkFilterHeap filtered [], hp⟩ =
        match filtered[(UInt32.ofNat idx).toNat]? with
        | some ch' => .inl (some ⟨72, [.ext (.pointerChange ch')], locs, mkFilterHeap filtered [], hp⟩)
        | none => .inr none := rfl
    rw [hidxNat, hget] at hst71
    have h71 := tr_step_invokeinterface transformMidHooks ((fuel - 36) + 30)
      CustomTransformGestureDetectorKt_calculateRotation_prog 71 "java/util/List" "get" "(I)Ljava/lang/Object;"
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 72) [.i32 (UInt32.ofNat idx), .heapRef 0]
      locs (mkFilterHeap filtered []) hp ⟨72, [.ext (.pointerChange ch)], locs, mkFilterHeap filtered [], hp⟩ hst71 rfl
    have hlocsWrap6 : locs = setLocal locs 6 (.i32 cnt) := by
      funext i; unfold setLocal; by_cases hi6 : i = 6
      · subst hi6; simp [locs, rotCountLocs, setLocal]
      · simp [hi6]
    rcases ch with ⟨cid, cpt, cpr, cppr, cpos, cppos, ccons⟩
    let ch : PointerChange := ⟨cid, cpt, cpr, cppr, cpos, cppos, ccons⟩
    let locs84 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs
      11 (.ext (.pointerChange ch))) 12 (.ext (.pointerChange ch))) 13 (.i32 0))
      14 (.ext (.pointerChange ch))) 29 (.i32 cnt)) 15 (.i32 0)
    have h72 : Jvm.runJvmResFast transformMidHooks ((fuel - 36) + 30)
        CustomTransformGestureDetectorKt_calculateRotation_prog 72
        (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 72)
        ⟨72, [.ext (.pointerChange ch)], locs, mkFilterHeap filtered [], hp⟩ =
      Jvm.runJvmResFast transformMidHooks ((fuel - 36) + 18)
        CustomTransformGestureDetectorKt_calculateRotation_prog 84
        (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 84)
        ⟨84, [], locs84, mkFilterHeap filtered [], hp⟩ := by
      conv => lhs; rw [hlocsWrap6]
      rw [show (fuel - 36) + 30 = ((fuel - 36) + 18) + 12 by omega,
        rot_count_step_72_to_84 cnt ch locs (mkFilterHeap filtered []) hp ((fuel - 36) + 18), ← hlocsWrap6]
    let inc : UInt32 := if cppr && cpr then 1 else 0
    let steps : Nat := if cppr then (if cpr then 16 else 15) else 12
    let rem84 : Nat := 18 - steps
    have hlocs84Wrap : locs84 =
        setLocal (setLocal (setLocal locs84 9 (.i32 (UInt32.ofNat idx))) 14 (.ext (.pointerChange ch)))
          29 (.i32 cnt) := by
      funext i; unfold setLocal
      by_cases hi29 : i = 29
      · subst hi29; simp [locs84, setLocal]
      · by_cases hi14 : i = 14
        · subst hi14; simp [hi29, locs84, setLocal]
        · by_cases hi9 : i = 9
          · subst hi9; simp [hi29, hi14, locs84, locs, rotCountLocs, setLocal]
          · simp [hi29, hi14, hi9]
    have h84 : Jvm.runJvmResFast transformMidHooks ((fuel - 36) + 18)
        CustomTransformGestureDetectorKt_calculateRotation_prog 84
        (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 84)
        ⟨84, [], locs84, mkFilterHeap filtered [], hp⟩ =
      Jvm.runJvmResFast transformMidHooks ((fuel - 36) + rem84)
        CustomTransformGestureDetectorKt_calculateRotation_prog 66
        (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 66)
        ⟨66, [], setLocal (setLocal (setLocal locs84 30 (.i32 inc)) 6 (.i32 (cnt + inc)))
          9 (.i32 (UInt32.ofNat idx + 1)), mkFilterHeap filtered [], hp⟩ := by
      have hsp : (fuel - 36) + 18 = ((fuel - 36) + rem84) + steps := by
        dsimp only [rem84, steps]; cases cppr <;> cases cpr <;> simp <;> omega
      rw [hsp, hlocs84Wrap]
      exact rot_count_step_84_to_66 cid cpt cpr cppr cpos cppos ccons cnt (UInt32.ofNat idx) locs84
        (mkFilterHeap filtered []) hp ((fuel - 36) + rem84)
    have hlocsEq : setLocal (setLocal (setLocal locs84 30 (.i32 inc)) 6 (.i32 (cnt + inc)))
        9 (.i32 (UInt32.ofNat (idx + 1))) =
        rotCountLocs changes (cnt + inc) (idx + 1) filtered.length (setLocal locs84 30 (.i32 inc)) := by
      funext i; unfold rotCountLocs setLocal
      by_cases hi10 : i = 10
      · subst hi10; simp [locs84, locs, rotCountLocs, setLocal]
      · by_cases hi9 : i = 9
        · subst hi9; simp [hi10]
        · by_cases hi7 : i = 7
          · subst hi7; simp [hi10, hi9, locs84, locs, rotCountLocs, setLocal]
          · by_cases hi6 : i = 6
            · subst hi6; simp [hi10, hi9, hi7]
            · by_cases hi2 : i = 2
              · subst hi2; simp [hi10, hi9, hi7, hi6, locs84, locs, rotCountLocs, setLocal]
              · by_cases hi0 : i = 0
                · subst hi0; simp [hi10, hi9, hi7, hi6, hi2, locs84, locs, rotCountLocs, setLocal]
                · simp [hi10, hi9, hi7, hi6, hi2, hi0]
    have hrem84 : rem84 ≤ 6 := by dsimp only [rem84, steps]; cases cppr <;> cases cpr <;> simp
    obtain ⟨locs', f', hf', h0, h2, h6, hrun⟩ :=
      ih (idx + 1) (cnt + inc) (setLocal locs84 30 (.i32 inc)) ((fuel - 36) + rem84)
        hdrop' (by omega) (by simp at hfuel; omega)
    refine ⟨locs', f', by simp at hfuel ⊢; omega, h0, h2, h6, ?_⟩
    rw [hsplit]
    rw [rot_count_step_66_to_68 changes cnt idx filtered.length extra (mkFilterHeap filtered []) hp ((fuel - 36) + 34)]
    rw [hd68, show (fuel - 36) + 34 = ((fuel - 36) + 33) + 1 by omega, h68]
    rw [show (fuel - 36) + 33 = ((fuel - 36) + 31) + 2 by omega]
    rw [rot_count_step_69_to_71 changes cnt idx filtered.length extra (mkFilterHeap filtered []) hp ((fuel - 36) + 31)]
    rw [hd71, show (fuel - 36) + 31 = ((fuel - 36) + 30) + 1 by omega, h71, h72, h84, haddIdx, hlocsEq]
    exact hrun

/-! #### Loop 3: Weighted wrapped angle sum (PC 137..226) -/

private def rotSumLocs (currC prevC : UInt64) (rot wt : Float32) (idx len : Nat)
    (extra : Nat → GVal) : Nat → GVal :=
  setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal extra
    4 (.i64 currC)) 6 (.i64 prevC)) 8 (.f32 rot)) 9 (.f32 wt))
    10 (.heapRef 0)) 12 (.i32 (UInt32.ofNat idx))) 13 (.i32 (UInt32.ofNat len))

private theorem rot_wrap_step_186_to_190 (rot angleDiff : Float32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal (setLocal locs 8 (.f32 rot)) 27 (.f32 angleDiff)
    let cmp1 : UInt32 :=
      if Float32.ofBits 1127481344 < angleDiff then 1
      else if angleDiff == Float32.ofBits 1127481344 then 0 else 4294967295
    Jvm.runJvmResFast transformMidHooks (f + 4) CustomTransformGestureDetectorKt_calculateRotation_prog 186
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 186)
      ⟨186, [], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 190
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 190)
      ⟨190, [.i32 cmp1, .f32 rot], locs', jh, hp⟩ := rfl

private theorem rot_wrap_step_191_to_204 (rot angleDiff : Float32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal locs 27 (.f32 angleDiff)
    Jvm.runJvmResFast transformMidHooks (f + 4) CustomTransformGestureDetectorKt_calculateRotation_prog 191
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 191)
      ⟨191, [.f32 rot], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 204
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 204)
      ⟨204, [.f32 (angleDiff - Float32.ofBits 1135869952), .f32 rot], locs', jh, hp⟩ := rfl

private theorem rot_wrap_step_195_to_198 (rot angleDiff : Float32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal locs 27 (.f32 angleDiff)
    let cmp2 : UInt32 :=
      if angleDiff < Float32.ofBits 3274964992 then 4294967295
      else if angleDiff == Float32.ofBits 3274964992 then 0 else 1
    Jvm.runJvmResFast transformMidHooks (f + 3) CustomTransformGestureDetectorKt_calculateRotation_prog 195
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 195)
      ⟨195, [.f32 rot], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 198
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 198)
      ⟨198, [.i32 cmp2, .f32 rot], locs', jh, hp⟩ := rfl

private theorem rot_wrap_step_199_to_204 (rot angleDiff : Float32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal locs 27 (.f32 angleDiff)
    Jvm.runJvmResFast transformMidHooks (f + 4) CustomTransformGestureDetectorKt_calculateRotation_prog 199
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 199)
      ⟨199, [.f32 rot], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 204
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 204)
      ⟨204, [.f32 (angleDiff + Float32.ofBits 1135869952), .f32 rot], locs', jh, hp⟩ := rfl

private theorem rot_wrap_step_203_to_204 (rot angleDiff : Float32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal locs 27 (.f32 angleDiff)
    Jvm.runJvmResFast transformMidHooks (f + 1) CustomTransformGestureDetectorKt_calculateRotation_prog 203
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 203)
      ⟨203, [.f32 rot], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 204
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 204)
      ⟨204, [.f32 angleDiff, .f32 rot], locs', jh, hp⟩ := rfl

private theorem rot_wrap_step_204_to_137 (wrapped rot wt w : Float32) (idx : UInt32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal (setLocal (setLocal locs 9 (.f32 wt)) 12 (.i32 idx)) 28 (.f32 w)
    Jvm.runJvmResFast transformMidHooks (f + 12) CustomTransformGestureDetectorKt_calculateRotation_prog 204
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 204)
      ⟨204, [.f32 wrapped, .f32 rot], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 137
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 137)
      ⟨137, [],
        setLocal (setLocal (setLocal locs' 8 (.f32 (rot + wrapped * w))) 9 (.f32 (wt + w))) 12 (.i32 (idx + 1)),
        jh, hp⟩ := rfl

private theorem rot_wrap_step (angleDiff rot wt w : Float32) (idx : Nat) (f : Nat)
    (locs : Nat → GVal) (h8 : locs 8 = .f32 rot) (h9 : locs 9 = .f32 wt)
    (h12 : locs 12 = .i32 (UInt32.ofNat idx)) (h27 : locs 27 = .f32 angleDiff) (h28 : locs 28 = .f32 w)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    ∃ d, d ≤ 10 ∧
      Jvm.runJvmResFast transformMidHooks (f + 30) CustomTransformGestureDetectorKt_calculateRotation_prog 186
        (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 186)
        ⟨186, [], locs, jh, hp⟩ =
      Jvm.runJvmResFast transformMidHooks (f + d) CustomTransformGestureDetectorKt_calculateRotation_prog 137
        (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 137)
        ⟨137, [],
          setLocal (setLocal (setLocal locs 8 (.f32 (rot + wrapAngleDiff angleDiff * w)))
            9 (.f32 (wt + w))) 12 (.i32 (UInt32.ofNat idx + 1)),
          jh, hp⟩ := by
  have hwrap827 : locs = setLocal (setLocal locs 8 (.f32 rot)) 27 (.f32 angleDiff) := by
    funext i; unfold setLocal
    by_cases hi27 : i = 27
    · subst hi27; exact h27
    · by_cases hi8 : i = 8
      · subst hi8; simp [hi27, h8]
      · simp [hi27, hi8]
  have hwrap27 : locs = setLocal locs 27 (.f32 angleDiff) := by
    funext i; unfold setLocal; by_cases hi27 : i = 27
    · subst hi27; exact h27
    · simp [hi27]
  have hwrapTail : locs = setLocal (setLocal (setLocal locs 9 (.f32 wt)) 12 (.i32 (UInt32.ofNat idx))) 28 (.f32 w) := by
    funext i; unfold setLocal
    by_cases hi28 : i = 28
    · subst hi28; exact h28
    · by_cases hi12 : i = 12
      · subst hi12; simp [hi28, h12]
      · by_cases hi9 : i = 9
        · subst hi9; simp [hi28, hi12, h9]
        · simp [hi28, hi12, hi9]
  let cmp1 : UInt32 :=
    if Float32.ofBits 1127481344 < angleDiff then 1
    else if angleDiff == Float32.ofBits 1127481344 then 0 else 4294967295
  have h186 : Jvm.runJvmResFast transformMidHooks (f + 30)
      CustomTransformGestureDetectorKt_calculateRotation_prog 186
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 186)
      ⟨186, [], locs, jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks (f + 26)
      CustomTransformGestureDetectorKt_calculateRotation_prog 190
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 190)
      ⟨190, [.i32 cmp1, .f32 rot], locs, jh, hp⟩ := by
    rw [show f + 30 = (f + 26) + 4 by omega, hwrap827]
    exact rot_wrap_step_186_to_190 rot angleDiff locs jh hp (f + 26)
  have hd190 : CustomTransformGestureDetectorKt_calculateRotation_prog.drop 190 =
      .ifle 195 :: CustomTransformGestureDetectorKt_calculateRotation_prog.drop 191 := rfl
  have hcmp1 := fcmpl_ifle angleDiff (Float32.ofBits 1127481344)
  have h190step := step_ifle_resFast transformMidHooks (f + 25)
    CustomTransformGestureDetectorKt_calculateRotation_prog 190 195
    (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 191) cmp1 [.f32 rot] locs jh hp
  unfold wrapAngleDiff
  by_cases hgt : Float32.ofBits 1127481344 < angleDiff
  · simp only [hgt, ↓reduceIte]
    have hle1 : cmp1.toBitVec.sle 0#32 = false := by simp [cmp1, hgt]
    rw [hle1] at h190step; simp only [Bool.false_eq_true, ↓reduceIte] at h190step
    refine ⟨9, by omega, ?_⟩
    rw [h186, hd190, show f + 26 = (f + 25) + 1 by omega, h190step]
    conv => lhs; rw [hwrap27]
    rw [show f + 25 = (f + 21) + 4 by omega, rot_wrap_step_191_to_204 rot angleDiff locs jh hp (f + 21), ← hwrap27]
    rw [show f + 21 = (f + 9) + 12 by omega, hwrapTail]
    exact rot_wrap_step_204_to_137 (angleDiff - Float32.ofBits 1135869952) rot wt w (UInt32.ofNat idx) locs jh hp (f + 9)
  · simp only [hgt, ↓reduceIte]
    have hle1 : cmp1.toBitVec.sle 0#32 = true := by rw [hcmp1]; simp [hgt]
    rw [hle1] at h190step; simp only [↓reduceIte] at h190step
    let cmp2 : UInt32 :=
      if angleDiff < Float32.ofBits 3274964992 then 4294967295
      else if angleDiff == Float32.ofBits 3274964992 then 0 else 1
    have hd198 : CustomTransformGestureDetectorKt_calculateRotation_prog.drop 198 =
        .ifge 203 :: CustomTransformGestureDetectorKt_calculateRotation_prog.drop 199 := rfl
    have hcmp2 := fcmpg_ifge angleDiff (Float32.ofBits 3274964992)
    have h198step := step_ifge_resFast transformMidHooks (f + 21)
      CustomTransformGestureDetectorKt_calculateRotation_prog 198 203
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 199) cmp2 [.f32 rot] locs jh hp
    by_cases hlt : angleDiff < Float32.ofBits 3274964992
    · simp only [hlt, ↓reduceIte]
      have hge2 : (0#32).sle cmp2.toBitVec = false := by rw [hcmp2]; simp [hlt]
      rw [hge2] at h198step; simp only [Bool.false_eq_true, ↓reduceIte] at h198step
      refine ⟨5, by omega, ?_⟩
      rw [h186, hd190, show f + 26 = (f + 25) + 1 by omega, h190step]
      conv => lhs; rw [hwrap27]
      rw [show f + 25 = (f + 22) + 3 by omega, rot_wrap_step_195_to_198 rot angleDiff locs jh hp (f + 22), ← hwrap27]
      rw [hd198, show f + 22 = (f + 21) + 1 by omega, h198step]
      conv => lhs; rw [hwrap27]
      rw [show f + 21 = (f + 17) + 4 by omega, rot_wrap_step_199_to_204 rot angleDiff locs jh hp (f + 17), ← hwrap27]
      rw [show f + 17 = (f + 5) + 12 by omega, hwrapTail]
      exact rot_wrap_step_204_to_137 (angleDiff + Float32.ofBits 1135869952) rot wt w (UInt32.ofNat idx) locs jh hp (f + 5)
    · simp only [hlt, ↓reduceIte]
      have hge2 : (0#32).sle cmp2.toBitVec = true := by rw [hcmp2]; simp [hlt]
      rw [hge2] at h198step; simp only [↓reduceIte] at h198step
      refine ⟨8, by omega, ?_⟩
      rw [h186, hd190, show f + 26 = (f + 25) + 1 by omega, h190step]
      conv => lhs; rw [hwrap27]
      rw [show f + 25 = (f + 22) + 3 by omega, rot_wrap_step_195_to_198 rot angleDiff locs jh hp (f + 22), ← hwrap27]
      rw [hd198, show f + 22 = (f + 21) + 1 by omega, h198step]
      conv => lhs; rw [hwrap27]
      rw [show f + 21 = (f + 20) + 1 by omega, rot_wrap_step_203_to_204 rot angleDiff locs jh hp (f + 20), ← hwrap27]
      rw [show f + 20 = (f + 8) + 12 by omega, hwrapTail]
      exact rot_wrap_step_204_to_137 angleDiff rot wt w (UInt32.ofNat idx) locs jh hp (f + 8)

private theorem rot_sum_step_137_to_139 (currC prevC : UInt64) (rot wt : Float32)
    (idx len : Nat) (extra : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformMidHooks (f + 2) CustomTransformGestureDetectorKt_calculateRotation_prog 137
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 137)
      ⟨137, [], rotSumLocs currC prevC rot wt idx len extra, jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 139
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 139)
      ⟨139, [.i32 (UInt32.ofNat len), .i32 (UInt32.ofNat idx)],
        rotSumLocs currC prevC rot wt idx len extra, jh, hp⟩ := rfl

private theorem rot_sum_step_216_to_220 (wt : Float32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal locs 9 (.f32 wt)
    let cmpW : UInt32 := if wt < Float32.ofBits 0 then 4294967295 else if wt == Float32.ofBits 0 then 0 else 1
    Jvm.runJvmResFast transformMidHooks (f + 4) CustomTransformGestureDetectorKt_calculateRotation_prog 216
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 216)
      ⟨216, [], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 220
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 220)
      ⟨220, [.i32 cmpW], locs', jh, hp⟩ := rfl

private theorem rot_sum_step_221_to_end (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformMidHooks (f + 6) CustomTransformGestureDetectorKt_calculateRotation_prog 221
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 221)
      ⟨221, [], locs, jh, hp⟩ =
    some (.f32 (Float32.ofBits 0), ⟨230, [.f32 (Float32.ofBits 0)], locs, jh, hp⟩) := rfl

private theorem rot_sum_step_223_to_end (rot wt : Float32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal (setLocal locs 8 (.f32 rot)) 9 (.f32 wt)
    Jvm.runJvmResFast transformMidHooks (f + 6) CustomTransformGestureDetectorKt_calculateRotation_prog 223
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 223)
      ⟨223, [], locs', jh, hp⟩ =
    some (.f32 (rot / wt), ⟨230, [.f32 (rot / wt)], locs', jh, hp⟩) := rfl

private theorem rot_sum_step_140_to_142 (currC prevC : UInt64) (rot wt : Float32)
    (idx len : Nat) (extra : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformMidHooks (f + 2) CustomTransformGestureDetectorKt_calculateRotation_prog 140
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 140)
      ⟨140, [], rotSumLocs currC prevC rot wt idx len extra, jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 142
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 142)
      ⟨142, [.i32 (UInt32.ofNat idx), .heapRef 0],
        rotSumLocs currC prevC rot wt idx len extra, jh, hp⟩ := rfl

private theorem rot_sum_step_143_to_149 (ch : PointerChange) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs149 := setLocal (setLocal (setLocal locs 14 (.ext (.pointerChange ch)))
      15 (.ext (.pointerChange ch))) 16 (.i32 0)
    Jvm.runJvmResFast transformMidHooks (f + 6) CustomTransformGestureDetectorKt_calculateRotation_prog 143
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 143)
      ⟨143, [.ext (.pointerChange ch)], locs, jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 149
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 149)
      ⟨149, [], locs149, jh, hp⟩ := rfl

private theorem rot_sum_step_149_notPressed (cid : UInt64) (cpt : UInt32) (cppr : Bool)
    (cpos cppos : UInt64) (ccons : Bool) (idx : UInt32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let ch : PointerChange := ⟨cid, cpt, false, cppr, cpos, cppos, ccons⟩
    let locs' := setLocal (setLocal locs 12 (.i32 idx)) 15 (.ext (.pointerChange ch))
    Jvm.runJvmResFast transformMidHooks (f + 7) CustomTransformGestureDetectorKt_calculateRotation_prog 149
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 149)
      ⟨149, [], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 137
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 137)
      ⟨137, [], setLocal locs' 12 (.i32 (idx + 1)), jh, hp⟩ := rfl

private theorem rot_sum_step_149_notPrevPressed (cid : UInt64) (cpt : UInt32)
    (cpos cppos : UInt64) (ccons : Bool) (idx : UInt32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let ch : PointerChange := ⟨cid, cpt, true, false, cpos, cppos, ccons⟩
    let locs' := setLocal (setLocal locs 12 (.i32 idx)) 15 (.ext (.pointerChange ch))
    Jvm.runJvmResFast transformMidHooks (f + 10) CustomTransformGestureDetectorKt_calculateRotation_prog 149
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 149)
      ⟨149, [], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 137
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 137)
      ⟨137, [], setLocal locs' 12 (.i32 (idx + 1)), jh, hp⟩ := rfl

private theorem rot_sum_step_149_bothPressed (currC prevC : UInt64) (cid : UInt64) (cpt : UInt32)
    (cpos cppos : UInt64) (ccons : Bool) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let ch : PointerChange := ⟨cid, cpt, true, true, cpos, cppos, ccons⟩
    let locs' := setLocal (setLocal (setLocal locs 4 (.i64 currC)) 6 (.i64 prevC)) 15 (.ext (.pointerChange ch))
    let prevOff := hp.ops.minus cppos prevC
    let currOff := hp.ops.minus cpos currC
    let locs170 := setLocal (setLocal (setLocal (setLocal locs'
      17 (.i64 cpos)) 19 (.i64 cppos)) 21 (.i64 prevOff)) 23 (.i64 currOff)
    Jvm.runJvmResFast transformMidHooks (f + 21) CustomTransformGestureDetectorKt_calculateRotation_prog 149
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 149)
      ⟨149, [], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 170
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 170)
      ⟨170, [.i64 prevOff], locs170, jh, hp⟩ := rfl

private theorem rot_sum_step_171_to_173 (currOff : UInt64) (prevAng : Float32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal locs 23 (.i64 currOff)
    Jvm.runJvmResFast transformMidHooks (f + 2) CustomTransformGestureDetectorKt_calculateRotation_prog 171
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 171)
      ⟨171, [.f32 prevAng], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 173
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 173)
      ⟨173, [.i64 currOff], setLocal locs' 25 (.f32 prevAng), jh, hp⟩ := rfl

private theorem rot_sum_step_174_to_186 (prevOff currOff : UInt64) (prevAng currAng : Float32)
    (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal (setLocal (setLocal locs 21 (.i64 prevOff)) 23 (.i64 currOff)) 25 (.f32 prevAng)
    let angleDiff := currAng - prevAng
    let w := hp.ops.distance (hp.ops.plus currOff prevOff) / Float32.ofBits 1073741824
    let locs186 := setLocal (setLocal (setLocal locs' 26 (.f32 currAng)) 27 (.f32 angleDiff)) 28 (.f32 w)
    Jvm.runJvmResFast transformMidHooks (f + 12) CustomTransformGestureDetectorKt_calculateRotation_prog 174
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 174)
      ⟨174, [.f32 currAng], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 186
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 186)
      ⟨186, [], locs186, jh, hp⟩ := rfl

private theorem rot_sum_loop (filtered : List PointerChange) (currC prevC : UInt64) (hp : GestureHeap)
    (hlen : filtered.length < 2 ^ 31) :
    ∀ (rem : List PointerChange) (idx : Nat) (rot wt : Float32) (extra : Nat → GVal) (fuel : Nat),
      filtered.drop idx = rem →
      idx ≤ filtered.length →
      85 * rem.length + 20 ≤ fuel →
      ∃ endSt,
        Jvm.runJvmResFast transformMidHooks fuel CustomTransformGestureDetectorKt_calculateRotation_prog 137
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 137)
          ⟨137, [], rotSumLocs currC prevC rot wt idx filtered.length extra, mkFilterHeap filtered [], hp⟩ =
        some (.f32 (let (r, w) := rotationAccum hp.ops hp.atan2Fn currC prevC rot wt rem
          if w == Float32.ofBits 0 then Float32.ofBits 0 else r / w), endSt) ∧
        endSt.heap = hp := by
  intro rem
  induction rem with
  | nil =>
    intro idx rot wt extra fuel hdrop hle hfuel
    have hidx : idx = filtered.length := by
      have := congrArg List.length hdrop; simp at this; omega
    subst hidx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    let locs := rotSumLocs currC prevC rot wt filtered.length filtered.length extra
    have hd139 : CustomTransformGestureDetectorKt_calculateRotation_prog.drop 139 =
        .if_icmpge 216 :: CustomTransformGestureDetectorKt_calculateRotation_prog.drop 140 := rfl
    have hsle : (UInt32.ofNat filtered.length).toBitVec.sle (UInt32.ofNat filtered.length).toBitVec = true := by
      simp [BitVec.sle_eq_decide]
    have h139 := step_if_icmpge_resFast transformMidHooks (m + 17)
      CustomTransformGestureDetectorKt_calculateRotation_prog 139 216
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 140)
      (UInt32.ofNat filtered.length) (UInt32.ofNat filtered.length) [] locs (mkFilterHeap filtered []) hp
    rw [hsle] at h139; simp only [↓reduceIte] at h139
    have hwrap9 : locs = setLocal locs 9 (.f32 wt) := by
      funext i; unfold setLocal; by_cases hi : i = 9
      · subst hi; simp [locs, rotSumLocs, setLocal]
      · simp [hi]
    have hwrap89 : locs = setLocal (setLocal locs 8 (.f32 rot)) 9 (.f32 wt) := by
      funext i; unfold setLocal
      by_cases hi9 : i = 9
      · subst hi9; simp [locs, rotSumLocs, setLocal]
      · by_cases hi8 : i = 8
        · subst hi8; simp [hi9, locs, rotSumLocs, setLocal]
        · simp [hi9, hi8]
    let cmpW : UInt32 := if wt < Float32.ofBits 0 then 4294967295 else if wt == Float32.ofBits 0 then 0 else 1
    have hpre220 :
        Jvm.runJvmResFast transformMidHooks (m + 20) CustomTransformGestureDetectorKt_calculateRotation_prog 137
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 137)
          ⟨137, [], locs, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast transformMidHooks (m + 13) CustomTransformGestureDetectorKt_calculateRotation_prog 220
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 220)
          ⟨220, [.i32 cmpW], locs, mkFilterHeap filtered [], hp⟩ := by
      rw [show m + 20 = (m + 18) + 2 by omega]
      rw [rot_sum_step_137_to_139 currC prevC rot wt filtered.length filtered.length extra
        (mkFilterHeap filtered []) hp (m + 18)]
      rw [hd139, show m + 18 = (m + 17) + 1 by omega, h139]
      rw [hwrap9, show m + 17 = (m + 13) + 4 by omega]
      exact rot_sum_step_216_to_220 wt locs (mkFilterHeap filtered []) hp (m + 13)
    have hd220 : CustomTransformGestureDetectorKt_calculateRotation_prog.drop 220 =
        .ifne 223 :: CustomTransformGestureDetectorKt_calculateRotation_prog.drop 221 := rfl
    have hcmpW := fcmpg_eq_zero_iff wt
    have h220step := step_ifne_resFast transformMidHooks rfl (m + 12)
      CustomTransformGestureDetectorKt_calculateRotation_prog 220 223
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 221) cmpW [] locs (mkFilterHeap filtered []) hp
    dsimp only [rotationAccum]
    by_cases hw0 : (wt == Float32.ofBits 0) = true
    · simp only [hw0, ↓reduceIte]
      have hcw : (cmpW == 0) = true := by rw [hcmpW, hw0]
      rw [hcw] at h220step; simp only [↓reduceIte] at h220step
      refine ⟨⟨230, [.f32 (Float32.ofBits 0)], locs, mkFilterHeap filtered [], hp⟩, ?_, rfl⟩
      rw [hpre220, hd220, show m + 13 = (m + 12) + 1 by omega, h220step, show m + 12 = (m + 6) + 6 by omega]
      exact rot_sum_step_221_to_end locs (mkFilterHeap filtered []) hp (m + 6)
    · have hw0F : (wt == Float32.ofBits 0) = false := Bool.eq_false_iff.mpr hw0
      simp only [hw0F, Bool.false_eq_true, ↓reduceIte]
      have hcw : (cmpW == 0) = false := by rw [hcmpW, hw0F]
      rw [hcw] at h220step; simp only [Bool.false_eq_true, ↓reduceIte] at h220step
      refine ⟨⟨230, [.f32 (rot / wt)], locs, mkFilterHeap filtered [], hp⟩, ?_, rfl⟩
      rw [hpre220, hd220, show m + 13 = (m + 12) + 1 by omega, h220step]
      conv => lhs; rw [hwrap89]
      rw [show m + 12 = (m + 6) + 6 by omega,
        rot_sum_step_223_to_end rot wt locs (mkFilterHeap filtered []) hp (m + 6), ← hwrap89]
  | cons ch rest ih =>
    intro idx rot wt extra fuel hdrop hle hfuel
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
    let locs := rotSumLocs currC prevC rot wt idx filtered.length extra
    have hsplit : fuel = ((fuel - 85) + 83) + 2 := by simp at hfuel; omega
    have hd139 : CustomTransformGestureDetectorKt_calculateRotation_prog.drop 139 =
        .if_icmpge 216 :: CustomTransformGestureDetectorKt_calculateRotation_prog.drop 140 := rfl
    have h139 := step_if_icmpge_resFast transformMidHooks ((fuel - 85) + 82)
      CustomTransformGestureDetectorKt_calculateRotation_prog 139 216
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 140)
      (UInt32.ofNat idx) (UInt32.ofNat filtered.length) [] locs (mkFilterHeap filtered []) hp
    rw [hsle] at h139; simp only [Bool.false_eq_true, ↓reduceIte] at h139
    have hd142 : CustomTransformGestureDetectorKt_calculateRotation_prog.drop 142 =
        .invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;" ::
          CustomTransformGestureDetectorKt_calculateRotation_prog.drop 143 := rfl
    have hst142 : Jvm.stepInstr transformMidHooks (.invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;")
        ⟨142, [.i32 (UInt32.ofNat idx), .heapRef 0], locs, mkFilterHeap filtered [], hp⟩ =
        match filtered[(UInt32.ofNat idx).toNat]? with
        | some ch' => .inl (some ⟨143, [.ext (.pointerChange ch')], locs, mkFilterHeap filtered [], hp⟩)
        | none => .inr none := rfl
    rw [hidxNat, hget] at hst142
    have h142 := tr_step_invokeinterface transformMidHooks ((fuel - 85) + 79)
      CustomTransformGestureDetectorKt_calculateRotation_prog 142 "java/util/List" "get" "(I)Ljava/lang/Object;"
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 143) [.i32 (UInt32.ofNat idx), .heapRef 0]
      locs (mkFilterHeap filtered []) hp ⟨143, [.ext (.pointerChange ch)], locs, mkFilterHeap filtered [], hp⟩ hst142 rfl
    let locs149 := setLocal (setLocal (setLocal locs 14 (.ext (.pointerChange ch)))
      15 (.ext (.pointerChange ch))) 16 (.i32 0)
    have hpre149 :
        Jvm.runJvmResFast transformMidHooks fuel CustomTransformGestureDetectorKt_calculateRotation_prog 137
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 137)
          ⟨137, [], locs, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast transformMidHooks ((fuel - 85) + 73)
          CustomTransformGestureDetectorKt_calculateRotation_prog 149
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 149)
          ⟨149, [], locs149, mkFilterHeap filtered [], hp⟩ := by
      rw [hsplit]
      rw [rot_sum_step_137_to_139 currC prevC rot wt idx filtered.length extra
        (mkFilterHeap filtered []) hp ((fuel - 85) + 83)]
      rw [hd139, show (fuel - 85) + 83 = ((fuel - 85) + 82) + 1 by omega, h139]
      rw [show (fuel - 85) + 82 = ((fuel - 85) + 80) + 2 by omega]
      rw [rot_sum_step_140_to_142 currC prevC rot wt idx filtered.length extra
        (mkFilterHeap filtered []) hp ((fuel - 85) + 80)]
      rw [hd142, show (fuel - 85) + 80 = ((fuel - 85) + 79) + 1 by omega, h142]
      rw [show (fuel - 85) + 79 = ((fuel - 85) + 73) + 6 by omega]
      exact rot_sum_step_143_to_149 ch locs (mkFilterHeap filtered []) hp ((fuel - 85) + 73)
    have hlocsSkipEq : setLocal locs149 12 (.i32 (UInt32.ofNat (idx + 1))) =
        rotSumLocs currC prevC rot wt (idx + 1) filtered.length locs149 := by
      funext i; unfold rotSumLocs setLocal
      by_cases hi13 : i = 13
      · subst hi13; simp [locs149, locs, rotSumLocs, setLocal]
      · by_cases hi12 : i = 12
        · subst hi12; simp [hi13]
        · by_cases hi10 : i = 10
          · subst hi10; simp [hi13, hi12, locs149, locs, rotSumLocs, setLocal]
          · by_cases hi9 : i = 9
            · subst hi9; simp [hi13, hi12, hi10, locs149, locs, rotSumLocs, setLocal]
            · by_cases hi8 : i = 8
              · subst hi8; simp [hi13, hi12, hi10, hi9, locs149, locs, rotSumLocs, setLocal]
              · by_cases hi6 : i = 6
                · subst hi6; simp [hi13, hi12, hi10, hi9, hi8, locs149, locs, rotSumLocs, setLocal]
                · by_cases hi4 : i = 4
                  · subst hi4; simp [hi13, hi12, hi10, hi9, hi8, hi6, locs149, locs, rotSumLocs, setLocal]
                  · simp [hi13, hi12, hi10, hi9, hi8, hi6, hi4]
    have hlocs149Wrap2 : locs149 =
        setLocal (setLocal locs149 12 (.i32 (UInt32.ofNat idx))) 15 (.ext (.pointerChange ch)) := by
      funext i; unfold setLocal
      by_cases hi15 : i = 15
      · subst hi15; simp [locs149, setLocal]
      · by_cases hi12 : i = 12
        · subst hi12; simp [hi15, locs149, locs, rotSumLocs, setLocal]
        · simp [hi15, hi12]
    rcases ch with ⟨cid, cpt, cpr, cppr, cpos, cppos, ccons⟩
    dsimp only [rotationAccum]
    cases cpr <;> cases cppr
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h149 : Jvm.runJvmResFast transformMidHooks ((fuel - 85) + 73)
          CustomTransformGestureDetectorKt_calculateRotation_prog 149
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 149)
          ⟨149, [], locs149, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast transformMidHooks ((fuel - 85) + 66)
          CustomTransformGestureDetectorKt_calculateRotation_prog 137
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 137)
          ⟨137, [], setLocal locs149 12 (.i32 (UInt32.ofNat idx + 1)), mkFilterHeap filtered [], hp⟩ := by
        rw [hlocs149Wrap2, show (fuel - 85) + 73 = ((fuel - 85) + 66) + 7 by omega]
        exact rot_sum_step_149_notPressed cid cpt false cpos cppos ccons (UInt32.ofNat idx) locs149
          (mkFilterHeap filtered []) hp ((fuel - 85) + 66)
      obtain ⟨endSt, hrun, hhp⟩ :=
        ih (idx + 1) rot wt locs149 ((fuel - 85) + 66) hdrop' (by omega) (by simp at hfuel; omega)
      refine ⟨endSt, ?_, hhp⟩
      rw [hpre149, h149, haddIdx, hlocsSkipEq]; exact hrun
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h149 : Jvm.runJvmResFast transformMidHooks ((fuel - 85) + 73)
          CustomTransformGestureDetectorKt_calculateRotation_prog 149
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 149)
          ⟨149, [], locs149, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast transformMidHooks ((fuel - 85) + 66)
          CustomTransformGestureDetectorKt_calculateRotation_prog 137
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 137)
          ⟨137, [], setLocal locs149 12 (.i32 (UInt32.ofNat idx + 1)), mkFilterHeap filtered [], hp⟩ := by
        rw [hlocs149Wrap2, show (fuel - 85) + 73 = ((fuel - 85) + 66) + 7 by omega]
        exact rot_sum_step_149_notPressed cid cpt true cpos cppos ccons (UInt32.ofNat idx) locs149
          (mkFilterHeap filtered []) hp ((fuel - 85) + 66)
      obtain ⟨endSt, hrun, hhp⟩ :=
        ih (idx + 1) rot wt locs149 ((fuel - 85) + 66) hdrop' (by omega) (by simp at hfuel; omega)
      refine ⟨endSt, ?_, hhp⟩
      rw [hpre149, h149, haddIdx, hlocsSkipEq]; exact hrun
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have h149 : Jvm.runJvmResFast transformMidHooks ((fuel - 85) + 73)
          CustomTransformGestureDetectorKt_calculateRotation_prog 149
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 149)
          ⟨149, [], locs149, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast transformMidHooks ((fuel - 85) + 63)
          CustomTransformGestureDetectorKt_calculateRotation_prog 137
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 137)
          ⟨137, [], setLocal locs149 12 (.i32 (UInt32.ofNat idx + 1)), mkFilterHeap filtered [], hp⟩ := by
        rw [hlocs149Wrap2, show (fuel - 85) + 73 = ((fuel - 85) + 63) + 10 by omega]
        exact rot_sum_step_149_notPrevPressed cid cpt cpos cppos ccons (UInt32.ofNat idx) locs149
          (mkFilterHeap filtered []) hp ((fuel - 85) + 63)
      obtain ⟨endSt, hrun, hhp⟩ :=
        ih (idx + 1) rot wt locs149 ((fuel - 85) + 63) hdrop' (by omega) (by simp at hfuel; omega)
      refine ⟨endSt, ?_, hhp⟩
      rw [hpre149, h149, haddIdx, hlocsSkipEq]; exact hrun
    · simp only [Bool.and_true, ↓reduceIte]
      let prevOff := hp.ops.minus cppos prevC
      let currOff := hp.ops.minus cpos currC
      let locs170 := setLocal (setLocal (setLocal (setLocal locs149
        17 (.i64 cpos)) 19 (.i64 cppos)) 21 (.i64 prevOff)) 23 (.i64 currOff)
      have hlocs149Wrap3 : locs149 =
          setLocal (setLocal (setLocal locs149 4 (.i64 currC)) 6 (.i64 prevC))
            15 (.ext (.pointerChange ⟨cid, cpt, true, true, cpos, cppos, ccons⟩)) := by
        funext i; unfold setLocal
        by_cases hi15 : i = 15
        · subst hi15; simp [locs149, setLocal]
        · by_cases hi6 : i = 6
          · subst hi6; simp [hi15, locs149, locs, rotSumLocs, setLocal]
          · by_cases hi4 : i = 4
            · subst hi4; simp [hi15, hi6, locs149, locs, rotSumLocs, setLocal]
            · simp [hi15, hi6, hi4]
      have h149 : Jvm.runJvmResFast transformMidHooks ((fuel - 85) + 73)
          CustomTransformGestureDetectorKt_calculateRotation_prog 149
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 149)
          ⟨149, [], locs149, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast transformMidHooks ((fuel - 85) + 52)
          CustomTransformGestureDetectorKt_calculateRotation_prog 170
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 170)
          ⟨170, [.i64 prevOff], locs170, mkFilterHeap filtered [], hp⟩ := by
        conv => lhs; rw [hlocs149Wrap3]
        rw [show (fuel - 85) + 73 = ((fuel - 85) + 52) + 21 by omega,
          rot_sum_step_149_bothPressed currC prevC cid cpt cpos cppos ccons locs149
            (mkFilterHeap filtered []) hp ((fuel - 85) + 52), ← hlocs149Wrap3]
      have hd170 : CustomTransformGestureDetectorKt_calculateRotation_prog.drop 170 =
          .invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "angle-k-4lQ0M" "(J)F" ::
          CustomTransformGestureDetectorKt_calculateRotation_prog.drop 171 := rfl
      have hst170 := stepInstr_call_angle 170 prevOff [] locs170 (mkFilterHeap filtered []) hp
      let prevAng := offsetAngle hp.atan2Fn prevOff
      have h170 := tr_step_invokestatic transformMidHooks ((fuel - 85) + 51)
        CustomTransformGestureDetectorKt_calculateRotation_prog 170
        "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "angle-k-4lQ0M" "(J)F"
        (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 171) [.i64 prevOff]
        locs170 (mkFilterHeap filtered []) hp ⟨171, [.f32 prevAng], locs170, mkFilterHeap filtered [], hp⟩ hst170 rfl
      let locs173 := setLocal locs170 25 (.f32 prevAng)
      have hlocs170Wrap : locs170 = setLocal locs170 23 (.i64 currOff) := by
        funext i; unfold setLocal; by_cases hi : i = 23
        · subst hi; simp [locs170, setLocal]
        · simp [hi]
      have h171 : Jvm.runJvmResFast transformMidHooks ((fuel - 85) + 51)
          CustomTransformGestureDetectorKt_calculateRotation_prog 171
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 171)
          ⟨171, [.f32 prevAng], locs170, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast transformMidHooks ((fuel - 85) + 49)
          CustomTransformGestureDetectorKt_calculateRotation_prog 173
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 173)
          ⟨173, [.i64 currOff], locs173, mkFilterHeap filtered [], hp⟩ := by
        conv => lhs; rw [hlocs170Wrap]
        rw [show (fuel - 85) + 51 = ((fuel - 85) + 49) + 2 by omega,
          rot_sum_step_171_to_173 currOff prevAng locs170 (mkFilterHeap filtered []) hp ((fuel - 85) + 49),
          ← hlocs170Wrap]
      have hd173 : CustomTransformGestureDetectorKt_calculateRotation_prog.drop 173 =
          .invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "angle-k-4lQ0M" "(J)F" ::
          CustomTransformGestureDetectorKt_calculateRotation_prog.drop 174 := rfl
      have hst173 := stepInstr_call_angle 173 currOff [] locs173 (mkFilterHeap filtered []) hp
      let currAng := offsetAngle hp.atan2Fn currOff
      have h173 := tr_step_invokestatic transformMidHooks ((fuel - 85) + 48)
        CustomTransformGestureDetectorKt_calculateRotation_prog 173
        "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "angle-k-4lQ0M" "(J)F"
        (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 174) [.i64 currOff]
        locs173 (mkFilterHeap filtered []) hp ⟨174, [.f32 currAng], locs173, mkFilterHeap filtered [], hp⟩ hst173 rfl
      let angleDiff := currAng - prevAng
      let w := hp.ops.distance (hp.ops.plus currOff prevOff) / Float32.ofBits 1073741824
      let locs186 := setLocal (setLocal (setLocal locs173 26 (.f32 currAng)) 27 (.f32 angleDiff)) 28 (.f32 w)
      have hlocs173Wrap : locs173 =
          setLocal (setLocal (setLocal locs173 21 (.i64 prevOff)) 23 (.i64 currOff)) 25 (.f32 prevAng) := by
        funext i; unfold setLocal
        by_cases hi25 : i = 25
        · subst hi25; simp [locs173, setLocal]
        · by_cases hi23 : i = 23
          · subst hi23; simp [hi25, locs173, locs170, setLocal]
          · by_cases hi21 : i = 21
            · subst hi21; simp [hi25, hi23, locs173, locs170, setLocal]
            · simp [hi25, hi23, hi21]
      have h174 : Jvm.runJvmResFast transformMidHooks ((fuel - 85) + 48)
          CustomTransformGestureDetectorKt_calculateRotation_prog 174
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 174)
          ⟨174, [.f32 currAng], locs173, mkFilterHeap filtered [], hp⟩ =
        Jvm.runJvmResFast transformMidHooks ((fuel - 85) + 36)
          CustomTransformGestureDetectorKt_calculateRotation_prog 186
          (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 186)
          ⟨186, [], locs186, mkFilterHeap filtered [], hp⟩ := by
        conv => lhs; rw [hlocs173Wrap]
        rw [show (fuel - 85) + 48 = ((fuel - 85) + 36) + 12 by omega,
          rot_sum_step_174_to_186 prevOff currOff prevAng currAng locs173
            (mkFilterHeap filtered []) hp ((fuel - 85) + 36), ← hlocs173Wrap]
      obtain ⟨d, _, hwrap⟩ := rot_wrap_step angleDiff rot wt w idx ((fuel - 85) + 6) locs186
        (by simp [locs186, locs173, locs170, locs149, locs, rotSumLocs, setLocal])
        (by simp [locs186, locs173, locs170, locs149, locs, rotSumLocs, setLocal])
        (by simp [locs186, locs173, locs170, locs149, locs, rotSumLocs, setLocal])
        rfl rfl (mkFilterHeap filtered []) hp
      have hlocsNextEq : setLocal (setLocal (setLocal locs186
          8 (.f32 (rot + wrapAngleDiff angleDiff * w))) 9 (.f32 (wt + w)))
          12 (.i32 (UInt32.ofNat (idx + 1))) =
          rotSumLocs currC prevC (rot + wrapAngleDiff angleDiff * w) (wt + w) (idx + 1) filtered.length locs186 := by
        funext i; unfold rotSumLocs setLocal
        by_cases hi13 : i = 13
        · subst hi13; simp [locs186, locs173, locs170, locs149, locs, rotSumLocs, setLocal]
        · by_cases hi12 : i = 12
          · subst hi12; simp [hi13]
          · by_cases hi10 : i = 10
            · subst hi10; simp [hi13, hi12, locs186, locs173, locs170, locs149, locs, rotSumLocs, setLocal]
            · by_cases hi9 : i = 9
              · subst hi9; simp [hi13, hi12, hi10]
              · by_cases hi8 : i = 8
                · subst hi8; simp [hi13, hi12, hi10, hi9]
                · by_cases hi6 : i = 6
                  · subst hi6; simp [hi13, hi12, hi10, hi9, hi8, locs186, locs173, locs170, locs149, locs, rotSumLocs, setLocal]
                  · by_cases hi4 : i = 4
                    · subst hi4; simp [hi13, hi12, hi10, hi9, hi8, hi6, locs186, locs173, locs170, locs149, locs, rotSumLocs, setLocal]
                    · simp [hi13, hi12, hi10, hi9, hi8, hi6, hi4]
      obtain ⟨endSt, hrun, hhp⟩ :=
        ih (idx + 1) (rot + wrapAngleDiff angleDiff * w) (wt + w) locs186 (((fuel - 85) + 6) + d)
          hdrop' (by omega) (by simp at hfuel; omega)
      refine ⟨endSt, ?_, hhp⟩
      rw [hpre149, h149, hd170, show (fuel - 85) + 52 = ((fuel - 85) + 51) + 1 by omega, h170,
        h171, hd173, show (fuel - 85) + 49 = ((fuel - 85) + 48) + 1 by omega, h173, h174,
        show (fuel - 85) + 36 = ((fuel - 85) + 6) + 30 by omega, hwrap, haddIdx, hlocsNextEq]
      exact hrun

/-! #### Top-level `calculateRotation` & `$default` -/

private theorem rot_step_0_to_24 (changes : List PointerChange) (excluded : List UInt32)
    (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded))] hp {}
    let locs24Raw := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      st0.locals 3 (.ext (.changeList changes))) 4 (.i32 0)) 5 (.ext (.changeList changes)))
      6 (.heapRef 0)) 7 (.i32 0)) 8 (.heapRef 1)
    Jvm.runJvmResFast transformMidHooks (f + 24) CustomTransformGestureDetectorKt_calculateRotation_prog 0
      CustomTransformGestureDetectorKt_calculateRotation_prog st0 =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 24
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 24)
      ⟨24, [], locs24Raw, mkFilterHeap [] changes, hp⟩ := rfl

private theorem rot_step_46_to_66 (filtered : List PointerChange) (locs : Nat → GVal)
    (hp : GestureHeap) (f : Nat) :
    let locs46' := setLocal locs 6 (.heapRef 0)
    let locs66 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs46'
      2 (.heapRef 0)) 4 (.heapRef 0)) 5 (.i32 0)) 6 (.i32 0)) 7 (.heapRef 0)) 8 (.i32 0))
      9 (.i32 0)) 10 (.i32 (UInt32.ofNat filtered.length))
    Jvm.runJvmResFast transformMidHooks (f + 20) CustomTransformGestureDetectorKt_calculateRotation_prog 46
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 46)
      ⟨46, [], locs46', mkFilterHeap filtered [], hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 66
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 66)
      ⟨66, [], locs66, mkFilterHeap filtered [], hp⟩ := rfl

private theorem rot_step_101_to_106 (ptrCnt : UInt32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs101' := setLocal locs 6 (.i32 ptrCnt)
    Jvm.runJvmResFast transformMidHooks (f + 5) CustomTransformGestureDetectorKt_calculateRotation_prog 101
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 101)
      ⟨101, [], locs101', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 106
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 106)
      ⟨106, [.i32 2, .i32 ptrCnt], setLocal locs101' 3 (.i32 ptrCnt), jh, hp⟩ := rfl

private theorem rot_step_107_to_end (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast transformMidHooks (f + 2) CustomTransformGestureDetectorKt_calculateRotation_prog 107
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 107)
      ⟨107, [], locs, jh, hp⟩ =
    some (.f32 (Float32.ofBits 0), ⟨108, [.f32 (Float32.ofBits 0)], locs, jh, hp⟩) := rfl

private theorem rot_step_109_to_114 (changes : List PointerChange) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal locs 0 (.ext (.pointerEvent changes))
    Jvm.runJvmResFast transformMidHooks (f + 5) CustomTransformGestureDetectorKt_calculateRotation_prog 109
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 109)
      ⟨109, [], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 114
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 114)
      ⟨114, [.null, .i32 1, .i32 1, .null, .ext (.pointerEvent changes)], locs', jh, hp⟩ := rfl

private theorem rot_step_115_to_121 (changes : List PointerChange) (currC : UInt64) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal locs 0 (.ext (.pointerEvent changes))
    Jvm.runJvmResFast transformMidHooks (f + 6) CustomTransformGestureDetectorKt_calculateRotation_prog 115
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 115)
      ⟨115, [.i64 currC], locs', jh, hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 121
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 121)
      ⟨121, [.null, .i32 1, .i32 0, .null, .ext (.pointerEvent changes)], setLocal locs' 4 (.i64 currC), jh, hp⟩ := rfl

private theorem rot_step_122_to_137 (filtered : List PointerChange) (prevC : UInt64) (locs : Nat → GVal)
    (hp : GestureHeap) (f : Nat) :
    let locs' := setLocal locs 2 (.heapRef 0)
    let locs137 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs'
      6 (.i64 prevC)) 8 (.f32 (Float32.ofBits 0))) 9 (.f32 (Float32.ofBits 0)))
      10 (.heapRef 0)) 11 (.i32 0)) 12 (.i32 0)) 13 (.i32 (UInt32.ofNat filtered.length))
    Jvm.runJvmResFast transformMidHooks (f + 15) CustomTransformGestureDetectorKt_calculateRotation_prog 122
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 122)
      ⟨122, [.i64 prevC], locs', mkFilterHeap filtered [], hp⟩ =
    Jvm.runJvmResFast transformMidHooks f CustomTransformGestureDetectorKt_calculateRotation_prog 137
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 137)
      ⟨137, [], locs137, mkFilterHeap filtered [], hp⟩ := rfl

private theorem calculateRotation_resFast_equiv (changes : List PointerChange) (excluded : List UInt32)
    (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
    ∃ endSt,
      Jvm.runJvmResFast transformMidHooks (155 * changes.length + 160)
        CustomTransformGestureDetectorKt_calculateRotation_prog 0
        CustomTransformGestureDetectorKt_calculateRotation_prog
        (initGestureJvmState [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded))] hp {}) =
      some (.f32 (calculateRotation hp.ops hp.atan2Fn excluded changes), endSt) ∧ endSt.heap = hp := by
  let st0 := initGestureJvmState [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded))] hp {}
  let locs24Raw := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
    st0.locals 3 (.ext (.changeList changes))) 4 (.i32 0)) 5 (.ext (.changeList changes)))
    6 (.heapRef 0)) 7 (.i32 0)) 8 (.heapRef 1)
  have hlocs24Eq : locs24Raw = rotFilterLocs changes excluded locs24Raw := by
    funext i; unfold rotFilterLocs setLocal
    by_cases hi8 : i = 8
    · subst hi8; rfl
    · by_cases hi6 : i = 6
      · subst hi6; simp [hi8, locs24Raw, setLocal]
      · by_cases hi1 : i = 1
        · subst hi1; simp [hi8, hi6, locs24Raw, st0, initGestureJvmState, Jvm.initJvmState, setLocal]
        · by_cases hi0 : i = 0
          · subst hi0; simp [hi8, hi6, hi1, locs24Raw, st0, initGestureJvmState, Jvm.initJvmState, setLocal]
          · simp [hi8, hi6, hi1, hi0]
  obtain ⟨locs46, f46, hf46, h0_46, h6_46, hrunF⟩ :=
    rot_filter_loop changes excluded hp changes [] locs24Raw (155 * changes.length + 136) (by omega)
  let filtered := filterPointerChanges excluded changes
  have hflen : filtered.length ≤ changes.length := List.length_filter_le _ _
  have hf46_ge : 36 * filtered.length + 10 + 85 * filtered.length + 60 + 20 ≤ f46 := by omega
  obtain ⟨m1, rfl⟩ := Nat.exists_eq_add_of_le' hf46_ge
  have h46Wrap : locs46 = setLocal locs46 6 (.heapRef 0) := by
    funext i; unfold setLocal; by_cases hi6 : i = 6
    · subst hi6; exact h6_46
    · simp [hi6]
  let locs66 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs46
    2 (.heapRef 0)) 4 (.heapRef 0)) 5 (.i32 0)) 6 (.i32 0)) 7 (.heapRef 0)) 8 (.i32 0))
    9 (.i32 0)) 10 (.i32 (UInt32.ofNat filtered.length))
  have h66Eq : locs66 = rotCountLocs changes 0 0 filtered.length locs66 := by
    funext i; unfold rotCountLocs setLocal
    by_cases hi10 : i = 10
    · subst hi10; rfl
    · by_cases hi9 : i = 9
      · subst hi9; simp [hi10, locs66, setLocal]
      · by_cases hi7 : i = 7
        · subst hi7; simp [hi10, hi9, locs66, setLocal]
        · by_cases hi6 : i = 6
          · subst hi6; simp [hi10, hi9, hi7, locs66, setLocal]
          · by_cases hi2 : i = 2
            · subst hi2; simp [hi10, hi9, hi7, hi6, locs66, setLocal]
            · by_cases hi0 : i = 0
              · subst hi0; simp [hi10, hi9, hi7, hi6, hi2, locs66, setLocal, h0_46]
              · simp [hi10, hi9, hi7, hi6, hi2, hi0]
  obtain ⟨locs101, f101, hf101, h0_101, h2_101, h6_101, hrunC⟩ :=
    rot_count_loop changes filtered hp (by omega) filtered 0 0 locs66
      (m1 + (36 * filtered.length + 10 + 85 * filtered.length + 60)) (by simp) (by omega) (by omega)
  let ptrCnt := countActivePointers 0 filtered
  have hf101_ge : 85 * filtered.length + 20 + 35 ≤ f101 := by omega
  obtain ⟨m2, rfl⟩ := Nat.exists_eq_add_of_le' hf101_ge
  have h101Wrap : locs101 = setLocal locs101 6 (.i32 ptrCnt) := by
    funext i; unfold setLocal; by_cases hi6 : i = 6
    · subst hi6; exact h6_101
    · simp [hi6]
  let locs106 := setLocal locs101 3 (.i32 ptrCnt)
  have hpre106 :
      Jvm.runJvmResFast transformMidHooks (155 * changes.length + 160)
        CustomTransformGestureDetectorKt_calculateRotation_prog 0
        CustomTransformGestureDetectorKt_calculateRotation_prog st0 =
      Jvm.runJvmResFast transformMidHooks (m2 + (85 * filtered.length + 20 + 30))
        CustomTransformGestureDetectorKt_calculateRotation_prog 106
        (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 106)
        ⟨106, [.i32 2, .i32 ptrCnt], locs106, mkFilterHeap filtered [], hp⟩ := by
    rw [show 155 * changes.length + 160 = (155 * changes.length + 136) + 24 by omega]
    rw [rot_step_0_to_24 changes excluded hp (155 * changes.length + 136)]
    change Jvm.runJvmResFast transformMidHooks (155 * changes.length + 136) _ 24 _
      ⟨24, [], locs24Raw, mkFilterHeap [] changes, hp⟩ = _
    rw [hlocs24Eq, hrunF]
    simp only [List.nil_append]
    rw [h46Wrap, show m1 + (36 * filtered.length + 10 + 85 * filtered.length + 60 + 20) =
      (m1 + (36 * filtered.length + 10 + 85 * filtered.length + 60)) + 20 by omega]
    rw [rot_step_46_to_66 filtered locs46 hp (m1 + (36 * filtered.length + 10 + 85 * filtered.length + 60))]
    rw [← h46Wrap]
    change Jvm.runJvmResFast transformMidHooks (m1 + (36 * filtered.length + 10 + 85 * filtered.length + 60)) _ 66 _
      ⟨66, [], locs66, mkFilterHeap filtered [], hp⟩ = _
    rw [h66Eq, hrunC]
    rw [h101Wrap, show m2 + (85 * filtered.length + 20 + 35) = (m2 + (85 * filtered.length + 20 + 30)) + 5 by omega]
    rw [rot_step_101_to_106 ptrCnt locs101 (mkFilterHeap filtered []) hp (m2 + (85 * filtered.length + 20 + 30))]
    rw [← h101Wrap]
  have hd106 : CustomTransformGestureDetectorKt_calculateRotation_prog.drop 106 =
      .if_icmpge 109 :: CustomTransformGestureDetectorKt_calculateRotation_prog.drop 107 := rfl
  have hsle2 := ui32_sle_2_eq_not_slt ptrCnt
  have h106step := step_if_icmpge_resFast transformMidHooks (m2 + (85 * filtered.length + 20 + 29))
    CustomTransformGestureDetectorKt_calculateRotation_prog 106 109
    (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 107)
    ptrCnt 2 [] locs106 (mkFilterHeap filtered []) hp
  unfold calculateRotation; dsimp only
  cases hslt : ptrCnt.toBitVec.slt 2#32
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hge2 : (2 : UInt32).toBitVec.sle ptrCnt.toBitVec = true := by rw [hsle2, hslt]; rfl
    rw [hge2] at h106step; simp only [↓reduceIte] at h106step
    have h106Wrap0 : locs106 = setLocal locs106 0 (.ext (.pointerEvent changes)) := by
      funext i; unfold setLocal; by_cases hi0 : i = 0
      · subst hi0; simp [locs106, setLocal, h0_101]
      · simp [hi0]
    have hd114 : CustomTransformGestureDetectorKt_calculateRotation_prog.drop 114 =
        .invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid$default"
          "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;ZILjava/lang/Object;)J" ::
        CustomTransformGestureDetectorKt_calculateRotation_prog.drop 115 := rfl
    have hst114 := stepInstr_call_centroid_default_empty 114 changes true [] locs106 (mkFilterHeap filtered []) hp hlen
    let currC := calculateCentroid hp.ops [] true changes
    have h114 := tr_step_invokestatic transformMidHooks (m2 + (85 * filtered.length + 20 + 23))
      CustomTransformGestureDetectorKt_calculateRotation_prog 114
      "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid$default"
      "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;ZILjava/lang/Object;)J"
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 115)
      [.null, .i32 1, .i32 1, .null, .ext (.pointerEvent changes)] locs106 (mkFilterHeap filtered []) hp
      ⟨115, [.i64 currC], locs106, mkFilterHeap filtered [], hp⟩ hst114 rfl
    let locs121 := setLocal locs106 4 (.i64 currC)
    have hd121 : CustomTransformGestureDetectorKt_calculateRotation_prog.drop 121 =
        .invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid$default"
          "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;ZILjava/lang/Object;)J" ::
        CustomTransformGestureDetectorKt_calculateRotation_prog.drop 122 := rfl
    have hst121 := stepInstr_call_centroid_default_empty 121 changes false [] locs121 (mkFilterHeap filtered []) hp hlen
    let prevC := calculateCentroid hp.ops [] false changes
    have h121 := tr_step_invokestatic transformMidHooks (m2 + (85 * filtered.length + 20 + 16))
      CustomTransformGestureDetectorKt_calculateRotation_prog 121
      "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateCentroid$default"
      "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;ZILjava/lang/Object;)J"
      (CustomTransformGestureDetectorKt_calculateRotation_prog.drop 122)
      [.null, .i32 1, .i32 0, .null, .ext (.pointerEvent changes)] locs121 (mkFilterHeap filtered []) hp
      ⟨122, [.i64 prevC], locs121, mkFilterHeap filtered [], hp⟩ hst121 rfl
    have h121Wrap2 : locs121 = setLocal locs121 2 (.heapRef 0) := by
      funext i; unfold setLocal; by_cases hi2 : i = 2
      · subst hi2; simp [locs121, locs106, setLocal, h2_101]
      · simp [hi2]
    let locs137 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs121
      6 (.i64 prevC)) 8 (.f32 (Float32.ofBits 0))) 9 (.f32 (Float32.ofBits 0)))
      10 (.heapRef 0)) 11 (.i32 0)) 12 (.i32 0)) 13 (.i32 (UInt32.ofNat filtered.length))
    have h137Eq : locs137 =
        rotSumLocs currC prevC (Float32.ofBits 0) (Float32.ofBits 0) 0 filtered.length locs137 := by
      funext i; unfold rotSumLocs setLocal
      by_cases hi13 : i = 13
      · subst hi13; rfl
      · by_cases hi12 : i = 12
        · subst hi12; simp [hi13, locs137, setLocal]
        · by_cases hi10 : i = 10
          · subst hi10; simp [hi13, hi12, locs137, setLocal]
          · by_cases hi9 : i = 9
            · subst hi9; simp [hi13, hi12, hi10, locs137, setLocal]
            · by_cases hi8 : i = 8
              · subst hi8; simp [hi13, hi12, hi10, hi9, locs137, setLocal]
              · by_cases hi6 : i = 6
                · subst hi6; simp [hi13, hi12, hi10, hi9, hi8, locs137, setLocal]
                · by_cases hi4 : i = 4
                  · subst hi4; simp [hi13, hi12, hi10, hi9, hi8, hi6, locs137, locs121, setLocal]
                  · simp [hi13, hi12, hi10, hi9, hi8, hi6, hi4]
    obtain ⟨endSt, hsum, hhp⟩ :=
      rot_sum_loop filtered currC prevC hp (by omega) filtered 0 (Float32.ofBits 0) (Float32.ofBits 0)
        locs137 (m2 + (85 * filtered.length + 20 + 1)) (by simp) (by omega) (by omega)
    refine ⟨endSt, ?_, hhp⟩
    rw [hpre106, hd106, show m2 + (85 * filtered.length + 20 + 30) = (m2 + (85 * filtered.length + 20 + 29)) + 1 by omega,
      h106step]
    rw [h106Wrap0, show m2 + (85 * filtered.length + 20 + 29) = (m2 + (85 * filtered.length + 20 + 24)) + 5 by omega,
      rot_step_109_to_114 changes locs106 (mkFilterHeap filtered []) hp (m2 + (85 * filtered.length + 20 + 24)),
      ← h106Wrap0]
    rw [hd114, show m2 + (85 * filtered.length + 20 + 24) = (m2 + (85 * filtered.length + 20 + 23)) + 1 by omega, h114]
    rw [h106Wrap0, show m2 + (85 * filtered.length + 20 + 23) = (m2 + (85 * filtered.length + 20 + 17)) + 6 by omega,
      rot_step_115_to_121 changes currC locs106 (mkFilterHeap filtered []) hp (m2 + (85 * filtered.length + 20 + 17)),
      ← h106Wrap0]
    rw [hd121, show m2 + (85 * filtered.length + 20 + 17) = (m2 + (85 * filtered.length + 20 + 16)) + 1 by omega, h121]
    rw [h121Wrap2, show m2 + (85 * filtered.length + 20 + 16) = (m2 + (85 * filtered.length + 20 + 1)) + 15 by omega,
      rot_step_122_to_137 filtered prevC locs121 hp (m2 + (85 * filtered.length + 20 + 1)), ← h121Wrap2]
    change Jvm.runJvmResFast transformMidHooks (m2 + (85 * filtered.length + 20 + 1)) _ 137 _
      ⟨137, [], locs137, mkFilterHeap filtered [], hp⟩ = _
    rw [h137Eq]
    exact hsum
  · simp only [↓reduceIte]
    have hge2 : (2 : UInt32).toBitVec.sle ptrCnt.toBitVec = false := by rw [hsle2, hslt]; rfl
    rw [hge2] at h106step; simp only [Bool.false_eq_true, ↓reduceIte] at h106step
    refine ⟨⟨108, [.f32 (Float32.ofBits 0)], locs106, mkFilterHeap filtered [], hp⟩, ?_, rfl⟩
    rw [hpre106, hd106, show m2 + (85 * filtered.length + 20 + 30) = (m2 + (85 * filtered.length + 20 + 29)) + 1 by omega,
      h106step, show m2 + (85 * filtered.length + 20 + 29) = (m2 + (85 * filtered.length + 20 + 27)) + 2 by omega]
    exact rot_step_107_to_end locs106 (mkFilterHeap filtered []) hp (m2 + (85 * filtered.length + 20 + 27))

theorem customTransform_calculateRotation_equiv (changes : List PointerChange) (excluded : List UInt32)
    (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
    Jvm.runJvm transformMidHooks (155 * changes.length + 160)
      CustomTransformGestureDetectorKt_calculateRotation_prog
      (initGestureJvmState [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded))] hp {}) =
      some (.f32 (calculateRotation hp.ops hp.atan2Fn excluded changes)) := by
  obtain ⟨endSt, hrun, _⟩ := calculateRotation_resFast_equiv changes excluded hp hlen
  exact runJvm_of_resFast_exists transformMidHooks trMid_hiteZ trMid_hiteNZ _ _ _ _ rfl ⟨endSt, hrun⟩

private theorem rotDef_step_0_to_8_false (changes : List PointerChange) (excluded : List UInt32)
    (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState
      [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)), (2, .i32 0), (3, .null)] hp {}
    Jvm.runJvmResFast transformHooks (f + 6) CustomTransformGestureDetectorKt_calculateRotation_default_prog 0
      CustomTransformGestureDetectorKt_calculateRotation_default_prog st0 =
    Jvm.runJvmResFast transformHooks f CustomTransformGestureDetectorKt_calculateRotation_default_prog 8
      (CustomTransformGestureDetectorKt_calculateRotation_default_prog.drop 8)
      ⟨8, [.ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)], st0.locals, {}, hp⟩ := rfl

private theorem rotDef_step_0_to_8_true (changes : List PointerChange) (excluded : List UInt32)
    (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState
      [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)), (2, .i32 1), (3, .null)] hp {}
    let locs8 := setLocal st0.locals 1 (.ext (.pointerTypeSet []))
    Jvm.runJvmResFast transformHooks (f + 8) CustomTransformGestureDetectorKt_calculateRotation_default_prog 0
      CustomTransformGestureDetectorKt_calculateRotation_default_prog st0 =
    Jvm.runJvmResFast transformHooks f CustomTransformGestureDetectorKt_calculateRotation_default_prog 8
      (CustomTransformGestureDetectorKt_calculateRotation_default_prog.drop 8)
      ⟨8, [.ext (.pointerTypeSet []), .ext (.pointerEvent changes)], locs8, {}, hp⟩ := rfl

theorem customTransform_calculateRotation_default_equiv (changes : List PointerChange) (excluded : List UInt32)
    (useDefault : Bool) (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
    let mask : UInt32 := if useDefault then 1 else 0
    let effExcl := if useDefault then [] else excluded
    Jvm.runJvm transformHooks 20 CustomTransformGestureDetectorKt_calculateRotation_default_prog
      (initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
         (2, .i32 mask), (3, .null)] hp {}) =
      some (.f32 (calculateRotation hp.ops hp.atan2Fn effExcl changes)) := by
  have hd8 : CustomTransformGestureDetectorKt_calculateRotation_default_prog.drop 8 =
      .invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateRotation"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)F" ::
      CustomTransformGestureDetectorKt_calculateRotation_default_prog.drop 9 := rfl
  have hd9 : CustomTransformGestureDetectorKt_calculateRotation_default_prog.drop 9 = [.freturn] := rfl
  have hfast : ∃ endSt,
      Jvm.runJvmResFast transformHooks 20 CustomTransformGestureDetectorKt_calculateRotation_default_prog 0
        CustomTransformGestureDetectorKt_calculateRotation_default_prog
        (initGestureJvmState
          [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
           (2, .i32 (if useDefault then 1 else 0)), (3, .null)] hp {}) =
      some (.f32 (calculateRotation hp.ops hp.atan2Fn (if useDefault then [] else excluded) changes), endSt) := by
    cases useDefault
    · obtain ⟨endSt, hrun, _⟩ := calculateRotation_resFast_equiv changes excluded hp hlen
      let st0 := initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)), (2, .i32 0), (3, .null)] hp {}
      have hpre := rotDef_step_0_to_8_false changes excluded hp 14
      have hst : Jvm.stepInstr transformHooks
          (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateRotation"
            "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)F")
          ⟨8, [.ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)], st0.locals, {}, hp⟩ =
        .inl (some ⟨9, [.f32 (calculateRotation hp.ops hp.atan2Fn excluded changes)], st0.locals, {}, endSt.heap⟩) := by
        rw [tr_step_rot_raw]; dsimp only [eventChangesLen]; rw [hrun]
      have h8 := tr_step_invokestatic transformHooks 13 CustomTransformGestureDetectorKt_calculateRotation_default_prog 8
        "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateRotation"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)F"
        (CustomTransformGestureDetectorKt_calculateRotation_default_prog.drop 9)
        [.ext (.pointerTypeSet excluded), .ext (.pointerEvent changes)] st0.locals {} hp _ hst rfl
      have h9 := step_freturn_resFast transformHooks 12 CustomTransformGestureDetectorKt_calculateRotation_default_prog 9
        [] (calculateRotation hp.ops hp.atan2Fn excluded changes) [] st0.locals {} endSt.heap
      exact ⟨_, by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hpre, hd8, h8, hd9, h9]⟩
    · obtain ⟨endSt, hrun, _⟩ := calculateRotation_resFast_equiv changes [] hp hlen
      let st0 := initGestureJvmState
        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)), (2, .i32 1), (3, .null)] hp {}
      let locs8 := setLocal st0.locals 1 (.ext (.pointerTypeSet []))
      have hpre := rotDef_step_0_to_8_true changes excluded hp 12
      have hst : Jvm.stepInstr transformHooks
          (.invokestatic "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateRotation"
            "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)F")
          ⟨8, [.ext (.pointerTypeSet []), .ext (.pointerEvent changes)], locs8, {}, hp⟩ =
        .inl (some ⟨9, [.f32 (calculateRotation hp.ops hp.atan2Fn [] changes)], locs8, {}, endSt.heap⟩) := by
        rw [tr_step_rot_raw]; dsimp only [eventChangesLen]; rw [hrun]
      have h8 := tr_step_invokestatic transformHooks 11 CustomTransformGestureDetectorKt_calculateRotation_default_prog 8
        "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" "calculateRotation"
        "(Landroidx/compose/ui/input/pointer/PointerEvent;Ljava/util/Set;)F"
        (CustomTransformGestureDetectorKt_calculateRotation_default_prog.drop 9)
        [.ext (.pointerTypeSet []), .ext (.pointerEvent changes)] locs8 {} hp _ hst rfl
      have h9 := step_freturn_resFast transformHooks 10 CustomTransformGestureDetectorKt_calculateRotation_default_prog 9
        [] (calculateRotation hp.ops hp.atan2Fn [] changes) [] locs8 {} endSt.heap
      exact ⟨_, by simp only [↓reduceIte]; rw [hpre, hd8, h8, hd9, h9]⟩
  exact runJvm_of_resFast_exists transformHooks tr_hiteZ tr_hiteNZ _ _ _ _ rfl hfast

end UiCommon.KotlinJvmVerification

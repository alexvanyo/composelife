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
import proofs.KotlinJvmEquiv.TouchSlop

namespace UiCommon.KotlinJvmVerification

open UiCommon.GestureUtilJvmSemantics
open UiCommon.KotlinJvmBytecode
open UiCommon.GestureAndUtilModel

set_option maxRecDepth 8000

/-! ### `CustomDragGestureDetectorKt` (11 methods) -/

private theorem pointerSlop_step_0_to_4 (ratio : Float32) (pointerType : UInt32)
    (hp : GestureHeap) (f : Nat) :
    let jh : Jvm.JvmHeap GestureExt :=
      { statics := [("com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt",
          "mouseToTouchSlopRatio", .f32 ratio)] }
    let st0 := initGestureJvmState [(0, .ext .viewConfig), (1, .i32 pointerType)] hp jh
    Jvm.runJvmResFast gestureBaseHooks (f + 4) CustomDragGestureDetectorKt_pointerSlop_prog 0
      CustomDragGestureDetectorKt_pointerSlop_prog st0 =
    Jvm.runJvmResFast gestureBaseHooks f CustomDragGestureDetectorKt_pointerSlop_prog 4
      (CustomDragGestureDetectorKt_pointerSlop_prog.drop 4)
      ⟨4, [.bool (pointerType == hp.mouseType)], st0.locals, jh, hp⟩ := rfl

private theorem pointerSlop_resFast_equiv (ratio : Float32) (pointerType : UInt32) (hp : GestureHeap) :
    let jh : Jvm.JvmHeap GestureExt :=
      { statics := [("com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt",
          "mouseToTouchSlopRatio", .f32 ratio)] }
    ∃ endSt,
      Jvm.runJvmResFast gestureBaseHooks 25 CustomDragGestureDetectorKt_pointerSlop_prog 0
        CustomDragGestureDetectorKt_pointerSlop_prog
        (initGestureJvmState [(0, .ext .viewConfig), (1, .i32 pointerType)] hp jh) =
      some (.f32 (pointerSlop hp.viewTouchSlop ratio hp.mouseType pointerType), endSt) ∧
      endSt.jvmHeap = jh ∧ endSt.heap = hp := by
  let jh : Jvm.JvmHeap GestureExt :=
    { statics := [("com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt",
        "mouseToTouchSlopRatio", .f32 ratio)] }
  let st0 := initGestureJvmState [(0, .ext .viewConfig), (1, .i32 pointerType)] hp jh
  have h0 := pointerSlop_step_0_to_4 ratio pointerType hp 21
  unfold pointerSlop
  cases h : (pointerType == hp.mouseType)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h4 : Jvm.runJvmResFast gestureBaseHooks 21 CustomDragGestureDetectorKt_pointerSlop_prog 4
        (CustomDragGestureDetectorKt_pointerSlop_prog.drop 4)
        ⟨4, [.bool false], st0.locals, jh, hp⟩ =
      some (.f32 hp.viewTouchSlop, ⟨12, [.f32 hp.viewTouchSlop], st0.locals, jh, hp⟩) := rfl
    exact ⟨_, by rw [h0, h, h4], rfl, rfl⟩
  · simp only [↓reduceIte]
    have h4 : Jvm.runJvmResFast gestureBaseHooks 21 CustomDragGestureDetectorKt_pointerSlop_prog 4
        (CustomDragGestureDetectorKt_pointerSlop_prog.drop 4)
        ⟨4, [.bool true], st0.locals, jh, hp⟩ =
      some (.f32 (hp.viewTouchSlop * ratio),
        ⟨12, [.f32 (hp.viewTouchSlop * ratio)], st0.locals, jh, hp⟩) := rfl
    exact ⟨_, by rw [h0, h, h4], rfl, rfl⟩

private theorem dragLeaf_step_pointerSlop_raw (pc : Nat) (pt : UInt32) (vc : GVal) (stk : List GVal)
    (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.stepInstr dragLeafHooks
      (.invokestatic "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt" "pointerSlop-E8SPZFQ"
        "(Landroidx/compose/ui/platform/ViewConfiguration;I)F")
      ⟨pc, .i32 pt :: vc :: stk, locs, jh, hp⟩ =
    match Jvm.runJvmResFast gestureBaseHooks 25 CustomDragGestureDetectorKt_pointerSlop_prog 0
        CustomDragGestureDetectorKt_pointerSlop_prog (initGestureJvmState [(0, vc), (1, .i32 pt)] hp jh) with
    | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: stk, locs, eSt.jvmHeap, eSt.heap⟩)
    | none => .inr none := rfl

private theorem accessPointerSlop_step_0_to_2 (ratio : Float32) (pointerType : UInt32) (hp : GestureHeap) (f : Nat) :
    let jh : Jvm.JvmHeap GestureExt :=
      { statics := [("com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt",
          "mouseToTouchSlopRatio", .f32 ratio)] }
    let st0 := initGestureJvmState [(0, .ext .viewConfig), (1, .i32 pointerType)] hp jh
    Jvm.runJvmValFast dragLeafHooks (f + 2) CustomDragGestureDetectorKt_access_pointerSlop_prog 0
      CustomDragGestureDetectorKt_access_pointerSlop_prog st0 =
    Jvm.runJvmValFast dragLeafHooks f CustomDragGestureDetectorKt_access_pointerSlop_prog 2
      (CustomDragGestureDetectorKt_access_pointerSlop_prog.drop 2)
      ⟨2, [.i32 pointerType, .ext .viewConfig], st0.locals, jh, hp⟩ := rfl

theorem customDrag_clinit_and_pointerSlop_equiv (pointerType : UInt32) (hp : GestureHeap) :
    (∃ endSt,
      Jvm.runJvmRes gestureBaseHooks 40 CustomDragGestureDetectorKt_clinit_prog
        (initGestureJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt"
        "mouseToTouchSlopRatio" = some (.f32 mouseSlopRatio)) ∧
    let jh : Jvm.JvmHeap GestureExt :=
      { statics := [("com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt",
          "mouseToTouchSlopRatio", .f32 mouseSlopRatio)] }
    Jvm.runJvm gestureBaseHooks 25 CustomDragGestureDetectorKt_pointerSlop_prog
      (initGestureJvmState [(0, .ext .viewConfig), (1, .i32 pointerType)] hp jh) =
      some (.f32 (pointerSlop hp.viewTouchSlop mouseSlopRatio hp.mouseType pointerType)) ∧
    Jvm.runJvm dragLeafHooks 15 CustomDragGestureDetectorKt_access_pointerSlop_prog
      (initGestureJvmState [(0, .ext .viewConfig), (1, .i32 pointerType)] hp jh) =
      some (.f32 (pointerSlop hp.viewTouchSlop mouseSlopRatio hp.mouseType pointerType)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hcl : ∃ endSt,
        Jvm.runJvmResFast gestureBaseHooks 40 CustomDragGestureDetectorKt_clinit_prog 0
          CustomDragGestureDetectorKt_clinit_prog (initGestureJvmState [] hp {}) = some (.unit, endSt) ∧
        endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt"
          "mouseToTouchSlopRatio" = some (.f32 mouseSlopRatio) := ⟨_, rfl, rfl⟩
    obtain ⟨endSt, hrun, hst⟩ := hcl
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hrun, hst⟩
  · obtain ⟨endSt, hrun, _, _⟩ := pointerSlop_resFast_equiv mouseSlopRatio pointerType hp
    have hres := Jvm.runJvmRes_of_runJvmResFast0 gestureBaseHooks _ _ _ _ rfl hrun
    rw [Jvm.runJvm_eq_runJvmRes gestureBaseHooks dragLeaf_hiteZ dragLeaf_hiteNZ, hres]; rfl
  · obtain ⟨endSt, hrun, _, _⟩ := pointerSlop_resFast_equiv mouseSlopRatio pointerType hp
    apply Jvm.runJvm_of_runJvmValFast0 dragLeafHooks dragLeaf_hiteZ dragLeaf_hiteNZ _ _ _ _ rfl
    let jh : Jvm.JvmHeap GestureExt :=
      { statics := [("com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt",
          "mouseToTouchSlopRatio", .f32 mouseSlopRatio)] }
    let st0 := initGestureJvmState [(0, .ext .viewConfig), (1, .i32 pointerType)] hp jh
    have h0 := accessPointerSlop_step_0_to_2 mouseSlopRatio pointerType hp 13
    have hd2 : CustomDragGestureDetectorKt_access_pointerSlop_prog.drop 2 =
        .invokestatic "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt" "pointerSlop-E8SPZFQ"
          "(Landroidx/compose/ui/platform/ViewConfiguration;I)F" ::
        CustomDragGestureDetectorKt_access_pointerSlop_prog.drop 3 := rfl
    have hst : Jvm.stepInstr dragLeafHooks
        (.invokestatic "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt" "pointerSlop-E8SPZFQ"
          "(Landroidx/compose/ui/platform/ViewConfiguration;I)F")
        ⟨2, [.i32 pointerType, .ext .viewConfig], st0.locals, jh, hp⟩ =
        .inl (some ⟨3, [.f32 (pointerSlop hp.viewTouchSlop mouseSlopRatio hp.mouseType pointerType)],
          st0.locals, endSt.jvmHeap, endSt.heap⟩) := by
      rw [dragLeaf_step_pointerSlop_raw, hrun]
    rw [h0, hd2]
    conv => lhs; unfold Jvm.runJvmValFast
    simp only [Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte]
    rw [hst]; rfl

theorem customDrag_detect_and_lambdas_equiv (suspend : Bool) (useDefaults : Bool) :
    let hp : GestureHeap := { suspendAwait := suspend }
    let expected : GVal := if suspend then .ext .coroutineSuspended else .ext .unitObj
    let defMask : UInt32 := if useDefaults then 15 else 0
    Jvm.runJvm dragLeafHooks 5 CustomDragGestureDetectorKt_detectDragGestures_lambda_0_prog
      (initGestureJvmState [(0, .ext (.boxedOffset 0))] hp {}) = some (.ext .unitObj) ∧
    Jvm.runJvm dragLeafHooks 5 CustomDragGestureDetectorKt_detectDragGestures_lambda_1_prog
      (initGestureJvmState [] hp {}) = some (.ext .unitObj) ∧
    Jvm.runJvm dragLeafHooks 5 CustomDragGestureDetectorKt_detectDragGestures_lambda_2_prog
      (initGestureJvmState [] hp {}) = some (.ext .unitObj) ∧
    Jvm.runJvm dragLeafHooks 35 CustomDragGestureDetectorKt_detectDragGestures_prog
      (initGestureJvmState
        [(0, .ext (.pointerInputScope 0)), (1, .ext (.pointerTypeSet [])),
         (2, .ext (.lambda "s")), (3, .ext (.lambda "e")), (4, .ext (.lambda "c")),
         (5, .ext (.lambda "d")), (6, .ext (.continuation 0))] hp {}) = some expected ∧
    Jvm.runJvm dragLeafHooks 50 CustomDragGestureDetectorKt_detectDragGestures_default_prog
      (initGestureJvmState
        [(0, .ext (.pointerInputScope 0)), (1, .ext (.pointerTypeSet [1])),
         (2, .ext (.lambda "s")), (3, .ext (.lambda "e")), (4, .ext (.lambda "c")),
         (5, .ext (.lambda "d")), (6, .ext (.continuation 0)), (7, .i32 defMask), (8, .null)] hp {}) =
      some expected := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · cases suspend <;> rfl
  · cases useDefaults <;> cases suspend <;> rfl

/-- Universal loop-induction equivalence of `PointerEvent.isPointerUp(pointerId)` over arbitrary pointer lists. -/
private def isPtrUpLocs (changes : List PointerChange) (pid : UInt64) (idx : Nat) (extra : Nat → GVal) :
    Nat → GVal :=
  setLocal (setLocal (setLocal (setLocal extra 1 (.i64 pid)) 5 (.ext (.changeList changes)))
    7 (.i32 (UInt32.ofNat idx))) 8 (.i32 (UInt32.ofNat changes.length))

private theorem isPtrUp_ui32_sle_false {a b : Nat} (ha : a < b) (hb : b < 2 ^ 31) :
    (UInt32.ofNat b).toBitVec.sle (UInt32.ofNat a).toBitVec = false := by
  rw [BitVec.sle_eq_decide]
  have hlt : (UInt32.ofNat a).toBitVec.slt (UInt32.ofNat b).toBitVec = true := by
    rw [BitVec.slt_eq_ult]
    have hm1 : (UInt32.ofNat a).toBitVec.msb = false := by
      rw [BitVec.msb_eq_toNat]; simp [Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega)]; omega
    have hm2 : (UInt32.ofNat b).toBitVec.msb = false := by
      rw [BitVec.msb_eq_toNat]; simp [Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]; omega
    simp [hm1, hm2, BitVec.ult, Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega), ha]
  rw [BitVec.slt_eq_decide] at hlt
  simp only [decide_eq_true_eq] at hlt
  simp only [decide_eq_false_iff_not]
  omega

private theorem valFast_step_if_icmpge (prog : List JvmInstr) (pc target f : Nat)
    (rest : List JvmInstr) (a b : UInt32) (stk : List GVal) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.runJvmValFast gestureBaseHooks (f + 1) prog pc (.if_icmpge target :: rest)
      ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
    if b.toBitVec.sle a.toBitVec then
      Jvm.runJvmValFast gestureBaseHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
    else
      Jvm.runJvmValFast gestureBaseHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmValFast
  dsimp only [Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, ↓reduceIte]
  cases b.toBitVec.sle a.toBitVec <;> rfl

private theorem valFast_step_invokeinterface (prog : List JvmInstr) (pc f : Nat)
    (cls name desc : String) (rest : List JvmInstr)
    (stk : List GVal) (locs : Nat → GVal) (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap)
    (st' : Jvm.JvmState GestureExt GestureHeap)
    (hstep : Jvm.stepInstr gestureBaseHooks (.invokeinterface cls name desc) ⟨pc, stk, locs, jh, hp⟩ =
      .inl (some st'))
    (hpc' : st'.pc = pc + 1) :
    Jvm.runJvmValFast gestureBaseHooks (f + 1) prog pc (.invokeinterface cls name desc :: rest)
      ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmValFast gestureBaseHooks f prog (pc + 1) rest st' := by
  conv => lhs; unfold Jvm.runJvmValFast
  simp only [Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte]
  rw [hstep]
  dsimp only
  simp only [hpc', ↓reduceIte]

private theorem isPtrUp_step_18_to_20 (changes : List PointerChange) (pid : UInt64) (idx : Nat)
    (extra : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmValFast gestureBaseHooks (f + 2) CustomDragGestureDetectorKt_isPointerUp_prog 18
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 18)
      ⟨18, [], isPtrUpLocs changes pid idx extra, {}, hp⟩ =
    Jvm.runJvmValFast gestureBaseHooks f CustomDragGestureDetectorKt_isPointerUp_prog 20
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 20)
      ⟨20, [.i32 (UInt32.ofNat changes.length), .i32 (UInt32.ofNat idx)],
        isPtrUpLocs changes pid idx extra, {}, hp⟩ := rfl

private theorem isPtrUp_step_44_to_end (locs : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmValFast gestureBaseHooks (f + 12) CustomDragGestureDetectorKt_isPointerUp_prog 44
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 44)
      ⟨44, [], locs, {}, hp⟩ = some (.i32 1) := rfl

private theorem isPtrUp_step_21_to_23 (changes : List PointerChange) (pid : UInt64) (idx : Nat)
    (extra : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmValFast gestureBaseHooks (f + 2) CustomDragGestureDetectorKt_isPointerUp_prog 21
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 21)
      ⟨21, [], isPtrUpLocs changes pid idx extra, {}, hp⟩ =
    Jvm.runJvmValFast gestureBaseHooks f CustomDragGestureDetectorKt_isPointerUp_prog 23
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 23)
      ⟨23, [.i32 (UInt32.ofNat idx), .ext (.changeList changes)],
        isPtrUpLocs changes pid idx extra, {}, hp⟩ := rfl

private theorem isPtrUp_step_24_to_38 (changes : List PointerChange) (pid : UInt64) (idx : Nat)
    (extra : Nat → GVal) (hp : GestureHeap) (cid : UInt64) (cpt : UInt32) (cpr cppr : Bool)
    (cpos cppos : UInt64) (ccons : Bool) (f : Nat) :
    let ch : PointerChange := ⟨cid, cpt, cpr, cppr, cpos, cppos, ccons⟩
    let locs38 := setLocal (setLocal (setLocal (setLocal (setLocal (isPtrUpLocs changes pid idx extra)
      9 (.ext (.pointerChange ch))) 10 (.ext (.pointerChange ch))) 11 (.i32 0))
      12 (.ext (.pointerChange ch))) 13 (.i32 0)
    Jvm.runJvmValFast gestureBaseHooks (f + 14) CustomDragGestureDetectorKt_isPointerUp_prog 24
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 24)
      ⟨24, [.ext (.pointerChange ch)], isPtrUpLocs changes pid idx extra, {}, hp⟩ =
    Jvm.runJvmValFast gestureBaseHooks f CustomDragGestureDetectorKt_isPointerUp_prog 38
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 38)
      ⟨38, [.bool (cid == pid)], locs38, {}, hp⟩ := rfl

private theorem isPtrUp_step_38_true_to_46 (ch : PointerChange) (locs : Nat → GVal)
    (hp : GestureHeap) (f : Nat) (h10 : locs 10 = .ext (.pointerChange ch)) :
    Jvm.runJvmValFast gestureBaseHooks (f + 3) CustomDragGestureDetectorKt_isPointerUp_prog 38
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 38)
      ⟨38, [.bool true], locs, {}, hp⟩ =
    Jvm.runJvmValFast gestureBaseHooks f CustomDragGestureDetectorKt_isPointerUp_prog 46
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 46)
      ⟨46, [.ext (.pointerChange ch)], locs, {}, hp⟩ := by
  have h38_39 : Jvm.runJvmValFast gestureBaseHooks (f + 3) CustomDragGestureDetectorKt_isPointerUp_prog 38
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 38)
      ⟨38, [.bool true], locs, {}, hp⟩ =
    Jvm.runJvmValFast gestureBaseHooks (f + 2) CustomDragGestureDetectorKt_isPointerUp_prog 39
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 39)
      ⟨39, [], locs, {}, hp⟩ := rfl
  have h39_46 : Jvm.runJvmValFast gestureBaseHooks (f + 2) CustomDragGestureDetectorKt_isPointerUp_prog 39
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 39)
      ⟨39, [], locs, {}, hp⟩ =
    Jvm.runJvmValFast gestureBaseHooks f CustomDragGestureDetectorKt_isPointerUp_prog 46
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 46)
      ⟨46, [locs 10], locs, {}, hp⟩ := rfl
  rw [h38_39, h39_46, h10]

private theorem isPtrUp_step_46_to_end (cid : UInt64) (cpt : UInt32) (cpr cppr : Bool)
    (cpos cppos : UInt64) (ccons : Bool) (locs : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmValFast gestureBaseHooks (f + 12) CustomDragGestureDetectorKt_isPointerUp_prog 46
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 46)
      ⟨46, [.ext (.pointerChange ⟨cid, cpt, cpr, cppr, cpos, cppos, ccons⟩)], locs, {}, hp⟩ =
    some (.i32 (if !cpr then 1 else 0)) := by
  cases cpr <;> rfl

private theorem isPtrUp_step_38_false (base : Nat → GVal) (idx : UInt32) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmValFast gestureBaseHooks (f + 4) CustomDragGestureDetectorKt_isPointerUp_prog 38
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 38)
      ⟨38, [.bool false], setLocal base 7 (.i32 idx), {}, hp⟩ =
    Jvm.runJvmValFast gestureBaseHooks f CustomDragGestureDetectorKt_isPointerUp_prog 18
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 18)
      ⟨18, [], setLocal (setLocal base 7 (.i32 idx)) 7 (.i32 (idx + 1)), {}, hp⟩ := rfl

private theorem isPtrUp_loop_equiv (changes : List PointerChange) (pid : UInt64) (hp : GestureHeap)
    (hlen : changes.length < 2 ^ 31) :
    ∀ (rem : List PointerChange) (idx : Nat) (extra : Nat → GVal) (fuel : Nat),
      changes.drop idx = rem →
      idx ≤ changes.length →
      28 * rem.length + 20 ≤ fuel →
      Jvm.runJvmValFast gestureBaseHooks fuel CustomDragGestureDetectorKt_isPointerUp_prog 18
        (CustomDragGestureDetectorKt_isPointerUp_prog.drop 18)
        ⟨18, [], isPtrUpLocs changes pid idx extra, {}, hp⟩ =
        some (.i32 (if isPointerUp rem pid then 1 else 0)) := by
  intro rem
  induction rem with
  | nil =>
    intro idx extra fuel hdrop hle hfuel
    have hidx : idx = changes.length := by
      have := congrArg List.length hdrop; simp at this; omega
    subst hidx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    have h1 := isPtrUp_step_18_to_20 changes pid changes.length extra hp (m + 18)
    rw [show m + 20 = (m + 18) + 2 by omega, h1]
    have hd20 : CustomDragGestureDetectorKt_isPointerUp_prog.drop 20 =
        .if_icmpge 44 :: CustomDragGestureDetectorKt_isPointerUp_prog.drop 21 := rfl
    rw [hd20]
    have hsle : (UInt32.ofNat changes.length).toBitVec.sle (UInt32.ofNat changes.length).toBitVec = true := by
      simp [BitVec.sle_eq_decide]
    have h20 := valFast_step_if_icmpge CustomDragGestureDetectorKt_isPointerUp_prog 20 44 (m + 17)
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 21)
      (UInt32.ofNat changes.length) (UInt32.ofNat changes.length) []
      (isPtrUpLocs changes pid changes.length extra) {} hp
    rw [hsle] at h20
    simp only [↓reduceIte] at h20
    rw [show m + 18 = (m + 17) + 1 by omega, h20]
    rw [show m + 17 = (m + 5) + 12 by omega]
    exact isPtrUp_step_44_to_end (isPtrUpLocs changes pid changes.length extra) hp (m + 5)
  | cons ch rest ih =>
    intro idx extra fuel hdrop hle hfuel
    have hlt : idx < changes.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hget : changes[idx]? = some ch := by
      have h1 : (changes.drop idx)[0]? = some ch := by rw [hdrop]; rfl
      simpa using h1
    have hidxNat : (UInt32.ofNat idx).toNat = idx := by
      simp [Nat.mod_eq_of_lt (show idx < 2 ^ 32 by omega)]
    have hdrop' : changes.drop (idx + 1) = rest := by
      have h1 : changes.drop (idx + 1) = (changes.drop idx).tail := by rw [← List.drop_drop, List.drop_one]
      rw [h1, hdrop]; rfl
    have hsle := isPtrUp_ui32_sle_false hlt hlen
    have hsplit : fuel = ((fuel - 26) + 24) + 2 := by simp at hfuel; omega
    rw [hsplit, isPtrUp_step_18_to_20]
    have hd20 : CustomDragGestureDetectorKt_isPointerUp_prog.drop 20 =
        .if_icmpge 44 :: CustomDragGestureDetectorKt_isPointerUp_prog.drop 21 := rfl
    rw [hd20]
    have h20 := valFast_step_if_icmpge CustomDragGestureDetectorKt_isPointerUp_prog 20 44 ((fuel - 26) + 23)
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 21)
      (UInt32.ofNat idx) (UInt32.ofNat changes.length) []
      (isPtrUpLocs changes pid idx extra) {} hp
    rw [hsle] at h20
    simp only [Bool.false_eq_true, ↓reduceIte] at h20
    rw [show (fuel - 26) + 24 = ((fuel - 26) + 23) + 1 by omega, h20]
    rw [show (fuel - 26) + 23 = ((fuel - 26) + 21) + 2 by omega, isPtrUp_step_21_to_23]
    have hd23 : CustomDragGestureDetectorKt_isPointerUp_prog.drop 23 =
        .invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;" ::
          CustomDragGestureDetectorKt_isPointerUp_prog.drop 24 := rfl
    rw [hd23]
    have hst23 : Jvm.stepInstr gestureBaseHooks (.invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;")
        ⟨23, [.i32 (UInt32.ofNat idx), .ext (.changeList changes)],
          isPtrUpLocs changes pid idx extra, {}, hp⟩ =
        match changes[(UInt32.ofNat idx).toNat]? with
        | some ch' => .inl (some ⟨24, [.ext (.pointerChange ch')], isPtrUpLocs changes pid idx extra, {}, hp⟩)
        | none => .inr none := rfl
    rw [hidxNat, hget] at hst23
    have h23 := valFast_step_invokeinterface CustomDragGestureDetectorKt_isPointerUp_prog 23 ((fuel - 26) + 20)
      "java/util/List" "get" "(I)Ljava/lang/Object;"
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 24)
      [.i32 (UInt32.ofNat idx), .ext (.changeList changes)]
      (isPtrUpLocs changes pid idx extra) {} hp
      ⟨24, [.ext (.pointerChange ch)], isPtrUpLocs changes pid idx extra, {}, hp⟩
      hst23 rfl
    rw [show (fuel - 26) + 21 = ((fuel - 26) + 20) + 1 by omega, h23]
    rcases ch with ⟨cid, cpt, cpr, cppr, cpos, cppos, ccons⟩
    let ch : PointerChange := ⟨cid, cpt, cpr, cppr, cpos, cppos, ccons⟩
    let locs38 := setLocal (setLocal (setLocal (setLocal (setLocal (isPtrUpLocs changes pid idx extra)
      9 (.ext (.pointerChange ch))) 10 (.ext (.pointerChange ch))) 11 (.i32 0))
      12 (.ext (.pointerChange ch))) 13 (.i32 0)
    have h24 := isPtrUp_step_24_to_38 changes pid idx extra hp cid cpt cpr cppr cpos cppos ccons ((fuel - 26) + 6)
    rw [show (fuel - 26) + 20 = ((fuel - 26) + 6) + 14 by omega, h24]
    have hisPtrUpCons : isPointerUp (ch :: rest) pid =
        if cid == pid then !cpr else isPointerUp rest pid := by
      unfold isPointerUp
      cases h : (cid == pid) <;> simp [ch, h]
    rw [hisPtrUpCons]
    by_cases hid : (cid == pid) = true
    · simp only [hid, ↓reduceIte]
      have hf15 : 15 ≤ (fuel - 26) + 6 := by simp at hfuel; omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hf15
      rw [hm, show m + 15 = (m + 12) + 3 by omega]
      rw [isPtrUp_step_38_true_to_46 ch locs38 hp (m + 12) rfl]
      exact isPtrUp_step_46_to_end cid cpt cpr cppr cpos cppos ccons locs38 hp m
    · have hidF : (cid == pid) = false := Bool.eq_false_iff.mpr hid
      simp only [hidF, Bool.false_eq_true, ↓reduceIte]
      have hlocs38_7 : locs38 = setLocal locs38 7 (.i32 (UInt32.ofNat idx)) := by
        funext i; unfold setLocal
        by_cases hi : i = 7
        · subst hi; simp [locs38, isPtrUpLocs, setLocal]
        · simp [hi]
      rw [show (fuel - 26) + 6 = ((fuel - 26) + 2) + 4 by omega]
      change Jvm.runJvmValFast gestureBaseHooks (((fuel - 26) + 2) + 4)
        CustomDragGestureDetectorKt_isPointerUp_prog 38
        (CustomDragGestureDetectorKt_isPointerUp_prog.drop 38)
        ⟨38, [.bool false], locs38, {}, hp⟩ = _
      rw [hlocs38_7]
      rw [isPtrUp_step_38_false locs38 (UInt32.ofNat idx) hp ((fuel - 26) + 2)]
      rw [← hlocs38_7]
      have hadd : UInt32.ofNat idx + (1 : UInt32) = UInt32.ofNat (idx + 1) := by
        apply UInt32.toNat_inj.mp; simp [UInt32.toNat_add]
      rw [hadd]
      have hlocsEq : setLocal locs38 7 (.i32 (UInt32.ofNat (idx + 1))) =
          isPtrUpLocs changes pid (idx + 1) locs38 := by
        funext i; unfold isPtrUpLocs setLocal
        by_cases hi8 : i = 8
        · subst hi8; rfl
        · by_cases hi7 : i = 7
          · subst hi7; simp [hi8]
          · by_cases hi5 : i = 5
            · subst hi5; simp [hi8, hi7, locs38, isPtrUpLocs, setLocal]
            · by_cases hi1 : i = 1
              · subst hi1; simp [hi8, hi7, hi5, locs38, isPtrUpLocs, setLocal]
              · simp [hi8, hi7, hi5, hi1]
      rw [hlocsEq]
      exact ih (idx + 1) locs38 ((fuel - 26) + 2) hdrop' (by omega) (by simp at hfuel; omega)

private theorem isPtrUp_step_0_to_18 (changes : List PointerChange) (pid : UInt64)
    (hp : GestureHeap) (f : Nat) :
    let st0 := initGestureJvmState [(0, .ext (.pointerEvent changes)), (1, .i64 pid)] hp {}
    let locs18 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      3 (.ext (.changeList changes))) 4 (.i32 0)) 5 (.ext (.changeList changes))) 6 (.i32 0))
      7 (.i32 0)) 8 (.i32 (UInt32.ofNat changes.length))
    Jvm.runJvmValFast gestureBaseHooks (f + 18) CustomDragGestureDetectorKt_isPointerUp_prog 0
      CustomDragGestureDetectorKt_isPointerUp_prog st0 =
    Jvm.runJvmValFast gestureBaseHooks f CustomDragGestureDetectorKt_isPointerUp_prog 18
      (CustomDragGestureDetectorKt_isPointerUp_prog.drop 18) ⟨18, [], locs18, {}, hp⟩ := rfl

theorem customDrag_isPointerUp_equiv (changes : List PointerChange) (pid : UInt64) (hp : GestureHeap)
    (hlen : changes.length < 2 ^ 31) :
    Jvm.runJvm gestureBaseHooks (28 * changes.length + 40) CustomDragGestureDetectorKt_isPointerUp_prog
      (initGestureJvmState [(0, .ext (.pointerEvent changes)), (1, .i64 pid)] hp {}) =
      some (.i32 (if isPointerUp changes pid then 1 else 0)) := by
  apply Jvm.runJvm_of_runJvmValFast0 gestureBaseHooks dragLeaf_hiteZ dragLeaf_hiteNZ _ _ _ _ rfl
  let st0 := initGestureJvmState [(0, .ext (.pointerEvent changes)), (1, .i64 pid)] hp {}
  let locs18 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
    3 (.ext (.changeList changes))) 4 (.i32 0)) 5 (.ext (.changeList changes))) 6 (.i32 0))
    7 (.i32 0)) 8 (.i32 (UInt32.ofNat changes.length))
  have hsplit : 28 * changes.length + 40 = (28 * changes.length + 22) + 18 := by omega
  rw [hsplit, isPtrUp_step_0_to_18]
  have heq : locs18 = isPtrUpLocs changes pid 0 locs18 := by
    funext i; unfold isPtrUpLocs setLocal
    by_cases hi8 : i = 8
    · subst hi8; rfl
    · by_cases hi7 : i = 7
      · subst hi7; simp [hi8, locs18, setLocal]
      · by_cases hi5 : i = 5
        · subst hi5; simp [hi8, hi7, locs18, setLocal]
        · by_cases hi1 : i = 1
          · subst hi1; simp [hi8, hi7, hi5, locs18, st0, initGestureJvmState, Jvm.initJvmState, setLocal]
          · simp [hi8, hi7, hi5, hi1]
  have hloop := isPtrUp_loop_equiv changes pid hp hlen changes 0 locs18 (28 * changes.length + 22)
    (by simp) (by omega) (by omega)
  rw [← heq] at hloop
  exact hloop

theorem customDrag_awaitPointerSlopOrCancellation_equiv (pid : UInt64) (isMouse : Bool)
    (orient : Option GestureOrientation) :
    let pointerType : UInt32 := if isMouse then 2 else 1
    let hpUp : GestureHeap := { currentEventChanges := [] }
    let chDown : PointerChange :=
      { id := 1, pointerType := pointerType, pressed := true, previousPressed := true,
        position := 0, previousPosition := 0, consumed := false }
    let chConsumed : PointerChange := { chDown with consumed := true }
    let hpSusp : GestureHeap := { currentEventChanges := [chDown], suspendAwait := true }
    let hpConsumed : GestureHeap :=
      { currentEventChanges := [chDown], pendingEvents := [[chConsumed]], suspendAwait := false }
    let jh : Jvm.JvmHeap GestureExt :=
      { statics := [("com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt",
          "mouseToTouchSlopRatio", .f32 mouseSlopRatio)] }
    Jvm.runJvm dragHooks 80 CustomDragGestureDetectorKt_awaitPointerSlopOrCancellation_prog
      (initGestureJvmState
        [(0, .ext .awaitPointerScope), (1, .i64 pid), (3, .i32 pointerType),
         (4, orientVal orient), (5, .ext (.lambda "onSlop")), (6, .ext (.continuation 0))] hpUp jh) =
      some .null ∧
    Jvm.runJvm dragHooks 160 CustomDragGestureDetectorKt_awaitPointerSlopOrCancellation_prog
      (initGestureJvmState
        [(0, .ext .awaitPointerScope), (1, .i64 1), (3, .i32 pointerType),
         (4, orientVal orient), (5, .ext (.lambda "onSlop")), (6, .ext (.continuation 0))] hpSusp jh) =
      some (.ext .coroutineSuspended) ∧
    Jvm.runJvm dragHooks 260 CustomDragGestureDetectorKt_awaitPointerSlopOrCancellation_prog
      (initGestureJvmState
        [(0, .ext .awaitPointerScope), (1, .i64 1), (3, .i32 pointerType),
         (4, orientVal orient), (5, .ext (.lambda "onSlop")), (6, .ext (.continuation 0))] hpConsumed jh) =
      some .null := by
  refine ⟨?_, ?_, ?_⟩
  · apply Jvm.runJvm_of_runJvmValFast0 dragHooks drag_hiteZ drag_hiteNZ _ _ _ _ rfl
    rfl
  · apply Jvm.runJvm_of_runJvmValFast0 dragHooks drag_hiteZ drag_hiteNZ _ _ _ _ rfl
    cases isMouse <;> cases orient <;> rfl
  · apply Jvm.runJvm_of_runJvmValFast0 dragHooks drag_hiteZ drag_hiteNZ _ _ _ _ rfl
    cases isMouse <;> cases orient <;> rfl

theorem customDrag_awaitPointerSlopOrCancellation_forInline_equiv (pid : UInt64) (isMouse : Bool)
    (orient : Option GestureOrientation) :
    let pointerType : UInt32 := if isMouse then 2 else 1
    let hpUp : GestureHeap := { currentEventChanges := [] }
    let chDown : PointerChange :=
      { id := 1, pointerType := pointerType, pressed := true, previousPressed := true,
        position := 0, previousPosition := 0, consumed := false }
    let chConsumed : PointerChange := { chDown with consumed := true }
    let hpConsumed : GestureHeap :=
      { currentEventChanges := [chDown], pendingEvents := [[chConsumed]], suspendAwait := false }
    let jh : Jvm.JvmHeap GestureExt :=
      { statics := [("com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt",
          "mouseToTouchSlopRatio", .f32 mouseSlopRatio)] }
    Jvm.runJvm dragHooks 40 CustomDragGestureDetectorKt_awaitPointerSlopOrCancellation_pn7EDYM__forInline_prog
      (initGestureJvmState
        [(0, .ext .awaitPointerScope), (1, .i64 pid), (3, .i32 pointerType),
         (4, orientVal orient), (5, .ext (.lambda "onSlop")), (6, .ext (.continuation 0))] hpUp jh) =
      some .null ∧
    Jvm.runJvm dragHooks 200 CustomDragGestureDetectorKt_awaitPointerSlopOrCancellation_pn7EDYM__forInline_prog
      (initGestureJvmState
        [(0, .ext .awaitPointerScope), (1, .i64 1), (3, .i32 pointerType),
         (4, orientVal orient), (5, .ext (.lambda "onSlop")), (6, .ext (.continuation 0))] hpConsumed jh) =
      some .null := by
  refine ⟨?_, ?_⟩
  · apply Jvm.runJvm_of_runJvmValFast0 dragHooks drag_hiteZ drag_hiteNZ _ _ _ _ rfl
    rfl
  · apply Jvm.runJvm_of_runJvmValFast0 dragHooks drag_hiteZ drag_hiteNZ _ _ _ _ rfl
    cases isMouse <;> cases orient <;> rfl

end UiCommon.KotlinJvmVerification

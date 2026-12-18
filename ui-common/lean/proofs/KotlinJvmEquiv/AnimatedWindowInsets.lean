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
import RuntimeUtilsJvmSemantics
import KotlinJvmBytecode
import models.RuntimeUtilsModel
import theorems.RuntimeUtilsModelTheorems
import proofs.KotlinJvmEquiv.AnimatedWindowInsetsComposed

namespace UiCommon.KotlinJvmVerification

open UiCommon.RuntimeUtilsJvmSemantics
open UiCommon.KotlinJvmBytecode
open UiCommon.RuntimeUtilsModel

set_option maxRecDepth 8000


/-! ### `$animatedInsets$1$1` (`init`, `animateTo`, `getLeft`/`getTop`/`getRight`/`getBottom`, 6 methods) -/

theorem animatedInsets_inner_init_equiv (label specTag : String) (w : WindowInsetsValues) (hp : RuntimeHeap) :
    let jh0 : Jvm.JvmHeap RuntimeExt :=
      { objects := #[
          .instance
            "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1"
            [],
          .instance "androidx/compose/runtime/MutableState" [("value", .boxedBool false)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes awiHooks1 40
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_init_prog
        (initRuntimeJvmState
          [(0, .heapRef 0), (1, .str label), (2, .heapRef 1), (3, .ext .coroutineScope),
           (4, .ext (.animationSpec specTag)), (5, .heapRef 1), (6, .ext (.windowInsets w)),
           (7, .heapRef 1), (8, .heapRef 1), (9, .heapRef 1), (10, .heapRef 1)] hp jh0) =
        some (.unit, endSt) ∧
      rGetField? endSt.jvmHeap 0 "$label" = some (.str label) ∧
      rGetField? endSt.jvmHeap 0 "$targetWindowInsets" = some (.ext (.windowInsets w)) :=
  ⟨_, rfl, rfl, rfl⟩

private theorem awi_resFast_step_if_icmpeq (prog : List JvmInstr) (pc target f : Nat)
    (rest : List JvmInstr) (a b : UInt32) (stk : List RVal) (locs : Nat → RVal)
    (jh : Jvm.JvmHeap RuntimeExt) (hp : RuntimeHeap) :
    Jvm.runJvmResFast awiHooks1 (f + 1) prog pc (.if_icmpeq target :: rest)
      ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
    if a == b then
      Jvm.runJvmResFast awiHooks1 f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
    else
      Jvm.runJvmResFast awiHooks1 f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  dsimp only [Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, ↓reduceIte]
  cases a == b <;> rfl

private theorem animateTo_step_0_to_40 (slot : Nat) (hslot : slot = 3 ∨ slot = 4 ∨ slot = 5 ∨ slot = 6)
    (cur : AnimatableIntState) (label : String) (target : UInt32)
    (tw cw : WindowInsetsValues) (hp : RuntimeHeap) (f : Nat) :
    let jh := mkAnimatedInsetsHeap label true tw cw (some cur)
    let st0 := initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef slot), (2, .i32 target)] hp jh
    Jvm.runJvmResFast awiHooks1 (f + 27)
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog 0
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog st0 =
    Jvm.runJvmResFast awiHooks1 f
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog 40
      (AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog.drop 40)
      ⟨40, [.i32 target, .i32 cur.targetValue],
        setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
          3 (.heapRef 7)) 5 (.heapRef 7)) 6 (.ext .coroutineScope)) 7 (.ext (.animationSpec "spec")))
          8 (.heapRef 7)) 9 (.i32 0),
        jh, hp⟩ := by
  rcases hslot with rfl | rfl | rfl | rfl <;> rfl

private theorem animateTo_step_56_to_end (slot : Nat) (hslot : slot = 3 ∨ slot = 4 ∨ slot = 5 ∨ slot = 6)
    (cur : AnimatableIntState) (label : String) (target : UInt32)
    (tw cw : WindowInsetsValues) (hp : RuntimeHeap) (f : Nat) :
    let jh := mkAnimatedInsetsHeap label true tw cw (some cur)
    let st0 := initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef slot), (2, .i32 target)] hp jh
    let locs40 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      3 (.heapRef 7)) 5 (.heapRef 7)) 6 (.ext .coroutineScope)) 7 (.ext (.animationSpec "spec")))
      8 (.heapRef 7)) 9 (.i32 0)
    ∃ endSt,
      Jvm.runJvmResFast awiHooks1 (f + 15)
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog 56
        (AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog.drop 56)
        ⟨56, [], locs40, jh, hp⟩ =
        some (.i32 cur.value, endSt) ∧
      rGetField? endSt.jvmHeap slot "value" = some (.heapRef 7) ∧
      rGetField? endSt.jvmHeap 7 "value" = some (.boxedInt cur.value) ∧
      rGetField? endSt.jvmHeap 7 "targetValue" = some (.boxedInt cur.targetValue) ∧
      rGetField? endSt.jvmHeap 7 "label" = some (.str cur.label) ∧
      endSt.heap.launchedInsetTargets = hp.launchedInsetTargets := by
  rcases hslot with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem animateTo_step_41_to_end (slot : Nat) (hslot : slot = 3 ∨ slot = 4 ∨ slot = 5 ∨ slot = 6)
    (cur : AnimatableIntState) (label : String) (target : UInt32)
    (tw cw : WindowInsetsValues) (hp : RuntimeHeap) (f : Nat) :
    let jh := mkAnimatedInsetsHeap label true tw cw (some cur)
    let st0 := initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef slot), (2, .i32 target)] hp jh
    let locs40 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      3 (.heapRef 7)) 5 (.heapRef 7)) 6 (.ext .coroutineScope)) 7 (.ext (.animationSpec "spec")))
      8 (.heapRef 7)) 9 (.i32 0)
    ∃ endSt,
      Jvm.runJvmResFast awiHooks1 (f + 30)
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog 41
        (AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog.drop 41)
        ⟨41, [], locs40, jh, hp⟩ =
        some (.i32 cur.value, endSt) ∧
      rGetField? endSt.jvmHeap slot "value" = some (.heapRef 7) ∧
      rGetField? endSt.jvmHeap 7 "value" = some (.boxedInt cur.value) ∧
      rGetField? endSt.jvmHeap 7 "targetValue" = some (.boxedInt cur.targetValue) ∧
      rGetField? endSt.jvmHeap 7 "label" = some (.str cur.label) ∧
      endSt.heap.launchedInsetTargets = hp.launchedInsetTargets ++ [target] := by
  rcases hslot with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem animateTo_none_fast (slot : Nat) (hslot : slot = 3 ∨ slot = 4 ∨ slot = 5 ∨ slot = 6)
    (isPlaced : Bool) (label : String) (target : UInt32) (tw cw : WindowInsetsValues) (hp : RuntimeHeap) :
    let jh := mkAnimatedInsetsHeap label isPlaced tw cw none
    ∃ endSt,
      Jvm.runJvmResFast awiHooks1 80
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog 0
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef slot), (2, .i32 target)] hp jh) =
        some (.i32 target, endSt) ∧
      rGetField? endSt.jvmHeap slot "value" = some (.heapRef 7) ∧
      rGetField? endSt.jvmHeap 7 "value" = some (.boxedInt target) ∧
      rGetField? endSt.jvmHeap 7 "targetValue" = some (.boxedInt target) ∧
      rGetField? endSt.jvmHeap 7 "label" = some (.str label) ∧
      endSt.heap.launchedInsetTargets = hp.launchedInsetTargets := by
  rcases hslot with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem animateTo_unplaced_fast (slot : Nat) (hslot : slot = 3 ∨ slot = 4 ∨ slot = 5 ∨ slot = 6)
    (cur : AnimatableIntState) (label : String) (target : UInt32) (tw cw : WindowInsetsValues) (hp : RuntimeHeap) :
    let jh := mkAnimatedInsetsHeap label false tw cw (some cur)
    ∃ endSt,
      Jvm.runJvmResFast awiHooks1 80
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog 0
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef slot), (2, .i32 target)] hp jh) =
        some (.i32 target, endSt) ∧
      rGetField? endSt.jvmHeap slot "value" = some (.heapRef 8) ∧
      rGetField? endSt.jvmHeap 8 "value" = some (.boxedInt target) ∧
      rGetField? endSt.jvmHeap 8 "targetValue" = some (.boxedInt target) ∧
      rGetField? endSt.jvmHeap 8 "label" = some (.str label) ∧
      endSt.heap.launchedInsetTargets = hp.launchedInsetTargets := by
  rcases hslot with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem animatedInsets_animateTo_slot_fast_equiv
    (slot : Nat) (hslot : slot = 3 ∨ slot = 4 ∨ slot = 5 ∨ slot = 6)
    (curAnim : Option AnimatableIntState) (isPlaced : Bool)
    (label : String) (target : UInt32) (tw cw : WindowInsetsValues) (hp : RuntimeHeap) :
    let jh := mkAnimatedInsetsHeap label isPlaced tw cw curAnim
    let res := animateInsetStep curAnim isPlaced label target
    ∃ animAddr endSt,
      Jvm.runJvmResFast awiHooks1 80
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog 0
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef slot), (2, .i32 target)] hp jh) =
        some (.i32 res.returnedValue, endSt) ∧
      rGetField? endSt.jvmHeap slot "value" = some (.heapRef animAddr) ∧
      rGetField? endSt.jvmHeap animAddr "value" = some (.boxedInt res.animatable.value) ∧
      rGetField? endSt.jvmHeap animAddr "targetValue" = some (.boxedInt res.animatable.targetValue) ∧
      rGetField? endSt.jvmHeap animAddr "label" = some (.str res.animatable.label) ∧
      endSt.heap.launchedInsetTargets =
        match res.launchedTarget with
        | none => hp.launchedInsetTargets
        | some t => hp.launchedInsetTargets ++ [t] := by
  cases curAnim with
  | none =>
    obtain ⟨endSt, h1, h2, h3, h4, h5, h6⟩ := animateTo_none_fast slot hslot isPlaced label target tw cw hp
    exact ⟨7, endSt, h1, h2, h3, h4, h5, h6⟩
  | some cur =>
    cases isPlaced with
    | false =>
      obtain ⟨endSt, h1, h2, h3, h4, h5, h6⟩ := animateTo_unplaced_fast slot hslot cur label target tw cw hp
      exact ⟨8, endSt, h1, h2, h3, h4, h5, h6⟩
    | true =>
      have hd40 :
          AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog.drop 40 =
          .if_icmpeq 56 ::
            AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog.drop 41 := rfl
      cases heq : (cur.targetValue == target)
      · have hbne : (cur.targetValue != target) = true := by simp [bne, heq]
        obtain ⟨endSt, h41, hslotF, hval, htarg, hlbl, hlaunch⟩ :=
          animateTo_step_41_to_end slot hslot cur label target tw cw hp 22
        refine ⟨7, endSt, ?_, hslotF, hval, htarg, hlbl, by simp [animateInsetStep, hbne, hlaunch]⟩
        dsimp only [animateInsetStep]
        rw [show (80 : Nat) = 53 + 27 by rfl, animateTo_step_0_to_40 slot hslot cur label target tw cw hp 53, hd40]
        rw [show (53 : Nat) = 52 + 1 by rfl, awi_resFast_step_if_icmpeq, heq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact h41
      · have hbne : (cur.targetValue != target) = false := by simp [bne, heq]
        obtain ⟨endSt, h56, hslotF, hval, htarg, hlbl, hlaunch⟩ :=
          animateTo_step_56_to_end slot hslot cur label target tw cw hp 37
        refine ⟨7, endSt, ?_, hslotF, hval, htarg, hlbl, by simp [animateInsetStep, hbne, hlaunch]⟩
        dsimp only [animateInsetStep]
        rw [show (80 : Nat) = 53 + 27 by rfl, animateTo_step_0_to_40 slot hslot cur label target tw cw hp 53, hd40]
        rw [show (53 : Nat) = 52 + 1 by rfl, awi_resFast_step_if_icmpeq, heq]
        simp only [↓reduceIte]
        exact h56

/-- Universal bytecode equivalence of `$animatedInsets$1$1.animateTo` for ALL initial animatable states
    (`none` or `some cur`), ALL `isPlaced : Bool`, ALL `label : String`, and ALL `target : UInt32`,
    matching `animateInsetStep`. -/
theorem animatedInsets_animateTo_equiv (curAnim : Option AnimatableIntState) (isPlaced : Bool)
    (label : String) (target : UInt32) (tw cw : WindowInsetsValues) (hp : RuntimeHeap) :
    let jh := mkAnimatedInsetsHeap label isPlaced tw cw curAnim
    let res := animateInsetStep curAnim isPlaced label target
    ∃ animAddr endSt,
      Jvm.runJvmRes awiHooks1 80
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef 3), (2, .i32 target)] hp jh) =
        some (.i32 res.returnedValue, endSt) ∧
      rGetField? endSt.jvmHeap 3 "value" = some (.heapRef animAddr) ∧
      rGetField? endSt.jvmHeap animAddr "value" = some (.boxedInt res.animatable.value) ∧
      rGetField? endSt.jvmHeap animAddr "targetValue" = some (.boxedInt res.animatable.targetValue) ∧
      rGetField? endSt.jvmHeap animAddr "label" = some (.str res.animatable.label) ∧
      endSt.heap.launchedInsetTargets =
        match res.launchedTarget with
        | none => hp.launchedInsetTargets
        | some t => hp.launchedInsetTargets ++ [t] := by
  obtain ⟨addr, endSt, hfast, h3, hval, htarg, hlbl, hlaunch⟩ :=
    animatedInsets_animateTo_slot_fast_equiv 3 (Or.inl rfl) curAnim isPlaced label target tw cw hp
  exact ⟨addr, endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hfast, h3, hval, htarg, hlbl, hlaunch⟩

private theorem awiHooks2_hiteZ (v : RVal) (t e : Option RVal) :
    awiHooks2.iteZero? v t e =
      match awiHooks2.isZero? v with | some true => t | some false => e | none => none := by
  dsimp only [awiHooks2, awiHooks1, awiHooks0, runtimeBaseHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

private theorem awiHooks2_hiteNZ (v : RVal) (t e : Option RVal) :
    awiHooks2.iteNonZero? v t e =
      match awiHooks2.isZero? v with | some true => e | some false => t | none => none := by
  dsimp only [awiHooks2, awiHooks1, awiHooks0, runtimeBaseHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

private theorem getLeft_step_0_to_19 (curAnim : Option AnimatableIntState) (isPlaced isRtl : Bool)
    (label : String) (tw cw : WindowInsetsValues) (hp : RuntimeHeap) (f : Nat) :
    let jh := mkAnimatedInsetsHeap label isPlaced tw cw curAnim
    let st0 := initRuntimeJvmState [(0, .heapRef 0), (1, .ext .density), (2, .ext (.layoutDir isRtl))] hp jh
    Jvm.runJvmValFast awiHooks2 (f + 19)
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getLeft_prog 0
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getLeft_prog st0 =
    Jvm.runJvmValFast awiHooks2 f
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getLeft_prog 19
      (AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getLeft_prog.drop 19)
      ⟨19, [.i32 (hp.excludeInsets tw cw).left, .heapRef 3, .heapRef 0], st0.locals, jh, hp⟩ := by
  cases curAnim <;> rfl

private theorem getTop_step_0_to_15 (curAnim : Option AnimatableIntState) (isPlaced : Bool)
    (label : String) (tw cw : WindowInsetsValues) (hp : RuntimeHeap) (f : Nat) :
    let jh := mkAnimatedInsetsHeap label isPlaced tw cw curAnim
    let st0 := initRuntimeJvmState [(0, .heapRef 0), (1, .ext .density)] hp jh
    Jvm.runJvmValFast awiHooks2 (f + 15)
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getTop_prog 0
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getTop_prog st0 =
    Jvm.runJvmValFast awiHooks2 f
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getTop_prog 15
      (AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getTop_prog.drop 15)
      ⟨15, [.i32 (hp.excludeInsets tw cw).top, .heapRef 4, .heapRef 0], st0.locals, jh, hp⟩ := by
  cases curAnim <;> rfl

private theorem getRight_step_0_to_19 (curAnim : Option AnimatableIntState) (isPlaced isRtl : Bool)
    (label : String) (tw cw : WindowInsetsValues) (hp : RuntimeHeap) (f : Nat) :
    let jh := mkAnimatedInsetsHeap label isPlaced tw cw curAnim
    let st0 := initRuntimeJvmState [(0, .heapRef 0), (1, .ext .density), (2, .ext (.layoutDir isRtl))] hp jh
    Jvm.runJvmValFast awiHooks2 (f + 19)
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getRight_prog 0
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getRight_prog st0 =
    Jvm.runJvmValFast awiHooks2 f
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getRight_prog 19
      (AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getRight_prog.drop 19)
      ⟨19, [.i32 (hp.excludeInsets tw cw).right, .heapRef 5, .heapRef 0], st0.locals, jh, hp⟩ := by
  cases curAnim <;> rfl

private theorem getBottom_step_0_to_15 (curAnim : Option AnimatableIntState) (isPlaced : Bool)
    (label : String) (tw cw : WindowInsetsValues) (hp : RuntimeHeap) (f : Nat) :
    let jh := mkAnimatedInsetsHeap label isPlaced tw cw curAnim
    let st0 := initRuntimeJvmState [(0, .heapRef 0), (1, .ext .density)] hp jh
    Jvm.runJvmValFast awiHooks2 (f + 15)
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getBottom_prog 0
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getBottom_prog st0 =
    Jvm.runJvmValFast awiHooks2 f
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getBottom_prog 15
      (AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getBottom_prog.drop 15)
      ⟨15, [.i32 (hp.excludeInsets tw cw).bottom, .heapRef 6, .heapRef 0], st0.locals, jh, hp⟩ := by
  cases curAnim <;> rfl

private theorem awiHooks2_step_animateTo_raw (pc slot : Nat) (t : UInt32) (locs : Nat → RVal)
    (jh : Jvm.JvmHeap RuntimeExt) (hp : RuntimeHeap) :
    Jvm.stepInstr awiHooks2
      (.invokespecial
        "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1"
        "animateTo" "(Landroidx/compose/runtime/MutableState;I)I")
      ⟨pc, [.i32 t, .heapRef slot, .heapRef 0], locs, jh, hp⟩ =
    match Jvm.runJvmResFast awiHooks1 80
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog 0
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef slot), (2, .i32 t)] hp jh) with
    | some (res, endSt) => .inl (some ⟨pc + 1, [res], locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none := rfl

/-- Universal bytecode equivalence of `$animatedInsets$1$1.{getLeft, getTop, getRight, getBottom}`:
    each excludes `consumedWindowInsetsState.value` from `targetWindowInsets` and delegates to the
    lifted `animateTo_prog`, matching `animatedInsetsGetLeft`/`GetTop`/`GetRight`/`GetBottom`. -/
theorem animatedInsets_four_sides_equiv (curAnim : Option AnimatableIntState) (isPlaced : Bool)
    (isRtl : Bool) (label : String) (tw cw : WindowInsetsValues) (hp : RuntimeHeap) :
    let jh := mkAnimatedInsetsHeap label isPlaced tw cw curAnim
    let rL := animatedInsetsGetLeft hp.excludeInsets tw cw curAnim isPlaced label
    let rT := animatedInsetsGetTop hp.excludeInsets tw cw curAnim isPlaced label
    let rR := animatedInsetsGetRight hp.excludeInsets tw cw curAnim isPlaced label
    let rB := animatedInsetsGetBottom hp.excludeInsets tw cw curAnim isPlaced label
    Jvm.runJvm awiHooks2 35
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getLeft_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .ext .density), (2, .ext (.layoutDir isRtl))] hp jh) =
      some (.i32 rL.returnedValue) ∧
    Jvm.runJvm awiHooks2 35
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getTop_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .ext .density)] hp jh) =
      some (.i32 rT.returnedValue) ∧
    Jvm.runJvm awiHooks2 35
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getRight_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .ext .density), (2, .ext (.layoutDir isRtl))] hp jh) =
      some (.i32 rR.returnedValue) ∧
    Jvm.runJvm awiHooks2 35
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getBottom_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .ext .density)] hp jh) =
      some (.i32 rB.returnedValue) := by
  let jh := mkAnimatedInsetsHeap label isPlaced tw cw curAnim
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨_, endSt, hA, _⟩ :=
      animatedInsets_animateTo_slot_fast_equiv 3 (Or.inl rfl) curAnim isPlaced label (hp.excludeInsets tw cw).left tw cw hp
    apply Jvm.runJvm_of_runJvmValFast0 awiHooks2 awiHooks2_hiteZ awiHooks2_hiteNZ 35 _ _ _ rfl
    rw [show (35 : Nat) = 16 + 19 by rfl, getLeft_step_0_to_19 curAnim isPlaced isRtl label tw cw hp 16]
    have hd19 : AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getLeft_prog.drop 19 =
        .invokespecial
          "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1"
          "animateTo" "(Landroidx/compose/runtime/MutableState;I)I" ::
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getLeft_prog.drop 20 := rfl
    rw [hd19]
    conv => lhs; unfold Jvm.runJvmValFast
    dsimp only [Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte]
    rw [awiHooks2_step_animateTo_raw, hA]; rfl
  · obtain ⟨_, endSt, hA, _⟩ :=
      animatedInsets_animateTo_slot_fast_equiv 4 (Or.inr (Or.inl rfl)) curAnim isPlaced label (hp.excludeInsets tw cw).top tw cw hp
    apply Jvm.runJvm_of_runJvmValFast0 awiHooks2 awiHooks2_hiteZ awiHooks2_hiteNZ 35 _ _ _ rfl
    rw [show (35 : Nat) = 20 + 15 by rfl, getTop_step_0_to_15 curAnim isPlaced label tw cw hp 20]
    have hd15 : AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getTop_prog.drop 15 =
        .invokespecial
          "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1"
          "animateTo" "(Landroidx/compose/runtime/MutableState;I)I" ::
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getTop_prog.drop 16 := rfl
    rw [hd15]
    conv => lhs; unfold Jvm.runJvmValFast
    dsimp only [Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte]
    rw [awiHooks2_step_animateTo_raw, hA]; rfl
  · obtain ⟨_, endSt, hA, _⟩ :=
      animatedInsets_animateTo_slot_fast_equiv 5 (Or.inr (Or.inr (Or.inl rfl))) curAnim isPlaced label (hp.excludeInsets tw cw).right tw cw hp
    apply Jvm.runJvm_of_runJvmValFast0 awiHooks2 awiHooks2_hiteZ awiHooks2_hiteNZ 35 _ _ _ rfl
    rw [show (35 : Nat) = 16 + 19 by rfl, getRight_step_0_to_19 curAnim isPlaced isRtl label tw cw hp 16]
    have hd19 : AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getRight_prog.drop 19 =
        .invokespecial
          "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1"
          "animateTo" "(Landroidx/compose/runtime/MutableState;I)I" ::
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getRight_prog.drop 20 := rfl
    rw [hd19]
    conv => lhs; unfold Jvm.runJvmValFast
    dsimp only [Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte]
    rw [awiHooks2_step_animateTo_raw, hA]; rfl
  · obtain ⟨_, endSt, hA, _⟩ :=
      animatedInsets_animateTo_slot_fast_equiv 6 (Or.inr (Or.inr (Or.inr rfl))) curAnim isPlaced label (hp.excludeInsets tw cw).bottom tw cw hp
    apply Jvm.runJvm_of_runJvmValFast0 awiHooks2 awiHooks2_hiteZ awiHooks2_hiteNZ 35 _ _ _ rfl
    rw [show (35 : Nat) = 20 + 15 by rfl, getBottom_step_0_to_15 curAnim isPlaced label tw cw hp 20]
    have hd15 : AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getBottom_prog.drop 15 =
        .invokespecial
          "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1"
          "animateTo" "(Landroidx/compose/runtime/MutableState;I)I" ::
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getBottom_prog.drop 16 := rfl
    rw [hd15]
    conv => lhs; unfold Jvm.runJvmValFast
    dsimp only [Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte]
    rw [awiHooks2_step_animateTo_raw, hA]; rfl

end UiCommon.KotlinJvmVerification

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
import proofs.KotlinJvmEquiv.FastExecEq

namespace UiCommon.KotlinJvmVerification

open UiCommon.Model
open UiCommon.RuntimeUtilsJvmSemantics
open UiCommon.KotlinJvmBytecode
open UiCommon.RuntimeUtilsModel

set_option maxRecDepth 8000

/-! ### Layered Lifted-Bytecode Dispatch Hooks for `SealedEnumLayout` & `AnimatedContent` Helpers -/

/-- Level 0 hooks: dispatch `$Layout$1$1.<init>` and `TargetStateLayoutId.<init>` to their lifted progs. -/
def seacHooks0 : Jvm.JvmHooks RuntimeExt RuntimeHeap :=
  { runtimeBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/SealedEnumLayoutKt$Layout$1$1", "<init>",
          "(Lcom/livefront/sealedenum/SealedEnum;Lcom/alexvanyo/composelife/ui/util/SealedEnumMeasurePolicy;)V",
          mp :: se :: recv :: rest =>
        match Jvm.runJvmResFast runtimeBaseHooks 15 SealedEnumLayoutKt_Layout_1_1_init_prog 0
            SealedEnumLayoutKt_Layout_1_1_init_prog
            (initRuntimeJvmState [(0, recv), (1, se), (2, mp)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$TargetStateLayoutId", "<init>",
          "(Ljava/lang/Object;)V", v :: recv :: rest =>
        match Jvm.runJvmResFast runtimeBaseHooks 15 AnimatedContentKt_AnimatedContent_TargetStateLayoutId_init_prog 0
            AnimatedContentKt_AnimatedContent_TargetStateLayoutId_init_prog
            (initRuntimeJvmState [(0, recv), (1, v)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => runtimeBaseHooks.stepInvokeSpecial st cls method desc }

/-- Level 1 hooks: add `TargetStateLayoutId.copy` dispatch to its lifted `*_prog`. -/
def seacHooks1 : Jvm.JvmHooks RuntimeExt RuntimeHeap :=
  { seacHooks0 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$TargetStateLayoutId", "copy",
          "(Ljava/lang/Object;)Lcom/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$TargetStateLayoutId;",
          v :: recv :: rest =>
        match Jvm.runJvmResFast seacHooks0 15 AnimatedContentKt_AnimatedContent_TargetStateLayoutId_copy_prog 0
            AnimatedContentKt_AnimatedContent_TargetStateLayoutId_copy_prog
            (initRuntimeJvmState [(0, recv), (1, v)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => seacHooks0.stepInvokeVirtual st cls method desc }

private theorem seacHooks1_hiteZ (v : RVal) (t e : Option RVal) :
    seacHooks1.iteZero? v t e =
      match seacHooks1.isZero? v with | some true => t | some false => e | none => none := by
  dsimp only [seacHooks1, seacHooks0, runtimeBaseHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

private theorem seacHooks1_hiteNZ (v : RVal) (t e : Option RVal) :
    seacHooks1.iteNonZero? v t e =
      match seacHooks1.isZero? v with | some true => e | some false => t | none => none := by
  dsimp only [seacHooks1, seacHooks0, runtimeBaseHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

/-! ### `SealedEnumLayoutKt` & `$Layout$1$1` (7 methods) -/

theorem sealedEnumLayout_inner_init_and_intrinsics_equiv (enumVals : List String)
    (ms : List (String × String)) (dim : UInt32) (hp : RuntimeHeap) :
    let jh0 : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/SealedEnumLayoutKt$Layout$1$1" []] }
    let jh : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/SealedEnumLayoutKt$Layout$1$1"
          [("$layoutIdTypes", .ext (.sealedEnum enumVals)),
           ("$measurePolicy", .ext .sealedEnumMeasurePolicy)]] }
    (∃ endSt,
      Jvm.runJvmRes seacHooks1 15 SealedEnumLayoutKt_Layout_1_1_init_prog
        (initRuntimeJvmState
          [(0, .heapRef 0), (1, .ext (.sealedEnum enumVals)), (2, .ext .sealedEnumMeasurePolicy)] hp jh0) =
        some (.unit, endSt) ∧
      rGetField? endSt.jvmHeap 0 "$layoutIdTypes" = some (.ext (.sealedEnum enumVals))) ∧
    Jvm.runJvm seacHooks1 10 SealedEnumLayoutKt_Layout_1_1_minIntrinsicWidth_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList ms)), (3, .i32 dim)]
        hp jh) = some (.i32 hp.intrinsicWidthVal) ∧
    Jvm.runJvm seacHooks1 10 SealedEnumLayoutKt_Layout_1_1_maxIntrinsicWidth_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList ms)), (3, .i32 dim)]
        hp jh) = some (.i32 hp.intrinsicWidthVal) ∧
    Jvm.runJvm seacHooks1 10 SealedEnumLayoutKt_Layout_1_1_minIntrinsicHeight_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList ms)), (3, .i32 dim)]
        hp jh) = some (.i32 hp.intrinsicHeightVal) ∧
    Jvm.runJvm seacHooks1 10 SealedEnumLayoutKt_Layout_1_1_maxIntrinsicHeight_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList ms)), (3, .i32 dim)]
        hp jh) = some (.i32 hp.intrinsicHeightVal) :=
  ⟨⟨_, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

private theorem sealedEnumLayout_step_0_to_40 (enumVals : List String) (modTag : String)
    (hp : RuntimeHeap) (f : Nat) :
    let st0 := initRuntimeJvmState
      [(0, .ext (.sealedEnum enumVals)), (1, .ext (.callback "content")), (2, .ext (.modifier modTag)),
       (3, .ext .sealedEnumMeasurePolicy), (4, .ext .composer), (5, .i32 0), (6, .i32 0)] hp {}
    let locs40 := setLocal (setLocal (setLocal st0.locals 7 (.i32 0)) 8 (.ext (.modifier modTag)))
      10 (.ext .composer)
    Jvm.runJvmResFast seacHooks1 (f + 37) SealedEnumLayoutKt_Layout_prog 0 SealedEnumLayoutKt_Layout_prog st0 =
    Jvm.runJvmResFast seacHooks1 f SealedEnumLayoutKt_Layout_prog 40 (SealedEnumLayoutKt_Layout_prog.drop 40)
      ⟨40, [.bool hp.composerChanged], locs40, {}, hp⟩ := rfl

private theorem sealedEnumLayout_step_40_to_83_false (hp : RuntimeHeap) (locs : Nat → RVal) (f : Nat) :
    let locsIn := setLocal (setLocal (setLocal (setLocal locs 3 (.ext .sealedEnumMeasurePolicy))
      4 (.ext .composer)) 5 (.i32 0)) 10 (.ext .composer)
    let hp' := { hp with composerChanged := false }
    let locs83 := setLocal (setLocal (setLocal (setLocal locsIn 11 (.i32 0)) 12 (.i32 0))
      13 (.ext .composerEmpty)) 14 (.i32 0)
    Jvm.runJvmResFast seacHooks1 (f + 39) SealedEnumLayoutKt_Layout_prog 40
      (SealedEnumLayoutKt_Layout_prog.drop 40)
      ⟨40, [.bool false], locsIn, {}, hp'⟩ =
    Jvm.runJvmResFast seacHooks1 f SealedEnumLayoutKt_Layout_prog 83
      (SealedEnumLayoutKt_Layout_prog.drop 83)
      ⟨83, [], locs83, {}, hp'⟩ := rfl

private theorem sealedEnumLayout_step_40_to_83_true (hp : RuntimeHeap) (locs : Nat → RVal) (f : Nat) :
    let locsIn := setLocal (setLocal (setLocal (setLocal locs 3 (.ext .sealedEnumMeasurePolicy))
      4 (.ext .composer)) 5 (.i32 0)) 10 (.ext .composer)
    let hp' := { hp with composerChanged := true }
    let locs83 := setLocal (setLocal (setLocal (setLocal locsIn 11 (.i32 1)) 12 (.i32 0))
      13 (.ext .composerEmpty)) 14 (.i32 0)
    Jvm.runJvmResFast seacHooks1 (f + 27) SealedEnumLayoutKt_Layout_prog 40
      (SealedEnumLayoutKt_Layout_prog.drop 40)
      ⟨40, [.bool true], locsIn, {}, hp'⟩ =
    Jvm.runJvmResFast seacHooks1 f SealedEnumLayoutKt_Layout_prog 83
      (SealedEnumLayoutKt_Layout_prog.drop 83)
      ⟨83, [], locs83, {}, hp'⟩ := rfl

private theorem sealedEnumLayout_step_83_to_166 (enumVals : List String) (modTag : String)
    (hp : RuntimeHeap) (locs : Nat → RVal) (f : Nat) :
    let locsIn := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs
      0 (.ext (.sealedEnum enumVals))) 1 (.ext (.callback "content")))
      3 (.ext .sealedEnumMeasurePolicy)) 4 (.ext .composer)) 5 (.i32 0))
      8 (.ext (.modifier modTag))) 10 (.ext .composer)
    let jh1 : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/SealedEnumLayoutKt$Layout$1$1"
          [("$measurePolicy", .ext .sealedEnumMeasurePolicy),
           ("$layoutIdTypes", .ext (.sealedEnum enumVals))]] }
    let hp1 := { hp with rememberedUpdates := hp.rememberedUpdates + 1 }
    ∃ locs166,
      locs166 1 = .ext (.callback "content") ∧ locs166 4 = .ext .composer ∧
      locs166 9 = .heapRef 0 ∧ locs166 10 = .ext .composer ∧
      locs166 13 = .i32 (hp.composerCompositeKeyHash ^^^ (hp.composerCompositeKeyHash >>> 32)).toUInt32 ∧
      locs166 14 = .ext .compLocalMap ∧ locs166 15 = .ext (.modifier modTag) ∧
      locs166 16 = .ext (.uiNodeCallback "Constructor") ∧ locs166 17 = .ext .composer ∧
      locs166 18 = .i32 0 ∧
      Jvm.runJvmResFast seacHooks1 (f + 81) SealedEnumLayoutKt_Layout_prog 83
        (SealedEnumLayoutKt_Layout_prog.drop 83)
        ⟨83, [], locsIn, {}, hp⟩ =
      Jvm.runJvmResFast seacHooks1 f SealedEnumLayoutKt_Layout_prog 166
        (SealedEnumLayoutKt_Layout_prog.drop 166)
        ⟨166, [.bool hp.composerInserting], locs166, jh1, hp1⟩ := by
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    simp [setLocal, initRuntimeJvmState, Jvm.initJvmState]

private theorem sealedEnumLayout_step_166_to_end (enumVals : List String) (modTag : String)
    (ins : Bool) (keyHash : UInt32) (hp : RuntimeHeap) (locs : Nat → RVal) (f : Nat) :
    let locsIn := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      (setLocal locs 1 (.ext (.callback "content"))) 4 (.ext .composer)) 9 (.heapRef 0))
      10 (.ext .composer)) 13 (.i32 keyHash)) 14 (.ext .compLocalMap)) 15 (.ext (.modifier modTag)))
      16 (.ext (.uiNodeCallback "Constructor"))) 17 (.ext .composer)) 18 (.i32 0)
    let jh : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/SealedEnumLayoutKt$Layout$1$1"
          [("$measurePolicy", .ext .sealedEnumMeasurePolicy),
           ("$layoutIdTypes", .ext (.sealedEnum enumVals))]] }
    ∃ endSt,
      Jvm.runJvmResFast seacHooks1 (f + 60) SealedEnumLayoutKt_Layout_prog 166
        (SealedEnumLayoutKt_Layout_prog.drop 166)
        ⟨166, [.bool ins], locsIn, jh, hp⟩ =
        some (.unit, endSt) ∧
      endSt.heap.reusableNodeCount = hp.reusableNodeCount + 1 ∧
      endSt.heap.contentLambdaCalls = hp.contentLambdaCalls + 1 := by
  intro locsIn jh
  let endSt : RState :=
    ⟨225, [], setLocal (setLocal locsIn 20 (.ext .composer)) 21 (.i32 0), jh,
     { hp with reusableNodeCount := hp.reusableNodeCount + 1,
               contentLambdaCalls := hp.contentLambdaCalls + 1 }⟩
  cases ins <;> exact ⟨endSt, rfl, rfl, rfl⟩

/-- Universal bytecode equivalence of `SealedEnumLayoutKt.Layout`: constructs and remembers `$Layout$1$1`,
    emits a reusable Compose UI node (via `createNode` or `useNode`), and invokes `content`. -/
theorem sealedEnumLayout_composable_equiv (enumVals : List String) (modTag : String) (hp : RuntimeHeap) :
    ∃ endSt,
      Jvm.runJvmRes seacHooks1 250 SealedEnumLayoutKt_Layout_prog
        (initRuntimeJvmState
          [(0, .ext (.sealedEnum enumVals)), (1, .ext (.callback "content")), (2, .ext (.modifier modTag)),
           (3, .ext .sealedEnumMeasurePolicy), (4, .ext .composer), (5, .i32 0), (6, .i32 0)] hp {}) =
        some (.unit, endSt) ∧
      endSt.heap.reusableNodeCount = hp.reusableNodeCount + 1 ∧
      endSt.heap.contentLambdaCalls = hp.contentLambdaCalls + 1 := by
  let st0 := initRuntimeJvmState
    [(0, .ext (.sealedEnum enumVals)), (1, .ext (.callback "content")), (2, .ext (.modifier modTag)),
     (3, .ext .sealedEnumMeasurePolicy), (4, .ext .composer), (5, .i32 0), (6, .i32 0)] hp {}
  let locs40 := setLocal (setLocal (setLocal st0.locals 7 (.i32 0)) 8 (.ext (.modifier modTag)))
    10 (.ext .composer)
  let locs40Norm := setLocal (setLocal (setLocal (setLocal locs40 3 (.ext .sealedEnumMeasurePolicy))
    4 (.ext .composer)) 5 (.i32 0)) 10 (.ext .composer)
  have hlocs40Eq : locs40 = locs40Norm := by
    funext i; unfold locs40Norm setLocal
    by_cases h10 : i = 10
    · subst h10; simp [locs40, setLocal]
    · by_cases h5 : i = 5
      · subst h5; simp [locs40, st0, initRuntimeJvmState, Jvm.initJvmState, setLocal]
      · by_cases h4 : i = 4
        · subst h4; simp [locs40, st0, initRuntimeJvmState, Jvm.initJvmState, setLocal]
        · by_cases h3 : i = 3
          · subst h3; simp [locs40, st0, initRuntimeJvmState, Jvm.initJvmState, setLocal]
          · simp [h10, h5, h4, h3]
  have h0 := sealedEnumLayout_step_0_to_40 enumVals modTag hp 213
  have h40_83 : ∃ locs83 d, d ≤ 39 ∧
      locs83 0 = .ext (.sealedEnum enumVals) ∧ locs83 1 = .ext (.callback "content") ∧
      locs83 3 = .ext .sealedEnumMeasurePolicy ∧ locs83 4 = .ext .composer ∧
      locs83 5 = .i32 0 ∧ locs83 8 = .ext (.modifier modTag) ∧ locs83 10 = .ext .composer ∧
      Jvm.runJvmResFast seacHooks1 250 SealedEnumLayoutKt_Layout_prog 0 SealedEnumLayoutKt_Layout_prog st0 =
      Jvm.runJvmResFast seacHooks1 (213 - d) SealedEnumLayoutKt_Layout_prog 83
        (SealedEnumLayoutKt_Layout_prog.drop 83) ⟨83, [], locs83, {}, hp⟩ := by
    cases hch : hp.composerChanged
    · have hhp : hp = { hp with composerChanged := false } := by cases hp; simp at hch; subst hch; rfl
      let locs83 := setLocal (setLocal (setLocal (setLocal locs40Norm 11 (.i32 0)) 12 (.i32 0))
        13 (.ext .composerEmpty)) 14 (.i32 0)
      refine ⟨locs83, 39, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [locs83, locs40Norm, locs40, st0, initRuntimeJvmState, Jvm.initJvmState, setLocal]
      · simp [locs83, locs40Norm, locs40, st0, initRuntimeJvmState, Jvm.initJvmState, setLocal]
      · simp [locs83, locs40Norm, setLocal]
      · simp [locs83, locs40Norm, setLocal]
      · simp [locs83, locs40Norm, setLocal]
      · simp [locs83, locs40Norm, locs40, setLocal]
      · simp [locs83, locs40Norm, setLocal]
      · rw [show (250 : Nat) = 213 + 37 by rfl, h0, hch]
        change Jvm.runJvmResFast seacHooks1 (174 + 39) SealedEnumLayoutKt_Layout_prog 40
          (SealedEnumLayoutKt_Layout_prog.drop 40) ⟨40, [.bool false], locs40, {}, hp⟩ = _
        rw [hlocs40Eq, hhp, sealedEnumLayout_step_40_to_83_false hp locs40 174]
    · have hhp : hp = { hp with composerChanged := true } := by cases hp; simp at hch; subst hch; rfl
      let locs83 := setLocal (setLocal (setLocal (setLocal locs40Norm 11 (.i32 1)) 12 (.i32 0))
        13 (.ext .composerEmpty)) 14 (.i32 0)
      refine ⟨locs83, 27, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [locs83, locs40Norm, locs40, st0, initRuntimeJvmState, Jvm.initJvmState, setLocal]
      · simp [locs83, locs40Norm, locs40, st0, initRuntimeJvmState, Jvm.initJvmState, setLocal]
      · simp [locs83, locs40Norm, setLocal]
      · simp [locs83, locs40Norm, setLocal]
      · simp [locs83, locs40Norm, setLocal]
      · simp [locs83, locs40Norm, locs40, setLocal]
      · simp [locs83, locs40Norm, setLocal]
      · rw [show (250 : Nat) = 213 + 37 by rfl, h0, hch]
        change Jvm.runJvmResFast seacHooks1 (186 + 27) SealedEnumLayoutKt_Layout_prog 40
          (SealedEnumLayoutKt_Layout_prog.drop 40) ⟨40, [.bool true], locs40, {}, hp⟩ = _
        rw [hlocs40Eq, hhp, sealedEnumLayout_step_40_to_83_true hp locs40 186]
  obtain ⟨locs83, d, hd, h83_0, h83_1, h83_3, h83_4, h83_5, h83_8, h83_10, hTo83⟩ := h40_83
  have hlocs83Eq : locs83 = setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs83
      0 (.ext (.sealedEnum enumVals))) 1 (.ext (.callback "content")))
      3 (.ext .sealedEnumMeasurePolicy)) 4 (.ext .composer)) 5 (.i32 0))
      8 (.ext (.modifier modTag))) 10 (.ext .composer) := by
    funext i; unfold setLocal
    by_cases h10 : i = 10
    · subst h10; exact h83_10
    · by_cases h8 : i = 8
      · subst h8; exact h83_8
      · by_cases h5 : i = 5
        · subst h5; exact h83_5
        · by_cases h4 : i = 4
          · subst h4; exact h83_4
          · by_cases h3 : i = 3
            · subst h3; exact h83_3
            · by_cases h1 : i = 1
              · subst h1; exact h83_1
              · by_cases h0' : i = 0
                · subst h0'; exact h83_0
                · simp [h10, h8, h5, h4, h3, h1, h0']
  obtain ⟨locs166, h166_1, h166_4, h166_9, h166_10, h166_13, h166_14, h166_15, h166_16, h166_17, h166_18, h83⟩ :=
    sealedEnumLayout_step_83_to_166 enumVals modTag hp locs83 (213 - d - 81)
  have hlocs166Eq : locs166 = setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      (setLocal (setLocal locs166 1 (.ext (.callback "content"))) 4 (.ext .composer)) 9 (.heapRef 0))
      10 (.ext .composer))
      13 (.i32 (hp.composerCompositeKeyHash ^^^ (hp.composerCompositeKeyHash >>> 32)).toUInt32))
      14 (.ext .compLocalMap)) 15 (.ext (.modifier modTag)))
      16 (.ext (.uiNodeCallback "Constructor"))) 17 (.ext .composer)) 18 (.i32 0) := by
    funext i; unfold setLocal
    by_cases h18 : i = 18
    · subst h18; exact h166_18
    · by_cases h17 : i = 17
      · subst h17; exact h166_17
      · by_cases h16 : i = 16
        · subst h16; exact h166_16
        · by_cases h15 : i = 15
          · subst h15; exact h166_15
          · by_cases h14 : i = 14
            · subst h14; exact h166_14
            · by_cases h13 : i = 13
              · subst h13; exact h166_13
              · by_cases h10 : i = 10
                · subst h10; exact h166_10
                · by_cases h9 : i = 9
                  · subst h9; exact h166_9
                  · by_cases h4 : i = 4
                    · subst h4; exact h166_4
                    · by_cases h1 : i = 1
                      · subst h1; exact h166_1
                      · simp [h18, h17, h16, h15, h14, h13, h10, h9, h4, h1]
  obtain ⟨endSt, h166, hnode, hcont⟩ :=
    sealedEnumLayout_step_166_to_end enumVals modTag hp.composerInserting
      (hp.composerCompositeKeyHash ^^^ (hp.composerCompositeKeyHash >>> 32)).toUInt32
      { hp with rememberedUpdates := hp.rememberedUpdates + 1 } locs166
      (213 - d - 81 - 60)
  have hfast : Jvm.runJvmResFast seacHooks1 250 SealedEnumLayoutKt_Layout_prog 0 SealedEnumLayoutKt_Layout_prog st0 =
      some (.unit, endSt) := by
    rw [hTo83, show 213 - d = (213 - d - 81) + 81 by omega, hlocs83Eq, h83]
    rw [show 213 - d - 81 = (213 - d - 81 - 60) + 60 by omega, hlocs166Eq, h166]
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hfast, hnode, hcont⟩

private def mkMeasureLoopHeap (enumVals : List String) (entries rem : List (String × String)) :
    Jvm.JvmHeap RuntimeExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/ui/util/SealedEnumLayoutKt$Layout$1$1"
        [("$layoutIdTypes", .ext (.sealedEnum enumVals)),
         ("$measurePolicy", .ext .sealedEnumMeasurePolicy)],
      .instance "java/util/LinkedHashMap" [("entries", .ext (.measurableMap entries))],
      .instance "MeasurableIter" [("rem", .ext (.measurableList rem))]
    ] }

private def measureLoopLocs (extra : Nat → RVal) : Nat → RVal :=
  setLocal (setLocal extra 10 (.heapRef 1)) 12 (.heapRef 2)

private theorem measureLoopLocs_eq (locs : Nat → RVal)
    (h10 : locs 10 = .heapRef 1) (h12 : locs 12 = .heapRef 2) :
    locs = measureLoopLocs locs := by
  funext i
  unfold measureLoopLocs setLocal
  by_cases hi12 : i = 12
  · subst hi12; simp [h12]
  · by_cases hi10 : i = 10
    · subst hi10; simp [h10, hi12]
    · simp [hi12, hi10]

private theorem measure_loop_step_31_to_50 (enumVals : List String)
    (entries tl : List (String × String)) (lid tag : String)
    (extra : Nat → RVal) (hp : RuntimeHeap) (f : Nat) :
    let locs1 := setLocal (setLocal (setLocal (setLocal (measureLoopLocs extra)
      13 (.ext (.measurable lid tag))) 14 (.ext (.measurable lid tag))) 16 (.heapRef 1)) 15 (.i32 0)
    Jvm.runJvmResFast seacHooks1 (f + 19) SealedEnumLayoutKt_Layout_1_1_measure_prog 31
      (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 31)
      ⟨31, [], measureLoopLocs extra, mkMeasureLoopHeap enumVals entries ((lid, tag) :: tl), hp⟩ =
    Jvm.runJvmResFast seacHooks1 f SealedEnumLayoutKt_Layout_1_1_measure_prog 50
      (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 50)
      ⟨50, [match entries.find? (fun p => p.1 == lid) with
        | some (_, oldTag) => .ext (.measurable lid oldTag) | none => .null],
        locs1, mkMeasureLoopHeap enumVals (mapPutEntry entries lid tag) tl, hp⟩ := rfl

private theorem measure_loop_step_50_to_31 (v : RVal) (hv : v.isCat2 = false)
    (locs : Nat → RVal) (jh : Jvm.JvmHeap RuntimeExt) (hp : RuntimeHeap) (f : Nat) :
    Jvm.runJvmResFast seacHooks1 (f + 2) SealedEnumLayoutKt_Layout_1_1_measure_prog 50
      (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 50)
      ⟨50, [v], locs, jh, hp⟩ =
    Jvm.runJvmResFast seacHooks1 f SealedEnumLayoutKt_Layout_1_1_measure_prog 31
      (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 31)
      ⟨31, [], locs, jh, hp⟩ := by
  cases v <;> simp [Jvm.JvmVal.isCat2] at hv <;> rfl

private theorem measure_loop_step_nil (enumVals : List String) (entries : List (String × String))
    (extra : Nat → RVal) (hp : RuntimeHeap) (f : Nat) :
    Jvm.runJvmResFast seacHooks1 (f + 3) SealedEnumLayoutKt_Layout_1_1_measure_prog 31
      (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 31)
      ⟨31, [], measureLoopLocs extra, mkMeasureLoopHeap enumVals entries [], hp⟩ =
    Jvm.runJvmResFast seacHooks1 f SealedEnumLayoutKt_Layout_1_1_measure_prog 52
      (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 52)
      ⟨52, [], measureLoopLocs extra, mkMeasureLoopHeap enumVals entries [], hp⟩ := rfl

private theorem sealedEnum_measure_loop_equiv (enumVals : List String) (hp : RuntimeHeap) :
    ∀ (rem entries : List (String × String)) (extra : Nat → RVal) (fuel : Nat),
      21 * rem.length + 4 ≤ fuel →
      ∃ locs' f',
        fuel - (21 * rem.length + 4) ≤ f' ∧
        locs' 0 = extra 0 ∧ locs' 1 = extra 1 ∧ locs' 2 = extra 2 ∧
        locs' 3 = extra 3 ∧ locs' 10 = .heapRef 1 ∧
        Jvm.runJvmResFast seacHooks1 fuel SealedEnumLayoutKt_Layout_1_1_measure_prog 31
          (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 31)
          ⟨31, [], measureLoopLocs extra, mkMeasureLoopHeap enumVals entries rem, hp⟩ =
        Jvm.runJvmResFast seacHooks1 f' SealedEnumLayoutKt_Layout_1_1_measure_prog 52
          (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 52)
          ⟨52, [], locs',
            mkMeasureLoopHeap enumVals (rem.foldl (fun acc p => mapPutEntry acc p.1 p.2) entries) [], hp⟩ := by
  intro rem
  induction rem with
  | nil =>
    intro entries extra fuel hfuel
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    refine ⟨measureLoopLocs extra, m + 1, by omega,
      by simp [measureLoopLocs, setLocal], by simp [measureLoopLocs, setLocal],
      by simp [measureLoopLocs, setLocal], by simp [measureLoopLocs, setLocal],
      by simp [measureLoopLocs, setLocal], ?_⟩
    rw [show m + (21 * ([] : List (String × String)).length + 4) = (m + 1) + 3 by simp]
    exact measure_loop_step_nil enumVals entries extra hp (m + 1)
  | cons hd tl ih =>
    intro entries extra fuel hfuel
    obtain ⟨lid, tag⟩ := hd
    have hsplit : fuel = ((fuel - 21) + 2) + 19 := by simp at hfuel; omega
    rw [hsplit]
    let locs1 := setLocal (setLocal (setLocal (setLocal (measureLoopLocs extra)
      13 (.ext (.measurable lid tag))) 14 (.ext (.measurable lid tag))) 16 (.heapRef 1)) 15 (.i32 0)
    rw [measure_loop_step_31_to_50 enumVals entries tl lid tag extra hp ((fuel - 21) + 2)]
    have hcat2 : (match entries.find? (fun (p : String × String) => p.1 == lid) with
        | some (_, oldTag) => (Jvm.JvmVal.ext (.measurable lid oldTag) : RVal)
        | none => .null).isCat2 = false := by
      cases entries.find? (fun (p : String × String) => p.1 == lid) <;> rfl
    rw [measure_loop_step_50_to_31 _ hcat2 locs1 _ hp (fuel - 21)]
    have hlocsEq : locs1 = measureLoopLocs locs1 :=
      measureLoopLocs_eq locs1 (by simp [locs1, measureLoopLocs, setLocal])
        (by simp [locs1, measureLoopLocs, setLocal])
    have hfuel' : 21 * tl.length + 4 ≤ fuel - 21 := by simp at hfuel; omega
    obtain ⟨locs', f', hf', h0, h1, h2, h3, h10, hrun⟩ :=
      ih (mapPutEntry entries lid tag) locs1 (fuel - 21) hfuel'
    rw [← hlocsEq] at hrun
    refine ⟨locs', f', by simp at hfuel ⊢; omega, ?_, ?_, ?_, ?_, h10, hrun⟩
    · simpa [locs1, measureLoopLocs, setLocal] using h0
    · simpa [locs1, measureLoopLocs, setLocal] using h1
    · simpa [locs1, measureLoopLocs, setLocal] using h2
    · simpa [locs1, measureLoopLocs, setLocal] using h3

private theorem resFast_step_if_icmpne (prog : List JvmInstr) (pc target f : Nat)
    (rest : List JvmInstr) (a b : UInt32) (stk : List RVal) (locs : Nat → RVal)
    (jh : Jvm.JvmHeap RuntimeExt) (hp : RuntimeHeap) :
    Jvm.runJvmResFast seacHooks1 (f + 1) prog pc (.if_icmpne target :: rest)
      ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
    if !(a == b) then
      Jvm.runJvmResFast seacHooks1 f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
    else
      Jvm.runJvmResFast seacHooks1 f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  dsimp only [Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, ↓reduceIte]
  cases a == b <;> rfl

private theorem resFast_step_if_icmpeq (prog : List JvmInstr) (pc target f : Nat)
    (rest : List JvmInstr) (a b : UInt32) (stk : List RVal) (locs : Nat → RVal)
    (jh : Jvm.JvmHeap RuntimeExt) (hp : RuntimeHeap) :
    Jvm.runJvmResFast seacHooks1 (f + 1) prog pc (.if_icmpeq target :: rest)
      ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
    if a == b then
      Jvm.runJvmResFast seacHooks1 f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
    else
      Jvm.runJvmResFast seacHooks1 f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  dsimp only [Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?, ↓reduceIte]
  cases a == b <;> rfl

private theorem measure_step_0_to_31 (enumVals : List String) (ms : List (String × String))
    (constraints : UInt64) (hp : RuntimeHeap) (f : Nat) :
    let jh : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/SealedEnumLayoutKt$Layout$1$1"
          [("$layoutIdTypes", .ext (.sealedEnum enumVals)),
           ("$measurePolicy", .ext .sealedEnumMeasurePolicy)]] }
    let st0 := initRuntimeJvmState
      [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList ms)), (3, .i64 constraints)] hp jh
    let initLocs := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      6 (.ext (.measurableList ms))) 7 (.i32 0))
      8 (.i32 (if (UInt32.ofNat ms.length).toBitVec.slt 16#32 then 16 else UInt32.ofNat ms.length)))
      9 (.ext (.measurableList ms))) 10 (.heapRef 1)) 11 (.i32 0)) 12 (.heapRef 2)
    Jvm.runJvmResFast seacHooks1 (f + 31) SealedEnumLayoutKt_Layout_1_1_measure_prog 0
      SealedEnumLayoutKt_Layout_1_1_measure_prog st0 =
    Jvm.runJvmResFast seacHooks1 f SealedEnumLayoutKt_Layout_1_1_measure_prog 31
      (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 31)
      ⟨31, [], initLocs, mkMeasureLoopHeap enumVals [] ms, hp⟩ := rfl

private theorem measure_step_52_to_61 (enumVals : List String) (ms : List (String × String))
    (constraints : UInt64) (hp : RuntimeHeap) (extra : Nat → RVal) (f : Nat) :
    let locsIn := setLocal (setLocal (setLocal (setLocal (setLocal extra
      0 (.heapRef 0)) 1 (.ext .measureScope)) 2 (.ext (.measurableList ms)))
      3 (.i64 constraints)) 10 (.heapRef 1)
    Jvm.runJvmResFast seacHooks1 (f + 9) SealedEnumLayoutKt_Layout_1_1_measure_prog 52
      (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 52)
      ⟨52, [], locsIn, mkMeasureLoopHeap enumVals (associateByMap ms) [], hp⟩ =
    Jvm.runJvmResFast seacHooks1 f SealedEnumLayoutKt_Layout_1_1_measure_prog 61
      (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 61)
      ⟨61, [.i32 (UInt32.ofNat enumVals.length), .i32 (UInt32.ofNat ms.length)],
        setLocal locsIn 5 (.heapRef 1),
        mkMeasureLoopHeap enumVals (associateByMap ms) [], hp⟩ := rfl

private theorem measure_step_62_to_68 (enumVals : List String) (ms : List (String × String))
    (constraints : UInt64) (hp : RuntimeHeap) (extra : Nat → RVal) (f : Nat) :
    let locs62 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal extra
      0 (.heapRef 0)) 1 (.ext .measureScope)) 2 (.ext (.measurableList ms)))
      3 (.i64 constraints)) 10 (.heapRef 1)) 5 (.heapRef 1)
    Jvm.runJvmResFast seacHooks1 (f + 6) SealedEnumLayoutKt_Layout_1_1_measure_prog 62
      (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 62)
      ⟨62, [], locs62, mkMeasureLoopHeap enumVals (associateByMap ms) [], hp⟩ =
    Jvm.runJvmResFast seacHooks1 f SealedEnumLayoutKt_Layout_1_1_measure_prog 68
      (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 68)
      ⟨68, [.i32 (UInt32.ofNat enumVals.length), .i32 (UInt32.ofNat (associateByMap ms).length)],
        locs62, mkMeasureLoopHeap enumVals (associateByMap ms) [], hp⟩ := rfl

private theorem measure_step_69_to_none (enumVals : List String) (entries : List (String × String))
    (locs : Nat → RVal) (hp : RuntimeHeap) (f : Nat) :
    Jvm.runJvmResFast seacHooks1 (f + 10) SealedEnumLayoutKt_Layout_1_1_measure_prog 69
      (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 69)
      ⟨69, [], locs, mkMeasureLoopHeap enumVals entries [], hp⟩ = none := rfl

private theorem measure_step_74_to_end (enumVals : List String) (ms : List (String × String))
    (constraints : UInt64) (hp : RuntimeHeap) (extra : Nat → RVal) (f : Nat) :
    let locs74 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal extra
      0 (.heapRef 0)) 1 (.ext .measureScope)) 2 (.ext (.measurableList ms)))
      3 (.i64 constraints)) 10 (.heapRef 1)) 5 (.heapRef 1)
    ∃ endSt,
      Jvm.runJvmResFast seacHooks1 (f + 23) SealedEnumLayoutKt_Layout_1_1_measure_prog 74
        (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 74)
        ⟨74, [], locs74, mkMeasureLoopHeap enumVals (associateByMap ms) [], hp⟩ =
      some (.ext (.measureResult (associateByMap ms).length constraints), endSt) :=
  ⟨_, rfl⟩

/-- Universal bytecode equivalence of `SealedEnumLayoutKt$Layout$1$1.measure` via loop induction over
    `measurables.associateBy { it.layoutId }`:
    - When `checkSealedEnumBijection enumVals.length ms = true`, calls `measurePolicy.measure` with the
      built map and returns `.measureResult enumVals.length constraints`.
    - When `checkSealedEnumBijection enumVals.length ms = false` (wrong count or duplicate key), throws
      `IllegalStateException("Check failed.")` (traps to `none`). -/
theorem sealedEnumLayout_measure_equiv (enumVals : List String) (ms : List (String × String))
    (constraints : UInt64) (hp : RuntimeHeap)
    (hlenM : ms.length < 2 ^ 32) (hlenE : enumVals.length < 2 ^ 32) :
    let jh : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/SealedEnumLayoutKt$Layout$1$1"
          [("$layoutIdTypes", .ext (.sealedEnum enumVals)),
           ("$measurePolicy", .ext .sealedEnumMeasurePolicy)]] }
    let fuel := 21 * ms.length + 80
    if checkSealedEnumBijection enumVals.length ms then
      ∃ endSt,
        Jvm.runJvmRes seacHooks1 fuel SealedEnumLayoutKt_Layout_1_1_measure_prog
          (initRuntimeJvmState
            [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList ms)), (3, .i64 constraints)]
            hp jh) =
          some (.ext (.measureResult enumVals.length constraints), endSt)
    else
      Jvm.runJvmRes seacHooks1 fuel SealedEnumLayoutKt_Layout_1_1_measure_prog
        (initRuntimeJvmState
          [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList ms)), (3, .i64 constraints)]
          hp jh) = none := by
  let jh : Jvm.JvmHeap RuntimeExt :=
    { objects := #[.instance "com/alexvanyo/composelife/ui/util/SealedEnumLayoutKt$Layout$1$1"
        [("$layoutIdTypes", .ext (.sealedEnum enumVals)),
         ("$measurePolicy", .ext .sealedEnumMeasurePolicy)]] }
  let st0 := initRuntimeJvmState
    [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList ms)), (3, .i64 constraints)] hp jh
  let initLocs := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
    6 (.ext (.measurableList ms))) 7 (.i32 0))
    8 (.i32 (if (UInt32.ofNat ms.length).toBitVec.slt 16#32 then 16 else UInt32.ofNat ms.length)))
    9 (.ext (.measurableList ms))) 10 (.heapRef 1)) 11 (.i32 0)) 12 (.heapRef 2)
  have hpre := measure_step_0_to_31 enumVals ms constraints hp (21 * ms.length + 49)
  have hinitEq : initLocs = measureLoopLocs initLocs :=
    measureLoopLocs_eq initLocs (by simp [initLocs, setLocal]) (by simp [initLocs, setLocal])
  obtain ⟨locs52, f52, hf52, h0, h1, h2, h3, h10, hloop⟩ :=
    sealedEnum_measure_loop_equiv enumVals hp ms [] initLocs (21 * ms.length + 49) (by omega)
  have hloop' : Jvm.runJvmResFast seacHooks1 (21 * ms.length + 80) SealedEnumLayoutKt_Layout_1_1_measure_prog 0
      SealedEnumLayoutKt_Layout_1_1_measure_prog st0 =
    Jvm.runJvmResFast seacHooks1 f52 SealedEnumLayoutKt_Layout_1_1_measure_prog 52
      (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 52)
      ⟨52, [], locs52, mkMeasureLoopHeap enumVals (associateByMap ms) [], hp⟩ := by
    rw [show 21 * ms.length + 80 = (21 * ms.length + 49) + 31 by omega, hpre]
    change Jvm.runJvmResFast seacHooks1 (21 * ms.length + 49) SealedEnumLayoutKt_Layout_1_1_measure_prog 31
        (SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 31)
        ⟨31, [], initLocs, mkMeasureLoopHeap enumVals [] ms, hp⟩ = _
    rw [hinitEq]
    exact hloop
  have h52eq : locs52 = setLocal (setLocal (setLocal (setLocal (setLocal locs52
      0 (.heapRef 0)) 1 (.ext .measureScope)) 2 (.ext (.measurableList ms))) 3 (.i64 constraints)) 10 (.heapRef 1) := by
    funext i; unfold setLocal
    by_cases hi10 : i = 10
    · subst hi10; exact h10
    · by_cases hi3 : i = 3
      · subst hi3; simpa [initLocs, st0, initRuntimeJvmState, Jvm.initJvmState, setLocal] using h3
      · by_cases hi2 : i = 2
        · subst hi2; simpa [initLocs, st0, initRuntimeJvmState, Jvm.initJvmState, setLocal] using h2
        · by_cases hi1 : i = 1
          · subst hi1; simpa [initLocs, st0, initRuntimeJvmState, Jvm.initJvmState, setLocal] using h1
          · by_cases hi0 : i = 0
            · subst hi0; simpa [initLocs, st0, initRuntimeJvmState, Jvm.initJvmState, setLocal] using h0
            · simp [hi10, hi3, hi2, hi1, hi0]
  have hf40 : 40 ≤ f52 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hf40
  have hMapLe : (associateByMap ms).length ≤ ms.length :=
    (UiCommon.RuntimeUtilsTheorems.sealedEnumBijection_requires_exact_size_and_uniqueness
      enumVals.length ms).2
  have hEq1 : (UInt32.ofNat ms.length == UInt32.ofNat enumVals.length) = (ms.length == enumVals.length) := by
    cases hb : (ms.length == enumVals.length)
    · have hne : ms.length ≠ enumVals.length := by intro h; simp [h] at hb
      apply beq_false_of_ne; intro h
      have hnat := congrArg UInt32.toNat h
      simp [Nat.mod_eq_of_lt hlenM, Nat.mod_eq_of_lt hlenE] at hnat
      exact hne hnat
    · have heq : ms.length = enumVals.length := eq_of_beq hb
      rw [heq]; exact beq_self_eq_true _
  have hEq2 : (UInt32.ofNat (associateByMap ms).length == UInt32.ofNat enumVals.length) =
      ((associateByMap ms).length == enumVals.length) := by
    cases hb : ((associateByMap ms).length == enumVals.length)
    · have hne : (associateByMap ms).length ≠ enumVals.length := by intro h; simp [h] at hb
      apply beq_false_of_ne; intro h
      have hnat := congrArg UInt32.toNat h
      have hltMap : (associateByMap ms).length < 2 ^ 32 := by omega
      simp [Nat.mod_eq_of_lt hltMap, Nat.mod_eq_of_lt hlenE] at hnat
      exact hne hnat
    · have heq : (associateByMap ms).length = enumVals.length := eq_of_beq hb
      rw [heq]; exact beq_self_eq_true _
  have hd61 : SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 61 =
      .if_icmpne 69 :: SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 62 := rfl
  have hd68 : SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 68 =
      .if_icmpeq 74 :: SealedEnumLayoutKt_Layout_1_1_measure_prog.drop 69 := rfl
  have hNoI2l : SealedEnumLayoutKt_Layout_1_1_measure_prog.all notI2l = true := rfl
  unfold checkSealedEnumBijection
  cases hLen : (ms.length == enumVals.length)
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [runJvmRes_eq_runJvmResFast0 seacHooks1 _ hNoI2l _ _ rfl]
    change Jvm.runJvmResFast seacHooks1 (21 * ms.length + 80)
      SealedEnumLayoutKt_Layout_1_1_measure_prog 0 SealedEnumLayoutKt_Layout_1_1_measure_prog st0 = none
    rw [hloop', h52eq, show m + 40 = (m + 31) + 9 by omega,
      measure_step_52_to_61 enumVals ms constraints hp locs52 (m + 31), hd61]
    rw [show m + 31 = (m + 30) + 1 by omega, resFast_step_if_icmpne]
    rw [hEq1, hLen]
    simp only [Bool.not_false, ↓reduceIte]
    rw [show m + 30 = (m + 20) + 10 by omega]
    exact measure_step_69_to_none enumVals (associateByMap ms) _ hp (m + 20)
  · simp only [Bool.true_and]
    cases hMap : ((associateByMap ms).length == enumVals.length)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [runJvmRes_eq_runJvmResFast0 seacHooks1 _ hNoI2l _ _ rfl]
      change Jvm.runJvmResFast seacHooks1 (21 * ms.length + 80)
        SealedEnumLayoutKt_Layout_1_1_measure_prog 0 SealedEnumLayoutKt_Layout_1_1_measure_prog st0 = none
      rw [hloop', h52eq, show m + 40 = (m + 31) + 9 by omega,
        measure_step_52_to_61 enumVals ms constraints hp locs52 (m + 31), hd61]
      rw [show m + 31 = (m + 30) + 1 by omega, resFast_step_if_icmpne]
      rw [hEq1, hLen]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [show m + 30 = (m + 24) + 6 by omega,
        measure_step_62_to_68 enumVals ms constraints hp locs52 (m + 24), hd68]
      rw [show m + 24 = (m + 23) + 1 by omega, resFast_step_if_icmpeq]
      rw [hEq2, hMap]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show m + 23 = (m + 13) + 10 by omega]
      exact measure_step_69_to_none enumVals (associateByMap ms) _ hp (m + 13)
    · simp only [↓reduceIte]
      have hMapLenEq : (associateByMap ms).length = enumVals.length := eq_of_beq hMap
      obtain ⟨endSt, h74⟩ := measure_step_74_to_end enumVals ms constraints hp locs52 m
      refine ⟨endSt, ?_⟩
      rw [runJvmRes_eq_runJvmResFast0 seacHooks1 _ hNoI2l _ _ rfl]
      change Jvm.runJvmResFast seacHooks1 (21 * ms.length + 80)
        SealedEnumLayoutKt_Layout_1_1_measure_prog 0 SealedEnumLayoutKt_Layout_1_1_measure_prog st0 = _
      rw [hloop', h52eq, show m + 40 = (m + 31) + 9 by omega,
        measure_step_52_to_61 enumVals ms constraints hp locs52 (m + 31), hd61]
      rw [show m + 31 = (m + 30) + 1 by omega, resFast_step_if_icmpne]
      rw [hEq1, hLen]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [show m + 30 = (m + 24) + 6 by omega,
        measure_step_62_to_68 enumVals ms constraints hp locs52 (m + 24), hd68]
      rw [show m + 24 = (m + 23) + 1 by omega, resFast_step_if_icmpeq]
      rw [hEq2, hMap]
      simp only [↓reduceIte]
      rw [h74, hMapLenEq]

/-- Direct positive-branch corollary of `sealedEnumLayout_measure_equiv` with a top-level
    `∃ endSt, Jvm.runJvmRes ... = some (...)` conclusion for `#audit_jvm_equiv_axioms`. -/
theorem sealedEnumLayout_measure_valid_equiv (enumVals : List String) (ms : List (String × String))
    (constraints : UInt64) (hp : RuntimeHeap)
    (hlenM : ms.length < 2 ^ 32) (hlenE : enumVals.length < 2 ^ 32)
    (hValid : checkSealedEnumBijection enumVals.length ms = true) :
    let jh : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/SealedEnumLayoutKt$Layout$1$1"
          [("$layoutIdTypes", .ext (.sealedEnum enumVals)),
           ("$measurePolicy", .ext .sealedEnumMeasurePolicy)]] }
    ∃ endSt,
      Jvm.runJvmRes seacHooks1 (21 * ms.length + 80) SealedEnumLayoutKt_Layout_1_1_measure_prog
        (initRuntimeJvmState
          [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList ms)), (3, .i64 constraints)]
          hp jh) =
        some (.ext (.measureResult enumVals.length constraints), endSt) := by
  have h := sealedEnumLayout_measure_equiv enumVals ms constraints hp hlenM hlenE
  simpa [hValid] using h

/-! ### `AnimatedContentKt$defaultTargetRenderingComparator$$inlined$compareBy$1` (2 methods) -/

theorem defaultTargetRenderingComparator_init_equiv (cur : String) (hp : RuntimeHeap) :
    let jh : Jvm.JvmHeap RuntimeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/TargetState$Single" [("current", .str cur)],
          .instance "com/alexvanyo/composelife/ui/util/AnimatedContentKt$defaultTargetRenderingComparator$$inlined$compareBy$1" []
        ] }
    ∃ endSt,
      Jvm.runJvmRes seacHooks1 15
        AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_init_prog
        (initRuntimeJvmState [(0, .heapRef 1), (1, .heapRef 0)] hp jh) = some (.unit, endSt) ∧
      rGetField? endSt.jvmHeap 1 "$targetState$inlined" = some (.heapRef 0) :=
  ⟨_, rfl, rfl⟩

private def mkSingleCompHeap (c : String) : Jvm.JvmHeap RuntimeExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/ui/util/TargetState$Single" [("current", .str c)],
      .instance
        "com/alexvanyo/composelife/ui/util/AnimatedContentKt$defaultTargetRenderingComparator$$inlined$compareBy$1"
        [("$targetState$inlined", .heapRef 0)]
    ] }

private def mkInProgCompHeap (c p : String) : Jvm.JvmHeap RuntimeExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/ui/util/TargetState$InProgress"
        [("current", .str c), ("provisional", .str p)],
      .instance
        "com/alexvanyo/composelife/ui/util/AnimatedContentKt$defaultTargetRenderingComparator$$inlined$compareBy$1"
        [("$targetState$inlined", .heapRef 0)]
    ] }

private theorem comp_single_0_to_43 (c a b : String) (hp : RuntimeHeap) (f : Nat) :
    let st0 := initRuntimeJvmState [(0, .heapRef 1), (1, .str a), (2, .str b)] hp (mkSingleCompHeap c)
    let locs43 := setLocal (setLocal (setLocal st0.locals 3 (.str a)) 4 (.i32 0)) 5 (.heapRef 0)
    Jvm.runJvmValFast seacHooks1 (f + 19)
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 0
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog st0 =
    Jvm.runJvmValFast seacHooks1 f
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 43
      (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 43)
      ⟨43, [.bool (a == c)], locs43, mkSingleCompHeap c, hp⟩ := rfl

private theorem comp_single_43_to_102 (c a b : String) (hp : RuntimeHeap)
    (fa : Bool) (pa : Float32) (hpa : pa = if fa then 1.0 else 2.0) (f : Nat) :
    let st0 := initRuntimeJvmState [(0, .heapRef 1), (1, .str a), (2, .str b)] hp (mkSingleCompHeap c)
    let locs43 := setLocal (setLocal (setLocal st0.locals 3 (.str a)) 4 (.i32 0)) 5 (.heapRef 0)
    Jvm.runJvmValFast seacHooks1 (f + (if fa then 27 else 26))
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 43
      (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 43)
      ⟨43, [.bool fa], locs43, mkSingleCompHeap c, hp⟩ =
    Jvm.runJvmValFast seacHooks1 f
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 102
      (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 102)
      ⟨102, [.bool (b == c)],
        setLocal (setLocal (setLocal (setLocal locs43 3 (.str b)) 7 (.ext (.boxedFloat pa))) 4 (.i32 0))
          5 (.heapRef 0), mkSingleCompHeap c, hp⟩ := by
  cases fa <;> subst hpa <;> rfl

private theorem comp_single_102_to_end (c : String) (pa : Float32) (fb : Bool)
    (locs : Nat → RVal) (hp : RuntimeHeap) (f : Nat) :
    Jvm.runJvmValFast seacHooks1 (f + 15)
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 102
      (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 102)
      ⟨102, [.bool fb], setLocal locs 7 (.ext (.boxedFloat pa)), mkSingleCompHeap c, hp⟩ =
    some (.i32 (javaFloatCompare pa (if fb then 1.0 else 2.0)).toUInt32) := by
  cases fb <;> rfl

private theorem comp_inProg_0_to_18 (c p a b : String) (hp : RuntimeHeap) (f : Nat) :
    let st0 := initRuntimeJvmState [(0, .heapRef 1), (1, .str a), (2, .str b)] hp (mkInProgCompHeap c p)
    let locs18 := setLocal (setLocal (setLocal (setLocal st0.locals 3 (.str a)) 4 (.i32 0))
      5 (.heapRef 0)) 6 (.str a)
    Jvm.runJvmValFast seacHooks1 (f + 18)
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 0
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog st0 =
    Jvm.runJvmValFast seacHooks1 f
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 18
      (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 18)
      ⟨18, [.bool (a == c)], locs18, mkInProgCompHeap c p, hp⟩ := rfl

private theorem comp_inProg_18_false_to_27 (c p a b : String) (hp : RuntimeHeap) (f : Nat) :
    let st0 := initRuntimeJvmState [(0, .heapRef 1), (1, .str a), (2, .str b)] hp (mkInProgCompHeap c p)
    let locs18 := setLocal (setLocal (setLocal (setLocal st0.locals 3 (.str a)) 4 (.i32 0))
      5 (.heapRef 0)) 6 (.str a)
    Jvm.runJvmValFast seacHooks1 (f + 7)
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 18
      (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 18)
      ⟨18, [.bool false], locs18, mkInProgCompHeap c p, hp⟩ =
    Jvm.runJvmValFast seacHooks1 f
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 27
      (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 27)
      ⟨27, [.bool (a == p)], locs18, mkInProgCompHeap c p, hp⟩ := rfl

private theorem comp_inProg_18_true_to_77 (c p a b : String) (hp : RuntimeHeap) (f : Nat) :
    let st0 := initRuntimeJvmState [(0, .heapRef 1), (1, .str a), (2, .str b)] hp (mkInProgCompHeap c p)
    let locs18 := setLocal (setLocal (setLocal (setLocal st0.locals 3 (.str a)) 4 (.i32 0))
      5 (.heapRef 0)) 6 (.str a)
    let locs77 := setLocal (setLocal (setLocal (setLocal (setLocal locs18 3 (.str b))
      7 (.ext (.boxedFloat 1.0))) 4 (.i32 0)) 5 (.heapRef 0)) 6 (.str b)
    Jvm.runJvmValFast seacHooks1 (f + 26)
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 18
      (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 18)
      ⟨18, [.bool true], locs18, mkInProgCompHeap c p, hp⟩ =
    Jvm.runJvmValFast seacHooks1 f
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 77
      (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 77)
      ⟨77, [.bool (b == c)], locs77, mkInProgCompHeap c p, hp⟩ := rfl

private theorem comp_inProg_27_to_77 (c p a b : String) (hp : RuntimeHeap)
    (fap : Bool) (pa : Float32) (hpa : pa = if fap then 0.0 else 2.0) (f : Nat) :
    let st0 := initRuntimeJvmState [(0, .heapRef 1), (1, .str a), (2, .str b)] hp (mkInProgCompHeap c p)
    let locs18 := setLocal (setLocal (setLocal (setLocal st0.locals 3 (.str a)) 4 (.i32 0))
      5 (.heapRef 0)) 6 (.str a)
    let locs77 := setLocal (setLocal (setLocal (setLocal (setLocal locs18 3 (.str b))
      7 (.ext (.boxedFloat pa))) 4 (.i32 0)) 5 (.heapRef 0)) 6 (.str b)
    Jvm.runJvmValFast seacHooks1 (f + (if fap then 26 else 25))
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 27
      (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 27)
      ⟨27, [.bool fap], locs18, mkInProgCompHeap c p, hp⟩ =
    Jvm.runJvmValFast seacHooks1 f
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 77
      (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 77)
      ⟨77, [.bool (b == c)], locs77, mkInProgCompHeap c p, hp⟩ := by
  cases fap <;> subst hpa <;> rfl

private theorem comp_inProg_77_false_to_86 (c p a b : String) (pa : Float32) (hp : RuntimeHeap) (f : Nat) :
    let st0 := initRuntimeJvmState [(0, .heapRef 1), (1, .str a), (2, .str b)] hp (mkInProgCompHeap c p)
    let locs18 := setLocal (setLocal (setLocal (setLocal st0.locals 3 (.str a)) 4 (.i32 0))
      5 (.heapRef 0)) 6 (.str a)
    let locs77 := setLocal (setLocal (setLocal (setLocal (setLocal locs18 3 (.str b))
      7 (.ext (.boxedFloat pa))) 4 (.i32 0)) 5 (.heapRef 0)) 6 (.str b)
    Jvm.runJvmValFast seacHooks1 (f + 7)
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 77
      (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 77)
      ⟨77, [.bool false], locs77, mkInProgCompHeap c p, hp⟩ =
    Jvm.runJvmValFast seacHooks1 f
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 86
      (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 86)
      ⟨86, [.bool (b == p)], locs77, mkInProgCompHeap c p, hp⟩ := rfl

private theorem comp_inProg_77_true_to_end (c p a b : String) (pa : Float32) (hp : RuntimeHeap) (f : Nat) :
    let st0 := initRuntimeJvmState [(0, .heapRef 1), (1, .str a), (2, .str b)] hp (mkInProgCompHeap c p)
    let locs18 := setLocal (setLocal (setLocal (setLocal st0.locals 3 (.str a)) 4 (.i32 0))
      5 (.heapRef 0)) 6 (.str a)
    let locs77 := setLocal (setLocal (setLocal (setLocal (setLocal locs18 3 (.str b))
      7 (.ext (.boxedFloat pa))) 4 (.i32 0)) 5 (.heapRef 0)) 6 (.str b)
    Jvm.runJvmValFast seacHooks1 (f + 20)
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 77
      (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 77)
      ⟨77, [.bool true], locs77, mkInProgCompHeap c p, hp⟩ =
    some (.i32 (javaFloatCompare pa 1.0).toUInt32) := rfl

private theorem comp_inProg_86_to_end (c p a b : String) (pa : Float32) (fbp : Bool)
    (hp : RuntimeHeap) (f : Nat) :
    let st0 := initRuntimeJvmState [(0, .heapRef 1), (1, .str a), (2, .str b)] hp (mkInProgCompHeap c p)
    let locs18 := setLocal (setLocal (setLocal (setLocal st0.locals 3 (.str a)) 4 (.i32 0))
      5 (.heapRef 0)) 6 (.str a)
    let locs77 := setLocal (setLocal (setLocal (setLocal (setLocal locs18 3 (.str b))
      7 (.ext (.boxedFloat pa))) 4 (.i32 0)) 5 (.heapRef 0)) 6 (.str b)
    Jvm.runJvmValFast seacHooks1 (f + 20)
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 86
      (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 86)
      ⟨86, [.bool fbp], locs77, mkInProgCompHeap c p, hp⟩ =
    some (.i32 (javaFloatCompare pa (if fbp then 0.0 else 2.0)).toUInt32) := by
  cases fbp <;> rfl

/-- Universal bytecode equivalence of `defaultTargetRenderingComparator.compare` for EVERY `TargetState`
    (`Single` and `InProgress`) and EVERY pair of target elements `(a, b)`, matching
    `defaultTargetRenderingCompare`. -/
theorem defaultTargetRenderingComparator_compare_equiv (ts : TargetState String Unit)
    (a b : String) (hp : RuntimeHeap) :
    let tsObj : Jvm.HeapObj RuntimeExt :=
      match ts with
      | .single c => .instance "com/alexvanyo/composelife/ui/util/TargetState$Single" [("current", .str c)]
      | .inProgress c p _ _ =>
        .instance "com/alexvanyo/composelife/ui/util/TargetState$InProgress"
          [("current", .str c), ("provisional", .str p)]
    let jh : Jvm.JvmHeap RuntimeExt :=
      { objects := #[
          tsObj,
          .instance
            "com/alexvanyo/composelife/ui/util/AnimatedContentKt$defaultTargetRenderingComparator$$inlined$compareBy$1"
            [("$targetState$inlined", .heapRef 0)]
        ] }
    Jvm.runJvm seacHooks1 120
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog
      (initRuntimeJvmState [(0, .heapRef 1), (1, .str a), (2, .str b)] hp jh) =
      some (.i32 (defaultTargetRenderingCompare ts a b).toUInt32) := by
  cases ts with
  | single c =>
    apply Jvm.runJvm_of_runJvmValFast0 seacHooks1 seacHooks1_hiteZ seacHooks1_hiteNZ 120 _ _ _ rfl
    change Jvm.runJvmValFast seacHooks1 (101 + 19)
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 0
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog
      (initRuntimeJvmState [(0, .heapRef 1), (1, .str a), (2, .str b)] hp (mkSingleCompHeap c)) = _
    rw [comp_single_0_to_43 c a b hp 101]
    have hEnd : ∀ (pa : Float32) (f : Nat) (locs : Nat → RVal),
        locs = setLocal locs 7 (.ext (.boxedFloat pa)) →
        Jvm.runJvmValFast seacHooks1 (f + 15)
          AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 102
          (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 102)
          ⟨102, [.bool (b == c)], locs, mkSingleCompHeap c, hp⟩ =
        some (.i32 (javaFloatCompare pa (if b == c then 1.0 else 2.0)).toUInt32) := by
      intro pa f locs hloc
      rw [hloc]
      exact comp_single_102_to_end c pa (b == c) locs hp f
    have hloc7 : ∀ (pa : Float32) (locs : Nat → RVal),
        setLocal (setLocal (setLocal (setLocal locs 3 (.str b)) 7 (.ext (.boxedFloat pa))) 4 (.i32 0)) 5 (.heapRef 0) =
        setLocal (setLocal (setLocal (setLocal (setLocal locs 3 (.str b)) 7 (.ext (.boxedFloat pa))) 4 (.i32 0))
          5 (.heapRef 0)) 7 (.ext (.boxedFloat pa)) := by
      intro pa locs; funext i; unfold setLocal
      by_cases h7 : i = 7
      · subst h7; simp
      · simp [h7]
    cases ha : (a == c)
    · rw [show (101 : Nat) = 75 + (if false then 27 else 26) by rfl, comp_single_43_to_102 c a b hp false 2.0 rfl 75]
      rw [show (75 : Nat) = 60 + 15 by rfl, hEnd 2.0 60 _ (hloc7 2.0 _)]
      cases hb : (b == c) <;>
        (simp only [defaultTargetRenderingCompare, targetRenderingPriority, ha, hb]; rfl)
    · rw [show (101 : Nat) = 74 + (if true then 27 else 26) by rfl, comp_single_43_to_102 c a b hp true 1.0 rfl 74]
      rw [show (74 : Nat) = 59 + 15 by rfl, hEnd 1.0 59 _ (hloc7 1.0 _)]
      cases hb : (b == c) <;>
        (simp only [defaultTargetRenderingCompare, targetRenderingPriority, ha, hb]; rfl)
  | inProgress c p pr m =>
    apply Jvm.runJvm_of_runJvmValFast0 seacHooks1 seacHooks1_hiteZ seacHooks1_hiteNZ 120 _ _ _ rfl
    change Jvm.runJvmValFast seacHooks1 (102 + 18)
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 0
      AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog
      (initRuntimeJvmState [(0, .heapRef 1), (1, .str a), (2, .str b)] hp (mkInProgCompHeap c p)) = _
    rw [comp_inProg_0_to_18 c p a b hp 102]
    have hTail : ∀ (pa : Float32) (f : Nat),
        let st0 := initRuntimeJvmState [(0, .heapRef 1), (1, .str a), (2, .str b)] hp (mkInProgCompHeap c p)
        let locs18 := setLocal (setLocal (setLocal (setLocal st0.locals 3 (.str a)) 4 (.i32 0))
          5 (.heapRef 0)) 6 (.str a)
        let locs77 := setLocal (setLocal (setLocal (setLocal (setLocal locs18 3 (.str b))
          7 (.ext (.boxedFloat pa))) 4 (.i32 0)) 5 (.heapRef 0)) 6 (.str b)
        Jvm.runJvmValFast seacHooks1 (f + 27)
          AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog 77
          (AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog.drop 77)
          ⟨77, [.bool (b == c)], locs77, mkInProgCompHeap c p, hp⟩ =
        some (.i32 (javaFloatCompare pa (if b == c then 1.0 else if b == p then 0.0 else 2.0)).toUInt32) := by
      intro pa f
      dsimp only
      cases hbc : (b == c)
      · rw [show f + 27 = (f + 20) + 7 by omega, comp_inProg_77_false_to_86 c p a b pa hp (f + 20)]
        exact comp_inProg_86_to_end c p a b pa (b == p) hp f
      · rw [show f + 27 = (f + 7) + 20 by omega]
        exact comp_inProg_77_true_to_end c p a b pa hp (f + 7)
    cases hac : (a == c)
    · rw [show (102 : Nat) = 95 + 7 by rfl, comp_inProg_18_false_to_27 c p a b hp 95]
      cases hap : (a == p)
      · rw [show (95 : Nat) = 70 + (if false then 26 else 25) by rfl,
          comp_inProg_27_to_77 c p a b hp false 2.0 rfl 70]
        rw [show (70 : Nat) = 43 + 27 by rfl, hTail 2.0 43]
        cases hbc : (b == c) <;> cases hbp : (b == p) <;>
          (simp only [defaultTargetRenderingCompare, targetRenderingPriority, hac, hap, hbc, hbp]; rfl)
      · rw [show (95 : Nat) = 69 + (if true then 26 else 25) by rfl,
          comp_inProg_27_to_77 c p a b hp true 0.0 rfl 69]
        rw [show (69 : Nat) = 42 + 27 by rfl, hTail 0.0 42]
        cases hbc : (b == c) <;> cases hbp : (b == p) <;>
          (simp only [defaultTargetRenderingCompare, targetRenderingPriority, hac, hap, hbc, hbp]; rfl)
    · rw [show (102 : Nat) = 76 + 26 by rfl, comp_inProg_18_true_to_77 c p a b hp 76]
      rw [show (76 : Nat) = 49 + 27 by rfl, hTail 1.0 49]
      cases hbc : (b == c) <;> cases hbp : (b == p) <;>
        (simp only [defaultTargetRenderingCompare, targetRenderingPriority, hac, hbc, hbp]; rfl)

/-! ### `AnimatedContentKt$AnimatedContent$ConstraintsCache` (2 methods) -/

theorem constraintsCache_init_and_getCache_equiv (hp : RuntimeHeap) :
    let jh0 : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$ConstraintsCache" []] }
    let jh : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$ConstraintsCache"
          [("cache", .ext .snapshotStateMap)]] }
    (∃ endSt,
      Jvm.runJvmRes seacHooks1 15 AnimatedContentKt_AnimatedContent_ConstraintsCache_init_prog
        (initRuntimeJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) ∧
      rGetField? endSt.jvmHeap 0 "cache" = some (.ext .snapshotStateMap)) ∧
    Jvm.runJvm seacHooks1 10 AnimatedContentKt_AnimatedContent_ConstraintsCache_getCache_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) = some (.ext .snapshotStateMap) :=
  ⟨⟨_, rfl, rfl⟩, rfl⟩

/-! ### `AnimatedContentKt$AnimatedContent$TargetStateLayoutId` (8 methods) -/

theorem targetStateLayoutId_methods_equiv (v v' : String) (hp : RuntimeHeap) :
    let jh0 : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$TargetStateLayoutId" []] }
    let jh : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$TargetStateLayoutId"
          [("value", .str v)]] }
    let jhNull : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$TargetStateLayoutId"
          [("value", .null)]] }
    (∃ endSt,
      Jvm.runJvmRes seacHooks1 15 AnimatedContentKt_AnimatedContent_TargetStateLayoutId_init_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .str v)] hp jh0) = some (.unit, endSt) ∧
      rGetField? endSt.jvmHeap 0 "value" = some (.str v)) ∧
    Jvm.runJvm seacHooks1 10 AnimatedContentKt_AnimatedContent_TargetStateLayoutId_getValue_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) = some (.str (TargetStateLayoutIdModel.mk v).value) ∧
    Jvm.runJvm seacHooks1 10 AnimatedContentKt_AnimatedContent_TargetStateLayoutId_component1_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) = some (.str (TargetStateLayoutIdModel.mk v).value) ∧
    (∃ endSt,
      Jvm.runJvmRes seacHooks1 15 AnimatedContentKt_AnimatedContent_TargetStateLayoutId_copy_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .str v')] hp jh) = some (.heapRef 1, endSt) ∧
      rGetField? endSt.jvmHeap 1 "value" = some (.str v')) ∧
    (∃ endSt,
      Jvm.runJvmRes seacHooks1 20 AnimatedContentKt_AnimatedContent_TargetStateLayoutId_copy_default_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .str v'), (2, .i32 1), (3, .null)] hp jh) =
        some (.heapRef 1, endSt) ∧
      rGetField? endSt.jvmHeap 1 "value" = some (.str v)) ∧
    Jvm.runJvm seacHooks1 10 AnimatedContentKt_AnimatedContent_TargetStateLayoutId_toString_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) = some (.str ("TargetStateLayoutId(value=" ++ v ++ ")")) ∧
    Jvm.runJvm seacHooks1 15 AnimatedContentKt_AnimatedContent_TargetStateLayoutId_hashCode_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) = some (.i32 (runtimeStringHashCode v)) ∧
    Jvm.runJvm seacHooks1 15 AnimatedContentKt_AnimatedContent_TargetStateLayoutId_hashCode_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jhNull) = some (.i32 0) :=
  ⟨⟨_, rfl, rfl⟩, rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl, rfl⟩

private theorem layoutId_equals_step_0_to_18 (v1 v2 : String) (hp : RuntimeHeap) (f : Nat) :
    let jh : Jvm.JvmHeap RuntimeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$TargetStateLayoutId"
            [("value", .str v1)],
          .instance "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$TargetStateLayoutId"
            [("value", .str v2)]
        ] }
    let st0 := initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
    let locs12 := setLocal st0.locals 2 (.heapRef 1)
    Jvm.runJvmValFast seacHooks1 (f + 14) AnimatedContentKt_AnimatedContent_TargetStateLayoutId_equals_prog 0
      AnimatedContentKt_AnimatedContent_TargetStateLayoutId_equals_prog st0 =
    Jvm.runJvmValFast seacHooks1 f AnimatedContentKt_AnimatedContent_TargetStateLayoutId_equals_prog 18
      (AnimatedContentKt_AnimatedContent_TargetStateLayoutId_equals_prog.drop 18)
      ⟨18, [.bool (v1 == v2)], locs12, jh, hp⟩ := rfl

theorem targetStateLayoutId_equals_equiv (v1 v2 : String) (hp : RuntimeHeap) :
    let jh : Jvm.JvmHeap RuntimeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$TargetStateLayoutId"
            [("value", .str v1)],
          .instance "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$TargetStateLayoutId"
            [("value", .str v2)]
        ] }
    Jvm.runJvm seacHooks1 30 AnimatedContentKt_AnimatedContent_TargetStateLayoutId_equals_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) = some (.i32 1) ∧
    Jvm.runJvm seacHooks1 30 AnimatedContentKt_AnimatedContent_TargetStateLayoutId_equals_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .null)] hp jh) = some (.i32 0) ∧
    Jvm.runJvm seacHooks1 30 AnimatedContentKt_AnimatedContent_TargetStateLayoutId_equals_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
      some (.i32 (if v1 == v2 then 1 else 0)) := by
  refine ⟨rfl, rfl, ?_⟩
  apply Jvm.runJvm_of_runJvmValFast0 seacHooks1 seacHooks1_hiteZ seacHooks1_hiteNZ 30 _ _ _ rfl
  change Jvm.runJvmValFast seacHooks1 (16 + 14) AnimatedContentKt_AnimatedContent_TargetStateLayoutId_equals_prog 0
    AnimatedContentKt_AnimatedContent_TargetStateLayoutId_equals_prog _ = _
  rw [layoutId_equals_step_0_to_18 v1 v2 hp 16]
  cases heq : (v1 == v2) <;> rfl

end UiCommon.KotlinJvmVerification

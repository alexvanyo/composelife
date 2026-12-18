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

namespace UiCommon.KotlinJvmVerification

open UiCommon.RuntimeUtilsJvmSemantics
open UiCommon.KotlinJvmBytecode
open UiCommon.RuntimeUtilsModel

set_option maxRecDepth 8000

/-! ### Layered Lifted-Bytecode Dispatch Hooks for `AnimatedWindowInsetsPadding` -/

/-- Level 0 hooks: dispatch `lambda$0$5`, `lambda$0$6`, and `$animatedInsets$1$1.<init>` to their lifted progs. -/
def awiHooks0 : Jvm.JvmHooks RuntimeExt RuntimeHeap :=
  { runtimeBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1",
          "<init>",
          "(Ljava/lang/String;Landroidx/compose/runtime/MutableState;Lkotlinx/coroutines/CoroutineScope;Landroidx/compose/animation/core/AnimationSpec;Landroidx/compose/runtime/MutableState;Landroidx/compose/foundation/layout/WindowInsets;Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/MutableState;)V",
          topA :: rightA :: leftA :: consSt :: targIn :: botA :: spec :: scope :: placed :: lbl :: recv :: rest =>
        match Jvm.runJvmResFast runtimeBaseHooks 40
            AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_init_prog 0
            AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_init_prog
            (initRuntimeJvmState
              [(0, recv), (1, lbl), (2, placed), (3, scope), (4, spec), (5, botA),
               (6, targIn), (7, consSt), (8, leftA), (9, rightA), (10, topA)]
              st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => runtimeBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt",
          "animatedWindowInsetsPadding$lambda$0$5",
          "(Landroidx/compose/runtime/MutableState;)Z", sVal :: rest =>
        match Jvm.runJvmResFast runtimeBaseHooks 20
            AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_5_prog 0
            AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_5_prog
            (initRuntimeJvmState [(0, sVal)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt",
          "animatedWindowInsetsPadding$lambda$0$6",
          "(Landroidx/compose/runtime/MutableState;Z)V", bVal :: sVal :: rest =>
        match Jvm.runJvmResFast runtimeBaseHooks 25
            AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_6_prog 0
            AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_6_prog
            (initRuntimeJvmState [(0, sVal), (1, bVal)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => runtimeBaseHooks.stepInvokeStatic st cls method desc }

/-- Level 1 hooks: add `access$...$lambda$0$5` and `animatedWindowInsetsPadding` dispatches. -/
def awiHooks1 : Jvm.JvmHooks RuntimeExt RuntimeHeap :=
  { awiHooks0 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt",
          "access$animatedWindowInsetsPadding$lambda$0$5",
          "(Landroidx/compose/runtime/MutableState;)Z", sVal :: rest =>
        match Jvm.runJvmResFast awiHooks0 10
            AnimatedWindowInsetsPaddingKt_access_animatedWindowInsetsPadding_lambda_0_5_prog 0
            AnimatedWindowInsetsPaddingKt_access_animatedWindowInsetsPadding_lambda_0_5_prog
            (initRuntimeJvmState [(0, sVal)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt",
          "animatedWindowInsetsPadding",
          "(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/layout/WindowInsets;Landroidx/compose/animation/core/AnimationSpec;Ljava/lang/String;)Landroidx/compose/ui/Modifier;",
          lbl :: spec :: target :: modVal :: rest =>
        match Jvm.runJvmResFast awiHooks0 30 AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_prog 0
            AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_prog
            (initRuntimeJvmState [(0, modVal), (1, target), (2, spec), (3, lbl)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => awiHooks0.stepInvokeStatic st cls method desc }

/-- Level 2 hooks: dispatch `$animatedInsets$1$1.animateTo` directly to its lifted `*_prog`. -/
def awiHooks2 : Jvm.JvmHooks RuntimeExt RuntimeHeap :=
  { awiHooks1 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1",
          "animateTo", "(Landroidx/compose/runtime/MutableState;I)I", target :: stateVal :: recv :: rest =>
        match Jvm.runJvmResFast awiHooks1 80
            AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog 0
            AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog
            (initRuntimeJvmState [(0, recv), (1, stateVal), (2, target)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => awiHooks1.stepInvokeSpecial st cls method desc }

/-- Build a JVM heap containing an initialized `$animatedInsets$1$1` object at ref `0`,
    `isPlacedState` at ref `1`, `consumedState` at ref `2`, side `MutableState`s at refs `3..6`
    (`left=3, top=4, right=5, bottom=6`), and optional existing `Animatable` at ref `7`. -/
def mkAnimatedInsetsHeap (label : String) (isPlaced : Bool)
    (target consumed : WindowInsetsValues) (curAnim : Option AnimatableIntState) :
    Jvm.JvmHeap RuntimeExt :=
  let animRef : RVal := match curAnim with | some _ => .heapRef 7 | none => .null
  let base : Array (Jvm.HeapObj RuntimeExt) := #[
    .instance
      "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1"
      [("$label", .str label),
       ("$isPlaced$delegate", .heapRef 1),
       ("$scope", .ext .coroutineScope),
       ("$animationSpec", .ext (.animationSpec "spec")),
       ("$bottomAnimatable", .heapRef 6),
       ("$targetWindowInsets", .ext (.windowInsets target)),
       ("$consumedWindowInsetsState", .heapRef 2),
       ("$leftAnimatable", .heapRef 3),
       ("$rightAnimatable", .heapRef 5),
       ("$topAnimatable", .heapRef 4)],
    .instance "androidx/compose/runtime/MutableState" [("value", .boxedBool isPlaced)],
    .instance "androidx/compose/runtime/MutableState" [("value", .ext (.windowInsets consumed))],
    .instance "androidx/compose/runtime/MutableState" [("value", animRef)],
    .instance "androidx/compose/runtime/MutableState" [("value", animRef)],
    .instance "androidx/compose/runtime/MutableState" [("value", animRef)],
    .instance "androidx/compose/runtime/MutableState" [("value", animRef)]
  ]
  match curAnim with
  | none => { objects := base }
  | some cur =>
    { objects := base.push (.instance "androidx/compose/animation/core/Animatable"
        [("value", .boxedInt cur.value), ("targetValue", .boxedInt cur.targetValue),
         ("label", .str cur.label)]) }

/-! ### `AnimatedWindowInsetsPaddingKt` Top-Level & Delegate Methods (7 methods) -/

theorem animatedWindowInsetsPadding_and_default_equiv (modTag specTag label : String)
    (w : WindowInsetsValues) (hp : RuntimeHeap) :
    Jvm.runJvm awiHooks1 30 AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_prog
      (initRuntimeJvmState
        [(0, .ext (.modifier modTag)), (1, .ext (.windowInsets w)),
         (2, .ext (.animationSpec specTag)), (3, .str label)] hp {}) =
      some (.ext (.modifier (modTag ++ "+composed:" ++ label))) ∧
    Jvm.runJvm awiHooks1 40 AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_default_prog
      (initRuntimeJvmState
        [(0, .ext (.modifier modTag)), (1, .ext (.windowInsets w)),
         (2, .null), (3, .null), (4, .i32 6), (5, .null)] hp {}) =
      some (.ext (.modifier (modTag ++ "+composed:WindowInsetsPaddingAnimation"))) ∧
    Jvm.runJvm awiHooks1 40 AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_default_prog
      (initRuntimeJvmState
        [(0, .ext (.modifier modTag)), (1, .ext (.windowInsets w)),
         (2, .ext (.animationSpec specTag)), (3, .str label), (4, .i32 0), (5, .null)] hp {}) =
      some (.ext (.modifier (modTag ++ "+composed:" ++ label))) := by
  refine ⟨rfl, ?_, rfl⟩
  have h : Jvm.runJvm awiHooks1 40 AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_default_prog
      (initRuntimeJvmState
        [(0, .ext (.modifier modTag)), (1, .ext (.windowInsets w)),
         (2, .null), (3, .null), (4, .i32 6), (5, .null)] hp {}) =
      some (.ext (.modifier ((modTag ++ "+composed:") ++ "WindowInsetsPaddingAnimation"))) := rfl
  simpa [String.append_assoc] using h

theorem animatedWindowInsetsPadding_state_lambdas_equiv (b b' : Bool)
    (w0 w1 : WindowInsetsValues) (hp : RuntimeHeap) :
    let jhBool : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "androidx/compose/runtime/MutableState" [("value", .boxedBool b)]] }
    let jhWin : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "androidx/compose/runtime/MutableState" [("value", .ext (.windowInsets w0))]] }
    Jvm.runJvm awiHooks1 20 AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_5_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jhBool) = some (.i32 (if b then 1 else 0)) ∧
    Jvm.runJvm awiHooks1 20 AnimatedWindowInsetsPaddingKt_access_animatedWindowInsetsPadding_lambda_0_5_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jhBool) = some (.i32 (if b then 1 else 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes awiHooks1 25 AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_6_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .bool b')] hp jhBool) = some (.unit, endSt) ∧
      rGetField? endSt.jvmHeap 0 "value" = some (.boxedBool b')) ∧
    (∃ endSt,
      Jvm.runJvmRes awiHooks1 20 AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_9_0_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .ext .layoutCoords)] hp jhBool) =
        some (.ext .unitObj, endSt) ∧
      rGetField? endSt.jvmHeap 0 "value" = some (.boxedBool true)) ∧
    (∃ endSt,
      Jvm.runJvmRes awiHooks1 15 AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_10_0_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .ext (.windowInsets w1))] hp jhWin) =
        some (.ext .unitObj, endSt) ∧
      rGetField? endSt.jvmHeap 0 "value" = some (.ext (.windowInsets w1))) := by
  cases b <;> cases b' <;> exact ⟨rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

private def mkAwiLambdaHeap4 : Jvm.JvmHeap RuntimeExt :=
  { objects := #[
      .instance "androidx/compose/runtime/MutableState" [("value", .null)],
      .instance "androidx/compose/runtime/MutableState" [("value", .null)],
      .instance "androidx/compose/runtime/MutableState" [("value", .null)],
      .instance "androidx/compose/runtime/MutableState" [("value", .null)]
    ] }

private def mkAwiLambdaHeap6 : Jvm.JvmHeap RuntimeExt :=
  { objects := #[
      .instance "androidx/compose/runtime/MutableState" [("value", .null)],
      .instance "androidx/compose/runtime/MutableState" [("value", .null)],
      .instance "androidx/compose/runtime/MutableState" [("value", .null)],
      .instance "androidx/compose/runtime/MutableState" [("value", .null)],
      .instance "androidx/compose/runtime/MutableState" [("value", .boxedBool false)],
      .instance "androidx/compose/runtime/MutableState" [("value", .ext (.windowInsets ⟨0, 0, 0, 0⟩))]
    ] }

private def mkAwiLambdaHeap7 (specTag label : String) (w : WindowInsetsValues) : Jvm.JvmHeap RuntimeExt :=
  { objects := #[
      .instance "androidx/compose/runtime/MutableState" [("value", .null)],
      .instance "androidx/compose/runtime/MutableState" [("value", .null)],
      .instance "androidx/compose/runtime/MutableState" [("value", .null)],
      .instance "androidx/compose/runtime/MutableState" [("value", .null)],
      .instance "androidx/compose/runtime/MutableState" [("value", .boxedBool false)],
      .instance "androidx/compose/runtime/MutableState" [("value", .ext (.windowInsets ⟨0, 0, 0, 0⟩))],
      .instance
        "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1"
        [("$topAnimatable", .heapRef 1), ("$rightAnimatable", .heapRef 2), ("$leftAnimatable", .heapRef 0),
         ("$consumedWindowInsetsState", .heapRef 5), ("$targetWindowInsets", .ext (.windowInsets w)),
         ("$bottomAnimatable", .heapRef 3), ("$animationSpec", .ext (.animationSpec specTag)),
         ("$scope", .ext .coroutineScope), ("$isPlaced$delegate", .heapRef 4), ("$label", .str label)]
    ] }

private theorem awi_lambda0_step_0_to_178 (modTag specTag label : String)
    (w : WindowInsetsValues) (hp : RuntimeHeap) (f : Nat) :
    let st0 := initRuntimeJvmState
      [(0, .ext (.windowInsets w)), (1, .ext (.animationSpec specTag)), (2, .str label),
       (3, .ext (.modifier modTag)), (4, .ext .composer), (5, .i32 0)] hp {}
    ∃ locs178,
      locs178 0 = .ext (.windowInsets w) ∧ locs178 1 = .ext (.animationSpec specTag) ∧
      locs178 2 = .str label ∧ locs178 3 = .ext (.modifier modTag) ∧
      locs178 4 = .ext .composer ∧ locs178 6 = .heapRef 0 ∧ locs178 7 = .heapRef 1 ∧
      locs178 8 = .heapRef 2 ∧ locs178 10 = .heapRef 3 ∧
      Jvm.runJvmResFast awiHooks1 (f + 169) AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog 0
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog st0 =
      Jvm.runJvmResFast awiHooks1 f AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog 178
        (AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog.drop 178)
        ⟨178, [], locs178, mkAwiLambdaHeap4,
          { hp with rememberedUpdates := hp.rememberedUpdates + 1 + 1 + 1 + 1 }⟩ := by
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    simp [initRuntimeJvmState, Jvm.initJvmState, setLocal]

private theorem awi_lambda0_step_178_to_322 (modTag specTag label : String)
    (w : WindowInsetsValues) (hp : RuntimeHeap) (locs : Nat → RVal) (f : Nat) :
    let locsIn := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs
      0 (.ext (.windowInsets w))) 1 (.ext (.animationSpec specTag))) 2 (.str label))
      3 (.ext (.modifier modTag))) 4 (.ext .composer)) 6 (.heapRef 0)) 7 (.heapRef 1))
      8 (.heapRef 2)) 10 (.heapRef 3)
    ∃ locs322,
      locs322 0 = .ext (.windowInsets w) ∧ locs322 1 = .ext (.animationSpec specTag) ∧
      locs322 2 = .str label ∧ locs322 3 = .ext (.modifier modTag) ∧
      locs322 4 = .ext .composer ∧ locs322 6 = .heapRef 0 ∧ locs322 7 = .heapRef 1 ∧
      locs322 8 = .heapRef 2 ∧ locs322 9 = .heapRef 3 ∧ locs322 10 = .heapRef 4 ∧
      locs322 11 = .ext .coroutineScope ∧ locs322 13 = .heapRef 5 ∧
      Jvm.runJvmResFast awiHooks1 (f + 141) AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog 178
        (AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog.drop 178)
        ⟨178, [], locsIn, mkAwiLambdaHeap4, hp⟩ =
      Jvm.runJvmResFast awiHooks1 f AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog 322
        (AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog.drop 322)
        ⟨322, [], locs322, mkAwiLambdaHeap6,
          { hp with rememberedUpdates := hp.rememberedUpdates + 1 + 1 + 1 }⟩ := by
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    simp [setLocal, mkAwiLambdaHeap4]

private theorem awi_lambda0_step_322_to_336 (modTag specTag label : String)
    (w : WindowInsetsValues) (changed : Bool) (hp : RuntimeHeap) (hch : hp.composerChanged = changed)
    (locs : Nat → RVal) (f : Nat) :
    let locsIn := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      (setLocal (setLocal (setLocal locs 0 (.ext (.windowInsets w))) 1 (.ext (.animationSpec specTag)))
      2 (.str label)) 3 (.ext (.modifier modTag))) 4 (.ext .composer)) 6 (.heapRef 0)) 7 (.heapRef 1))
      8 (.heapRef 2)) 9 (.heapRef 3)) 10 (.heapRef 4)) 11 (.ext .coroutineScope)) 13 (.heapRef 5)
    let locs336 := setLocal (setLocal locsIn 12 (.heapRef 5)) 15 (.ext .composer)
    Jvm.runJvmResFast awiHooks1 (f + 14)
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog 322
      (AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog.drop 322)
      ⟨322, [], locsIn, mkAwiLambdaHeap6, hp⟩ =
    Jvm.runJvmResFast awiHooks1 f AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog 336
      (AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog.drop 336)
      ⟨336, [.bool changed, .bool changed], locs336, mkAwiLambdaHeap6, hp⟩ := by
  cases hp with
  | mk _ _ _ _ _ _ _ ch _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp only at hch; subst hch; rfl

private theorem awi_lambda0_step_336_to_380 (modTag specTag label : String)
    (w : WindowInsetsValues) (changed : Bool) (hp : RuntimeHeap)
    (locs : Nat → RVal) (f : Nat) :
    let locsIn := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      (setLocal (setLocal (setLocal locs 0 (.ext (.windowInsets w))) 1 (.ext (.animationSpec specTag)))
      2 (.str label)) 3 (.ext (.modifier modTag))) 4 (.ext .composer)) 6 (.heapRef 0)) 7 (.heapRef 1))
      8 (.heapRef 2)) 9 (.heapRef 3)) 10 (.heapRef 4)) 11 (.ext .coroutineScope)) 13 (.heapRef 5)
    let locs336 := setLocal (setLocal locsIn 12 (.heapRef 5)) 15 (.ext .composer)
    ∃ locs380,
      locs380 3 = .ext (.modifier modTag) ∧ locs380 4 = .ext .composer ∧
      locs380 10 = .heapRef 4 ∧ locs380 12 = .heapRef 5 ∧ locs380 14 = .heapRef 6 ∧
      Jvm.runJvmResFast awiHooks1 (f + (if changed then 39 else 43))
        AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog 336
        (AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog.drop 336)
        ⟨336, [.bool changed, .bool changed], locs336, mkAwiLambdaHeap6, hp⟩ =
      Jvm.runJvmResFast awiHooks1 f AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog 380
        (AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog.drop 380)
        ⟨380, [], locs380, mkAwiLambdaHeap7 specTag label w,
          { hp with rememberedUpdates := hp.rememberedUpdates + 1 }⟩ := by
  cases changed
  · refine ⟨_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> simp [setLocal, mkAwiLambdaHeap6]
  · refine ⟨_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> simp [setLocal, mkAwiLambdaHeap6]

private theorem awi_lambda0_step_380_to_end (modTag specTag label : String)
    (w : WindowInsetsValues) (hp : RuntimeHeap) (locs : Nat → RVal) (f : Nat) :
    let locsIn := setLocal (setLocal (setLocal (setLocal (setLocal locs
      3 (.ext (.modifier modTag))) 4 (.ext .composer)) 10 (.heapRef 4)) 12 (.heapRef 5)) 14 (.heapRef 6)
    ∃ endSt,
      Jvm.runJvmResFast awiHooks1 (f + 100) AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog 380
        (AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog.drop 380)
        ⟨380, [], locsIn, mkAwiLambdaHeap7 specTag label w, hp⟩ =
      some (.ext (.modifier (((modTag ++ "+onPlaced") ++ "+onConsumed") ++ "+insetsPadding")), endSt) :=
  ⟨_, rfl⟩

/-- Universal bytecode equivalence of `animatedWindowInsetsPadding$lambda$0` (the 476-instruction `composed` body):
    allocates the 4 animatable states, `isPlaced = false`, `consumed = Zero`, constructs `$animatedInsets$1$1`,
    and wires `onPlaced`, `onConsumedWindowInsetsChanged`, and `windowInsetsPadding`. -/
theorem animatedWindowInsetsPadding_composed_lambda_equiv (modTag specTag label : String)
    (w : WindowInsetsValues) (hp : RuntimeHeap) :
    ∃ endSt,
      Jvm.runJvmRes awiHooks1 500 AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog
        (initRuntimeJvmState
          [(0, .ext (.windowInsets w)), (1, .ext (.animationSpec specTag)), (2, .str label),
           (3, .ext (.modifier modTag)), (4, .ext .composer), (5, .i32 0)] hp {}) =
        some (.ext (.modifier (modTag ++ "+onPlaced+onConsumed+insetsPadding")), endSt) := by
  let st0 := initRuntimeJvmState
    [(0, .ext (.windowInsets w)), (1, .ext (.animationSpec specTag)), (2, .str label),
     (3, .ext (.modifier modTag)), (4, .ext .composer), (5, .i32 0)] hp {}
  obtain ⟨locs178, h178_0, h178_1, h178_2, h178_3, h178_4, h178_6, h178_7, h178_8, h178_10, h0⟩ :=
    awi_lambda0_step_0_to_178 modTag specTag label w hp 331
  let hp1 := { hp with rememberedUpdates := hp.rememberedUpdates + 1 + 1 + 1 + 1 }
  have h178Eq : locs178 = setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      (setLocal locs178 0 (.ext (.windowInsets w))) 1 (.ext (.animationSpec specTag))) 2 (.str label))
      3 (.ext (.modifier modTag))) 4 (.ext .composer)) 6 (.heapRef 0)) 7 (.heapRef 1))
      8 (.heapRef 2)) 10 (.heapRef 3) := by
    funext i; unfold setLocal
    by_cases h10 : i = 10
    · subst h10; exact h178_10
    · by_cases h8 : i = 8
      · subst h8; exact h178_8
      · by_cases h7 : i = 7
        · subst h7; exact h178_7
        · by_cases h6 : i = 6
          · subst h6; exact h178_6
          · by_cases h4 : i = 4
            · subst h4; exact h178_4
            · by_cases h3 : i = 3
              · subst h3; exact h178_3
              · by_cases h2 : i = 2
                · subst h2; exact h178_2
                · by_cases h1 : i = 1
                  · subst h1; exact h178_1
                  · by_cases h0' : i = 0
                    · subst h0'; exact h178_0
                    · simp [h10, h8, h7, h6, h4, h3, h2, h1, h0']
  obtain ⟨locs322, h322_0, h322_1, h322_2, h322_3, h322_4, h322_6, h322_7, h322_8, h322_9, h322_10,
      h322_11, h322_13, h178⟩ :=
    awi_lambda0_step_178_to_322 modTag specTag label w hp1 locs178 190
  let hp2 := { hp1 with rememberedUpdates := hp1.rememberedUpdates + 1 + 1 + 1 }
  have h322Eq : locs322 = setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      (setLocal (setLocal (setLocal (setLocal locs322 0 (.ext (.windowInsets w)))
      1 (.ext (.animationSpec specTag))) 2 (.str label)) 3 (.ext (.modifier modTag))) 4 (.ext .composer))
      6 (.heapRef 0)) 7 (.heapRef 1)) 8 (.heapRef 2)) 9 (.heapRef 3)) 10 (.heapRef 4))
      11 (.ext .coroutineScope)) 13 (.heapRef 5) := by
    funext i; unfold setLocal
    by_cases h13 : i = 13
    · subst h13; exact h322_13
    · by_cases h11 : i = 11
      · subst h11; exact h322_11
      · by_cases h10 : i = 10
        · subst h10; exact h322_10
        · by_cases h9 : i = 9
          · subst h9; exact h322_9
          · by_cases h8 : i = 8
            · subst h8; exact h322_8
            · by_cases h7 : i = 7
              · subst h7; exact h322_7
              · by_cases h6 : i = 6
                · subst h6; exact h322_6
                · by_cases h4 : i = 4
                  · subst h4; exact h322_4
                  · by_cases h3 : i = 3
                    · subst h3; exact h322_3
                    · by_cases h2 : i = 2
                      · subst h2; exact h322_2
                      · by_cases h1 : i = 1
                        · subst h1; exact h322_1
                        · by_cases h0' : i = 0
                          · subst h0'; exact h322_0
                          · simp [h13, h11, h10, h9, h8, h7, h6, h4, h3, h2, h1, h0']
  let d := if hp2.composerChanged then 39 else 43
  have h322_336 :=
    awi_lambda0_step_322_to_336 modTag specTag label w hp2.composerChanged hp2 rfl locs322 176
  obtain ⟨locs380, h380_3, h380_4, h380_10, h380_12, h380_14, h336_380⟩ :=
    awi_lambda0_step_336_to_380 modTag specTag label w hp2.composerChanged hp2 locs322 (176 - d)
  have h380Eq : locs380 = setLocal (setLocal (setLocal (setLocal (setLocal locs380
      3 (.ext (.modifier modTag))) 4 (.ext .composer)) 10 (.heapRef 4)) 12 (.heapRef 5)) 14 (.heapRef 6) := by
    funext i; unfold setLocal
    by_cases h14 : i = 14
    · subst h14; exact h380_14
    · by_cases h12 : i = 12
      · subst h12; exact h380_12
      · by_cases h10 : i = 10
        · subst h10; exact h380_10
        · by_cases h4 : i = 4
          · subst h4; exact h380_4
          · by_cases h3 : i = 3
            · subst h3; exact h380_3
            · simp [h14, h12, h10, h4, h3]
  have hdLe : d ≤ 43 := by dsimp only [d]; split <;> omega
  obtain ⟨endSt, h380⟩ :=
    awi_lambda0_step_380_to_end modTag specTag label w
      { hp2 with rememberedUpdates := hp2.rememberedUpdates + 1 } locs380 (176 - d - 100)
  have hfast : Jvm.runJvmResFast awiHooks1 500 AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog 0
      AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog st0 =
      some (.ext (.modifier (((modTag ++ "+onPlaced") ++ "+onConsumed") ++ "+insetsPadding")), endSt) := by
    rw [show (500 : Nat) = 331 + 169 by rfl, h0]
    rw [show (331 : Nat) = 190 + 141 by rfl, h178Eq, h178]
    rw [show (190 : Nat) = 176 + 14 by rfl, h322Eq, h322_336]
    rw [show (176 : Nat) = (176 - d) + d by omega, h336_380]
    rw [show 176 - d = (176 - d - 100) + 100 by omega, h380Eq, h380]
  have hres := Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hfast
  refine ⟨endSt, ?_⟩
  simpa [String.append_assoc] using hres

end UiCommon.KotlinJvmVerification

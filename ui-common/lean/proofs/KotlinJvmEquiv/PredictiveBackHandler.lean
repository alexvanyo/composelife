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
import proofs.KotlinJvmEquiv.PredictiveBackTypes

namespace UiCommon.KotlinJvmVerification

open UiCommon.RuntimeUtilsJvmSemantics
open UiCommon.KotlinJvmBytecode
open UiCommon.RuntimeUtilsModel

set_option maxRecDepth 8000

private def mkHandlerHeap5 (id : String) (isCompleted : Bool) : Jvm.JvmHeap RuntimeExt :=
  { objects := (mkHolderHeap id isCompleted (.ext .backStateNotRunning)).objects ++ #[
      .instance "androidx/compose/runtime/MutableState" [("value", .ext (.callback "onBack"))],
      .instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo" [("id", .ext (.uuid id))]
    ] }

private def mkHandlerHeap6 (id : String) (isCompleted : Bool) : Jvm.JvmHeap RuntimeExt :=
  { objects := (mkHandlerHeap5 id isCompleted).objects.push
      (.instance "kotlin/jvm/functions/Function0"
        [("bsm", .str "REF_invokeStatic com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt.CompletablePredictiveBackStateHandler$lambda$1$0:(Lcom/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateHolder;Landroidx/compose/runtime/State;)Lkotlin/Unit;"),
         ("c0", .heapRef 2), ("c1", .heapRef 3)]) }

private theorem handler_step_0_to_123 (id : String) (enabled isCompleted : Bool)
    (chArg : UInt32) (hchArg : chArg = 0 ∨ chArg = 1)
    (hp : RuntimeHeap) (hExec : hp.composerShouldExecute = true) (hChanged : hp.composerChanged = true)
    (f : Nat) :
    let jh := mkHolderHeap id isCompleted (.ext .backStateNotRunning)
    let st0 := initRuntimeJvmState [(0, .heapRef 2), (1, .bool enabled), (2, .ext (.callback "onBack")),
      (3, .ext .composer), (4, .i32 chArg)] hp jh
    let dirty : UInt32 := if chArg == 0 then 292 else 293
    ∃ locs123,
      locs123 0 = .heapRef 2 ∧ locs123 1 = .bool enabled ∧ locs123 2 = .ext (.callback "onBack") ∧
      locs123 3 = .ext .composer ∧ locs123 4 = .i32 chArg ∧ locs123 5 = .i32 dirty ∧ locs123 6 = .heapRef 3 ∧
      Jvm.runJvmResFast pbHooks2 (f + 107) PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog 0
        PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog st0 =
      Jvm.runJvmResFast pbHooks2 f PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog 123
        (PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog.drop 123)
        ⟨123, [.bool enabled, .ext (.navEventState id)], locs123, mkHandlerHeap5 id isCompleted, hp⟩ := by
  cases hp with
  | mk _ _ _ _ _ shouldExec _ changed _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp only at hExec hChanged; subst hExec hChanged
    rcases hchArg with rfl | rfl <;>
      (refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
        (simp [initRuntimeJvmState, Jvm.initJvmState, setLocal, mkHolderHeap]; try rfl))

private theorem handler_step_123_to_131 (id : String) (enabled isCompleted : Bool)
    (hp : RuntimeHeap) (locs : Nat → RVal) (f : Nat) :
    let locsIn := setLocal locs 0 (.heapRef 2)
    let expFlag : UInt32 := if isHandlerBackEnabled enabled (holderValue isCompleted .notRunning) then 1 else 0
    let steps : Nat := if enabled then (if isCompleted then 6 else 7) else 2
    Jvm.runJvmResFast pbHooks2 (f + steps) PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog 123
      (PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog.drop 123)
      ⟨123, [.bool enabled, .ext (.navEventState id)], locsIn, mkHandlerHeap5 id isCompleted, hp⟩ =
    Jvm.runJvmResFast pbHooks2 f PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog 131
      (PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog.drop 131)
      ⟨131, [.i32 expFlag, .ext (.navEventState id)], locsIn, mkHandlerHeap5 id isCompleted, hp⟩ := by
  cases enabled <;> cases isCompleted <;> rfl

private theorem handler_step_131_to_157 (id : String) (enabled isCompleted expEnabled : Bool)
    (dirty : UInt32) (hdirty : dirty = 292 ∨ dirty = 293)
    (hp : RuntimeHeap) (hChanged : hp.composerChanged = true) (locs : Nat → RVal) (f : Nat) :
    let locsIn := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs
      0 (.heapRef 2)) 1 (.bool enabled)) 2 (.ext (.callback "onBack"))) 3 (.ext .composer))
      5 (.i32 dirty)) 6 (.heapRef 3)
    let expFlag : UInt32 := if expEnabled then 1 else 0
    let locs157 := setLocal locsIn 8 (.ext .composer)
    Jvm.runJvmResFast pbHooks2 (f + 17) PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog 131
      (PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog.drop 131)
      ⟨131, [.i32 expFlag, .ext (.navEventState id)], locsIn, mkHandlerHeap5 id isCompleted, hp⟩ =
    Jvm.runJvmResFast pbHooks2 f PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog 157
      (PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog.drop 157)
      ⟨157, [.bool true, .i32 1, .null, .i32 expFlag, .ext (.navEventState id)], locs157,
        mkHandlerHeap5 id isCompleted, hp⟩ := by
  cases hp with
  | mk _ _ _ _ _ _ _ changed _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp only at hChanged; subst hChanged
    rcases hdirty with rfl | rfl <;> cases expEnabled <;> rfl

private theorem handler_step_157_to_212 (id : String) (enabled isCompleted expEnabled : Bool)
    (dirty : UInt32) (hp : RuntimeHeap) (locs : Nat → RVal) (f : Nat) :
    let locsIn := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs
      0 (.heapRef 2)) 1 (.bool enabled)) 2 (.ext (.callback "onBack"))) 3 (.ext .composer))
      5 (.i32 dirty)) 6 (.heapRef 3)
    let locs157 := setLocal locsIn 8 (.ext .composer)
    let expFlag : UInt32 := if expEnabled then 1 else 0
    ∃ locs212,
      locs212 0 = .heapRef 2 ∧ locs212 1 = .bool enabled ∧ locs212 2 = .ext (.callback "onBack") ∧
      locs212 3 = .ext .composer ∧ locs212 4 = locs 4 ∧
      Jvm.runJvmResFast pbHooks2 (f + 46) PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog 157
        (PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog.drop 157)
        ⟨157, [.bool true, .i32 1, .null, .i32 expFlag, .ext (.navEventState id)], locs157,
          mkHandlerHeap5 id isCompleted, hp⟩ =
      Jvm.runJvmResFast pbHooks2 f PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog 212
        (PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog.drop 212)
        ⟨212, [.ext .composer], locs212, mkHandlerHeap6 id isCompleted,
          { hp with rememberedUpdates := hp.rememberedUpdates + 1,
                    navBackHandlerCalls := hp.navBackHandlerCalls ++ [(id, expEnabled)] }⟩ := by
  cases expEnabled <;> (refine ⟨_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> simp [setLocal])

private theorem handler_step_212_to_end (id : String) (enabled isCompleted : Bool)
    (chArg : UInt32) (hp : RuntimeHeap) (locs : Nat → RVal) (f : Nat) :
    let locsIn := setLocal (setLocal (setLocal (setLocal (setLocal locs 0 (.heapRef 2)) 1 (.bool enabled))
      2 (.ext (.callback "onBack"))) 3 (.ext .composer)) 4 (.i32 chArg)
    ∃ endSt,
      Jvm.runJvmResFast pbHooks2 (f + 18) PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog 212
        (PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog.drop 212)
        ⟨212, [.ext .composer], locsIn, mkHandlerHeap6 id isCompleted, hp⟩ =
        some (.unit, endSt) ∧
      endSt.heap.navBackHandlerCalls = hp.navBackHandlerCalls ∧
      endSt.jvmHeap.statics = [] := by
  cases hp with
  | mk _ _ _ _ _ _ _ _ hasScope _ _ _ _ _ _ _ _ _ _ =>
    cases hasScope <;> exact ⟨_, rfl, rfl, rfl⟩

private theorem handler_fast_equiv (id : String) (enabled isCompleted : Bool)
    (chArg : UInt32) (hchArg : chArg = 0 ∨ chArg = 1)
    (hp : RuntimeHeap) (hExec : hp.composerShouldExecute = true) (hChanged : hp.composerChanged = true) :
    let jh := mkHolderHeap id isCompleted (.ext .backStateNotRunning)
    let expectedEnabled := isHandlerBackEnabled enabled (holderValue isCompleted .notRunning)
    ∃ endSt,
      Jvm.runJvmResFast pbHooks2 260 PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog 0
        PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog
        (initRuntimeJvmState [(0, .heapRef 2), (1, .bool enabled), (2, .ext (.callback "onBack")),
          (3, .ext .composer), (4, .i32 chArg)] hp jh) = some (.unit, endSt) ∧
      endSt.heap.navBackHandlerCalls = hp.navBackHandlerCalls ++ [(id, expectedEnabled)] ∧
      endSt.jvmHeap.statics = [] := by
  let dirty : UInt32 := if chArg == 0 then 292 else 293
  have hdirty : dirty = 292 ∨ dirty = 293 := by rcases hchArg with rfl | rfl <;> simp [dirty]
  let steps : Nat := if enabled then (if isCompleted then 6 else 7) else 2
  have hstepsLe : steps ≤ 7 := by dsimp only [steps]; cases enabled <;> cases isCompleted <;> decide
  obtain ⟨locs123, h123_0, h123_1, h123_2, h123_3, h123_4, h123_5, h123_6, h0⟩ :=
    handler_step_0_to_123 id enabled isCompleted chArg hchArg hp hExec hChanged 153
  have hLocs0 : locs123 = setLocal locs123 0 (.heapRef 2) := by
    funext i; unfold setLocal
    by_cases hi0 : i = 0
    · subst hi0; exact h123_0
    · simp [hi0]
  have hLocs131 : setLocal locs123 0 (.heapRef 2) =
      setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs123
        0 (.heapRef 2)) 1 (.bool enabled)) 2 (.ext (.callback "onBack"))) 3 (.ext .composer))
        5 (.i32 dirty)) 6 (.heapRef 3) := by
    funext i; unfold setLocal
    by_cases h6 : i = 6
    · subst h6; exact h123_6
    · by_cases h5 : i = 5
      · subst h5; exact h123_5
      · by_cases h3 : i = 3
        · subst h3; exact h123_3
        · by_cases h2 : i = 2
          · subst h2; exact h123_2
          · by_cases h1 : i = 1
            · subst h1; exact h123_1
            · by_cases h0' : i = 0
              · subst h0'; simp
              · simp [h6, h5, h3, h2, h1, h0']
  have h123 := handler_step_123_to_131 id enabled isCompleted hp locs123 (153 - steps)
  let expEn := isHandlerBackEnabled enabled (holderValue isCompleted .notRunning)
  have h131_157 :=
    handler_step_131_to_157 id enabled isCompleted expEn dirty hdirty hp hChanged locs123 (153 - steps - 17)
  obtain ⟨locs212, h212_0, h212_1, h212_2, h212_3, h212_4, h157_212⟩ :=
    handler_step_157_to_212 id enabled isCompleted expEn dirty hp locs123 (153 - steps - 17 - 46)
  have hLocs212 : locs212 = setLocal (setLocal (setLocal (setLocal (setLocal locs212
      0 (.heapRef 2)) 1 (.bool enabled)) 2 (.ext (.callback "onBack"))) 3 (.ext .composer)) 4 (.i32 chArg) := by
    funext i; unfold setLocal
    by_cases h4 : i = 4
    · subst h4; simp [h212_4, h123_4]
    · by_cases h3 : i = 3
      · subst h3; exact h212_3
      · by_cases h2 : i = 2
        · subst h2; exact h212_2
        · by_cases h1 : i = 1
          · subst h1; exact h212_1
          · by_cases h0' : i = 0
            · subst h0'; exact h212_0
            · simp [h4, h3, h2, h1, h0']
  let hp2 := { hp with rememberedUpdates := hp.rememberedUpdates + 1,
                       navBackHandlerCalls := hp.navBackHandlerCalls ++ [(id, expEn)] }
  obtain ⟨endSt, h212, hcalls, hstat⟩ :=
    handler_step_212_to_end id enabled isCompleted chArg hp2 locs212 (153 - steps - 17 - 46 - 18)
  refine ⟨endSt, ?_, hcalls, hstat⟩
  rw [show (260 : Nat) = 153 + 107 by rfl, h0]
  rw [show (153 : Nat) = (153 - steps) + steps by omega, hLocs0, h123]
  rw [show 153 - steps = (153 - steps - 17) + 17 by omega, hLocs131, h131_157]
  rw [show 153 - steps - 17 = (153 - steps - 17 - 46) + 46 by omega, h157_212]
  rw [show 153 - steps - 17 - 46 = (153 - steps - 17 - 46 - 18) + 18 by omega, hLocs212, h212]

private theorem lambda2_step_0_to_8 (id : String) (enabled isCompleted : Bool) (hp : RuntimeHeap) (f : Nat) :
    let jh := mkHolderHeap id isCompleted (.ext .backStateNotRunning)
    let st0 := initRuntimeJvmState [(0, .heapRef 2), (1, .bool enabled), (2, .ext (.callback "onBack")),
      (3, .i32 0), (4, .ext .composer), (5, .i32 0)] hp jh
    Jvm.runJvmResFast pbHooks3 (f + 8) PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_2_prog 0
      PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_2_prog st0 =
    Jvm.runJvmResFast pbHooks3 f PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_2_prog 8
      (PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_2_prog.drop 8)
      ⟨8, [.i32 1, .ext .composer, .ext (.callback "onBack"), .bool enabled, .heapRef 2], st0.locals, jh, hp⟩ := rfl

private theorem pbHooks3_step_handler_raw (pc : Nat) (holder en onBack comp ch : RVal)
    (locs : Nat → RVal) (jh : Jvm.JvmHeap RuntimeExt) (hp : RuntimeHeap) :
    Jvm.stepInstr pbHooks3
      (.invokestatic "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt"
        "CompletablePredictiveBackStateHandler"
        "(Lcom/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateHolder;ZLkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)V")
      ⟨pc, [ch, comp, onBack, en, holder], locs, jh, hp⟩ =
    match Jvm.runJvmResFast pbHooks2 260 PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog 0
        PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog
        (initRuntimeJvmState [(0, holder), (1, en), (2, onBack), (3, comp), (4, ch)] hp jh) with
    | some (_, endSt) => .inl (some ⟨pc + 1, [], locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none := rfl

private theorem lambda2_step_9_to_end (locs : Nat → RVal) (jh : Jvm.JvmHeap RuntimeExt)
    (hstat : jh.statics = []) (hp : RuntimeHeap) (f : Nat) :
    Jvm.runJvmResFast pbHooks3 (f + 2) PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_2_prog 9
      (PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_2_prog.drop 9)
      ⟨9, [], locs, jh, hp⟩ =
    some (.ext .unitObj, ⟨10, [.ext .unitObj], locs, jh, hp⟩) := by
  cases jh with
  | mk objs stats =>
    dsimp only at hstat; subst hstat; rfl

/-- Universal equivalence of `CompletablePredictiveBackStateHandler` and its recomposition wrapper
    `CompletablePredictiveBackStateHandler$lambda$2`:
    when executing (`composerShouldExecute = true`, `composerChanged = true`), passes
    `isBackEnabled = isHandlerBackEnabled enabled (holderValue isCompleted .notRunning)` to
    `NavigationBackHandler` with `infoId = id`. -/
theorem predictiveBackStateHandler_and_recompose_equiv (id : String) (enabled isCompleted : Bool)
    (hp : RuntimeHeap) (hExec : hp.composerShouldExecute = true) (hChanged : hp.composerChanged = true) :
    let jh := mkHolderHeap id isCompleted (.ext .backStateNotRunning)
    let expectedEnabled := isHandlerBackEnabled enabled (holderValue isCompleted .notRunning)
    (∃ endSt,
      Jvm.runJvmRes pbHooks2 260 PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog
        (initRuntimeJvmState [(0, .heapRef 2), (1, .bool enabled), (2, .ext (.callback "onBack")),
          (3, .ext .composer), (4, .i32 0)] hp jh) = some (.unit, endSt) ∧
      endSt.heap.navBackHandlerCalls = hp.navBackHandlerCalls ++ [(id, expectedEnabled)]) ∧
    (∃ endSt,
      Jvm.runJvmRes pbHooks3 30 PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_2_prog
        (initRuntimeJvmState [(0, .heapRef 2), (1, .bool enabled), (2, .ext (.callback "onBack")),
          (3, .i32 0), (4, .ext .composer), (5, .i32 0)] hp jh) = some (.ext .unitObj, endSt) ∧
      endSt.heap.navBackHandlerCalls = hp.navBackHandlerCalls ++ [(id, expectedEnabled)]) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨endSt, hfast, hcalls, _⟩ := handler_fast_equiv id enabled isCompleted 0 (Or.inl rfl) hp hExec hChanged
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hfast, hcalls⟩
  · obtain ⟨endSt, hfastH, hcalls, hstat⟩ := handler_fast_equiv id enabled isCompleted 1 (Or.inr rfl) hp hExec hChanged
    have hd8 : PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_2_prog.drop 8 =
        .invokestatic "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt"
          "CompletablePredictiveBackStateHandler"
          "(Lcom/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateHolder;ZLkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)V" ::
        PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_2_prog.drop 9 := rfl
    have hfastL : ∃ endSt',
        Jvm.runJvmResFast pbHooks3 30 PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_2_prog 0
          PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_2_prog
          (initRuntimeJvmState [(0, .heapRef 2), (1, .bool enabled), (2, .ext (.callback "onBack")),
            (3, .i32 0), (4, .ext .composer), (5, .i32 0)] hp (mkHolderHeap id isCompleted (.ext .backStateNotRunning))) =
          some (.ext .unitObj, endSt') ∧
        endSt'.heap.navBackHandlerCalls = endSt.heap.navBackHandlerCalls := by
      rw [show (30 : Nat) = 22 + 8 by rfl, lambda2_step_0_to_8 id enabled isCompleted hp 22, hd8]
      rw [show (22 : Nat) = 21 + 1 by rfl, Jvm.runJvmResFast_step_nonbranch pbHooks3 21 _ 8 _ _ _ rfl (by simp)]
      rw [pbHooks3_step_handler_raw, hfastH]
      dsimp only [↓reduceIte]
      rw [show (21 : Nat) = 19 + 2 by rfl]
      exact ⟨_, lambda2_step_9_to_end _ _ hstat _ 19, rfl⟩
    obtain ⟨endSt', hL, hEq⟩ := hfastL
    exact ⟨endSt', Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hL, hEq.trans hcalls⟩

end UiCommon.KotlinJvmVerification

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

import models.TargetStateModel
import models.EasingPiecewiseModel
import models.AnimatedVisibilityUiModel
import ComposeJvmSemantics
import JvmSemantics
import LayoutAnchorsJvmSemantics

namespace UiCommon.Mutations

open UiCommon.Model
open UiCommon.AnimatedVisibilityUiModel
open UiCommon.JvmVerification
open UiCommon.LayoutAnchorsJvmSemantics
open ComposeJvm

set_option maxRecDepth 4000

/-! ### Area 7 (`TargetState`) Non-Vacuity & Mutant Checks -/

/-- Non-vacuity: `mkInProgress?` constructs a valid `InProgress` state for distinct values. -/
theorem mkInProgress?_nonvacuous :
    ∃ s : TargetState Bool Unit,
      TargetState.mkInProgress? true false (0.25 : Float32) () = some s ∧ s.IsValid := by
  refine ⟨.inProgress true false (0.25 : Float32) (), ?_, ?_⟩
  · simp [TargetState.mkInProgress?]
  · simp [TargetState.IsValid]

/-- Non-vacuity: dyadic `0.25f` satisfies `1.0f - (1.0f - pr) = pr` in IEEE-754 `Float32`. -/
theorem progressToTrue_not_dyadic_nonvacuous :
    (TargetState.inProgress (μ := Unit) true false (0.25 : Float32) ()).not.progressToTrue =
      (1.0 : Float32) -
        (TargetState.inProgress (μ := Unit) true false (0.25 : Float32) ()).progressToTrue := by
  decide

/--
Mutant check: IEEE-754 `Float32` subtraction roundoff breaks `1f - (1f - pr) = pr` for `pr = 0.0001f`,
justifying the explicit involution hypothesis in `progressToTrue_not_exact_when_involution`.
-/
theorem mutantFloat32_roundoff_breaks_involution :
    let pr := Float32.ofBits 0x38d1b717
    (TargetState.inProgress (μ := Unit) true false pr ()).not.progressToTrue ≠
      (1.0 : Float32) -
        (TargetState.inProgress (μ := Unit) true false pr ()).progressToTrue := by
  decide

/-- Mutant: omitting `require(current != provisional)` produces an invalid `InProgress` state. -/
def mutantUncheckedInProgress {α μ : Type} (c p : α) (pr : Float32) (m : μ) : TargetState α μ :=
  .inProgress c p pr m

theorem mutantUncheckedInProgress_violates_invariant :
    ¬ (mutantUncheckedInProgress true true (0.5 : Float32) ()).IsValid := by
  simp [mutantUncheckedInProgress, TargetState.IsValid]

/-! ### Area 8 (`EasingPiecewise`) Non-Vacuity & Mutant Checks -/

/-- Non-vacuity: valid `(0f, 1f)` keyframes pass validation and yield a strictly positive span. -/
theorem piecewiseSegment_valid_nonvacuous :
    ∃ keys es,
      validateEasingKeyframes "e0" [((0.25 : Float32), "e1"), ((0.75 : Float32), "e2")] =
        some (keys, es) ∧
      piecewiseSegment keys es (0.5 : Float32) =
        some ("e1", (0.25 : Float32), (0.75 : Float32)) ∧
      floatCompareLt (0.25 : Float32) (0.75 : Float32) = true := by
  refine ⟨[(0.0 : Float32), (0.25 : Float32), (0.75 : Float32)], ["e0", "e1", "e2"], ?_, ?_, ?_⟩
  · simp [validateEasingKeyframes, isSortedByKeyframe, floatCompareLe,
      buildKeyframeMap, putKeyMap, floatKeyEq]
    decide
  · simp [piecewiseSegment, floorBinarySearch, floorBinarySearchFuel, floorBinarySearchLoop]
    decide
  · decide

/-- Mutant: unsorted keyframes are rejected by `validateEasingKeyframes`. -/
theorem mutantUnsortedKeyframes_rejected :
    validateEasingKeyframes "e0" [((0.75 : Float32), "e1"), ((0.25 : Float32), "e2")] = none := by
  simp [validateEasingKeyframes, isSortedByKeyframe, floatCompareLe]
  decide

/-- Mutant: duplicate `0.0f` keyframe is rejected by `validateEasingKeyframes`. -/
theorem mutantDuplicateZeroKeyframe_rejected :
    validateEasingKeyframes "e0" [((0.0 : Float32), "e1")] = none := by
  simp [validateEasingKeyframes, isSortedByKeyframe, buildKeyframeMap, putKeyMap, floatKeyEq]

/-- Mutant: omitting the `k < 1.0f` keyframe upper bound allows a zero-width final segment `1.0f - 1.0f = 0.0f`. -/
theorem mutantBoundaryKeyframe1_zero_denom :
    piecewiseSegment [(0.0 : Float32), (1.0 : Float32)] ["e0", "e1"] (1.0 : Float32) =
      some ("e1", (1.0 : Float32), (1.0 : Float32)) := by
  simp [piecewiseSegment, floorBinarySearch, floorBinarySearchFuel, floorBinarySearchLoop]
  decide

/-- Negative input `t < 0.0f` returns `-1` from `floorBinarySearch` and traps in `piecewiseSegment`. -/
theorem negativeInput_traps_piecewiseSegment :
    floorBinarySearch [(0.0 : Float32), (0.5 : Float32)] (-0.25 : Float32) = -1 ∧
    piecewiseSegment [(0.0 : Float32), (0.5 : Float32)] ["e0", "e1"] (-0.25 : Float32) = none := by
  simp [piecewiseSegment, floorBinarySearch]
  decide

/-! ### Bytecode & Hook Mutation Counterexamples (`Crossfade`, `EdgeToEdgeDialog`, `AnimatedVisibility`, `LayoutAnchors`) -/

/-- Mutant: flipping `Crossfade`'s `animateInternalContentSizeChanges` `iconst 0` to `iconst 1` changes
    the emitted `AnimatedContent` tree. -/
theorem mutant_crossfade_animateSize_detected :
    let hooks : Jvm.JvmHooks (ComposeExt Unit) (ComposeHeap Unit Unit) :=
      mkComposeHooks
        (userInvokeStatic := fun st cls method _ args =>
          match cls, method, args with
          | "com/alexvanyo/composelife/ui/util/AnimatedContentKt", "AnimatedContent",
              [_, _, _, _, _, _, animSizeVal, _, _, _, _, _, _] =>
            match extractBool? animSizeVal with
            | some b =>
              some (none, st.jvmHeap,
                emitNode st.heap (.custom "AnimatedContent"
                  [("animateInternalContentSizeChanges", if b then "true" else "false")] [] []))
            | none => none
          | _, _, _ => none)
    let mkProg (animBit : UInt32) : List Jvm.JvmInstr :=
      [.aconstNull, .aconstNull, .aconstNull, .aconstNull, .aconstNull, .aconstNull,
       .iconst animBit, .aconstNull, .aconstNull, .aconstNull, .aconstNull, .iconst 0, .iconst 0,
       .invokestatic "com/alexvanyo/composelife/ui/util/AnimatedContentKt" "AnimatedContent"
         ("(Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/ui/Modifier;" ++
          "Landroidx/compose/ui/Alignment;Lkotlin/jvm/functions/Function4;Ljava/util/Comparator;" ++
          "Landroidx/compose/animation/core/FiniteAnimationSpec;ZLkotlin/jvm/functions/Function1;" ++
          "Ljava/lang/String;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"),
       .vreturn]
    runComposeUi hooks 25 (mkProg 0) (initComposeState []) ≠
      runComposeUi hooks 25 (mkProg 1) (initComposeState []) := by
  intro hooks mkProg h
  have h' := congrArg (Option.map (fun r => r.2.1)) h
  change some [UiNode.custom "AnimatedContent" [("animateInternalContentSizeChanges", "false")] [] []] =
    some [UiNode.custom "AnimatedContent" [("animateInternalContentSizeChanges", "true")] [] []] at h'
  simp at h'

/-- Mutant: passing `null` for `EdgeToEdgeDialog` properties fails closed in a typed `Dialog` hook. -/
theorem mutant_edgeToEdgeDialog_nullProps_rejected :
    let hooks : Jvm.JvmHooks (ComposeExt String) (ComposeHeap String Unit) :=
      mkComposeHooks
        (userInvokeStatic := fun st cls method _ args =>
          match cls, method, args with
          | "androidx/compose/ui/window/Dialog_skikoKt", "Dialog", [_, .ext (.user tag), _, _, _, _] =>
            some (none, st.jvmHeap, emitNode st.heap (.custom "Dialog" [("properties", tag)] [] []))
          | _, _, _ => none)
    let prog : List Jvm.JvmInstr :=
      [.aconstNull, .aload 0, .aconstNull, .aconstNull, .iconst 0, .iconst 0,
       .invokestatic "androidx/compose/ui/window/Dialog_skikoKt" "Dialog"
         ("(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/window/DialogProperties;" ++
          "Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V"),
       .vreturn]
    Jvm.runJvmRes hooks 15 prog (initComposeState [(0, .null)]) = none ∧
    (Jvm.runJvmRes hooks 15 prog (initComposeState [(0, .ext (.user "default"))])).isSome = true :=
  ⟨rfl, rfl⟩

/-- Mutant: `AnimatedVisibility` hidden state emits no content nodes; inverting visibility breaks the spec. -/
theorem mutant_animatedVisibility_inverted_breaks_spec :
    animatedVisibilityInnerUi false [.text "child" []] = [] ∧
    animatedVisibilityInnerUi true [.text "child" []] ≠ [] ∧
    columnAnimatedVisibilityInnerUi false [.text "child" []] ≠ animatedVisibilityInnerUi false [.text "child" []] := by
  refine ⟨rfl, ?_, ?_⟩ <;> (intro h; cases h)

/-- Mutant: casting a non-`Map` heap instance to `java/util/Map` or calling `Object.<init>` on `null`
    fails closed in `layBaseHooks`. -/
theorem mutant_layoutAnchors_badMapCast_and_nullInit_failsClosed :
    let jh : Jvm.JvmHeap LayExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/DraggableAnchors2DConfig" []] }
    let initProg : List Jvm.JvmInstr := [.aconstNull, .invokespecial "java/lang/Object" "<init>" "()V", .vreturn]
    Jvm.evalCheckCast layBaseHooks jh "java/util/Map" (.heapRef 0) = none ∧
    Jvm.runJvm layBaseHooks 5 initProg (initLayJvmState [] {} jh) = none :=
  ⟨rfl, rfl⟩

end UiCommon.Mutations

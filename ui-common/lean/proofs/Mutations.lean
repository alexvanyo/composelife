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
import models.GestureAndUtilModel
import models.RuntimeUtilsModel
import ComposeJvmSemantics
import JvmSemantics
import LayoutAnchorsJvmSemantics
import GestureUtilJvmSemantics
import RuntimeUtilsJvmSemantics

namespace UiCommon.Mutations

open UiCommon.Model
open UiCommon.AnimatedVisibilityUiModel
open UiCommon.GestureAndUtilModel
open UiCommon.RuntimeUtilsModel
open UiCommon.JvmVerification
open UiCommon.LayoutAnchorsJvmSemantics
open UiCommon.GestureUtilJvmSemantics
open UiCommon.RuntimeUtilsJvmSemantics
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

/-! ### Wave 1 Gesture & Util Non-Vacuity & Mutant Checks -/

/-- Non-vacuity and mutant check: `TouchSlopState.reset` clears a non-zero accumulated delta,
    whereas omitting reset leaves it non-zero. -/
theorem mutant_touchSlop_reset_nonvacuous :
    let s : TouchSlopState := { orientation := some .horizontal, totalPositionChange := 42 }
    (s.reset offsetZero).totalPositionChange = offsetZero ∧
    s.totalPositionChange ≠ offsetZero :=
  ⟨rfl, by decide⟩

/-- Mutant: ignoring `excludedPointerTypes` returns a non-unspecified centroid on an excluded-only event,
    violating `calculateCentroid_no_active_pointers`. -/
theorem mutant_calculateCentroid_ignoring_exclusion_fails :
    let ops : OffsetOps := { zero := 0, unspecified := offsetUnspecified, plus := (· + ·), div := fun a _ => a }
    let ch : PointerChange :=
      { id := 1, pointerType := 2, pressed := true, previousPressed := true, position := 7, previousPosition := 7 }
    calculateCentroid ops [2] true [ch] = offsetUnspecified ∧
    calculateCentroid ops [] true [ch] ≠ offsetUnspecified :=
  ⟨rfl, by decide⟩

/-- Mutant: failing to skip collapsed ranges emits a replacement on a collapsed change,
    violating `trimWhitespace_skips_collapsed`. -/
def mutantTrimWhitespaceNoCollapsedGuard (isWs : Char → Bool) (cs : List TextChangeEntry) :
    List (UInt32 × UInt32 × String) :=
  cs.map fun c => (c.rangeMin, c.rangeMax, filterNonWhitespace isWs c.substring)

theorem mutant_trimWhitespace_collapsed_detected :
    let c : TextChangeEntry := { rangeMin := 2, rangeMax := 2, collapsed := true, substring := "" }
    trimWhitespaceReplacements (fun ch => ch == ' ') [c] = [] ∧
    mutantTrimWhitespaceNoCollapsedGuard (fun ch => ch == ' ') [c] ≠ [] := by
  refine ⟨rfl, ?_⟩
  intro h
  cases h

/-- Mutant: omitting the `animatedVisibilityScope == null` guard in `trySharedElement` fails the
    null-scope identity property. -/
theorem mutant_trySharedElement_missing_animScope_guard :
    let composeThen (a b : String) : String := if b == "Modifier" then a else a ++ "+" ++ b
    trySharedElementModel composeThen "Modifier" (fun _ _ => "shared") "base" (none : Option Nat) (some 1) = "base" ∧
    trySharedElementWithCallerManagedVisibilityModel composeThen "Modifier" (fun _ => "shared") "base" (some 1) ≠
      "base" :=
  ⟨rfl, by decide⟩

/-- Mutant: casting an unrelated heap instance to `LayoutDirectionAwareScope` or invoking `Object.<init>`
    on `null` fails closed in `gestureBaseHooks`. -/
theorem mutant_gestureHooks_badCast_and_nullInit_failsClosed :
    let jh : Jvm.JvmHeap GestureExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/TouchSlopDetector" []] }
    let initProg : List Jvm.JvmInstr := [.aconstNull, .invokespecial "java/lang/Object" "<init>" "()V", .vreturn]
    Jvm.evalCheckCast gestureBaseHooks jh "com/alexvanyo/composelife/ui/util/LayoutDirectionAwareScope"
      (.heapRef 0) = none ∧
    Jvm.runJvm gestureBaseHooks 5 initProg (initGestureJvmState [] {} jh) = none :=
  ⟨rfl, rfl⟩

/-! ### Wave 3 Runtime Utils Non-Vacuity & Mutant Checks -/

/-- Mutant: omitting the ID equality check in `resolvePreCompletedState` leaks another handler's
    in-progress predictive back event. -/
def mutantResolvePreCompletedIgnoreId (ts : NavTransitionState) : CompletablePredictiveBackState :=
  match ts with
  | .idle => .notRunning
  | .inProgress ev => .running ev.touchX ev.touchY ev.progress (edgeOfSwipeEdge ev.swipeEdge)

theorem mutant_predictiveBack_missing_id_guard :
    let ev : NavigationEventSnapshot :=
      { touchX := (1.0 : Float32), touchY := (2.0 : Float32), progress := (0.5 : Float32), swipeEdge := 0 }
    resolvePreCompletedState "holder-A" (some "holder-B") (.inProgress ev) = .notRunning ∧
    mutantResolvePreCompletedIgnoreId (.inProgress ev) ≠ .notRunning := by
  refine ⟨rfl, ?_⟩
  intro h
  cases h

/-- Mutant: ignoring `isPlaced` in `animateInsetStep` launches a coroutine animation before placement,
    violating `animatedInsets_unplaced_never_launches`. -/
def mutantAnimateInsetIgnorePlaced (cur : AnimatableIntState) (target : UInt32) : AnimateInsetResult :=
  let launched := if cur.targetValue != target then some target else none
  { animatable := cur, launchedTarget := launched, returnedValue := cur.value }

theorem mutant_animatedInsets_unplaced_launch_detected :
    let cur : AnimatableIntState := { value := 0, targetValue := 0, label := "lbl" }
    (animateInsetStep (some cur) false "lbl" 48).launchedTarget = none ∧
    (mutantAnimateInsetIgnorePlaced cur 48).launchedTarget = some 48 :=
  ⟨rfl, rfl⟩

/-- Mutant: checking only `measurables.length == enumCount` misses duplicate layoutIds, whereas
    `checkSealedEnumBijection` rejects them. -/
theorem mutant_sealedEnumBijection_duplicate_key_detected :
    let items : List (String × String) := [("A", "m1"), ("A", "m2")]
    items.length = 2 ∧
    checkSealedEnumBijection 2 items = false ∧
    checkSealedEnumBijection 2 [("A", "m1"), ("B", "m2")] = true :=
  ⟨rfl, rfl, rfl⟩

/-- Mutant: swapping `provisional` and `current` priorities breaks `targetRenderingOrder_provisional_before_current_before_other`. -/
theorem mutant_targetRenderingOrder_swap_detected :
    let ts : TargetState String Unit := .inProgress "cur" "prov" (0.5 : Float32) ()
    defaultTargetRenderingCompare ts "prov" "cur" = -1 ∧
    defaultTargetRenderingCompare ts "cur" "prov" = 1 :=
  ⟨rfl, rfl⟩

/-- Mutant: casting an unrelated heap instance to `CompletablePredictiveBackStateHolderImpl` or
    invoking `Object.<init>` on `null` fails closed in `runtimeBaseHooks`. -/
theorem mutant_runtimeHooks_badCast_and_nullInit_failsClosed :
    let jh : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo" []] }
    let initProg : List Jvm.JvmInstr := [.aconstNull, .invokespecial "java/lang/Object" "<init>" "()V", .vreturn]
    Jvm.evalCheckCast runtimeBaseHooks jh
      "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateHolderImpl" (.heapRef 0) = none ∧
    Jvm.runJvm runtimeBaseHooks 5 initProg (initRuntimeJvmState [] {} jh) = none :=
  ⟨rfl, rfl⟩

end UiCommon.Mutations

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

namespace UiCommon.RuntimeUtilsModel

open UiCommon.Model

/-! ### `PredictiveBackHandler` Pure Model -/

/-- Pure Lean model of `com.alexvanyo.composelife.ui.util.BackEventEdge`. -/
inductive BackEventEdge where
  | left
  | right
  | none
  deriving DecidableEq, Repr, Inhabited

/-- Pure Lean model of `com.alexvanyo.composelife.ui.util.CompletablePredictiveBackState`. -/
inductive CompletablePredictiveBackState where
  | notRunning
  | running (touchX touchY progress : Float32) (backEventEdge : BackEventEdge)
  | completed
  deriving Inhabited

/-- Exact `java.lang.Float.compare(a, b) == 0` predicate on IEEE-754 `Float32`. -/
def floatCompareEq (a b : Float32) : Bool :=
  if a.isNaN then b.isNaN
  else if b.isNaN then false
  else if a < b then false
  else if b < a then false
  else a.toBits == b.toBits

/-- Structural equality on `CompletablePredictiveBackState` matching Kotlin `data class`/`data object` `equals`
    (`Float.compare` for `Float32` fields). -/
def CompletablePredictiveBackState.structEq :
    CompletablePredictiveBackState → CompletablePredictiveBackState → Bool
  | .notRunning, .notRunning => true
  | .completed, .completed => true
  | .running x1 y1 p1 e1, .running x2 y2 p2 e2 =>
    floatCompareEq x1 x2 && floatCompareEq y1 y2 && floatCompareEq p1 p2 && (e1 == e2)
  | _, _ => false

/-- Predicate matching `state is CompletablePredictiveBackState.Completed`. -/
def CompletablePredictiveBackState.isCompletedState : CompletablePredictiveBackState → Bool
  | .completed => true
  | _ => false

/-- Pure model of `NavigationEvent` swipe edge mapping (`EDGE_LEFT = 0`, `EDGE_RIGHT = 1`, else `None`). -/
def edgeOfSwipeEdge (swipeEdge : UInt32) : BackEventEdge :=
  if swipeEdge == 0 then .left
  else if swipeEdge == 1 then .right
  else .none

/-- Snapshot of the fields read from `androidx.navigationevent.NavigationEvent`. -/
structure NavigationEventSnapshot where
  touchX : Float32
  touchY : Float32
  progress : Float32
  swipeEdge : UInt32
  deriving Inhabited

/-- Pure model of `androidx.navigationevent.NavigationEventTransitionState`. -/
inductive NavTransitionState where
  | idle
  | inProgress (latestEvent : NavigationEventSnapshot)
  deriving Inhabited

/-- Pure model of `CompletablePredictiveBackStateInfo(id)`. -/
structure BackStateInfo where
  id : String
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of history lookup `mergedHistory.getOrNull(currentIndex)` projected to `CompletablePredictiveBackStateInfo.id`. -/
def historyCurrentInfoId (mergedHistory : List (Option String)) (currentIndex : UInt32) : Option String :=
  if currentIndex.toBitVec.slt 0#32 then none
  else (mergedHistory[currentIndex.toNat]?).join

/-- Pure model of ID-matched history gating and transition-state resolution in
    `rememberCompletablePredictiveBackStateHolder`. -/
def resolvePreCompletedState (holderId : String) (currentInfoId : Option String)
    (transitionState : NavTransitionState) : CompletablePredictiveBackState :=
  if currentInfoId == some holderId then
    match transitionState with
    | .idle => .notRunning
    | .inProgress ev =>
      .running ev.touchX ev.touchY ev.progress (edgeOfSwipeEdge ev.swipeEdge)
  else
    .notRunning

/-- Pure model of `CompletablePredictiveBackStateHolderImpl.value`. -/
def holderValue (isCompleted : Bool) (preCompleted : CompletablePredictiveBackState) :
    CompletablePredictiveBackState :=
  if isCompleted then .completed else preCompleted

/-- Pure model of `NavigationBackHandler`'s `isBackEnabled` calculation:
    `enabled && completablePredictiveBackStateHolder.value !is CompletablePredictiveBackState.Completed`. -/
def isHandlerBackEnabled (enabled : Bool) (state : CompletablePredictiveBackState) : Bool :=
  enabled && !state.isCompletedState

/-- Pure model of the mutable completion state and callback counter updated by `onBackCompleted`. -/
structure BackHandlerCallbackState where
  isCompleted : Bool
  onBackCalls : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `CompletablePredictiveBackStateHandler`'s `onBackCompleted` lambda. -/
def onBackCompleted (s : BackHandlerCallbackState) : BackHandlerCallbackState :=
  { isCompleted := true, onBackCalls := s.onBackCalls + 1 }

/-! ### `AnimatedWindowInsetsPadding` Pure Model -/

/-- Pure model of `Animatable<Int, AnimationVector1D>`. -/
structure AnimatableIntState where
  value : UInt32
  targetValue : UInt32
  label : String
  deriving DecidableEq, Repr, Inhabited

/-- Pure result of one `MutableState<Animatable<Int, AnimationVector1D>?>.animateTo(target)` step. -/
structure AnimateInsetResult where
  animatable : AnimatableIntState
  launchedTarget : Option UInt32
  returnedValue : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `AnimatedWindowInsetsPadding`'s `animateTo(target)` step:
    - When `currentAnimatable == none || !isPlaced`, constructs a fresh `Animatable(target)` without launching.
    - When placed with an existing animatable, launches `animateTo(target)` iff `cur.targetValue != target`,
      and returns `cur.value`. -/
def animateInsetStep (currentAnimatable : Option AnimatableIntState) (isPlaced : Bool)
    (label : String) (target : UInt32) : AnimateInsetResult :=
  match currentAnimatable, isPlaced with
  | some cur, true =>
    let launched := if cur.targetValue != target then some target else none
    { animatable := cur, launchedTarget := launched, returnedValue := cur.value }
  | _, _ =>
    let fresh : AnimatableIntState := { value := target, targetValue := target, label := label }
    { animatable := fresh, launchedTarget := none, returnedValue := target }

/-- Pure model of four-sided pixel `WindowInsets` values for a fixed `(Density, LayoutDirection)`. -/
structure WindowInsetsValues where
  left : UInt32
  top : UInt32
  right : UInt32
  bottom : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `animatedInsets.getLeft` applying `target.exclude(consumed)` before `animateInsetStep`. -/
def animatedInsetsGetLeft (exclude : WindowInsetsValues → WindowInsetsValues → WindowInsetsValues)
    (target consumed : WindowInsetsValues) (current : Option AnimatableIntState)
    (isPlaced : Bool) (label : String) : AnimateInsetResult :=
  animateInsetStep current isPlaced label (exclude target consumed).left

/-- Pure model of `animatedInsets.getTop` applying `target.exclude(consumed)` before `animateInsetStep`. -/
def animatedInsetsGetTop (exclude : WindowInsetsValues → WindowInsetsValues → WindowInsetsValues)
    (target consumed : WindowInsetsValues) (current : Option AnimatableIntState)
    (isPlaced : Bool) (label : String) : AnimateInsetResult :=
  animateInsetStep current isPlaced label (exclude target consumed).top

/-- Pure model of `animatedInsets.getRight` applying `target.exclude(consumed)` before `animateInsetStep`. -/
def animatedInsetsGetRight (exclude : WindowInsetsValues → WindowInsetsValues → WindowInsetsValues)
    (target consumed : WindowInsetsValues) (current : Option AnimatableIntState)
    (isPlaced : Bool) (label : String) : AnimateInsetResult :=
  animateInsetStep current isPlaced label (exclude target consumed).right

/-- Pure model of `animatedInsets.getBottom` applying `target.exclude(consumed)` before `animateInsetStep`. -/
def animatedInsetsGetBottom (exclude : WindowInsetsValues → WindowInsetsValues → WindowInsetsValues)
    (target consumed : WindowInsetsValues) (current : Option AnimatableIntState)
    (isPlaced : Bool) (label : String) : AnimateInsetResult :=
  animateInsetStep current isPlaced label (exclude target consumed).bottom

/-! ### `SealedEnumLayout` Pure Model -/

/-- Pure `LinkedHashMap.put` insertion helper updating an existing key in place or appending a new key. -/
def mapPutEntry {K V : Type} [BEq K] (acc : List (K × V)) (k : K) (v : V) : List (K × V) :=
  if acc.any (fun p => p.1 == k) then
    acc.map (fun p => if p.1 == k then (p.1, v) else p)
  else
    acc ++ [(k, v)]

/-- Pure model of `measurables.associateBy { it.layoutId }` backed by `LinkedHashMap`. -/
def associateByMap {K V : Type} [BEq K] (items : List (K × V)) : List (K × V) :=
  items.foldl (fun acc p => mapPutEntry acc p.1 p.2) []

/-- Pure model of the bijection guard in `SealedEnumLayoutKt$Layout$1$1.measure`:
    `measurables.size == layoutIdTypes.values.size && measurablesMap.size == layoutIdTypes.values.size`. -/
def checkSealedEnumBijection {K V : Type} [BEq K] (enumCount : Nat) (measurables : List (K × V)) : Bool :=
  measurables.length == enumCount && (associateByMap measurables).length == enumCount

/-! ### `AnimatedContent` Helper Models -/

/-- Pure rendering priority key computed by `AnimatedContentDefaults.defaultTargetRenderingComparator`:
    - `InProgress(current, provisional, ...)`: `current -> 1`, `provisional -> 0`, `other -> 2`
      (matching Kotlin's `when (it) { current -> 1f; provisional -> 0f; else -> 2f }`).
    - `Single(current)`: `current -> 1`, `other -> 2`. -/
def targetRenderingPriority {α μ : Type} [BEq α] (ts : TargetState α μ) (x : α) : Nat :=
  match ts with
  | .inProgress current provisional _ _ =>
    if x == current then 1
    else if x == provisional then 0
    else 2
  | .single current =>
    if x == current then 1
    else 2

/-- Pure `Float32` priority key emitted by the compiled comparator (`0.0f`, `1.0f`, `2.0f`). -/
def targetRenderingPriorityFloat {α μ : Type} [BEq α] (ts : TargetState α μ) (x : α) : Float32 :=
  match targetRenderingPriority ts x with
  | 0 => Float32.ofBits 0
  | 1 => Float32.ofBits 1065353216
  | _ => Float32.ofBits 1073741824

/-- Pure total-preorder comparator matching `AnimatedContentDefaults.defaultTargetRenderingComparator(ts)`:
    returns `-1`, `0`, or `1` (`Int32`) according to `targetRenderingPriority`. -/
def defaultTargetRenderingCompare {α μ : Type} [BEq α] (ts : TargetState α μ) (a b : α) : Int32 :=
  let pa := targetRenderingPriority ts a
  let pb := targetRenderingPriority ts b
  if pa < pb then (-1 : Int32)
  else if pb < pa then (1 : Int32)
  else (0 : Int32)

/-- Pure model of `AnimatedContentKt$AnimatedContent$ConstraintsCache`. -/
structure ConstraintsCacheModel (K V : Type) where
  cache : List (K × V) := []
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `AnimatedContentKt$AnimatedContent$TargetStateLayoutId`. -/
structure TargetStateLayoutIdModel (α : Type) where
  value : α
  deriving DecidableEq, Repr, Inhabited

end UiCommon.RuntimeUtilsModel

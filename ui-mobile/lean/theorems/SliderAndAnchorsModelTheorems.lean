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

import models.SliderAndAnchorsModel
import proofs.SliderAndAnchorsModelProofs

namespace UiMobile.SliderAndAnchorsModel
open ComposeJvm

theorem closestAnchorDirectional_upwards_none_iff
    (a : ContinuousDraggableAnchorsModel) (pos : Float32)
    (hPos : pos.isNaN = false) (hMax : a.maxPos.isNaN = false) :
    a.closestAnchorDirectional pos true = none ↔ a.maxPos < pos :=
  closestAnchorDirectional_upwards_none_iff_Impl a pos hPos hMax

theorem closestAnchorDirectional_downwards_none_iff
    (a : ContinuousDraggableAnchorsModel) (pos : Float32)
    (hPos : pos.isNaN = false) (hMin : a.minPos.isNaN = false) :
    a.closestAnchorDirectional pos false = none ↔ pos < a.minPos :=
  closestAnchorDirectional_downwards_none_iff_Impl a pos hPos hMin

theorem closestAnchorDirectional_inRange_some
    (a : ContinuousDraggableAnchorsModel) (pos : Float32)
    (hLo : a.minPos ≤ pos) (hHi : pos ≤ a.maxPos) (searchUpwards : Bool) :
    a.closestAnchorDirectional pos searchUpwards = some (a.closestAnchor pos) :=
  closestAnchorDirectional_inRange_some_Impl a pos hLo hHi searchUpwards

theorem hasPositionFor_iff_in_position_range
    (a : ContinuousDraggableAnchorsModel) (anchor : Float32) :
    a.hasPositionFor anchor = true ↔ a.minPos ≤ anchor ∧ anchor ≤ a.maxPos :=
  hasPositionFor_iff_in_position_range_Impl a anchor

theorem continuousDraggableAnchors_equals_refl (a : ContinuousDraggableAnchorsModel) :
    a.equals a = true :=
  continuousDraggableAnchors_equals_refl_Impl a

theorem identitySliderBijection_involution (x : Float32) :
    identitySliderBijection.sliderToValue (identitySliderBijection.valueToSlider x) = x :=
  identitySliderBijection_involution_Impl x

theorem identitySliderBijection_range_roundtrip (lo hi : Float32) :
    let r := identitySliderBijection.rangeToSlider lo hi
    identitySliderBijection.rangeToValue r.1 r.2 = (lo, hi) :=
  identitySliderBijection_range_roundtrip_Impl lo hi

theorem stepsToTickFractions_zero :
    stepsToTickFractions 0 = [] :=
  stepsToTickFractions_zero_Impl

theorem stepsToTickFractions_length (steps : Nat) (h : steps > 0) :
    (stepsToTickFractions steps).length = steps + 2 :=
  stepsToTickFractions_length_Impl steps h

theorem stepsToTickFractionsRat_endpoints (steps : Nat) (h : steps > 0) :
    (stepsToTickFractionsRat steps).length = steps + 2 ∧
    (stepsToTickFractionsRat steps).head? = some (0, steps + 1) ∧
    (stepsToTickFractionsRat steps).getLast? = some (steps + 1, steps + 1) :=
  stepsToTickFractionsRat_endpoints_Impl steps h

theorem setProgress_unchanged_returns_false {T : Type} (bijection : SliderBijectionModel T)
    (rStart rEnd : Float32) (steps : UInt32) (tickFractions : List Float32)
    (sliderValue targetValue : Float32)
    (hUnchanged : (resolveSliderProgressValue rStart rEnd steps tickFractions targetValue == sliderValue) = true) :
    runSetProgress bijection rStart rEnd steps tickFractions sliderValue targetValue =
      { changed := false, emittedValue := none } :=
  setProgress_unchanged_returns_false_Impl bijection rStart rEnd steps tickFractions sliderValue targetValue hUnchanged

theorem setProgress_changed_emits_value {T : Type} (bijection : SliderBijectionModel T)
    (rStart rEnd : Float32) (steps : UInt32) (tickFractions : List Float32)
    (sliderValue targetValue : Float32)
    (hChanged : (resolveSliderProgressValue rStart rEnd steps tickFractions targetValue == sliderValue) = false) :
    runSetProgress bijection rStart rEnd steps tickFractions sliderValue targetValue =
      { changed := true,
        emittedValue := some (bijection.sliderToValue
          (resolveSliderProgressValue rStart rEnd steps tickFractions targetValue)) } :=
  setProgress_changed_emits_value_Impl bijection rStart rEnd steps tickFractions sliderValue targetValue hChanged

theorem labeledSliderUi_has_progress_and_semantics
    (mods : List ModAttr) (labelSlotNodes overlayNodes : List UiNode)
    (sliderValue rStart rEnd : Float32) (steps : UInt32) (enabled hasOnFinished : Bool)
    (onValueChangeTarget semTarget colorsTag : String) :
    UiNode.existsNode
      (fun
        | .layout "Box" boxMods cs =>
          boxMods.contains (.clearAndSetSemantics semTarget) &&
          boxMods.contains (.custom "progressSemantics"
            [Nat.repr sliderValue.toBits.toNat,
             formatSliderFloatRange rStart rEnd,
             Nat.repr steps.toNat]) &&
          cs.any (fun | .custom "PlatformSlider" _ _ _ => true | _ => false)
        | _ => false)
      (labeledSliderUi mods labelSlotNodes overlayNodes sliderValue rStart rEnd steps
        enabled hasOnFinished onValueChangeTarget semTarget colorsTag) = true :=
  labeledSliderUi_has_progress_and_semantics_Impl mods labelSlotNodes overlayNodes sliderValue rStart rEnd steps
    enabled hasOnFinished onValueChangeTarget semTarget colorsTag

end UiMobile.SliderAndAnchorsModel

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

import theorems.LabeledSwitchUiModelTheorems
import theorems.SliderAndAnchorsModelTheorems
import ComposeJvmSemantics

namespace UiMobile.Mutations
open UiMobile.LabeledSwitchUiModel
open UiMobile.SliderAndAnchorsModel
open ComposeJvm

set_option maxRecDepth 4000

/-- Mutant that flips the inner `Switch`'s `checked` state relative to the `Row`'s `toggleable`. -/
def buggyLabeledSwitchUi (label : String) (checked enabled : Bool) (cb sem : String) : List UiNode :=
  [ .layout "Row"
      [.toggleable checked enabled (some "Switch") cb, .clearAndSetSemantics sem]
      [.text label [], .switch (!checked) enabled (some cb) []] ]

theorem mutant_breaks_row_switch_sync :
    UiNode.existsNode
      (fun
        | .layout "Row" mods cs =>
          mods.contains (.toggleable true true (some "Switch") "cb") &&
          cs.any (fun | .switch c e (some cb') _ => c == true && e == true && cb' == "cb" | _ => false)
        | _ => false)
      (buggyLabeledSwitchUi "Enable" true true "cb" "sem") = false := by
  decide +kernel

/-- Mutant: executing a `Switch` bytecode call with `iconst 0` vs `iconst 1` for `checked` produces distinct trees. -/
theorem mutant_labeledSwitch_bytecode_flip_detected :
    let hooks : Jvm.JvmHooks (ComposeExt Unit) (ComposeHeap Unit Unit) := mkComposeHooks
    let mkProg (c : UInt32) : List Jvm.JvmInstr :=
      [.iconst c, .aconstNull, .getstatic "androidx/compose/ui/Modifier" "Companion" "Landroidx/compose/ui/Modifier$Companion;",
       .aconstNull, .iconst 1, .aconstNull, .aconstNull, .aload 0, .iconst 0, .iconst 0,
       .invokestatic "androidx/compose/material3/SwitchKt" "Switch"
         "(ZLkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function2;ZLandroidx/compose/material3/SwitchColors;Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/runtime/Composer;II)V",
       .vreturn]
    runComposeUi hooks 20 (mkProg 1) (initComposeState [(0, .ext .composer)]) ≠
      runComposeUi hooks 20 (mkProg 0) (initComposeState [(0, .ext .composer)]) := by
  intro hooks mkProg h
  have h' := congrArg (Option.map (fun r => r.2.1)) h
  change some [UiNode.switch true true none []] = some [UiNode.switch false true none []] at h'
  simp at h'

/-- Mutant: changing `PlatformSlider`'s `steps` argument from `4` to `5` changes the emitted `Slider` node. -/
theorem mutant_platformSlider_steps_detected :
    let hooks : Jvm.JvmHooks (ComposeExt Unit) (ComposeHeap Unit Unit) :=
      mkComposeHooks
        (userInvokeStatic := fun st cls method _ args =>
          match cls, method, args with
          | "androidx/compose/material3/SliderKt", "Slider",
              [_, _, _, _, _, .i32 steps, _, _, _, _, _, _] =>
            some (none, st.jvmHeap, emitNode st.heap (.custom "Slider" [("steps", Nat.repr steps.toNat)] [] []))
          | _, _, _ => none)
    let mkProg (s : UInt32) : List Jvm.JvmInstr :=
      [.fconst 0, .aconstNull, .aconstNull, .iconst 1, .aconstNull, .iconst s,
       .aconstNull, .aconstNull, .aconstNull, .aconstNull, .iconst 0, .iconst 0,
       .invokestatic "androidx/compose/material3/SliderKt" "Slider"
         ("(FLkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Z" ++
          "Lkotlin/ranges/ClosedFloatingPointRange;ILkotlin/jvm/functions/Function0;" ++
          "Landroidx/compose/material3/SliderColors;" ++
          "Landroidx/compose/foundation/interaction/MutableInteractionSource;" ++
          "Landroidx/compose/runtime/Composer;II)V"),
       .vreturn]
    runComposeUi hooks 25 (mkProg 4) (initComposeState []) ≠
      runComposeUi hooks 25 (mkProg 5) (initComposeState []) := by
  intro hooks mkProg h
  have h' := congrArg (Option.map (fun r => r.2.1)) h
  change some [UiNode.custom "Slider" [("steps", "4")] [] []] =
    some [UiNode.custom "Slider" [("steps", "5")] [] []] at h'
  simp at h'

/-- Mutant: flipping `ComposeLifeTheme`'s `ColorScheme` argument swaps `"dark"` vs `"light"` colorScheme. -/
theorem mutant_theme_darkFlag_detected :
    let hooks : Jvm.JvmHooks (ComposeExt String) (ComposeHeap String Unit) :=
      mkComposeHooks
        (userInvokeStatic := fun st cls method _ args =>
          match cls, method, args with
          | "androidx/compose/material3/MaterialThemeKt", "MaterialTheme",
              [.ext (.user schemeTag), _, _, _, _, _, _] =>
            some (none, st.jvmHeap,
              emitNode st.heap (.custom "MaterialTheme" [("colorScheme", schemeTag)] [] []))
          | _, _, _ => none)
    let prog : List Jvm.JvmInstr :=
      [.aload 0, .aconstNull, .aconstNull, .aconstNull, .aconstNull, .iconst 0, .iconst 0,
       .invokestatic "androidx/compose/material3/MaterialThemeKt" "MaterialTheme"
         ("(Landroidx/compose/material3/ColorScheme;Landroidx/compose/material3/Shapes;" ++
          "Landroidx/compose/material3/Typography;Lkotlin/jvm/functions/Function2;" ++
          "Landroidx/compose/runtime/Composer;II)V"),
       .vreturn]
    runComposeUi hooks 20 prog (initComposeState [(0, .ext (.user "dark"))]) ≠
      runComposeUi hooks 20 prog (initComposeState [(0, .ext (.user "light"))]) := by
  intro hooks prog h
  have h' := congrArg (Option.map (fun r => r.2.1)) h
  change some [UiNode.custom "MaterialTheme" [("colorScheme", "dark")] [] []] =
    some [UiNode.custom "MaterialTheme" [("colorScheme", "light")] [] []] at h'
  simp at h'

/-- Mutant: using strict `<` instead of `≤` in `ContinuousDraggableAnchors.closestAnchor(pos, true)`
    wrongly returns `none` at `pos = maxPos`. -/
def buggyClosestAnchorUpwards (a : ContinuousDraggableAnchorsModel) (pos : Float32) : Option Float32 :=
  if pos < a.maxPos then some (a.closestAnchor pos) else none

theorem mutant_anchors_strict_upper_bound_detected :
    let a : ContinuousDraggableAnchorsModel := ⟨Float32.ofBits 0x00000000, Float32.ofBits 0x42c80000⟩
    buggyClosestAnchorUpwards a a.maxPos = none ∧
      (a.closestAnchorDirectional a.maxPos true).isSome = true := by
  decide

/-- Mutant: `stepsToTickFractions` allocating `steps + 1` ticks instead of `steps + 2` breaks length. -/
def buggyStepsToTickFractionsRat (steps : Nat) : List (Nat × Nat) :=
  if steps == 0 then []
  else (List.range (steps + 1)).map fun i => (i, steps + 1)

theorem mutant_stepsToTickFractions_length_detected :
    (buggyStepsToTickFractionsRat 3).length ≠ 3 + 2 := by
  decide

/-- Mutant: `setProgress` omitting the `resolvedValue == sliderValue` early-return guard always emits a value. -/
def buggyRunSetProgress {T : Type} (bijection : SliderBijectionModel T)
    (rStart rEnd : Float32) (steps : UInt32) (tickFractions : List Float32)
    (targetValue : Float32) : SetProgressResult T :=
  let resolved := resolveSliderProgressValue rStart rEnd steps tickFractions targetValue
  { changed := true, emittedValue := some (bijection.sliderToValue resolved) }

theorem mutant_setProgress_unchanged_guard_detected :
    let rStart := Float32.ofBits 0x00000000
    let rEnd := Float32.ofBits 0x3f800000
    let v := Float32.ofBits 0x3f000000
    buggyRunSetProgress identitySliderBijection rStart rEnd 0 [] v ≠
      runSetProgress identitySliderBijection rStart rEnd 0 [] v v := by
  decide

/-- Mutant: omitting `clearAndSetSemantics` from `LabeledSlider`'s slider `Box` breaks accessibility structure. -/
def buggyLabeledSliderUiNoSemantics
    (mods : List ModAttr) (labelSlotNodes overlayNodes : List UiNode)
    (sliderValue rStart rEnd : Float32) (steps : UInt32) (enabled hasOnFinished : Bool)
    (onValueChangeTarget colorsTag : String) : List UiNode :=
  [ .layout "Column" mods
      (labelSlotNodes ++
        [ .layout "Box"
            [ .custom "progressSemantics"
                [Nat.repr sliderValue.toBits.toNat,
                 formatSliderFloatRange rStart rEnd,
                 Nat.repr steps.toNat] ]
            [ .custom "PlatformSlider"
                [ ("valueBits", Nat.repr sliderValue.toBits.toNat),
                  ("onValueChange", onValueChangeTarget),
                  ("valueRange", formatSliderFloatRange rStart rEnd),
                  ("steps", Nat.repr steps.toNat),
                  ("hasOnFinished", if hasOnFinished then "true" else "false"),
                  ("interactionSource", "provided"),
                  ("colors", colorsTag),
                  ("enabled", if enabled then "true" else "false") ]
                [] [],
              .layout "Box" [] overlayNodes ] ]) ]

theorem mutant_labeledSlider_missing_semantics_detected :
    let rStart := Float32.ofBits 0x00000000
    let rEnd := Float32.ofBits 0x3f800000
    let v := Float32.ofBits 0x3f000000
    UiNode.existsNode
      (fun
        | .layout "Box" boxMods _ => boxMods.contains (.clearAndSetSemantics "sem")
        | _ => false)
      (buggyLabeledSliderUiNoSemantics [] [] [] v rStart rEnd 0 true false "cb" "default") = false := by
  decide +kernel

end UiMobile.Mutations

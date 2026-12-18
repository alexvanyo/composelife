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

import Jvm.Proofs
import ComposeJvmSemantics
import AnchorsSliderJvmSemantics
import KotlinJvmBytecode
import models.SliderAndAnchorsModel
import proofs.KotlinJvmEquiv.LabeledSliderHelpers
import proofs.KotlinJvmEquiv.LabeledSliderFloatPrefix

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.SliderAndAnchorsModel
open UiMobile.AnchorsSliderJvmSemantics
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

private def floatOuterFrameAt548 : Compose.ActiveGroupFrame :=
  { path := [(0, 319634578)]
    key := 319634578
    kind := .restart
    cursor := 13
    nextChildOrdinal := 1
    savedCursor := 0
    savedNextChildOrdinal := 0
    lastReadIdx? := none
    inDefaults := false
    skipped := false
    prevInserting := true }

private def floatInnerStateAt1063 (rest rest2 : Nat → LabeledSliderVal) (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    Jvm.JvmState LabeledSliderExt LabeledSliderHeap :=
  let st := floatInnerStateAt1062 rest rest2 label v rStart rEnd enabled hasOnFinished colorsTag
  let sliderNode : UiNode :=
    .custom "PlatformSlider"
      [ ("valueBits", Nat.repr v.toBits.toNat),
        ("onValueChange", lsLam8100Sig),
        ("valueRange", formatSliderFloatRange rStart rEnd),
        ("steps", "0"),
        ("hasOnFinished", if hasOnFinished then "true" else "false"),
        ("interactionSource", "provided"),
        ("colors", colorsTag),
        ("enabled", if enabled then "true" else "false") ]
      [] []
  let hp' := emitNode st.heap sliderNode
  ⟨1063, [], st.locals, st.jvmHeap, hp'⟩

private theorem float_inner_step_1062 (rest rest2 : Nat → LabeledSliderVal)
    (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    Jvm.runJvmResFast labeledSliderGenericHooks 767 LabeledSliderKt_LabeledSlider_1_prog 1062
      (LabeledSliderKt_LabeledSlider_1_prog.drop 1062)
      (floatInnerStateAt1062 rest rest2 label v rStart rEnd enabled hasOnFinished colorsTag) =
    Jvm.runJvmResFast labeledSliderGenericHooks 766 LabeledSliderKt_LabeledSlider_1_prog 1063
      (LabeledSliderKt_LabeledSlider_1_prog.drop 1063)
      (floatInnerStateAt1063 rest rest2 label v rStart rEnd enabled hasOnFinished colorsTag) := by
  have hs : Jvm.stepInstr labeledSliderGenericHooks
      (.invokestatic "com/alexvanyo/composelife/ui/mobile/component/PlatformSlider_nonAndroidKt" "PlatformSlider"
        ("(FLkotlin/jvm/functions/Function1;Lkotlin/ranges/ClosedFloatingPointRange;I" ++
         "Lkotlin/jvm/functions/Function0;Landroidx/compose/foundation/interaction/MutableInteractionSource;" ++
         "Landroidx/compose/material3/SliderColors;Landroidx/compose/ui/Modifier;Z" ++
         "Landroidx/compose/runtime/Composer;II)V"))
      (floatInnerStateAt1062 rest rest2 label v rStart rEnd enabled hasOnFinished colorsTag) =
      Sum.inl (some (floatInnerStateAt1063 rest rest2 label v rStart rEnd enabled hasOnFinished colorsTag)) := by
    cases enabled <;> cases hasOnFinished <;> rfl
  exact Jvm.runJvmResFast_step_of_stepInstr (hooks := labeledSliderGenericHooks) rfl (fun h => by cases h.1) hs rfl

private theorem float_inner_1063_to_end (rest rest2 : Nat → LabeledSliderVal)
    (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    (Jvm.runJvmResFast labeledSliderGenericHooks 766 LabeledSliderKt_LabeledSlider_1_prog 1063
        (LabeledSliderKt_LabeledSlider_1_prog.drop 1063)
        (floatInnerStateAt1063 rest rest2 label v rStart rEnd enabled hasOnFinished colorsTag)).map
      (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.composer.traceEnabled, p.2.heap.composer.groupStack)) =
    some (.unit,
      labeledSliderUi [] [.text label [.fillMaxWidth none]] [] v rStart rEnd 0 enabled hasOnFinished
        lsLam8100Sig lsLam800Sig colorsTag,
      false, [floatOuterFrameAt548]) := rfl

private theorem float_inner_1062_to_end (rest rest2 : Nat → LabeledSliderVal)
    (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    (Jvm.runJvmResFast labeledSliderGenericHooks 767 LabeledSliderKt_LabeledSlider_1_prog 1062
        (LabeledSliderKt_LabeledSlider_1_prog.drop 1062)
        (floatInnerStateAt1062 rest rest2 label v rStart rEnd enabled hasOnFinished colorsTag)).map
      (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.composer.traceEnabled, p.2.heap.composer.groupStack)) =
    some (.unit,
      labeledSliderUi [] [.text label [.fillMaxWidth none]] [] v rStart rEnd 0 enabled hasOnFinished
        lsLam8100Sig lsLam800Sig colorsTag,
      false, [floatOuterFrameAt548]) := by
  rw [float_inner_step_1062 rest rest2 label v rStart rEnd enabled hasOnFinished colorsTag]
  exact float_inner_1063_to_end rest rest2 label v rStart rEnd enabled hasOnFinished colorsTag

private theorem evalLiftedVoidStatic_eq
    (hooks : Jvm.JvmHooks LabeledSliderExt LabeledSliderHeap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (args : List LabeledSliderVal) (slots : List (Nat × LabeledSliderVal))
    (jh : Jvm.JvmHeap LabeledSliderExt) (hp : LabeledSliderHeap)
    (r : LabeledSliderVal) (endSt : Jvm.JvmState LabeledSliderExt LabeledSliderHeap)
    (hSlots : argsToLocalSlots args = slots)
    (hRun : Jvm.runJvmResFast hooks fuel prog 0 prog (Jvm.initJvmState slots (.i32 0) hp jh) = some (r, endSt)) :
    evalLiftedVoidStatic hooks fuel prog args jh hp = some (none, endSt.jvmHeap, endSt.heap) := by
  unfold evalLiftedVoidStatic
  rw [hSlots]
  dsimp only
  rw [hRun]

private theorem hDrop547 :
    LabeledSliderKt_LabeledSlider_prog.drop 547 =
      .invokestatic "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt" "LabeledSlider"
        genericLabeledSliderDesc :: LabeledSliderKt_LabeledSlider_prog.drop 548 := rfl

private theorem float_548_to_end (rest0 : Nat → LabeledSliderVal)
    (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String)
    (jh : Jvm.JvmHeap LabeledSliderExt) (hp : LabeledSliderHeap)
    (hTrace : hp.composer.traceEnabled = false)
    (hStack : hp.composer.groupStack = [floatOuterFrameAt548]) :
    (Jvm.runJvmResFast labeledSliderFloatHooks 426 LabeledSliderKt_LabeledSlider_prog 548
        (LabeledSliderKt_LabeledSlider_prog.drop 548)
        ⟨548, [], prefixLocals 19 (floatLocsAt547 label v rStart rEnd enabled hasOnFinished colorsTag) rest0,
          jh, hp⟩).map
      (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.updateScopeLambda.isSome)) =
    some (.unit, hp.rootNodes, true) := by
  cases hp with
  | mk comp fs rn lams nextL nextIS sk upd rc ra cd ts usr =>
    cases comp with
    | mk ins grps gs top cells nextS tr =>
      simp only at hTrace hStack
      subst hTrace
      subst hStack
      rfl

/-- `Float` overload `LabeledSlider` (`LabeledSlider_prog`) boxes `value`, casts `valueRange`,
    and delegates end-to-end to real lifted generic `LabeledSlider_1_prog`, producing the exact
    same `labeledSliderUi` tree universally over symbolic `label`, `v`, `rStart`, `rEnd`, `enabled`,
    `hasOnFinished`, and `colorsTag`. -/
theorem labeledSlider_float_ui_equiv (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    ∃ endSt,
      Jvm.runJvmRes labeledSliderFloatHooks 800 LabeledSliderKt_LabeledSlider_prog
        (labeledSliderFloatInitState label v rStart rEnd enabled hasOnFinished colorsTag) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        labeledSliderUi [] [.text label [.fillMaxWidth none]] [] v rStart rEnd 0 enabled hasOnFinished
          lsLam8100Sig lsLam800Sig colorsTag ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  let innerArgs := labeledSliderFloatInnerArgs label v rStart rEnd enabled hasOnFinished colorsTag
  rcases float_0_to_547 label v rStart rEnd enabled hasOnFinished colorsTag with ⟨rest0, hs1⟩
  rcases float_inner_0_to_650 label v rStart rEnd enabled hasOnFinished colorsTag with ⟨rest, hg1⟩
  rcases float_inner_650_to_1062 rest label v rStart rEnd enabled hasOnFinished colorsTag with ⟨rest2, hg2⟩
  have hEnd := float_inner_1062_to_end rest rest2 label v rStart rEnd enabled hasOnFinished colorsTag
  cases hrIn : Jvm.runJvmResFast labeledSliderGenericHooks 767 LabeledSliderKt_LabeledSlider_1_prog 1062
      (LabeledSliderKt_LabeledSlider_1_prog.drop 1062)
      (floatInnerStateAt1062 rest rest2 label v rStart rEnd enabled hasOnFinished colorsTag) with
  | none => simp [hrIn] at hEnd
  | some pIn =>
    rcases pIn with ⟨rIn, innerEnd⟩
    simp only [hrIn, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEnd
    rcases hEnd with ⟨rfl, hInNodes, hInTrace, hInStack⟩
    have hInnerFull : Jvm.runJvmResFast labeledSliderGenericHooks 1500 LabeledSliderKt_LabeledSlider_1_prog 0
        LabeledSliderKt_LabeledSlider_1_prog
        (Jvm.initJvmState (labeledSliderFloatInnerSlots label v rStart rEnd enabled hasOnFinished colorsTag)
          (.i32 0) (floatHeapAt547 label v rStart rEnd enabled hasOnFinished colorsTag) {}) =
        some (.unit, innerEnd) := by
      rw [runJvmResFast_of_stepFastUntil labeledSliderGenericHooks 650 1500 _ 0 _ _ _ _ _ hg1]
      rw [runJvmResFast_of_stepFastUntil labeledSliderGenericHooks 1062 1144 _ 650 _ _ _ _ _ hg2]
      exact hrIn
    have hStep547 : Jvm.runJvmResFast labeledSliderFloatHooks 427 LabeledSliderKt_LabeledSlider_prog 547
        (LabeledSliderKt_LabeledSlider_prog.drop 547)
        (floatStateAt547 rest0 label v rStart rEnd enabled hasOnFinished colorsTag) =
        Jvm.runJvmResFast labeledSliderFloatHooks 426 LabeledSliderKt_LabeledSlider_prog 548
          (LabeledSliderKt_LabeledSlider_prog.drop 548)
          ⟨548, [], prefixLocals 19 (floatLocsAt547 label v rStart rEnd enabled hasOnFinished colorsTag) rest0,
            innerEnd.jvmHeap, innerEnd.heap⟩ := by
      let floatDisp : LabeledSliderDispatch :=
        { runGetIdentityBijection := evalLiftedStatic labeledSliderBaseHooks 20
            LabeledSliderKt_getIdentitySliderBijection_prog
          runGetLambda425 := evalLiftedStatic labeledSliderBaseHooks 15
            ComposableSingletons_LabeledSliderKt_getLambda__425768715_ComposeLife_ui_mobile_prog
          runGenericLabeledSlider := evalLiftedVoidStatic labeledSliderGenericHooks 1500
            LabeledSliderKt_LabeledSlider_1_prog
          invokeComposable := execLabeledSliderSlotLambda }
      have hHooks : labeledSliderFloatHooks = mkLabeledSliderHooks liftedDescArity floatDisp := rfl
      have hRunDisp :
          floatDisp.runGenericLabeledSlider innerArgs {}
            (floatHeapAt547 label v rStart rEnd enabled hasOnFinished colorsTag) =
          some (none, innerEnd.jvmHeap, innerEnd.heap) :=
        evalLiftedVoidStatic_eq labeledSliderGenericHooks 1500 LabeledSliderKt_LabeledSlider_1_prog
          innerArgs (labeledSliderFloatInnerSlots label v rStart rEnd enabled hasOnFinished colorsTag)
          {} (floatHeapAt547 label v rStart rEnd enabled hasOnFinished colorsTag) .unit innerEnd
          (argsToLocalSlots_floatInner label v rStart rEnd enabled hasOnFinished colorsTag) hInnerFull
      have hPop : popArgs 17 (innerArgs.reverse ++ []) = some (innerArgs, []) := by
        simp only [List.append_nil]; rfl
      have hStep := mkLabeledSliderHooks_stepInvokeStatic_genericLabeledSlider liftedDescArity floatDisp
        (pc := 547)
        (locs := prefixLocals 19 (floatLocsAt547 label v rStart rEnd enabled hasOnFinished colorsTag) rest0)
        (jh := {}) (hp := floatHeapAt547 label v rStart rEnd enabled hasOnFinished colorsTag) hPop hRunDisp
      simp only [List.append_nil] at hStep
      have h427 : (426 : Nat) + 1 = 427 := rfl
      have h548 : (547 : Nat) + 1 = 548 := rfl
      rw [hHooks, hDrop547, ← h427, ← h548]
      dsimp only [floatStateAt547]
      exact Jvm.runJvmResFast_invokestatic_step (mkLabeledSliderHooks liftedDescArity floatDisp) hStep
    have hAfter := float_548_to_end rest0 label v rStart rEnd enabled hasOnFinished colorsTag
      innerEnd.jvmHeap innerEnd.heap hInTrace hInStack
    rw [hInNodes] at hAfter
    have hrun :
        (Jvm.runJvmResFast labeledSliderFloatHooks 800 LabeledSliderKt_LabeledSlider_prog 0
            LabeledSliderKt_LabeledSlider_prog
            (labeledSliderFloatInitState label v rStart rEnd enabled hasOnFinished colorsTag)).map
          (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.updateScopeLambda.isSome)) =
        some (.unit,
          labeledSliderUi [] [.text label [.fillMaxWidth none]] [] v rStart rEnd 0 enabled hasOnFinished
            lsLam8100Sig lsLam800Sig colorsTag,
          true) := by
      rw [runJvmResFast_of_stepFastUntil labeledSliderFloatHooks 547 800 _ 0 _ _ _ _ _ hs1]
      rw [hStep547]
      exact hAfter
    cases hr : Jvm.runJvmResFast labeledSliderFloatHooks 800 LabeledSliderKt_LabeledSlider_prog 0
        LabeledSliderKt_LabeledSlider_prog
        (labeledSliderFloatInitState label v rStart rEnd enabled hasOnFinished colorsTag) with
    | none => simp [hr] at hrun
    | some p =>
      cases p with
      | mk r endSt =>
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨rfl, hn, hu⟩
        exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hn, hu⟩

end UiMobile.KotlinJvmVerification

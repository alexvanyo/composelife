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
import ControlsJvmSemantics
import KotlinJvmBytecode
import models.ControlsUiModel
import proofs.KotlinJvmEquiv.TextFieldDropdownHelpers
import proofs.KotlinJvmEquiv.TextFieldDropdownUiPrefix

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.ControlsUiModel
open UiMobile.ControlsJvmSemantics
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

theorem tfd_childContainer_run
    (label : String) (currentValue o1 o2 : DropdownOptionModel) :
    let hpTr := tfdHeapAfterTrailing label currentValue [o1, o2]
    ∃ cEnd,
      Jvm.runJvmResFast tfdContainerHooks 500 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
        (Jvm.initJvmState
          [(0, .ext (.interactionSource 1)), (1, .ext (.stateRef 0)),
           (2, .ext (.user (.dropdownOptionList [o1, o2]))), (3, .ext (.user .setValueFn)),
           (4, .ext .composer), (5, .i32 0)]
          (.i32 0) { hpTr with frameStack := [], rootNodes := [] } {}) =
        some (.ext .unitObj, cEnd) ∧
      cEnd.heap.rootNodes =
        textFieldDropdownContainerUi false tfdDismissSig tfdItemClickSig [o1, o2] ∧
      cEnd.heap.composer = tfdComposerAfterMenu2 label currentValue o1 o2 ∧
      cEnd.heap.nextLambdaId = 10 ∧
      cEnd.heap.nextInteractionSourceId = 2 ∧
      cEnd.heap.user = default ∧
      cEnd.jvmHeap.statics = [] := by
  let hpTr := tfdHeapAfterTrailing label currentValue [o1, o2]
  let hpC257 := tfdChildContainerHeapAt257 label currentValue [o1, o2]
  rcases tfd_childContainer_0_to_257 label currentValue [o1, o2] with ⟨cLocs, hCPre, hCLocsEq⟩
  rcases tfd_childMenuContent_run label currentValue o1 o2 with
    ⟨mEnd, hMRun, hMNodes, hMComp, hMNextL, hMNextIS, hMUser, hMStatics⟩
  let menuNode : UiNode :=
    .custom "DropdownMenu" [("expanded", "false"), ("onDismissRequest", tfdDismissSig)] []
      (textFieldDropdownMenuContentUi [o1, o2] tfdItemClickSig)
  let contNodes : List UiNode :=
    textFieldDropdownContainerUi false tfdDismissSig tfdItemClickSig [o1, o2]
  let mergedC : ControlsHeap :=
    { hpC257 with
      composer := mEnd.heap.composer
      lambdas := mEnd.heap.lambdas
      nextLambdaId := mEnd.heap.nextLambdaId
      nextInteractionSourceId := mEnd.heap.nextInteractionSourceId
      user := mEnd.heap.user }
  let hpC258 : ControlsHeap := emitNode mergedC menuNode
  have hMenuLam :
      runControlsChildLambda tfdContDisp (.ext (.composableLambda 1272336299 tfdMenuContentSig 5 3))
        [.ext .columnScope, .ext .composer, .i32 0] {} hpC257 =
      some (textFieldDropdownMenuContentUi [o1, o2] tfdItemClickSig, mEnd.jvmHeap, mergedC) := by
    have hGetLam : getLambda? hpC257 5 =
        some (tfdMenuContentSig,
          [.ext (.user (.dropdownOptionList [o1, o2])), .ext (.user .setValueFn), .ext (.stateRef 0)]) := rfl
    have hInv : tfdContDisp.invokeComposable tfdMenuContentSig
        [.ext (.user (.dropdownOptionList [o1, o2])), .ext (.user .setValueFn), .ext (.stateRef 0)]
        [.ext .columnScope, .ext .composer, .i32 0] {} { hpC257 with frameStack := [], rootNodes := [] } =
        some (mEnd.jvmHeap, mEnd.heap) := by
      dsimp only [tfdContDisp]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hMRun]
    unfold runControlsChildLambda
    simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hGetLam, beq_self_eq_true]
    rw [hInv]
    simp only [hMNodes, mergedC]
  have hStepC257 :
      Jvm.stepInvokeStaticGeneric tfdContainerHooks
        ⟨257, tfdChildContainerStackAt257, cLocs, {}, hpC257⟩
        "androidx/compose/material3/SkikoMenu_skikoKt" "DropdownMenu-IlH_yew" tfdDropdownMenuDesc =
      Sum.inl (some ⟨258, [], cLocs, mEnd.jvmHeap, hpC258⟩) :=
    mkControlsHooks_stepInvokeStatic_dropdownMenu tfdContDisp
      (by rfl : extractBool? (.i32 0) = some false)
      (by rfl : extractStr? (.ext (.lambda tfdDismissSig 4 0)) = some tfdDismissSig)
      hMenuLam
  have hMTrace : mEnd.heap.composer.traceEnabled = false := by rw [hMComp]; rfl
  have hCEnd := tfd_childContainer_258_to_end cLocs mEnd.jvmHeap hpC258 hMStatics hMTrace
    [.custom "OutlinedTextFieldDefaults.Container" [("enabled", "true"), ("isError", "false")] [] [],
     menuNode] rfl rfl
  have hCRunMap :
      (Jvm.runJvmResFast tfdContainerHooks 500 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
          TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
          (Jvm.initJvmState
            [(0, .ext (.interactionSource 1)), (1, .ext (.stateRef 0)),
             (2, .ext (.user (.dropdownOptionList [o1, o2]))), (3, .ext (.user .setValueFn)),
             (4, .ext .composer), (5, .i32 0)]
            (.i32 0) { hpTr with frameStack := [], rootNodes := [] } {})).map
        (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.composer, p.2.heap.lambdas,
          p.2.heap.nextLambdaId, p.2.heap.nextInteractionSourceId, p.2.heap.user, p.2.jvmHeap)) =
      some (.ext .unitObj, contNodes,
        mEnd.heap.composer, mEnd.heap.lambdas, mEnd.heap.nextLambdaId,
        mEnd.heap.nextInteractionSourceId, mEnd.heap.user, mEnd.jvmHeap) := by
    rw [runJvmResFast_of_stepControlsUntil tfdContainerHooks 257 500 _ 0 _ _ _ _ _ hCPre]
    rw [tfdDropC257]
    have h253 : (252 : Nat) + 1 = 253 := rfl
    have h258 : (257 : Nat) + 1 = 258 := rfl
    rw [← h253, ← h258]
    rw [Jvm.runJvmResFast_invokestatic_step tfdContainerHooks hStepC257]
    rw [hCLocsEq]
    exact hCEnd
  cases hCRun : Jvm.runJvmResFast tfdContainerHooks 500 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
      (Jvm.initJvmState
        [(0, .ext (.interactionSource 1)), (1, .ext (.stateRef 0)),
         (2, .ext (.user (.dropdownOptionList [o1, o2]))), (3, .ext (.user .setValueFn)),
         (4, .ext .composer), (5, .i32 0)]
        (.i32 0) { hpTr with frameStack := [], rootNodes := [] } {}) with
  | none => simp [hCRun] at hCRunMap
  | some pC =>
    rcases pC with ⟨rC, cEnd⟩
    simp only [hCRun, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hCRunMap
    rcases hCRunMap with ⟨rfl, hCNodes, hCComp, _, hCNextL, hCNextIS, hCUser, hCJh⟩
    refine ⟨cEnd, hCRun, hCNodes, hCComp.trans hMComp, hCNextL.trans hMNextL,
      hCNextIS.trans hMNextIS, hCUser.trans hMUser, ?_⟩
    rw [hCJh]
    exact hMStatics

private theorem runControlsChildLambda_of_getLambda_invoke
    (disp : ControlsDispatch) (key : UInt32) (target : String) (capId arity : Nat)
    (caps extraArgs : List ControlsVal) (jh jh' : Jvm.JvmHeap ControlsExt) (hp childHp' : ControlsHeap)
    (hAr : (arity != extraArgs.length) = false)
    (hGet : getLambda? hp capId = some (target, caps))
    (hInv : disp.invokeComposable target caps extraArgs jh { hp with frameStack := [], rootNodes := [] } =
      some (jh', childHp')) :
    runControlsChildLambda disp (.ext (.composableLambda key target capId arity)) extraArgs jh hp =
      some (childHp'.rootNodes, jh',
        { hp with
          composer := childHp'.composer
          lambdas := childHp'.lambdas
          nextLambdaId := childHp'.nextLambdaId
          nextInteractionSourceId := childHp'.nextInteractionSourceId
          user := childHp'.user }) := by
  unfold runControlsChildLambda
  simp only [hAr, Bool.false_eq_true, ↓reduceIte, hGet, beq_self_eq_true, hInv]

private theorem tfdFullDisp_invoke_container_of_eq
    (interSrc stateRef allVals setVal comp chg : ControlsVal)
    (jh : Jvm.JvmHeap ControlsExt) (hp : ControlsHeap)
    (ret : ControlsVal) (endSt : ControlsState)
    (hRun : Jvm.runJvmResFast tfdContainerHooks 500 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
      (Jvm.initJvmState
        [(0, interSrc), (1, stateRef), (2, allVals), (3, setVal), (4, comp), (5, chg)]
        (.i32 0) hp jh) = some (ret, endSt)) :
    tfdFullDisp.invokeComposable tfdContainerSig
      [interSrc, stateRef, allVals, setVal] [comp, chg] jh hp =
    some (endSt.jvmHeap, endSt.heap) := by
  unfold tfdFullDisp
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [hRun]

theorem tfd_contLam_run
    (label : String) (currentValue o1 o2 : DropdownOptionModel) :
    let hpTr := tfdHeapAfterTrailing label currentValue [o1, o2]
    let contNodes : List UiNode :=
      textFieldDropdownContainerUi false tfdDismissSig tfdItemClickSig [o1, o2]
    ∃ jhC lamsC,
      jhC.statics = [] ∧
      runControlsChildLambda tfdFullDisp (.ext (.composableLambda 2880562550 tfdContainerSig 3 2))
        [.ext .composer, .i32 0] {} hpTr =
      some (contNodes, jhC,
        { hpTr with
          composer := tfdComposerAfterMenu2 label currentValue o1 o2
          lambdas := lamsC
          nextLambdaId := 10
          nextInteractionSourceId := 2
          user := default }) := by
  dsimp only
  rcases tfd_childContainer_run label currentValue o1 o2 with
    ⟨cEnd, hCRun, hCNodes, hCComp, hCNextL, hCNextIS, hCUser, hCStatics⟩
  refine ⟨cEnd.jvmHeap, cEnd.heap.lambdas, hCStatics, ?_⟩
  have hGetLam : getLambda? (tfdHeapAfterTrailing label currentValue [o1, o2]) 3 =
      some (tfdContainerSig,
        [.ext (.interactionSource 1), .ext (.stateRef 0),
         .ext (.user (.dropdownOptionList [o1, o2])), .ext (.user .setValueFn)]) := rfl
  have hInv := tfdFullDisp_invoke_container_of_eq
    (.ext (.interactionSource 1)) (.ext (.stateRef 0))
    (.ext (.user (.dropdownOptionList [o1, o2]))) (.ext (.user .setValueFn))
    (.ext .composer) (.i32 0) {}
    { tfdHeapAfterTrailing label currentValue [o1, o2] with frameStack := [], rootNodes := [] }
    (.ext .unitObj) cEnd hCRun
  have hRun := runControlsChildLambda_of_getLambda_invoke tfdFullDisp 2880562550 tfdContainerSig 3 2
    [.ext (.interactionSource 1), .ext (.stateRef 0),
     .ext (.user (.dropdownOptionList [o1, o2])), .ext (.user .setValueFn)]
    [.ext .composer, .i32 0] {} cEnd.jvmHeap (tfdHeapAfterTrailing label currentValue [o1, o2]) cEnd.heap
    rfl hGetLam hInv
  rw [hCNodes, hCComp, hCNextL, hCNextIS, hCUser] at hRun
  exact hRun

end UiMobile.KotlinJvmVerification

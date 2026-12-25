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
import proofs.KotlinJvmEquiv.TextFieldDropdownUiContainer

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.ControlsUiModel
open UiMobile.ControlsJvmSemantics
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- `@Composable TextFieldDropdown` (`TextFieldDropdown_prog`) initializes `isShowingDropdownMenu = false`,
    emits the clickable top-padded (`8.dp`) `Box` hosting `OutlinedTextFieldDefaults.decorator` with
    `label`, `ArrowDropDown` trailing icon, `container` (`Container` + `DropdownMenu` fan-out over
    `allValues`), and `Decoration` (`Text(displayText, Modifier.fillMaxWidth())`), executing EVERY
    nested composable lambda from its real lifted bytecode universally over symbolic `label`,
    `currentValue`, `o1`, and `o2`. -/
theorem textFieldDropdown_ui_equiv
    (label : String) (currentValue o1 o2 : DropdownOptionModel) :
    ∃ endSt,
      Jvm.runJvmRes tfdFullHooks 1000 TextFieldDropdownKt_TextFieldDropdown_prog
        (textFieldDropdownInitState label currentValue [o1, o2]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        textFieldDropdownUi [] label currentValue [o1, o2] false
          tfdOpenClickSig tfdDismissSig tfdItemClickSig ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  rcases tfd_0_to_546 label currentValue [o1, o2] with ⟨locs, hPre, hLocsEq⟩
  rcases tfd_contLam_run label currentValue o1 o2 with ⟨jhC, lamsC, hCStatics, hContLam⟩
  let hp546 := tfdHeapAt546 label currentValue [o1, o2]
  let contNodes : List UiNode :=
    textFieldDropdownContainerUi false tfdDismissSig tfdItemClickSig [o1, o2]
  have hLblLam := tfd_lblLam_run label currentValue [o1, o2]
  have hTrLam := tfd_trLam_run label currentValue [o1, o2]
  let decProps : List (String × String) :=
    [ ("text", currentValue.displayText),
      ("enabled", "true"),
      ("lineLimits", "SingleLine"),
      ("hasLeadingIcon", if !(tfdLeadingIconVal currentValue).isNull then "true" else "false") ]
  let decChildren : List UiNode :=
    [ UiNode.custom "Label" [] [] [.text label []],
      UiNode.custom "TrailingIcon" [] [] [.icon (textFieldDropdownTrailingIcon false) none []],
      UiNode.custom "Container" [] [] contNodes ]
  let hp547 : ControlsHeap :=
    { composer := tfdComposerAfterMenu2 label currentValue o1 o2
      frameStack := [{ kind := "Box", mods := tfdBoxMods, children := [], reused := false }]
      rootNodes := []
      lambdas := lamsC
      nextLambdaId := 10
      nextInteractionSourceId := 2
      user := { decorators := [(1, decProps, decChildren)], nextDecoratorId := 2 } }
  have hStep546 :
      Jvm.stepInvokeVirtualGeneric tfdFullHooks
        ⟨546, tfdStackAt546 currentValue, locs, {}, hp546⟩
        "androidx/compose/material3/OutlinedTextFieldDefaults" "decorator" tfdDecoratorDesc =
      Sum.inl (some ⟨547, [.ext (.user (.textFieldDecorator 1))], locs, jhC, hp547⟩) :=
    mkControlsHooks_stepInvokeVirtual_decorator tfdFullDisp
      (by rfl : extractBool? (.i32 1) = some true)
      (by rfl : extractBool? (.i32 0) = some false)
      hLblLam hTrLam hContLam
  have hHasLead : (!(tfdLeadingIconVal currentValue).isNull) = currentValue.leadingIconTag.isSome := by
    cases currentValue with
    | mk d l => cases l <;> rfl
  have hEnd := tfd_547_to_end locs label currentValue o1 o2 jhC lamsC decProps decChildren hCStatics
  have hRun :
      (Jvm.runJvmResFast tfdFullHooks 1000 TextFieldDropdownKt_TextFieldDropdown_prog 0
          TextFieldDropdownKt_TextFieldDropdown_prog
          (textFieldDropdownInitState label currentValue [o1, o2])).map
        (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.updateScopeLambda.isSome)) =
      some (.unit,
        textFieldDropdownUi [] label currentValue [o1, o2] false
          tfdOpenClickSig tfdDismissSig tfdItemClickSig,
        true) := by
    rw [runJvmResFast_of_stepControlsUntil tfdFullHooks 546 1000 _ 0 _ _ _ _ _ hPre]
    rw [tfdDrop546]
    have h490 : (489 : Nat) + 1 = 490 := rfl
    have h547 : (546 : Nat) + 1 = 547 := rfl
    rw [← h490, ← h547]
    rw [Jvm.runJvmResFast_invokevirtual_step tfdFullHooks hStep546]
    rw [hLocsEq]
    have hNodesEq :
        [.layout "Box" tfdBoxMods
          [.custom "OutlinedTextFieldDefaults.Decoration" decProps []
            (decChildren ++ [.custom "InnerTextField" [] [] [.text currentValue.displayText [.fillMaxWidth none]]])]] =
        textFieldDropdownUi [] label currentValue [o1, o2] false
          tfdOpenClickSig tfdDismissSig tfdItemClickSig := by
      simp only [decProps, decChildren, hHasLead, textFieldDropdownUi, tfdBoxMods, contNodes,
        List.nil_append, List.cons_append]
    rw [← hNodesEq]
    exact hEnd
  cases hr : Jvm.runJvmResFast tfdFullHooks 1000 TextFieldDropdownKt_TextFieldDropdown_prog 0
      TextFieldDropdownKt_TextFieldDropdown_prog
      (textFieldDropdownInitState label currentValue [o1, o2]) with
  | none => simp [hr] at hRun
  | some p =>
    cases p with
    | mk r endSt =>
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hRun
      rcases hRun with ⟨rfl, hn, hu⟩
      exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hn, hu⟩

end UiMobile.KotlinJvmVerification

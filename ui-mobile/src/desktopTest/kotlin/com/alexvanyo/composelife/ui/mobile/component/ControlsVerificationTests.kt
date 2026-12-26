/*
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
 */

package com.alexvanyo.composelife.ui.mobile.component

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `@Composable TextFieldDropdown`,
 * `ComposableSingletons$EditableSliderKt`, `EditableSliderState`, and `@Composable EditableSlider`
 * by lifting their live compiled `.class` bytecode into Lean 4.
 */
class ControlsVerificationTests {
    @Test
    fun textFieldDropdown_bytecode_equiv() {
        textFieldDropdownSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_textFieldDropdown_equiv",
            leanBody = textFieldDropdownLeanBody,
        )
    }

    @Test
    fun composableSingletons_editableSlider_bytecode_equiv() {
        singletonsSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_composableSingletons_editableSlider_equiv",
            leanBody = singletonsLeanBody,
        )
    }

    @Test
    fun editableSliderState_bytecode_equiv() {
        editableSliderStateSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_editableSliderState_equiv",
            leanBody = editableSliderStateLeanBody,
        )
    }

    @Test
    fun editableSlider_bytecode_equiv() {
        editableSliderSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_editableSlider_equiv",
            leanBody = editableSliderLeanBody,
        )
    }
}

private val textFieldDropdownLeanBody = """
    |open UiMobile in
    |theorem real_textFieldDropdown_equiv
    |    (label : String) (currentValue o1 o2 : DropdownOptionModel)
    |    (initShowing : Bool) :
    |    let s0 : TextFieldDropdownState :=
    |      { isShowingDropdownMenu := initShowing, selectedHistory := [] }
    |    RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_1_prog =
    |      KotlinJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_1_prog ∧
    |    RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_2_prog =
    |      KotlinJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_2_prog ∧
    |    RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_3_0_prog =
    |      KotlinJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_3_0_prog ∧
    |    RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog =
    |      KotlinJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog ∧
    |    RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_3_prog =
    |      KotlinJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_3_prog ∧
    |    RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_0_0_prog =
    |      KotlinJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_0_0_prog ∧
    |    RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog =
    |      KotlinJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog ∧
    |    RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog =
    |      KotlinJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog ∧
    |    RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog =
    |      KotlinJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog ∧
    |    RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog =
    |      KotlinJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog ∧
    |    RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_5_prog =
    |      KotlinJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_5_prog ∧
    |    (∃ endSt,
    |      Jvm.runJvmRes tfdStateHooks 40
    |        RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_1_0_prog
    |        (initComposeState
    |          [(0, .ext (.user .setValueFn)),
    |           (1, .ext (.user (.dropdownOption o1))),
    |           (2, .ext (.stateRef 0))]
    |          (mkShowingStateHeap initShowing)) =
    |        some (.ext .unitObj, endSt) ∧
    |      (Compose.readMutableState endSt.heap.composer 0).map Prod.fst =
    |        some (.boxedBool (textFieldDropdownSelect s0 o1).isShowingDropdownMenu) ∧
    |      endSt.heap.user.setValueCalls =
    |        (textFieldDropdownSelect s0 o1).selectedHistory) ∧
    |    (∃ endSt,
    |      Jvm.runJvmRes tfdFullHooks 1000
    |        RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_prog
    |        (textFieldDropdownInitState label currentValue [o1, o2]) =
    |        some (.unit, endSt) ∧
    |      endSt.heap.rootNodes =
    |        textFieldDropdownUi [] label currentValue [o1, o2] false
    |          tfdOpenClickSig tfdDismissSig tfdItemClickSig ∧
    |      endSt.heap.updateScopeLambda.isSome = true) := by
    |  have hSel :
    |      RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_1_0_prog =
    |      KotlinJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_1_0_prog := rfl
    |  have hUi :
    |      RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_prog =
    |      KotlinJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_prog := rfl
    |  rw [hSel, hUi]
    |  rcases textFieldDropdown_callbacks_equiv initShowing o1 with ⟨_, _, hSelRun⟩
    |  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    |    hSelRun,
    |    textFieldDropdown_ui_equiv label currentValue o1 o2⟩
""".trimMargin()

private val singletonsLeanBody = """
    |open UiMobile in
    |theorem real_composableSingletons_editableSlider_equiv (changedActive : Bool) :
    |    let chg : UInt32 := if changedActive then 0 else 2
    |    RealJvmBytecode.ComposableSingletons_EditableSliderKt_init_prog =
    |      KotlinJvmBytecode.ComposableSingletons_EditableSliderKt_init_prog ∧
    |    RealJvmBytecode.ComposableSingletons_EditableSliderKt_clinit_prog =
    |      KotlinJvmBytecode.ComposableSingletons_EditableSliderKt_clinit_prog ∧
    |    RealJvmBytecode.ComposableSingletons_EditableSliderKt_getLambda__705699693_ComposeLife_ui_mobile_prog =
    |      KotlinJvmBytecode.ComposableSingletons_EditableSliderKt_getLambda__705699693_ComposeLife_ui_mobile_prog ∧
    |    RealJvmBytecode.ComposableSingletons_EditableSliderKt_getLambda_1_ComposeLife_ui_mobile_prog =
    |      KotlinJvmBytecode.ComposableSingletons_EditableSliderKt_getLambda_1_ComposeLife_ui_mobile_prog ∧
    |    RealJvmBytecode.ComposableSingletons_EditableSliderKt_getLambda_264578020_ComposeLife_ui_mobile_prog =
    |      KotlinJvmBytecode.ComposableSingletons_EditableSliderKt_getLambda_264578020_ComposeLife_ui_mobile_prog ∧
    |    (∃ endL1,
    |      Jvm.runJvmRes (esBaseHooks) 60
    |        RealJvmBytecode.ComposableSingletons_EditableSliderKt__get_lambda__705699693__lambda_0_prog
    |        (initComposeState [(0, .ext .composer), (1, .i32 chg)] (controlsLambdaInitHeap)) =
    |        some (.ext .unitObj, endL1) ∧
    |      endL1.heap.rootNodes = []) ∧
    |    (∃ endL2,
    |      Jvm.runJvmRes (esBaseHooks) 60
    |        RealJvmBytecode.ComposableSingletons_EditableSliderKt__get_lambda_264578020__lambda_0_prog
    |        (initComposeState [(0, .ext .composer), (1, .i32 chg)] (controlsLambdaInitHeap)) =
    |        some (.ext .unitObj, endL2) ∧
    |      endL2.heap.rootNodes = []) := by
    |  have hl1 :
    |      RealJvmBytecode.ComposableSingletons_EditableSliderKt__get_lambda__705699693__lambda_0_prog =
    |      KotlinJvmBytecode.ComposableSingletons_EditableSliderKt__get_lambda__705699693__lambda_0_prog := rfl
    |  have hl2 :
    |      RealJvmBytecode.ComposableSingletons_EditableSliderKt__get_lambda_264578020__lambda_0_prog =
    |      KotlinJvmBytecode.ComposableSingletons_EditableSliderKt__get_lambda_264578020__lambda_0_prog := rfl
    |  rw [hl1, hl2]
    |  rcases composableSingletons_editableSlider_equiv changedActive with
    |    ⟨_, _, hL1, hL2⟩
    |  exact ⟨rfl, rfl, rfl, rfl, rfl, hL1, hL2⟩
""".trimMargin()

private val editableSliderStateLeanBody = """
    |open UiMobile in
    |theorem real_editableSliderState_equiv
    |    (textToValue : String → Option Int) (lo hi : Int) (hLoHi : lo ≤ hi)
    |    (transientText nonTransientText : String)
    |    (persisted : SessionValueModel Int) (localSessionId : Nat)
    |    (isFirst isFocused hasOnFinished : Bool) (nextUuid : Nat) :
    |    let (addr, jh) := allocEditableSliderState {} lo hi transientText nonTransientText
    |      persisted localSessionId hasOnFinished 0
    |    let m := mkEsModel textToValue lo hi transientText nonTransientText
    |      persisted isFirst nextUuid hasOnFinished
    |    let m' := m.onTextFieldFocusChanged isFocused
    |  RealJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_init_prog =
    |  KotlinJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_init_prog ∧
    |  RealJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog =
    |  KotlinJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog ∧
    |  RealJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTransientValue_prog =
    |  KotlinJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTransientValue_prog ∧
    |  RealJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getCurrentValue_prog =
    |  KotlinJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getCurrentValue_prog ∧
    |  RealJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTextFieldState_prog =
    |  KotlinJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTextFieldState_prog ∧
    |  RealJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog =
    |  KotlinJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog ∧
    |  RealJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getPlaceholderText_prog =
    |  KotlinJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getPlaceholderText_prog ∧
    |  RealJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_isError_prog =
    |  KotlinJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_isError_prog ∧
    |  RealJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onSliderValueChange_prog =
    |  KotlinJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onSliderValueChange_prog ∧
    |  (∃ endSt,
    |    Jvm.runJvmRes (esFullStateHooks textToValue) 80
    |  RealJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onTextFieldFocusChanged_prog
    |      (initComposeState [(0, .heapRef addr), (1, .ext (.user (.focusState isFocused)))]
    |        (mkIsFirstHeap isFirst nextUuid) jh) =
    |      some (.unit, endSt) ∧
    |    endSt.heap.user.sessionValueCommits = m'.commits ∧
    |    endSt.heap.user.finishedCalls = m'.finishedCount ∧
    |    endSt.heap.user.nextUuid = m'.nextUuid ∧
    |    (Compose.readMutableState endSt.heap.composer 0).map Prod.fst =
    |      some (.boxedBool m'.isFirstFocusedChanged)) := by
    |  have hFoc :
    |RealJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onTextFieldFocusChanged_prog =
    |KotlinJvmBytecode.EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onTextFieldFocusChanged_prog
    |    := rfl
    |  rw [hFoc]
    |  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    |    editableSliderState_onTextFieldFocusChanged_equiv textToValue lo hi hLoHi
    |      transientText nonTransientText persisted localSessionId
    |      isFirst isFocused hasOnFinished nextUuid⟩
""".trimMargin()

private val editableSliderLeanBody = """
    |open UiMobile in
    |theorem real_editableSlider_equiv
    |    (textToValue : String → Option Int) (valueText : Int → String)
    |    (labelAndValueText : Int → String) (lo hi : Int) (hLoHi : lo ≤ hi)
    |    (labelText serTag bijTag colTag inTransTag : String)
    |    (persisted : SessionValueModel Int) (enabled hasOnFinished : Bool) (steps : UInt32) :
    |    let initText := valueText persisted.value
    |    let m := mkEsModel textToValue lo hi initText initText persisted true 1 hasOnFinished
    |    RealJvmBytecode.EditableSliderKt_rememberEditableSliderState_prog =
    |      KotlinJvmBytecode.EditableSliderKt_rememberEditableSliderState_prog ∧
    |    RealJvmBytecode.EditableSliderKt_rememberEditableSliderState_lambda_1_prog =
    |      KotlinJvmBytecode.EditableSliderKt_rememberEditableSliderState_lambda_1_prog ∧
    |    RealJvmBytecode.EditableSliderKt_rememberEditableSliderState_lambda_2_prog =
    |      KotlinJvmBytecode.EditableSliderKt_rememberEditableSliderState_lambda_2_prog ∧
    |    RealJvmBytecode.EditableSliderKt_rememberEditableSliderState_lambda_5_prog =
    |      KotlinJvmBytecode.EditableSliderKt_rememberEditableSliderState_lambda_5_prog ∧
    |    RealJvmBytecode.EditableSliderKt_EditableSlider_lambda_3_1_0_prog =
    |      KotlinJvmBytecode.EditableSliderKt_EditableSlider_lambda_3_1_0_prog ∧
    |    RealJvmBytecode.EditableSliderKt_EditableSlider_lambda_3_2_prog =
    |      KotlinJvmBytecode.EditableSliderKt_EditableSlider_lambda_3_2_prog ∧
    |    RealJvmBytecode.EditableSliderKt_EditableSlider_lambda_3_3_prog =
    |      KotlinJvmBytecode.EditableSliderKt_EditableSlider_lambda_3_3_prog ∧
    |    RealJvmBytecode.EditableSliderKt_EditableSlider_lambda_3_prog =
    |      KotlinJvmBytecode.EditableSliderKt_EditableSlider_lambda_3_prog ∧
    |    RealJvmBytecode.EditableSliderKt_EditableSlider_lambda_4_prog =
    |      KotlinJvmBytecode.EditableSliderKt_EditableSlider_lambda_4_prog ∧
    |    RealJvmBytecode.EditableSliderKt_rememberEditableSliderState_lambda_3_0_prog =
    |      KotlinJvmBytecode.EditableSliderKt_rememberEditableSliderState_lambda_3_0_prog ∧
    |    RealJvmBytecode.EditableSliderKt_access_rememberEditableSliderState_lambda_1_prog =
    |      KotlinJvmBytecode.EditableSliderKt_access_rememberEditableSliderState_lambda_1_prog ∧
    |    RealJvmBytecode.EditableSliderKt_access_rememberEditableSliderState_lambda_2_prog =
    |      KotlinJvmBytecode.EditableSliderKt_access_rememberEditableSliderState_lambda_2_prog ∧
    |    RealJvmBytecode.EditableSliderKt_access_rememberEditableSliderState_lambda_5_prog =
    |      KotlinJvmBytecode.EditableSliderKt_access_rememberEditableSliderState_lambda_5_prog ∧
    |    (∃ endSt,
    |      Jvm.runJvmRes (esExplicitHooks textToValue valueText labelAndValueText) 1000
    |        RealJvmBytecode.EditableSliderKt_EditableSlider_1_prog
    |        (esExplicitInitState labelText serTag bijTag colTag inTransTag
    |          lo hi persisted enabled hasOnFinished steps) =
    |        some (.unit, endSt) ∧
    |      endSt.heap.rootNodes =
    |        editableSliderUi (labelAndValueText m.currentValue) (toString m.currentValue)
    |          (formatIntRange lo hi) "onSliderValueChange" [] 1 enabled steps hasOnFinished colTag
    |          (editableSliderTextFieldUi initText labelText initText m.isError inTransTag
    |            "onTextFieldFocusChanged" esKeyboardActionSig 2 [] [] [])
    |          [] ∧
    |      endSt.heap.updateScopeLambda.isSome = true) ∧
    |    (∃ endSt,
    |      Jvm.runJvmRes (esReifiedHooks textToValue valueText labelAndValueText) 500
    |        RealJvmBytecode.EditableSliderKt_EditableSlider_prog
    |        (esReifiedInitState labelText bijTag colTag inTransTag
    |          lo hi persisted enabled hasOnFinished steps) =
    |        some (.unit, endSt) ∧
    |      endSt.heap.rootNodes =
    |        editableSliderUi (labelAndValueText m.currentValue) (toString m.currentValue)
    |          (formatIntRange lo hi) "onSliderValueChange" [] 1 enabled steps hasOnFinished colTag
    |          (editableSliderTextFieldUi initText labelText initText m.isError inTransTag
    |            "onTextFieldFocusChanged" esKeyboardActionSig 2 [] [] [])
    |          [] ∧
    |      endSt.heap.updateScopeLambda.isSome = true) := by
    |  have hExp :
    |      RealJvmBytecode.EditableSliderKt_EditableSlider_1_prog =
    |      KotlinJvmBytecode.EditableSliderKt_EditableSlider_1_prog := rfl
    |  have hReif :
    |      RealJvmBytecode.EditableSliderKt_EditableSlider_prog =
    |      KotlinJvmBytecode.EditableSliderKt_EditableSlider_prog := rfl
    |  rw [hExp, hReif]
    |  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    |    editableSlider_explicit_ui_equiv textToValue valueText labelAndValueText
    |      lo hi hLoHi labelText serTag bijTag colTag inTransTag
    |      persisted enabled hasOnFinished steps,
    |    editableSlider_reified_ui_equiv textToValue valueText labelAndValueText
    |      lo hi hLoHi labelText bijTag colTag inTransTag
    |      persisted enabled hasOnFinished steps⟩
""".trimMargin()

private val textFieldDropdownImports = listOf(
    "Jvm.Semantics",
    "ComposeJvmSemantics",
    "ControlsJvmSemantics",
    "KotlinJvmBytecode",
    "models.ControlsUiModel",
    "proofs.KotlinJvmEquiv.TextFieldDropdownHelpers",
    "proofs.KotlinJvmEquiv.TextFieldDropdownUiPrefix",
    "proofs.KotlinJvmEquiv.TextFieldDropdownUiContainer",
    "proofs.KotlinJvmEquiv.TextFieldDropdownUi",
)

private val editableSliderImports = listOf(
    "Jvm.Semantics",
    "ComposeJvmSemantics",
    "ControlsJvmSemantics",
    "KotlinJvmBytecode",
    "models.ControlsUiModel",
    "proofs.KotlinJvmEquiv.EditableSliderState",
    "proofs.KotlinJvmEquiv.EditableSliderHelpers",
    "proofs.KotlinJvmEquiv.EditableSliderUiPrefix",
    "proofs.KotlinJvmEquiv.EditableSliderUiChild",
    "proofs.KotlinJvmEquiv.EditableSliderUi",
)

private val controlsOpens = listOf(
    "ComposeJvm",
    "UiMobile.ControlsUiModel",
    "UiMobile.ControlsJvmSemantics",
    "UiMobile.KotlinJvmVerification",
)

private val textFieldDropdownSpec = JvmBytecodeVerificationSpec(
    moduleDirName = "ui-mobile",
    classResourcePath =
    "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.class",
    realBytecodeNamespace = "UiMobile.RealJvmBytecode",
    instrType = "Jvm.JvmInstr",
    requiredProgs = listOf(
        "TextFieldDropdownKt_TextFieldDropdown_prog",
        "TextFieldDropdownKt_TextFieldDropdown_lambda_1_prog",
        "TextFieldDropdownKt_TextFieldDropdown_lambda_2_prog",
        "TextFieldDropdownKt_TextFieldDropdown_lambda_3_0_prog",
        "TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog",
        "TextFieldDropdownKt_TextFieldDropdown_lambda_4_3_prog",
        "TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_0_0_prog",
        "TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog",
        "TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_1_0_prog",
        "TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog",
        "TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog",
        "TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog",
        "TextFieldDropdownKt_TextFieldDropdown_lambda_5_prog",
    ),
    defaultImports = textFieldDropdownImports,
    defaultOpens = controlsOpens,
)

private val singletonsSpec = JvmBytecodeVerificationSpec(
    moduleDirName = "ui-mobile",
    classResourcePath =
    "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons\$EditableSliderKt.class",
    realBytecodeNamespace = "UiMobile.RealJvmBytecode",
    instrType = "Jvm.JvmInstr",
    requiredProgs = listOf(
        "ComposableSingletons_EditableSliderKt_init_prog",
        "ComposableSingletons_EditableSliderKt_getLambda__705699693_ComposeLife_ui_mobile_prog",
        "ComposableSingletons_EditableSliderKt_getLambda_1_ComposeLife_ui_mobile_prog",
        "ComposableSingletons_EditableSliderKt_getLambda_264578020_ComposeLife_ui_mobile_prog",
        "ComposableSingletons_EditableSliderKt__get_lambda__705699693__lambda_0_prog",
        "ComposableSingletons_EditableSliderKt__get_lambda_264578020__lambda_0_prog",
        "ComposableSingletons_EditableSliderKt_clinit_prog",
    ),
    defaultImports = editableSliderImports,
    defaultOpens = controlsOpens,
)

private val editableSliderStateSpec = JvmBytecodeVerificationSpec(
    moduleDirName = "ui-mobile",
    classResourcePath =
    "com/alexvanyo/composelife/ui/mobile/component/" +
        "EditableSliderKt\$rememberEditableSliderState\$editableSliderState\$1\$1.class",
    realBytecodeNamespace = "UiMobile.RealJvmBytecode",
    instrType = "Jvm.JvmInstr",
    requiredProgs = listOf(
        "EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_init_prog",
        "EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_parseValue_prog",
        "EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTransientValue_prog",
        "EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getCurrentValue_prog",
        "EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getTextFieldState_prog",
        "EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getSliderLabel_prog",
        "EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_getPlaceholderText_prog",
        "EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_isError_prog",
        "EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onSliderValueChange_prog",
        "EditableSliderKt_rememberEditableSliderState_editableSliderState_1_1_onTextFieldFocusChanged_prog",
    ),
    defaultImports = editableSliderImports,
    defaultOpens = controlsOpens,
)

private val editableSliderSpec = JvmBytecodeVerificationSpec(
    moduleDirName = "ui-mobile",
    classResourcePath =
    "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.class",
    realBytecodeNamespace = "UiMobile.RealJvmBytecode",
    instrType = "Jvm.JvmInstr",
    requiredProgs = listOf(
        "EditableSliderKt_EditableSlider_prog",
        "EditableSliderKt_EditableSlider_1_prog",
        "EditableSliderKt_rememberEditableSliderState_prog",
        "EditableSliderKt_rememberEditableSliderState_lambda_1_prog",
        "EditableSliderKt_rememberEditableSliderState_lambda_2_prog",
        "EditableSliderKt_rememberEditableSliderState_lambda_5_prog",
        "EditableSliderKt_EditableSlider_lambda_3_1_0_prog",
        "EditableSliderKt_EditableSlider_lambda_3_2_prog",
        "EditableSliderKt_EditableSlider_lambda_3_3_prog",
        "EditableSliderKt_EditableSlider_lambda_3_prog",
        "EditableSliderKt_EditableSlider_lambda_4_prog",
        "EditableSliderKt_rememberEditableSliderState_lambda_3_0_prog",
        "EditableSliderKt_access_rememberEditableSliderState_lambda_1_prog",
        "EditableSliderKt_access_rememberEditableSliderState_lambda_2_prog",
        "EditableSliderKt_access_rememberEditableSliderState_lambda_5_prog",
    ),
    defaultImports = editableSliderImports,
    defaultOpens = controlsOpens,
)

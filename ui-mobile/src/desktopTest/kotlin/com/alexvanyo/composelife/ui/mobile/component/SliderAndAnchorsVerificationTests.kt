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
 * Standard `@Test` suite verifying `ContinuousDraggableAnchors`, `IdentitySliderBijection`,
 * `ComposableSingletons$LabeledSliderKt`, and `@Composable LabeledSlider` by lifting their live
 * compiled `.class` bytecode into Lean 4.
 */
class SliderAndAnchorsVerificationTests {
    @Test
    fun continuousDraggableAnchors_bytecode_equiv() {
        anchorsSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_continuousDraggableAnchors_equiv",
            leanBody = """
                |theorem real_continuousDraggableAnchors_equiv
                |    (a b : ContinuousDraggableAnchorsModel) (pos anchor newMin newMax : Float32)
                |    (searchUpwards : Bool) (idx mask : UInt32)
                |    (hRange : decide (a.minPos > a.maxPos) = false) :
                |    let (addr, jh) := mkAnchorsHeap a.minPos a.maxPos
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_init_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_init_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_clinit_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_clinit_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_getSize_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_getSize_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_minPosition_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_minPosition_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_maxPosition_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_maxPosition_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_component1_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_component1_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_component2_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_component2_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_anchorAt_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_anchorAt_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_positionAt_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_positionAt_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_positionOf_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_positionOf_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_toString_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_toString_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_hashCode_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_hashCode_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_copy_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_copy_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_copy_default_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_copy_default_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_equals_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_equals_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_closestAnchor_2_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_closestAnchor_2_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_closestAnchor_3_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_closestAnchor_3_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_anchorAt_1_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_anchorAt_1_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_positionOf_1_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_positionOf_1_prog ∧
                |    UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_hasPositionFor_1_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_hasPositionFor_1_prog ∧
                |    Jvm.runJvm anchorsBaseHooks 30
                |      UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_closestAnchor_prog
                |      (Jvm.initJvmState [(0, .heapRef addr), (1, .f32 pos)] (.i32 0) () jh) =
                |      some (.ext (.boxedFloat (a.closestAnchor pos))) ∧
                |    Jvm.runJvm anchorsBaseHooks 60
                |      UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_closestAnchor_1_prog
                |      (Jvm.initJvmState
                |        [(0, .heapRef addr), (1, .f32 pos), (2, .i32 (if searchUpwards then 1 else 0))]
                |        (.i32 0) () jh) =
                |      some (optBoxedFloat (a.closestAnchorDirectional pos searchUpwards)) ∧
                |    Jvm.runJvm anchorsBaseHooks 30
                |      UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_hasPositionFor_prog
                |      (Jvm.initJvmState [(0, .heapRef addr), (1, .f32 anchor)] (.i32 0) () jh) =
                |      some (.i32 (if a.hasPositionFor anchor then 1 else 0)) := by
                |  have hc0 : UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_closestAnchor_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_closestAnchor_prog := rfl
                |  have hc1 : UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_closestAnchor_1_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_closestAnchor_1_prog := rfl
                |  have hhp : UiMobile.RealJvmBytecode.ContinuousDraggableAnchors_hasPositionFor_prog =
                |      UiMobile.KotlinJvmBytecode.ContinuousDraggableAnchors_hasPositionFor_prog := rfl
                |  rw [hc0, hc1, hhp]
                |  have _ := continuousDraggableAnchors_accessors_equiv a idx anchor
                |  have _ := continuousDraggableAnchors_copyDefault_equiv a newMin newMax mask
                |  have _ := continuousDraggableAnchors_equals_equiv a b
                |  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    rfl, rfl, rfl, rfl, rfl,
                |    continuousDraggableAnchors_closestAnchor_equiv a pos hRange,
                |    continuousDraggableAnchors_closestAnchorDirectional_equiv a pos searchUpwards hRange,
                |    continuousDraggableAnchors_hasPositionFor_equiv a anchor⟩
            """.trimMargin(),
        )
    }

    @Test
    fun composableSingletons_labeledSlider_bytecode_equiv() {
        singletonsSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_composableSingletons_labeledSlider_equiv",
            leanBody = singletonsLeanBody,
        )
    }

    @Test
    fun identitySliderBijection_bytecode_equiv() {
        bijectionSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_identitySliderBijection_equiv",
            leanBody = """
                |theorem real_identitySliderBijection_equiv (x : Float32) :
                |    UiMobile.RealJvmBytecode.LabeledSliderKt_IdentitySliderBijection_1_init_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_IdentitySliderBijection_1_init_prog ∧
                |    UiMobile.RealJvmBytecode.LabeledSliderKt_IdentitySliderBijection_1_valueToSlider_1_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_IdentitySliderBijection_1_valueToSlider_1_prog ∧
                |    UiMobile.RealJvmBytecode.LabeledSliderKt_IdentitySliderBijection_1_sliderToValue_1_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_IdentitySliderBijection_1_sliderToValue_1_prog ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes labeledSliderBaseHooks 10
                |        UiMobile.RealJvmBytecode.LabeledSliderKt_IdentitySliderBijection_1_valueToSlider_prog
                |        (initComposeState [(0, .ext (.user .identityBijection)), (1, .f32 x)]) =
                |        some (.f32 (identitySliderBijection.valueToSlider x), endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes labeledSliderBaseHooks 10
                |        UiMobile.RealJvmBytecode.LabeledSliderKt_IdentitySliderBijection_1_sliderToValue_prog
                |        (initComposeState [(0, .ext (.user .identityBijection)), (1, .f32 x)]) =
                |        some (.ext (.user (.boxedFloat (identitySliderBijection.sliderToValue x))), endSt)) := by
                |  have hv :
                |      UiMobile.RealJvmBytecode.LabeledSliderKt_IdentitySliderBijection_1_valueToSlider_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_IdentitySliderBijection_1_valueToSlider_prog := rfl
                |  have hs :
                |      UiMobile.RealJvmBytecode.LabeledSliderKt_IdentitySliderBijection_1_sliderToValue_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_IdentitySliderBijection_1_sliderToValue_prog := rfl
                |  rw [hv, hs]
                |  rcases identitySliderBijection_and_helpers_equiv x x x with
                |    ⟨_, hvRun, hsRun, _, _, _, _, _, _, _⟩
                |  exact ⟨rfl, rfl, rfl, hvRun, hsRun⟩
            """.trimMargin(),
        )
    }

    @Test
    fun labeledSlider_ui_and_semantics_bytecode_equiv() {
        labeledSliderSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_labeledSlider_equiv",
            leanBody = """
                |theorem real_labeledSlider_equiv
                |    (label : String) (v rStart rEnd sliderValue targetValue : Float32)
                |    (enabled hasOnFinished : Bool) (colorsTag : String)
                |    (steps : Nat) (hBound : steps + 2 < 2 ^ 31)
                |    (hRange : decide (rStart > rEnd) = false) :
                |    let expectedSp := runSetProgress identitySliderBijection rStart rEnd 0 [] sliderValue targetValue
                |    UiMobile.RealJvmBytecode.LabeledSliderKt_getIdentitySliderBijection_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_getIdentitySliderBijection_prog ∧
                |    UiMobile.RealJvmBytecode.LabeledSliderKt_toSlider_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_toSlider_prog ∧
                |    UiMobile.RealJvmBytecode.LabeledSliderKt_toValue_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_toValue_prog ∧
                |    UiMobile.RealJvmBytecode.LabeledSliderKt_toSlider_1_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_toSlider_1_prog ∧
                |    UiMobile.RealJvmBytecode.LabeledSliderKt_toValue_1_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_toValue_1_prog ∧
                |    UiMobile.RealJvmBytecode.LabeledSliderKt_LabeledSlider_lambda_1_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_LabeledSlider_lambda_1_prog ∧
                |    UiMobile.RealJvmBytecode.LabeledSliderKt_LabeledSlider_lambda_2_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_LabeledSlider_lambda_2_prog ∧
                |    UiMobile.RealJvmBytecode.LabeledSliderKt_LabeledSlider_lambda_4_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_LabeledSlider_lambda_4_prog ∧
                |    UiMobile.RealJvmBytecode.LabeledSliderKt_LabeledSlider_lambda_8_0_0_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_LabeledSlider_lambda_8_0_0_prog ∧
                |    UiMobile.RealJvmBytecode.LabeledSliderKt_LabeledSlider_lambda_8_1_0_0_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_LabeledSlider_lambda_8_1_0_0_prog ∧
                |    UiMobile.RealJvmBytecode.LabeledSliderKt_LabeledSlider_lambda_9_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_LabeledSlider_lambda_9_prog ∧
                |    (∃ addr endSt,
                |      Jvm.runJvmRes labeledSliderBaseHooks ((steps + 2) * 25 + 23)
                |        UiMobile.RealJvmBytecode.LabeledSliderKt_stepsToTickFractions_prog
                |        (initComposeState [(0, .i32 (UInt32.ofNat steps))]) = some (.heapRef addr, endSt) ∧
                |      readBoxedFloatList? endSt.jvmHeap addr = some (stepsToTickFractions steps)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes labeledSliderRangeHooks 60
                |        UiMobile.RealJvmBytecode.LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog
                |        (initComposeState
                |          [(0, .ext (.user (.closedFloatRange rStart rEnd))), (1, .i32 0), (2, .heapRef 0),
                |           (3, .f32 sliderValue), (4, .ext (.user .identityBijection)),
                |           (5, .ext (.lambda "onValueChange" 0 1)), (6, .f32 targetValue)]) =
                |        some (.i32 (if expectedSp.changed then 1 else 0), endSt) ∧
                |      endSt.heap.user.onValueChangeCalls = expectedSp.emittedValue.toList) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes labeledSliderGenericHooks 1500
                |        UiMobile.RealJvmBytecode.LabeledSliderKt_LabeledSlider_1_prog
                |        (labeledSliderGenericInitState label v rStart rEnd enabled hasOnFinished colorsTag) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        labeledSliderUi [] [.text label [.fillMaxWidth none]] [] v rStart rEnd 0
                |          enabled hasOnFinished lsLam8100Sig lsLam800Sig colorsTag ∧
                |      endSt.heap.updateScopeLambda.isSome = true) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes labeledSliderFloatHooks 800
                |        UiMobile.RealJvmBytecode.LabeledSliderKt_LabeledSlider_prog
                |        (labeledSliderFloatInitState label v rStart rEnd enabled hasOnFinished colorsTag) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        labeledSliderUi [] [.text label [.fillMaxWidth none]] [] v rStart rEnd 0
                |          enabled hasOnFinished lsLam8100Sig lsLam800Sig colorsTag ∧
                |      endSt.heap.updateScopeLambda.isSome = true) := by
                |  have hTicks : UiMobile.RealJvmBytecode.LabeledSliderKt_stepsToTickFractions_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_stepsToTickFractions_prog := rfl
                |  have hSp : UiMobile.RealJvmBytecode.LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog := rfl
                |  have hGen : UiMobile.RealJvmBytecode.LabeledSliderKt_LabeledSlider_1_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_LabeledSlider_1_prog := rfl
                |  have hFlt : UiMobile.RealJvmBytecode.LabeledSliderKt_LabeledSlider_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSliderKt_LabeledSlider_prog := rfl
                |  rw [hTicks, hSp, hGen, hFlt]
                |  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    stepsToTickFractions_equiv steps hBound,
                |    labeledSlider_setProgress_continuous_equiv rStart rEnd sliderValue targetValue hRange,
                |    labeledSlider_generic_ui_equiv label v rStart rEnd enabled hasOnFinished colorsTag,
                |    labeledSlider_float_ui_equiv label v rStart rEnd enabled hasOnFinished colorsTag⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val singletonsLeanBody = """
            |open UiMobile in
            |theorem real_composableSingletons_labeledSlider_equiv :
            |    RealJvmBytecode.ComposableSingletons_LabeledSliderKt_init_prog =
            |      KotlinJvmBytecode.ComposableSingletons_LabeledSliderKt_init_prog ∧
            |    RealJvmBytecode.ComposableSingletons_LabeledSliderKt_clinit_prog =
            |      KotlinJvmBytecode.ComposableSingletons_LabeledSliderKt_clinit_prog ∧
            |  RealJvmBytecode.ComposableSingletons_LabeledSliderKt_getLambda__425768715_ComposeLife_ui_mobile_prog =
            |  KotlinJvmBytecode.ComposableSingletons_LabeledSliderKt_getLambda__425768715_ComposeLife_ui_mobile_prog ∧
            |  RealJvmBytecode.ComposableSingletons_LabeledSliderKt_getLambda_1992538633_ComposeLife_ui_mobile_prog =
            |  KotlinJvmBytecode.ComposableSingletons_LabeledSliderKt_getLambda_1992538633_ComposeLife_ui_mobile_prog ∧
            |    (∃ stL1,
            |      Jvm.runJvmRes labeledSliderBaseHooks 40
            |        RealJvmBytecode.ComposableSingletons_LabeledSliderKt__get_lambda__425768715__lambda_0_prog
            |        (initComposeState [(0, .ext .composer), (1, .i32 0)] sliderLambdaInitHeap) =
            |        some (.ext .unitObj, stL1) ∧
            |      stL1.heap.rootNodes = []) ∧
            |    (∃ stL2,
            |      Jvm.runJvmRes labeledSliderBaseHooks 40
            |        RealJvmBytecode.ComposableSingletons_LabeledSliderKt__get_lambda_1992538633__lambda_0_prog
            |        (initComposeState [(0, .ext .composer), (1, .i32 0)] sliderLambdaInitHeap) =
            |        some (.ext .unitObj, stL2) ∧
            |      stL2.heap.rootNodes = []) := by
            |  have hl1 :
            |      RealJvmBytecode.ComposableSingletons_LabeledSliderKt__get_lambda__425768715__lambda_0_prog =
            |      KotlinJvmBytecode.ComposableSingletons_LabeledSliderKt__get_lambda__425768715__lambda_0_prog := rfl
            |  have hl2 :
            |      RealJvmBytecode.ComposableSingletons_LabeledSliderKt__get_lambda_1992538633__lambda_0_prog =
            |      KotlinJvmBytecode.ComposableSingletons_LabeledSliderKt__get_lambda_1992538633__lambda_0_prog := rfl
            |  rw [hl1, hl2]
            |  rcases composableSingletons_labeledSlider_equiv with
            |    ⟨_, _, _, _, _, _, stL1, stL2, _, _, _, _, _, hL1, hR1, hL2, hR2⟩
            |  exact ⟨rfl, rfl, rfl, rfl, ⟨stL1, hL1, hR1⟩, ⟨stL2, hL2, hR2⟩⟩
        """.trimMargin()

        private val anchorsImports = listOf(
            "Jvm.Semantics",
            "AnchorsSliderJvmSemantics",
            "KotlinJvmBytecode",
            "models.SliderAndAnchorsModel",
            "proofs.KotlinJvmEquiv.ContinuousDraggableAnchors",
        )
        private val anchorsOpens = listOf(
            "UiMobile.SliderAndAnchorsModel",
            "UiMobile.AnchorsSliderJvmSemantics",
            "UiMobile.KotlinJvmVerification",
        )

        private val sliderImports = listOf(
            "Jvm.Semantics",
            "ComposeJvmSemantics",
            "AnchorsSliderJvmSemantics",
            "KotlinJvmBytecode",
            "models.SliderAndAnchorsModel",
            "proofs.KotlinJvmEquiv.LabeledSliderHelpers",
            "proofs.KotlinJvmEquiv.LabeledSliderUi",
            "proofs.KotlinJvmEquiv.LabeledSliderFloatPrefix",
            "proofs.KotlinJvmEquiv.LabeledSliderFloatUi",
        )
        private val sliderOpens = listOf(
            "ComposeJvm",
            "UiMobile.SliderAndAnchorsModel",
            "UiMobile.AnchorsSliderJvmSemantics",
            "UiMobile.KotlinJvmVerification",
        )

        private val anchorsSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-mobile",
            classResourcePath =
            "com/alexvanyo/composelife/ui/mobile/component/ContinuousDraggableAnchors.class",
            realBytecodeNamespace = "UiMobile.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "ContinuousDraggableAnchors_init_prog",
                "ContinuousDraggableAnchors_clinit_prog",
                "ContinuousDraggableAnchors_getSize_prog",
                "ContinuousDraggableAnchors_minPosition_prog",
                "ContinuousDraggableAnchors_maxPosition_prog",
                "ContinuousDraggableAnchors_component1_prog",
                "ContinuousDraggableAnchors_component2_prog",
                "ContinuousDraggableAnchors_anchorAt_prog",
                "ContinuousDraggableAnchors_positionAt_prog",
                "ContinuousDraggableAnchors_positionOf_prog",
                "ContinuousDraggableAnchors_toString_prog",
                "ContinuousDraggableAnchors_hashCode_prog",
                "ContinuousDraggableAnchors_closestAnchor_prog",
                "ContinuousDraggableAnchors_closestAnchor_1_prog",
                "ContinuousDraggableAnchors_hasPositionFor_prog",
                "ContinuousDraggableAnchors_copy_prog",
                "ContinuousDraggableAnchors_copy_default_prog",
                "ContinuousDraggableAnchors_equals_prog",
                "ContinuousDraggableAnchors_closestAnchor_2_prog",
                "ContinuousDraggableAnchors_closestAnchor_3_prog",
                "ContinuousDraggableAnchors_anchorAt_1_prog",
                "ContinuousDraggableAnchors_positionOf_1_prog",
                "ContinuousDraggableAnchors_hasPositionFor_1_prog",
            ),
            defaultImports = anchorsImports,
            defaultOpens = anchorsOpens,
        )

        private val singletonsSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-mobile",
            classResourcePath =
            "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons\$LabeledSliderKt.class",
            realBytecodeNamespace = "UiMobile.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "ComposableSingletons_LabeledSliderKt_init_prog",
                "ComposableSingletons_LabeledSliderKt_clinit_prog",
                "ComposableSingletons_LabeledSliderKt_getLambda__425768715_ComposeLife_ui_mobile_prog",
                "ComposableSingletons_LabeledSliderKt_getLambda_1992538633_ComposeLife_ui_mobile_prog",
                "ComposableSingletons_LabeledSliderKt__get_lambda__425768715__lambda_0_prog",
                "ComposableSingletons_LabeledSliderKt__get_lambda_1992538633__lambda_0_prog",
            ),
            defaultImports = sliderImports,
            defaultOpens = sliderOpens,
        )

        private val bijectionSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-mobile",
            classResourcePath =
            "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt\$IdentitySliderBijection\$1.class",
            realBytecodeNamespace = "UiMobile.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "LabeledSliderKt_IdentitySliderBijection_1_init_prog",
                "LabeledSliderKt_IdentitySliderBijection_1_valueToSlider_prog",
                "LabeledSliderKt_IdentitySliderBijection_1_sliderToValue_prog",
                "LabeledSliderKt_IdentitySliderBijection_1_valueToSlider_1_prog",
                "LabeledSliderKt_IdentitySliderBijection_1_sliderToValue_1_prog",
            ),
            defaultImports = sliderImports,
            defaultOpens = sliderOpens,
        )

        private val labeledSliderSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-mobile",
            classResourcePath =
            "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt.class",
            realBytecodeNamespace = "UiMobile.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "LabeledSliderKt_getIdentitySliderBijection_prog",
                "LabeledSliderKt_toSlider_prog",
                "LabeledSliderKt_toValue_prog",
                "LabeledSliderKt_toSlider_1_prog",
                "LabeledSliderKt_toValue_1_prog",
                "LabeledSliderKt_stepsToTickFractions_prog",
                "LabeledSliderKt_LabeledSlider_prog",
                "LabeledSliderKt_LabeledSlider_1_prog",
                "LabeledSliderKt_LabeledSlider_lambda_1_prog",
                "LabeledSliderKt_LabeledSlider_lambda_2_prog",
                "LabeledSliderKt_LabeledSlider_lambda_4_prog",
                "LabeledSliderKt_LabeledSlider_lambda_8_0_0_prog",
                "LabeledSliderKt_LabeledSlider_lambda_8_0_0_0_prog",
                "LabeledSliderKt_LabeledSlider_lambda_8_1_0_0_prog",
                "LabeledSliderKt_LabeledSlider_lambda_9_prog",
            ),
            defaultImports = sliderImports,
            defaultOpens = sliderOpens,
        )
    }
}

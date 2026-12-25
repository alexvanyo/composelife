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

package com.alexvanyo.composelife.ui.mobile

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `@Composable PlatformSlider`, `ComposeLifeTheme` idempotence,
 * and `shouldUseDarkTheme` by lifting their live compiled `.class` bytecode into Lean 4.
 */
class SliderAndThemeVerificationTests {
    @Test
    fun platformSlider_ui_bytecode_equiv() {
        sliderSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_platformSlider_equiv",
            leanBody = """
                |theorem real_platformSlider_equiv
                |    (value rangeStart rangeEnd : Float32) (steps : UInt32)
                |    (hSteps : isValidSliderSteps steps = true)
                |    (hRange : isValidSliderRange rangeStart rangeEnd = true)
                |    (colors : SliderColorsModel)
                |    (enabled hasOnFinished : Bool) (changed defMask : UInt32) :
                |    let finArg : SliderThemeVal := if hasOnFinished then .ext (.lambda "onFinished" 0) else .null
                |    (∃ endSt,
                |      Jvm.runJvmRes sliderThemeBaseHooks 400
                |        UiMobile.RealJvmBytecode.PlatformSlider_nonAndroidKt_PlatformSlider_prog
                |        (initComposeState
                |          [(0, .f32 value), (1, .ext (.lambda "onValueChange" 0)),
                |           (2, .ext (.user (.valueRangeObj rangeStart rangeEnd))), (3, .i32 steps), (4, finArg),
                |           (5, .ext .interactionSource), (6, .ext (.user (.sliderColorsObj colors))),
                |           (7, .ext (.modifier [])), (8, .i32 (if enabled then 1 else 0)),
                |           (9, .ext .composer), (10, .i32 0), (11, .i32 0)]) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [.custom "Slider"
                |          [("sliderInitValBits", Nat.repr value.toBits.toNat),
                |           ("steps", Nat.repr steps.toNat),
                |           ("valueRange", formatFloatRange rangeStart rangeEnd),
                |           ("colors", colors.toPropString),
                |           ("interactionSource", "provided"),
                |           ("onValueChange", "onValueChange"),
                |           ("enabled", if enabled then "true" else "false"),
                |           ("hasOnFinished", if hasOnFinished then "true" else "false")] [] []] ∧
                |      endSt.heap.user.sliderValueSet = some value.toBits) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes sliderThemeBaseHooks 30
                |        UiMobile.RealJvmBytecode.PlatformSlider_nonAndroidKt_PlatformSlider_lambda_1_prog
                |        (initComposeState
                |          [(0, .f32 value), (1, .ext (.lambda "onValueChange" 0)),
                |           (2, .ext (.user (.valueRangeObj rangeStart rangeEnd))), (3, .i32 steps), (4, .null),
                |           (5, .ext .interactionSource), (6, .ext (.user (.sliderColorsObj colors))),
                |           (7, .ext (.modifier [])), (8, .i32 (if enabled then 1 else 0)),
                |           (9, .i32 changed), (10, .i32 defMask), (11, .ext .composer)]) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.recomposeCalls = 1) := by
                |  have heq : UiMobile.RealJvmBytecode.PlatformSlider_nonAndroidKt_PlatformSlider_prog =
                |      UiMobile.KotlinJvmBytecode.PlatformSlider_nonAndroidKt_PlatformSlider_prog := rfl
                |  have heq1 : UiMobile.RealJvmBytecode.PlatformSlider_nonAndroidKt_PlatformSlider_lambda_1_prog =
                |      UiMobile.KotlinJvmBytecode.PlatformSlider_nonAndroidKt_PlatformSlider_lambda_1_prog := rfl
                |  rw [heq, heq1]
                |  have ⟨endSt, hr, hn, _, hv⟩ :=
                |    platformSlider_ui_equiv value rangeStart rangeEnd steps hSteps hRange colors enabled hasOnFinished
                |  have ⟨sr, hrr, hcr, _⟩ :=
                |    platformSlider_recompose_equiv value rangeStart rangeEnd steps colors enabled changed defMask
                |  exact ⟨⟨endSt, hr, hn, hv⟩, ⟨sr, hrr, hcr⟩⟩
            """.trimMargin(),
        )
    }

    @Test
    fun theme_idempotence_and_darkTheme_bytecode_equiv() {
        themeSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_theme_equiv",
            leanBody = """
                |theorem real_theme_equiv
                |    (provId : Nat) (st : DarkThemeStateCase) (systemDark alreadyApplied darkTheme : Bool)
                |    (changed : UInt32) :
                |    UiMobile.RealJvmBytecode.ThemeKt_clinit_prog =
                |      UiMobile.KotlinJvmBytecode.ThemeKt_clinit_prog ∧
                |    UiMobile.RealJvmBytecode.ThemeKt_ComposeLifeTheme_lambda_1_prog =
                |      UiMobile.KotlinJvmBytecode.ThemeKt_ComposeLifeTheme_lambda_1_prog ∧
                |    UiMobile.RealJvmBytecode.ThemeKt_getLocalAppliedComposeLifeTheme_annotations_prog =
                |      UiMobile.KotlinJvmBytecode.ThemeKt_getLocalAppliedComposeLifeTheme_annotations_prog ∧
                |    UiMobile.RealJvmBytecode.ThemeKt_LocalAppliedComposeLifeTheme_lambda_0_prog =
                |      UiMobile.KotlinJvmBytecode.ThemeKt_LocalAppliedComposeLifeTheme_lambda_0_prog ∧
                |    Jvm.runJvm sliderThemeBaseHooks 150
                |      UiMobile.RealJvmBytecode.ThemeKt_shouldUseDarkTheme_prog
                |      (initComposeState [(0, .ext (.user (.prefsProvider provId))), (1, .ext .composer), (2, .i32 0)]
                |        { user := { darkState := st, systemDark := systemDark } }) =
                |      some (.i32 (if expectedShouldUseDarkTheme st systemDark then 1 else 0)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (sliderThemeHooks themeExecProviderBody) 250
                |        UiMobile.RealJvmBytecode.ThemeKt_ComposeLifeTheme_1_prog
                |        (initComposeState
                |          [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext (.lambda "userContent" 0 2)),
                |           (2, .ext .composer), (3, .i32 0)]
                |          { lambdas := [(0, ("userContent", []))], nextLambdaId := 1,
                |            user := { themeAlreadyApplied := alreadyApplied } }) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        (if alreadyApplied then
                |          [.text "userContent" []]
                |        else
                |          [.custom "CompositionLocalProvider" [("applied", "true")] []
                |            [.custom "MaterialTheme"
                |              [("colorScheme", if darkTheme then "dark" else "light"),
                |               ("typography", "default")] []
                |              [.text "userContent" []]]])) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes sliderThemeWrapperHooks 150
                |        UiMobile.RealJvmBytecode.ThemeKt_ComposeLifeTheme_prog
                |        (initComposeState
                |          [(0, .ext (.user (.prefsProvider provId))), (1, .ext (.lambda "userContent" 0 2)),
                |           (2, .ext .composer), (3, .i32 0)]
                |          { user := { darkState := st, systemDark := systemDark } }) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [.custom "CompositionLocalProvider" [("applied", "true")] []
                |          [.custom "MaterialTheme"
                |            [("colorScheme", if expectedShouldUseDarkTheme st systemDark then "dark" else "light"),
                |             ("typography", "default")] []
                |            [.text "userContent" []]]]) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes sliderThemeBaseHooks 30
                |        UiMobile.RealJvmBytecode.ThemeKt_ComposeLifeTheme_lambda_0_prog
                |        (initComposeState
                |          [(0, .ext (.user (.prefsProvider provId))), (1, .ext (.lambda "userContent" 0 2)),
                |           (2, .i32 changed), (3, .ext .composer)]) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.recomposeCalls = 1 ∧
                |      endSt.heap.recomposeArgs =
                |        [[.ext (.user (.prefsProvider provId)), .ext (.lambda "userContent" 0 2), .ext .composer,
                |          .i32 (Compose.updateChangedFlags (changed ||| 1))]]) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes sliderThemeBaseHooks 30
                |        UiMobile.RealJvmBytecode.ThemeKt_ComposeLifeTheme_lambda_2_prog
                |        (initComposeState
                |          [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext (.lambda "userContent" 0 2)),
                |           (2, .i32 changed), (3, .ext .composer)]) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.recomposeCalls = 1 ∧
                |      endSt.heap.recomposeArgs =
                |        [[.i32 (if darkTheme then 1 else 0), .ext (.lambda "userContent" 0 2), .ext .composer,
                |          .i32 (Compose.updateChangedFlags (changed ||| 1))]]) := by
                |  have heq0 : UiMobile.RealJvmBytecode.ThemeKt_ComposeLifeTheme_prog =
                |      UiMobile.KotlinJvmBytecode.ThemeKt_ComposeLifeTheme_prog := rfl
                |  have heq1 : UiMobile.RealJvmBytecode.ThemeKt_shouldUseDarkTheme_prog =
                |      UiMobile.KotlinJvmBytecode.ThemeKt_shouldUseDarkTheme_prog := rfl
                |  have heq2 : UiMobile.RealJvmBytecode.ThemeKt_ComposeLifeTheme_1_prog =
                |      UiMobile.KotlinJvmBytecode.ThemeKt_ComposeLifeTheme_1_prog := rfl
                |  have heqL0 : UiMobile.RealJvmBytecode.ThemeKt_ComposeLifeTheme_lambda_0_prog =
                |      UiMobile.KotlinJvmBytecode.ThemeKt_ComposeLifeTheme_lambda_0_prog := rfl
                |  have heqL2 : UiMobile.RealJvmBytecode.ThemeKt_ComposeLifeTheme_lambda_2_prog =
                |      UiMobile.KotlinJvmBytecode.ThemeKt_ComposeLifeTheme_lambda_2_prog := rfl
                |  rw [heq0, heq1, heq2, heqL0, heqL2]
                |  have ⟨endSt, hr, hn, _⟩ := theme_composeLifeTheme_idempotent_equiv alreadyApplied darkTheme
                |  have ⟨hWrap, _, _, _, hLam0, hLam2⟩ :=
                |    theme_wrapper_and_helpers_equiv provId st systemDark darkTheme changed
                |  exact ⟨rfl, rfl, rfl, rfl,
                |    theme_shouldUseDarkTheme_equiv provId st systemDark, ⟨endSt, hr, hn⟩, hWrap, hLam0, hLam2⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val sharedImports = listOf(
            "Jvm.Semantics",
            "ComposeJvmSemantics",
            "KotlinJvmBytecode",
            "proofs.KotlinJvmEquiv.SliderAndThemeUi",
        )
        private val sharedOpens = listOf(
            "ComposeJvm",
            "UiMobile.KotlinJvmVerification",
        )

        private val sliderSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-mobile",
            classResourcePath = "com/alexvanyo/composelife/ui/mobile/component/PlatformSlider_nonAndroidKt.class",
            realBytecodeNamespace = "UiMobile.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "PlatformSlider_nonAndroidKt_PlatformSlider_prog",
                "PlatformSlider_nonAndroidKt_PlatformSlider_lambda_1_prog",
            ),
            defaultImports = sharedImports,
            defaultOpens = sharedOpens,
        )

        private val themeSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-mobile",
            classResourcePath = "com/alexvanyo/composelife/ui/mobile/ThemeKt.class",
            realBytecodeNamespace = "UiMobile.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "ThemeKt_clinit_prog",
                "ThemeKt_ComposeLifeTheme_prog",
                "ThemeKt_ComposeLifeTheme_1_prog",
                "ThemeKt_ComposeLifeTheme_lambda_0_prog",
                "ThemeKt_ComposeLifeTheme_lambda_1_prog",
                "ThemeKt_ComposeLifeTheme_lambda_2_prog",
                "ThemeKt_getLocalAppliedComposeLifeTheme_annotations_prog",
                "ThemeKt_LocalAppliedComposeLifeTheme_lambda_0_prog",
                "ThemeKt_shouldUseDarkTheme_prog",
            ),
            defaultImports = sharedImports,
            defaultOpens = sharedOpens,
        )
    }
}

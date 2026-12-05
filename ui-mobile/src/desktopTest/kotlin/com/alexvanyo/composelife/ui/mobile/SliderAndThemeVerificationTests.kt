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
                |theorem real_platformSlider_equiv (enabled hasOnFinished : Bool) :
                |    let finArg : SliderThemeVal := if hasOnFinished then .ext (.lambda "onFinished" 0) else .null
                |    ∃ endSt,
                |      Jvm.runJvmRes sliderThemeBaseHooks 400
                |        UiMobile.RealJvmBytecode.PlatformSlider_nonAndroidKt_PlatformSlider_prog
                |        (initComposeState
                |          [(0, .f32 (Float32.ofBits 0x3f000000)), (1, .ext (.lambda "onValueChange" 0)),
                |           (2, .ext (.user .valueRangeObj)), (3, .i32 0), (4, finArg),
                |           (5, .ext .interactionSource), (6, .ext (.user .sliderColorsObj)),
                |           (7, .ext (.modifier [])), (8, .i32 (if enabled then 1 else 0)),
                |           (9, .ext .composer), (10, .i32 0), (11, .i32 0)]) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [.custom "Slider"
                |          [("onValueChange", "onValueChange"),
                |           ("enabled", if enabled then "true" else "false"),
                |           ("hasOnFinished", if hasOnFinished then "true" else "false")] [] []] ∧
                |      endSt.heap.user.sliderValueSet = some 0x3f000000 := by
                |  have heq : UiMobile.RealJvmBytecode.PlatformSlider_nonAndroidKt_PlatformSlider_prog =
                |      UiMobile.KotlinJvmBytecode.PlatformSlider_nonAndroidKt_PlatformSlider_prog := rfl
                |  rw [heq]
                |  have ⟨endSt, hr, hn, _, hv⟩ := platformSlider_ui_equiv enabled hasOnFinished
                |  exact ⟨endSt, hr, hn, hv⟩
            """.trimMargin(),
        )
    }

    @Test
    fun theme_idempotence_and_darkTheme_bytecode_equiv() {
        themeSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_theme_equiv",
            leanBody = """
                |theorem real_theme_equiv (st : DarkThemeStateCase) (systemDark alreadyApplied darkTheme : Bool) :
                |    Jvm.runJvm sliderThemeBaseHooks 150
                |      UiMobile.RealJvmBytecode.ThemeKt_shouldUseDarkTheme_prog
                |      (initComposeState [(0, .ext (.user .prefsProvider)), (1, .ext .composer), (2, .i32 0)]
                |        { user := { darkState := st, systemDark := systemDark } }) =
                |      some (.i32 (if expectedShouldUseDarkTheme st systemDark then 1 else 0)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (sliderThemeHooks themeExecProviderBody) 250
                |        UiMobile.RealJvmBytecode.ThemeKt_ComposeLifeTheme_1_prog
                |        (initComposeState
                |          [(0, .i32 (if darkTheme then 1 else 0)), (1, .ext (.lambda "userContent" 0)),
                |           (2, .ext .composer), (3, .i32 0)]
                |          { user := { themeAlreadyApplied := alreadyApplied } }) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        (if alreadyApplied then
                |          [.text "content" []]
                |        else
                |          [.custom "CompositionLocalProvider" [("applied", "true")] []
                |            [.custom "MaterialTheme" [("colorScheme", if darkTheme then "dark" else "light")] []
                |              [.text "content" []]]])) := by
                |  have heq1 : UiMobile.RealJvmBytecode.ThemeKt_shouldUseDarkTheme_prog =
                |      UiMobile.KotlinJvmBytecode.ThemeKt_shouldUseDarkTheme_prog := rfl
                |  have heq2 : UiMobile.RealJvmBytecode.ThemeKt_ComposeLifeTheme_1_prog =
                |      UiMobile.KotlinJvmBytecode.ThemeKt_ComposeLifeTheme_1_prog := rfl
                |  rw [heq1, heq2]
                |  have ⟨endSt, hr, hn, _⟩ := theme_composeLifeTheme_idempotent_equiv alreadyApplied darkTheme
                |  exact ⟨theme_shouldUseDarkTheme_equiv st systemDark, ⟨endSt, hr, hn⟩⟩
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
            requiredProgs = listOf("PlatformSlider_nonAndroidKt_PlatformSlider_prog"),
            defaultImports = sharedImports,
            defaultOpens = sharedOpens,
        )

        private val themeSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-mobile",
            classResourcePath = "com/alexvanyo/composelife/ui/mobile/ThemeKt.class",
            realBytecodeNamespace = "UiMobile.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "ThemeKt_shouldUseDarkTheme_prog",
                "ThemeKt_ComposeLifeTheme_1_prog",
            ),
            defaultImports = sharedImports,
            defaultOpens = sharedOpens,
        )
    }
}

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

package com.alexvanyo.composelife.preferences

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying preference proto codecs and [PreferencesProtoTransform] in `:preferences`
 * by lifting the live compiled `.class` bytecode into Lean 4.
 */
class PreferencesVerificationTests {
    @Test
    fun preferencesCodecs_and_transform_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_preferences_bytecode_equiv",
            leanBody = """
                |theorem real_preferences_bytecode_equiv
                |    (r : RoundRectangleModel) (t : ToolConfigModel) (s : String) :
                |    Jvm.runJvm prefBaseHooks 25 Preferences.RealJvmBytecode.CurrentShapeKt_toProto_prog
                |      (initPrefJvmState [(0, .ext (.rr r))] {}) = some (.ext (.rrProto r)) ∧
                |    Jvm.runJvm prefBaseHooks 25 Preferences.RealJvmBytecode.CurrentShapeKt_toResolved_prog
                |      (initPrefJvmState [(0, .ext (.rrProto r))] {}) = some (.ext (.rr r)) ∧
                |    Jvm.runJvm prefBaseHooks 50 Preferences.RealJvmBytecode.ToolConfigKt_toProto_prog
                |      (initPrefJvmState [(0, .ext (.tool t))] {}) = some (.ext (.toolProto t.toProto)) ∧
                |    Jvm.runJvm prefBaseHooks 35 Preferences.RealJvmBytecode.DateTimePeriodExtensionsKt_toResolved_prog
                |      (initPrefJvmState [(0, .null)] {}) = some (.ext (.period "PT24H")) ∧
                |    Jvm.runJvm prefBaseHooks 30 Preferences.RealJvmBytecode.UUIDExtensionsKt_toResolved_prog
                |      (initPrefJvmState [(0, .ext (.uuidProto (some s)))] {}) = some (.ext (.uuid s)) := by
                |  have h1 : Preferences.RealJvmBytecode.CurrentShapeKt_toProto_prog =
                |      Preferences.KotlinJvmBytecode.CurrentShapeKt_toProto_prog := rfl
                |  have h2 : Preferences.RealJvmBytecode.CurrentShapeKt_toResolved_prog =
                |      Preferences.KotlinJvmBytecode.CurrentShapeKt_toResolved_prog := rfl
                |  have h3 : Preferences.RealJvmBytecode.ToolConfigKt_toProto_prog =
                |      Preferences.KotlinJvmBytecode.ToolConfigKt_toProto_prog := rfl
                |  have h4 : Preferences.RealJvmBytecode.DateTimePeriodExtensionsKt_toResolved_prog =
                |      Preferences.KotlinJvmBytecode.DateTimePeriodExtensionsKt_toResolved_prog := rfl
                |  have h5 : Preferences.RealJvmBytecode.UUIDExtensionsKt_toResolved_prog =
                |      Preferences.KotlinJvmBytecode.UUIDExtensionsKt_toResolved_prog := rfl
                |  rw [h1, h2, h3, h4, h5]
                |  exact ⟨currentShape_toProto_equiv r, currentShape_toResolved_equiv (some r),
                |    toolConfig_toProto_equiv t, dateTimePeriod_toResolved_null_equiv,
                |    uuid_toResolved_some_equiv s⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "preferences",
            classResourcePath = "com/alexvanyo/composelife/preferences/CurrentShapeKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/preferences/ToolConfigKt.class",
                "com/alexvanyo/composelife/preferences/DateTimePeriodExtensionsKt.class",
                "com/alexvanyo/composelife/preferences/UUIDExtensionsKt.class",
                "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesKt.class",
                "com/alexvanyo/composelife/preferences/PreferencesProtoTransform.class",
                "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.class",
            ),
            realBytecodeNamespace = "Preferences.RealJvmBytecode",
            instrType = "Preferences.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "CurrentShapeKt_toProto_prog",
                "CurrentShapeKt_toResolved_prog",
                "ToolConfigKt_toProto_prog",
                "DateTimePeriodExtensionsKt_toResolved_prog",
                "UUIDExtensionsKt_toResolved_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "JvmSemantics",
                "KotlinJvmBytecode",
                "models.PreferencesModel",
                "theorems.PreferencesModelTheorems",
                "proofs.KotlinJvmEquiv.Preferences",
            ),
            defaultOpens = listOf(
                "Preferences.JvmVerification",
                "Preferences.Model",
                "Preferences.KotlinJvmVerification",
            ),
        )
    }
}

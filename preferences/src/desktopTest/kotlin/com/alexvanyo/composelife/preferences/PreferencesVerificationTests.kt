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
import com.alexvanyo.composelife.preferences.proto.AlgorithmProto
import com.alexvanyo.composelife.preferences.proto.CurrentShapeTypeProto
import com.alexvanyo.composelife.preferences.proto.DarkThemeConfigProto
import com.alexvanyo.composelife.preferences.proto.QuickAccessSettingProto
import com.alexvanyo.composelife.preferences.proto.ToolConfigProto
import kotlinx.datetime.DateTimePeriod
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.uuid.Uuid

/**
 * Standard `@Test` suite verifying preference proto codecs, `DefaultComposeLifePreferencesKt`,
 * `LoadedComposeLifePreferencesKt`, and [PreferencesProtoTransform] in `:preferences`
 * by lifting ALL live compiled `.class` bytecode into Lean 4 and asserting identity with
 * `Preferences.KotlinJvmBytecode`.
 */
class PreferencesVerificationTests {
    @Test
    fun whenMappings_and_enumOrdinals_match_lean_model() {
        val whenMappingsClass = Class.forName(
            "com.alexvanyo.composelife.preferences.DefaultComposeLifePreferencesKt\$WhenMappings",
        )
        fun readMapping(name: String): IntArray =
            whenMappingsClass.getDeclaredField(name).apply { isAccessible = true }.get(null) as IntArray

        assertContentEquals(
            intArrayOf(13, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12),
            readMapping("\$EnumSwitchMapping\$0"),
        )
        assertContentEquals(intArrayOf(1, 2, 6, 3, 4, 5), readMapping("\$EnumSwitchMapping\$1"))
        assertContentEquals(intArrayOf(1, 2), readMapping("\$EnumSwitchMapping\$2"))
        assertContentEquals(intArrayOf(1, 2, 4, 3), readMapping("\$EnumSwitchMapping\$3"))
        assertContentEquals(intArrayOf(1, 2, 3, 4, 5, 6), readMapping("\$EnumSwitchMapping\$4"))

        assertEquals(
            listOf(
                QuickAccessSettingProto.SETTINGS_UNKNOWN,
                QuickAccessSettingProto.ALGORITHM_IMPLEMENTATION,
                QuickAccessSettingProto.DARK_THEME_CONFIG,
                QuickAccessSettingProto.CELL_SHAPE_CONFIG,
                QuickAccessSettingProto.DISABLE_AGSL,
                QuickAccessSettingProto.DISABLE_OPENGL,
                QuickAccessSettingProto.DO_NOT_KEEP_PROCESS,
                QuickAccessSettingProto.ENABLE_CLIPBOARD_WATCHING,
                QuickAccessSettingProto.CLIPBOARD_WATCHING_ONBOARDING_COMPLETED,
                QuickAccessSettingProto.SYNCHRONIZE_PATTERN_COLLECTION_ON_METERED_NETWORK,
                QuickAccessSettingProto.PATTERN_COLLECTIONS_SYNCHRONIZATION_PERIOD,
                QuickAccessSettingProto.ENABLE_WINDOW_SHAPE_CLIPPING,
                QuickAccessSettingProto.CELL_STATE_PRUNING_PERIOD,
            ),
            QuickAccessSettingProto.entries,
        )
        assertEquals(
            listOf(
                AlgorithmProto.ALGORITHM_UNKNOWN,
                AlgorithmProto.DEFAULT,
                AlgorithmProto.NAIVE,
                AlgorithmProto.HASHLIFE,
                AlgorithmProto.LEAN_HASHLIFE,
                AlgorithmProto.FLAT_LEAN_HASHLIFE,
            ),
            AlgorithmProto.entries,
        )
        assertEquals(
            listOf(
                CurrentShapeTypeProto.CURRENT_SHAPE_TYPE_UNKNOWN,
                CurrentShapeTypeProto.ROUND_RECTANGLE,
            ),
            CurrentShapeTypeProto.entries,
        )
        assertEquals(
            listOf(
                DarkThemeConfigProto.DARK_THEME_UNKNOWN,
                DarkThemeConfigProto.SYSTEM,
                DarkThemeConfigProto.LIGHT,
                DarkThemeConfigProto.DARK,
            ),
            DarkThemeConfigProto.entries,
        )
        assertEquals(
            listOf(
                ToolConfigProto.TOOL_CONFIG_UNKNOWN,
                ToolConfigProto.PAN,
                ToolConfigProto.DRAW,
                ToolConfigProto.ERASE,
                ToolConfigProto.SELECT,
                ToolConfigProto.NONE,
            ),
            ToolConfigProto.entries,
        )
    }

    @Test
    fun uuidAndDateTimePeriod_parsers_match_real_jvm() {
        val periodCases = listOf(
            "PT0S" to "P0D",
            "PT24H" to "PT24H",
            "P1Y2M3DT4H5M6S" to "P1Y2M3DT4H5M6S",
            "-PT1H30M0.000000005S" to "-PT1H30M0.000000005S",
            "P1W" to "P7D",
            "P12M" to "P1Y",
            "PT60M" to "PT1H",
            "PT60S" to "PT1M",
            "PT0.5S" to "PT0.500000000S",
            "P0D" to "P0D",
            "+PT1H" to "PT1H",
        )
        for ((input, expected) in periodCases) {
            assertEquals(expected, DateTimePeriod.parse(input).toString())
        }
        for (bad in listOf("", "P+++", "P123", "PTT", "P", "PT")) {
            assertFailsWith<IllegalArgumentException> { DateTimePeriod.parse(bad) }
        }
        val expectedUuid = "01234567-89ab-cdef-0123-456789abcdef"
        for (
        input in listOf(
            "01234567-89ab-cdef-0123-456789abcdef",
            "01234567-89AB-CDEF-0123-456789ABCDEF",
            "0123456789abcdef0123456789abcdef",
            "0123456789ABCDEF0123456789ABCDEF",
        )
        ) {
            assertEquals(expectedUuid, Uuid.parse(input).toString())
        }
        for (bad in listOf("", "not-a-uuid")) {
            assertFailsWith<IllegalArgumentException> { Uuid.parse(bad) }
        }
    }

    @Test
    fun preferencesCodecs_and_transform_bytecode_equiv() {
        val equalityGoals = allLiftedProgs.joinToString(" ∧\n    ") { prog ->
            "Preferences.RealJvmBytecode.$prog = Preferences.KotlinJvmBytecode.$prog"
        }
        val equalityProofs = allLiftedProgs.joinToString(", ") { "rfl" }
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_preferences_bytecode_equiv",
            leanBody = """
                |theorem real_preferences_bytecode_equiv
                |    (r : RoundRectangleModel) (t : ToolConfigModel) (s : String)
                |    (hUuid : isCanonicalUuid s = true) (p : PreferencesProtoModel) (a : AlgorithmTypeModel) :
                |    $equalityGoals ∧
                |    Jvm.runJvm prefBaseHooks 25 Preferences.RealJvmBytecode.CurrentShapeKt_toProto_prog
                |      (initPrefJvmState [(0, .ext (.rr r))] {}) = some (.ext (.rrProto r)) ∧
                |    Jvm.runJvm prefBaseHooks 25 Preferences.RealJvmBytecode.CurrentShapeKt_toResolved_prog
                |      (initPrefJvmState [(0, .ext (.rrProto r))] {}) = some (.ext (.rr r)) ∧
                |    Jvm.runJvm prefBaseHooks 50 Preferences.RealJvmBytecode.ToolConfigKt_toProto_prog
                |      (initPrefJvmState [(0, .ext (.tool t))] {}) = some (.ext (.toolProto t.toProto)) ∧
                |    Jvm.runJvm prefBaseHooks 35 Preferences.RealJvmBytecode.DateTimePeriodExtensionsKt_toResolved_prog
                |      (initPrefJvmState [(0, .null)] {}) = some (.ext (.period "PT24H")) ∧
                |    Jvm.runJvm prefBaseHooks 30 Preferences.RealJvmBytecode.UUIDExtensionsKt_toResolved_prog
                |      (initPrefJvmState [(0, .ext (.uuidProto s))] {}) = some (.ext (.uuid s)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes prefBaseHooks 80
                |        Preferences.RealJvmBytecode.PreferencesProtoTransform_setAlgorithmChoice_prog
                |        (initPrefJvmState [(0, .heapRef 0), (1, .ext (.alg a))]
                |          { objects := #[.instance
                |            "com/alexvanyo/composelife/preferences/PreferencesProtoTransform"
                |            [("newPreferencesProto", .ext (.prefsProto p))]] }) =
                |        some (.unit, endSt) ∧
                |      getField? endSt.jvmHeap 0 "newPreferencesProto" =
                |        some (.ext (.prefsProto { p with algorithm := a.toProto }))) := by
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
                |  have h6 : Preferences.RealJvmBytecode.PreferencesProtoTransform_setAlgorithmChoice_prog =
                |      Preferences.KotlinJvmBytecode.PreferencesProtoTransform_setAlgorithmChoice_prog := rfl
                |  rw [h1, h2, h3, h4, h5, h6]
                |  exact ⟨$equalityProofs,
                |    currentShape_toProto_equiv r, currentShape_toResolved_equiv (some r),
                |    toolConfig_toProto_equiv t, dateTimePeriod_toResolved_null_equiv,
                |    uuid_toResolved_some_equiv s hUuid, transform_setAlgorithmChoice_equiv p a⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val allLiftedProgs = listOf(
            "CurrentShapeKt_toResolved_prog",
            "CurrentShapeKt_toProto_prog",
            "DateTimePeriodExtensionsKt_toResolved_prog",
            "DateTimePeriodExtensionsKt_toProto_prog",
            "DefaultComposeLifePreferencesKt_toLoadedComposeLifePreferences_prog",
            "DefaultComposeLifePreferencesKt_getRoundRectangleSessionValue_prog",
            "DefaultComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog",
            "DefaultComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog",
            "DefaultComposeLifePreferencesKt_access_toLoadedComposeLifePreferences_prog",
            "DefaultComposeLifePreferencesKt_access_getRoundRectangleSessionValue_prog",
            "DefaultComposeLifePreferencesKt_access_getPatternCollectionsSynchronizationPeriodSessionValue_prog",
            "DefaultComposeLifePreferencesKt_access_getCellStatePruningPeriodSessionValue_prog",
            "LoadedComposeLifePreferencesKt_getCurrentShape_prog",
            "PreferencesProtoTransform_init_prog",
            "PreferencesProtoTransform_getNewPreferencesProto_prog",
            "PreferencesProtoTransform_setNewPreferencesProto_prog",
            "PreferencesProtoTransform_getPreviousLoadedComposeLifePreferences_prog",
            "PreferencesProtoTransform_setAlgorithmChoice_prog",
            "PreferencesProtoTransform_setCurrentShapeType_prog",
            "PreferencesProtoTransform_setDarkThemeConfig_prog",
            "PreferencesProtoTransform_setRoundRectangleConfig_prog",
            "PreferencesProtoTransform_addQuickAccessSetting_prog",
            "PreferencesProtoTransform_removeQuickAccessSetting_prog",
            "PreferencesProtoTransform_updateQuickAccessSetting_prog",
            "PreferencesProtoTransform_setDisabledAGSL_prog",
            "PreferencesProtoTransform_setDisableOpenGL_prog",
            "PreferencesProtoTransform_setDoNotKeepProcess_prog",
            "PreferencesProtoTransform_setTouchToolConfig_prog",
            "PreferencesProtoTransform_setStylusToolConfig_prog",
            "PreferencesProtoTransform_setMouseToolConfig_prog",
            "PreferencesProtoTransform_setCompletedClipboardWatchingOnboarding_prog",
            "PreferencesProtoTransform_setEnableClipboardWatching_prog",
            "PreferencesProtoTransform_setSynchronizePatternCollectionsOnMeteredNetwork_prog",
            "PreferencesProtoTransform_setPatternCollectionsSynchronizationPeriod_prog",
            "PreferencesProtoTransform_setEnableWindowShapeClipping_prog",
            "PreferencesProtoTransform_setCellStatePruningPeriod_prog",
            "ToolConfigKt_toProto_prog",
            "UUIDExtensionsKt_toResolved_prog",
            "UUIDExtensionsKt_toProto_prog",
        )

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
            requiredProgs = allLiftedProgs,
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

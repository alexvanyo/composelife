/*
 * Copyright 2022 The Android Open Source Project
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

import com.alexvanyo.composelife.buildlogic.FormFactor
import com.alexvanyo.composelife.buildlogic.configureGradleManagedDevices
import com.android.build.api.dsl.KotlinMultiplatformAndroidDeviceTestCompilation
import dev.zacsweers.metro.gradle.DiagnosticSeverity
import org.jetbrains.kotlin.gradle.ExperimentalWasmDsl

plugins {
    alias(libs.plugins.convention.kotlinMultiplatform)
    alias(libs.plugins.convention.androidLibrary)
    alias(libs.plugins.convention.androidLibraryCompose)
    alias(libs.plugins.convention.androidLibraryJacoco)
    alias(libs.plugins.convention.androidLibraryKsp)
    alias(libs.plugins.convention.androidLibraryTesting)
    alias(libs.plugins.convention.detekt)
    alias(libs.plugins.convention.kotlinMultiplatformCompose)
    alias(libs.plugins.convention.lean)
    kotlin("plugin.serialization") version libs.versions.kotlin
    alias(libs.plugins.gradleDependenciesSorter)
    alias(libs.plugins.metro)
}

lean {
    target = "UiSettings:static"
    packageName = "com.alexvanyo.composelife.ui.settings"
    leanDependencies.addAll(
        ":algorithm",
        ":data",
        ":database",
        ":lean-external-deps",
        ":parameterized-string",
        ":preferences",
        ":resource-state",
        ":session-value",
        ":time-util",
        ":ui-cells",
        ":ui-common",
        ":ui-mobile",
    )
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt.class",
        "com/alexvanyo/composelife/ui/settings/ComposableSingletons\$QuickAccessSettingHeaderKt.class",
        "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt.class",
        "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt\$AlgorithmImplementationUi\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt\$AlgorithmImplementationUi\$3\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt.class",
        "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt\$DarkThemeConfigUi\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt\$DarkThemeConfigUi\$3\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt.class",
        "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt\$EnableClipboardWatchingUi\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt\$EnableClipboardWatchingUi\$3\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt.class",
        "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt\$DisableAGSLUi\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt\$DisableAGSLUi\$3\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt.class",
        "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt\$DisableOpenGLUi\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt\$DisableOpenGLUi\$3\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt.class",
        "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt\$DoNotKeepProcessUi\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt\$DoNotKeepProcessUi\$3\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt.class",
        "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt\$EnableWindowShapeClippingUi\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt\$EnableWindowShapeClippingUi\$3\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt.class",
        "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt\$ClipboardWatchingOnboardingCompletedUi\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt\$ClipboardWatchingOnboardingCompletedUi\$3\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/FullscreenSettingsPaneKt.class",
        "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodBijection.class",
        "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodBijection.class",
        "com/alexvanyo/composelife/ui/settings/SettingsCategory.class",
        "com/alexvanyo/composelife/ui/settings/SettingsCategory\$Algorithm.class",
        "com/alexvanyo/composelife/ui/settings/SettingsCategory\$Visual.class",
        "com/alexvanyo/composelife/ui/settings/SettingsCategory\$FeatureFlags.class",
        "com/alexvanyo/composelife/ui/settings/SettingsCategory\$PatternCollections.class",
        "com/alexvanyo/composelife/ui/settings/SettingsCategoryKt.class",
        "com/alexvanyo/composelife/ui/settings/SettingsCategorySealedEnum.class",
        "com/alexvanyo/composelife/ui/settings/SettingsCategory_SealedEnumKt.class",
        "com/alexvanyo/composelife/ui/settings/SettingsCategory_desktopKt.class",
        "com/alexvanyo/composelife/ui/settings/SettingsCategory_jbKt.class",
        "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption.class",
        "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption\$DefaultImpls.class",
        "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption\$RoundRectangle.class",
        "com/alexvanyo/composelife/ui/settings/ShapeDropdownOptionSealedEnum.class",
        "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption_SealedEnumKt.class",
        "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption_desktopKt.class",
        "com/alexvanyo/composelife/ui/settings/ComposableSingletons\$FullscreenSettingsListPaneKt.class",
        "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt.class",
        "com/alexvanyo/composelife/ui/settings/Setting\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/SettingsCategory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt.class",
        // Wave 4C: close DropdownOption & Setting interfaces
        "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption.class",
        "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption\$DefaultImpls.class",
        "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption\$FlatLeanHashLifeAlgorithm.class",
        "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption\$HashLifeAlgorithm.class",
        "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption\$LeanHashLifeAlgorithm.class",
        "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption\$NaiveAlgorithm.class",
        "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOptionSealedEnum.class",
        "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption_SealedEnumKt.class",
        "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi_desktopKt.class",
        "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption.class",
        "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption\$DefaultImpls.class",
        "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption\$Dark.class",
        "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption\$FollowSystem.class",
        "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption\$Light.class",
        "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOptionSealedEnum.class",
        "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption_SealedEnumKt.class",
        "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi_desktopKt.class",
        "com/alexvanyo/composelife/ui/settings/Setting\$AlgorithmImplementation.class",
        "com/alexvanyo/composelife/ui/settings/Setting\$CellShapeConfig.class",
        "com/alexvanyo/composelife/ui/settings/Setting\$CellStatePreview.class",
        "com/alexvanyo/composelife/ui/settings/Setting\$CellStatePruningPeriod.class",
        "com/alexvanyo/composelife/ui/settings/Setting\$ClipboardWatchingOnboardingCompleted.class",
        "com/alexvanyo/composelife/ui/settings/Setting\$DarkThemeConfig.class",
        "com/alexvanyo/composelife/ui/settings/Setting\$DisableAGSL.class",
        "com/alexvanyo/composelife/ui/settings/Setting\$DisableOpenGL.class",
        "com/alexvanyo/composelife/ui/settings/Setting\$DoNotKeepProcess.class",
        "com/alexvanyo/composelife/ui/settings/Setting\$EnableClipboardWatching.class",
        "com/alexvanyo/composelife/ui/settings/Setting\$EnableWindowShapeClipping.class",
        "com/alexvanyo/composelife/ui/settings/Setting\$PatternCollectionSources.class",
        "com/alexvanyo/composelife/ui/settings/Setting\$PatternCollectionsSynchronizationPeriod.class",
        "com/alexvanyo/composelife/ui/settings/Setting\$SynchronizePatternCollectionsOnMeteredNetwork.class",
        "com/alexvanyo/composelife/ui/settings/SettingSealedEnum.class",
        "com/alexvanyo/composelife/ui/settings/Setting_SealedEnumKt.class",
        "com/alexvanyo/composelife/ui/settings/Setting_desktopKt.class",
        // Metro DI factories, @InjectContext wrappers, and __GENERATED__CALLABLES__Kt
        "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi.class",
        "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi.class",
        "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx.class",
        "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi.class",
        "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi.class",
        "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "ClipboardWatchingOnboardingCompletedUi\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "ClipboardWatchingOnboardingCompletedUi\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi.class",
        "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/DisableAGSLUi.class",
        "com/alexvanyo/composelife/ui/settings/DisableAGSLUi\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/DisableAGSLUi\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi.class",
        "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi.class",
        "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi.class",
        "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi.class",
        "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "EnableWindowShapeClippingUi\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane.class",
        "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "FullscreenSettingsDetailPane\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/InlineSettingsPane.class",
        "com/alexvanyo/composelife/ui/settings/InlineSettingsPane\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/InlineSettingsPane\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "PatternCollectionsSynchronizationPeriodUi\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "PatternCollectionsSynchronizationPeriodUi\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi.class",
        "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/SettingUi.class",
        "com/alexvanyo/composelife/ui/settings/SettingUi\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/SettingUi\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "SynchronizePatternCollectionsOnMeteredNetworkUi\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "SynchronizePatternCollectionsOnMeteredNetworkUi\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/__GENERATED__CALLABLES__Kt.class",
        // Wave 9F: all remaining composable UIs, state helpers, ComposableSingletons, and leaf classes
        "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt\$CellShapeConfigUi\$2\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt\$CellShapeConfigUi\$2\$5\$1.class",
        "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt\$CellShapeConfigUi\$2\$9\$1.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "CellShapeConfigUiKt\$CellShapeConfigUi\$lambda\$1\$\$inlined\$EditableSlider\$1.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "CellShapeConfigUiKt\$CellShapeConfigUi\$lambda\$1\$\$inlined\$EditableSlider\$2.class",
        "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "CellShapeConfigUiStateKt\$rememberCellShapeConfigUiState\$1\$setCurrentShapeType\$1.class",
        "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt\$rememberCellShapeConfigUiState\$1.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "CellShapeConfigUiStateKt\$rememberCellShapeConfigUiState\$currentShapeConfigUiState\$1.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "CellShapeConfigUiStateKt\$rememberCellShapeConfigUiState\$roundRectangleSessionValueHolder\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt.class",
        "com/alexvanyo/composelife/ui/settings/CellStatePreviewUiKt.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "CellStatePruningPeriodUiKt\$CellStatePruningPeriodUi\$\$inlined\$EditableSlider\$1.class",
        "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt\$CellStatePruningPeriodUi\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt.class",
        "com/alexvanyo/composelife/ui/settings/ComposableSingletons\$CellStatePruningPeriodUiKt.class",
        "com/alexvanyo/composelife/ui/settings/ComposableSingletons\$FullscreenSettingsDetailPaneKt.class",
        "com/alexvanyo/composelife/ui/settings/ComposableSingletons\$InlineSettingsPaneKt.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "ComposableSingletons\$PatternCollectionsSynchronizationPeriodUiKt.class",
        "com/alexvanyo/composelife/ui/settings/ComposableSingletons\$PatternCollectionsUiKt.class",
        "com/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption\$Companion.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "FullscreenSettingsDetailPaneKt\$FullscreenSettingsDetailPane\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "FullscreenSettingsDetailPaneKt\$PatternCollectionsDetail\$1\$1\$2\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "FullscreenSettingsDetailPaneKt\$PatternCollectionsDetail\$1\$1\$3\$1\$1\$2\$1.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "FullscreenSettingsDetailPaneKt\$StandardSettingsCategoryDetail\$1\$1\$2\$1\$2\$1.class",
        "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt.class",
        "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt\$InlineSettingsPane\$1\$3\$1\$3.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "InlineSettingsPaneKt\$InlineSettingsPane\$1\$3\$1\$invokeSuspend\$\$inlined\$map\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "InlineSettingsPaneKt\$InlineSettingsPane\$1\$3\$1\$invokeSuspend\$\$inlined\$map\$1\$2\$1.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "InlineSettingsPaneKt\$InlineSettingsPane\$1\$3\$1\$invokeSuspend\$\$inlined\$map\$1\$2.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "InlineSettingsPaneKt\$InlineSettingsPane\$1\$3\$1\$invokeSuspend\$\$inlined\$map\$1.class",
        "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt\$InlineSettingsPane\$1\$3\$1.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "InlineSettingsPaneKt\$InlineSettingsPane\$lambda\$0\$\$inlined\$sortedBy\$1.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "InlineSettingsPaneKt\$InlineSettingsPane\$lambda\$0\$4\$0\$\$inlined\$onDispose\$1.class",
        "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "PatternCollectionsSynchronizationPeriodUiKt" +
            "\$PatternCollectionsSynchronizationPeriodUi\$\$inlined\$EditableSlider\$1.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "PatternCollectionsSynchronizationPeriodUiKt\$PatternCollectionsSynchronizationPeriodUi\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt.class",
        "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt\$AddPatternCollection\$1\$add\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt\$PatternCollectionsUi\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt\$PatternCollectionsUi\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt\$PatternCollectionsUi\$2\$1\$invoke\$1.class",
        "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt\$PatternCollectionsUi\$2\$1.class",
        "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt\$PatternCollectionsUi\$3\$1.class",
        "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt\$PatternCollectionsUi\$5\$2\$1\$3\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt\$PatternCollectionsUi\$5\$3\$1\$3.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "PatternCollectionsUiKt\$PatternCollectionsUi\$5\$3\$1\$invokeSuspend\$\$inlined\$map\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "PatternCollectionsUiKt\$PatternCollectionsUi\$5\$3\$1\$invokeSuspend\$\$inlined\$map\$1\$2\$1.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "PatternCollectionsUiKt\$PatternCollectionsUi\$5\$3\$1\$invokeSuspend\$\$inlined\$map\$1\$2.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "PatternCollectionsUiKt\$PatternCollectionsUi\$5\$3\$1\$invokeSuspend\$\$inlined\$map\$1.class",
        "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt\$PatternCollectionsUi\$5\$3\$1.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "PatternCollectionsUiKt\$PatternCollectionsUi\$lambda\$4\$5\$0\$\$inlined\$onDispose\$1.class",
        "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt.class",
        "com/alexvanyo/composelife/ui/settings/Setting.class",
        "com/alexvanyo/composelife/ui/settings/SettingUiKt\$SettingUi\$1\$1\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/SettingUiKt.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "SynchronizePatternCollectionsOnMeteredNetworkUiKt" +
            "\$SynchronizePatternCollectionsOnMeteredNetworkUi\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/" +
            "SynchronizePatternCollectionsOnMeteredNetworkUiKt" +
            "\$SynchronizePatternCollectionsOnMeteredNetworkUi\$3\$1\$1.class",
        "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt.class",
        "com/alexvanyo/composelife/ui/settings/resources/Strings.class",
    )
}

metro {
    @OptIn(dev.zacsweers.metro.gradle.DelicateMetroGradleApi::class, dev.zacsweers.metro.gradle.RequiresIdeSupport::class)
    enableTopLevelFunctionInjection = true
    unusedGraphInputsSeverity = DiagnosticSeverity.NONE
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.ui.settings"
        minSdk = 24
        compilations.withType(KotlinMultiplatformAndroidDeviceTestCompilation::class.java) {
            instrumentationRunner = "com.alexvanyo.composelife.test.InjectTestRunner"
        }
        configureGradleManagedDevices(setOf(FormFactor.Mobile), this)
        androidResources { enable = true }
    }
    jvm("desktop")
    @OptIn(ExperimentalWasmDsl::class)
    wasmJs {
        browser {
            testTask {
                useKarma {
                    useChromiumHeadless()
                }
            }
        }
    }

    sourceSets {
        val commonMain = getByName("commonMain") {
            dependencies {
                api(projects.algorithm)
                api(projects.dispatchers)
                api(projects.uiCells)

                implementation(projects.clock)
                implementation(projects.data)
                implementation(projects.diCompiler.pluginAnnotations)
                implementation(projects.injectScopes)
                implementation(projects.logging)
                implementation(projects.navigation)
                implementation(projects.parameterizedString)
                implementation(projects.patterns)
                implementation(projects.resourceState)
                implementation(projects.sealedEnum.runtime)
                implementation(projects.serialization)
                implementation(projects.sessionValue)
                implementation(projects.timeUtil)
                implementation(projects.uiCommon)
                implementation(projects.uiMobile)
                implementation(projects.uiToolingPreview)
                implementation(projects.work)
                implementation(libs.kotlinx.collections.immutable)
                implementation(libs.kotlinx.coroutines.core)
                implementation(libs.kotlinx.datetime)
                implementation(libs.kotlinx.serialization.json)
            }
        }
        val jbMain = create("jbMain") {
            dependsOn(commonMain)
            dependencies {
                api(libs.jetbrains.compose.material3.adaptive)

                implementation(libs.androidx.compose.runtime)
                implementation(libs.androidx.lifecycle.runtime.compose)
                implementation(libs.jetbrains.compose.material3)
                implementation(libs.jetbrains.compose.materialIconsExtended)
                implementation(libs.jetbrains.compose.ui)
                implementation(libs.jetbrains.compose.uiGeometry)
                implementation(libs.jetbrains.compose.uiUtil)
            }
        }
        val nonAndroidMain = create("nonAndroidMain") {
            dependsOn(jbMain)
        }
        val desktopMain = getByName("desktopMain") {
            dependsOn(nonAndroidMain)
            configurations["kspDesktop"].dependencies.addAll(
                listOf(
                    projects.sealedEnum.ksp,
                )
            )
            dependencies {
                implementation(compose.desktop.currentOs)
            }
        }
        val androidMain = getByName("androidMain") {
            dependsOn(jbMain)
            configurations["kspAndroid"].dependencies.addAll(
                listOf(
                    projects.sealedEnum.ksp,
                )
            )
            dependencies {
                implementation(libs.androidx.activityCompose)
                implementation(libs.androidx.compose.animation)
                implementation(libs.androidx.compose.material3)
                implementation(libs.androidx.compose.materialIconsExtended)
                implementation(libs.androidx.compose.ui)
                implementation(libs.androidx.compose.uiTooling)
                implementation(libs.androidx.compose.uiUtil)
                implementation(libs.androidx.core)
                implementation(libs.androidx.lifecycle.runtime)
                implementation(libs.androidx.navigationEvent)
                implementation(libs.androidx.poolingContainer)
                implementation(libs.androidx.window)
                implementation(libs.kotlinx.coroutines.android)
            }
        }
        val wasmJsMain = getByName("wasmJsMain") {
            dependsOn(nonAndroidMain)
            configurations["kspWasmJs"].dependencies.addAll(
                listOf(
                    projects.sealedEnum.ksp,
                )
            )
        }
        val commonTest = getByName("commonTest") {
            dependencies {
                implementation(projects.dispatchersTestFixtures)
                implementation(projects.filesystemTestFixtures)
                implementation(projects.injectTest)
                implementation(projects.kmpAndroidRunner)
                implementation(projects.kmpStateRestorationTester)
                implementation(projects.networkTestFixtures)
                implementation(projects.patterns)
                implementation(projects.preferencesTestFixtures)
                implementation(projects.screenshotTest)
                implementation(projects.testActivity)
                implementation(projects.tracingTestFixtures)
                implementation(projects.uiCommonTestFixtures)
                implementation(projects.workTestFixtures)
                implementation(libs.kotlinx.coroutines.test)
                implementation(libs.turbine)
            }
        }
        val jbTest = create("jbTest") {
            dependsOn(commonTest)
            dependencies {
                implementation(libs.jetbrains.compose.uiTest)
            }
        }
        val jvmTest = create("jvmTest") {
            dependsOn(jbTest)
            dependencies {
                implementation(libs.testParameterInjector.junit4)
            }
        }
        val desktopTest = getByName("desktopTest") {
            dependsOn(jvmTest)
            dependencies {
                implementation(projects.leanTestFixtures)
                implementation(libs.kotlinx.coroutines.swing)
            }
        }
        val androidSharedTest = getByName("androidSharedTest") {
            dependsOn(jvmTest)
            dependencies {
                implementation(libs.androidx.compose.uiTest)
                implementation(libs.androidx.test.core)
                implementation(libs.androidx.test.espresso)
                implementation(libs.androidx.test.junit)
            }
        }
        val wasmJsTest = getByName("wasmJsTest") {
            dependsOn(jbTest)
        }
    }
}

dependencies {
    kotlinCompilerPluginClasspath(projects.diCompiler.compilerPlugin)
}

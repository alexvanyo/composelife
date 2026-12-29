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
    target = "UiApp:static"
    packageName = "com.alexvanyo.composelife.ui.app.info"
    leanDependencies.addAll(
        ":geometry",
        ":session-value",
        ":resource-state",
        ":database",
        ":updatable",
        ":data",
        ":lean-external-deps",
        ":navigation",
        ":parameterized-string",
        ":preferences",
        ":algorithm",
        ":patterns",
        ":ui-common",
        ":ui-mobile",
        ":ui-cells",
        ":ui-settings",
    )
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.class",
        "com/alexvanyo/composelife/ui/app/info/ComposableSingletons\$CellUniverseInfoItemKt.class",
        "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt.class",
        "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt\$ActionCardNavigationBar\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt\$ActionCardNavigationBar\$1\$3\$1.class",
        "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt\$ActionCardNavigationBar\$1\$5\$1.class",
        "com/alexvanyo/composelife/ui/app/action/ComposableSingletons\$ActionCardNavigationBarKt.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation\$CellUniverse.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation\$CellUniverse\$Surrogate.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation\$DeserializationInfo.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation\$DeserializationInfo\$Surrogate.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation\$DeserializationInfo\$Surrogate\$\$serializer.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation\$DeserializationInfo\$Surrogate\$Companion.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation\$FullscreenSettingsDetail.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation\$FullscreenSettingsDetail\$Surrogate.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation\$FullscreenSettingsDetail\$Surrogate\$\$serializer.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation\$FullscreenSettingsDetail\$Surrogate\$Companion.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation\$FullscreenSettingsList.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation\$FullscreenSettingsList\$Surrogate.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation\$FullscreenSettingsList\$Surrogate\$\$serializer.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation\$FullscreenSettingsList\$Surrogate\$Companion.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationSurrogate.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes\$BottomInsets.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes\$CellUniverseActionCard.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes\$CellUniverseInfoCard.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes\$Companion.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes\$TopInsets.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypesSealedEnum.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes_SealedEnumKt.class",
        "com/alexvanyo/composelife/ui/app/action/ActionControlRowState.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes\$ActionControlRow.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes\$Companion.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes\$NavContainer.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypesSealedEnum.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes_SealedEnumKt.class",
        "com/alexvanyo/composelife/ui/app/action/GenerationsPerStepSliderBijection.class",
        "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation.class",
        "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation\$Edit.class",
        "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation\$Edit\$Surrogate.class",
        "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation\$Settings.class",
        "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation\$Settings\$Surrogate.class",
        "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation\$Speed.class",
        "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigation\$Speed\$Surrogate.class",
        "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigationSurrogate.class",
        "com/alexvanyo/composelife/ui/app/action/InlineSpeedPaneKt\$GenerationsPerStepControl\$\$inlined\$EditableSlider\$1.class",
        "com/alexvanyo/composelife/ui/app/action/TargetStepsPerSecondSliderBijection.class",
        "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption.class",
        "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption\$Companion.class",
        "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption\$DefaultImpls.class",
        "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption\$Draw.class",
        "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption\$Erase.class",
        "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption\$None.class",
        "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption\$Pan.class",
        "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption\$Select.class",
        "com/alexvanyo/composelife/ui/app/action/ToolDropdownOptionSealedEnum.class",
        "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption_SealedEnumKt.class",
        "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent.class",
        "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardState.class",
        "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardStateKt.class",
        "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardStateKt\$rememberCellUniverseInfoCardState\$1.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppState.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppState\$LoadingPreferences.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppState\$ErrorLoadingPreferences.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppState\$LoadedPreferences.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppNavigationEventInfo.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt\$rememberComposeLifeAppState\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt\$rememberComposeLifeAppState\$2\$1.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt\$rememberComposeLifeAppState\$3\$1.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt\$rememberComposeLifeAppState\$backstackMapSerializer\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt\$rememberComposeLifeAppState\$preferencesHolder\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationKt.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation\$CellUniverse.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation\$FullscreenSettingsList.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation\$FullscreenSettingsDetail.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation\$DeserializationInfo.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt\$toComposeLifeUiNavigation\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigationKt\$toComposeLifeUiNavigation\$1\$4.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseKt\$InteractiveCellUniverse\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseKt\$InteractiveCellUniverse\$3\$1.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt\$rememberInteractiveCellUniverseStateInternal\$editingState\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/" +
            "InteractiveCellUniverseStateKt\$rememberInteractiveCellUniverseStateInternal" +
            "\$editingState\$1\$1\$onCopy\$1.class",
        "com/alexvanyo/composelife/ui/app/" +
            "InteractiveCellUniverseStateKt\$rememberInteractiveCellUniverseStateInternal" +
            "\$editingState\$1\$1\$onPaste\$1.class",
        "com/alexvanyo/composelife/ui/app/component/__GENERATED__CALLABLES__Kt.class",
        "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator.class",
        "com/alexvanyo/composelife/ui/app/ClipboardCellStateParser_nonAndroidKt.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt\$rememberInteractiveCellUniverseStateInternal\$actionCardState\$4\$1.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt\$rememberInteractiveCellUniverseStateInternal\$infoCardState\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt\$rememberInteractiveCellUniverseStateInternal\$3\$1.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt\$rememberInteractiveCellUniverseStateInternal\$3\$1\$cellWindowInteractionState\$2\$1.class",
        "com/alexvanyo/composelife/ui/app/InfoCardNavigationEventInfo.class",
        "com/alexvanyo/composelife/ui/app/ActionCardNavigationEventInfo.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt\$rememberCellUniverseActionCardState\$3\$1.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt\$rememberCellUniverseActionCardState\$3\$1\$actionControlRowState\$1.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt\$rememberCellUniverseActionCardState\$inlineNavigationState\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt\$rememberCellUniverseActionCardState\$inlineBackstackMap\$1.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt\$rememberCellUniverseActionCardState\$contentScrollStateMap\$1.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardNavigationEventInfo.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt\$CellUniverseActionCard\$4\$1\$1\$sceneState\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt\$CellUniverseActionCard\$4\$1\$1\$navEntries\$1\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt\$ComposeLifeAppUiWithLoadedPreferences\$1\$1\$navEntries\$1\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt\$ComposeLifeAppUiWithLoadedPreferences\$1\$1\$navEntries\$1\$1\$2\$1.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt\$ComposeLifeAppUiWithLoadedPreferences\$1\$1\$navEntries\$1\$1\$3\$1.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt\$ComposeLifeAppUiWithLoadedPreferences\$1\$1\$navEntries\$1\$2\$1.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt\$ComposeLifeAppUiWithLoadedPreferences\$1\$1\$navEntries\$1\$3\$1.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt\$ComposeLifeAppUiWithLoadedPreferences\$1\$1\$navEntries\$1\$4\$1.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt\$ComposeLifeAppUiWithLoadedPreferences\$1\$1\$navEntries\$1\$5\$1.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt\$ComposeLifeAppUiWithLoadedPreferences\$1\$1\$sceneState\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt\$ComposeLifeAppUiWithLoadedPreferences\$1\$1\$2\$1.class",
        "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraphArguments.class",
        "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings.class",
        "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings\$Companion.class",
        "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings\$Companion\$ProvidesLoadedComposeLifePreferencesHolderMetroFactory.class",
        "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings\$Companion\$ProvidesLoadedComposeLifePreferencesHolderMetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraph.class",
        "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraph\$Factory.class",
        "com/alexvanyo/composelife/ui/app/CellUniversePaneState.class",
        "com/alexvanyo/composelife/ui/app/CellUniversePaneState\$LoadingCellState.class",
        "com/alexvanyo/composelife/ui/app/CellUniversePaneState\$LoadedCellState.class",
        "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt\$rememberCellUniversePaneState\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt\$rememberCellUniversePaneState\$2\$1.class",
        "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt\$rememberCellUniversePaneState\$3\$1.class",
        "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt\$rememberCellUniversePaneState\$3\$1\$3.class",
        "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt\$rememberCellUniversePaneState\$4\$1.class",
        "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt.class",
        "com/alexvanyo/composelife/ui/app/CellUniversePaneKt.class",
        "com/alexvanyo/composelife/ui/app/CellUniversePane.class",
        "com/alexvanyo/composelife/ui/app/CellUniversePane\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/app/CellUniversePane\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppUi.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppUi\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppUi\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppUiWithLoadedPreferences.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppUiWithLoadedPreferences\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppUiWithLoadedPreferences\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt.class",
        "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt.class",
        // Wave 4B: remaining low-fanout concrete ui-app helpers
        "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationSurrogate\$Companion.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardStateKt.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "CellUniverseActionCardStateKt\$rememberCellUniverseActionCardState\$3\$1" +
            "\$actionControlRowState\$1\$onStep\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "CellUniverseActionCardStateKt\$rememberCellUniverseActionCardState" +
            "\$lambda\$7\$0\$\$inlined\$onDispose\$1.class",
        "com/alexvanyo/composelife/ui/app/action/ComposableSingletons\$InlineEditPaneKt.class",
        "com/alexvanyo/composelife/ui/app/action/InlineActionCardNavigationSurrogate\$Companion.class",
        "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent.class",
        "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemState.class",
        // Wave 4C: close SealedEnumMeasurePolicy + CellUniverseInfoItemState$Companion
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt.class",
        "com/alexvanyo/composelife/ui/app/" +
            "InteractiveCellUniverseOverlayKt\$InteractiveCellUniverseOverlay\$\$inlined\$Layout\$1.class",
        "com/alexvanyo/composelife/ui/app/" +
            "InteractiveCellUniverseOverlayKt\$InteractiveCellUniverseOverlay\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/" +
            "InteractiveCellUniverseOverlayKt\$InteractiveCellUniverseOverlay\$1\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/" +
            "InteractiveCellUniverseOverlayKt\$InteractiveCellUniverseOverlay\$1\$1\$1\$2.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay_desktopKt.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt\$CellUniverseActionCard\$4\$1\$2\$1.class",
        "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemState\$Companion.class",
        // Wave 5: CellUniversePaneStateKt transform Flow coroutine closure
        "com/alexvanyo/composelife/ui/app/" +
            "CellUniversePaneStateKt\$rememberCellUniversePaneState\$3\$1\$invokeSuspend\$\$inlined\$transform\$1.class",
        "com/alexvanyo/composelife/ui/app/" +
            "CellUniversePaneStateKt\$rememberCellUniversePaneState\$3\$1\$invokeSuspend" +
            "\$\$inlined\$transform\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/" +
            "CellUniversePaneStateKt\$rememberCellUniversePaneState\$3\$1\$invokeSuspend" +
            "\$\$inlined\$transform\$1\$1\$1.class",
        // Wave 6: DeserializationInfoPane + CellUniverseInfoCard closures
        "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.class",
        "com/alexvanyo/composelife/ui/app/" +
            "DeserializationInfoPaneKt\$deserializationSection\$\$inlined\$items\$default\$1.class",
        "com/alexvanyo/composelife/ui/app/" +
            "DeserializationInfoPaneKt\$deserializationSection\$\$inlined\$items\$default\$2.class",
        "com/alexvanyo/composelife/ui/app/" +
            "DeserializationInfoPaneKt\$deserializationSection\$\$inlined\$items\$default\$3.class",
        "com/alexvanyo/composelife/ui/app/" +
            "DeserializationInfoPaneKt\$deserializationSection\$\$inlined\$items\$default\$4.class",
        "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt.class",
        "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt\$CellUniverseInfoCard\$6\$1\$1\$2\$1.class",
        "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemStateKt.class",
        // Wave 9C: InteractiveCellUniverseStateKt, ClipboardCellStateParser_nonAndroidKt$parseCellState$1,
        // and GameOfLifeProgressIndicatorKt (+ coroutine closures)
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt.class",
        "com/alexvanyo/composelife/ui/app/ClipboardCellStateParser_nonAndroidKt\$parseCellState\$1.class",
        "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicatorKt.class",
        "com/alexvanyo/composelife/ui/app/component/" +
            "GameOfLifeProgressIndicatorKt\$GameOfLifeProgressIndicator\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/component/" +
            "GameOfLifeProgressIndicatorKt\$GameOfLifeProgressIndicatorForegroundEffect\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/component/" +
            "GameOfLifeProgressIndicatorKt\$GameOfLifeProgressIndicatorForegroundEffect\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/component/" +
            "GameOfLifeProgressIndicatorKt\$GameOfLifeProgressIndicatorForegroundEffect\$1\$1\$1\$1.class",
        // Wave 9E: remaining MetroFactory (+ Companion + wrapper) classes and __GENERATED__CALLABLES__Kt
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview.class",
        "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/app/action/InlineEditPane.class",
        "com/alexvanyo/composelife/ui/app/action/InlineEditPane\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/app/action/InlineEditPane\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/app/__GENERATED__CALLABLES__Kt.class",
        "com/alexvanyo/composelife/ui/app/action/__GENERATED__CALLABLES__Kt.class",
        // Wave 9F: final 4 composable files + full transitive ui-app closure (45 classes)
        "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseKt.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "CellUniverseActionCardKt\$CellUniverseActionCard\$lambda\$3\$0\$\$inlined\$Layout\$1.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard_desktopKt.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState.class",
        "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState\$DefaultImpls.class",
        "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreviewKt.class",
        "com/alexvanyo/composelife/ui/app/action/ComposableSingletons\$ClipboardCellStatePreviewKt.class",
        "com/alexvanyo/composelife/ui/app/resources/Strings.class",
        "com/alexvanyo/composelife/ui/app/action/InlineEditPaneKt.class",
        "com/alexvanyo/composelife/ui/app/action/InlineEditPane_desktopKt.class",
        "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState\$ClipboardWatchingDisabled.class",
        "com/alexvanyo/composelife/ui/app/action/InlineSpeedPaneKt.class",
        "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "ActionControlRowKt\$ActionControlRow\$1\$1\$1\$2\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "ActionControlRowKt\$ActionControlRow\$1\$1\$1\$3\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "ActionControlRowKt\$ActionControlRow\$1\$1\$1\$4\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "ActionControlRowKt\$ActionControlRow\$1\$1\$1\$5\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "ActionControlRowKt\$ActionControlRow\$1\$1\$1\$6\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "ActionControlRowKt\$ActionControlRow\$1\$1\$1\$7\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "ActionControlRowKt\$ActionControlRow\$1\$1\$1\$8\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/ComposableSingletons\$ActionControlRowKt.class",
        "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "ClipboardWatchingSectionKt\$ClipboardPreviewHistory\$1\$3\$2\$1\$1\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "ClipboardWatchingSectionKt\$ClipboardPreviewHistory\$1\$3\$2\$1\$1\$1\$2\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "ClipboardWatchingSectionKt\$ClipboardPreviewHistory\$1\$3\$2\$1\$1\$1\$3\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "ClipboardWatchingSectionKt\$ClipboardWatchingOnboarding\$1\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "ClipboardWatchingSectionKt\$ClipboardWatchingOnboarding\$1\$1\$2\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "ClipboardWatchingSectionKt\$PinnedClipboardPreviews\$1\$3\$1\$1\$1\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "ClipboardWatchingSectionKt\$PinnedClipboardPreviews\$1\$3\$1\$1\$1\$1\$2\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "ClipboardWatchingSectionKt\$PinnedClipboardPreviews\$1\$3\$1\$1\$1\$1\$3\$1.class",
        "com/alexvanyo/composelife/ui/app/action/ComposableSingletons\$ClipboardWatchingSectionKt.class",
        "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "InlineEditPaneCtxKt\$rememberClipboardWatchingEnabledState\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "InlineEditPaneCtxKt\$rememberClipboardWatchingEnabledState\$2\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "InlineEditPaneCtxKt\$rememberClipboardWatchingEnabledState\$2\$1\$clipboardPreviewStates\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "InlineEditPaneCtxKt\$rememberClipboardWatchingEnabledState\$2\$1\$clipboardPreviewStates\$2\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "InlineEditPaneCtxKt\$rememberClipboardWatchingEnabledState\$2\$1" +
            "\$pinnedClipboardPreviewStates\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "InlineEditPaneCtxKt\$rememberClipboardWatchingOnboardingState\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "InlineEditPaneCtxKt\$rememberClipboardWatchingOnboardingState\$1\$1" +
            "\$onAllowClipboardWatching\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "InlineEditPaneCtxKt\$rememberClipboardWatchingOnboardingState\$1\$1" +
            "\$onDisallowClipboardWatching\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "InlineEditPaneCtxKt\$rememberInlineEditPaneState\$1\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "InlineEditPaneCtxKt\$rememberInlineEditPaneState\$1\$1\$setMouseToolConfig\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "InlineEditPaneCtxKt\$rememberInlineEditPaneState\$1\$1\$setStylusToolConfig\$1.class",
        "com/alexvanyo/composelife/ui/app/action/" +
            "InlineEditPaneCtxKt\$rememberInlineEditPaneState\$1\$1\$setTouchToolConfig\$1.class",
    )
}

metro {
    @OptIn(dev.zacsweers.metro.gradle.DelicateMetroGradleApi::class, dev.zacsweers.metro.gradle.RequiresIdeSupport::class)
    enableTopLevelFunctionInjection = true
    unusedGraphInputsSeverity = DiagnosticSeverity.NONE
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.ui.app"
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
                api(projects.clock)
                api(projects.data)
                api(projects.dispatchers)
                api(projects.random)
                api(projects.uiCells)
                api(projects.uiCommon)
                api(projects.uiSettings)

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
                implementation(projects.uiMobile)
                implementation(projects.uiToolingPreview)
                implementation(projects.work)
                implementation(libs.androidx.compose.runtime)
                implementation(libs.androidx.compose.runtime.retain)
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

                implementation(libs.androidx.lifecycle.runtime)
                implementation(libs.androidx.lifecycle.runtime.compose)
                implementation(libs.androidx.window.core)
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
            configurations["kspDesktop"].dependencies.addAll(listOf(
                projects.sealedEnum.ksp,
            ))
            dependencies {
                implementation(compose.desktop.currentOs)
            }
        }
        val androidMain = getByName("androidMain") {
            dependsOn(jbMain)
            configurations["kspAndroid"].dependencies.addAll(listOf(
                projects.sealedEnum.ksp,
            ))
            dependencies {
                implementation(libs.androidx.activityCompose)
                implementation(libs.androidx.compose.animation)
                implementation(libs.androidx.compose.material3)
                implementation(libs.androidx.compose.materialIconsExtended)
                implementation(libs.androidx.compose.ui)
                implementation(libs.androidx.compose.uiTooling)
                implementation(libs.androidx.compose.uiUtil)
                implementation(libs.androidx.core)
                implementation(libs.androidx.poolingContainer)
                implementation(libs.kotlinx.coroutines.android)
            }
        }
        val wasmJsMain = getByName("wasmJsMain") {
            dependsOn(nonAndroidMain)
            configurations["kspWasmJs"].dependencies.addAll(listOf(
                projects.sealedEnum.ksp,
            ))
        }
        val commonTest = getByName("commonTest") {
            dependencies {
                implementation(projects.dispatchersTestFixtures)
                implementation(projects.filesystemTestFixtures)
                implementation(projects.injectTest)
                implementation(projects.kmpAndroidRunner)
                implementation(projects.kmpStateRestorationTester)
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
        val androidDeviceTest = getByName("androidDeviceTest") {
            dependencies {
                implementation(libs.androidx.test.uiAutomator)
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

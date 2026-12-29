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

metro {
    @OptIn(dev.zacsweers.metro.gradle.DelicateMetroGradleApi::class, dev.zacsweers.metro.gradle.RequiresIdeSupport::class)
    enableTopLevelFunctionInjection = true
    unusedGraphInputsSeverity = DiagnosticSeverity.NONE
}

lean {
    target = "UiCells:static"
    packageName = "com.alexvanyo.composelife.ui.cells"
    leanDependencies.addAll(
        ":geometry",
        ":algorithm",
        ":image-loader",
        ":lean-external-deps",
        ":logging",
        ":parameterized-string",
        ":session-value",
        ":preferences",
        ":ui-common",
        ":ui-mobile",
    )
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d.class",
        "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl.class",
        "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState.class",
        "com/alexvanyo/composelife/ui/cells/CellWindowViewport.class",
        "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig\$Fixed.class",
        "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig\$Navigable.class",
        "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig\$Tracking.class",
        "com/alexvanyo/composelife/ui/cells/SelectionStateKt.class",
        "com/alexvanyo/composelife/ui/cells/CellStateDropState\$DropPreview.class",
        "com/alexvanyo/composelife/ui/cells/InteractableCellKt.class",
        "com/alexvanyo/composelife/ui/cells/SelectingBoxKt.class",
        "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt.class",
        "com/alexvanyo/composelife/ui/cells/SelectionHandleKt.class",
        "com/alexvanyo/composelife/ui/cells/ComposableSingletons\$SelectionHandleKt.class",
        "com/alexvanyo/composelife/ui/cells/CellsCoilModel.class",
        "com/alexvanyo/composelife/ui/cells/CellsKeyer.class",
        "com/alexvanyo/composelife/ui/cells/CellsKeyer\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/cells/CellsKeyer\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/DrawState.class",
        "com/alexvanyo/composelife/ui/cells/DrawState\$Alive.class",
        "com/alexvanyo/composelife/ui/cells/DrawState\$Dead.class",
        "com/alexvanyo/composelife/ui/cells/DrawState\$PendingAlive.class",
        "com/alexvanyo/composelife/ui/cells/DrawState\$PendingDead.class",
        "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolder.class",
        "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl.class",
        "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl\$Serializer.class",
        "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl\$Serializer\$special\$\$inlined\$SurrogatingSerializer\$default\$1.class",
        "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl\$Surrogate.class",
        "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl\$Surrogate\$\$serializer.class",
        "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl\$Surrogate\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType.class",
        "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType\$Canvas.class",
        "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType\$Coil.class",
        "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType\$SKSL.class",
        "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState.class",
        "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState\$confirmValueChange\$1\$1.class",
        "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState\$confirmValueChange\$1\$2.class",
        "com/alexvanyo/composelife/ui/cells/SelectionState.class",
        "com/alexvanyo/composelife/ui/cells/SelectionState\$NoSelection.class",
        "com/alexvanyo/composelife/ui/cells/SelectionState\$SelectingBox.class",
        "com/alexvanyo/composelife/ui/cells/SelectionState\$SelectingBox\$FixedSelectingBox.class",
        "com/alexvanyo/composelife/ui/cells/SelectionState\$SelectingBox\$FixedSelectingBox\$\$serializer.class",
        "com/alexvanyo/composelife/ui/cells/SelectionState\$SelectingBox\$FixedSelectingBox\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/SelectionState\$SelectingBox\$TransientSelectingBox.class",
        "com/alexvanyo/composelife/ui/cells/SelectionState\$SelectingBox\$TransientSelectingBox\$\$serializer.class",
        "com/alexvanyo/composelife/ui/cells/SelectionState\$SelectingBox\$TransientSelectingBox\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/SelectionState\$Selection.class",
        "com/alexvanyo/composelife/ui/cells/SelectionState\$Selection\$\$serializer.class",
        "com/alexvanyo/composelife/ui/cells/SelectionState\$Selection\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/SelectionStateHolder.class",
        "com/alexvanyo/composelife/ui/cells/SelectionStateKt\$SelectionStateHolder\$1.class",
        // Wave 4B: remaining low-fanout concrete ui-cells helpers
        "com/alexvanyo/composelife/ui/cells/CanvasNonInteractableCellsKt.class",
        "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt.class",
        "com/alexvanyo/composelife/ui/cells/DashedDrawingKt.class",
        "com/alexvanyo/composelife/ui/cells/DashedDrawing_nonAndroidKt.class",
        "com/alexvanyo/composelife/ui/cells/HandleState.class",
        "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl\$Surrogate.class",
        "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl\$Surrogate\$\$serializer.class",
        "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl\$Surrogate\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/SKSLNonInteractableCellsKt.class",
        "com/alexvanyo/composelife/ui/cells/SelectionState\$Companion.class",
        // Wave 4C: close CellWindowViewportState interface
        "com/alexvanyo/composelife/ui/cells/CellWindowViewportStateKt.class",
        "com/alexvanyo/composelife/ui/cells/CellWindowViewportStateKt\$CellWindowViewportState\$1.class",
        // Wave 4D: CellWindowKt + tiny CellWindow helpers + SelectionOverlayKt + inner classes
        "com/alexvanyo/composelife/ui/cells/CellWindow.class",
        "com/alexvanyo/composelife/ui/cells/CellWindowInteractionStateKt.class",
        "com/alexvanyo/composelife/ui/cells/CellWindowInteractionStateKt\$CellWindowInteractionState\$1.class",
        "com/alexvanyo/composelife/ui/cells/CellWindowKt.class",
        "com/alexvanyo/composelife/ui/cells/CellWindowUiState\$ImmutableCellWindowUiState\$InteractableState.class",
        "com/alexvanyo/composelife/ui/cells/CellWindowUiState\$ImmutableCellWindowUiState\$ThumbnailState.class",
        "com/alexvanyo/composelife/ui/cells/CellWindowUiState\$MutableState.class",
        "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt.class",
        "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt\$SelectionOverlay\$6\$1\$1.class",
        "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt\$SelectionOverlay\$6\$5\$1.class",
        // Wave 4E: Coil image-loading DI & fetcher + viewport state composables
        "com/alexvanyo/composelife/ui/cells/CellsFetcher.class",
        "com/alexvanyo/composelife/ui/cells/CellsFetcher\$Factory.class",
        "com/alexvanyo/composelife/ui/cells/CellsFetcher\$Factory\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/cells/CellsFetcher\$Factory\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/ImageBitmapExtensions_nonAndroidKt.class",
        "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings.class",
        "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/di/" +
            "CellsImageLoadingBindings\$Companion\$" +
            "ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory.class",
        "com/alexvanyo/composelife/ui/cells/di/" +
            "CellsImageLoadingBindings\$Companion\$" +
            "ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/di/" +
            "CellsImageLoadingBindings\$Companion\$" +
            "ProvidesCellsKeyerIntoKeyersMetroFactory.class",
        "com/alexvanyo/composelife/ui/cells/di/" +
            "CellsImageLoadingBindings\$Companion\$" +
            "ProvidesCellsKeyerIntoKeyersMetroFactory\$Companion.class",
        "metro/hints/" +
            "ComAlexvanyoComposelifeUiCellsDiCellsImageLoadingBindingsDev_zacsweers_metro_AppScopeKt.class",
        "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportState.class",
        "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportState\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateKt.class",
        "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportStateKt.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "TrackingCellWindowViewportStateKt\$rememberTrackingCellWindowViewportState\$2.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "TrackingCellWindowViewportStateKt\$rememberTrackingCellWindowViewportState\$" +
            "lambda\$6\$0\$\$inlined\$onDispose\$1.class",
        // Wave 9E: Metro composable wrappers + factories, __GENERATED__CALLABLES__Kt, drag-and-drop & selecting boxes
        "com/alexvanyo/composelife/ui/cells/CellWindowImpl.class",
        "com/alexvanyo/composelife/ui/cells/CellWindowImpl\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/cells/CellWindowImpl\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow.class",
        "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/InteractableCells.class",
        "com/alexvanyo/composelife/ui/cells/InteractableCells\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/cells/InteractableCells\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/MutableCellWindow.class",
        "com/alexvanyo/composelife/ui/cells/MutableCellWindow\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/cells/MutableCellWindow\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/NonInteractableCells.class",
        "com/alexvanyo/composelife/ui/cells/NonInteractableCells\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/cells/NonInteractableCells\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay.class",
        "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/SelectionOverlay.class",
        "com/alexvanyo/composelife/ui/cells/SelectionOverlay\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/cells/SelectionOverlay\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow.class",
        "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/__GENERATED__CALLABLES__Kt.class",
        "com/alexvanyo/composelife/ui/cells/CellStateDragAndDropKt.class",
        "com/alexvanyo/composelife/ui/cells/CellStateDragAndDropKt\$cellStateDragAndDropTarget\$2\$1.class",
        "com/alexvanyo/composelife/ui/cells/CellStateDropState\$ApplicableDropAvailable.class",
        "com/alexvanyo/composelife/ui/cells/CellStateDropState\$None.class",
        "com/alexvanyo/composelife/ui/cells/CellStateDropStateKt.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "CellStateDropStateKt\$rememberMutableCellStateDropStateHolder\$1\$1.class",
        "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolder.class",
        "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolder\$DefaultImpls.class",
        "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl.class",
        "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "FixedSelectingBoxOverlayKt\$FixedSelectingBoxOverlay\$1\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt.class",
        // Wave 10: DragAndDropSession, desktop DnD, drop-state update coroutines, CellWindowImpl,
        // InteractableCells, NonInteractableCells, SelectionBoxOverlay, Strings, & remaining leaf classes
        "com/alexvanyo/composelife/ui/cells/DragAndDropSession.class",
        "com/alexvanyo/composelife/ui/cells/CellStateDragAndDrop_desktopKt.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "CellStateDragAndDrop_desktopKt\$awaitAndParseCellState\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3\$emit\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3\$1\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3\$1\$1\$" +
            "invokeSuspend\$\$inlined\$filter\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3\$1\$1\$" +
            "invokeSuspend\$\$inlined\$filter\$1\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3\$1\$1\$" +
            "invokeSuspend\$\$inlined\$filter\$1\$2.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3\$1\$1\$" +
            "invokeSuspend\$\$inlined\$filter\$1\$2\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3\$1\$2.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3\$1\$2\$" +
            "invokeSuspend\$\$inlined\$filter\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3\$1\$2\$" +
            "invokeSuspend\$\$inlined\$filter\$1\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3\$1\$2\$" +
            "invokeSuspend\$\$inlined\$filter\$1\$2.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3\$1\$2\$" +
            "invokeSuspend\$\$inlined\$filter\$1\$2\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3\$1\$2\$" +
            "invokeSuspend\$\$inlined\$filter\$2.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3\$1\$2\$" +
            "invokeSuspend\$\$inlined\$filter\$2\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3\$1\$2\$" +
            "invokeSuspend\$\$inlined\$filter\$2\$2.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellStateDropStateHolderImpl\$update\$3\$1\$2\$" +
            "invokeSuspend\$\$inlined\$filter\$2\$2\$1.class",
        "com/alexvanyo/composelife/ui/cells/CellWindowImplKt.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "CellWindowImplKt\$CellWindowImpl\$2\$2\$2\$2\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "CellWindowImplKt\$CellWindowImpl\$2\$navigableModifier\$2\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "CellWindowImplKt\$CellWindowImpl\$2\$navigableModifier\$3\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "CellWindowImplKt\$CellWindowImpl\$2\$navigableModifier\$3\$1\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "CellWindowImplKt\$CellWindowImpl__2aneaI\$lambda\$3\$0\$\$inlined\$onDispose\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "CellWindowImplKt\$CellWindowImpl__2aneaI\$lambda\$7\$1\$0\$\$inlined\$onDispose\$1.class",
        "com/alexvanyo/composelife/ui/cells/InteractableCellsKt.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "InteractableCellsKt\$InteractableCells\$2\$2\$1\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "InteractableCellsKt\$drawingCellInput\$1\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "InteractableCellsKt\$selectingCellInput\$2\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "InteractableCellsKt\$selectingCellInput_s5lunzU\$lambda\$15\$0\$\$inlined\$onDispose\$1.class",
        "com/alexvanyo/composelife/ui/cells/NonInteractableCellsKt.class",
        "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "SelectionBoxOverlayKt\$SelectionBoxOverlay\$1\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "SelectionBoxOverlayKt\$SelectionBoxOverlay\$1\$1\$2.class",
        "com/alexvanyo/composelife/ui/cells/resources/Strings.class",
        "com/alexvanyo/composelife/ui/cells/resources/Strings_nonAndroidKt.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellWindowViewportStateImpl\$Serializer.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellWindowViewportStateImpl\$Serializer\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellWindowViewportStateImpl\$Serializer\$2.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableCellWindowViewportStateImpl\$Serializer\$" +
            "special\$\$inlined\$SurrogatingSerializer\$default\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableSelectionStateHolderImpl\$Serializer\$1.class",
        "com/alexvanyo/composelife/ui/cells/" +
            "MutableSelectionStateHolderImpl\$Serializer\$2.class",
        "com/alexvanyo/composelife/ui/cells/SelectionState\$SelectingBox\$Companion.class",
        "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState\$Companion.class",
    )
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.ui.cells"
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
                api(projects.dispatchers)
                api(projects.imageLoader)

                implementation(projects.diCompiler.pluginAnnotations)
                implementation(projects.injectScopes)
                implementation(projects.logging)
                implementation(projects.openglRenderer)
                implementation(projects.parameterizedString)
                implementation(projects.patterns)
                implementation(projects.resourceState)
                implementation(projects.sealedEnum.runtime)
                implementation(projects.serialization)
                implementation(projects.sessionValue)
                implementation(projects.uiCommon)
                implementation(projects.uiMobile)
                implementation(projects.uiToolingPreview)
                implementation(libs.androidx.annotation)
                implementation(libs.coil.compose.core)
                implementation(libs.kotlinx.collections.immutable)
                implementation(libs.kotlinx.coroutines.core)
                implementation(libs.kotlinx.datetime)
                implementation(libs.kotlinx.serialization.json)
            }
        }
        val jvmMain = create("jvmMain") {
            dependsOn(commonMain)
        }
        val jbMain = create("jbMain") {
            dependsOn(jvmMain)
            dependencies {
                implementation(libs.jetbrains.compose.material3)
                implementation(libs.jetbrains.compose.materialIconsExtended)
                implementation(libs.jetbrains.compose.ui)
                implementation(libs.jetbrains.compose.uiGeometry)
                implementation(libs.jetbrains.compose.uiUtil)
            }
        }
        val skikoMain = create("skikoMain") {
            dependsOn(jbMain)
        }
        val nonAndroidMain = create("nonAndroidMain") {
            dependsOn(jbMain)
        }
        val desktopMain = getByName("desktopMain") {
            dependsOn(skikoMain)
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
                implementation(libs.androidx.poolingContainer)
                implementation(libs.androidx.window)
                implementation(libs.kotlinx.coroutines.android)
            }
        }
        val wasmJsMain = getByName("wasmJsMain") {
            dependsOn(skikoMain)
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
                implementation(projects.patterns)
                implementation(projects.preferencesTestFixtures)
                implementation(projects.screenshotTest)
                implementation(projects.testActivity)
                implementation(projects.tracingTestFixtures)
                implementation(projects.uiCommonTestFixtures)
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
                implementation(libs.kotlin.test)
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

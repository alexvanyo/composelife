/*
 * Copyright 2023 The Android Open Source Project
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
    target = "UiCommon:static"
    packageName = "com.alexvanyo.composelife.ui.util"
    leanDependencies.addAll(":geometry", ":lean-external-deps", ":logging")
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/ui/util/TargetStateKt.class",
        "com/alexvanyo/composelife/ui/util/TargetStateKt\$not\$1.class",
        "com/alexvanyo/composelife/ui/util/TargetState\$Single.class",
        "com/alexvanyo/composelife/ui/util/TargetState\$InProgress.class",
        "com/alexvanyo/composelife/ui/util/EasingPiecewiseKt.class",
        "com/alexvanyo/composelife/ui/util/EasingPiecewiseKt\$Easing\$\$inlined\$sortedBy\$1.class",
        "com/alexvanyo/composelife/ui/util/ColorComponentKt.class",
        "com/alexvanyo/composelife/ui/util/WindowInsetsLerpKt.class",
        "com/alexvanyo/composelife/ui/util/WindowInsetsLerpKt\$lerp\$1.class",
        "com/alexvanyo/composelife/ui/util/PaddingValuesExtensionsKt.class",
        "com/alexvanyo/composelife/ui/util/PaddingValuesExtensionsKt\$plus\$1.class",
        "com/alexvanyo/composelife/ui/util/NonNegativeLong.class",
        "com/alexvanyo/composelife/ui/util/NonNegativeLongKt.class",
        "com/alexvanyo/composelife/ui/util/NonNegativeDouble.class",
        "com/alexvanyo/composelife/ui/util/NonNegativeDoubleKt.class",
        "com/alexvanyo/composelife/ui/util/LayoutDirectionAwareScopeExtensionsKt.class",
        "com/alexvanyo/composelife/ui/util/PlaceableExtensionsKt.class",
        "com/alexvanyo/composelife/ui/util/LayoutCoordinatesExtensionsKt.class",
        "com/alexvanyo/composelife/ui/util/DraggableAnchors2DConfig.class",
        "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D.class",
        "com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt.class",
        "com/alexvanyo/composelife/ui/util/CrossfadeKt.class",
        "com/alexvanyo/composelife/ui/util/EdgeToEdgeDialog_nonAndroidKt.class",
        "com/alexvanyo/composelife/ui/util/TouchSlopDetector.class",
        "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt.class",
        "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt.class",
        "com/alexvanyo/composelife/ui/util/TrimWhitespace.class",
        "com/alexvanyo/composelife/ui/util/TrimWhitespaceKt.class",
        "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt.class",
        "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt\$ParentClip\$1.class",
        "com/alexvanyo/composelife/ui/util/LayoutDirectionAwareScopeKt.class",
        "com/alexvanyo/composelife/ui/util/LayoutDirectionAwareScopeKt\$asLayoutDirectionAwareScope\$1.class",
        "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt.class",
        "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt\$rememberCompletablePredictiveBackStateHolder\$1\$1.class",
        "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState\$Running.class",
        "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo.class",
        "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt.class",
        "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt\$animatedWindowInsetsPadding\$1\$animatedInsets\$1\$1.class",
        "com/alexvanyo/composelife/ui/util/SealedEnumLayoutKt.class",
        "com/alexvanyo/composelife/ui/util/SealedEnumLayoutKt\$Layout\$1\$1.class",
        "com/alexvanyo/composelife/ui/util/AnimatedContentKt\$defaultTargetRenderingComparator\$\$inlined\$compareBy\$1.class",
        "com/alexvanyo/composelife/ui/util/AnimatedContentKt\$AnimatedContent\$ConstraintsCache.class",
        "com/alexvanyo/composelife/ui/util/AnimatedContentKt\$AnimatedContent\$TargetStateLayoutId.class",
        "com/alexvanyo/composelife/ui/util/ComposableSingletons\$AnimatedContentKt.class",
        "com/alexvanyo/composelife/ui/util/" +
            "ComposableSingletons\$AnimatedContentKt\$_get_lambda__1055582925_\$lambda\$0" +
            "\$\$inlined\$animateFloat\$1.class",
        "com/alexvanyo/composelife/ui/util/" +
            "ComposableSingletons\$AnimatedContentKt\$_get_lambda__1055582925_\$lambda\$0" +
            "\$\$inlined\$animateFloat\$2.class",
        "com/alexvanyo/composelife/ui/util/AnimatedContentDefaults.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDrag2DScope.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDrag2DScope\$DefaultImpls.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDragFinishedSignal.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState\$Companion.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState\$anchoredDragScope\$1.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState\$draggableState\$1.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState\$draggableState\$1\$dragScope\$1.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DElement.class",
        "com/alexvanyo/composelife/ui/util/AnimateContentSizeKt.class",
        // Wave 4B: AnchoredDraggable2DState + remaining concrete ui-common helpers
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState\$anchoredDrag\$1.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState\$anchoredDrag\$2.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState\$anchoredDrag\$3.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState\$anchoredDrag\$4.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState\$draggableState\$1\$drag\$2.class",
        "com/alexvanyo/composelife/ui/util/" +
            "AnimatePlacementKt\$animatePlacement\$layoutDirectionAwareScope\$1\$1.class",
        "com/alexvanyo/composelife/ui/util/" +
            "AnimatedWindowInsetsPaddingKt\$animatedWindowInsetsPadding\$1\$animatedInsets\$1\$1" +
            "\$animateTo\$animatable\$1\$1.class",
        "com/alexvanyo/composelife/ui/util/ContentStatus\$Appearing.class",
        "com/alexvanyo/composelife/ui/util/ContentStatus\$Disappearing.class",
        "com/alexvanyo/composelife/ui/util/" +
            "CustomDragGestureDetectorKt\$awaitPointerSlopOrCancellation\$1.class",
        "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt\$detectDragGestures\$5.class",
        "com/alexvanyo/composelife/ui/util/" +
            "CustomTransformGestureDetectorKt\$detectTransformGestures\$4.class",
        "com/alexvanyo/composelife/ui/util/ReportDrawn_nonAndroidKt.class",
        "com/alexvanyo/composelife/ui/util/TargetState\$InProgress\$Companion.class",
        "com/alexvanyo/composelife/ui/util/WindowInsetsExtensionsKt.class",
        // Wave 4C: AnchoredDraggable2DState inner suspend lambdas
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState\$anchoredDrag\$2\$2.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState\$anchoredDrag\$4\$2.class",
        // Wave 5: AnchoredDraggable2DKt coroutine & drag closure
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt\$snapTo\$2.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt\$animateTo\$2.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt\$restartable\$1.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt\$restartable\$2.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt\$restartable\$2\$1.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt\$restartable\$2\$1\$2.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt\$restartable\$2\$1\$emit\$1.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt\$drag\$1.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt\$drag\$2.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt\$detectDragGestures\$2.class",
        // Wave 6: SizeAnimationModifier + AnchoredDraggable2DNode/DragGestureNode/DragEvent closures
        "com/alexvanyo/composelife/ui/util/LayoutModifierNodeWithPassThroughIntrinsics.class",
        "com/alexvanyo/composelife/ui/util/SizeAnimationModifierElement.class",
        "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode.class",
        "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode\$AnimData.class",
        "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode\$animateTo\$1.class",
        "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode\$animateTo\$2\$1.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode\$drag\$2.class",
        "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DNode\$onDragStopped\$1.class",
        "com/alexvanyo/composelife/ui/util/DragEvent.class",
        "com/alexvanyo/composelife/ui/util/DragEvent\$DragCancelled.class",
        "com/alexvanyo/composelife/ui/util/DragEvent\$DragDelta.class",
        "com/alexvanyo/composelife/ui/util/DragEvent\$DragStarted.class",
        "com/alexvanyo/composelife/ui/util/DragEvent\$DragStopped.class",
        "com/alexvanyo/composelife/ui/util/DragGestureNode.class",
        "com/alexvanyo/composelife/ui/util/DragGestureNode\$initializePointerInputNode\$1.class",
        "com/alexvanyo/composelife/ui/util/DragGestureNode\$initializePointerInputNode\$1\$1.class",
        "com/alexvanyo/composelife/ui/util/DragGestureNode\$processDragCancel\$1.class",
        "com/alexvanyo/composelife/ui/util/DragGestureNode\$processDragStart\$1.class",
        "com/alexvanyo/composelife/ui/util/DragGestureNode\$processDragStop\$1.class",
        "com/alexvanyo/composelife/ui/util/DragGestureNode\$startListeningForEvents\$1.class",
        "com/alexvanyo/composelife/ui/util/DragGestureNode\$startListeningForEvents\$1\$1.class",
        // Desktop clipboard interfaces, concrete impls, and Metro DI factories/contributions
        "com/alexvanyo/composelife/ui/util/ClipboardReader.class",
        "com/alexvanyo/composelife/ui/util/ClipboardWriter.class",
        "com/alexvanyo/composelife/ui/util/ClipboardReaderWriter.class",
        "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl.class",
        "com/alexvanyo/composelife/ui/util/DesktopClipboardReader.class",
        "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter.class",
        "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter.class",
        "com/alexvanyo/composelife/ui/util/ClipboardState_nonAndroidKt.class",
        "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/util/" +
            "ClipboardReaderWriterImpl\$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014.class",
        "com/alexvanyo/composelife/ui/util/" +
            "ClipboardReaderWriterImpl\$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014" +
            "\$DefaultImpls.class",
        "com/alexvanyo/composelife/ui/util/DesktopClipboardReader\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/util/DesktopClipboardReader\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/util/" +
            "DesktopClipboardReader\$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014.class",
        "com/alexvanyo/composelife/ui/util/" +
            "DesktopClipboardReader\$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014" +
            "\$DefaultImpls.class",
        "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/util/" +
            "DesktopClipboardWriter\$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014.class",
        "com/alexvanyo/composelife/ui/util/" +
            "DesktopClipboardWriter\$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014" +
            "\$DefaultImpls.class",
        "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/util/" +
            "NonAndroidFakeClipboardReaderWriter\$MetroFactory\$Companion.class",
        "metro/hints/" +
            "ComAlexvanyoComposelifeUiUtilClipboardReaderWriterImpl" +
            "Com_alexvanyo_composelife_scopes_UiScopeKt.class",
        "metro/hints/" +
            "ComAlexvanyoComposelifeUiUtilDesktopClipboardReader" +
            "Com_alexvanyo_composelife_scopes_UiScopeKt.class",
        "metro/hints/" +
            "ComAlexvanyoComposelifeUiUtilDesktopClipboardWriter" +
            "Com_alexvanyo_composelife_scopes_UiScopeKt.class",
        // FullscreenModeManager, desktop impl, Metro DI, and WindowShape
        "com/alexvanyo/composelife/ui/util/FullscreenModeManager.class",
        "com/alexvanyo/composelife/ui/util/FullscreenModeManagerKt.class",
        "com/alexvanyo/composelife/ui/util/FullscreenModeManagerKt\$enterFullscreenMode\$1.class",
        "com/alexvanyo/composelife/ui/util/FullscreenModeManagerKt\$exitFullscreenMode\$1.class",
        "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager.class",
        "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/util/" +
            "DesktopFullscreenModeManager\$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014.class",
        "com/alexvanyo/composelife/ui/util/" +
            "DesktopFullscreenModeManager\$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014" +
            "\$DefaultImpls.class",
        "metro/hints/" +
            "ComAlexvanyoComposelifeUiUtilDesktopFullscreenModeManager" +
            "Com_alexvanyo_composelife_scopes_UiScopeKt.class",
        "com/alexvanyo/composelife/ui/util/WindowShape.class",
        "com/alexvanyo/composelife/ui/util/LocalWindowShape_nonAndroidKt.class",
        "com/alexvanyo/composelife/ui/util/LocalWindowShape_nonAndroidKt\$currentWindowShape\$1\$1.class",
        // TimeZoneHolder, DesktopTimeZoneHolder, and Metro DI
        "com/alexvanyo/composelife/ui/util/TimeZoneHolder.class",
        "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt.class",
        "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt\$currentTimeZone\$1\$1.class",
        "com/alexvanyo/composelife/ui/util/TimeZoneHolderKt\$currentTimeZone\$1\$1\$1.class",
        "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder.class",
        "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder\$update\$1.class",
        "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder\$MetroFactory.class",
        "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/ui/util/" +
            "DesktopTimeZoneHolder\$MetroContributionToDevzacsweersmetroappScopeocf15.class",
        "com/alexvanyo/composelife/ui/util/" +
            "DesktopTimeZoneHolder\$MetroContributionToDevzacsweersmetroappScopeocf15" +
            "\$DefaultImpls.class",
        "metro/hints/" +
            "ComAlexvanyoComposelifeUiUtilDesktopTimeZoneHolder" +
            "Dev_zacsweers_metro_AppScopeKt.class",
        // AnimatedContentKt + inner classes + intrinsics/ghost helpers
        "com/alexvanyo/composelife/ui/util/AnimatedContentKt.class",
        "com/alexvanyo/composelife/ui/util/AnimatedContentState.class",
        "com/alexvanyo/composelife/ui/util/AnimatedContentKt\$AnimatedContent\$3\$1.class",
        "com/alexvanyo/composelife/ui/util/" +
            "AnimatedContentKt\$AnimatedContent\$3\$1\$measure\$lambda\$2\$\$inlined\$compareBy\$1.class",
        "com/alexvanyo/composelife/ui/util/" +
            "AnimatedContentKt\$AnimatedContent\$3\$3\$1\$updatedContentScope\$1\$1.class",
        "com/alexvanyo/composelife/ui/util/AnimatedContentKt\$AnimatedContent\$ConstraintsType.class",
        "com/alexvanyo/composelife/ui/util/AnimatedContentKt\$rememberAnimatedContentState\$3\$1.class",
        "com/alexvanyo/composelife/ui/util/AnimatedContentKt\$rememberAnimatedContentState\$3\$1\$2.class",
        "com/alexvanyo/composelife/ui/util/AnimatedContentKt\$rememberAnimatedContentState\$5\$1\$1.class",
        "com/alexvanyo/composelife/ui/util/AnimatedContentKt\$rememberAnimatedContentState\$5\$1\$1\$3.class",
        "com/alexvanyo/composelife/ui/util/" +
            "AnimatedContentKt\$rememberAnimatedContentState\$5\$1\$1\$invokeSuspend\$\$inlined\$filter\$1.class",
        "com/alexvanyo/composelife/ui/util/" +
            "AnimatedContentKt\$rememberAnimatedContentState\$5\$1\$1\$invokeSuspend\$\$inlined\$filter\$1\$1.class",
        "com/alexvanyo/composelife/ui/util/" +
            "AnimatedContentKt\$rememberAnimatedContentState\$5\$1\$1\$invokeSuspend\$\$inlined\$filter\$1\$2.class",
        "com/alexvanyo/composelife/ui/util/" +
            "AnimatedContentKt\$rememberAnimatedContentState\$5\$1\$1\$invokeSuspend\$\$inlined\$filter\$1\$2\$1.class",
        "com/alexvanyo/composelife/ui/util/AnimatedContentKt\$rememberAnimatedContentState\$6\$1.class",
        "com/alexvanyo/composelife/ui/util/" +
            "AnimatedContentKt\$rememberAnimatedContentState\$lambda\$5\$0\$\$inlined\$onDispose\$1.class",
        "com/alexvanyo/composelife/ui/util/DefaultIntrinsicMeasurable.class",
        "com/alexvanyo/composelife/ui/util/FixedSizeIntrinsicsPlaceable.class",
        "com/alexvanyo/composelife/ui/util/IntrinsicMinMax.class",
        "com/alexvanyo/composelife/ui/util/IntrinsicWidthHeight.class",
        "com/alexvanyo/composelife/ui/util/IntrinsicsMeasureScope.class",
        "com/alexvanyo/composelife/ui/util/GhostElementKt.class",
        "com/alexvanyo/composelife/ui/util/WindowInsetsExtensions_nonAndroidKt.class",
    )
}

metro {
    @OptIn(dev.zacsweers.metro.gradle.DelicateMetroGradleApi::class, dev.zacsweers.metro.gradle.RequiresIdeSupport::class)
    enableTopLevelFunctionInjection = true
    unusedGraphInputsSeverity = DiagnosticSeverity.NONE
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.ui.common"
        minSdk = 24
        configureGradleManagedDevices(enumValues<FormFactor>().toSet(), this)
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
                implementation(projects.dispatchers)
                implementation(projects.geometry)
                implementation(projects.injectScopes)
                implementation(projects.logging)
                implementation(projects.serialization)
                implementation(projects.timeUtil)
                implementation(projects.uiToolingPreview)
                implementation(projects.updatable)
                implementation(libs.androidx.annotation)
                implementation(libs.androidx.navigationEvent)
                implementation(libs.kotlinx.coroutines.core)
                implementation(libs.kotlinx.datetime)
            }
        }
        val jbMain = create("jbMain") {
            dependsOn(commonMain)
            dependencies {
                api(libs.androidx.navigationEvent)
                api(libs.jetbrains.navigationEvent.compose)

                implementation(projects.sealedEnum.runtime)
                implementation(libs.androidx.lifecycle.runtime.compose)
                implementation(libs.jetbrains.compose.animation)
                implementation(libs.jetbrains.compose.foundation)
                implementation(libs.jetbrains.compose.materialIconsExtended)
                implementation(libs.jetbrains.compose.ui)
                implementation(libs.jetbrains.navigation3.ui)
            }
        }
        val nonAndroidMain = create("nonAndroidMain") {
            dependsOn(jbMain)
        }
        val desktopMain = getByName("desktopMain") {
            dependsOn(nonAndroidMain)
            configurations["kspDesktop"].dependencies.add(projects.sealedEnum.ksp)
            dependencies {
                implementation(compose.desktop.currentOs)
            }
        }
        val androidMain = getByName("androidMain") {
            dependsOn(jbMain)
            configurations["kspAndroid"].dependencies.add(projects.sealedEnum.ksp)
            dependencies {
                implementation(libs.androidx.activityCompose)
                implementation(libs.androidx.compose.foundation)
                implementation(libs.androidx.compose.materialIconsExtended)
                implementation(libs.androidx.compose.uiTooling)
                implementation(libs.androidx.core)
                implementation(libs.androidx.lifecycle.runtime)
                implementation(libs.androidx.lifecycle.runtime.compose)
                implementation(libs.androidx.navigationEvent.compose)
                implementation(libs.kotlinx.coroutines.android)
            }
        }
        val wasmJsMain = getByName("wasmJsMain") {
            dependsOn(nonAndroidMain)
            configurations["kspWasmJs"].dependencies.add(projects.sealedEnum.ksp)
        }
        val commonTest = getByName("commonTest") {
            dependencies {
                implementation(projects.dispatchersTestFixtures)
                implementation(projects.injectTest)
                implementation(projects.kmpAndroidRunner)
                implementation(projects.kmpStateRestorationTester)
                implementation(projects.testActivity)
                implementation(projects.tracingTestFixtures)
                implementation(libs.kotlinx.coroutines.test)
                implementation(libs.molecule)
                implementation(libs.turbine)
            }
        }
        val jbTest = create("jbTest") {
            dependsOn(commonTest)
            dependencies {
                implementation(libs.jetbrains.compose.uiTest)
            }
        }
        val desktopTest = getByName("desktopTest") {
            dependsOn(jbTest)
            dependencies {
                implementation(projects.leanTestFixtures)
                implementation(libs.kotlin.test)
            }
        }
        val androidSharedTest = getByName("androidSharedTest") {
            dependsOn(jbTest)
        }
        val wasmJsTest = getByName("wasmJsTest") {
            dependsOn(jbTest)
        }
    }
}

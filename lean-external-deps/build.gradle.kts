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

plugins {
    alias(libs.plugins.convention.kotlinMultiplatform)
    alias(libs.plugins.convention.detekt)
    alias(libs.plugins.convention.lean)
    alias(libs.plugins.gradleDependenciesSorter)
    alias(libs.plugins.metro)
}

lean {
    target = "ExternalDeps:static"
    packageName = "com.alexvanyo.composelife.externaldeps"
    allowConcurrency = true
    dependencyBytecodeClassPaths.addAll(
        "androidx/compose/foundation/layout/BoxMeasurePolicy.class",
        "androidx/compose/foundation/layout/ColumnMeasurePolicy.class",
        "androidx/compose/foundation/layout/PaddingNode.class",
        "androidx/compose/foundation/layout/RowColumnMeasurePolicyKt.class",
        "androidx/compose/foundation/layout/RowMeasurePolicy.class",
        "androidx/compose/foundation/layout/SizeKt.class",
        "androidx/compose/foundation/layout/SizeNode.class",
        "androidx/compose/material3/CardColors.class",
        "androidx/compose/material3/CardDefaults.class",
        "androidx/compose/material3/CardKt.class",
        "androidx/compose/material3/ColorScheme.class",
        "androidx/compose/material3/ColorSchemeKt.class",
        "androidx/compose/material3/ContentColorKt.class",
        "androidx/compose/material3/ContentColorKt\$LocalContentColor\$1.class",
        "androidx/compose/material3/MaterialTheme.class",
        "androidx/compose/material3/SurfaceKt.class",
        "androidx/compose/material3/SurfaceKt\$Surface\$1\$3\$1.class",
        "androidx/compose/material3/TextKt.class",
        "androidx/compose/material3/tokens/ColorDarkTokens.class",
        "androidx/compose/material3/tokens/ColorLightTokens.class",
        "androidx/compose/material3/tokens/PaletteTokens.class",
        "androidx/compose/runtime/Composer\$Companion.class",
        "androidx/compose/runtime/RecomposeScopeImplKt.class",
        "androidx/compose/runtime/SnapshotMutableIntStateImpl.class",
        "androidx/compose/runtime/SnapshotMutableIntStateImpl\$IntStateStateRecord.class",
        "androidx/compose/runtime/SnapshotMutableStateImpl.class",
        "androidx/compose/runtime/SnapshotMutableStateImpl\$StateStateRecord.class",
        "androidx/compose/runtime/Updater.class",
        "androidx/compose/runtime/snapshots/SnapshotIdSet.class",
        "androidx/compose/runtime/snapshots/StateObjectImpl.class",
        "androidx/compose/ui/Alignment\$Companion.class",
        "androidx/compose/ui/BiasAlignment.class",
        "androidx/compose/ui/geometry/Offset.class",
        "androidx/compose/ui/geometry/Offset\$Companion.class",
        "androidx/compose/ui/geometry/OffsetKt.class",
        "androidx/compose/ui/geometry/Rect.class",
        "androidx/compose/ui/geometry/RectKt.class",
        "androidx/compose/ui/graphics/Color.class",
        "androidx/compose/ui/graphics/Color\$Companion.class",
        "androidx/compose/ui/graphics/ColorKt.class",
        "androidx/compose/ui/node/ComposeUiNode\$Companion.class",
        "androidx/compose/ui/unit/Constraints.class",
        "androidx/compose/ui/unit/ConstraintsKt.class",
        "androidx/compose/ui/unit/Dp.class",
        "androidx/compose/ui/unit/DpOffset.class",
        "androidx/compose/ui/unit/IntOffset.class",
        "androidx/compose/ui/unit/IntOffset\$Companion.class",
        "androidx/compose/ui/unit/IntOffsetKt.class",
        "androidx/compose/ui/unit/IntRect.class",
        "androidx/compose/ui/unit/IntRectKt.class",
        "androidx/compose/ui/unit/IntSize.class",
        "androidx/compose/ui/unit/IntSize\$Companion.class",
        "androidx/compose/ui/unit/IntSizeKt.class",
        "androidx/compose/ui/unit/LayoutDirection.class",
        "androidx/compose/ui/unit/Velocity.class",
        "androidx/compose/ui/unit/Velocity\$Companion.class",
        "androidx/compose/ui/unit/VelocityKt.class",
        "androidx/compose/ui/util/MathHelpersKt.class",
        "dev/zacsweers/metro/internal/BaseDoubleCheck.class",
        "dev/zacsweers/metro/internal/DoubleCheck.class",
        "dev/zacsweers/metro/internal/DoubleCheck\$Companion.class",
        "dev/zacsweers/metro/internal/GraphLifecycleState.class",
        "dev/zacsweers/metro/internal/SetFactory.class",
        "dev/zacsweers/metro/internal/SetFactory\$Builder.class",
        "kotlin/InitializedLazyImpl.class",
        "kotlin/KotlinNothingValueException.class",
        "kotlin/LazyKt.class",
        "kotlin/LazyKt__LazyJVMKt.class",
        "kotlin/NotImplementedError.class",
        "kotlin/Pair.class",
        "kotlin/Result.class",
        "kotlin/Result\$Failure.class",
        "kotlin/ResultKt.class",
        "kotlin/SafePublicationLazyImpl.class",
        "kotlin/SynchronizedLazyImpl.class",
        "kotlin/Triple.class",
        "kotlin/TuplesKt.class",
        "kotlin/UInt.class",
        "kotlin/ULong.class",
        "kotlin/UnsignedKt.class",
        "kotlin/comparisons/ComparisonsKt.class",
        "kotlin/comparisons/ComparisonsKt__ComparisonsKt.class",
        "kotlin/coroutines/intrinsics/IntrinsicsKt.class",
        "kotlin/coroutines/intrinsics/IntrinsicsKt__IntrinsicsKt.class",
        "kotlin/coroutines/jvm/internal/Boxing.class",
        "kotlin/coroutines/jvm/internal/SpillingKt.class",
        "kotlin/math/MathKt.class",
        "kotlin/math/MathKt__MathJVMKt.class",
        "kotlin/ranges/RangesKt.class",
        "kotlin/ranges/RangesKt__RangesKt.class",
        "kotlinx/coroutines/sync/MutexImpl.class",
        "kotlinx/coroutines/sync/MutexKt.class",
    )
}

kotlin {
    jvm("desktop")

    sourceSets {
        val desktopMain = getByName("desktopMain") {
            dependencies {
                implementation(libs.jetbrains.compose.foundation)
                implementation(libs.jetbrains.compose.material3)
                implementation(libs.jetbrains.compose.ui)
                implementation(libs.jetbrains.compose.uiGeometry)
                implementation(libs.jetbrains.compose.uiUnit)
                implementation(libs.jetbrains.compose.uiUtil)
                implementation(libs.kotlinx.coroutines.core)
            }
        }
        val desktopTest = getByName("desktopTest") {
            dependencies {
                implementation(projects.leanTestFixtures)
                implementation(libs.kotlin.test.junit)
            }
        }
    }
}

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
    alias(libs.plugins.testBalloon)
}

composeCompiler {
    targetKotlinPlatforms.set(
        setOf(
            org.jetbrains.kotlin.gradle.plugin.KotlinPlatformType.androidJvm,
            org.jetbrains.kotlin.gradle.plugin.KotlinPlatformType.jvm,
            org.jetbrains.kotlin.gradle.plugin.KotlinPlatformType.wasm,
        ),
    )
}

lean {
    target = "Algorithm:static"
    packageName = "com.alexvanyo.composelife.algorithm"
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/algorithm/BitComputationKt.class",
        "com/alexvanyo/composelife/algorithm/HashLifeComputationKt.class",
        "com/alexvanyo/composelife/algorithm/HashLifeComputationKt\$computeLevel4NextGeneration\$1.class",
        "com/alexvanyo/composelife/algorithm/HashLifeComputationKt\$computeLevel4NextGeneration\$2.class",
        "com/alexvanyo/composelife/algorithm/MacroCellCoordinatesKt.class",
        "com/alexvanyo/composelife/algorithm/GameOfLifeStepKt.class",
        "com/alexvanyo/composelife/model/CellWindow.class",
        "com/alexvanyo/composelife/model/DeserializationResultKt.class",
        "com/alexvanyo/composelife/model/CellStateFormatKt.class",
        "com/alexvanyo/composelife/model/CellState.class",
        "com/alexvanyo/composelife/model/CellStateKt.class",
        "com/alexvanyo/composelife/model/CellStateImpl.class",
        "com/alexvanyo/composelife/algorithm/Cache.class",
        "com/alexvanyo/composelife/algorithm/Equivalence\$Wrapper.class",
        "com/alexvanyo/composelife/algorithm/Equivalence\$FixedWrapper.class",
        "com/alexvanyo/composelife/algorithm/Equivalence\$ReusableWrapper.class",
        // Area 21: Fixed-Format Cell State Serializer Bridges
        "com/alexvanyo/composelife/model/FixedFormatCellStateSerializerKt.class",
        "com/alexvanyo/composelife/model/PlaintextCellStateSerializer.class",
        "com/alexvanyo/composelife/model/Life106CellStateSerializer.class",
        "com/alexvanyo/composelife/model/Life105CellStateSerializer.class",
        "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer.class",
        "com/alexvanyo/composelife/model/MacrocellCellStateSerializer.class",
        "com/alexvanyo/composelife/model/MacrocellDag.class",
        "com/alexvanyo/composelife/model/MacrocellDag\$IdentityKey.class",
        // Area 22: FlatHashLifeCellState Bridge
        "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt.class",
        "com/alexvanyo/composelife/model/FlatHashLifeCellState.class",
        "com/alexvanyo/composelife/model/CellCursorIterator.class",
        "com/alexvanyo/composelife/model/IdentityKey.class",
        // Area 23: HashLifeCellState & MacroCell.jb
        "com/alexvanyo/composelife/model/MacroCell_jbKt.class",
        "com/alexvanyo/composelife/model/HashLifeCellStateKt.class",
        "com/alexvanyo/composelife/model/HashLifeCellState.class",
        // Area 24: NaiveGameOfLifeAlgorithm & GameOfLifeState
        "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm.class",
        "com/alexvanyo/composelife/model/GameOfLifeStateKt.class",
        "com/alexvanyo/composelife/model/ImmutableGameOfLifeState.class",
        "com/alexvanyo/composelife/model/MutableGameOfLifeStateImpl.class",
    )
    // Function-reference constructors (`::computeNextGenerationPureKotlin`) load `BitComputationKt::class` with an
    // `ldc` class constant, which the lifted instruction subset does not model. They are not verified; the
    // `<clinit>` that creates each singleton instance is, with `mkAlgKotlinHooks` modelling the constructed object.
    // `emitsAnyCellPastX`/`emitsAnyCellPastY` discard unused `Long` parameters of inline lambdas via `pop2`.
    kotlinBytecodeUnliftedMethods.addAll(
        "com/alexvanyo/composelife/algorithm/HashLifeComputationKt\$computeLevel4NextGeneration\$1.<init>",
        "com/alexvanyo/composelife/algorithm/HashLifeComputationKt\$computeLevel4NextGeneration\$2.<init>",
        "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt.emitsAnyCellPastX",
        "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt.emitsAnyCellPastY",
    )
    entries {
        register("algorithm") {
            leanFile = "Algorithm/HashLife.lean"
        }
        register("macroCell") {
            leanFile = "Algorithm/MacroCell.lean"
            packageName = "com.alexvanyo.composelife.model"
            typedArrays = true
        }
        register("flatHashLife") {
            leanFile = "Algorithm/FlatHashLife.lean"
        }
        register("life106") {
            leanFile = "Algorithm/Life106.lean"
            packageName = "com.alexvanyo.composelife.model"
            typedArrays = true
        }
        register("plaintext") {
            leanFile = "Algorithm/Plaintext.lean"
            packageName = "com.alexvanyo.composelife.model"
            typedArrays = true
        }
        register("life105") {
            leanFile = "Algorithm/Life105.lean"
            packageName = "com.alexvanyo.composelife.model"
            typedArrays = true
        }
        register("rle") {
            leanFile = "Algorithm/RLE.lean"
            packageName = "com.alexvanyo.composelife.model"
            typedArrays = true
        }
    }
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.algorithm"
        minSdk = 24
        configureGradleManagedDevices(enumValues<FormFactor>().toSet(), this)
    }
    jvm("desktop") {}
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
                api(projects.geometry)
            }
        }
        val jbMain = create("jbMain") {
            dependsOn(commonMain)
            dependencies {
                api(projects.dispatchers)
                api(projects.parameterizedString)
                api(projects.preferences)
                api(projects.serialization)
                api(projects.tracing)
                api(projects.updatable)

                implementation(projects.injectScopes)
                implementation(projects.sealedEnum.runtime)
                implementation(libs.androidx.annotation)
                implementation(libs.androidx.collection)
                implementation(libs.androidx.compose.runtime)
                implementation(libs.androidx.compose.runtime.retain)
                implementation(libs.jetbrains.compose.uiUnit)
                implementation(libs.kotlinx.coroutines.core)
                implementation(libs.kotlinx.datetime)
                implementation(libs.kotlinx.serialization.json)
            }
        }
        val jvmMain = create("jvmMain") {
            dependsOn(jbMain)
        }
        val jbNonAndroidMain = create("jbNonAndroidMain") {
            dependsOn(jbMain)
        }
        val desktopMain = getByName("desktopMain") {
            dependsOn(jvmMain)
            dependsOn(jbNonAndroidMain)
            configurations["kspDesktop"].dependencies.addAll(
                listOf(
                    projects.sealedEnum.ksp,
                )
            )
            dependencies {
                implementation(libs.jetbrains.compose.ui)
            }
        }
        val androidMain = getByName("androidMain") {
            dependsOn(jvmMain)
            configurations["kspAndroid"].dependencies.addAll(
                listOf(
                    projects.sealedEnum.ksp,
                )
            )
            dependencies {
                implementation(libs.androidx.tracing)
                implementation(libs.kotlinx.coroutines.android)
            }
        }
        val wasmJsMain = getByName("wasmJsMain") {
            dependsOn(jbNonAndroidMain)
            configurations["kspWasmJs"].dependencies.addAll(
                listOf(
                    projects.sealedEnum.ksp,
                )
            )
        }
        val commonTest = getByName("commonTest") {
            dependencies {
                implementation(kotlin("test"))
                implementation(libs.testBalloon.framework.core)
            }
        }
        val jbTest = create("jbTest") {
            dependsOn(commonTest)
            dependencies {
                implementation(projects.algorithmTestResources)
                implementation(projects.dispatchersTestFixtures)
                implementation(projects.injectTest)
                implementation(projects.kmpAndroidRunner)
                implementation(projects.kmpStateRestorationTester)
                implementation(projects.patterns)
                implementation(projects.tracingTestFixtures)
                implementation(libs.jetbrains.compose.foundation)
                implementation(libs.jetbrains.compose.uiTest)
                implementation(libs.kotlinx.coroutines.test)
                implementation(libs.turbine)
            }
        }
        val jvmTest = create("jvmTest") {
            dependsOn(jbTest)
        }
        val desktopTest = getByName("desktopTest") {
            dependsOn(jvmTest)
            dependencies {
                implementation(projects.leanTestFixtures)
                implementation(compose.desktop.currentOs)
            }
        }
        val androidSharedTest = getByName("androidSharedTest") {
            dependsOn(jvmTest)
            dependencies {
                implementation(projects.testActivity)
                implementation(libs.androidx.compose.uiTest)
                implementation(libs.androidx.test.core)
                implementation(libs.androidx.test.espresso)
            }
        }
    }
}

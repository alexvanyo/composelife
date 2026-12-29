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
    leanDependencies.addAll(
        ":dispatchers",
        ":geometry",
        ":lean-external-deps",
        ":parameterized-string",
        ":preferences",
        ":resource-state",
        ":serialization",
    )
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
        "com/alexvanyo/composelife/model/AllCellsIterator.class",
        "com/alexvanyo/composelife/model/WindowCellsIterator.class",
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
        // Wave 3: Hook burndown across remaining concrete algorithm/model classes & FlatHashLifeArena
        "com/alexvanyo/composelife/algorithm/CellFrame.class",
        "com/alexvanyo/composelife/algorithm/CellFrame\$L4.class",
        "com/alexvanyo/composelife/algorithm/CellFrame\$Leaf.class",
        "com/alexvanyo/composelife/algorithm/CellFrame\$Node.class",
        "com/alexvanyo/composelife/algorithm/Equivalence.class",
        "com/alexvanyo/composelife/algorithm/FlatHashLifeArena.class",
        "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException.class",
        "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm.class",
        "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm\$computeGenerationsWithStep\$1.class",
        "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm\$computeGenerationWithStep\$2.class",
        "com/alexvanyo/composelife/model/CellState\$Companion.class",
        "com/alexvanyo/composelife/model/CellStateFormat\$FixedFormat\$Companion.class",
        "com/alexvanyo/composelife/model/CellStateSerializationKt.class",
        "com/alexvanyo/composelife/model/DeserializationResult\$Companion.class",
        "com/alexvanyo/composelife/model/DeserializationResult\$Successful.class",
        "com/alexvanyo/composelife/model/DeserializationResult\$Successful\$\$serializer.class",
        "com/alexvanyo/composelife/model/DeserializationResult\$Successful\$Companion.class",
        "com/alexvanyo/composelife/model/DeserializationResult\$Unsuccessful.class",
        "com/alexvanyo/composelife/model/DeserializationResult\$Unsuccessful\$\$serializer.class",
        "com/alexvanyo/composelife/model/DeserializationResult\$Unsuccessful\$Companion.class",
        "com/alexvanyo/composelife/model/FlatHashLifeCellState\$aliveCells\$1.class",
        "com/alexvanyo/composelife/model/" +
            "FlatHashLifeCellState\$getAliveCellsInWindow-buPXSGY\$\$inlined\$Iterable\$1.class",
        "com/alexvanyo/composelife/model/HashLifeCellState\$aliveCells\$1.class",
        "com/alexvanyo/composelife/model/" +
            "HashLifeCellState\$getAliveCellsInWindow-buPXSGY\$\$inlined\$Iterable\$1.class",
        "com/alexvanyo/composelife/model/HashLifeStepState.class",
        "com/alexvanyo/composelife/model/Life105Result.class",
        "com/alexvanyo/composelife/model/Life105Status.class",
        "com/alexvanyo/composelife/model/Life105Status\$InvalidHeader.class",
        "com/alexvanyo/composelife/model/Life105Status\$UnexpectedInput.class",
        "com/alexvanyo/composelife/model/Life105Warning.class",
        "com/alexvanyo/composelife/model/Life105Warning\$UnexpectedInput.class",
        "com/alexvanyo/composelife/model/Life106Result.class",
        "com/alexvanyo/composelife/model/Life106Status.class",
        "com/alexvanyo/composelife/model/Life106Status\$InvalidHeader.class",
        "com/alexvanyo/composelife/model/Life106Status\$InvalidLine.class",
        "com/alexvanyo/composelife/model/MacroCell.class",
        "com/alexvanyo/composelife/model/MacroCell\$CellNode.class",
        "com/alexvanyo/composelife/model/MacroCell\$CellNode\$Companion.class",
        "com/alexvanyo/composelife/model/MacroCell\$Level4Node.class",
        "com/alexvanyo/composelife/model/MacroCell\$Level4Node\$Companion.class",
        "com/alexvanyo/composelife/model/MacroCellKt.class",
        "com/alexvanyo/composelife/model/MacroCell_jbKt\$iterator\$1.class",
        "com/alexvanyo/composelife/model/MacroCell_jbKt\$yieldLeafNode\$1.class",
        "com/alexvanyo/composelife/model/MacrocellDag\$Companion.class",
        "com/alexvanyo/composelife/model/MacrocellResult.class",
        "com/alexvanyo/composelife/model/MacrocellStatus.class",
        "com/alexvanyo/composelife/model/MacrocellStatus\$InvalidHeader.class",
        "com/alexvanyo/composelife/model/MacrocellStatus\$UnexpectedInput.class",
        "com/alexvanyo/composelife/model/MacrocellStatus\$UnexpectedNodeId.class",
        "com/alexvanyo/composelife/model/MacrocellWarning.class",
        "com/alexvanyo/composelife/model/MacrocellWarning\$BlankLine.class",
        "com/alexvanyo/composelife/model/MacrocellWarning\$UnexpectedInput.class",
        "com/alexvanyo/composelife/model/PlaintextResult.class",
        "com/alexvanyo/composelife/model/PlaintextWarning.class",
        "com/alexvanyo/composelife/model/PlaintextWarning\$BlankLine.class",
        "com/alexvanyo/composelife/model/PlaintextWarning\$ShortLine.class",
        "com/alexvanyo/composelife/model/PlaintextWarning\$UnexpectedChar.class",
        "com/alexvanyo/composelife/model/PruneThresholds.class",
        "com/alexvanyo/composelife/model/RLEResult.class",
        "com/alexvanyo/composelife/model/RLEStatus.class",
        "com/alexvanyo/composelife/model/RLEStatus\$InvalidHeader.class",
        "com/alexvanyo/composelife/model/RLEStatus\$UnexpectedInput.class",
        "com/alexvanyo/composelife/model/RLEWarning.class",
        "com/alexvanyo/composelife/model/RLEWarning\$CharAfterEnd.class",
        "com/alexvanyo/composelife/model/RLEWarning\$DuplicateOffset.class",
        "com/alexvanyo/composelife/model/RLEWarning\$UnexpectedChar.class",
        "com/alexvanyo/composelife/model/RLEWarning\$UnexpectedInput.class",
        "com/alexvanyo/composelife/model/SerializationMessages_jbNonAndroidMainKt.class",
        "com/alexvanyo/composelife/model/StepBatchResult.class",
        "com/alexvanyo/composelife/model/StepPreparation.class",
        "com/alexvanyo/composelife/model/StepQuadrants.class",
        // Wave 4C: TemporalGameOfLifeStateImpl & helpers (closes GameOfLifeState / Mutable / Temporal)
        "com/alexvanyo/composelife/model/ComputationRecord.class",
        "com/alexvanyo/composelife/model/GameOfLifeGenealogy.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeState\$Companion.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeState\$EvolutionStatus\$Running.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl\$Companion.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl\$Surrogate.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl\$Surrogate\$\$serializer.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl\$Surrogate\$Companion.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl\$evolve\$1.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl\$evolve\$2\$1.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl\$evolveImpl\$\$inlined\$flatMapLatest\$1.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl\$evolveImpl\$1.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl\$evolveImpl\$2.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl\$evolveImpl\$2\$1.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl\$evolveImpl\$2\$1\$1.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl\$evolveImpl\$2\$1\$1\$2.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl\$evolveImpl\$2\$1\$1\$3.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl\$evolveImpl\$stepTimeTicker\$2\$1.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateKt.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator.class",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator\$update\$1.class",
        // CellStateParser & FlexibleCellStateSerializer
        "com/alexvanyo/composelife/model/CellStateParser.class",
        "com/alexvanyo/composelife/model/CellStateParserKt.class",
        "com/alexvanyo/composelife/model/FlexibleCellStateSerializer.class",
        "com/alexvanyo/composelife/model/FlexibleCellStateSerializer\$deserializeToCellState\$2.class",
        "com/alexvanyo/composelife/model/FlexibleCellStateSerializer\$deserializeToCellState\$2\$1.class",
        "com/alexvanyo/composelife/model/FlexibleCellStateSerializer\$deserializeToCellState\$2\$1\$1\$1.class",
        // Algorithm MetroFactory classes
        "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm\$MetroFactory.class",
        "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm\$MetroFactory.class",
        "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm\$MetroFactory.class",
        "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm\$MetroFactory.class",
        "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm\$MetroFactory.class",
        "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/model/CellStateParser\$MetroFactory.class",
        "com/alexvanyo/composelife/model/CellStateParser\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/model/FlexibleCellStateSerializer\$MetroFactory.class",
        "com/alexvanyo/composelife/model/FlexibleCellStateSerializer\$MetroFactory\$Companion.class",
        // Specialized HashLife caches
        "com/alexvanyo/composelife/algorithm/HashLifeCacheKt.class",
        "com/alexvanyo/composelife/algorithm/LongIntCache.class",
        "com/alexvanyo/composelife/algorithm/ObjectLongCache.class",
        // ConfigurableGameOfLifeAlgorithm & bindings
        "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm.class",
        "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm\$computeGenerationWithStep\$1.class",
        "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm\$computeGenerationsWithStep\$1.class",
        "com/alexvanyo/composelife/algorithm/" +
            "ConfigurableGameOfLifeAlgorithm\$computeGenerationsWithStep\$1\$1\$1.class",
        "com/alexvanyo/composelife/algorithm/" +
            "ConfigurableGameOfLifeAlgorithm\$computeGenerationsWithStep\$1\$1\$2.class",
        "com/alexvanyo/composelife/algorithm/" +
            "ConfigurableGameOfLifeAlgorithm\$computeGenerationsWithStep\$1\$invokeSuspend\$\$inlined\$map\$1.class",
        "com/alexvanyo/composelife/algorithm/" +
            "ConfigurableGameOfLifeAlgorithm\$computeGenerationsWithStep\$1" +
            "\$invokeSuspend\$\$inlined\$map\$1\$1.class",
        "com/alexvanyo/composelife/algorithm/" +
            "ConfigurableGameOfLifeAlgorithm\$computeGenerationsWithStep\$1" +
            "\$invokeSuspend\$\$inlined\$map\$1\$2.class",
        "com/alexvanyo/composelife/algorithm/" +
            "ConfigurableGameOfLifeAlgorithm\$computeGenerationsWithStep\$1" +
            "\$invokeSuspend\$\$inlined\$map\$1\$2\$1.class",
        "com/alexvanyo/composelife/algorithm/" +
            "ConfigurableGameOfLifeAlgorithm\$computeGenerationsWithStepWithFallback\$1.class",
        "com/alexvanyo/composelife/algorithm/" +
            "ConfigurableGameOfLifeAlgorithm\$computeGenerationsWithStepWithFallback\$1\$1.class",
        "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithmBindings.class",
        "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithmBindings\$DefaultImpls.class",
        // FlatLeanHashLifeAlgorithm
        "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm.class",
        "com/alexvanyo/composelife/algorithm/" +
            "FlatLeanHashLifeAlgorithm\$computeGenerationWithStep\$\$inlined\$traceCoroutine\$default\$1.class",
        "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm\$computeGenerationWithStep\$1.class",
        "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm\$computeGenerationWithStep\$2\$1.class",
        // HashLifeAlgorithm
        "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm.class",
        "com/alexvanyo/composelife/algorithm/" +
            "HashLifeAlgorithm\$computeGenerationWithStep\$\$inlined\$traceCoroutine\$default\$1.class",
        "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm\$computeGenerationWithStep\$1.class",
        "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm\$computeGenerationWithStep\$2\$1.class",
        "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm\$computeNextGeneration\$1\$1.class",
        "com/alexvanyo/composelife/algorithm/HashLifeAlgorithmKt.class",
        // LeanHashLifeAlgorithm
        "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm.class",
        "com/alexvanyo/composelife/algorithm/" +
            "LeanHashLifeAlgorithm\$computeGenerationWithStep\$\$inlined\$traceCoroutine\$default\$1.class",
        "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm\$computeGenerationWithStep\$1.class",
        "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm\$computeGenerationWithStep\$2\$1.class",
        "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm\$computeNextGeneration\$2\$1.class",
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

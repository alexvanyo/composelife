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
    alias(libs.plugins.convention.androidLibraryKsp)
    alias(libs.plugins.convention.androidLibraryJacoco)
    alias(libs.plugins.convention.androidLibraryTesting)
    alias(libs.plugins.convention.detekt)
    alias(libs.plugins.convention.lean)
    alias(libs.plugins.gradleDependenciesSorter)
}

lean {
    target = "Patterns:static"
    packageName = "com.alexvanyo.composelife.patterns"
    leanDependencies.addAll(":lean-external-deps", ":algorithm")
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/patterns/BeaconPattern.class",
        "com/alexvanyo/composelife/patterns/BeeHivePattern.class",
        "com/alexvanyo/composelife/patterns/BlinkerPattern.class",
        "com/alexvanyo/composelife/patterns/BlockPattern.class",
        "com/alexvanyo/composelife/patterns/BlomPattern.class",
        "com/alexvanyo/composelife/patterns/EmptyPattern.class",
        "com/alexvanyo/composelife/patterns/GameOfLifeTestPattern\$Companion.class",
        "com/alexvanyo/composelife/patterns/GameOfLifeTestPattern.class",
        "com/alexvanyo/composelife/patterns/GameOfLifeTestPatternEnum.class",
        "com/alexvanyo/composelife/patterns/GameOfLifeTestPatternSealedEnum\$WhenMappings.class",
        "com/alexvanyo/composelife/patterns/GameOfLifeTestPatternSealedEnum.class",
        "com/alexvanyo/composelife/patterns/GameOfLifeTestPattern_SealedEnumKt.class",
        "com/alexvanyo/composelife/patterns/GliderPattern.class",
        "com/alexvanyo/composelife/patterns/GosperGliderGunPattern.class",
        "com/alexvanyo/composelife/patterns/HatPattern.class",
        "com/alexvanyo/composelife/patterns/HoneycombPattern.class",
        "com/alexvanyo/composelife/patterns/LightweightSpaceshipPattern.class",
        "com/alexvanyo/composelife/patterns/MethuselahPattern\$Companion.class",
        "com/alexvanyo/composelife/patterns/MethuselahPattern.class",
        "com/alexvanyo/composelife/patterns/MethuselahPatternEnum.class",
        "com/alexvanyo/composelife/patterns/MethuselahPatternSealedEnum\$WhenMappings.class",
        "com/alexvanyo/composelife/patterns/MethuselahPatternSealedEnum.class",
        "com/alexvanyo/composelife/patterns/MethuselahPattern_SealedEnumKt.class",
        "com/alexvanyo/composelife/patterns/OscillatorPattern\$Companion.class",
        "com/alexvanyo/composelife/patterns/OscillatorPattern.class",
        "com/alexvanyo/composelife/patterns/OscillatorPatternEnum.class",
        "com/alexvanyo/composelife/patterns/OscillatorPatternSealedEnum\$WhenMappings.class",
        "com/alexvanyo/composelife/patterns/OscillatorPatternSealedEnum.class",
        "com/alexvanyo/composelife/patterns/OscillatorPattern_SealedEnumKt.class",
        "com/alexvanyo/composelife/patterns/OscillatorPatterns_desktopKt.class",
        "com/alexvanyo/composelife/patterns/Pattern52448M.class",
        "com/alexvanyo/composelife/patterns/PondPattern.class",
        "com/alexvanyo/composelife/patterns/PulsarPattern.class",
        "com/alexvanyo/composelife/patterns/RPentominoPattern.class",
        "com/alexvanyo/composelife/patterns/SingleCellPattern.class",
        "com/alexvanyo/composelife/patterns/SixLongLinePattern.class",
        "com/alexvanyo/composelife/patterns/SpaceshipPatterns\$Companion.class",
        "com/alexvanyo/composelife/patterns/SpaceshipPatterns.class",
        "com/alexvanyo/composelife/patterns/StillLifePattern\$Companion.class",
        "com/alexvanyo/composelife/patterns/StillLifePattern.class",
        "com/alexvanyo/composelife/patterns/ToadPattern.class",
        "com/alexvanyo/composelife/patterns/TubPattern.class",
    )
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.patterns"
        minSdk = 24
        configureGradleManagedDevices(enumValues<FormFactor>().toSet(), this)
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
                api(projects.sealedEnum.runtime)
            }
        }
        val jbMain = create("jbMain") {
            dependsOn(commonMain)
            dependencies {
                api(libs.jetbrains.compose.uiUnit)
            }
        }
        val jvmMain = create("jvmMain") {
            dependsOn(jbMain)
        }
        val desktopMain = getByName("desktopMain") {
            dependsOn(jvmMain)
            configurations["kspDesktop"].dependencies.add(projects.sealedEnum.ksp)
        }
        val androidMain = getByName("androidMain") {
            dependsOn(jvmMain)
            configurations["kspAndroid"].dependencies.add(projects.sealedEnum.ksp)
        }
        val wasmJsMain = getByName("wasmJsMain") {
            dependsOn(jbMain)
            configurations["kspWasmJs"].dependencies.add(projects.sealedEnum.ksp)
        }
        val commonTest = getByName("commonTest") {}
        val jbTest = create("jbTest") {
            dependsOn(commonTest)
        }
        val jvmTest = create("jvmTest") {
            dependsOn(jbTest)
            dependencies {
                implementation(libs.testParameterInjector.junit4)
            }
        }
        val desktopTest = getByName("desktopTest") {
            dependsOn(jvmTest)
        }
        val androidSharedTest = getByName("androidSharedTest") {
            dependsOn(jvmTest)
        }
        val wasmJsTest = getByName("wasmJsTest") {
            dependsOn(jbTest)
        }
    }
}

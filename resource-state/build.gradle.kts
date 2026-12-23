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
    alias(libs.plugins.convention.androidLibraryTesting)
    alias(libs.plugins.convention.detekt)
    alias(libs.plugins.convention.kotlinMultiplatformCompose)
    alias(libs.plugins.convention.lean)
    alias(libs.plugins.gradleDependenciesSorter)
}

lean {
    target = "ResourceState:static"
    packageName = "com.alexvanyo.composelife.resourcestate"
    leanDependencies.addAll(
        ":lean-external-deps",
    )
    kotlinBytecodeClassPaths.add("com/alexvanyo/composelife/resourcestate/ResourceState.class")
    kotlinBytecodeClassPaths.add("com/alexvanyo/composelife/resourcestate/ResourceState\$Loading.class")
    kotlinBytecodeClassPaths.add("com/alexvanyo/composelife/resourcestate/ResourceState\$Success.class")
    kotlinBytecodeClassPaths.add("com/alexvanyo/composelife/resourcestate/ResourceState\$Failure.class")
    kotlinBytecodeClassPaths.add("com/alexvanyo/composelife/resourcestate/ResourceStateKt.class")
    kotlinBytecodeClassPaths.add("com/alexvanyo/composelife/resourcestate/CompositeException.class")
    kotlinBytecodeClassPaths.add(
        "com/alexvanyo/composelife/resourcestate/ResourceStateKt\$successes\$\$inlined\$transform\$1.class",
    )
    kotlinBytecodeClassPaths.add(
        "com/alexvanyo/composelife/resourcestate/ResourceStateKt\$successes\$\$inlined\$transform\$1\$1.class",
    )
    kotlinBytecodeClassPaths.add(
        "com/alexvanyo/composelife/resourcestate/ResourceStateKt\$asResourceState\$\$inlined\$map\$1.class",
    )
    kotlinBytecodeClassPaths.add(
        "com/alexvanyo/composelife/resourcestate/ResourceStateKt\$asResourceState\$\$inlined\$map\$1\$1.class",
    )
    kotlinBytecodeClassPaths.add(
        "com/alexvanyo/composelife/resourcestate/ResourceStateKt\$asResourceState\$\$inlined\$map\$1\$2.class",
    )
    kotlinBytecodeClassPaths.add(
        "com/alexvanyo/composelife/resourcestate/ResourceStateKt\$asResourceState\$\$inlined\$map\$1\$2\$1.class",
    )
    kotlinBytecodeClassPaths.add(
        "com/alexvanyo/composelife/resourcestate/ResourceStateKt\$asResourceState\$2.class",
    )
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.resourcestate"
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
                api(libs.androidx.compose.runtime)
                api(libs.kotlinx.coroutines.core)
            }
        }
        val desktopMain = getByName("desktopMain") {
            dependencies {
                implementation(compose.desktop.currentOs)
            }
        }
        val androidMain = getByName("androidMain") {
            dependencies {
                api(libs.kotlinx.coroutines.android)

                implementation(libs.androidx.compose.ui)
                implementation(libs.androidx.core)
                implementation(libs.androidx.tracing)
            }
        }
        val commonTest = getByName("commonTest") {
            dependencies {
                implementation(libs.kotlinx.coroutines.test)
                implementation(libs.molecule)
                implementation(libs.turbine)
            }
        }
        val jvmTest = create("jvmTest") {
            dependsOn(commonTest)
        }
        val jbTest = create("jbTest") {
            dependsOn(jvmTest)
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
    }
}

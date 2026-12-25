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
    kotlin("plugin.serialization") version libs.versions.kotlin
    alias(libs.plugins.gradleDependenciesSorter)
}

lean {
    target = "ParameterizedString:static"
    packageName = "com.alexvanyo.composelife.parameterizedstring"
    leanDependencies.addAll(
        ":lean-external-deps",
    )
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbKt.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbNonAndroidKt.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedString.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedString\$BasicString.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedString\$BasicString\$\$serializer.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedString\$BasicString\$Companion.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedString\$Companion.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$Companion.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$ParameterizedStringArg.class",
        "com/alexvanyo/composelife/parameterizedstring/" +
            "ParameterizedStringArgument\$ParameterizedStringArg\$\$serializer.class",
        "com/alexvanyo/composelife/parameterizedstring/" +
            "ParameterizedStringArgument\$ParameterizedStringArg\$Companion.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$StringArg.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$StringArg\$\$serializer.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$StringArg\$Companion.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$IntArg.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$IntArg\$\$serializer.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$IntArg\$Companion.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$FloatArg.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$FloatArg\$\$serializer.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$FloatArg\$Companion.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$DoubleArg.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$DoubleArg\$\$serializer.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$DoubleArg\$Companion.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$CharArg.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$CharArg\$\$serializer.class",
        "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument\$CharArg\$Companion.class",
    )
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.parameterizedstring"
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
                implementation(projects.serialization)
                implementation(libs.kotlinx.coroutines.core)
            }
        }
        val jbMain = create("jbMain") {
            dependsOn(commonMain)
            dependencies {
                api(libs.androidx.compose.runtime)
                api(libs.androidx.compose.runtime.saveable)
                api(libs.jetbrains.compose.uiText)
            }
        }
        val jbNonAndroidMain = create("jbNonAndroidMain") {
            dependsOn(jbMain)
            dependencies {
                implementation(libs.jetbrains.compose.ui)
            }
        }
        val jvmMain = create("jvmMain") {
            dependsOn(jbMain)
        }
        val desktopMain = getByName("desktopMain") {
            dependsOn(jbNonAndroidMain)
            dependsOn(jvmMain)
        }
        val androidMain = getByName("androidMain") {
            dependsOn(jbMain)
            dependsOn(jvmMain)
            dependencies {
                api(libs.androidx.compose.foundation)

                implementation(libs.androidx.core)
                implementation(libs.androidx.tracing)
                implementation(libs.kotlinx.coroutines.android)
            }
        }
        val wasmJsMain = getByName("wasmJsMain") {
            dependsOn(jbNonAndroidMain)
        }
        val commonTest = getByName("commonTest") {
            dependencies {
                implementation(projects.injectTest)
                implementation(projects.kmpAndroidRunner)
                implementation(projects.kmpStateRestorationTester)
                implementation(libs.kotlinx.coroutines.test)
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
                implementation(projects.parameterizedStringTestResources)
                implementation(projects.testActivity)
                implementation(libs.androidx.compose.ui)
                implementation(libs.androidx.compose.uiTest)
                implementation(libs.androidx.test.core)
                implementation(libs.androidx.test.espresso)
            }
        }
        val wasmJsTest = getByName("wasmJsTest") {
            dependsOn(jbTest)
        }
    }
}

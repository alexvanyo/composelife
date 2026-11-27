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
import org.jetbrains.kotlin.gradle.ExperimentalWasmDsl
import kotlin.jvm.java

plugins {
    alias(libs.plugins.convention.kotlinMultiplatform)
    alias(libs.plugins.convention.kotlinMultiplatformCompose)
    alias(libs.plugins.convention.androidLibrary)
    alias(libs.plugins.convention.androidLibraryCompose)
    alias(libs.plugins.convention.androidLibraryJacoco)
    alias(libs.plugins.convention.androidLibraryKsp)
    alias(libs.plugins.convention.androidLibraryTesting)
    alias(libs.plugins.convention.detekt)
    alias(libs.plugins.convention.lean)
    kotlin("plugin.serialization") version libs.versions.kotlin
    alias(libs.plugins.gradleDependenciesSorter)
    alias(libs.plugins.metro)
}

lean {
    target = "Preferences:static"
    packageName = "com.alexvanyo.composelife.preferences"
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/preferences/CurrentShapeKt.class",
        "com/alexvanyo/composelife/preferences/ToolConfigKt.class",
        "com/alexvanyo/composelife/preferences/DateTimePeriodExtensionsKt.class",
        "com/alexvanyo/composelife/preferences/UUIDExtensionsKt.class",
        "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesKt.class",
        "com/alexvanyo/composelife/preferences/PreferencesProtoTransform.class",
        "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.class",
    )
}

kotlin {
    jvm("desktop")
    android {
        namespace = "com.alexvanyo.composelife.preferences"
        minSdk = 24
        configureGradleManagedDevices(enumValues<FormFactor>().toSet(), this)
    }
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
                api(projects.logging)
                api(projects.resourceState)
                api(projects.sealedEnum.runtime)
                api(projects.sessionValue)
                api(projects.updatable)
                api(libs.androidx.compose.runtime)
                api(libs.kotlinx.coroutines.core)
                api(libs.kotlinx.datetime)

                implementation(projects.filesystem)
                implementation(projects.injectScopes)
                implementation(projects.preferencesProto)
                implementation(projects.serialization)
                implementation(libs.androidx.dataStore.core)
                implementation(libs.androidx.dataStore.core.okio)
                implementation(libs.okio)
            }
        }
        val jbMain = create("jbMain") {
            dependsOn(commonMain)
        }
        val nonBrowserMain = create("nonBrowserMain") {
            dependsOn(jbMain)
        }
        val androidMain = getByName("androidMain") {
            dependsOn(nonBrowserMain)
            configurations["kspAndroid"].dependencies.addAll(
                listOf(
                    projects.sealedEnum.ksp,
                )
            )
            dependencies {
                api(libs.androidx.dataStore)
                api(libs.kotlinx.coroutines.android)
            }
        }
        val desktopMain = getByName("desktopMain") {
            dependsOn(nonBrowserMain)
            configurations["kspDesktop"].dependencies.addAll(
                listOf(
                    projects.sealedEnum.ksp,
                )
            )
        }
        val wasmJsMain = getByName("wasmJsMain") {
            dependsOn(jbMain)
            configurations["kspWasmJs"].dependencies.addAll(
                listOf(
                    projects.sealedEnum.ksp,
                )
            )
            dependencies {
                implementation(libs.kotlinx.browser)
            }
        }
        val commonTest = getByName("commonTest") {
            dependencies {
                implementation(projects.dispatchersTestFixtures)
                implementation(projects.kmpAndroidRunner)
            }
        }
        val jbTest = create("jbTest") {
            dependsOn(commonTest)
            dependencies {
                implementation(libs.kotlinx.coroutines.test)
                implementation(libs.okio.fakefilesystem)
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
                implementation(libs.kotlin.test)
            }
        }
        val androidSharedTest = getByName("androidSharedTest") {
            dependsOn(jvmTest)
            dependencies {
                implementation(libs.androidx.test.core)
                implementation(libs.androidx.test.junit)
                implementation(libs.androidx.test.runner)
            }
        }
        val wasmJsTest = getByName("wasmJsTest") {
            dependsOn(jbTest)
        }
    }
}

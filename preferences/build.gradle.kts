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
    leanDependencies.addAll(
        ":lean-external-deps",
        ":resource-state",
        ":session-value",
    )
    dependencyBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/preferences/proto/AlgorithmProto.class",
        "com/alexvanyo/composelife/preferences/proto/AlgorithmProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/AlgorithmProto\$Companion\$ADAPTER\$1.class",
        "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto.class",
        "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto\$Companion\$ADAPTER\$1.class",
        "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto.class",
        "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto\$Companion\$ADAPTER\$1.class",
        "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto.class",
        "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto\$Companion\$ADAPTER\$1.class",
        "com/alexvanyo/composelife/preferences/proto/PreferencesProto.class",
        "com/alexvanyo/composelife/preferences/proto/PreferencesProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/PreferencesProto\$Companion\$ADAPTER\$1.class",
        "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto.class",
        "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto\$Companion\$ADAPTER\$1.class",
        "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto.class",
        "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto\$Companion\$ADAPTER\$1.class",
        "com/alexvanyo/composelife/preferences/proto/ToolConfigProto.class",
        "com/alexvanyo/composelife/preferences/proto/ToolConfigProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/ToolConfigProto\$Companion\$ADAPTER\$1.class",
        "com/alexvanyo/composelife/preferences/proto/UUIDProto.class",
        "com/alexvanyo/composelife/preferences/proto/UUIDProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/UUIDProto\$Companion\$ADAPTER\$1.class",
        // Wave 4C: SystemLogger from :logging to close Logger interface
        "com/alexvanyo/composelife/logging/SystemLogger.class",
    )
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/preferences/AlgorithmType.class",
        "com/alexvanyo/composelife/preferences/AlgorithmType\$FlatLeanHashLifeAlgorithm.class",
        "com/alexvanyo/composelife/preferences/AlgorithmType\$HashLifeAlgorithm.class",
        "com/alexvanyo/composelife/preferences/AlgorithmType\$LeanHashLifeAlgorithm.class",
        "com/alexvanyo/composelife/preferences/AlgorithmType\$NaiveAlgorithm.class",
        "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.class",
        "com/alexvanyo/composelife/preferences/CurrentShape.class",
        "com/alexvanyo/composelife/preferences/CurrentShape\$RoundRectangle.class",
        "com/alexvanyo/composelife/preferences/CurrentShape\$RoundRectangle\$\$serializer.class",
        "com/alexvanyo/composelife/preferences/CurrentShape\$RoundRectangle\$Companion.class",
        "com/alexvanyo/composelife/preferences/CurrentShapeKt.class",
        "com/alexvanyo/composelife/preferences/CurrentShapeType.class",
        "com/alexvanyo/composelife/preferences/CurrentShapeType\$Companion.class",
        "com/alexvanyo/composelife/preferences/CurrentShapeType\$RoundRectangle.class",
        "com/alexvanyo/composelife/preferences/DarkThemeConfig.class",
        "com/alexvanyo/composelife/preferences/DarkThemeConfig\$Dark.class",
        "com/alexvanyo/composelife/preferences/DarkThemeConfig\$FollowSystem.class",
        "com/alexvanyo/composelife/preferences/DarkThemeConfig\$Light.class",
        "com/alexvanyo/composelife/preferences/DateTimePeriodExtensionsKt.class",
        "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt.class",
        "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences.class",
        "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences\$Companion.class",
        "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder.class",
        "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesKt.class",
        "com/alexvanyo/composelife/preferences/PreferencesProtoTransform.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSetting.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSetting\$AlgorithmImplementation.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSetting\$CellShapeConfig.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSetting\$CellStatePruningPeriod.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSetting\$ClipboardWatchingOnboardingCompleted.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSetting\$Companion.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSetting\$DarkThemeConfig.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSetting\$DisableAGSL.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSetting\$DisableOpenGL.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSetting\$DoNotKeepProcess.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSetting\$EnableClipboardWatching.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSetting\$EnableWindowShapeClipping.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSetting\$PatternCollectionsSynchronizationPeriod.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSetting\$SynchronizePatternCollectionsOnMeteredNetwork.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSetting_SealedEnumKt.class",
        "com/alexvanyo/composelife/preferences/QuickAccessSetting_desktopKt.class",
        "com/alexvanyo/composelife/preferences/TestComposeLifePreferences.class",
        "com/alexvanyo/composelife/preferences/TestComposeLifePreferences\$update\$2\$1.class",
        "com/alexvanyo/composelife/preferences/ToolConfig.class",
        "com/alexvanyo/composelife/preferences/ToolConfig\$Draw.class",
        "com/alexvanyo/composelife/preferences/ToolConfig\$Erase.class",
        "com/alexvanyo/composelife/preferences/ToolConfig\$None.class",
        "com/alexvanyo/composelife/preferences/ToolConfig\$Pan.class",
        "com/alexvanyo/composelife/preferences/ToolConfig\$Select.class",
        "com/alexvanyo/composelife/preferences/ToolConfigKt.class",
        "com/alexvanyo/composelife/preferences/UUIDExtensionsKt.class",
        // Wave 4C: DefaultComposeLifePreferences & OkioDiskPreferencesDataStore
        "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences.class",
        "com/alexvanyo/composelife/preferences/" +
            "DefaultComposeLifePreferences\$update\$\$inlined\$map\$1.class",
        "com/alexvanyo/composelife/preferences/" +
            "DefaultComposeLifePreferences\$update\$\$inlined\$map\$1\$1.class",
        "com/alexvanyo/composelife/preferences/" +
            "DefaultComposeLifePreferences\$update\$\$inlined\$map\$1\$2.class",
        "com/alexvanyo/composelife/preferences/" +
            "DefaultComposeLifePreferences\$update\$\$inlined\$map\$1\$2\$1.class",
        "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences\$update\$1.class",
        "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences\$update\$3.class",
        "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences\$update\$4.class",
        "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences\$update\$5.class",
        "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore.class",
        "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore\$createDataStore\$1.class",
        "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore\$update\$1.class",
        "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore\$update\$2\$1.class",
        "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore\$update\$2\$1\$1.class",
        "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt.class",
        "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt\$migrations\$1.class",
        "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt\$migrations\$2.class",
        "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt\$migrations\$3.class",
        "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt\$serializer\$1.class",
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

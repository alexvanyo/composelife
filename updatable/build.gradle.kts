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
    alias(libs.plugins.metro)
}

lean {
    target = "Updatable:static"
    packageName = "com.alexvanyo.composelife.updatable"
    leanDependencies.add(":lean-external-deps")
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/updatable/Updatable.class",
        "com/alexvanyo/composelife/updatable/PowerableUpdatable.class",
        "com/alexvanyo/composelife/updatable/PowerableUpdatable\$press\$1.class",
        "com/alexvanyo/composelife/updatable/PowerableUpdatable\$update\$1.class",
        "com/alexvanyo/composelife/updatable/PowerableUpdatable\$update\$2\$1.class",
        "com/alexvanyo/composelife/updatable/PowerableUpdatable\$update\$2\$1\$1\$2.class",
        "com/alexvanyo/composelife/updatable/PowerableUpdatable\$update\$2\$1\$2\$1.class",
        "com/alexvanyo/composelife/updatable/PowerableUpdatable\$update\$2\$1\$2\$2\$1.class",
        "com/alexvanyo/composelife/updatable/di/AppUpdatableBindings.class",
        "com/alexvanyo/composelife/updatable/di/AppUpdatableBindings\$DefaultImpls.class",
        "com/alexvanyo/composelife/updatable/di/UiUpdatableBindings.class",
        "com/alexvanyo/composelife/updatable/di/UiUpdatableBindings\$DefaultImpls.class",
        "metro/hints/ComAlexvanyoComposelifeUpdatableDiAppUpdatableBindingsDev_zacsweers_metro_AppScopeKt.class",
        "metro/hints/ComAlexvanyoComposelifeUpdatableDiUiUpdatableBindingsCom_alexvanyo_composelife_scopes_UiScopeKt.class",
    )
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.updatable"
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
                implementation(projects.injectScopes)
                implementation(libs.androidx.compose.runtime)
                implementation(libs.kotlinx.coroutines.core)
            }
        }
        val commonTest = getByName("commonTest") {
            dependencies {
                implementation(libs.kotlinx.coroutines.test)
                implementation(libs.turbine)
            }
        }
    }
}

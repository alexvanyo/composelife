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
    alias(libs.plugins.convention.androidLibrary)
    alias(libs.plugins.convention.detekt)
    alias(libs.plugins.convention.lean)
    alias(libs.plugins.gradleDependenciesSorter)
    alias(libs.plugins.metro)
}

lean {
    target = "Random:static"
    packageName = "com.alexvanyo.composelife.random"
    leanDependencies.add(":lean-external-deps")
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/random/di/RandomBindings.class",
        "com/alexvanyo/composelife/random/di/RandomBindings\$Companion.class",
        "com/alexvanyo/composelife/random/di/RandomBindings\$Companion\$ProvidesRandomMetroFactory.class",
        "metro/hints/ComAlexvanyoComposelifeRandomDiRandomBindingsDev_zacsweers_metro_AppScopeKt.class",
    )
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.random"
        minSdk = 24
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
            }
        }
    }
}

import com.alexvanyo.composelife.buildlogic.FormFactor
import com.alexvanyo.composelife.buildlogic.configureGradleManagedDevices
import com.android.build.api.dsl.KotlinMultiplatformAndroidDeviceTestCompilation
import kotlin.jvm.java

/*
 * Copyright 2025 The Android Open Source Project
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

import org.jetbrains.kotlin.gradle.ExperimentalWasmDsl

plugins {
    alias(libs.plugins.convention.kotlinMultiplatform)
    alias(libs.plugins.convention.androidLibrary)
    alias(libs.plugins.convention.detekt)
    alias(libs.plugins.convention.lean)
    alias(libs.plugins.gradleDependenciesSorter)
    alias(libs.plugins.metro)
}

lean {
    target = "Network:static"
    packageName = "com.alexvanyo.composelife.network"
    leanDependencies.addAll(":lean-external-deps", ":dispatchers", ":logging")
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/network/EngineFactoryWithConfigBlock.class",
        "com/alexvanyo/composelife/network/EngineFactoryWithConfigBlockKt.class",
        "com/alexvanyo/composelife/network/di/EngineFactoryBindings.class",
        "com/alexvanyo/composelife/network/di/EngineFactoryBindings\$Companion.class",
        "com/alexvanyo/composelife/network/di/EngineFactoryBindings\$Companion\$" +
            "ProvidesEngineFactoryWithConfigBlockMetroFactory.class",
        "com/alexvanyo/composelife/network/di/HttpClientLifecycle.class",
        "com/alexvanyo/composelife/network/di/HttpClientLifecycle\$DefaultImpls.class",
        "com/alexvanyo/composelife/network/di/NetworkBindings.class",
        "com/alexvanyo/composelife/network/di/NetworkBindings\$Companion.class",
        "com/alexvanyo/composelife/network/di/NetworkBindings\$Companion\$ProvidesHttpClientMetroFactory.class",
        "com/alexvanyo/composelife/network/di/NetworkBindings\$Companion\$" +
            "ProvidesHttpClientMetroFactory\$Companion.class",
        "com/alexvanyo/composelife/network/di/NetworkBindings\$Companion\$providesHttpClient\$1\$2\$1.class",
        "metro/hints/ComAlexvanyoComposelifeNetworkDiEngineFactoryBindingsDev_zacsweers_metro_AppScopeKt.class",
        "metro/hints/ComAlexvanyoComposelifeNetworkDiHttpClientLifecycleDev_zacsweers_metro_AppScopeKt.class",
        "metro/hints/ComAlexvanyoComposelifeNetworkDiNetworkBindingsDev_zacsweers_metro_AppScopeKt.class",
    )
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.network"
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
                api(libs.ktor.client.core)

                implementation(projects.dispatchers)
                implementation(projects.injectScopes)
                implementation(projects.logging)
                implementation(libs.ktor.client.logging)
            }
        }
        val jvmMain = create("jvmMain") {
            dependsOn(commonMain)
            dependencies {
                implementation(libs.ktor.client.okhttp)
                implementation(libs.slf4j.nop)
            }
        }
        val desktopMain = getByName("desktopMain") {
            dependsOn(jvmMain)
        }
        val androidMain = getByName("androidMain") {
            dependsOn(jvmMain)
        }
        val wasmJsMain = getByName("wasmJsMain") {
            dependencies {
                implementation(libs.ktor.client.js)
            }
        }
    }
}

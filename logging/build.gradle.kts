/*
 * Copyright 2024 The Android Open Source Project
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
    target = "Logging:static"
    packageName = "com.alexvanyo.composelife.logging"
    leanDependencies.add(":lean-external-deps")
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/logging/Logger.class",
        "com/alexvanyo/composelife/logging/Logger\$Companion.class",
        "com/alexvanyo/composelife/logging/Logger\$DefaultImpls.class",
        "com/alexvanyo/composelife/logging/LoggerKt.class",
        "com/alexvanyo/composelife/logging/NoOpLoggerKt.class",
        "com/alexvanyo/composelife/logging/SystemLogger.class",
        "com/alexvanyo/composelife/logging/SystemLoggerKt.class",
        "com/alexvanyo/composelife/logging/di/LoggerBindings.class",
        "com/alexvanyo/composelife/logging/di/LoggerBindings\$Companion.class",
        "com/alexvanyo/composelife/logging/di/LoggerBindings\$Companion\$ProvidesLoggerMetroFactory.class",
        "metro/hints/ComAlexvanyoComposelifeLoggingDiLoggerBindingsDev_zacsweers_metro_AppScopeKt.class",
    )
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.logging"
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
                implementation(libs.kermit)
            }
        }
    }
}

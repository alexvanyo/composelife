/*
 * Copyright 2026 The Android Open Source Project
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
    target = "Tracing:static"
    packageName = "com.alexvanyo.composelife.tracing"
    leanDependencies.addAll(":lean-external-deps", ":dispatchers")
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/tracing/AbstractTraceDriverFactory.class",
        "com/alexvanyo/composelife/tracing/CreateTraceDriver_desktopKt.class",
        "com/alexvanyo/composelife/tracing/DelicateTracingApi.class",
        "com/alexvanyo/composelife/tracing/ExperimentalContextPropagation.class",
        "com/alexvanyo/composelife/tracing/TracerKt.class",
        "com/alexvanyo/composelife/tracing/TracerKt\$instant\$1.class",
        "com/alexvanyo/composelife/tracing/Tracer_desktopKt.class",
        "com/alexvanyo/composelife/tracing/Tracer_desktopKt\$traceCoroutine\$1.class",
        "com/alexvanyo/composelife/tracing/" +
            "Tracer_desktopKt\$traceCoroutine\$\$inlined\$traceCoroutine\$default\$1.class",
    )
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.tracing"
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
                implementation(projects.dispatchers)
                implementation(projects.injectScopes)
            }
        }
        val jvmMain = create("jvmMain") {
            dependsOn(commonMain)
        }
        val androidMain = getByName("androidMain") {
            dependsOn(jvmMain)
            dependencies {
                api(libs.androidx.tracing)
                implementation(libs.androidx.tracing.wire)
            }
        }
        val desktopMain = getByName("desktopMain") {
            dependsOn(jvmMain)
            dependencies {
                api(libs.androidx.tracing)
                implementation(libs.androidx.tracing.wire)
            }
        }
        val wasmJsMain = getByName("wasmJsMain") {
            dependsOn(commonMain)
        }
    }
}


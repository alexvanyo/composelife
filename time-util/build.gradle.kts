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
    alias(libs.plugins.convention.androidLibraryCompose)
    alias(libs.plugins.convention.androidLibraryJacoco)
    alias(libs.plugins.convention.androidLibraryTesting)
    alias(libs.plugins.convention.detekt)
    alias(libs.plugins.convention.kotlinMultiplatformCompose)
    alias(libs.plugins.convention.lean)
    alias(libs.plugins.gradleDependenciesSorter)
}

lean {
    target = "TimeUtil:static"
    packageName = "com.alexvanyo.composelife.timeutil"
    leanDependencies.add(":lean-external-deps")
    kotlinBytecodeClassPaths.add("com/alexvanyo/composelife/timeutil/PeriodUntilKt.class")
    kotlinBytecodeClassPaths.add("com/alexvanyo/composelife/timeutil/PeriodUntilKt\$periodUntil\$2\$1.class")
    kotlinBytecodeClassPaths.add("com/alexvanyo/composelife/timeutil/PeriodUntilKt\$periodUntil\$4\$1.class")
    kotlinBytecodeClassPaths.add("com/alexvanyo/composelife/timeutil/PeriodUntilKt\$progressivePeriodUntil\$2\$1.class")
    kotlinBytecodeClassPaths.add("com/alexvanyo/composelife/timeutil/PeriodUntilKt\$progressivePeriodUntil\$4\$1.class")
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.timeutil"
        minSdk = 23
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
                implementation(libs.androidx.compose.runtime)
                implementation(libs.kotlinx.datetime)
            }
        }
        val commonTest = getByName("commonTest") {
            dependencies {
                implementation(libs.kotlinx.coroutines.test)
                implementation(libs.molecule)
                implementation(libs.turbine)
            }
        }
        val desktopTest by getting {
            dependencies {
                implementation(projects.leanTestFixtures)
                implementation(libs.kotlin.test)
            }
        }
    }
}

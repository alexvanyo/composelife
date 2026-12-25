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

plugins {
    alias(libs.plugins.convention.detekt)
    alias(libs.plugins.convention.kotlinMultiplatform)
    alias(libs.plugins.gradleDependenciesSorter)
}

kotlin {
    jvm()

    sourceSets {
        val jvmMain = getByName("jvmMain") {
            dependencies {
                implementation(kotlin("test"))
            }
        }
        val jvmTest = getByName("jvmTest") {
            dependencies {
                implementation(project.dependencies.platform(libs.androidx.compose.bom))
                implementation(libs.androidx.compose.runtime)
                implementation(libs.androidx.dataStore.core)
                implementation(libs.jetbrains.compose.foundation)
                implementation(libs.jetbrains.compose.ui)
                implementation(libs.kotlinx.coroutines.core)
            }
        }
    }
}

tasks.named<Test>("jvmTest") {
    inputs.files(
        rootProject.fileTree("jvm-lean") { exclude(".lake/**") },
        rootProject.fileTree("compose-jvm-lean") { exclude(".lake/**") },
        rootProject.file("script/jvm-bytecode2lean.py"),
        rootProject.file("script/lean-replay-audit.lean"),
    )
}

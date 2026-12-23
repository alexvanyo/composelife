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

composeCompiler {
    targetKotlinPlatforms.set(
        setOf(
            org.jetbrains.kotlin.gradle.plugin.KotlinPlatformType.androidJvm,
            org.jetbrains.kotlin.gradle.plugin.KotlinPlatformType.jvm,
            org.jetbrains.kotlin.gradle.plugin.KotlinPlatformType.wasm,
        ),
    )
}

lean {
    target = "SessionValue:static"
    packageName = "com.alexvanyo.composelife.sessionvalue"
    leanDependencies.addAll(":lean-external-deps", ":serialization")
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.class",
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt\$rememberAsyncSessionValueHolder\$1\$1.class",
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt\$rememberAsyncSessionValueHolder\$1\$1\$2.class",
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl.class",
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl\$Companion.class",
        "com/alexvanyo/composelife/sessionvalue/" +
            "SessionValueHolderImpl\$Companion\$serializer\$\$inlined\$SurrogatingSerializer\$1.class",
        "com/alexvanyo/composelife/sessionvalue/MappedSessionValueHolder.class",
        "com/alexvanyo/composelife/sessionvalue/SessionValueSaverKt.class",
        "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo\$Active.class",
        "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo\$Inactive.class",
        "com/alexvanyo/composelife/sessionvalue/SessionValue.class",
        "com/alexvanyo/composelife/sessionvalue/SessionValue\$Companion.class",
        "com/alexvanyo/composelife/sessionvalue/SessionValue\$\$serializer.class",
        "com/alexvanyo/composelife/sessionvalue/SessionValueState.class",
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl\$Surrogate.class",
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl\$Surrogate\$Companion.class",
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl\$Surrogate\$\$serializer.class",
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolder.class",
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolder\$DefaultImpls.class",
    )
    entries {
        register("sessionValue") {
            leanFile = "SessionValue/Basic.lean"
        }
        register("sessionValueState") {
            leanFile = "SessionValue/StateMachine.lean"
        }
    }
}

kotlin {

    android {
        namespace = "com.alexvanyo.composelife.sessionvalue"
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
                api(libs.kotlinx.serialization.core)
            }
        }
        val jbMain = create("jbMain") {
            dependsOn(commonMain)
            dependencies {
                api(libs.androidx.compose.runtime)
                api(libs.androidx.compose.runtime.saveable)

                implementation(projects.serialization)
            }
        }
        val androidMain = getByName("androidMain") {
            dependsOn(jbMain)
        }
        val desktopMain = getByName("desktopMain") {
            dependsOn(jbMain)
            dependencies {
                implementation(compose.desktop.currentOs)
            }
        }
        val wasmJsMain = getByName("wasmJsMain") {
            dependsOn(jbMain)
        }
        val commonTest = getByName("commonTest") {
            dependencies {
                implementation(kotlin("test"))
            }
        }
        val jbTest = create("jbTest") {
            dependsOn(commonTest)
            dependencies {
                implementation(projects.injectTest)
                implementation(projects.kmpAndroidRunner)
                implementation(projects.kmpStateRestorationTester)
                implementation(projects.testActivity)
                implementation(libs.jetbrains.compose.uiTest)
                implementation(libs.kotlinx.coroutines.test)
                implementation(libs.kotlinx.io.core)
                implementation(libs.kotlinx.serialization.json)
                implementation(libs.molecule)
                implementation(libs.turbine)
            }
        }
        val desktopTest = getByName("desktopTest") {
            dependsOn(jbTest)
            dependencies {
                implementation(projects.leanTestFixtures)
            }
        }
        val androidSharedTest = getByName("androidSharedTest") {
            dependsOn(jbTest)
            dependencies {
                implementation(libs.androidx.compose.ui)
            }
        }
        val wasmJsTest = getByName("wasmJsTest") {
            dependsOn(jbTest)
            dependencies {
                implementation(libs.jetbrains.compose.ui)
            }
        }
    }
}

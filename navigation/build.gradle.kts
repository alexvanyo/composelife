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
    kotlin("plugin.serialization") version libs.versions.kotlin
    alias(libs.plugins.gradleDependenciesSorter)
}

lean {
    target = "Navigation:static"
    packageName = "com.alexvanyo.composelife.navigation"
    leanDependencies.addAll(":lean-external-deps", ":serialization", ":ui-common")
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/navigation/BackstackNavigationKt.class",
        "com/alexvanyo/composelife/navigation/BackstackEntry.class",
        "com/alexvanyo/composelife/navigation/BackstackEntry\$iterator\$1.class",
        "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt.class",
        "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt\$rememberMutableBackstackNavigationController\$2\$1.class",
        "com/alexvanyo/composelife/navigation/BackstackStateKt.class",
        "com/alexvanyo/composelife/navigation/BackstackStateKt\$BackstackMapSerializer\$\$inlined\$SurrogatingSerializer\$1.class",
        "com/alexvanyo/composelife/navigation3/scene/SceneStrategy.class",
        "com/alexvanyo/composelife/navigation3/scene/SceneStrategyScope.class",
        "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene.class",
        "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy.class",
        "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneKt.class",
        "com/alexvanyo/composelife/navigation3/scene/SceneState.class",
        "com/alexvanyo/composelife/navigation3/scene/SceneStateKt.class",
        "com/alexvanyo/composelife/navigation3/scene/BackStackAwareLifecycleNavEntryDecoratorKt.class",
        "com/alexvanyo/composelife/navigation3/scene/ComposableSingletons\$SceneSetupNavEntryDecoratorKt.class",
        "com/alexvanyo/composelife/navigation3/scene/ComposableSingletons\$SharedEntryInSceneNavEntryDecoratorKt.class",
        "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator.class",
        "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecoratorKt.class",
        "com/alexvanyo/composelife/navigation3/scene/SharedEntryInSceneNavEntryDecorator.class",
        "com/alexvanyo/composelife/navigation3/scene/SharedEntryInSceneNavEntryDecoratorKt.class",
        "com/alexvanyo/composelife/navigation/DecoratedNavEntriesKt.class",
        "com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator.class",
        "com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecoratorKt.class",
        "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate.class",
        "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate\$Companion.class",
        "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate\$\$serializer.class",
        "com/alexvanyo/composelife/navigation/ValueAsSurrogate.class",
        "com/alexvanyo/composelife/navigation/ValueAsSurrogate\$Companion.class",
        "com/alexvanyo/composelife/navigation/ValueAsSurrogate\$\$serializer.class",
        "com/alexvanyo/composelife/navigation/NavigationStateKt.class",
        "com/alexvanyo/composelife/navigation/BrowserHistory_desktopKt.class",
        "com/alexvanyo/composelife/navigation/NavDisplayKt.class",
        "com/alexvanyo/composelife/navigation/NavDisplayKt\$MaterialPredictiveNavDisplay\$1\$1\$2\$1\$1.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$MaterialPredictiveNavDisplay\$lambda\$0\$\$inlined\$compareByDescending\$1.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$MaterialPredictiveNavDisplay\$lambda\$0\$\$inlined\$compareByDescending\$2.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$MaterialPredictiveNavDisplay\$lambda\$0\$0\$\$inlined\$animateDp\$1.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$MaterialPredictiveNavDisplay\$lambda\$0\$0\$\$inlined\$animateDp\$2.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$MaterialPredictiveNavDisplay\$lambda\$0\$0\$\$inlined\$animateDp\$3.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$MaterialPredictiveNavDisplay\$lambda\$0\$0\$\$inlined\$animateDp\$4.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$MaterialPredictiveNavDisplay\$lambda\$0\$0\$\$inlined\$animateDp\$5.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$MaterialPredictiveNavDisplay\$lambda\$0\$0\$\$inlined\$animateDp\$6.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$MaterialPredictiveNavDisplay\$lambda\$0\$0\$\$inlined\$animateFloat\$1.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$MaterialPredictiveNavDisplay\$lambda\$0\$0\$\$inlined\$animateFloat\$2.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$MaterialPredictiveNavDisplay\$lambda\$0\$0\$\$inlined\$animateFloat\$3.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$MaterialPredictiveNavDisplay\$lambda\$0\$0\$\$inlined\$animateFloat\$4.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$MaterialPredictiveNavDisplay\$lambda\$0\$0\$\$inlined\$animateFloat\$5.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$MaterialPredictiveNavDisplay\$lambda\$0\$0\$\$inlined\$animateFloat\$6.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$MaterialPredictiveNavDisplay\$lambda\$0\$0\$\$inlined\$animateFloat\$7.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$MaterialPredictiveNavDisplay\$lambda\$0\$0\$\$inlined\$animateFloat\$8.class",
        "com/alexvanyo/composelife/navigation/NavDisplayKt\$rememberNavDisplayState\$3.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$rememberNavDisplayState\$lambda\$8\$0\$\$inlined\$onDispose\$1.class",
        "com/alexvanyo/composelife/navigation/" +
            "NavDisplayKt\$rememberNavDisplayState\$lambda\$9\$0\$\$inlined\$onDispose\$1.class",
    )
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.navigation"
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
                api(libs.androidx.navigation3.runtime)

                implementation(projects.serialization)
                implementation(projects.uiCommon)
                implementation(libs.androidx.collection)
                implementation(libs.androidx.compose.runtime)
                implementation(libs.androidx.compose.runtime.retain)
                implementation(libs.androidx.compose.runtime.saveable)
                implementation(libs.kotlinx.coroutines.core)
                implementation(libs.kotlinx.serialization.json)
            }
        }
        val jbMain = create("jbMain") {
            dependsOn(commonMain)
            dependencies {
                api(libs.jetbrains.compose.animation)
                api(libs.jetbrains.compose.ui)
                api(libs.jetbrains.navigation3.ui)

                implementation(libs.androidx.lifecycle.runtime.compose)
                implementation(libs.jetbrains.compose.foundation)
                implementation(libs.jetbrains.navigationEvent.compose)
            }
        }
        val desktopMain = getByName("desktopMain") {
            dependsOn(jbMain)
            dependencies {
                implementation(compose.desktop.currentOs)
            }
        }
        val androidMain = getByName("androidMain") {
            dependsOn(jbMain)
            dependencies {
                implementation(libs.androidx.compose.animation)
                implementation(libs.androidx.compose.ui)
                implementation(libs.androidx.core)
                implementation(libs.androidx.navigation3.ui)
                implementation(libs.androidx.tracing)
                implementation(libs.kotlinx.coroutines.android)
            }
        }
        val wasmJsMain = getByName("wasmJsMain") {
            dependsOn(jbMain)
            dependencies {
                api(libs.kotlinx.browser)
            }
        }
        val commonTest = getByName("commonTest") {
            dependencies {
                implementation(projects.injectTest)
                implementation(projects.kmpAndroidRunner)
                implementation(projects.kmpStateRestorationTester)
                implementation(libs.kotlinx.coroutines.test)
            }
        }
        val jbTest = create("jbTest") {
            dependsOn(commonTest)
            dependencies {
                implementation(libs.jetbrains.compose.foundation)
                implementation(libs.jetbrains.compose.uiTest)
            }
        }
        val desktopTest = getByName("desktopTest") {
            dependsOn(jbTest)
            dependencies {
                implementation(projects.leanTestFixtures)
                implementation(libs.kotlin.test)
            }
        }
        val androidSharedTest = getByName("androidSharedTest") {
            dependsOn(jbTest)
            dependencies {
                implementation(projects.testActivity)
                implementation(libs.androidx.compose.uiTest)
                implementation(libs.androidx.test.core)
                implementation(libs.androidx.test.espresso)
            }
        }
        val wasmJsTest = getByName("wasmJsTest") {
            dependsOn(jbTest)
        }
    }
}

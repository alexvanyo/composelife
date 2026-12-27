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
    target = "InjectScopes:static"
    packageName = "com.alexvanyo.composelife.scopes"
    leanDependencies.add(":lean-external-deps")
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/scopes/ApplicationGraph.class",
        "com/alexvanyo/composelife/scopes/ApplicationGraphArguments.class",
        "com/alexvanyo/composelife/scopes/DesktopUiBindings.class",
        "com/alexvanyo/composelife/scopes/DesktopUiBindings\$Companion.class",
        "com/alexvanyo/composelife/scopes/DesktopUiBindings\$Companion\$BindClipboardMetroFactory.class",
        "com/alexvanyo/composelife/scopes/DesktopUiBindings\$Companion\$BindClipboardMetroFactory\$Companion.class",
        "com/alexvanyo/composelife/scopes/DesktopUiBindings\$Companion\$BindWindowStateMetroFactory.class",
        "com/alexvanyo/composelife/scopes/DesktopUiBindings\$Companion\$BindWindowStateMetroFactory\$Companion.class",
        "com/alexvanyo/composelife/scopes/UiGraph.class",
        "com/alexvanyo/composelife/scopes/UiGraphArguments.class",
        "com/alexvanyo/composelife/scopes/UiScope.class",
        "metro/hints/ComAlexvanyoComposelifeScopesDesktopUiBindingsCom_alexvanyo_composelife_scopes_UiScopeKt.class",
    )
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.kotlininjectscopes"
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
        val commonMain = getByName("commonMain")
        val jbMain = create("jbMain") {
            dependsOn(commonMain)
            dependencies {
                implementation(libs.jetbrains.compose.ui)
            }
        }
        val desktopMain = getByName("desktopMain") {
            dependsOn(jbMain)
        }
        val androidMain = getByName("androidMain") {
            dependsOn(jbMain)
            dependencies {
                implementation(libs.androidx.activityCompose)
            }
        }
        val wasmJsMain = getByName("wasmJsMain") {
            dependsOn(jbMain)
            dependencies {
                implementation(libs.kotlinx.browser)
            }
        }
    }
}

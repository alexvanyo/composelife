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

import dev.zacsweers.metro.gradle.DiagnosticSeverity
import org.jetbrains.compose.desktop.application.dsl.TargetFormat

plugins {
    alias(libs.plugins.convention.kotlinMultiplatform)
    alias(libs.plugins.convention.dependencyGuard)
    alias(libs.plugins.convention.detekt)
    alias(libs.plugins.convention.kotlinMultiplatformCompose)
    alias(libs.plugins.convention.lean)
    alias(libs.plugins.gradleDependenciesSorter)
    alias(libs.plugins.ksp)
    alias(libs.plugins.metro)
}

lean {
    target = "DesktopApp:static"
    packageName = "com.alexvanyo.composelife"
    leanDependencies.addAll(
        ":lean-external-deps",
        ":clock",
        ":random",
        ":dispatchers",
        ":logging",
        ":tracing",
        ":inject-scopes",
        ":filesystem",
        ":network",
        ":image-loader",
        ":geometry",
        ":session-value",
        ":resource-state",
        ":database",
        ":updatable",
        ":data",
        ":navigation",
        ":preferences",
        ":algorithm",
        ":ui-common",
        ":ui-mobile",
        ":ui-cells",
        ":ui-settings",
        ":ui-app",
    )
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/MainKt.class",
        "com/alexvanyo/composelife/ComposableSingletons\$MainKt.class",
        "com/alexvanyo/composelife/ComposableSingletons\$MainKt\$lambda\$-1161379260\$1\$2\$1.class",
        "com/alexvanyo/composelife/ComposableSingletons\$MainKt\$lambda\$-1161379260\$1\$2\$1\$1.class",
        "com/alexvanyo/composelife/ComposableSingletons\$MainKt\$lambda\$-1161379260\$1\$2\$1\$1\$1\$1.class",
        "com/alexvanyo/composelife/ComposableSingletons\$MainKt\$lambda\$-1161379260\$1\$3\$1\$1\$2\$1.class",
        "com/alexvanyo/composelife/ComposableSingletons\$MainKt\$lambda\$-1161379260\$1\$3\$1\$1\$2\$1\$1.class",
        "com/alexvanyo/composelife/ComposableSingletons\$MainKt\$lambda\$-1161379260\$1\$3\$1\$1\$2\$1\$1\$1\$1.class",
        "com/alexvanyo/composelife/ComposableSingletons\$MainKt\$lambda\$-1161379260\$1\$3\$navigationEventDispatcherOwner\$1\$1.class",
        "com/alexvanyo/composelife/ComposableSingletons\$MainKt\$lambda\$-1161379260\$1\$currentExitApplication\$2\$1.class",
        "com/alexvanyo/composelife/ComposableSingletons\$MainKt\$lambda\$-1161379260\$1\$3\$1\$1\$uiGraph\$1\$1.class",
        "com/alexvanyo/composelife/ComposableSingletons\$MainKt\$lambda\$-1161379260\$1\$applicationGraph\$1\$1.class",
        "com/alexvanyo/composelife/" +
            "ComposableSingletons\$MainKt\$_get_lambda__1161379260_\$lambda\$0\$1\$0\$\$inlined\$onDispose\$1.class",
        "com/alexvanyo/composelife/" +
            "ComposableSingletons\$MainKt\$_get_lambda__1161379260_\$lambda\$0\$5\$1\$0\$1\$0\$\$inlined\$onDispose\$1.class",
        "com/alexvanyo/composelife/DesktopApplicationGraph\$Companion.class",
        "com/alexvanyo/composelife/DesktopApplicationGraph\$DefaultImpls.class",
        "com/alexvanyo/composelife/DesktopApplicationGraph\$Factory\$Impl.class",
        "com/alexvanyo/composelife/DesktopApplicationGraph\$Impl.class",
        "com/alexvanyo/composelife/DesktopApplicationGraph\$Impl\$DesktopUiGraphImpl.class",
        "com/alexvanyo/composelife/" +
            "DesktopApplicationGraph\$Impl\$DesktopUiGraphImpl\$UiWithLoadedPreferencesGraphImpl.class",
        "com/alexvanyo/composelife/DesktopUiGraph\$DefaultImpls.class",
    )
}

metro {
    @OptIn(dev.zacsweers.metro.gradle.ExperimentalMetroGradleApi::class)
    enableRuntimeTracing.set(true)
    @OptIn(dev.zacsweers.metro.gradle.DelicateMetroGradleApi::class, dev.zacsweers.metro.gradle.RequiresIdeSupport::class)
    enableTopLevelFunctionInjection = true
    unusedGraphInputsSeverity = DiagnosticSeverity.NONE
}

kotlin {
    jvm("desktop")

    sourceSets {
        val commonMain = getByName("commonMain") {
            dependencies {
                implementation(projects.filesystem)
                implementation(projects.imageLoader)
                implementation(projects.injectScopes)
                implementation(projects.logging)
                implementation(projects.network)
                implementation(projects.tracing)
                implementation(projects.uiApp)
                implementation(projects.uiMobile)
                implementation(libs.androidx.compose.runtime)
                implementation(libs.kotlinx.serialization.core)
            }
        }
        val desktopMain = getByName("desktopMain") {
            configurations["kspDesktop"].dependencies.addAll(listOf(
                projects.sealedEnum.ksp,
            ))
            dependencies {
                implementation(compose.desktop.currentOs)
                implementation(libs.kotlinx.coroutines.swing)
                implementation(libs.sqldelight.sqliteDriver)
            }
        }
        val commonTest = getByName("commonTest") {
            dependencies {
                implementation(projects.databaseTestFixtures)
                implementation(projects.dispatchersTestFixtures)
                implementation(projects.patterns)
                implementation(projects.preferencesTestFixtures)
            }
        }
        val desktopTest = getByName("desktopTest") {
            dependencies {
                implementation(projects.leanTestFixtures)
                implementation(libs.kotlin.test.junit)
            }
        }
    }
}

compose.desktop {
    application {
        mainClass = "com.alexvanyo.composelife.MainKt"
        buildTypes.release.proguard {
            version = libs.versions.proguard
            configurationFiles.from("proguard-rules.pro")
        }
        nativeDistributions {
            targetFormats(TargetFormat.Deb, TargetFormat.Msi, TargetFormat.Dmg)
            packageName = "ComposeLife"
            modules("java.sql")

            linux {
                iconFile.set(file("icon.png"))
            }
            windows {
                iconFile.set(file("icon.ico"))
            }
            macOS {
                iconFile.set(file("icon.icns"))
            }
        }
    }
}

tasks.withType<JavaExec>().named { it == "run" }.configureEach {
    systemProperty("debug", "true")
}

dependencyGuard {
    configuration("desktopRuntimeClasspath")
}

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
import org.jetbrains.kotlin.gradle.ExperimentalWasmDsl

plugins {
    alias(libs.plugins.convention.kotlinMultiplatform)
    alias(libs.plugins.convention.androidLibrary)
    alias(libs.plugins.convention.detekt)
    alias(libs.plugins.convention.kotlinMultiplatformCompose)
    alias(libs.plugins.convention.lean)
    alias(libs.plugins.gradleDependenciesSorter)
    alias(libs.plugins.metro)
}

lean {
    target = "FileSystem:static"
    packageName = "com.alexvanyo.composelife.filesystem"
    leanDependencies.addAll(":lean-external-deps", ":dispatchers")
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/filesystem/AsyncFileSystem\$DefaultImpls.class",
        "com/alexvanyo/composelife/filesystem/AsyncFileSystem.class",
        "com/alexvanyo/composelife/filesystem/" +
            "OkioAsyncFileSystem\$MetroContributionToDevzacsweersmetroappScopeocf15\$DefaultImpls.class",
        "com/alexvanyo/composelife/filesystem/" +
            "OkioAsyncFileSystem\$MetroContributionToDevzacsweersmetroappScopeocf15.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$MetroFactory\$Companion.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$MetroFactory.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$appendingSink\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$atomicMove\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$canonicalize\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$copy\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$createDirectories\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$createDirectory\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$createSymlink\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$delete\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$deleteRecursively\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$exists\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$list\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$listOrNull\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$listRecursively\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$metadata\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$metadataOrNull\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$openReadOnly\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$openReadWrite\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$openZip\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$read\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$sink\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$source\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem\$write\$2.class",
        "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem.class",
        "com/alexvanyo/composelife/filesystem/PersistedDataPath.class",
        "com/alexvanyo/composelife/filesystem/di/" +
            "FileSystemBindings\$Companion\$ProvidesFileSystemMetroFactory.class",
        "com/alexvanyo/composelife/filesystem/di/FileSystemBindings\$Companion.class",
        "com/alexvanyo/composelife/filesystem/di/FileSystemBindings.class",
        "com/alexvanyo/composelife/filesystem/di/" +
            "PersistedDataPathBindings\$Companion\$ProvidesPersistedDataPathMetroFactory.class",
        "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings\$Companion.class",
        "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings.class",
        "metro/hints/" +
            "ComAlexvanyoComposelifeFilesystemDiFileSystemBindingsDev_zacsweers_metro_AppScopeKt.class",
        "metro/hints/" +
            "ComAlexvanyoComposelifeFilesystemDiPersistedDataPathBindingsDev_zacsweers_metro_AppScopeKt.class",
        "metro/hints/" +
            "ComAlexvanyoComposelifeFilesystemOkioAsyncFileSystemDev_zacsweers_metro_AppScopeKt.class",
    )
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.filesystem"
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
                api(libs.okio)

                implementation(projects.dispatchers)
                implementation(projects.injectScopes)
                implementation(libs.androidx.compose.runtime)
                implementation(libs.kotlinx.coroutines.core)
                implementation(libs.kotlinx.datetime)
            }
        }
        val jvmMain = create("jvmMain") {
            dependsOn(commonMain)
        }
        val desktopMain = getByName("desktopMain") {
            dependsOn(jvmMain)
        }
        val androidMain = getByName("androidMain") {
            dependsOn(jvmMain)
        }
        val wasmJsMain = getByName("wasmJsMain") {
            dependencies {
                implementation(libs.jetbrains.compose.ui)
                implementation(libs.kotlinx.browser)
                implementation(libs.okio.fakefilesystem)
            }
        }
        val wasmJsTest = getByName("wasmJsTest") {
            dependencies {
                implementation(projects.dispatchersTestFixtures)
                implementation(kotlin("test"))
                implementation(libs.jetbrains.compose.ui)
                implementation(libs.kotlinx.browser)
                implementation(libs.kotlinx.coroutines.test)
            }
        }
    }
}

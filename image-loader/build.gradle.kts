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

plugins {
    alias(libs.plugins.convention.kotlinMultiplatform)
    alias(libs.plugins.convention.androidLibrary)
    alias(libs.plugins.convention.detekt)
    alias(libs.plugins.convention.lean)
    alias(libs.plugins.gradleDependenciesSorter)
    alias(libs.plugins.metro)
}

lean {
    target = "ImageLoader:static"
    packageName = "com.alexvanyo.composelife.imageloader"
    leanDependencies.addAll(":lean-external-deps", ":dispatchers", ":filesystem", ":updatable")
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/imageloader/di/FetcherFactoryWithType.class",
        "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings\$Companion\$providesImageLoader\$1.class",
        "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings\$Companion\$providesImageLoader\$2.class",
        "com/alexvanyo/composelife/imageloader/di/" +
            "ImageLoaderBindings\$Companion\$ProvidesImageLoaderMetroFactory\$Companion.class",
        "com/alexvanyo/composelife/imageloader/di/" +
            "ImageLoaderBindings\$Companion\$ProvidesImageLoaderMetroFactory.class",
        "com/alexvanyo/composelife/imageloader/di/" +
            "ImageLoaderBindings\$Companion\$ProvidesMemoryCacheMetroFactory\$Companion.class",
        "com/alexvanyo/composelife/imageloader/di/" +
            "ImageLoaderBindings\$Companion\$ProvidesMemoryCacheMetroFactory.class",
        "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings\$Companion.class",
        "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings.class",
        "com/alexvanyo/composelife/imageloader/di/" +
            "ImageLoaderDiskCacheBindings\$Companion\$ProvidesDiskCacheMetroFactory\$Companion.class",
        "com/alexvanyo/composelife/imageloader/di/" +
            "ImageLoaderDiskCacheBindings\$Companion\$ProvidesDiskCacheMetroFactory.class",
        "com/alexvanyo/composelife/imageloader/di/" +
            "ImageLoaderDiskCacheBindings\$Companion\$providesDiskCacheShutdownIntoUpdatable\$1\$update\$1.class",
        "com/alexvanyo/composelife/imageloader/di/" +
            "ImageLoaderDiskCacheBindings\$Companion\$providesDiskCacheShutdownIntoUpdatable\$1\$update\$2.class",
        "com/alexvanyo/composelife/imageloader/di/" +
            "ImageLoaderDiskCacheBindings\$Companion\$providesDiskCacheShutdownIntoUpdatable\$1.class",
        "com/alexvanyo/composelife/imageloader/di/" +
            "ImageLoaderDiskCacheBindings\$Companion\$" +
            "ProvidesDiskCacheShutdownIntoUpdatableMetroFactory\$Companion.class",
        "com/alexvanyo/composelife/imageloader/di/" +
            "ImageLoaderDiskCacheBindings\$Companion\$ProvidesDiskCacheShutdownIntoUpdatableMetroFactory.class",
        "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings\$Companion.class",
        "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings.class",
        "com/alexvanyo/composelife/imageloader/di/ImageLoaderFetcherFactoryBindings\$DefaultImpls.class",
        "com/alexvanyo/composelife/imageloader/di/ImageLoaderFetcherFactoryBindings.class",
        "com/alexvanyo/composelife/imageloader/di/ImageLoaderFetcherFactoryBindingsKt.class",
        "com/alexvanyo/composelife/imageloader/di/ImageLoaderKeyerBindings\$DefaultImpls.class",
        "com/alexvanyo/composelife/imageloader/di/ImageLoaderKeyerBindings.class",
        "com/alexvanyo/composelife/imageloader/di/ImageLoaderKeyerBindingsKt.class",
        "com/alexvanyo/composelife/imageloader/di/ImageLoaderLifecycle\$DefaultImpls.class",
        "com/alexvanyo/composelife/imageloader/di/ImageLoaderLifecycle.class",
        "com/alexvanyo/composelife/imageloader/di/KeyerWithType.class",
        "com/alexvanyo/composelife/imageloader/di/" +
            "PlatformContextBindings\$Companion\$ProvidesPlatformContextMetroFactory.class",
        "com/alexvanyo/composelife/imageloader/di/PlatformContextBindings\$Companion.class",
        "com/alexvanyo/composelife/imageloader/di/PlatformContextBindings.class",
        "metro/hints/" +
            "ComAlexvanyoComposelifeImageloaderDiImageLoaderBindingsDev_zacsweers_metro_AppScopeKt.class",
        "metro/hints/" +
            "ComAlexvanyoComposelifeImageloaderDiImageLoaderDiskCacheBindingsDev_zacsweers_metro_AppScopeKt.class",
        "metro/hints/" +
            "ComAlexvanyoComposelifeImageloaderDiImageLoaderFetcherFactoryBindingsDev_zacsweers_metro_AppScopeKt.class",
        "metro/hints/" +
            "ComAlexvanyoComposelifeImageloaderDiImageLoaderKeyerBindingsDev_zacsweers_metro_AppScopeKt.class",
        "metro/hints/" +
            "ComAlexvanyoComposelifeImageloaderDiImageLoaderLifecycleDev_zacsweers_metro_AppScopeKt.class",
        "metro/hints/" +
            "ComAlexvanyoComposelifeImageloaderDiPlatformContextBindingsDev_zacsweers_metro_AppScopeKt.class",
    )
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.imageloader"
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
                api(libs.coil.core)

                implementation(projects.dispatchers)
                implementation(projects.filesystem)
                implementation(projects.injectScopes)
                implementation(projects.updatable)
            }
        }
        val nonAndroidMain = create("nonAndroidMain") {
            dependsOn(commonMain)
        }
        val desktopMain = getByName("desktopMain") {
            dependsOn(nonAndroidMain)
        }
        val wasmJsMain = getByName("wasmJsMain") {
            dependsOn(nonAndroidMain)
        }
    }
}

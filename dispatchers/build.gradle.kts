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
    target = "Dispatchers:static"
    packageName = "com.alexvanyo.composelife.dispatchers"
    leanDependencies.add(":lean-external-deps")
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers.class",
        "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers.class",
        "com/alexvanyo/composelife/dispatchers/" +
            "DefaultComposeLifeDispatchers\$MetroContributionToDevzacsweersmetroappScopeocf15.class",
        "com/alexvanyo/composelife/dispatchers/" +
            "DefaultComposeLifeDispatchers\$MetroContributionToDevzacsweersmetroappScopeocf15" +
            "\$DefaultImpls.class",
        "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers\$MetroFactory.class",
        "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers\$MetroFactory\$Companion.class",
        "metro/hints/" +
            "ComAlexvanyoComposelifeDispatchersDefaultComposeLifeDispatchersDev_zacsweers_metro_AppScopeKt.class",
    )
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.dispatchers"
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
                api(libs.kotlinx.coroutines.core)

                implementation(projects.injectScopes)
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
            dependencies {
                api(libs.kotlinx.coroutines.android)
            }
        }
    }
}

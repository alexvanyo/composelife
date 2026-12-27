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
    alias(libs.plugins.wire)
    alias(libs.plugins.gradleDependenciesSorter)
}

lean {
    target = "PreferencesProto:static"
    packageName = "com.alexvanyo.composelife.preferences.proto"
    leanDependencies.add(":lean-external-deps")
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/preferences/proto/AlgorithmProto.class",
        "com/alexvanyo/composelife/preferences/proto/AlgorithmProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/AlgorithmProto\$Companion\$ADAPTER\$1.class",
        "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto.class",
        "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto\$Companion\$ADAPTER\$1.class",
        "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto.class",
        "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto\$Companion\$ADAPTER\$1.class",
        "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto.class",
        "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto\$Companion\$ADAPTER\$1.class",
        "com/alexvanyo/composelife/preferences/proto/PreferencesProto.class",
        "com/alexvanyo/composelife/preferences/proto/PreferencesProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/PreferencesProto\$Companion\$ADAPTER\$1.class",
        "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto.class",
        "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto\$Companion\$ADAPTER\$1.class",
        "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto.class",
        "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto\$Companion\$ADAPTER\$1.class",
        "com/alexvanyo/composelife/preferences/proto/ToolConfigProto.class",
        "com/alexvanyo/composelife/preferences/proto/ToolConfigProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/ToolConfigProto\$Companion\$ADAPTER\$1.class",
        "com/alexvanyo/composelife/preferences/proto/UUIDProto.class",
        "com/alexvanyo/composelife/preferences/proto/UUIDProto\$Companion.class",
        "com/alexvanyo/composelife/preferences/proto/UUIDProto\$Companion\$ADAPTER\$1.class",
    )
}

wire {
    sourcePath {
        srcDir(files("src/commonMain/proto"))
    }
    kotlin {}
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.preferencesproto"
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
                api(libs.wire.runtime)
            }
        }
    }
}

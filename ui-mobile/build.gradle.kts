/*
 * Copyright 2023 The Android Open Source Project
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
    alias(libs.plugins.convention.androidLibraryKsp)
    alias(libs.plugins.convention.androidLibraryTesting)
    alias(libs.plugins.convention.detekt)
    alias(libs.plugins.convention.kotlinMultiplatformCompose)
    alias(libs.plugins.convention.lean)
    alias(libs.plugins.gradleDependenciesSorter)
}

lean {
    target = "UiMobile:static"
    packageName = "com.alexvanyo.composelife.ui.mobile.component"
    leanDependencies.addAll(
        ":lean-external-deps",
        ":navigation",
        ":parameterized-string",
        ":preferences",
        ":resource-state",
        ":session-value",
        ":ui-common",
    )
    kotlinBytecodeClassPaths.addAll(
        "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons\$EditableSliderKt.class",
        "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons\$LabeledSliderKt.class",
        "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons\$ListDetailSceneStrategyKt.class",
        "com/alexvanyo/composelife/ui/mobile/component/ContinuousDraggableAnchors.class",
        "com/alexvanyo/composelife/ui/mobile/component/DialogScene.class",
        "com/alexvanyo/composelife/ui/mobile/component/DialogSceneStrategy.class",
        "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt.class",
        "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt\$EditableSlider\$2\$1.class",
        "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt\$EditableSlider\$3\$1\$1.class",
        "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt\$rememberEditableSliderState\$1\$1.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "EditableSliderKt\$rememberEditableSliderState\$1\$1\$2.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "EditableSliderKt\$rememberEditableSliderState\$editableSliderState\$1\$1.class",
        "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt.class",
        "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt\$IdentitySliderBijection\$1.class",
        "com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt.class",
        "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScene.class",
        "com/alexvanyo/composelife/ui/mobile/component/ListDetailSceneStrategy.class",
        "com/alexvanyo/composelife/ui/mobile/component/PlatformSlider_nonAndroidKt.class",
        "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.class",
        "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme.class",
        "com/alexvanyo/composelife/ui/mobile/ThemeKt.class",
        "com/alexvanyo/composelife/ui/mobile/Theme_nonAndroidKt.class",
        // Wave 4C: SealedEnumMeasurePolicy impl
        "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt\$ListDetailPaneScaffold\$1\$2\$1.class",
        // Wave 6: ListDetailPaneScaffold full closure
        "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "ListDetailPaneScaffoldKt\$ListDetailPaneScaffold\$lambda\$6\$\$inlined\$Layout\$1.class",
        "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffold_desktopKt.class",
        "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons\$ListDetailPaneScaffoldKt.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "ComposableSingletons\$ListDetailPaneScaffoldKt\$_get_lambda__1041211975_\$lambda\$0" +
            "\$\$inlined\$animateDp\$1.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "ComposableSingletons\$ListDetailPaneScaffoldKt\$_get_lambda__1041211975_\$lambda\$0" +
            "\$\$inlined\$animateDp\$2.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "ComposableSingletons\$ListDetailPaneScaffoldKt\$_get_lambda__1041211975_\$lambda\$0" +
            "\$\$inlined\$animateDp\$3.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "ComposableSingletons\$ListDetailPaneScaffoldKt\$_get_lambda__1041211975_\$lambda\$0" +
            "\$\$inlined\$animateDp\$4.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "ComposableSingletons\$ListDetailPaneScaffoldKt\$_get_lambda__1041211975_\$lambda\$0" +
            "\$\$inlined\$animateDp\$5.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "ComposableSingletons\$ListDetailPaneScaffoldKt\$_get_lambda__1041211975_\$lambda\$0" +
            "\$\$inlined\$animateDp\$6.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "ComposableSingletons\$ListDetailPaneScaffoldKt\$_get_lambda__1041211975_\$lambda\$0" +
            "\$\$inlined\$animateFloat\$1.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "ComposableSingletons\$ListDetailPaneScaffoldKt\$_get_lambda__1041211975_\$lambda\$0" +
            "\$\$inlined\$animateFloat\$2.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "ComposableSingletons\$ListDetailPaneScaffoldKt\$_get_lambda__1041211975_\$lambda\$0" +
            "\$\$inlined\$animateFloat\$3.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "ComposableSingletons\$ListDetailPaneScaffoldKt\$_get_lambda__1041211975_\$lambda\$0" +
            "\$\$inlined\$animateFloat\$4.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "ComposableSingletons\$ListDetailPaneScaffoldKt\$_get_lambda__1041211975_\$lambda\$0" +
            "\$\$inlined\$animateFloat\$5.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "ComposableSingletons\$ListDetailPaneScaffoldKt\$_get_lambda__1041211975_\$lambda\$0" +
            "\$\$inlined\$animateFloat\$6.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "ComposableSingletons\$ListDetailPaneScaffoldKt\$_get_lambda__1041211975_\$lambda\$0" +
            "\$\$inlined\$animateFloat\$7.class",
        "com/alexvanyo/composelife/ui/mobile/component/" +
            "ComposableSingletons\$ListDetailPaneScaffoldKt\$_get_lambda__1041211975_\$lambda\$0" +
            "\$\$inlined\$animateFloat\$8.class",
        "com/alexvanyo/composelife/ui/mobile/component/LocalBackgroundColorKt.class",
        "com/alexvanyo/composelife/ui/mobile/component/LocalBackgroundColorKt\$LocalBackgroundColor\$1.class",
        "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes.class",
        "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes\$Companion.class",
        "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes\$Detail.class",
        "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes\$Divider.class",
        "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes\$EndInsets.class",
        "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes\$List.class",
        "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes\$StartInsets.class",
        "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypesSealedEnum.class",
        "com/alexvanyo/composelife/ui/mobile/component/ListAndDetailLayoutTypes_SealedEnumKt.class",
        "com/alexvanyo/composelife/ui/mobile/SpatialController.class",
        "com/alexvanyo/composelife/ui/mobile/SpatialController_nonAndroidKt.class",
        "com/alexvanyo/composelife/ui/mobile/SpatialController_nonAndroidKt\$rememberSpatialController\$1\$1.class",
    )
}

kotlin {
    android {
        namespace = "com.alexvanyo.composelife.ui.mobile"
        minSdk = 24
        configureGradleManagedDevices(setOf(FormFactor.Mobile), this)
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
                api(projects.parameterizedString)
                api(projects.preferences)
                api(libs.kotlinx.collections.immutable)

                implementation(projects.logging)
                implementation(projects.navigation)
                implementation(projects.resourceState)
                implementation(projects.serialization)
                implementation(projects.uiCommon)
                implementation(projects.uiToolingPreview)
                implementation(libs.androidx.navigationEvent)
            }
        }
        val jvmMain = create("jvmMain") {
            dependsOn(commonMain)
        }
        val jbMain = create("jbMain") {
            dependsOn(jvmMain)
            dependencies {
                implementation(libs.jetbrains.compose.material3)
                implementation(libs.jetbrains.compose.materialIconsExtended)
                implementation(libs.jetbrains.navigation3.ui)
            }
        }
        val nonAndroidMain = create("nonAndroidMain") {
            dependsOn(jbMain)
        }
        val desktopMain = getByName("desktopMain") {
            dependsOn(nonAndroidMain)
            configurations["kspDesktop"].dependencies.add(projects.sealedEnum.ksp)
            dependencies {
                implementation(compose.desktop.currentOs)
            }
        }
        val androidMain = getByName("androidMain") {
            dependsOn(jbMain)
            configurations["kspAndroid"].dependencies.add(projects.sealedEnum.ksp)
            dependencies {
                implementation(libs.androidx.activityCompose)
                implementation(libs.androidx.compose.material3)
                implementation(libs.androidx.compose.uiTooling)
                implementation(libs.androidx.xr.compose)
            }
        }
        val wasmJsMain = getByName("wasmJsMain") {
            dependsOn(nonAndroidMain)
            configurations["kspWasmJs"].dependencies.add(projects.sealedEnum.ksp)
        }
        val commonTest = getByName("commonTest") {
            dependencies {
                implementation(projects.dispatchersTestFixtures)
                implementation(projects.injectTest)
                implementation(projects.kmpAndroidRunner)
                implementation(projects.kmpStateRestorationTester)
                implementation(projects.testActivity)
                implementation(libs.kotlinx.coroutines.test)
            }
        }
        val jbTest = create("jbTest") {
            dependsOn(commonTest)
            dependencies {
                implementation(libs.jetbrains.compose.uiTest)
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
        }
        val wasmJsTest = getByName("wasmJsTest") {
            dependsOn(jbTest)
        }
    }
}

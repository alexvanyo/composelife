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

import com.alexvanyo.composelife.buildlogic.CacheLeanTask
import com.alexvanyo.composelife.buildlogic.CheckLeanBuildScriptHygieneTask
import com.alexvanyo.composelife.buildlogic.CheckLeanBvCheckTask
import com.alexvanyo.composelife.buildlogic.CheckLeanGeneratedKotlinTask
import com.alexvanyo.composelife.buildlogic.CheckLeanHookedMethodsTask
import com.alexvanyo.composelife.buildlogic.ConventionPlugin
import com.alexvanyo.composelife.buildlogic.GenerateLeanKotlinTask
import com.alexvanyo.composelife.buildlogic.LeanEntrySpec
import com.alexvanyo.composelife.buildlogic.LeanExtension
import com.alexvanyo.composelife.buildlogic.VerifyLeanJvmBytecodeTask
import com.alexvanyo.composelife.buildlogic.VerifyLeanTask
import com.alexvanyo.composelife.buildlogic.heavyTaskLimitingBuildService
import com.alexvanyo.composelife.buildlogic.leanMaxMemoryMbProvider
import com.alexvanyo.composelife.buildlogic.leanTaskLimitingBuildService
import com.alexvanyo.composelife.buildlogic.leanThreadsProvider
import org.gradle.api.Task
import org.gradle.api.tasks.PathSensitivity
import org.gradle.language.base.plugins.LifecycleBasePlugin
import org.jetbrains.kotlin.gradle.dsl.KotlinMultiplatformExtension
import java.io.File

class LeanConventionPlugin :
    ConventionPlugin({
        val leanExtension = extensions.create("lean", LeanExtension::class.java)

        val defaultLeanBinaryProvider = providers.gradleProperty("leanBinary")
            .orElse(providers.systemProperty("leanBinary"))
            .orElse(providers.environmentVariable("LEAN_BINARY"))
            .orElse(
                providers.provider {
                    val home = System.getProperty("user.home")
                    val candidates = listOf(
                        File(home, ".lean-custom/bin/lean"),
                        File(home, "Projects/lean4/build/release/stage1/bin/lean"),
                        layout.projectDirectory.file(".lean-custom/bin/lean").asFile,
                    )
                    candidates.firstOrNull { it.canExecute() }?.absolutePath
                        ?: File(home, ".lean-custom/bin/lean").absolutePath
                },
            )

        leanExtension.leanDirectory.convention(layout.projectDirectory.dir("lean"))
        leanExtension.leanBinary.convention(defaultLeanBinaryProvider)
        leanExtension.allowConcurrency.convention(false)

        val generatedSourcesDir = layout.buildDirectory.dir("generated/sources/lean/kotlin/commonMain")

        leanExtension.entries.configureEach {
            packageName.convention(leanExtension.packageName)
            outputFile.convention(
                layout.buildDirectory.file(
                    packageName.map { pkg ->
                        val packagePath = pkg.replace('.', '/')
                        val capitalizedName = name.replaceFirstChar {
                            if (it.isLowerCase()) it.titlecase() else it.toString()
                        }
                        "generated/sources/lean/kotlin/commonMain/$packagePath/${capitalizedName}Lean.kt"
                    },
                ),
            )
        }

        val cacheLean = tasks.register("cacheLean", CacheLeanTask::class.java) {
            description = "Opportunistically downloads Lean cache"
            group = LifecycleBasePlugin.VERIFICATION_GROUP
            workingDir.set(leanExtension.leanDirectory)
            usesService(heavyTaskLimitingBuildService)
        }

        val sharedJvmLeanFiles = fileTree(isolated.rootProject.projectDirectory.dir("jvm-lean")) {
            include("**/*.lean")
            include("lakefile.toml")
            include("lakefile.lean")
            include("lean-toolchain")
            exclude(".lake/**")
        }

        val sharedComposeJvmLeanFiles = fileTree(isolated.rootProject.projectDirectory.dir("compose-jvm-lean")) {
            include("**/*.lean")
            include("lakefile.toml")
            include("lakefile.lean")
            include("lean-toolchain")
            exclude(".lake/**")
        }

        val dependentLeanInputFiles = files(
            leanExtension.leanDependencies.map { depProjects ->
                depProjects.map { depPath ->
                    val depDir = depPath.removePrefix(":").replace(':', '/')
                    fileTree(isolated.rootProject.projectDirectory.dir("$depDir/lean")) {
                        include("**/*.lean")
                        include("lakefile.toml")
                        include("lakefile.lean")
                        include("lake-manifest.json")
                        include("lean-toolchain")
                        exclude(".lake/**")
                    }
                }
            },
        )

        val dependencyLeanDirPaths = leanExtension.leanDependencies.map { depProjects ->
            listOf(
                isolated.rootProject.projectDirectory.dir("jvm-lean").asFile.absolutePath,
                isolated.rootProject.projectDirectory.dir("compose-jvm-lean").asFile.absolutePath,
            ) + depProjects.map { depPath ->
                val depDir = depPath.removePrefix(":").replace(':', '/')
                isolated.rootProject.projectDirectory.dir("$depDir/lean").asFile.absolutePath
            }
        }

        val moduleLeanInputFiles = leanExtension.leanDirectory.asFileTree.matching {
            include("**/*.lean")
            include("**/lrat/*.lrat")
            include("lakefile.toml")
            include("lakefile.lean")
            include("lake-manifest.json")
            include("lean-toolchain")
            exclude(".lake/**")
        }

        val checkLeanBvCheck = tasks.register("checkLeanBvCheck", CheckLeanBvCheckTask::class.java) {
            description = "Checks that Lean bit-level proofs use bv_check with stored certificates, not bv_decide"
            group = LifecycleBasePlugin.VERIFICATION_GROUP
            repoRootPath.set(isolated.rootProject.projectDirectory.asFile.invariantSeparatorsPath)
            leanFiles.from(
                leanExtension.leanDirectory.asFileTree.matching {
                    include("**/*.lean")
                    exclude(".lake/**")
                },
                fileTree(isolated.rootProject.projectDirectory.dir("jvm-lean")) {
                    include("**/*.lean")
                    exclude(".lake/**")
                },
                fileTree(isolated.rootProject.projectDirectory.dir("compose-jvm-lean")) {
                    include("**/*.lean")
                    exclude(".lake/**")
                },
            )
            stampFile.set(layout.buildDirectory.file("lean/check-bv-check.stamp"))
        }

        val jvmAuditLeanFile = isolated.rootProject.projectDirectory.file("jvm-lean/Jvm/Audit.lean")
        val leanReplayAuditScript = isolated.rootProject.projectDirectory.file("script/lean-replay-audit.lean")
        val leanReplayCacheDir = isolated.rootProject.projectDirectory.dir("build/lean-replay-audit")

        val verifyLean = tasks.register("verifyLean", VerifyLeanTask::class.java) {
            description = "Formally verifies Lean logic using Lean 4 with warnings as errors (--wfail)"
            group = LifecycleBasePlugin.VERIFICATION_GROUP
            dependsOn(
                cacheLean,
                checkLeanBvCheck,
                leanExtension.leanDependencies.map { deps -> deps.map { "$it:verifyLean" } },
            )
            workingDir.set(leanExtension.leanDirectory)
            leanFiles.from(
                moduleLeanInputFiles,
                sharedJvmLeanFiles,
                sharedComposeJvmLeanFiles,
                dependentLeanInputFiles,
            )
            target.set(leanExtension.target)
            moduleNamespace.set(leanExtension.target.map { leanTarget -> leanTarget.substringBefore(':') })
            auditLeanFile.set(jvmAuditLeanFile)
            replayAuditScript.set(leanReplayAuditScript)
            replayCacheDir.set(leanReplayCacheDir)
            leanThreads.set(leanThreadsProvider)
            stampFile.set(layout.buildDirectory.file("lean/verify-lean.stamp"))
            usesService(heavyTaskLimitingBuildService)
            usesService(leanTaskLimitingBuildService)
        }

        val generateLeanKotlin = tasks.register("generateLeanKotlin", GenerateLeanKotlinTask::class.java) {
            description = "Generates Kotlin code directly from Lean formal models"
            group = LifecycleBasePlugin.BUILD_GROUP
            dependsOn(verifyLean)
            usesService(leanTaskLimitingBuildService)
            leanFiles.from(moduleLeanInputFiles, sharedJvmLeanFiles, sharedComposeJvmLeanFiles)
            leanBinary.set(leanExtension.leanBinary)
            workingDir.set(leanExtension.leanDirectory)
            leanThreads.set(leanThreadsProvider)
            leanMaxMemoryMb.set(leanMaxMemoryMbProvider)
            packageName.set(leanExtension.packageName)
            this.generatedSourcesDir.set(generatedSourcesDir)
            entries.set(
                provider {
                    leanExtension.entries.associate { entry ->
                        entry.name to LeanEntrySpec(
                            leanFile = entry.leanFile.get(),
                            outputFile = entry.outputFile.get().asFile.absolutePath,
                            packageName = entry.packageName.get(),
                            typedArrays = entry.typedArrays.getOrElse(false),
                        )
                    }
                },
            )
        }

        val checkLeanGeneratedKotlin = tasks.register(
            "checkLeanGeneratedKotlin",
            CheckLeanGeneratedKotlinTask::class.java,
        ) {
            description = "Checks that generated Kotlin code contains no unbounded types (Rule R3)"
            group = LifecycleBasePlugin.VERIFICATION_GROUP
            dependsOn(generateLeanKotlin)
            this.generatedSourcesDir.set(generatedSourcesDir)
            expectOutputs.set(provider { leanExtension.entries.isNotEmpty() })
            stampFile.set(layout.buildDirectory.file("lean/check-generated-kotlin.stamp"))
        }

        val checkLeanBuildScriptHygiene = tasks.register(
            "checkLeanBuildScriptHygiene",
            CheckLeanBuildScriptHygieneTask::class.java,
        ) {
            description = "Checks that build script contains no verbatim Kotlin code (Rule R2)"
            group = LifecycleBasePlugin.VERIFICATION_GROUP
            buildFile.set(layout.projectDirectory.file("build.gradle.kts"))
        }

        val jvmBytecodeLiftScript = isolated.rootProject.projectDirectory.file("script/jvm-bytecode2lean.py")

        val desktopClassesDir = layout.buildDirectory.dir("classes/kotlin/desktop/main")
        val verifyLeanJvmBytecode = tasks.register(
            "verifyLeanJvmBytecode",
            VerifyLeanJvmBytecodeTask::class.java,
        ) {
            description = "Lifts compiled JVM .class bytecode into Lean and verifies equivalence proofs"
            group = LifecycleBasePlugin.VERIFICATION_GROUP
            dependsOn(
                verifyLean,
                checkLeanBvCheck,
                generateLeanKotlin,
                leanExtension.leanDependencies.map { deps -> deps.map { "$it:verifyLeanJvmBytecode" } },
            )
            workingDir.set(leanExtension.leanDirectory)
            leanFiles.from(
                moduleLeanInputFiles,
                sharedJvmLeanFiles,
                sharedComposeJvmLeanFiles,
                dependentLeanInputFiles,
            )
            dependencyLeanDirs.set(dependencyLeanDirPaths)
            scriptFile.set(jvmBytecodeLiftScript)
            moduleNamespace.set(leanExtension.target.map { leanTarget -> leanTarget.substringBefore(':') })
            auditLeanFile.set(jvmAuditLeanFile)
            replayAuditScript.set(leanReplayAuditScript)
            replayCacheDir.set(leanReplayCacheDir)
            leanThreads.set(leanThreadsProvider)
            leanMaxMemoryMb.set(leanMaxMemoryMbProvider)
            generatedBytecodeDir.set(layout.buildDirectory.dir("generated/lean/jvm"))
            stampFile.set(layout.buildDirectory.file("lean/verify-jvm-bytecode.stamp"))
            classFiles.from(
                provider {
                    leanExtension.entries.map { entry ->
                        val packagePath = entry.packageName.get().replace('.', '/')
                        val capitalizedName = entry.name.replaceFirstChar {
                            if (it.isLowerCase()) it.titlecase() else it.toString()
                        }
                        desktopClassesDir.get().file("$packagePath/${capitalizedName}LeanKt.class")
                    }
                },
            )
            kotlinClassPathSpecs.set(leanExtension.kotlinBytecodeClassPaths)
            this.desktopClassesDir.set(desktopClassesDir)
            kotlinUnliftedMethods.set(leanExtension.kotlinBytecodeUnliftedMethods)
            allowConcurrency.set(leanExtension.allowConcurrency)
            dependencyClassPathSpecs.set(leanExtension.dependencyBytecodeClassPaths)
            kotlinClassFiles.from(
                provider {
                    leanExtension.kotlinBytecodeClassPaths.getOrElse(emptyList()).map { classPath ->
                        if (classPath.endsWith("/")) {
                            fileTree(desktopClassesDir.get().dir(classPath)) {
                                include("**/*.class")
                            }
                        } else {
                            desktopClassesDir.get().file(classPath)
                        }
                    }
                },
            )
            usesService(heavyTaskLimitingBuildService)
            usesService(leanTaskLimitingBuildService)
        }

        val auditLeanHooksScript = isolated.rootProject.projectDirectory.file("script/audit-lean-hooks.py")
        val jvmSemanticsLeanFile = isolated.rootProject.projectDirectory.file("jvm-lean/Jvm/Semantics.lean")
        val moduleBuildFilesTree = fileTree(isolated.rootProject.projectDirectory) {
            include("*/build.gradle.kts")
            include("*/*/build.gradle.kts")
            exclude(".*")
            exclude(".*/**")
            exclude("build-logic/**")
            exclude("**/build/**")
        }

        val projectModuleId = path.removePrefix(":").replace(':', '/')
        val checkLeanHookedMethods = tasks.register(
            "checkLeanHookedMethods",
            CheckLeanHookedMethodsTask::class.java,
        ) {
            description = "Checks lifted JVM bytecode hooked methods against lean/hooked-methods.txt"
            group = LifecycleBasePlugin.VERIFICATION_GROUP
            dependsOn(verifyLeanJvmBytecode)
            moduleId.set(projectModuleId)
            repoRootDir.set(isolated.rootProject.projectDirectory)
            auditScript.set(auditLeanHooksScript)
            jvmSemanticsFile.set(jvmSemanticsLeanFile)
            generatedBytecodeDir.set(verifyLeanJvmBytecode.flatMap { task -> task.generatedBytecodeDir })
            baselineFile.set(leanExtension.leanDirectory.file("hooked-methods.txt"))
            moduleBuildFiles.from(moduleBuildFilesTree)
            stampFile.set(layout.buildDirectory.file("lean/check-hooked-methods.stamp"))
        }

        pluginManager.withPlugin("org.jetbrains.kotlin.multiplatform") {
            val emptyClasspath = files()
            verifyLeanJvmBytecode.configure {
                dependsOn("compileKotlinDesktop")
            }
            configurations.configureEach {
                if (name == "desktopCompileClasspath") {
                    val desktopCompileClasspath = this
                    verifyLeanJvmBytecode.configure {
                        dependencyClasspath.from(
                            leanExtension.dependencyBytecodeClassPaths.map { specs ->
                                if (specs.isEmpty()) emptyClasspath else desktopCompileClasspath
                            },
                        )
                    }
                }
            }
            tasks.withType(Task::class.java).named { taskName -> taskName == "desktopTest" }.configureEach {
                // The `*VerificationTests` suites elaborate theorems against this module's Lean sources and lift
                // classes with the bytecode script at test time, so these are test inputs: a change to a proof,
                // model, or hook must rerun (and re-key the build cache for) the tests, not reuse stale results.
                inputs.files(moduleLeanInputFiles)
                    .withPropertyName("leanSources")
                    .withPathSensitivity(PathSensitivity.RELATIVE)
                inputs.files(sharedJvmLeanFiles)
                    .withPropertyName("sharedJvmLeanSources")
                    .withPathSensitivity(PathSensitivity.RELATIVE)
                inputs.files(sharedComposeJvmLeanFiles)
                    .withPropertyName("sharedComposeJvmLeanSources")
                    .withPathSensitivity(PathSensitivity.RELATIVE)
                inputs.files(dependentLeanInputFiles)
                    .withPropertyName("dependentLeanSources")
                    .withPathSensitivity(PathSensitivity.RELATIVE)
                inputs.file(jvmBytecodeLiftScript)
                    .withPropertyName("jvmBytecodeLiftScript")
                    .withPathSensitivity(PathSensitivity.RELATIVE)
                inputs.file(leanReplayAuditScript)
                    .withPropertyName("leanReplayAuditScript")
                    .withPathSensitivity(PathSensitivity.RELATIVE)
                // Each test case spawns `lake env lean` (up to 4 GiB), so share the Lean concurrency limit.
                usesService(leanTaskLimitingBuildService)
                dependsOn(verifyLean)
                dependsOn(
                    provider {
                        if (leanExtension.entries.isNotEmpty() ||
                            leanExtension.kotlinBytecodeClassPaths.getOrElse(emptyList()).isNotEmpty() ||
                            leanExtension.dependencyBytecodeClassPaths.getOrElse(emptyList()).isNotEmpty()
                        ) {
                            listOf(verifyLeanJvmBytecode)
                        } else {
                            emptyList()
                        }
                    },
                )
            }
            extensions.configure(KotlinMultiplatformExtension::class.java) {
                sourceSets.named("commonMain").configure {
                    kotlin.srcDir(generateLeanKotlin.flatMap { it.generatedSourcesDir })
                }
            }
        }

        tasks
            .withType(Task::class.java)
            .named { it == LifecycleBasePlugin.CHECK_TASK_NAME }
            .configureEach {
                dependsOn(
                    verifyLean,
                    checkLeanGeneratedKotlin,
                    checkLeanBuildScriptHygiene,
                    provider {
                        if (leanExtension.entries.isNotEmpty() ||
                            leanExtension.kotlinBytecodeClassPaths.getOrElse(emptyList()).isNotEmpty() ||
                            leanExtension.dependencyBytecodeClassPaths.getOrElse(emptyList()).isNotEmpty()
                        ) {
                            listOf(verifyLeanJvmBytecode, checkLeanHookedMethods)
                        } else {
                            emptyList()
                        }
                    },
                )
            }
    })

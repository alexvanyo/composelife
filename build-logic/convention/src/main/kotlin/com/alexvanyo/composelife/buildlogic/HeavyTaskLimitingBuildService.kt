/*
 * Copyright 2025 The Android Open Source Project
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

package com.alexvanyo.composelife.buildlogic

import com.sun.management.OperatingSystemMXBean
import org.gradle.api.Project
import org.gradle.api.provider.Provider
import org.gradle.api.services.BuildService
import org.gradle.api.services.BuildServiceParameters
import java.lang.management.ManagementFactory

private const val BYTES_PER_GIB = 1024L * 1024L * 1024L
private const val GIB_PER_CONCURRENT_LEAN_TASK = 8L
private const val DEFAULT_LEAN_THREADS = 2
private const val DEFAULT_LEAN_MAX_MEMORY_MB = 4096
private const val MIN_CONCURRENT_LEAN_TASKS = 1
private const val MAX_CONCURRENT_LEAN_TASKS = 6
private const val FALLBACK_CONCURRENT_LEAN_TASKS = 2

private fun defaultMaxConcurrentLeanTasks(): Int {
    val totalBytes = (ManagementFactory.getOperatingSystemMXBean() as? OperatingSystemMXBean)
        ?.totalMemorySize
        ?: 0L
    return if (totalBytes <= 0L) {
        FALLBACK_CONCURRENT_LEAN_TASKS
    } else {
        (totalBytes / (GIB_PER_CONCURRENT_LEAN_TASK * BYTES_PER_GIB))
            .toInt()
            .coerceIn(MIN_CONCURRENT_LEAN_TASKS, MAX_CONCURRENT_LEAN_TASKS)
    }
}

interface HeavyTaskLimitingBuildService : BuildService<BuildServiceParameters.None> {
    companion object {
        fun createKey(): String = "HeavyTaskLimitingBuildService"
    }
}

val Project.heavyTaskLimitingBuildService: Provider<HeavyTaskLimitingBuildService>
    get() =
        gradle.sharedServices.registerIfAbsent(
            HeavyTaskLimitingBuildService.createKey(),
            HeavyTaskLimitingBuildService::class.java,
        ) {
            maxParallelUsages.set(
                providers
                    .gradleProperty("com.alexvanyo.composelife.maxConcurrentHeavyTasks")
                    .map { value -> value.toIntOrNull() },
            )
        }

interface LeanTaskLimitingBuildService : BuildService<BuildServiceParameters.None> {
    companion object {
        fun createKey(): String = "LeanTaskLimitingBuildService"
    }
}

val Project.leanTaskLimitingBuildService: Provider<LeanTaskLimitingBuildService>
    get() =
        gradle.sharedServices.registerIfAbsent(
            LeanTaskLimitingBuildService.createKey(),
            LeanTaskLimitingBuildService::class.java,
        ) {
            maxParallelUsages.set(
                providers
                    .gradleProperty("com.alexvanyo.composelife.maxConcurrentLeanTasks")
                    .map { value -> value.toIntOrNull() }
                    .orElse(defaultMaxConcurrentLeanTasks()),
            )
        }

val Project.leanThreadsProvider: Provider<Int>
    get() =
        providers
            .gradleProperty("com.alexvanyo.composelife.leanThreads")
            .map { value -> value.toIntOrNull() }
            .orElse(
                providers
                    .environmentVariable("LEAN_NUM_THREADS")
                    .map { value -> value.toIntOrNull() },
            )
            .orElse(DEFAULT_LEAN_THREADS)

val Project.leanMaxMemoryMbProvider: Provider<Int>
    get() =
        providers
            .gradleProperty("com.alexvanyo.composelife.leanMaxMemoryMb")
            .map { value -> value.toIntOrNull() }
            .orElse(DEFAULT_LEAN_MAX_MEMORY_MB)

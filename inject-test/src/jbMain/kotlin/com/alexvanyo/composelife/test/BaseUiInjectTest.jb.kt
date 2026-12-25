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
@file:Suppress("MatchingDeclarationName")

package com.alexvanyo.composelife.test

import androidx.compose.ui.test.ComposeUiTest
import androidx.compose.ui.test.ExperimentalTestApi
import com.alexvanyo.composelife.scopes.ApplicationGraph
import com.alexvanyo.composelife.scopes.ApplicationGraphArguments
import com.alexvanyo.composelife.scopes.UiGraph
import com.alexvanyo.composelife.scopes.UiGraphArguments
import com.alexvanyo.composelife.scopes.UiScope
import com.alexvanyo.composelife.updatable.Updatable
import dev.zacsweers.metro.ForScope
import kotlinx.coroutines.ExperimentalCoroutinesApi
import kotlinx.coroutines.currentCoroutineContext
import kotlinx.coroutines.test.TestDispatcher
import kotlinx.coroutines.test.TestResult
import kotlinx.coroutines.test.TestScope
import kotlin.coroutines.ContinuationInterceptor
import kotlin.coroutines.CoroutineContext
import kotlin.coroutines.EmptyCoroutineContext
import kotlin.time.Duration
import kotlin.time.Duration.Companion.seconds

interface BaseUiInjectTestCtx {
    @ForScope(UiScope::class)
    val uiUpdatables: Set<Updatable>
}

/**
 * A base class for testing UI that depends on injected classes.
 *
 * Subclasses must call [runUiTest] instead of [runAppTest] to properly initialize dependencies.
 */
@Suppress("AbstractClassCanBeConcreteClass")
abstract class BaseUiInjectTest<G, U>(
    applicationGraphCreator: (ApplicationGraphArguments) -> G,
    internal val uiGraphCreator: G.(UiGraphArguments) -> U,
) : BaseInjectTest<G>(applicationGraphCreator)
    where G : ApplicationGraph,
          G : BaseInjectTestCtx,
          U : UiGraph,
          U : BaseUiInjectTestCtx {
    @Deprecated("Testing with BaseUiInjectTest should call runUiTest instead of runAppTest")
    override fun runAppTest(
        context: CoroutineContext,
        timeout: Duration,
        testBody: suspend TestScope.() -> Unit,
    ): TestResult = super.runAppTest(context, timeout, testBody)
}

@OptIn(ExperimentalTestApi::class, ExperimentalCoroutinesApi::class)
fun <G, U> BaseUiInjectTest<G, U>.runUiTest(
    appTestContext: CoroutineContext = EmptyCoroutineContext,
    timeout: Duration = 60.seconds,
    testBody: suspend ComposeUiTest.(uiGraph: U) -> Unit,
): TestResult
    where G : ApplicationGraph,
          G : BaseInjectTestCtx,
          U : UiGraph,
          U : BaseUiInjectTestCtx =
    runPlatformUiTest(
        runTestContext = generalTestDispatcher + appTestContext,
        timeout = timeout,
    ) { uiGraphArguments ->
        val uiGraph = applicationGraph.uiGraphCreator(uiGraphArguments)
        try {
            val uiUpdatables = uiGraph.uiUpdatables
            withUpdatables(appUpdatables + uiUpdatables) {
                // Let any background jobs launch and stabilize before running the test body
                @OptIn(kotlin.ExperimentalStdlibApi::class)
                val testDispatcher = currentCoroutineContext()[ContinuationInterceptor] as? TestDispatcher
                testDispatcher?.scheduler?.advanceUntilIdle()
                testBody(
                    this@runPlatformUiTest,
                    uiGraph,
                )
            }
        } finally {
            try {
                uiGraph.close()
            } finally {
                applicationGraph.close()
            }
        }
    }

@OptIn(ExperimentalTestApi::class)
internal expect fun runPlatformUiTest(
    runTestContext: CoroutineContext,
    timeout: Duration,
    testBody: suspend ComposeUiTest.(uiGraphArguments: UiGraphArguments) -> Unit,
): TestResult

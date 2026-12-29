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

package com.alexvanyo.composelife.lean

import java.io.File
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

private interface SampleClosedWorldInterface {
    fun value(): Int
}

private abstract class SampleAbstractBase : SampleClosedWorldInterface {
    override fun value(): Int = 0
}

private class SampleConcreteImplA : SampleClosedWorldInterface {
    override fun value(): Int = 1
}

private class SampleConcreteImplB : SampleAbstractBase() {
    override fun value(): Int = 2
}

private fun interface SampleSamInterface {
    fun compute(x: Int): Int
}

private object SampleSamFactory {
    fun create(): SampleSamInterface = SampleSamInterface { it + 1 }
}

class JvmClosedWorldInterfaceAuditorTests {
    @Test
    fun parseClosedWorldManifest_ignoresCommentsAndExtractsEntries() {
        val leanSource = """
            /-
             * ("com/alexvanyo/composelife/Ignored", ["com/alexvanyo/composelife/IgnoredImpl"])
             -/
            -- ("com/alexvanyo/composelife/LineIgnored", [])
            def closedWorldInterfaceImpls : List (String × List String) := [
              ("com/alexvanyo/composelife/Foo", [
                "com/alexvanyo/composelife/FooImplA",
                "com/alexvanyo/composelife/FooImplB",
              ]),
              ("com/alexvanyo/composelife/Bar", [
                "com/alexvanyo/composelife/BarImpl",
              ]),
            ]
        """.trimIndent()

        val parsed = JvmClosedWorldInterfaceAuditor.parseClosedWorldManifest(leanSource)
        assertEquals(
            listOf(
                ClosedWorldInterfaceEntry(
                    interfaceInternalName = "com/alexvanyo/composelife/Foo",
                    allowedImplementations = setOf(
                        "com/alexvanyo/composelife/FooImplA",
                        "com/alexvanyo/composelife/FooImplB",
                    ),
                ),
                ClosedWorldInterfaceEntry(
                    interfaceInternalName = "com/alexvanyo/composelife/Bar",
                    allowedImplementations = setOf("com/alexvanyo/composelife/BarImpl"),
                ),
            ),
            parsed,
        )
    }

    @Test
    fun auditClosedWorldEntries_passesWhenAllConcreteImplementationsAreAllowedAndLifted() {
        val testClassesDir = locateClassDir(SampleClosedWorldInterface::class.java)
        val iface = SampleClosedWorldInterface::class.java.name.replace('.', '/')
        val implA = SampleConcreteImplA::class.java.name.replace('.', '/')
        val implB = SampleConcreteImplB::class.java.name.replace('.', '/')

        JvmClosedWorldInterfaceAuditor.auditClosedWorldEntries(
            entries = listOf(
                ClosedWorldInterfaceEntry(
                    interfaceInternalName = iface,
                    allowedImplementations = setOf(implA, implB),
                ),
            ),
            liftedClasses = setOf(implA, implB),
            classPathEntries = listOf(testClassesDir),
            excludedPathSegments = emptySet(),
            sourceLabel = "unit-test",
        )
    }

    @Test
    fun auditClosedWorldEntries_failsWhenUnexpectedConcreteImplementationExistsOnClasspath() {
        val testClassesDir = locateClassDir(SampleClosedWorldInterface::class.java)
        val iface = SampleClosedWorldInterface::class.java.name.replace('.', '/')
        val implA = SampleConcreteImplA::class.java.name.replace('.', '/')

        val error = assertFailsWith<AssertionError> {
            JvmClosedWorldInterfaceAuditor.auditClosedWorldEntries(
                entries = listOf(
                    ClosedWorldInterfaceEntry(
                        interfaceInternalName = iface,
                        allowedImplementations = setOf(implA),
                    ),
                ),
                liftedClasses = setOf(implA),
                classPathEntries = listOf(testClassesDir),
                excludedPathSegments = emptySet(),
                sourceLabel = "unit-test",
            )
        }
        assertTrue(
            error.message.orEmpty().contains("SampleConcreteImplB"),
            "Expected failure to report missing transitive implementation SampleConcreteImplB, got: ${error.message}",
        )
    }

    @Test
    fun auditClosedWorldEntries_failsWhenListedImplementationIsNotLiftedInLean() {
        val testClassesDir = locateClassDir(SampleClosedWorldInterface::class.java)
        val iface = SampleClosedWorldInterface::class.java.name.replace('.', '/')
        val implA = SampleConcreteImplA::class.java.name.replace('.', '/')
        val implB = SampleConcreteImplB::class.java.name.replace('.', '/')

        val error = assertFailsWith<AssertionError> {
            JvmClosedWorldInterfaceAuditor.auditClosedWorldEntries(
                entries = listOf(
                    ClosedWorldInterfaceEntry(
                        interfaceInternalName = iface,
                        allowedImplementations = setOf(implA, implB),
                    ),
                ),
                liftedClasses = setOf(implA),
                classPathEntries = listOf(testClassesDir),
                excludedPathSegments = emptySet(),
                sourceLabel = "unit-test",
            )
        }
        assertTrue(
            error.message.orEmpty().contains("not lifted in any Lean module"),
            "Expected unlifted-implementation error, got: ${error.message}",
        )
    }

    @Test
    fun auditClosedWorldEntries_enforcesAbstractClassConcreteSubclasses() {
        val testClassesDir = locateClassDir(SampleAbstractBase::class.java)
        val abstractBase = SampleAbstractBase::class.java.name.replace('.', '/')
        val implB = SampleConcreteImplB::class.java.name.replace('.', '/')

        JvmClosedWorldInterfaceAuditor.auditClosedWorldEntries(
            entries = listOf(
                ClosedWorldInterfaceEntry(
                    interfaceInternalName = abstractBase,
                    allowedImplementations = setOf(implB),
                ),
            ),
            liftedClasses = setOf(implB),
            classPathEntries = listOf(testClassesDir),
            excludedPathSegments = emptySet(),
            sourceLabel = "unit-test",
        )

        val error = assertFailsWith<AssertionError> {
            JvmClosedWorldInterfaceAuditor.auditClosedWorldEntries(
                entries = listOf(
                    ClosedWorldInterfaceEntry(
                        interfaceInternalName = abstractBase,
                        allowedImplementations = emptySet(),
                    ),
                ),
                liftedClasses = emptySet(),
                classPathEntries = listOf(testClassesDir),
                excludedPathSegments = emptySet(),
                sourceLabel = "unit-test",
            )
        }
        assertTrue(
            error.message.orEmpty().contains("SampleConcreteImplB"),
            "Expected abstract-class audit to report missing concrete subclass SampleConcreteImplB, got: " +
                "${error.message}",
        )
    }

    @Test
    fun auditClosedWorldEntries_detectsLambdaMetafactorySamProxyImplementations() {
        val testClassesDir = locateClassDir(SampleSamInterface::class.java)
        val samIface = SampleSamInterface::class.java.name.replace('.', '/')
        val samOwner = SampleSamFactory::class.java.name.replace('.', '/')
        assertEquals(2, SampleSamFactory.create().compute(1))

        val error = assertFailsWith<AssertionError> {
            JvmClosedWorldInterfaceAuditor.auditClosedWorldEntries(
                entries = listOf(
                    ClosedWorldInterfaceEntry(
                        interfaceInternalName = samIface,
                        allowedImplementations = emptySet(),
                    ),
                ),
                liftedClasses = setOf(samOwner),
                classPathEntries = listOf(testClassesDir),
                excludedPathSegments = emptySet(),
                sourceLabel = "unit-test",
            )
        }
        val msg = error.message.orEmpty()
        assertTrue(
            msg.contains("$samOwner#"),
            "Expected LambdaMetafactory SAM proxy from $samOwner to be flagged, got: $msg",
        )
    }

    private fun locateClassDir(clazz: Class<*>): File = File(clazz.protectionDomain.codeSource.location.toURI())
}

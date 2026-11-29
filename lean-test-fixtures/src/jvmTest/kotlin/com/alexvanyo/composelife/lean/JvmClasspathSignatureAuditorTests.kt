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

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class JvmClasspathSignatureAuditorTests {
    @Test
    fun counts_jvm_descriptor_parameters_accurately() {
        assertEquals(0, countJvmDescParams("()V"))
        assertEquals(1, countJvmDescParams("(I)Ljava/lang/String;"))
        assertEquals(3, countJvmDescParams("([Ljava/lang/String;JD)Z"))
        assertEquals(4, countJvmDescParams("(Landroidx/compose/ui/Modifier;[[IJZ)V"))
    }

    @Test
    fun accepts_valid_live_classpath_hook_signatures() {
        val leanSource = """
            |    stepInvokeStatic := fun st cls method desc =>
            |      match cls, method, args with
            |      | "java/lang/Integer", "compareUnsigned", [a, b] => none
            |      | "java/lang/Long", "hashCode", [v] => none
            |    stepInvokeVirtual := fun st cls method desc =>
            |      match cls, method, args with
            |      | "java/lang/String", "length", [recv] => none
        """.trimMargin()

        auditLeanHookSignatures(
            classLoader = javaClass.classLoader,
            leanSource = leanSource,
            sourceLabel = "ValidHooks.lean",
        )
    }

    @Test
    fun rejects_missing_method_on_live_classpath() {
        val leanSource = """
            |    userInvokeStatic := fun st cls method desc args =>
            |      match cls, method, args with
            |      | "java/lang/Integer", "doesNotExistOnInteger", [a] => none
        """.trimMargin()

        assertFailsWith<AssertionError> {
            auditLeanHookSignatures(
                classLoader = javaClass.classLoader,
                leanSource = leanSource,
                sourceLabel = "MissingMethod.lean",
            )
        }
    }

    @Test
    fun rejects_mismatched_arity_on_live_classpath() {
        val leanSource = """
            |    userInvokeStatic := fun st cls method desc args =>
            |      match cls, method, args with
            |      | "java/lang/Integer", "compareUnsigned", [a, b, c] => none
        """.trimMargin()

        assertFailsWith<AssertionError> {
            auditLeanHookSignatures(
                classLoader = javaClass.classLoader,
                leanSource = leanSource,
                sourceLabel = "WrongArity.lean",
            )
        }
    }
}

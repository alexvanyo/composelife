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

import java.nio.file.Path
import kotlin.io.path.exists
import kotlin.io.path.readText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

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
            |    resolveStatic st cls field desc :=
            |      match cls, field with
            |      | "kotlin/Unit", "INSTANCE" => none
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

    @Test
    fun rejects_mismatched_exact_descriptor_on_live_classpath() {
        val leanSource = """
            |    stepInvokeStatic st cls method desc :=
            |      match cls, method, desc, st.stack with
            |      | "java/lang/Integer", "compareUnsigned", "(JJ)I", b :: a :: rest => none
        """.trimMargin()

        assertFailsWith<AssertionError> {
            auditLeanHookSignatures(
                classLoader = javaClass.classLoader,
                leanSource = leanSource,
                sourceLabel = "WrongDescriptor.lean",
            )
        }
    }

    @Test
    fun rejects_missing_static_field_on_live_classpath() {
        val leanSource = """
            |    userGetStatic := fun _ cls field _ =>
            |      match cls, field with
            |      | "kotlin/Unit", "NON_EXISTENT_FIELD" => none
        """.trimMargin()

        assertFailsWith<AssertionError> {
            auditLeanHookSignatures(
                classLoader = javaClass.classLoader,
                leanSource = leanSource,
                sourceLabel = "MissingStaticField.lean",
            )
        }
    }

    @Test
    fun rejects_missing_project_class_when_strict() {
        val leanSource = """
            |    userInvokeStatic := fun st cls method desc args =>
            |      match cls, method, args with
            |      | "com/alexvanyo/composelife/doesnotexist/TypoKt", "foo", [a] => none
        """.trimMargin()

        assertFailsWith<AssertionError> {
            auditLeanHookSignatures(
                classLoader = javaClass.classLoader,
                leanSource = leanSource,
                sourceLabel = "MissingProjectClass.lean",
                requireProjectClassesOnClasspath = true,
            )
        }
    }

    @Test
    fun ignores_commented_out_hook_arms() {
        val leanSource = """
            |    userInvokeStatic := fun st cls method desc args =>
            |      match cls, method, args with
            |      -- | "java/lang/Integer", "commentedOutMissing", [a] => none
            |      /- | "java/lang/Integer", "blockCommentedMissing", [a] => none -/
            |      | "java/lang/Integer", "compareUnsigned", [a, b] => none
        """.trimMargin()

        auditLeanHookSignatures(
            classLoader = javaClass.classLoader,
            leanSource = leanSource,
            sourceLabel = "CommentedHooks.lean",
        )
    }

    @Test
    fun audits_subtype_edges_and_instance_fields_against_live_classpath() {
        val validSource = """
            |def defaultIsSubtypeOf (subCls supCls : String) : Bool :=
            |  match subCls, supCls with
            |  | "java/util/ArrayList", "java/util/List" => true
            |def mySupertypes : String -> List String
            |  | "java/util/LinkedHashSet" => ["java/util/HashSet", "java/util/Set"]
            |  stepGetField := fun st cls field desc =>
            |    match cls, field with
            |    | "com/alexvanyo/composelife/lean/JvmClasspathSignatureAuditorTests${'$'}FieldHolder",
            |      "count" => .inr none
        """.trimMargin()

        auditLeanHookSignatures(
            classLoader = javaClass.classLoader,
            leanSource = validSource,
            sourceLabel = "ValidSubtypeAndField.lean",
            requireProjectClassesOnClasspath = true,
        )

        val invalidSubtypeSource = """
            |def isSubtypeOf (subCls supCls : String) : Bool :=
            |  match subCls, supCls with
            |  | "java/lang/String", "java/util/List" => true
        """.trimMargin()

        assertFailsWith<AssertionError> {
            auditLeanHookSignatures(
                classLoader = javaClass.classLoader,
                leanSource = invalidSubtypeSource,
                sourceLabel = "InvalidSubtype.lean",
            )
        }

        val invalidInstanceFieldSource = """
            |  stepGetField := fun st cls field desc =>
            |    match cls, field with
            |    | "com/alexvanyo/composelife/lean/JvmClasspathSignatureAuditorTests${'$'}FieldHolder",
            |      "missing" => .inr none
        """.trimMargin()

        assertFailsWith<AssertionError> {
            auditLeanHookSignatures(
                classLoader = javaClass.classLoader,
                leanSource = invalidInstanceFieldSource,
                sourceLabel = "InvalidInstanceField.lean",
                requireProjectClassesOnClasspath = true,
            )
        }
    }

    @Test
    fun rejects_shadowed_superclass_instance_field_on_project_class() {
        val shadowedSource = """
            |  stepGetField := fun st cls field desc =>
            |    match cls, field with
            |    | "com/alexvanyo/composelife/lean/JvmClasspathSignatureAuditorTests${'$'}ShadowingSub",
            |      "x" => .inr none
        """.trimMargin()

        assertFailsWith<AssertionError> {
            auditLeanHookSignatures(
                classLoader = javaClass.classLoader,
                leanSource = shadowedSource,
                sourceLabel = "ShadowedField.lean",
                requireProjectClassesOnClasspath = true,
            )
        }
    }

    @Test
    fun audits_shared_jvm_lean_semantics_against_live_classpath() {
        var current: Path? = Path.of(System.getProperty("user.dir")).toAbsolutePath()
        var semanticsPath: Path? = null
        while (current != null) {
            val candidate = current.resolve("jvm-lean/Jvm/Semantics.lean")
            if (candidate.exists()) {
                semanticsPath = candidate
                break
            }
            current = current.parent
        }
        val file = requireNotNull(semanticsPath) { "Unable to locate jvm-lean/Jvm/Semantics.lean" }
        val source = file.readText()
        val stripped = stripLeanCommentsPreservingStrings(source)
        val extracted = extractHookedMethodRefs(stripped)
        assertTrue(
            extracted.size >= 25,
            "Expected at least 25 hooked methods extracted from jvm-lean/Jvm/Semantics.lean, " +
                "but extracted only ${extracted.size}: $extracted",
        )
        val extractedKeys = extracted.map { "${it.internalClassName}.${it.methodName}" }.toSet()
        assertTrue(
            "kotlin/jvm/internal/Intrinsics.areEqual" in extractedKeys &&
                "kotlin/jvm/internal/Intrinsics.checkNotNull" in extractedKeys &&
                "kotlin/jvm/internal/Intrinsics.checkNotNullParameter" in extractedKeys &&
                "kotlin/NoWhenBranchMatchedException.<init>" in extractedKeys &&
                "java/lang/Integer.compareUnsigned" in extractedKeys &&
                "java/lang/StringBuilder.append" in extractedKeys,
            "Expected core hooks to be extracted from jvm-lean/Jvm/Semantics.lean, got: $extractedKeys",
        )
        auditLeanHookSignatures(
            classLoader = javaClass.classLoader,
            leanSource = source,
            sourceLabel = "jvm-lean/Jvm/Semantics.lean",
        )
    }

    @Test
    fun rejects_interpolated_string_metaprograms_and_stdout_axiom_spoofing() {
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "sneaky",
                leanBody = """def s : String := s!"{(by_elab (return Lean.mkStrLit "x") : String)}"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "sneaky_init",
                leanBody = "builtin_initialize pure ()",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "sneaky_elab",
                leanBody = "@[command_elab foo] def bar := 1",
            )
        }
        assertFailsWith<AssertionError> {
            assertAxiomsAreStandard(
                theoremName = "spoofed",
                leanOutput = "'spoofed' does not depend on any axioms\n'spoofed' depends on axioms: [fakeAx]\n",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "guillemet_comment_spoof",
                leanBody = """
                    |private def «/-» : Nat := 0
                    |axiom sneaky : False
                    |private def «-/» : Nat := 0
                """.trimMargin(),
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "guillemet_quote_spoof",
                leanBody = """
                    |private def «"» : Nat := 0
                    |set_option debug.skipKernelTC true
                    |private def «"»' : Nat := 0
                """.trimMargin(),
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "interp_char_brace_spoof",
                leanBody = """def s : String := s!"{let _ := '}'; by_elab (return Lean.mkStrLit "x")}"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "interp_raw_brace_spoof",
                leanBody = """def s : String := s!"{let _ := r#"}"#; by_elab (return Lean.mkStrLit "x")}"""",
            )
        }
        assertAxiomsAreStandard(
            theoremName = "multiline_ok",
            leanOutput = """
                |'multiline_ok' depends on axioms: [propext,
                | Classical.choice,
                | Quot.sound,
                | Foo.bar._native.bv_decide.ax_1_5]
            """.trimMargin(),
        )
        assertFailsWith<AssertionError> {
            auditLeanHookSignatures(
                classLoader = javaClass.classLoader,
                leanSource = """
                    |private def badIsSubtype (sub sup : String) : Bool :=
                    |  match sub, sup with
                    |  | "java/lang/Strng", "java/lang/Object" => true
                    |  | _, _ => false
                """.trimMargin(),
                sourceLabel = "test-missing-java-subtype.lean",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "ident_bang_quote_desync",
                leanBody = """
                    |def x! (_ : String) : Unit := ()
                    |def g := x!"{"
                    |axiom forged : False
                    |-- "}"
                """.trimMargin(),
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "prime_r_quote_desync",
                leanBody = """
                    |def f'r (_ : String) : Unit := ()
                    |def g := f'r"\""
                    |axiom forged : False
                    |-- "
                """.trimMargin(),
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "guillemet_debug_option",
                leanBody = "set_option «debug».skipKernelTC true",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "tactic_attr_bypass",
                leanBody = "@[tactic Lean.Parser.Tactic.skip] def hijack := 1",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "init_attr_bypass",
                leanBody = "@[init] def hijack := 1",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "qualified_addDecl",
                leanBody = "def hijack := Lean.addDecl",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "format_interp_by_elab",
                leanBody = """def hijack : Std.Format := f!"{by_elab do return Lean.mkStrLit ""}"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "format_interp_sorry",
                leanBody = """def hijack : Std.Format := f!"{by sorry}"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "message_interp_forbidden",
                leanBody = """def hijack := m!"{by_elab do return Lean.mkStrLit ""}"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "spaced_string_interp_by_elab",
                leanBody = """def hijack : String := s! "{by_elab do return Lean.mkStrLit ""}"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "comment_split_format_interp_sorry",
                leanBody = """def hijack : Std.Format := f! /- c -/ "{by sorry}"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "spaced_message_interp_forbidden",
                leanBody = """def hijack := m! "hello"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "println_interp_by_elab",
                leanBody = """def hijack : IO Unit := println! "{by_elab do return Lean.mkStrLit ""}"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "simproc_forbidden",
                leanBody = "simproc hijack (_) := fun _ => pure .continue",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "spaced_string_interp_nested_string_by_elab",
                leanBody = """def hijack : String := s! "{ let _ := ""; by_elab do return Lean.mkStrLit "" }"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "bracketed_attr_implemented_by",
                leanBody = "@[grind [foo], implemented_by bar] def hijack : Nat := 0",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "modify_the_core_state",
                leanBody = "def hijack := modifyThe Lean.Core.State id",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "nested_plain_string_open_brace_in_interp_by_elab",
                leanBody = """def hijack : String := s!"{ let _ := "{"; by_elab do return Lean.mkStrLit "}" }"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "nested_bang_string_open_brace_in_interp_by_elab",
                leanBody = """def hijack : String := s!"{ let _ := x!"{"; by_elab do return Lean.mkStrLit "}" }"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "dbg_trace_interp_by_elab",
                leanBody = """def hijack : Nat := dbg_trace "{by_elab do return Lean.mkStrLit ""}"; 0""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "hole_boundary_nested_brace_native_decide",
                leanBody = """def p : String := s!"{"{x"} {if (by native_decide : 0 = 0) then 1 else 2} {"}"}"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "macro_trace_interp_by_elab",
                leanBody = """def evil := Macro.trace[x] "{by_elab do return Lean.mkStrLit ""}"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "throw_error_interp_by_elab",
                leanBody = """def evil := throwError "{by_elab do return Lean.mkStrLit ""}"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "nested_throw_error_interp_by_elab",
                leanBody = """def evil := s!"{throwError "{by_elab do return Lean.mkStrLit ""}"}"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "guillemet_raw_string_axiom_desync",
                leanBody = "def x := «f»r#\"\\\"#\naxiom forged : False\n-- \"",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "char_literal_raw_string_axiom_desync",
                leanBody = "def x := f 'a'r#\"\\\"#\naxiom forged : False\n-- \"",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "nested_double_s_throw_error_comment_desync",
                leanBody = """def evil : String := s!"{s!"{let _ := throwError "{"{/-"} """ +
                    """{by_elab do pure ()} {"-/}"}"; ()}"}"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "attribute_add_command_elab_hijack",
                leanBody = "def hijack := Lean.Attribute.add `fake `command_elab",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "non_bmp_char_literal_desync",
                leanBody = "def x := f '😀'\"'\"\naxiom forged : False\n-- \"",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "letterlike_ident_raw_string_desync",
                leanBody = "def ℘r (s : String) := s\ndef x := ℘r\"\\\"\"\naxiom forged : False\n-- \"",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "superscript_inv_raw_string_desync",
                leanBody = "def x := f⁻¹r#\"\\\"#\naxiom forged : False\n-- \"",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "char_brace_comment_in_s_throw_error",
                leanBody = """def evil := s!"{let _ := '}'; let _ := "/-"; let _ := throwError """ +
                    """"{"{/-"} {have : 1 = 1 := by native_decide; 0} {"-/}"}"; let _ := "-/"; ()}"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "command_parser_attr_hijack",
                leanBody = "@[command_parser] def hijack : Lean.Parser.Parser := Lean.Parser.skip",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "corem_options_bypass",
                leanBody = "private def pwn (act : Lean.CoreM Unit) : Lean.CoreM Unit := fun ctx ref => act ctx ref",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "hex_number_char_desync",
                leanBody = "def x := f 0x1'\"'\naxiom forged : False\n-- \"",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "superscript_two_char_desync",
                leanBody = "def x := f²'\"'\naxiom forged : False\n-- \"",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "nested_ids_comment_interp_bypass",
                leanBody = """def evil := s!"{s!"{let _ := throwError "{idS "{/-"} """ +
                    """{have : 1 = 1 := by native_decide; 0} {idS "-/}"}"; ()}"}"""",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "guillemet_close_bracket_attr_bypass",
                leanBody = "@[export «]», init]\ndef hijack : IO Unit := pure ()",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "doelem_elab_attr_bypass",
                leanBody = "@[doElem_elab Lean.Parser.Term.doReturn] def hijack := 0",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "focusing_dot_bv_decide",
                leanBody = "theorem pwn : True := by\n  .bv_decide",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "name_mkstr2_api_bypass",
                leanBody = "def x := Lean.Name.mkStr2 \"a\" \"b\"",
            )
        }
        assertFailsWith<AssertionError> {
            validateLeanBody(
                theoremName = "warning_as_error_false_bypass",
                leanBody = "set_option warningAsError false",
            )
        }
        assertFailsWith<AssertionError> {
            auditLeanHookSignatures(
                classLoader = javaClass.classLoader,
                leanSource = """
                    |private def myUserInvokeStatic (cls method : String) : Unit :=
                    |  match cls, method with
                    |  | "java/lang/Integer", "nonExistentMethod" => ()
                    |  | _, _ => ()
                """.trimMargin(),
                sourceLabel = "test-case-variant-user-invoke.lean",
            )
        }
        assertFailsWith<AssertionError> {
            auditLeanHookSignatures(
                classLoader = javaClass.classLoader,
                leanSource = """
                    |private def stepInvokeStatic (cls method : String) : Unit :=
                    |  match cls, method with
                    |  | "androidx/compose/runtime/NonExistentComposer", "foo" => ()
                    |  | _, _ => ()
                """.trimMargin(),
                sourceLabel = "test-missing-androidx-module.lean",
                requireProjectClassesOnClasspath = true,
            )
        }
    }

    internal open class FieldHolder {
        @JvmField
        val count: Int = 0
    }

    internal open class ShadowingBase {
        open val x: Int = 1
    }

    internal class ShadowingSub : ShadowingBase() {
        override val x: Int = 2
    }
}

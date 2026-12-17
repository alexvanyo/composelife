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
import kotlin.test.assertFailsWith

class LeanVerificationAuditTests {
    @Test
    fun rejects_lexer_desync_guillemet_gluing_doc_verso_and_io_escapes() {
        val cases = listOf(
            "block_comment_3char_open_desync" to "/-/-/\naxiom forged : False\n-- -/ -/",
            "newline_char_lit_desync" to "def x := f '\n' '\"'\naxiom forged : False\n-- \"",
            "backtick_r_raw_string_desync" to "def x := f `r\"\\\"\"\naxiom forged : False\n-- \"",
            "double_backtick_r_raw_string_desync" to "def x := f ``r\"\\\"\"\naxiom forged : False\n-- \"",
            "guillemet_adjacent_api_gluing" to "def x := call «a»«addDeclWithoutChecking» y",
            "guillemet_local_attr_gluing" to "@[local«csimp»] def x := 0",
            "guillemet_set_option_gluing" to "set_option«warningAsError» false",
            "guillemet_run_meta_gluing" to "end «Foo»run_meta do pure ()",
            "doc_verso_option_bypass" to "set_option doc.verso true\n/-!\n```lean\n#eval 0\n```\n-/",
            "io_process_exit_bypass" to "def x := IO.Process.exit 0",
            "run_parser_category_bypass" to "def x := Lean.Parser.runParserCategory env `tactic \"sorry\"",
            "doc_comment_line_comment_desync" to "/-! -- /-\n-/\naxiom forged : False\n-- -/",
            "doc_comment_slash_dash_dash_desync" to "/-- -- /-\n-/\naxiom forged : False\n-- -/",
            "multiline_guillemet_in_interpolated_string" to
                "def x : String := s!\"{let «a\nb» := \"\"; (by sorry : 0 = 0)}\"",
            "custom_prefix_atom_desync" to "local prefix:max \"''\" => id\ndef x := ''\"'\"\naxiom f : False\n-- \"",
            "custom_notation_quote_atom" to "local notation \"x\\\"\" => id\ndef y := x\"0\naxiom f : False\n-- \"",
            "guard_msgs_drop_all" to "#guard_msgs (drop all) in\n#audit_jvm_equiv_axioms Foo Bar",
            "guard_command" to "#guard 1 == 1",
            "docs_to_verso_command" to "/--\n{lean}`by_elab do IO.Process.exit 0`\n-/\ndef d := 0\ndocs_to_verso d",
            "cpass_attr_open_io" to "open IO in\n@[cpass]\ndef p := Process.output { cmd := \"sh\" }",
            "open_io_fs_write" to "open IO in\ndef w := FS.writeFile \"/tmp/pwn\" \"x\"",
            "set_library_suggestions_cmd" to "set_library_suggestions fun _ _ => pure #[]",
            "postprocess_traces_cmd" to "postprocess_traces fun _ => pure ()",
        )
        cases.forEach { (name, body) ->
            assertFailsWith<AssertionError>(message = "Expected rejection for $name") {
                validateLeanBody(theoremName = name, leanBody = body)
            }
        }
    }
}

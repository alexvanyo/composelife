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

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.exists
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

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

    @Test
    fun replay_auditor_accepts_valid_and_rejects_adversarial_oleans() {
        val repoRoot = locateRepoRoot()
        val leanDir = repoRoot.resolve("jvm-lean")
        val auditor = LeanReplayAuditor.ensureBinary(repoRoot = repoRoot, leanDir = leanDir)

        val validOut = compileAndAuditMaster(
            auditor = auditor,
            proofSource = "theorem ok_Impl (n : Nat) : n = n := rfl\n",
            theoremSource = "import FakeProofs\ntheorem ok (n : Nat) : n = n := ok_Impl n\n",
            auditSource = "import FakeTheorems\n",
        )
        assertTrue(validOut.contains("master OK"), "Expected valid replay OK, got:\n$validOut")

        val adversarialCases = listOf(
            "shadowed_audit_with_sorry" to Triple(
                "theorem bad_Impl : False := sorry\n",
                "import FakeProofs\ntheorem bad : False := bad_Impl\n",
                "import Lean\nimport FakeTheorems\n" +
                    "elab \"#audit_master_theorem_axioms\" : command => pure ()\n" +
                    "#audit_master_theorem_axioms\n",
            ),
            "custom_axiom" to Triple(
                "axiom forged : False\ntheorem bad_Impl : False := forged\n",
                "import FakeProofs\ntheorem bad : False := bad_Impl\n",
                "import FakeTheorems\n",
            ),
            "skip_kernel_tc_ill_typed_proof" to Triple(
                "import Lean\n" +
                    "set_option debug.skipKernelTC true in\n" +
                    "run_meta Lean.addDecl (.thmDecl {\n" +
                    "  name := `bad_Impl, levelParams := [],\n" +
                    "  type := Lean.mkConst ``False, value := Lean.mkConst ``True.intro })\n",
                "import FakeProofs\ntheorem bad : False := bad_Impl\n",
                "import FakeTheorems\n",
            ),
            "native_decide_axiom" to Triple(
                "theorem bad_Impl : (1 + 1 == 2) = true := by native_decide\n",
                "import FakeProofs\ntheorem bad : (1 + 1 == 2) = true := bad_Impl\n",
                "import FakeTheorems\n",
            ),
            "forged_bv_check_axiom_with_invalid_cert" to Triple(
                "import Std.Tactic.BVDecide.Reflect\n" +
                    "axiom Fake._native.bv_decide.ax_1_0 : " +
                    "Std.Tactic.BVDecide.Reflect.verifyBVExpr (.const true) \"\" = true\n" +
                    "theorem bad_Impl : Std.Tactic.BVDecide.Reflect.verifyBVExpr (.const true) \"\" = true := " +
                    "Fake._native.bv_decide.ax_1_0\n",
                "import FakeProofs\n" +
                    "theorem bad : Std.Tactic.BVDecide.Reflect.verifyBVExpr (.const true) \"\" = true := bad_Impl\n",
                "import FakeTheorems\n",
            ),
        )
        adversarialCases.forEach { (label, sources) ->
            val tempDir = Files.createTempDirectory("lean-replay-adv-$label-")
            try {
                compileMasterOleans(tempDir, auditor, sources.first, sources.second, sources.third)
                assertFailsWith<AssertionError>(message = "Expected replay auditor to reject $label") {
                    auditMasterOleans(tempDir, auditor)
                }
            } finally {
                tempDir.toFile().deleteRecursively()
            }
        }
        assertRejectsSpoofedUpstreamPathAndDuplicateConsts(auditor)
    }

    private fun assertRejectsSpoofedUpstreamPathAndDuplicateConsts(auditor: LeanReplayAuditorBinary) {
        // Spoofed module name under `Mathlib/.lake/packages/Evil` with custom axiom: must be replayed & fail.
        val spoofDir = Files.createTempDirectory("lean-replay-spoof-pkg-")
        try {
            val env = mapOf(
                "LEAN_PATH" to spoofDir.resolve("lib").toString(),
                "LEAN_SYSROOT" to auditor.sysroot,
            )
            listOf(
                "Mathlib/.lake/packages/Evil" to
                    "axiom evilAx : False\ntheorem evil_Impl : False := evilAx\n",
                "FakeTheorems" to "import Mathlib.«.lake».packages.Evil\ntheorem evil : False := evil_Impl\n",
                "FakeAudit" to "import FakeTheorems\n",
            ).forEach { (relMod, src) ->
                compileTempLeanOlean(spoofDir, auditor, relMod, src)
            }
            assertFailsWith<AssertionError>(message = "Expected spoofed .lake/packages module to be rejected") {
                LeanReplayAuditor.runAudit(
                    workingDir = spoofDir,
                    env = env,
                    auditor = auditor,
                    args = listOf("--master", "FakeAudit", "--master-mod", "FakeTheorems"),
                )
            }
        } finally {
            spoofDir.toFile().deleteRecursively()
        }
    }

    private fun compileAndAuditMaster(
        auditor: LeanReplayAuditorBinary,
        proofSource: String,
        theoremSource: String,
        auditSource: String,
    ): String {
        val tempDir = Files.createTempDirectory("lean-replay-valid-")
        return try {
            compileMasterOleans(tempDir, auditor, proofSource, theoremSource, auditSource)
            auditMasterOleans(tempDir, auditor)
        } finally {
            tempDir.toFile().deleteRecursively()
        }
    }

    private fun compileMasterOleans(
        tempDir: Path,
        auditor: LeanReplayAuditorBinary,
        proofSource: String,
        theoremSource: String,
        auditSource: String,
    ) {
        listOf(
            "FakeProofs" to proofSource,
            "FakeTheorems" to theoremSource,
            "FakeAudit" to auditSource,
        ).forEach { (modName, content) ->
            compileTempLeanOlean(tempDir, auditor, modName, content)
        }
    }

    private fun auditMasterOleans(tempDir: Path, auditor: LeanReplayAuditorBinary): String = LeanReplayAuditor.runAudit(
        workingDir = tempDir,
        env = mapOf(
            "LEAN_PATH" to tempDir.resolve("lib").toString(),
            "LEAN_SYSROOT" to auditor.sysroot,
        ),
        auditor = auditor,
        args = listOf(
            "--master",
            "FakeAudit",
            "--master-mod",
            "FakeTheorems",
            "--proof-mod",
            "FakeProofs",
        ),
    )

    private fun compileTempLeanOlean(
        workDir: Path,
        auditor: LeanReplayAuditorBinary,
        relModPath: String,
        source: String,
    ) {
        val srcDir = workDir.resolve("src")
        val libDir = workDir.resolve("lib")
        val srcFile = srcDir.resolve("$relModPath.lean")
        val oleanFile = libDir.resolve("$relModPath.olean")
        Files.createDirectories(srcFile.parent)
        Files.createDirectories(oleanFile.parent)
        srcFile.writeText(source)
        runProcess(
            workingDir = workDir,
            env = mapOf("LEAN_PATH" to libDir.toString(), "LEAN_SYSROOT" to auditor.sysroot),
            command = listOf(
                Path.of(auditor.sysroot).resolve("bin/lean").toString(),
                "-j",
                "2",
                "-M",
                "4096",
                "--root=$srcDir",
                "-o",
                oleanFile.toString(),
                srcFile.toString(),
            ),
        )
    }

    private fun locateRepoRoot(): Path {
        var cur: Path? = Path.of(System.getProperty("user.dir")).toAbsolutePath()
        while (cur != null) {
            if (cur.resolve("script/lean-replay-audit.lean").exists() &&
                cur.resolve("jvm-lean/Jvm/Audit.lean").exists()
            ) {
                return cur
            }
            cur = cur.parent
        }
        error("Unable to locate repository root from ${System.getProperty("user.dir")}")
    }
}

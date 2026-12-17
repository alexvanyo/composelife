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

import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

private val allowedAxioms = setOf("propext", "Classical.choice", "Quot.sound")

private val forbiddenLeanBodyRules = listOf(
    "bv_decide" to Regex("""\bbv_decide\b"""),
    "native_decide" to Regex("""\bnative_decide\b"""),
    "axiom" to Regex("""\baxiom\b"""),
    "unsafe" to Regex("""\bunsafe\b"""),
    "partial" to Regex("""\bpartial\b"""),
    // Anything that runs metaprograms could add declarations (such as forged axioms) or bypass the kernel.
    "run_meta" to Regex("""\brun_meta\b"""),
    "run_elab" to Regex("""\brun_elab\b"""),
    "run_cmd" to Regex("""\brun_cmd\b"""),
    "run_tac" to Regex("""\brun_tac\b"""),
    "by_elab" to Regex("""\bby_elab\b"""),
    "#eval/#exit/#guard" to Regex("""(?<![A-Za-z0-9_])#(?:eval|exit|guard(?:_msgs|_panic)?)\b"""),
    "elab" to Regex("""\b(?:builtin_)?elab(?:_rules)?\b"""),
    "macro" to Regex("""\b(?:builtin_)?macro(?:_rules)?\b"""),
    "notation/operator" to Regex("""(?<![`.\w])(?:notation|prefix|infix|infixl|infixr|postfix)(?![`.\w])"""),
    "simproc" to Regex(
        """\b(?:builtin_)?(?:d?simproc(?:_decl)?|cbv_simproc(?:_decl)?|sevalproc|grind_propagator)\b""",
    ),
    "syntax" to Regex(
        """\b(?:(?:builtin_)?syntax|declare_syntax_cat|register_simp_attr|register_option|""" +
            """register_label_attr|register_tactic_extension|register_linter_set|register_error_explanation|""" +
            """register_grind_attr|register_sym_simp_attr|docs_to_verso|postprocess_traces|""" +
            """set_library_suggestions)\b""",
    ),
    "initialize" to Regex("""\b(?:builtin_)?initialize\b"""),
    "debug/trust/warningAsError/warn.sorry/doc.verso option" to
        Regex("""\bset_option\s+(?:debug|trust|warningAsError|warn\.sorry|sorryAsError|doc\.verso)"""),
    "sorry" to Regex("""\bsorry\b"""),
    "admit" to Regex("""\badmit\b"""),
    "message interpolation (m!...)" to Regex("""(?<![`.\w])m!(?![`.\w'!])"""),
    "environment/state mutation or dynamic syntax API" to
        Regex(
            """(?<![`\w])(?:addDecl|addDeclCore|addDeclWithoutChecking|addAndCompile\w*|""" +
                """setEnv|modifyEnv|Environment\.add|Attribute\.add|\bAttribute\b|\bEnvironment\b|""" +
                """liftCoreM|CoreM|monadLift|\bliftM\b|modifyThe|modifyGetThe|setThe|withReader|withTheReader|""" +
                """MonadState|MonadStateOf|MonadEnv|Core\.State|Core\.Context|Lean\.Core|""" +
                """Options\.insert|Options\.set|DataValue(?:\.\w+)?|KVMap|IO\.Ref|ST\.Ref|""" +
                """withOptions|setBool|toName|Name\.str|Name\.mkStr\w*|mkAuxTheorem\w*|mkAuxLemma\w*|""" +
                """mkAuxDefinition\w*|mkAtom|mkNode|Syntax\.node|Syntax\.atom|Elab\.Command|CommandElab|TermElab|""" +
                """commandElabAttribute|termElabAttribute|tacticElabAttribute|macroAttribute|""" +
                """implementedByAttr|csimpAttr|initAttr|builtinInitAttr|""" +
                """PersistentEnvExtension|SimplePersistentEnvExtension|ScopedEnvExtension|""" +
                """EnvExtension|BVDecide\.(?:Frontend|LRAT|External|eval\w*)|Elab\.Tactic\.BVDecide|""" +
                """BVTrace(?:\.\w+)?|evalBvDecide|evalBvTrace\w*|bvDecide|""" +
                """IO\.Process|Process\.(?:exit|output|spawn|run|Child|Stdio)|IO\.FS|""" +
                """FS\.(?:writeFile|writeBinFile|readFile|readBinFile|Handle|removeFile|removeDir|""" +
                """createDir|rename|Stream|lines|withFile)|runParserCategory\w*|Parser\.parse\w*|mkInputContext|""" +
                """command_elab|term_elab|doElem_elab|inductive_elab|implemented_by|csimp|""" +
                """command_parser|term_parser|tactic_parser|doElem_parser|attr_parser|prio_parser|""" +
                """stx_parser|prec_parser|trailing_parser|leading_parser|category_parser)(?![`\w])|""" +
                """\.(?:options|env)\b|\bopen\s+(?:Lean\.Core|IO)\b""",
        ),
)

private val forbiddenLeanAttrPattern = Regex(
    """\b(?:builtin_)?(?:implemented_by|extern|csimp|cpass|command_elab|term_elab|tactic_elab|doElem_elab|""" +
        """inductive_elab|elab_as_elim|tactic|grind_tactic|try_tactic|macro|init|app_elaborator|""" +
        """simproc|dsimproc|cbv_simproc|sym_simproc|sym_dsimproc|sym_discharger|seval|sevalproc|""" +
        """grind_propagator|doElem_control_info|quot_precheck|doc_role|doc_code_block|""" +
        """doc_directive|doc_command|doc_code_suggestions|doc_code_block_suggestions|doc_inline_md|""" +
        """doc_block_md|deferred_doc_check|delab|app_unexpander|unexpander|library_suggestions|""" +
        """frameproc|try_suggestion|formatter|parenthesizer|category_parenthesizer|""" +
        """command_code_action|hole_code_action|server_rpc_method|register_grind_attr|""" +
        """register_sym_simp_attr|""" +
        """command_parser|term_parser|tactic_parser|doElem_parser|attr_parser|prio_parser|""" +
        """stx_parser|prec_parser|parser|trailing_parser|leading_parser|category_parser)\b""",
)

private val rawKernelBypassPattern = Regex(
    """\b(?:debug\.skipKernelTC|debug\.byAsSorry|debug\.proofAsSorry|debug\.terminalTacticsAsSorry|""" +
        """skipKernelTC|byAsSorry|proofAsSorry|terminalTacticsAsSorry|doc\.verso|docs_to_verso)\b""",
)

private val leanGuillemetIdentPattern = Regex("""«[^»]*»""")

internal fun validateLeanBody(theoremName: String, leanBody: String) {
    assertFalse(
        rawKernelBypassPattern.containsMatchIn(leanBody),
        "Theorem $theoremName body references a forbidden kernel-bypass option.",
    )
    val rawViews = stripLeanCommentsAndStringsViews(leanBody)
    val matchedAttr = rawViews.any { rawView ->
        findBalancedLeanAttributeBlocks(rawView).any { (_, block) ->
            forbiddenLeanAttrPattern.containsMatchIn(block)
        }
    }
    val matched = if (matchedAttr) {
        "implemented_by/extern/csimp/elab/simproc/tactic/init attribute"
    } else {
        val codeViews = (
            rawViews.map(::normalizeLeanGuillemets) +
                rawViews.map { it.replace(leanGuillemetIdentPattern, " __g__ ") }
            ).distinct()
        codeViews.firstNotNullOfOrNull { codeOnly ->
            forbiddenLeanBodyRules.firstNotNullOfOrNull { (label, regex) ->
                if (regex.containsMatchIn(codeOnly)) label else null
            }
        }
    }
    assertTrue(
        matched == null,
        "Theorem $theoremName body contains forbidden Lean construct `$matched`.",
    )
}

internal fun buildKernelAxiomAuditSnippet(spec: JvmBytecodeVerificationSpec, theoremName: String): String = """
    |run_meta do
    |  let env ← _root_.Lean.MonadEnv.getEnv
    |  let thmName : _root_.Lean.Name := ``_root_.$theoremName
    |  let some ci := env.find? thmName |
    |    _root_.Lean.throwError m!"Expected proven theorem {thmName} in environment."
    |  unless ci matches .thmInfo _ do
    |    _root_.Lean.throwError m!"Declaration {thmName} must be a theorem, not an axiom or definition."
    |  let ns : _root_.Lean.Name := `${spec.realBytecodeNamespace}
    |  _root_.Jvm.auditLiftedDescArityM ns
    |  let some realModIdx := env.getModuleIdx? `RealJvmBytecode |
    |    _root_.Lean.throwError m!"Expected RealJvmBytecode module in environment."
    |  let arityName := _root_.Lean.Name.str ns "liftedDescArity"
    |  unless env.getModuleIdxFor? arityName == some realModIdx do
    |    _root_.Lean.throwError m!"Expected {arityName} to originate from RealJvmBytecode."
    |  let realProgs := ci.type.getUsedConstants.filter (fun c =>
    |    ns.isPrefixOf c && env.getModuleIdxFor? c == some realModIdx && c.toString.endsWith "_prog")
    |  unless ← realProgs.anyM (_root_.Jvm.provesExecutionOfM ci.type) do
    |    _root_.Lean.throwError
    |      m!"Theorem {thmName} must conclude non-trivially about running (`runJvm*`) lifted real bytecode under {ns}."
    |  _root_.Lean.Meta.forallTelescope ci.type fun fvars _ => do
    |    for fv in fvars do
    |      let h ← _root_.Lean.Meta.inferType fv
    |      if ← realProgs.anyM (_root_.Jvm.assumesProgM h) then
    |        _root_.Lean.throwError
    |          m!"Theorem {thmName} must not assume running or constraining real bytecode in a hypothesis."
    |  let bad ← _root_.Jvm.nonStandardAxioms thmName
    |  unless bad.isEmpty do
    |    _root_.Lean.throwError m!"Theorem depended on non-standard axioms: {bad.toList}"
""".trimMargin()

internal fun assertAxiomsAreStandard(theoremName: String, leanOutput: String) {
    assertFalse(
        leanOutput.contains("sorryAx"),
        "Theorem $theoremName relied on sorryAx!\n$leanOutput",
    )
    val lines = leanOutput.lines().map { it.trim() }
    val startIndex = lines.indexOfLast { it.startsWith("'$theoremName' ") }
    assertTrue(
        startIndex >= 0,
        "Expected `#print axioms $theoremName` output in Lean stdout.\n$leanOutput",
    )
    val firstLine = lines[startIndex]
    val noAxiomsMarker = "'$theoremName' does not depend on any axioms"
    if (firstLine == noAxiomsMarker) {
        return
    }
    val dependsPrefix = "'$theoremName' depends on axioms: ["
    assertTrue(
        firstLine.startsWith(dependsPrefix),
        "Malformed axioms output for $theoremName: $firstLine\n$leanOutput",
    )
    val endIndex = (startIndex until lines.size).firstOrNull { lines[it].endsWith("]") }
    assertTrue(
        endIndex != null,
        "Malformed axioms output for $theoremName: $firstLine\n$leanOutput",
    )
    val combined = lines.subList(startIndex, endIndex + 1).joinToString(" ")
    val axioms = combined.substring(dependsPrefix.length, combined.length - 1)
        .split(',')
        .map { it.trim() }
        .filter { it.isNotEmpty() }
    // `bv_check` axioms are only name-checked here; the kernel audit snippet re-runs each one's certificate.
    val unexpected = axioms.filterNot { axiom ->
        axiom in allowedAxioms || "._native.bv_decide." in axiom
    }
    assertEquals(
        emptyList(),
        unexpected,
        "Theorem $theoremName depends on non-standard axioms: $unexpected\n$leanOutput",
    )
}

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

package com.alexvanyo.composelife.buildlogic

import org.gradle.api.Action
import org.gradle.api.DefaultTask
import org.gradle.api.Named
import org.gradle.api.NamedDomainObjectContainer
import org.gradle.api.file.ConfigurableFileCollection
import org.gradle.api.file.DirectoryProperty
import org.gradle.api.file.RegularFileProperty
import org.gradle.api.model.ObjectFactory
import org.gradle.api.provider.ListProperty
import org.gradle.api.provider.MapProperty
import org.gradle.api.provider.Property
import org.gradle.api.tasks.Classpath
import org.gradle.api.tasks.Input
import org.gradle.api.tasks.InputDirectory
import org.gradle.api.tasks.InputFile
import org.gradle.api.tasks.InputFiles
import org.gradle.api.tasks.Internal
import org.gradle.api.tasks.Optional
import org.gradle.api.tasks.OutputDirectory
import org.gradle.api.tasks.OutputFile
import org.gradle.api.tasks.PathSensitive
import org.gradle.api.tasks.PathSensitivity
import org.gradle.api.tasks.TaskAction
import org.gradle.process.ExecOperations
import org.gradle.work.DisableCachingByDefault
import java.io.File
import java.util.zip.ZipFile
import javax.inject.Inject

abstract class LeanExtension @Inject constructor(objects: ObjectFactory) {
    abstract val target: Property<String>

    abstract val packageName: Property<String>

    abstract val leanDirectory: DirectoryProperty

    abstract val leanBinary: Property<String>

    abstract val kotlinBytecodeClassPaths: ListProperty<String>

    /**
     * Extra-project dependency JVM `.class` paths (e.g., `"androidx/compose/ui/unit/IntOffset.class"`)
     * extracted directly from the desktop compile classpath JARs and lifted alongside
     * [kotlinBytecodeClassPaths] into `KotlinJvmBytecode.lean`.
     */
    abstract val dependencyBytecodeClassPaths: ListProperty<String>

    /**
     * Hand-written Kotlin methods (`<internal class name>.<method>`) that are known not to lift into the verified
     * instruction subset. Every other method in [kotlinBytecodeClassPaths] must lift, and every listed method must
     * still exist and still fail to lift, so this list is an explicit, reviewed record of unverified bytecode.
     */
    abstract val kotlinBytecodeUnliftedMethods: ListProperty<String>

    /**
     * Sibling Gradle project paths (e.g., `":geometry"`, `":navigation"`) whose `lean/` packages
     * this module's Lean package depends on. Wires `verifyLean`, `verifyLeanJvmBytecode`, and
     * `desktopTest` task dependencies and input files so upstream changes trigger re-verification.
     */
    abstract val leanDependencies: ListProperty<String>

    /**
     * Enables SC-DRF concurrency lifting (`--allow-concurrency` on `script/jvm-bytecode2lean.py`),
     * permitting `monitorenter`/`monitorexit` and `ACC_SYNCHRONIZED` methods and emitting
     * volatile/final/synchronized field metadata into `KotlinJvmBytecode.lean`.
     */
    abstract val allowConcurrency: Property<Boolean>

    val entries: NamedDomainObjectContainer<LeanCodegenEntry> =
        objects.domainObjectContainer(LeanCodegenEntry::class.java)

    fun entries(action: Action<NamedDomainObjectContainer<LeanCodegenEntry>>) {
        action.execute(entries)
    }
}

abstract class LeanCodegenEntry @Inject constructor(private val name: String) : Named {
    override fun getName(): String = name

    abstract val leanFile: Property<String>

    abstract val outputFile: RegularFileProperty

    abstract val packageName: Property<String>

    /**
     * Whether to pass `compiler.kotlin.typedArrays` when generating. It must match the `set_option` of the Lean
     * file (and of the modules it uses with primitive arrays): the backend reads the option from the command line
     * for signatures, and from the file for function bodies.
     */
    abstract val typedArrays: Property<Boolean>
}

data class LeanEntrySpec(
    val leanFile: String,
    val outputFile: String,
    val packageName: String,
    val typedArrays: Boolean,
) : java.io.Serializable

@DisableCachingByDefault(because = "Downloads external cache from Lake")
abstract class CacheLeanTask @Inject constructor(private val execOperations: ExecOperations) : DefaultTask() {
    @get:Internal
    abstract val workingDir: DirectoryProperty

    @TaskAction
    fun cache() {
        val workDir = this@CacheLeanTask.workingDir.get().asFile
        val hasMathlib = listOf("lakefile.toml", "lakefile.lean").any { name ->
            File(workDir, name).takeIf { it.exists() }?.readText()?.contains("mathlib") == true
        }
        if (!hasMathlib) return
        execOperations.exec {
            workingDir = workDir
            environment("ELAN_NO_OVERRIDE_NOTICE", "1")
            commandLine("lake", "exe", "cache", "get")
            isIgnoreExitValue = true
        }
    }
}

@DisableCachingByDefault(because = "Lake verification handles its own caching")
abstract class VerifyLeanTask @Inject constructor(private val execOperations: ExecOperations) : DefaultTask() {
    @get:Internal
    abstract val workingDir: DirectoryProperty

    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputFiles
    abstract val leanFiles: ConfigurableFileCollection

    @get:Input
    abstract val target: Property<String>

    @get:Input
    abstract val moduleNamespace: Property<String>

    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputFile
    abstract val auditLeanFile: RegularFileProperty

    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputFile
    abstract val replayAuditScript: RegularFileProperty

    @get:Internal
    abstract val replayCacheDir: DirectoryProperty

    @get:Internal
    abstract val dependencyLeanDirs: ListProperty<String>

    @get:Internal
    abstract val leanThreads: Property<Int>

    @get:OutputFile
    abstract val stampFile: RegularFileProperty

    init {
        // The real outputs are Lake's `.lake/build` artifacts, which are too large to snapshot and are also written
        // by the bytecode tasks. Only trust the stamp while Lake's build of the target still exists, so a
        // `lake clean` (or deleted `.lake`) reruns `lake build` instead of leaving later tasks with missing oleans.
        outputs.upToDateWhen { lakeBuildArtifactsPresent() }
    }

    private fun lakeBuildArtifactsPresent(): Boolean {
        val libDir = File(workingDir.get().asFile, ".lake/build/lib")
        val libLeanDir = File(libDir, "lean")
        if (libLeanDir.listFiles { file -> file.extension == "olean" }.isNullOrEmpty()) return false
        val (libName, facet) = target.get().split(':', limit = 2).let { it[0] to it.getOrNull(1) }
        return facet != "static" || libDir.listFiles()?.any { it.name.endsWith("_$libName.a") } == true
    }

    @TaskAction
    fun verify() {
        val workDir = this@VerifyLeanTask.workingDir.get().asFile
        execOperations.exec {
            workingDir = workDir
            environment("ELAN_NO_OVERRIDE_NOTICE", "1")
            environment("LEAN_NUM_THREADS", leanThreads.get().toString())
            commandLine("lake", "build", "--wfail", target.get())
        }
        val replayBinary = LeanReplayAuditor.ensureBinary(
            execOperations = execOperations,
            workingDir = workDir,
            auditLeanFile = auditLeanFile.get().asFile,
            replayScriptFile = replayAuditScript.get().asFile,
            cacheRootDir = replayCacheDir.get().asFile,
        )
        val ns = moduleNamespace.get()
        LeanReplayAuditor.runAudit(
            execOperations = execOperations,
            workingDir = workDir,
            auditor = replayBinary,
            args = listOf(
                "--master",
                "AxiomAudit",
                "--master-mod",
                "${ns}Theorems",
                "--master-prefix",
                "theorems",
                "--proof-mod",
                "${ns}Proofs",
                "--proof-prefix",
                "proofs",
            ),
        )
        val stamp = stampFile.get().asFile
        stamp.parentFile.mkdirs()
        stamp.writeText("${target.get()}\n")
    }
}

@DisableCachingByDefault(because = "Lean compiler handles its own compilation caching")
abstract class GenerateLeanKotlinTask @Inject constructor(private val execOperations: ExecOperations) : DefaultTask() {
    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputFiles
    abstract val leanFiles: ConfigurableFileCollection

    @get:Input
    abstract val leanBinary: Property<String>

    @get:Internal
    abstract val workingDir: DirectoryProperty

    @get:Internal
    abstract val leanThreads: Property<Int>

    @get:Internal
    abstract val leanMaxMemoryMb: Property<Int>

    @get:Input
    abstract val packageName: Property<String>

    @get:Input
    abstract val entries: MapProperty<String, LeanEntrySpec>

    @get:OutputDirectory
    abstract val generatedSourcesDir: DirectoryProperty

    @TaskAction
    fun generate() {
        val outDir = generatedSourcesDir.get().asFile
        if (outDir.exists()) {
            outDir.deleteRecursively()
        }
        outDir.mkdirs()

        val configuredEntries = entries.get()
        if (configuredEntries.isEmpty()) {
            return
        }

        val binary = File(leanBinary.get())
        check(binary.exists() && binary.canExecute()) {
            "Lean binary not found or not executable at '${binary.absolutePath}'. " +
                "Please set the 'leanBinary' Gradle property, LEAN_BINARY environment variable, " +
                "or run ./script/build-custom-lean.sh to build the custom Lean compiler (branch av/jvm)."
        }

        val workDir = workingDir.get().asFile
        val leanPath = File(workDir, ".lake/build/lib/lean").absolutePath

        configuredEntries.forEach { (_, spec) ->
            val outFile = File(spec.outputFile)
            outFile.parentFile.mkdirs()
            execOperations.exec {
                workingDir = workDir
                environment("LEAN_PATH", leanPath)
                commandLine(
                    leanBinary.get(),
                    "-j",
                    leanThreads.get().toString(),
                    "-M",
                    leanMaxMemoryMb.get().toString(),
                    "-DwarningAsError=true",
                    "-Dcompiler.kotlin.pruneUnreachable=true",
                    "-Dcompiler.kotlin.package=${spec.packageName}",
                    "-Dcompiler.kotlin.typedArrays=${spec.typedArrays}",
                    "-K",
                    outFile.absolutePath,
                    spec.leanFile,
                )
            }
        }
    }
}

@DisableCachingByDefault(because = "Generated Kotlin check runs during build verification")
abstract class CheckLeanGeneratedKotlinTask : DefaultTask() {
    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputDirectory
    abstract val generatedSourcesDir: DirectoryProperty

    @get:Input
    abstract val expectOutputs: Property<Boolean>

    @get:OutputFile
    abstract val stampFile: RegularFileProperty

    @TaskAction
    fun check() {
        val dir = generatedSourcesDir.get().asFile
        val ktFiles = if (dir.exists()) {
            dir.walkTopDown().filter { it.extension == "kt" }.toList()
        } else {
            emptyList()
        }
        if (expectOutputs.getOrElse(true)) {
            check(ktFiles.isNotEmpty()) {
                "Expected generated Kotlin files in $dir, but found none."
            }
        }
        val forbiddenPatterns = listOf(
            "BigInteger",
            "java.math",
            "import java.math",
        )
        for (file in ktFiles) {
            val content = file.readText()
            for (pattern in forbiddenPatterns) {
                if (content.contains(pattern)) {
                    error(
                        "Lean generated file ${file.name} violates formalization Rule R3: " +
                            "Production Lean code must use fixed-width types and never emit '$pattern'.",
                    )
                }
            }
        }
        val stamp = stampFile.get().asFile
        stamp.parentFile.mkdirs()
        stamp.writeText("checked ${ktFiles.size} file(s)\n")
    }
}

@DisableCachingByDefault(because = "Hygiene check runs during build verification")
abstract class CheckLeanBuildScriptHygieneTask : DefaultTask() {
    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputFile
    abstract val buildFile: RegularFileProperty

    @TaskAction
    fun check() {
        val content = buildFile.get().asFile.readText()
        val forbiddenTokens = listOf(
            "footerFile",
            "preambleFile",
            "-Dcompiler.kotlin.footer_file",
            "-Dcompiler.kotlin.preamble_file",
        )
        for (token in forbiddenTokens) {
            if (content.contains(token)) {
                error(
                    "Build script ${buildFile.get().asFile.name} violates formalization Rule R2: " +
                        "Found '$token'. Verbatim Kotlin code must not be constructed in build scripts.",
                )
            }
        }
    }
}

/**
 * Fails if a Lean source uses `bv_decide` or `bv_decide?` as a tactic, or declares an axiom.
 *
 * Bit-level proofs are committed as `bv_check` with a stored LRAT certificate (see `script/lean-bv-check.py`), so
 * builds never rerun the SAT solver. Both tactics add the same axioms as `bv_check`, so the axiom audit cannot tell
 * them apart. The audit accepts those axioms by their name and statement, which a hand-written `axiom` could copy;
 * rejecting `axiom` declarations leaves the tactic as the only way to add one.
 */
private val leanBvDecidePattern = Regex("""(?<![`\w])bv_decide\??(?![`\w])""")
private val leanAxiomPattern = Regex("""(?<![`.\w])axiom(?![`.\w])""")
private val leanGuillemetIdentPattern = Regex("""«[^»]*»""")
private val leanRawKernelBypassPattern = Regex(
    """\b(?:debug\.skipKernelTC|debug\.byAsSorry|debug\.proofAsSorry|debug\.terminalTacticsAsSorry|""" +
        """skipKernelTC|byAsSorry|proofAsSorry|terminalTacticsAsSorry|doc\.verso|docs_to_verso)\b""",
)
private val leanSyntaxKeywordPattern = Regex("""(?<![`.\w])(elab|macro|notation)(?![`.\w])""")
private val leanGuillemetSyntaxKeywordPattern = Regex(
    """«\s*(?:elab|macro|notation|prefix|infix|infixl|infixr|postfix)\s*»""",
)
private val leanSafeNotationPreservedPattern = Regex("""^notation\s+"[A-Za-z0-9_ℕℤℚ]+"\s*=>""")
private val leanSafeNotationNormPattern = Regex("""^notation\s+=>""")
private val leanPrecedingLocalPattern = Regex("""(?<![`.\w])local\s+$""")
private val leanSafeElabMacroPreservedPattern = Regex(
    """^(?:elab|macro)\s+(?:"[A-Za-z0-9_ \[\],;()]+"|[A-Za-z0-9_']+\s*:\s*[A-Za-z0-9_.]+(?:,\*)?)""" +
        """(?:\s+(?:"[A-Za-z0-9_ \[\],;()]+"|[A-Za-z0-9_']+\s*:\s*[A-Za-z0-9_.]+(?:,\*)?))*\s*:\s*""" +
        """(?:tactic|conv)\s*=>""",
)
private val leanSafeElabMacroNormPattern = Regex(
    """^(?:elab|macro)\s+(?:[A-Za-z0-9_']+\s*:\s*[A-Za-z0-9_.]+(?:,\*)?\s*)*:\s*(?:tactic|conv)\s*=>""",
)
private val leanSafeAxiomAuditElabPreservedPattern = Regex(
    """^elab\s+"#audit_master_theorem_(?:axioms|names)"\s*:\s*command\s*=>""",
)
private val leanSafeAxiomAuditElabNormPattern = Regex("""^elab\s+:\s*command\s*=>""")
private val leanAxiomAuditPathPattern = Regex("""^[^/]+/lean/AxiomAudit\.lean$""")
private val leanTcbAllowlist = setOf("jvm-lean/Jvm/Audit.lean", "jvm-lean/Jvm/Tactics.lean")
private val leanKotlinCodegenExternAllowlist = setOf("session-value/lean/SessionValue/Basic.lean")

private val leanForbiddenNonTcbRules = listOf(
    "set_option debug/trust/warningAsError/warn.sorry/doc.verso" to
        Regex("""\bset_option\s+(?:debug|trust|warningAsError|warn\.sorry|sorryAsError|doc\.verso)"""),
    "sorry/admit tactic" to Regex("""(?<![`\w])(?:sorry|admit)(?![`\w])"""),
    "native_decide tactic" to Regex("""(?<![`\w])native_decide(?![`\w])"""),
    "metaprogramming command (run_meta/run_elab/run_cmd/run_tac/by_elab)" to
        Regex("""(?<![`\w])(?:run_meta|run_elab|run_cmd|run_tac|by_elab)(?![`\w])"""),
    "unsafe declaration" to Regex("""(?<![`.\w])unsafe(?![`.\w])"""),
    "initialize/builtin_initialize" to Regex("""(?<![`.\w])(?:builtin_)?initialize(?![`.\w])"""),
    "#eval/#exit/#guard command" to Regex("""#(?:eval|exit|guard(?:_msgs|_panic)?)\b"""),
    "custom operator or metaprogramming directive (prefix/infix/postfix/docs_to_verso/postprocess_traces)" to Regex(
        """(?<![`.\w])(?:prefix|infix|infixl|infixr|postfix|docs_to_verso|postprocess_traces|""" +
            """set_library_suggestions|register_grind_attr|register_sym_simp_attr)(?![`.\w])""",
    ),
    "command/term elaborator, simproc, or elab_rules/macro_rules" to Regex(
        """(?<![`.\w])(?:(?:builtin_)?(?:elab_rules|macro_rules|syntax|d?simproc(?:_decl)?|""" +
            """cbv_simproc(?:_decl)?|sevalproc|grind_propagator)|declare_syntax_cat|""" +
            """builtin_elab|builtin_macro|register_simp_attr|register_option|register_label_attr|""" +
            """register_tactic_extension|register_linter_set|register_error_explanation)\b""",
    ),
    "message interpolation (m!...)" to Regex("""(?<![`.\w])m!(?![`.\w'!])"""),
    "environment/state mutation or dynamic syntax API" to Regex(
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

private val leanForbiddenAttrRules = listOf(
    "implemented_by/csimp/elab/parser/simproc/tactic/init/cpass attribute" to Regex(
        """\b(?:builtin_)?(?:implemented_by|csimp|cpass|command_elab|term_elab|tactic_elab|doElem_elab|""" +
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
    ),
    "extern attribute" to Regex("""\bextern\b"""),
)

private fun isAllowedSyntaxDeclAt(
    text: String,
    pos: Int,
    keyword: String,
    preserved: Boolean,
    isAxiomAudit: Boolean,
): Boolean {
    val tail = text.substring(pos)
    return when {
        keyword == "notation" && !isAxiomAudit -> {
            val before = text.substring(0, pos)
            val pattern = if (preserved) leanSafeNotationPreservedPattern else leanSafeNotationNormPattern
            leanPrecedingLocalPattern.containsMatchIn(before) && pattern.containsMatchIn(tail)
        }

        keyword == "elab" && isAxiomAudit -> {
            val pattern = if (preserved) leanSafeAxiomAuditElabPreservedPattern else leanSafeAxiomAuditElabNormPattern
            pattern.containsMatchIn(tail)
        }

        !isAxiomAudit -> {
            val pattern = if (preserved) leanSafeElabMacroPreservedPattern else leanSafeElabMacroNormPattern
            pattern.containsMatchIn(tail)
        }

        else -> false
    }
}

private fun findUnsafeSyntaxDecls(entry: LeanAuditEntry): List<String> {
    val hits = mutableListOf<String>()
    val isAxiomAudit = leanAxiomAuditPathPattern.matches(entry.relPath)
    val preserved = stripLeanCommentsPreservingStrings(entry.raw)
    for (rawView in entry.rawViews) {
        for (m in leanGuillemetSyntaxKeywordPattern.findAll(rawView)) {
            val lineNum = rawView.substring(0, m.range.first).count { it == '\n' } + 1
            hits += "${entry.file.path}:$lineNum: guillemet-wrapped syntax keyword ${m.value}"
        }
        for (m in leanSyntaxKeywordPattern.findAll(rawView)) {
            val pos = m.range.first
            val kw = m.groupValues[1]
            if (!isAllowedSyntaxDeclAt(preserved, pos, kw, preserved = true, isAxiomAudit = isAxiomAudit)) {
                val lineNum = rawView.substring(0, pos).count { it == '\n' } + 1
                hits += "${entry.file.path}:$lineNum: unsafe $kw declaration"
            }
        }
    }
    for (normView in entry.normViews) {
        for (m in leanSyntaxKeywordPattern.findAll(normView)) {
            val pos = m.range.first
            val kw = m.groupValues[1]
            if (!isAllowedSyntaxDeclAt(normView, pos, kw, preserved = false, isAxiomAudit = isAxiomAudit)) {
                val lineNum = normView.substring(0, pos).count { it == '\n' } + 1
                hits += "${entry.file.path}:$lineNum: unsafe $kw declaration"
            }
        }
    }
    return hits.distinct()
}

private data class LeanAuditEntry(
    val file: File,
    val relPath: String,
    val raw: String,
    val rawViews: List<String>,
    val normViews: List<String>,
)

@DisableCachingByDefault(because = "Scanning the sources is cheaper than caching the result")
abstract class CheckLeanBvCheckTask : DefaultTask() {
    @get:Internal
    abstract val repoRootPath: Property<String>

    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputFiles
    abstract val leanFiles: ConfigurableFileCollection

    @get:OutputFile
    abstract val stampFile: RegularFileProperty

    @TaskAction
    fun check() {
        val repoRoot = File(repoRootPath.get()).canonicalFile
        val files = leanFiles.files.sortedBy { it.path }
        val entries = files.map { file ->
            val relPath = file.canonicalFile.relativeTo(repoRoot).invariantSeparatorsPath
            val raw = file.readText()
            val rawViews = stripLeanCommentsAndStringsViews(raw)
            val normViews = (
                rawViews.map(::normalizeLeanGuillemets) +
                    rawViews.map { it.replace(leanGuillemetIdentPattern, " __g__ ") }
                ).distinct()
            LeanAuditEntry(file = file, relPath = relPath, raw = raw, rawViews = rawViews, normViews = normViews)
        }
        val uses = findMatches(entries, leanBvDecidePattern)
        check(uses.isEmpty()) {
            "Lean sources use bv_decide; replace it with bv_check of a stored certificate " +
                "(run script/lean-bv-check.py on bv_decide?):\n" + uses.joinToString("\n")
        }
        val axioms = findMatches(entries, leanAxiomPattern)
        check(axioms.isEmpty()) {
            "Lean sources declare axioms, which master theorems may not depend on:\n" + axioms.joinToString("\n")
        }
        val rawBypassHits = entries
            .filter { it.relPath !in leanTcbAllowlist }
            .flatMap { findRegexHits(it.file, it.raw, leanRawKernelBypassPattern) }
        check(rawBypassHits.isEmpty()) {
            "Lean sources reference forbidden kernel-bypass options:\n" + rawBypassHits.joinToString("\n")
        }
        checkForbiddenNonTcbRules(entries)
        checkForbiddenAttrRules(entries)
        val unsafeSyntaxHits = entries
            .filter { it.relPath !in leanTcbAllowlist }
            .flatMap(::findUnsafeSyntaxDecls)
        check(unsafeSyntaxHits.isEmpty()) {
            "Lean sources use unsafe elab/macro/notation declarations outside TCB allowlist:\n" +
                unsafeSyntaxHits.joinToString("\n")
        }
        val stamp = stampFile.get().asFile
        stamp.parentFile.mkdirs()
        stamp.writeText("scanned ${files.size} file(s)\n")
    }

    private fun checkForbiddenNonTcbRules(entries: List<LeanAuditEntry>) {
        for ((label, regex) in leanForbiddenNonTcbRules) {
            val hits = findMatches(entries, regex) { relPath ->
                val isAxiomAuditAllowed = leanAxiomAuditPathPattern.matches(relPath) &&
                    (
                        label == "command/term elaborator, simproc, or elab_rules/macro_rules" ||
                            label == "message interpolation (m!...)"
                        )
                !isAxiomAuditAllowed && relPath !in leanTcbAllowlist
            }
            check(hits.isEmpty()) {
                "Lean sources use forbidden $label outside TCB allowlist:\n" + hits.joinToString("\n")
            }
        }
    }

    private fun checkForbiddenAttrRules(entries: List<LeanAuditEntry>) {
        for ((label, attrRegex) in leanForbiddenAttrRules) {
            val allowlist = if (label == "extern attribute") {
                leanTcbAllowlist + leanKotlinCodegenExternAllowlist
            } else {
                leanTcbAllowlist
            }
            val hits = entries
                .filter { it.relPath !in allowlist }
                .flatMap { entry ->
                    entry.rawViews.flatMap { view ->
                        findBalancedLeanAttributeBlocks(view)
                            .filter { (_, block) -> attrRegex.containsMatchIn(block) }
                            .map { (offset, block) ->
                                val lineNum = view.substring(0, offset).count { it == '\n' } + 1
                                val snippet = block.replace(Regex("""\s+"""), " ").trim()
                                "${entry.file.path}:$lineNum: $snippet"
                            }
                    }.distinct()
                }
            check(hits.isEmpty()) {
                "Lean sources use forbidden $label outside TCB allowlist:\n" + hits.joinToString("\n")
            }
        }
    }

    private fun findMatches(
        entries: List<LeanAuditEntry>,
        regex: Regex,
        predicate: (String) -> Boolean = { true },
    ): List<String> = entries
        .filter { predicate(it.relPath) }
        .flatMap { entry ->
            entry.normViews.flatMap { view -> findRegexHits(entry.file, view, regex) }.distinct()
        }

    private fun findRegexHits(file: File, text: String, regex: Regex): List<String> = regex.findAll(text).map { match ->
        val lineNum = text.substring(0, match.range.first).count { it == '\n' } + 1
        val snippet = match.value.replace(Regex("""\s+"""), " ").trim()
        "${file.path}:$lineNum: $snippet"
    }.toList()
}

@DisableCachingByDefault(because = "JVM bytecode verification runs Lean verification on compiled .class outputs")
abstract class VerifyLeanJvmBytecodeTask @Inject constructor(private val execOperations: ExecOperations) :
    DefaultTask() {
    @get:Internal
    abstract val workingDir: DirectoryProperty

    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputFiles
    abstract val leanFiles: ConfigurableFileCollection

    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputFile
    abstract val scriptFile: RegularFileProperty

    @get:Optional
    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputFiles
    abstract val classFiles: ConfigurableFileCollection

    @get:Optional
    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputFiles
    abstract val kotlinClassFiles: ConfigurableFileCollection

    /** The configured `kotlinBytecodeClassPaths` (relative to [desktopClassesDir]); each must exist. */
    @get:Input
    abstract val kotlinClassPathSpecs: ListProperty<String>

    @get:Internal
    abstract val desktopClassesDir: DirectoryProperty

    @get:Input
    abstract val kotlinUnliftedMethods: ListProperty<String>

    @get:Input
    abstract val allowConcurrency: Property<Boolean>

    /** Extra-project dependency `.class` paths extracted from [dependencyClasspath] JARs. */
    @get:Input
    abstract val dependencyClassPathSpecs: ListProperty<String>

    @get:Optional
    @get:Classpath
    abstract val dependencyClasspath: ConfigurableFileCollection

    @get:Input
    abstract val moduleNamespace: Property<String>

    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputFile
    abstract val auditLeanFile: RegularFileProperty

    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputFile
    abstract val replayAuditScript: RegularFileProperty

    @get:Internal
    abstract val replayCacheDir: DirectoryProperty

    @get:Internal
    abstract val dependencyLeanDirs: ListProperty<String>

    @get:Internal
    abstract val leanThreads: Property<Int>

    @get:Internal
    abstract val leanMaxMemoryMb: Property<Int>

    @get:OutputDirectory
    abstract val generatedBytecodeDir: DirectoryProperty

    @get:OutputFile
    abstract val stampFile: RegularFileProperty

    private data class BytecodeTargetSpec(
        val classFilesToLift: List<File>,
        val bytecodeOutDir: File,
        val leanFileName: String,
        val oleanRelativePath: String,
        val verifNamespace: String,
        val leanNamespace: String,
        val bytecodeModName: String,
        val instrType: String,
        val qualifyNames: Boolean,
        val allowedUnlifted: List<String>,
        val proofsSubdirName: String,
        val rootProofFile: String,
        val workDir: File,
    )

    /** Fails when a configured class is missing, rather than silently lifting (and verifying) fewer classes. */
    private fun checkConfiguredClassesExist() {
        val missingClassFiles = classFiles.files.filterNot { it.isFile }
        check(missingClassFiles.isEmpty()) {
            "Expected compiled Lean-generated JVM classes are missing: $missingClassFiles"
        }
        val classesRoot = desktopClassesDir.get().asFile
        val missingKotlinPaths = kotlinClassPathSpecs.get().filter { classPath ->
            val file = File(classesRoot, classPath)
            if (classPath.endsWith("/")) {
                file.walkTopDown().none { it.isFile && it.extension == "class" }
            } else {
                !file.isFile
            }
        }
        check(missingKotlinPaths.isEmpty()) {
            "kotlinBytecodeClassPaths entries match no compiled classes under $classesRoot: $missingKotlinPaths"
        }
    }

    @TaskAction
    fun verify() {
        checkConfiguredClassesExist()
        val existingClassFiles = classFiles.files.sortedBy { it.path }
        val existingKotlinClassFiles = kotlinClassFiles.files.filter { it.isFile }.sortedBy { it.path }
        val workDir = workingDir.get().asFile
        val bytecodeOutDir = generatedBytecodeDir.get().asFile.apply { mkdirs() }
        val ns = moduleNamespace.get()
        val allKotlinClassFiles = existingKotlinClassFiles + extractDependencyClassFiles(
            specs = dependencyClassPathSpecs.get(),
            classpathFiles = dependencyClasspath.files,
            outDir = File(bytecodeOutDir, "dep-classes"),
        )
        check(existingClassFiles.isNotEmpty() || allKotlinClassFiles.isNotEmpty()) {
            "Expected compiled JVM .class files in classFiles, kotlinClassFiles, or dependencyBytecodeClassPaths."
        }

        // Rebuild all `Jvm.*` roots (including optional ones like `Jvm.Coroutines` and `Jvm.Concurrency` that may
        // not be imported by the module's default `verifyLean` target) so proof submodules never load stale oleans.
        val lakefileToml = File(workDir, "lakefile.toml")
        if (lakefileToml.isFile && lakefileToml.readText().contains("""name = "Jvm"""")) {
            execOperations.exec {
                workingDir = workDir
                environment("ELAN_NO_OVERRIDE_NOTICE", "1")
                environment("LEAN_NUM_THREADS", leanThreads.get().toString())
                commandLine("lake", "build", "--wfail", "Jvm")
            }
        }

        if (existingClassFiles.isNotEmpty()) {
            verifyBytecodeTarget(
                BytecodeTargetSpec(
                    classFilesToLift = existingClassFiles,
                    bytecodeOutDir = bytecodeOutDir,
                    leanFileName = "JvmBytecode.lean",
                    oleanRelativePath = ".lake/build/lib/lean/JvmBytecode.olean",
                    verifNamespace = "$ns.JvmVerification",
                    leanNamespace = "$ns.JvmBytecode",
                    bytecodeModName = "JvmBytecode",
                    instrType = "$ns.JvmVerification.JvmInstr",
                    qualifyNames = false,
                    allowedUnlifted = emptyList(),
                    proofsSubdirName = "JvmEquiv",
                    rootProofFile = "proofs/JvmEquiv.lean",
                    workDir = workDir,
                ),
            )
        }

        if (allKotlinClassFiles.isNotEmpty()) {
            verifyBytecodeTarget(
                BytecodeTargetSpec(
                    classFilesToLift = allKotlinClassFiles,
                    bytecodeOutDir = bytecodeOutDir,
                    leanFileName = "KotlinJvmBytecode.lean",
                    oleanRelativePath = ".lake/build/lib/lean/KotlinJvmBytecode.olean",
                    verifNamespace = "$ns.KotlinJvmVerification",
                    leanNamespace = "$ns.KotlinJvmBytecode",
                    bytecodeModName = "KotlinJvmBytecode",
                    instrType = "$ns.JvmVerification.JvmInstr",
                    qualifyNames = true,
                    allowedUnlifted = kotlinUnliftedMethods.get(),
                    proofsSubdirName = "KotlinJvmEquiv",
                    rootProofFile = "proofs/KotlinJvmEquiv.lean",
                    workDir = workDir,
                ),
            )
        }

        val stamp = stampFile.get().asFile
        stamp.parentFile.mkdirs()
        stamp.writeText(
            "verified lean=${existingClassFiles.size} kotlin=${existingKotlinClassFiles.size}\n",
        )
    }

    private fun verifyBytecodeTarget(target: BytecodeTargetSpec) {
        val rootFile = File(target.workDir, target.rootProofFile)
        val rootViews = stripLeanCommentsAndStringsViews(rootFile.readText())
        val auditRegex = Regex("""(?m)^\s*#audit_jvm_equiv_axioms\s+\S+\s+${Regex.escape(target.leanNamespace)}\s*$""")
        check(rootViews.all { auditRegex.containsMatchIn(it) }) {
            "${rootFile.path} must invoke `#audit_jvm_equiv_axioms <VerifNs> ${target.leanNamespace}`."
        }

        val bytecodeLeanFile = liftBytecode(target)
        val oleanFile = compileBytecodeOlean(target, bytecodeLeanFile)

        val jvmEquivDir = File(target.workDir, "proofs/${target.proofsSubdirName}")
        if (jvmEquivDir.isDirectory) {
            compileJvmEquivSubmodules(target.workDir, jvmEquivDir, target.proofsSubdirName, oleanFile)
        }

        val rootOlean = File(
            target.workDir,
            ".lake/build/lib/lean/proofs/${target.proofsSubdirName}.olean",
        )
        rootOlean.parentFile.mkdirs()
        execOperations.exec {
            workingDir = target.workDir
            environment("ELAN_NO_OVERRIDE_NOTICE", "1")
            commandLine(
                "lake",
                "env",
                "lean",
                "-DwarningAsError=true",
                "-j",
                leanThreads.get().toString(),
                "-M",
                leanMaxMemoryMb.get().toString(),
                "--root=${target.workDir.absolutePath}",
                "-o",
                rootOlean.absolutePath,
                rootFile.absolutePath,
            )
        }
        val replayBinary = LeanReplayAuditor.ensureBinary(
            execOperations = execOperations,
            workingDir = target.workDir,
            auditLeanFile = auditLeanFile.get().asFile,
            replayScriptFile = replayAuditScript.get().asFile,
            cacheRootDir = replayCacheDir.get().asFile,
        )
        LeanReplayAuditor.runAudit(
            execOperations = execOperations,
            workingDir = target.workDir,
            auditor = replayBinary,
            args = listOf(
                "--jvm-equiv",
                "proofs.${target.proofsSubdirName}",
                "--verif-ns",
                target.verifNamespace,
                "--bytecode-ns",
                target.leanNamespace,
                "--bytecode-mod",
                target.bytecodeModName,
            ),
        )
    }

    /** Lifts the target's classes, returning the bytecode Lean file (left untouched when the lift is unchanged). */
    private fun liftBytecode(target: BytecodeTargetSpec): File {
        val bytecodeLeanFile = File(target.bytecodeOutDir, target.leanFileName)
        val liftedLeanFile = File(target.bytecodeOutDir, "${target.leanFileName}.lifted")
        val liftArgs = buildList {
            add("python3")
            add(scriptFile.get().asFile.absolutePath)
            for (cf in target.classFilesToLift) {
                add("--class-file")
                add(cf.absolutePath)
            }
            add("--import")
            add("JvmSemantics")
            add("--namespace")
            add(target.leanNamespace)
            add("--instr-type")
            add(target.instrType)
            // Every method must lift unless explicitly listed: a silently skipped method would go unverified.
            add("--strict")
            for (method in target.allowedUnlifted) {
                add("--allow-unlifted")
                add(method)
            }
            if (target.qualifyNames) add("--qualify-names")
            if (allowConcurrency.getOrElse(false)) add("--allow-concurrency")
            add("-o")
            add(liftedLeanFile.absolutePath)
        }
        execOperations.exec {
            commandLine(liftArgs)
        }
        // Keep the previous file (and its mtime) when the lift is unchanged, so the bytecode olean and the proof
        // submodules that import it are only recompiled when something they depend on actually changed.
        val bytecodeChanged = !bytecodeLeanFile.isFile || bytecodeLeanFile.readText() != liftedLeanFile.readText()
        if (bytecodeChanged) {
            liftedLeanFile.copyTo(bytecodeLeanFile, overwrite = true)
        }
        liftedLeanFile.delete()
        return bytecodeLeanFile
    }

    /** Compiles the bytecode Lean file to its olean, unless the content hash of it and its dependencies matches. */
    private fun compileBytecodeOlean(target: BytecodeTargetSpec, bytecodeLeanFile: File): File {
        val libLeanDir = File(target.workDir, ".lake/build/lib/lean")
        val oleanFile = File(target.workDir, target.oleanRelativePath)
        oleanFile.parentFile.mkdirs()
        val hashFile = File(oleanFile.parentFile, "${oleanFile.name}.sha256")
        val externalDepOleans = collectExternalDepOleans()
        val depFiles = listOf(bytecodeLeanFile) +
            collectOleanFiles(libLeanDir) { rel -> rel.startsWith("proofs/") || rel.endsWith("Bytecode.olean") } +
            externalDepOleans
        val inputHash = computeFilesSha256(depFiles)
        if (!oleanFile.isFile || !hashFile.isFile || hashFile.readText() != inputHash) {
            execOperations.exec {
                workingDir = target.workDir
                commandLine(
                    "lake",
                    "env",
                    "lean",
                    "-DwarningAsError=true",
                    "-j",
                    leanThreads.get().toString(),
                    "-M",
                    leanMaxMemoryMb.get().toString(),
                    "--root=${target.bytecodeOutDir.absolutePath}",
                    "-o",
                    oleanFile.absolutePath,
                    bytecodeLeanFile.absolutePath,
                )
            }
            hashFile.writeText(inputHash)
        }
        return oleanFile
    }

    private fun computeSubmoduleBaseDepHash(
        workDir: File,
        jvmEquivDir: File,
        proofsSubdirName: String,
        bytecodeOlean: File,
        libLeanDir: File,
    ): String {
        val lratDir = File(workDir, "proofs/lrat")
        val lratFiles = if (lratDir.isDirectory) {
            lratDir.walkTopDown().filter { it.isFile }.sortedBy { it.path }.toList()
        } else {
            emptyList()
        }
        // Exclude this directory's own oleans, and those of the other bytecode-proof directory unless this one imports
        // it: that directory is compiled later in the same task, so counting it would make every run look stale.
        val importedSubdirs = jvmEquivDir.walkTopDown()
            .filter { it.isFile && it.extension == "lean" }
            .flatMap { file -> file.readLines().mapNotNull { proofsImportRegex.find(it)?.groupValues?.get(1) } }
            .toSet()
        val excludedPrefixes = (BYTECODE_PROOF_SUBDIRS - importedSubdirs + proofsSubdirName).map { "proofs/$it/" }
        val excludedRoots = BYTECODE_PROOF_SUBDIRS.map { "proofs/$it.olean" }.toSet()
        val otherOleans = collectOleanFiles(libLeanDir) { rel ->
            rel in excludedRoots || excludedPrefixes.any { rel.startsWith(it) }
        } + collectExternalDepOleans()
        return computeFilesSha256(listOf(bytecodeOlean) + lratFiles + otherOleans)
    }

    private fun pruneStaleSubmoduleOleans(subOleanDir: File, moduleFiles: Map<String, File>) {
        // Prune stale `.olean` / `.sha256` artifacts from deleted or renamed proof submodules.
        subOleanDir.walkTopDown()
            .filter { it.isFile && (it.extension == "olean" || it.name.endsWith(".olean.sha256")) }
            .filter { file ->
                val rel = file.relativeTo(subOleanDir).invariantSeparatorsPath
                    .removeSuffix(".sha256")
                    .removeSuffix(".olean")
                    .replace('/', '.')
                rel !in moduleFiles
            }
            .forEach { it.delete() }
    }

    private fun compileJvmEquivSubmodules(
        workDir: File,
        jvmEquivDir: File,
        proofsSubdirName: String,
        bytecodeOlean: File,
    ) {
        val libLeanDir = File(workDir, ".lake/build/lib/lean")
        val subOleanDir = File(libLeanDir, "proofs/$proofsSubdirName")
        subOleanDir.mkdirs()

        val baseDepHash = computeSubmoduleBaseDepHash(
            workDir = workDir,
            jvmEquivDir = jvmEquivDir,
            proofsSubdirName = proofsSubdirName,
            bytecodeOlean = bytecodeOlean,
            libLeanDir = libLeanDir,
        )

        val moduleFiles = jvmEquivDir.walkTopDown()
            .filter { it.isFile && it.extension == "lean" }
            .associateBy {
                it.relativeTo(jvmEquivDir).invariantSeparatorsPath
                    .removeSuffix(".lean")
                    .replace('/', '.')
            }
        pruneStaleSubmoduleOleans(subOleanDir, moduleFiles)
        val escapedSubdir = Regex.escape(proofsSubdirName)
        val importRegex = Regex("""^\s*import\s+proofs\.$escapedSubdir\.([A-Za-z0-9_.]+)""")
        val deps = moduleFiles.mapValues { (_, file) ->
            file.readLines()
                .mapNotNull { line -> importRegex.find(line)?.groupValues?.get(1) }
                .filter { it in moduleFiles }
        }
        val ordered = topoSortModules(moduleFiles.keys.sorted(), deps, proofsSubdirName)

        for (name in ordered) {
            val leanFile = moduleFiles.getValue(name)
            val subOlean = File(subOleanDir, "${name.replace('.', '/')}.olean")
            subOlean.parentFile.mkdirs()
            val hashFile = File(subOlean.parentFile, "${subOlean.name}.sha256")
            val depOleans = deps.getValue(name).map { dep ->
                File(subOleanDir, "${dep.replace('.', '/')}.olean")
            }
            val inputHash = computeFilesSha256(listOf(leanFile) + depOleans, salt = baseDepHash)
            if (!subOlean.isFile || !hashFile.isFile || hashFile.readText() != inputHash) {
                execOperations.exec {
                    workingDir = workDir
                    commandLine(
                        "lake",
                        "env",
                        "lean",
                        "-DwarningAsError=true",
                        "-j",
                        leanThreads.get().toString(),
                        "-M",
                        leanMaxMemoryMb.get().toString(),
                        "--root=${workDir.absolutePath}",
                        "-o",
                        subOlean.absolutePath,
                        leanFile.absolutePath,
                    )
                }
                hashFile.writeText(inputHash)
            }
        }
    }

    private companion object {
        val BYTECODE_PROOF_SUBDIRS = setOf("JvmEquiv", "KotlinJvmEquiv")
        val proofsImportRegex = Regex("""^\s*import\s+proofs\.([A-Za-z0-9_]+)\.""")
    }

    private fun collectExternalDepOleans(): List<File> =
        dependencyLeanDirs.getOrElse(emptyList()).flatMap { depDirPath ->
            val depLibLeanDir = File(depDirPath, ".lake/build/lib/lean")
            collectOleanFiles(depLibLeanDir) { rel ->
                rel.startsWith("proofs/") || rel.endsWith("Bytecode.olean")
            }
        }
}

private fun collectOleanFiles(libLeanDir: File, excluded: (String) -> Boolean): List<File> =
    if (!libLeanDir.isDirectory) {
        emptyList()
    } else {
        libLeanDir.walkTopDown()
            .filter {
                it.isFile &&
                    it.extension == "olean" &&
                    !excluded(it.relativeTo(libLeanDir).invariantSeparatorsPath)
            }
            .sortedBy { it.path }
            .toList()
    }

private fun computeFilesSha256(files: List<File>, salt: String = ""): String {
    val digest = java.security.MessageDigest.getInstance("SHA-256")
    if (salt.isNotEmpty()) {
        digest.update(salt.toByteArray())
        digest.update(0)
    }
    for (file in files) {
        digest.update(file.invariantSeparatorsPath.toByteArray())
        digest.update(0)
        if (file.isFile) {
            digest.update(file.readBytes())
        }
        digest.update(0)
    }
    return java.util.HexFormat.of().formatHex(digest.digest())
}

private fun topoSortModules(
    names: List<String>,
    deps: Map<String, List<String>>,
    proofsSubdirName: String,
): List<String> {
    val state = mutableMapOf<String, Int>()
    val result = mutableListOf<String>()
    fun visit(name: String) {
        when (state[name]) {
            2 -> return
            1 -> error("Cyclic import involving proofs.$proofsSubdirName.$name")
        }
        state[name] = 1
        for (dep in deps.getValue(name).sorted()) {
            visit(dep)
        }
        state[name] = 2
        result.add(name)
    }
    for (name in names) {
        visit(name)
    }
    return result
}

private fun extractDependencyClassFiles(specs: List<String>, classpathFiles: Set<File>, outDir: File): List<File> {
    if (specs.isEmpty()) return emptyList()
    val sortedClasspath = classpathFiles.sortedBy { it.path }
    return specs.map { rawSpec ->
        val spec = rawSpec.replace('\\', '/')
        check(spec.endsWith(".class")) {
            "dependencyBytecodeClassPaths entry must end with '.class': $spec"
        }
        val bytes = findClassBytesOnClasspath(spec, sortedClasspath)
        checkNotNull(bytes) {
            "dependencyBytecodeClassPaths entry '$spec' not found on desktop compile classpath."
        }
        val destFile = File(outDir, spec)
        destFile.parentFile.mkdirs()
        if (!destFile.isFile || !destFile.readBytes().contentEquals(bytes)) {
            destFile.writeBytes(bytes)
        }
        destFile
    }
}

private fun findClassBytesOnClasspath(spec: String, classpathFiles: List<File>): ByteArray? =
    classpathFiles.firstNotNullOfOrNull { entry ->
        when {
            entry.isDirectory -> File(entry, spec).takeIf { it.isFile }?.readBytes()

            entry.isFile && (entry.extension == "jar" || entry.extension == "zip") ->
                ZipFile(entry).use { zip ->
                    zip.getEntry(spec)?.let { zipEntry -> zip.getInputStream(zipEntry).readBytes() }
                }

            else -> null
        }
    }

@DisableCachingByDefault(because = "Audits hooked JVM methods against the committed module baseline")
abstract class CheckLeanHookedMethodsTask @Inject constructor(private val execOperations: ExecOperations) :
    DefaultTask() {
    @get:Input
    abstract val moduleId: Property<String>

    @get:Internal
    abstract val repoRootDir: DirectoryProperty

    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputFile
    abstract val auditScript: RegularFileProperty

    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputFile
    abstract val jvmSemanticsFile: RegularFileProperty

    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputDirectory
    abstract val generatedBytecodeDir: DirectoryProperty

    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputFile
    abstract val baselineFile: RegularFileProperty

    @get:PathSensitive(PathSensitivity.RELATIVE)
    @get:InputFiles
    abstract val moduleBuildFiles: ConfigurableFileCollection

    @get:OutputFile
    abstract val stampFile: RegularFileProperty

    @TaskAction
    fun check() {
        execOperations.exec {
            workingDir = repoRootDir.get().asFile
            commandLine(
                "python3",
                auditScript.get().asFile.absolutePath,
                "--repo-root",
                repoRootDir.get().asFile.absolutePath,
                "--check-module",
                moduleId.get(),
                "--bytecode-dir",
                generatedBytecodeDir.get().asFile.absolutePath,
                "--baseline",
                baselineFile.get().asFile.absolutePath,
            )
        }
        val stamp = stampFile.get().asFile
        stamp.parentFile.mkdirs()
        stamp.writeText("checked ${moduleId.get()}\n")
    }
}

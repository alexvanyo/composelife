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
import java.util.zip.ZipFile
import kotlin.test.assertTrue

/**
 * A closed-world manifest entry for an interface or abstract class declaring that, for the
 * running application's runtime classpath, every concrete (non-interface, non-abstract) subtype
 * of [interfaceInternalName] (via `implements` or `extends`) must belong to
 * [allowedImplementations].
 */
data class ClosedWorldInterfaceEntry(val interfaceInternalName: String, val allowedImplementations: Set<String>)

/**
 * Audits a Lean closed-world interface & abstract-class manifest (such as
 * `desktop-app/lean/ComposeLife/DesktopApp/ClosedWorld.lean`) against the live runtime
 * classpath of the final application module.
 *
 * Because the auditor walks both `superInternalName` (`extends`) and `interfaceInternalNames`
 * (`implements`) transitively while skipping `ACC_INTERFACE | ACC_ABSTRACT` types, it enforces
 * closed-world subtype exhaustiveness uniformly for both interfaces and abstract classes (for
 * abstract classes that define concrete methods or `<init>`, the abstract class itself is also
 * lifted directly in `kotlinBytecodeClassPaths`).
 *
 * For every interface or abstract class `T` in the manifest, this auditor verifies three
 * closed-world invariants:
 * 1. **Exhaustive runtime coverage**: every concrete (non-interface, non-abstract) class
 *    `C <: T` present anywhere on the application's non-test runtime classpath is listed in
 *    `T`'s manifest entry.
 * 2. **Lean bytecode verification**: every listed implementation/subclass `C` is declared in a
 *    Lean module's `kotlinBytecodeClassPaths` or `dependencyBytecodeClassPaths` (and therefore
 *    verified by `LeanReplayAuditor` + `#audit_jvm_equiv_axioms`).
 * 3. **No stale manifest entries**: every listed implementation/subclass `C` actually exists on
 *    the runtime classpath as a concrete subtype of `T`.
 */
object JvmClosedWorldInterfaceAuditor {
    private const val DEFAULT_PROJECT_PREFIX = "com/alexvanyo/composelife/"

    private val manifestEntryPattern = Regex(
        """\(\s*"([A-Za-z0-9_$/-]+)"\s*,\s*\[([^\]]*)\]\s*\)""",
    )

    private val quotedStringPattern = Regex(""""([A-Za-z0-9_$/\\#-]+)"""")

    private val gradleClassPathPattern = Regex(""""(com/alexvanyo/composelife/[^"]+)\.class"""")

    private val kotlinStringConcatPattern = Regex(""""\s*\+\s*"""")

    private val kotlinLineCommentPattern = Regex("""//[^\n]*""")

    private val kotlinBlockCommentPattern = Regex("""/\*[\s\S]*?\*/""")

    /**
     * Parses `("interface/Name", ["impl/One", "impl/Two"])` entries from a Lean closed-world
     * manifest file after stripping Lean comments.
     */
    fun parseClosedWorldManifest(leanSource: String): List<ClosedWorldInterfaceEntry> {
        val stripped = stripLeanCommentsPreservingStrings(leanSource)
        return manifestEntryPattern.findAll(stripped).map { match ->
            val iface = match.groupValues[1]
            val impls = quotedStringPattern.findAll(match.groupValues[2])
                .map { it.groupValues[1] }
                .toSet()
            ClosedWorldInterfaceEntry(
                interfaceInternalName = iface,
                allowedImplementations = impls,
            )
        }.toList()
    }

    /**
     * Audits the Lean closed-world manifest at [manifestFile] against the live runtime classpath
     * entries in [classPathEntries] (defaulting to `java.class.path`) and the Lean-lifted class
     * inventory under [repoRoot].
     */
    fun auditClosedWorldInterfaces(
        manifestFile: File,
        repoRoot: File,
        classPathEntries: List<File> = defaultRuntimeClassPathEntries(),
        projectClassPrefix: String = DEFAULT_PROJECT_PREFIX,
        excludedPathSegments: Set<String> = DEFAULT_EXCLUDED_SEGMENTS,
    ) {
        assertTrue(manifestFile.isFile, "Closed-world manifest not found: ${manifestFile.absolutePath}")
        val entries = parseClosedWorldManifest(manifestFile.readText())
        assertTrue(entries.isNotEmpty(), "No closed-world interface entries parsed from ${manifestFile.name}")
        val liftedClasses = collectLeanLiftedProjectClasses(repoRoot)
        auditClosedWorldEntries(
            entries = entries,
            liftedClasses = liftedClasses,
            classPathEntries = classPathEntries,
            projectClassPrefix = projectClassPrefix,
            excludedPathSegments = excludedPathSegments,
            repoRoot = repoRoot,
            sourceLabel = manifestFile.name,
        )
    }

    /**
     * Core closed-world audit taking explicit [entries] and [liftedClasses] (directly testable
     * without scanning the full repository).
     */
    fun auditClosedWorldEntries(
        entries: List<ClosedWorldInterfaceEntry>,
        liftedClasses: Set<String>,
        classPathEntries: List<File>,
        projectClassPrefix: String = DEFAULT_PROJECT_PREFIX,
        excludedPathSegments: Set<String> = DEFAULT_EXCLUDED_SEGMENTS,
        repoRoot: File? = null,
        sourceLabel: String = "closed-world manifest",
    ) {
        val scannedClasses = scanRuntimeProjectClasses(
            classPathEntries = classPathEntries,
            projectClassPrefix = projectClassPrefix,
            excludedPathSegments = excludedPathSegments,
            repoRoot = repoRoot,
        )
        val concreteImplsBySupertype = buildConcreteImplIndex(scannedClasses)
        val failures = mutableListOf<String>()
        val reflectProxyClasses = scannedClasses.values
            .filter { it.usesReflectProxy }
            .map { it.thisInternalName }
            .sorted()
        if (reflectProxyClasses.isNotEmpty()) {
            failures.add(
                "Detected `java.lang.reflect.Proxy.newProxyInstance` usage in scanned project classes " +
                    "(incompatible with closed-world exhaustiveness): $reflectProxyClasses",
            )
        }
        for (entry in entries) {
            val actualConcrete = concreteImplsBySupertype[entry.interfaceInternalName].orEmpty()
            val unexpectedRuntimeImpls = (actualConcrete - entry.allowedImplementations).sorted()
            val unliftedManifestImpls = entry.allowedImplementations
                .filter { impl -> impl.substringBefore('#') !in liftedClasses }
                .sorted()
            val staleManifestImpls = (entry.allowedImplementations - actualConcrete).sorted()
            if (unexpectedRuntimeImpls.isNotEmpty()) {
                failures.add(
                    "Interface `${entry.interfaceInternalName}` in $sourceLabel has unverified concrete " +
                        "runtime implementation(s) on the application classpath: $unexpectedRuntimeImpls",
                )
            }
            if (unliftedManifestImpls.isNotEmpty()) {
                failures.add(
                    "Interface `${entry.interfaceInternalName}` in $sourceLabel lists implementation(s) " +
                        "not lifted in any Lean module's build.gradle.kts: $unliftedManifestImpls",
                )
            }
            if (staleManifestImpls.isNotEmpty()) {
                failures.add(
                    "Interface `${entry.interfaceInternalName}` in $sourceLabel lists stale implementation(s) " +
                        "not present as concrete subtypes on the runtime classpath: $staleManifestImpls",
                )
            }
        }
        assertTrue(
            failures.isEmpty(),
            "Closed-world interface audit failed (${failures.size} violation(s)):\n" +
                failures.joinToString("\n") { " - $it" },
        )
    }

    internal fun defaultRuntimeClassPathEntries(): List<File> = System.getProperty("java.class.path")
        .orEmpty()
        .split(File.pathSeparator)
        .filter { it.isNotBlank() }
        .map(::File)

    internal fun collectLeanLiftedProjectClasses(repoRoot: File): Set<String> {
        val lifted = LinkedHashSet<String>()
        val children = repoRoot.listFiles().orEmpty()
        for (child in children.filter(::isLeanModuleDir)) {
            val raw = File(child, "build.gradle.kts").readText()
            val stripped = raw
                .replace(kotlinBlockCommentPattern, "")
                .replace(kotlinLineCommentPattern, "")
                .replace(kotlinStringConcatPattern, "")
            val leanBlock = extractLeanBlock(stripped) ?: continue
            for (match in gradleClassPathPattern.findAll(leanBlock)) {
                lifted.add(match.groupValues[1].replace("\\$", "$"))
            }
        }
        return lifted
    }

    private fun scanRuntimeProjectClasses(
        classPathEntries: List<File>,
        projectClassPrefix: String,
        excludedPathSegments: Set<String>,
        repoRoot: File?,
    ): Map<String, ParsedClassSignatures> {
        val classes = LinkedHashMap<String, ParsedClassSignatures>()
        for (entry in classPathEntries) {
            if (!entry.exists() || isExcludedEntry(entry, excludedPathSegments, repoRoot)) continue
            if (entry.isDirectory) {
                scanClassDirectory(entry, projectClassPrefix, classes)
            } else if (entry.isFile && entry.name.endsWith(".jar")) {
                scanClassJar(entry, projectClassPrefix, classes)
            }
        }
        return classes
    }

    private fun isExcludedEntry(entry: File, excludedPathSegments: Set<String>, repoRoot: File?): Boolean {
        if (excludedPathSegments.isEmpty()) return false
        val relPath = if (repoRoot != null) {
            val rootPath = repoRoot.canonicalFile.toPath()
            val entryPath = entry.canonicalFile.toPath()
            if (entryPath.startsWith(rootPath)) rootPath.relativize(entryPath).toString() else entry.absolutePath
        } else {
            entry.absolutePath
        }
        val normalized = relPath.replace('\\', '/')
        val segments = normalized.split('/')
        return segments.any { seg ->
            seg in excludedPathSegments ||
                seg.endsWith("-test-fixtures") ||
                seg.endsWith("-test-resources")
        }
    }

    private fun scanClassDirectory(
        rootDir: File,
        projectClassPrefix: String,
        out: MutableMap<String, ParsedClassSignatures>,
    ) {
        val rootPath = rootDir.toPath()
        rootDir.walkTopDown()
            .filter { it.isFile && it.name.endsWith(".class") }
            .forEach { file ->
                val rel = rootPath.relativize(file.toPath()).toString().replace('\\', '/')
                if (rel.startsWith(projectClassPrefix)) {
                    val parsed = parseClassMethodSignatures(file.readBytes())
                    if (parsed.thisInternalName.isNotEmpty()) {
                        out.putIfAbsent(parsed.thisInternalName, parsed)
                    }
                }
            }
    }

    private fun scanClassJar(
        jarFile: File,
        projectClassPrefix: String,
        out: MutableMap<String, ParsedClassSignatures>,
    ) {
        ZipFile(jarFile).use { zip ->
            val entries = zip.entries()
            while (entries.hasMoreElements()) {
                val zipEntry = entries.nextElement()
                val name = zipEntry.name
                if (!zipEntry.isDirectory && name.endsWith(".class") && name.startsWith(projectClassPrefix)) {
                    val bytes = zip.getInputStream(zipEntry).use { it.readBytes() }
                    val parsed = parseClassMethodSignatures(bytes)
                    if (parsed.thisInternalName.isNotEmpty()) {
                        out.putIfAbsent(parsed.thisInternalName, parsed)
                    }
                }
            }
        }
    }

    private fun buildConcreteImplIndex(scannedClasses: Map<String, ParsedClassSignatures>): Map<String, Set<String>> {
        val directParents = HashMap<String, List<String>>(scannedClasses.size)
        for ((name, parsed) in scannedClasses) {
            directParents[name] = buildList {
                parsed.superInternalName?.let(::add)
                addAll(parsed.interfaceInternalNames)
            }
        }
        val supersMemo = HashMap<String, Set<String>>(scannedClasses.size)
        val result = HashMap<String, MutableSet<String>>()
        for ((name, parsed) in scannedClasses) {
            if (!parsed.isInterfaceOrAbstract) {
                for (sup in collectAllSupertypes(name, directParents, supersMemo)) {
                    result.getOrPut(sup) { LinkedHashSet() }.add(name)
                }
            }
            for (sam in parsed.samProxySites) {
                val proxyId = "${sam.implOwnerInternalName}#${sam.implMethodName}"
                result.getOrPut(sam.samInterfaceInternalName) { LinkedHashSet() }.add(proxyId)
                for (sup in collectAllSupertypes(sam.samInterfaceInternalName, directParents, supersMemo)) {
                    result.getOrPut(sup) { LinkedHashSet() }.add(proxyId)
                }
            }
        }
        return result
    }

    private fun collectAllSupertypes(
        className: String,
        directParents: Map<String, List<String>>,
        memo: MutableMap<String, Set<String>>,
    ): Set<String> = memo.getOrPut(className) {
        val visited = LinkedHashSet<String>()
        val queue = ArrayDeque<String>()
        directParents[className].orEmpty().forEach(queue::add)
        while (queue.isNotEmpty()) {
            val current = queue.removeFirst()
            if (visited.add(current)) {
                directParents[current].orEmpty().forEach(queue::add)
            }
        }
        visited
    }

    private val DEFAULT_EXCLUDED_SEGMENTS = setOf(
        "test",
        "desktopTest",
        "jvmTest",
        "androidUnitTest",
        "commonTest",
        "test-fixtures",
    )
}

private fun isLeanModuleDir(dir: File): Boolean = dir.isDirectory && !dir.name.startsWith(".") &&
    File(dir, "build.gradle.kts").isFile &&
    File(dir, "lean").isDirectory

private fun extractLeanBlock(gradleText: String): String? {
    val match = Regex("""\blean\s*\{""").find(gradleText)
    var result: String? = null
    if (match != null) {
        var depth = 0
        var idx = match.range.last
        while (idx < gradleText.length && result == null) {
            when (gradleText[idx]) {
                '{' -> depth++

                '}' -> {
                    depth--
                    if (depth == 0) {
                        result = gradleText.substring(match.range.first, idx + 1)
                    }
                }
            }
            idx++
        }
    }
    return result
}

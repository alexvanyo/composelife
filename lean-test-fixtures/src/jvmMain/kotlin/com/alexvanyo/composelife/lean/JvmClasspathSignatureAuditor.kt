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
import java.util.concurrent.ConcurrentHashMap
import kotlin.io.path.readText
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

internal enum class HookInvokeKind(val includesReceiver: Boolean) {
    STATIC(includesReceiver = false),
    VIRTUAL(includesReceiver = true),
    INTERFACE(includesReceiver = true),
    SPECIAL(includesReceiver = true),
}

internal data class HookedMethodRef(
    val internalClassName: String,
    val methodName: String,
    val kind: HookInvokeKind,
    val expectedArgsCount: Int? = null,
    val expectedDescriptor: String? = null,
)

internal data class HookedFieldRef(val internalClassName: String, val fieldName: String)

private enum class SectionKind {
    INVOKE_STATIC,
    INVOKE_VIRTUAL,
    INVOKE_INTERFACE,
    INVOKE_SPECIAL,
    STATIC_FIELD,
    OTHER,
}

private data class HookSection(val kind: SectionKind, val start: Int, val end: Int)

private val auditedModules = ConcurrentHashMap.newKeySet<Pair<String, Int>>()

private val sectionBoundaryPattern = Regex(
    """(?m)(?:^|\b)(?:""" +
        """(?:private\s+|protected\s+)?(?:def|theorem|abbrev|structure|inductive|namespace|end)\b|""" +
        """(?:[A-Za-z0-9_]*[Ss]tepInvoke|userInvoke)(Static|Virtual|Interface|Special)[A-Za-z0-9_]*\b[^:=\n]*:=|""" +
        """(?:[A-Za-z0-9_]*[Rr]esolveStatic|userGetStatic)\b[^:=\n]*:=|""" +
        """(?:stepInvokeDynamic|invokeComposableLambda|userInstanceOf|userCheckCast|""" +
        """checkInstanceOf|checkCast|isSubtypeOf|stepNewClass|stepGetField|stepPutField)\b[^:=\n]*:=""" +
        """)""",
)

private val invokeArmPattern = Regex(
    """\|\s*"([A-Za-z0-9_$/]+/[A-Za-z0-9_$]+)"\s*,\s*"([^"]+)"(?:\s*,\s*(?:"(\([^")]*\)[^"]*)"|\[([^\]]*)\]))?""",
)

private val nestedClassArmPattern = Regex(
    """(?m)^\s*\|\s*"([A-Za-z0-9_$/]+/[A-Za-z0-9_$]+)"\s*=>""",
)

private val nestedMethodArmPattern = Regex(
    """\|\s*"([^"]+)"\s*,\s*"(\([^")]*\)[^"]*)"""",
)

private val staticFieldArmPattern = Regex(
    """\|\s*"([A-Za-z0-9_$/]+/[A-Za-z0-9_$]+)"\s*,\s*"([^"]+)"""",
)

private const val PROJECT_CLASS_PREFIX = "com/alexvanyo/composelife/"

internal fun auditModuleHookSignatures(classLoader: ClassLoader, repoRoot: Path, moduleDirName: String) {
    val cacheKey = moduleDirName to System.identityHashCode(classLoader)
    if (!auditedModules.add(cacheKey)) return

    val sharedFiles = buildList {
        val jvmSemantics = repoRoot.resolve("jvm-lean/Jvm/Semantics.lean")
        if (Files.isRegularFile(jvmSemantics)) {
            add(jvmSemantics)
        }
        val composeSemantics = repoRoot.resolve("compose-jvm-lean/ComposeJvmSemantics.lean")
        if (Files.isRegularFile(composeSemantics)) {
            add(composeSemantics)
        }
    }

    val moduleFiles = buildList {
        val moduleLeanDir = repoRoot.resolve("$moduleDirName/lean")
        if (Files.isDirectory(moduleLeanDir)) {
            Files.list(moduleLeanDir).use { stream ->
                stream
                    .filter { Files.isRegularFile(it) && it.fileName.toString().endsWith("JvmSemantics.lean") }
                    .forEach { add(it) }
            }
        }
        val moduleProofsDir = repoRoot.resolve("$moduleDirName/lean/proofs/KotlinJvmEquiv")
        if (Files.isDirectory(moduleProofsDir)) {
            Files.list(moduleProofsDir).use { stream ->
                stream
                    .filter { Files.isRegularFile(it) && it.fileName.toString().endsWith(".lean") }
                    .forEach { add(it) }
            }
        }
    }

    val classCache = mutableMapOf<String, ParsedClassSignatures?>()
    for (file in sharedFiles) {
        auditLeanHookSignatures(
            classLoader = classLoader,
            leanSource = file.readText(),
            sourceLabel = repoRoot.relativize(file).toString(),
            classCache = classCache,
            requireProjectClassesOnClasspath = false,
        )
    }
    for (file in moduleFiles) {
        auditLeanHookSignatures(
            classLoader = classLoader,
            leanSource = file.readText(),
            sourceLabel = repoRoot.relativize(file).toString(),
            classCache = classCache,
            requireProjectClassesOnClasspath = true,
        )
    }
}

internal fun auditLeanHookSignatures(
    classLoader: ClassLoader,
    leanSource: String,
    sourceLabel: String,
    classCache: MutableMap<String, ParsedClassSignatures?> = mutableMapOf(),
    requireProjectClassesOnClasspath: Boolean = false,
) {
    val stripped = stripLeanCommentsPreservingStrings(leanSource)
    val referencedProjectClasses = LinkedHashSet<String>()
    for (ref in extractHookedMethodRefs(stripped)) {
        if (ref.internalClassName.startsWith(PROJECT_CLASS_PREFIX)) {
            referencedProjectClasses.add(ref.internalClassName)
        }
        val hierarchy = collectClassHierarchy(classLoader, ref.internalClassName, classCache)
        if (hierarchy == null) {
            if (requireProjectClassesOnClasspath && ref.internalClassName.startsWith(PROJECT_CLASS_PREFIX)) {
                assertNotNull(
                    hierarchy,
                    "Hook in $sourceLabel references project class `${ref.internalClassName}` " +
                        "(method `${ref.methodName}`, ${ref.kind}), which was not found on the live classpath.",
                )
            }
            continue
        }
        auditMethodRefAgainstLiveClass(ref, hierarchy.flatMap { it.methods }, sourceLabel)
    }

    for (ref in extractHookedFieldRefs(stripped)) {
        if (ref.internalClassName.startsWith(PROJECT_CLASS_PREFIX)) {
            referencedProjectClasses.add(ref.internalClassName)
        }
        val hierarchy = collectClassHierarchy(classLoader, ref.internalClassName, classCache)
        if (hierarchy == null) {
            if (requireProjectClassesOnClasspath && ref.internalClassName.startsWith(PROJECT_CLASS_PREFIX)) {
                assertNotNull(
                    hierarchy,
                    "Static field hook in $sourceLabel references project class `${ref.internalClassName}` " +
                        "(field `${ref.fieldName}`), which was not found on the live classpath.",
                )
            }
            continue
        }
        val fields = hierarchy.flatMap { it.fields }
        val matching = fields.filter { it.name == ref.fieldName && it.isStatic }
        assertTrue(
            matching.isNotEmpty(),
            "Static field hook in $sourceLabel references `${ref.internalClassName}.${ref.fieldName}`, " +
                "which was not found as a static field on the live classpath " +
                "(available static fields: ${fields.filter { it.isStatic }.map { it.name }}).",
        )
    }

    auditSubtypeEdgesAndFields(
        context = ClasspathAuditContext(
            classLoader = classLoader,
            sourceLabel = sourceLabel,
            classCache = classCache,
            requireProjectClassesOnClasspath = requireProjectClassesOnClasspath,
        ),
        strippedLeanSource = stripped,
        referencedProjectClasses = referencedProjectClasses,
    )
}

private fun auditMethodRefAgainstLiveClass(
    ref: HookedMethodRef,
    methods: List<JvmMethodSignature>,
    sourceLabel: String,
) {
    val matchingName = methods.filter { it.name == ref.methodName }
    assertTrue(
        matchingName.isNotEmpty(),
        "Hook in $sourceLabel references `${ref.internalClassName}.${ref.methodName}` " +
            "(${ref.kind}), which was not found on the live classpath.",
    )
    val expectedDesc = ref.expectedDescriptor
    if (expectedDesc != null) {
        val descMatches = matchingName.any { sig -> sig.descriptor == expectedDesc }
        assertTrue(
            descMatches,
            "Hook in $sourceLabel matches descriptor `$expectedDesc` for " +
                "`${ref.internalClassName}.${ref.methodName}` (${ref.kind}), " +
                "but live classpath overloads have descriptors ${matchingName.map { it.descriptor }}.",
        )
    }
    val expectedArgs = ref.expectedArgsCount
    if (expectedArgs != null) {
        val expectedParams = if (ref.kind.includesReceiver) expectedArgs - 1 else expectedArgs
        val arityMatches = matchingName.any { sig ->
            sig.paramCount == expectedParams ||
                // Kotlin default-interface/static bridges may appear as static or virtual on the class.
                (ref.kind.includesReceiver && sig.isStatic && sig.paramCount == expectedArgs)
        }
        assertTrue(
            arityMatches,
            "Hook in $sourceLabel matches `$expectedArgs` args for " +
                "`${ref.internalClassName}.${ref.methodName}` (${ref.kind}), " +
                "but live classpath overloads have param counts " +
                "${matchingName.map { it.paramCount to it.descriptor }}.",
        )
    }
}

private fun findHookSections(leanSource: String): List<HookSection> {
    val matches = sectionBoundaryPattern.findAll(leanSource).toList()
    if (matches.isEmpty()) return emptyList()
    return matches.indices.map { index ->
        val match = matches[index]
        val invokeGroup = match.groupValues[1]
        val kind = when {
            invokeGroup == "Static" -> SectionKind.INVOKE_STATIC
            invokeGroup == "Virtual" -> SectionKind.INVOKE_VIRTUAL
            invokeGroup == "Interface" -> SectionKind.INVOKE_INTERFACE
            invokeGroup == "Special" -> SectionKind.INVOKE_SPECIAL
            match.value.contains("resolveStatic") || match.value.contains("userGetStatic") -> SectionKind.STATIC_FIELD
            else -> SectionKind.OTHER
        }
        val start = match.range.last + 1
        val end = if (index + 1 < matches.size) matches[index + 1].range.first else leanSource.length
        HookSection(kind = kind, start = start, end = end)
    }
}

internal fun extractHookedMethodRefs(leanSource: String): List<HookedMethodRef> {
    val refs = LinkedHashSet<HookedMethodRef>()
    for (section in findHookSections(leanSource)) {
        val kind = when (section.kind) {
            SectionKind.INVOKE_STATIC -> HookInvokeKind.STATIC
            SectionKind.INVOKE_VIRTUAL -> HookInvokeKind.VIRTUAL
            SectionKind.INVOKE_INTERFACE -> HookInvokeKind.INTERFACE
            SectionKind.INVOKE_SPECIAL -> HookInvokeKind.SPECIAL
            else -> continue
        }
        val slice = leanSource.substring(section.start, section.end)
        for (arm in invokeArmPattern.findAll(slice)) {
            val cls = arm.groupValues[1]
            val method = arm.groupValues[2]
            val descriptor = arm.groups[3]?.value
            val listBody = arm.groups[4]?.value
            refs.add(
                HookedMethodRef(
                    internalClassName = cls,
                    methodName = method,
                    kind = kind,
                    expectedArgsCount = listBody?.let(::countTopLevelListElements),
                    expectedDescriptor = descriptor,
                ),
            )
        }
        extractNestedMethodRefs(slice, kind, refs)
    }
    return refs.toList()
}

private fun extractNestedMethodRefs(slice: String, kind: HookInvokeKind, refs: MutableSet<HookedMethodRef>) {
    val classMatches = nestedClassArmPattern.findAll(slice).toList()
    for (index in classMatches.indices) {
        val clsMatch = classMatches[index]
        val cls = clsMatch.groupValues[1]
        val start = clsMatch.range.last + 1
        val end = if (index + 1 < classMatches.size) classMatches[index + 1].range.first else slice.length
        for (methodMatch in nestedMethodArmPattern.findAll(slice.substring(start, end))) {
            val method = methodMatch.groupValues[1]
            if ('/' !in method) {
                refs.add(
                    HookedMethodRef(
                        internalClassName = cls,
                        methodName = method,
                        kind = kind,
                        expectedDescriptor = methodMatch.groupValues[2],
                    ),
                )
            }
        }
    }
}

internal fun extractHookedFieldRefs(leanSource: String): List<HookedFieldRef> {
    val refs = LinkedHashSet<HookedFieldRef>()
    for (section in findHookSections(leanSource)) {
        if (section.kind != SectionKind.STATIC_FIELD) continue
        val slice = leanSource.substring(section.start, section.end)
        for (arm in staticFieldArmPattern.findAll(slice)) {
            refs.add(HookedFieldRef(internalClassName = arm.groupValues[1], fieldName = arm.groupValues[2]))
        }
    }
    return refs.toList()
}

internal fun countTopLevelListElements(listBody: String): Int {
    val trimmed = listBody.trim()
    if (trimmed.isEmpty()) return 0
    var depth = 0
    var count = 1
    for (ch in trimmed) {
        when (ch) {
            '(', '[', '{' -> depth++
            ')', ']', '}' -> if (depth > 0) depth--
            ',' -> if (depth == 0) count++
        }
    }
    return count
}

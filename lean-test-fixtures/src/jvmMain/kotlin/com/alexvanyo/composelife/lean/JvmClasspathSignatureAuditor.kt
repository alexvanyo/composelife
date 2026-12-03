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
        """(?:private\s+|protected\s+)?""" +
        """(?:def|theorem|abbrev|structure|inductive|namespace|end)\s+([A-Za-z0-9_.']+)|""" +
        """([A-Za-z0-9_]*(?:[Ss]tepInvoke(?:Static|Virtual|Interface|Special)|""" +
        """userInvoke(?:Static|Virtual|Interface|Special)|[Rr]esolveStatic|userGetStatic|""" +
        """stepInvokeDynamic|invokeComposableLambda|userInstanceOf|userCheckCast|""" +
        """checkInstanceOf|checkCast|isSubtypeOf|stepNewClass|stepGetField|stepPutField))\b[^:=\n]*:=""" +
        """)""",
)

private val invokeKindNamePattern = Regex(
    """(?:[Ss]tepInvoke|userInvoke|step[A-Za-z0-9_]*)(Static|Virtual|Interface|Special)""",
)

private val invokeArmPattern = Regex(
    """\|\s*"([A-Za-z0-9_$/]+/[A-Za-z0-9_$]+)"\s*,\s*"([^"]+)"(?:\s*,\s*(?:"(\([^")]*\)[^"]*)"|\[([^\]]*)\]))?""",
)

private val nestedClassArmPattern = Regex(
    """(?m)^\s*\|\s*"([A-Za-z0-9_$/]+/[A-Za-z0-9_$]+)"\s*=>""",
)

private val nestedMethodArmPattern = Regex(
    """\|\s*"([^"]+)"(?:\s*,\s*"(\([^")]*\)[^"]*)")?(?:\s*,\s*[^=\n]*)?\s*=>""",
)

private val staticFieldArmPattern = Regex(
    """\|\s*"([A-Za-z0-9_$/]+/[A-Za-z0-9_$]+)"\s*,\s*"([^"]+)"""",
)

private const val PROJECT_CLASS_PREFIX = "com/alexvanyo/composelife/"

internal fun auditModuleHookSignatures(
    classLoader: ClassLoader,
    repoRoot: Path,
    moduleDirName: String,
    liftedProjectClasses: Set<String> = emptySet(),
) {
    val classCache = mutableMapOf<String, ParsedClassSignatures?>()
    auditLiftedProjectClassShadowing(classLoader, moduleDirName, liftedProjectClasses, classCache)
    val cacheKey = moduleDirName to System.identityHashCode(classLoader)
    if (cacheKey in auditedModules) return

    for (file in collectSharedLeanFiles(repoRoot)) {
        auditLeanHookSignatures(
            classLoader = classLoader,
            leanSource = file.readText(),
            sourceLabel = repoRoot.relativize(file).toString(),
            classCache = classCache,
            requireProjectClassesOnClasspath = false,
        )
    }
    for (file in collectModuleLeanFiles(repoRoot, moduleDirName)) {
        auditLeanHookSignatures(
            classLoader = classLoader,
            leanSource = file.readText(),
            sourceLabel = repoRoot.relativize(file).toString(),
            classCache = classCache,
            requireProjectClassesOnClasspath = true,
        )
    }
    auditedModules.add(cacheKey)
}

private fun auditLiftedProjectClassShadowing(
    classLoader: ClassLoader,
    moduleDirName: String,
    liftedProjectClasses: Set<String>,
    classCache: MutableMap<String, ParsedClassSignatures?>,
) {
    for (projectClass in liftedProjectClasses) {
        if (!projectClass.startsWith(PROJECT_CLASS_PREFIX)) continue
        val shadowed = findShadowedInstanceFields(classLoader, projectClass, classCache)
        assertTrue(
            shadowed.isEmpty(),
            "Lifted project class `$projectClass` in module `$moduleDirName` shadows superclass " +
                "instance field(s) $shadowed, violating jvm-lean's unqualified instance-field model.",
        )
    }
}

private fun collectSharedLeanFiles(repoRoot: Path): List<Path> = listOf(
    "jvm-lean/Jvm/Semantics.lean",
    "compose-jvm-lean/ComposerRuntime.lean",
    "compose-jvm-lean/ComposeJvmSemantics.lean",
).map { repoRoot.resolve(it) }.filter { Files.isRegularFile(it) }

private fun collectModuleLeanFiles(repoRoot: Path, moduleDirName: String): List<Path> {
    val moduleLeanDir = repoRoot.resolve("$moduleDirName/lean")
    if (!Files.isDirectory(moduleLeanDir)) return emptyList()
    return Files.walk(moduleLeanDir).use { stream ->
        stream
            .filter { path ->
                Files.isRegularFile(path) &&
                    path.fileName.toString().endsWith(".lean") &&
                    !path.toString().contains("/.lake/")
            }
            .toList()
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
        val hierarchy = resolveAuditedHierarchy(
            classLoader = classLoader,
            internalClassName = ref.internalClassName,
            classCache = classCache,
            requireProjectClassesOnClasspath = requireProjectClassesOnClasspath,
            missingMessage = "Hook in $sourceLabel references class `${ref.internalClassName}` " +
                "(method `${ref.methodName}`, ${ref.kind}), which was not found on the live classpath.",
        ) ?: continue
        auditMethodRefAgainstLiveClass(ref, hierarchy.flatMap { it.methods }, sourceLabel)
    }

    for (ref in extractHookedFieldRefs(stripped)) {
        if (ref.internalClassName.startsWith(PROJECT_CLASS_PREFIX)) {
            referencedProjectClasses.add(ref.internalClassName)
        }
        val hierarchy = resolveAuditedHierarchy(
            classLoader = classLoader,
            internalClassName = ref.internalClassName,
            classCache = classCache,
            requireProjectClassesOnClasspath = requireProjectClassesOnClasspath,
            missingMessage = "Static field hook in $sourceLabel references class `${ref.internalClassName}` " +
                "(field `${ref.fieldName}`), which was not found on the live classpath.",
        ) ?: continue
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
    val matchingKind = when (ref.kind) {
        HookInvokeKind.STATIC -> matchingName.filter { it.isStatic }

        HookInvokeKind.VIRTUAL, HookInvokeKind.SPECIAL -> matchingName.filter { !it.isStatic }

        // Kotlin default-interface/static bridges may appear as static or virtual on the interface.
        HookInvokeKind.INTERFACE -> matchingName
    }
    assertTrue(
        matchingKind.isNotEmpty(),
        "${ref.kind} hook in $sourceLabel references `${ref.internalClassName}.${ref.methodName}`, " +
            "but live classpath overloads have incompatible static/instance modifiers: " +
            "${matchingName.map { (if (it.isStatic) "static " else "") + it.descriptor }}.",
    )
    val expectedDesc = ref.expectedDescriptor
    val matchingDesc = if (expectedDesc != null) {
        matchingKind.filter { sig -> sig.descriptor == expectedDesc }.also { matches ->
            assertTrue(
                matches.isNotEmpty(),
                "Hook in $sourceLabel matches descriptor `$expectedDesc` for " +
                    "`${ref.internalClassName}.${ref.methodName}` (${ref.kind}), " +
                    "but live classpath overloads have descriptors ${matchingKind.map { it.descriptor }}.",
            )
        }
    } else {
        matchingKind
    }
    val expectedArgs = ref.expectedArgsCount
    if (expectedArgs != null) {
        val expectedParams = if (ref.kind.includesReceiver) expectedArgs - 1 else expectedArgs
        val arityMatches = matchingDesc.any { sig ->
            sig.paramCount == expectedParams ||
                // Kotlin default-interface/static bridges may appear as static or virtual on the class.
                (ref.kind.includesReceiver && sig.isStatic && sig.paramCount == expectedArgs)
        }
        assertTrue(
            arityMatches,
            "Hook in $sourceLabel matches `$expectedArgs` args for " +
                "`${ref.internalClassName}.${ref.methodName}` (${ref.kind}), " +
                "but live classpath overloads have param counts " +
                "${matchingDesc.map { it.paramCount to it.descriptor }}.",
        )
    }
}

private fun findHookSections(leanSource: String): List<HookSection> {
    val matches = sectionBoundaryPattern.findAll(leanSource).toList()
    if (matches.isEmpty()) return emptyList()
    return matches.indices.map { index ->
        val match = matches[index]
        val declName = match.groupValues[1].ifEmpty { match.groupValues[2] }
        val invokeMatch = invokeKindNamePattern.find(declName)
        val kind = when {
            match.value.trimStart().startsWith("theorem ") -> SectionKind.OTHER

            invokeMatch?.groupValues?.get(1) == "Static" -> SectionKind.INVOKE_STATIC

            invokeMatch?.groupValues?.get(1) == "Virtual" -> SectionKind.INVOKE_VIRTUAL

            invokeMatch?.groupValues?.get(1) == "Interface" -> SectionKind.INVOKE_INTERFACE

            invokeMatch?.groupValues?.get(1) == "Special" -> SectionKind.INVOKE_SPECIAL

            declName.contains("resolveStatic", ignoreCase = true) || declName.contains("userGetStatic") ->
                SectionKind.STATIC_FIELD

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
            val desc = methodMatch.groups[2]?.value?.ifEmpty { null }
            if ('/' !in method && !method.startsWith("(") && method != "<invokedynamic>") {
                refs.add(
                    HookedMethodRef(
                        internalClassName = cls,
                        methodName = method,
                        kind = kind,
                        expectedDescriptor = desc,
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

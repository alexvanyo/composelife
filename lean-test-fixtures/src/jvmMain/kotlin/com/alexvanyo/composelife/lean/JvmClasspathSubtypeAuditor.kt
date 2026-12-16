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

import kotlin.test.assertNotNull
import kotlin.test.assertTrue

internal data class HookedSubtypeEdge(val subClassName: String, val superClassName: String)

internal data class HookedInstanceFieldRef(val internalClassName: String, val fieldName: String)

private const val SUBTYPE_PROJECT_CLASS_PREFIX = "com/alexvanyo/composelife/"

private val subtypeSectionBoundaryPattern = Regex(
    """(?m)(?:^|\b)(?:""" +
        """(?:private\s+|protected\s+)?(?:def|theorem|abbrev|structure|inductive|namespace|end)\s+[A-Za-z0-9_.']+|""" +
        """(?:[A-Za-z0-9_]*[Ii]sSubtype(?:Of)?|stepGetField|stepPutField|""" +
        """[A-Za-z0-9_]*[Ss]tepInvoke(?:Static|Virtual|Interface|Special)|""" +
        """[A-Za-z0-9_]*[Rr]esolveStatic|userGetStatic|checkInstanceOf|checkCast|stepNewClass)\b[^:=\n]*:=""" +
        """)""",
)

private val subtypeNestedEqPattern = Regex(
    """\|\s*"([A-Za-z0-9_$/]+/[A-Za-z0-9_$]+)"\s*=>\s*([A-Za-z0-9_]+)\s*==\s*"([A-Za-z0-9_$/]+/[A-Za-z0-9_$]+)"""",
)

private val subtypePairArmPattern = Regex(
    """\|\s*"([A-Za-z0-9_$/]+/[A-Za-z0-9_$]+)"\s*,\s*"([A-Za-z0-9_$/]+/[A-Za-z0-9_$]+)"""",
)

private val subtypeMatchHeaderPattern = Regex("""match\s+([A-Za-z0-9_]+)\s*,\s*([A-Za-z0-9_]+)\s+with""")

private val subtypeBoolAndPattern = Regex(
    """\b([A-Za-z0-9_]+)\s*==\s*"([A-Za-z0-9_$/]+/[A-Za-z0-9_$]+)"\s*&&\s*""" +
        """([A-Za-z0-9_]+)\s*==\s*"([A-Za-z0-9_$/]+/[A-Za-z0-9_$]+)"""",
)

private val supertypeListArmPattern = Regex(
    """\|\s*"([A-Za-z0-9_$/]+/[A-Za-z0-9_$]+)"\s*=>\s*\[([^\]]*)\]""",
)

private val quotedClassPattern = Regex(""""([A-Za-z0-9_$/]+/[A-Za-z0-9_$]+)"""")

private val instanceFieldArmPattern = Regex(
    """\|\s*"([A-Za-z0-9_$/]+/[A-Za-z0-9_$]+)"\s*,\s*"([^"]+)"""",
)

internal data class ClasspathAuditContext(
    val classLoader: ClassLoader,
    val sourceLabel: String,
    val classCache: MutableMap<String, ParsedClassSignatures?>,
    val requireProjectClassesOnClasspath: Boolean,
)

private val librarySentinelByPrefix = listOf(
    "androidx/compose/runtime/" to "androidx/compose/runtime/Composer.class",
    "androidx/compose/ui/" to "androidx/compose/ui/Modifier.class",
    "androidx/compose/foundation/" to "androidx/compose/foundation/layout/BoxKt.class",
    "androidx/compose/material/" to "androidx/compose/material/icons/Icons.class",
    "androidx/compose/material3/" to "androidx/compose/material3/MaterialTheme.class",
    "androidx/compose/animation/" to "androidx/compose/animation/core/AnimationSpec.class",
    "kotlinx/collections/immutable/" to "kotlinx/collections/immutable/ImmutableList.class",
    "kotlinx/coroutines/" to "kotlinx/coroutines/CoroutineScope.class",
    "kotlinx/datetime/" to "kotlinx/datetime/DateTimePeriod.class",
    "kotlinx/serialization/" to "kotlinx/serialization/KSerializer.class",
    "com/jakewharton/mosaic/" to "com/jakewharton/mosaic/modifier/Modifier.class",
)

private fun isLibraryOnClasspath(classLoader: ClassLoader, internalClassName: String): Boolean {
    val sentinel = librarySentinelByPrefix.firstOrNull { (prefix, _) ->
        internalClassName.startsWith(prefix)
    }?.second ?: return false
    return classLoader.getResource(sentinel) != null
}

internal fun resolveAuditedHierarchy(
    classLoader: ClassLoader,
    internalClassName: String,
    classCache: MutableMap<String, ParsedClassSignatures?>,
    requireProjectClassesOnClasspath: Boolean,
    missingMessage: String,
): List<ParsedClassSignatures>? {
    val hierarchy = collectClassHierarchy(classLoader, internalClassName, classCache)
    if (hierarchy == null) {
        val isModuleExternal =
            requireProjectClassesOnClasspath &&
                (
                    internalClassName.startsWith("androidx/") ||
                        internalClassName.startsWith("kotlinx/") ||
                        internalClassName.startsWith("com/jakewharton/mosaic/")
                    )
        val mustExist =
            (requireProjectClassesOnClasspath && internalClassName.startsWith(SUBTYPE_PROJECT_CLASS_PREFIX)) ||
                isModuleExternal ||
                isLibraryOnClasspath(classLoader, internalClassName) ||
                internalClassName.startsWith("java/") ||
                internalClassName.startsWith("kotlin/")
        if (mustExist) {
            assertNotNull(hierarchy, missingMessage)
        }
    }
    return hierarchy
}

internal fun auditSubtypeEdgesAndFields(
    context: ClasspathAuditContext,
    strippedLeanSource: String,
    referencedProjectClasses: Set<String>,
) {
    val allProjectClasses = LinkedHashSet(referencedProjectClasses)
    for (edge in extractHookedSubtypeEdges(strippedLeanSource)) {
        if (edge.subClassName.startsWith(SUBTYPE_PROJECT_CLASS_PREFIX)) {
            allProjectClasses.add(edge.subClassName)
        }
        auditSingleSubtypeEdge(context, edge)
    }
    for (ref in extractHookedInstanceFieldRefs(strippedLeanSource)) {
        if (ref.internalClassName.startsWith(SUBTYPE_PROJECT_CLASS_PREFIX)) {
            allProjectClasses.add(ref.internalClassName)
        }
        auditSingleInstanceField(context, ref)
    }
    for (projectClass in allProjectClasses) {
        val shadowed = findShadowedInstanceFields(context.classLoader, projectClass, context.classCache)
        assertTrue(
            shadowed.isEmpty(),
            "Project class `$projectClass` referenced in ${context.sourceLabel} shadows superclass " +
                "instance field(s) $shadowed, violating jvm-lean's unqualified instance-field model.",
        )
    }
}

private fun auditSingleSubtypeEdge(context: ClasspathAuditContext, edge: HookedSubtypeEdge) {
    val hierarchy = resolveAuditedHierarchy(
        classLoader = context.classLoader,
        internalClassName = edge.subClassName,
        classCache = context.classCache,
        requireProjectClassesOnClasspath = context.requireProjectClassesOnClasspath,
        missingMessage = "Subtype hook in ${context.sourceLabel} references `${edge.subClassName}` " +
            "(<: `${edge.superClassName}`), which was not found on the live classpath.",
    ) ?: return
    val actualSupertypes = hierarchy.map { it.thisInternalName }.toSet()
    assertTrue(
        edge.superClassName in actualSupertypes,
        "Subtype hook in ${context.sourceLabel} claims `${edge.subClassName}` <: `${edge.superClassName}`, " +
            "but live classpath hierarchy is $actualSupertypes.",
    )
}

private fun auditSingleInstanceField(context: ClasspathAuditContext, ref: HookedInstanceFieldRef) {
    val hierarchy = resolveAuditedHierarchy(
        classLoader = context.classLoader,
        internalClassName = ref.internalClassName,
        classCache = context.classCache,
        requireProjectClassesOnClasspath = context.requireProjectClassesOnClasspath,
        missingMessage = "Instance field hook in ${context.sourceLabel} references `${ref.internalClassName}` " +
            "(field `${ref.fieldName}`), which was not found on the live classpath.",
    ) ?: return
    val fields = hierarchy.flatMap { it.fields }
    val matching = fields.filter { it.name == ref.fieldName && !it.isStatic }
    assertTrue(
        matching.isNotEmpty(),
        "Instance field hook in ${context.sourceLabel} references `${ref.internalClassName}.${ref.fieldName}`, " +
            "which was not found as a non-static field on the live classpath " +
            "(available instance fields: ${fields.filter { !it.isStatic }.map { it.name }}).",
    )
}

internal fun extractHookedSubtypeEdges(leanSource: String): List<HookedSubtypeEdge> {
    val edges = LinkedHashSet<HookedSubtypeEdge>()
    val matches = subtypeSectionBoundaryPattern.findAll(leanSource).toList()
    for (index in matches.indices) {
        val header = matches[index].value
        val start = matches[index].range.last + 1
        val end = if (index + 1 < matches.size) matches[index + 1].range.first else leanSource.length
        val slice = leanSource.substring(start, end)
        when {
            header.contains("Supertypes") -> extractSupertypeListEdges(slice, edges)

            header.contains("Subtype", ignoreCase = true) ||
                header.contains("checkInstanceOf", ignoreCase = true) ||
                header.contains("checkCast", ignoreCase = true) -> extractIsSubtypeOfEdges(slice, edges)
        }
    }
    return edges.toList()
}

private fun extractSupertypeListEdges(slice: String, edges: MutableSet<HookedSubtypeEdge>) {
    for (arm in supertypeListArmPattern.findAll(slice)) {
        val sub = arm.groupValues[1]
        val listBody = arm.groupValues[2]
        for (supMatch in quotedClassPattern.findAll(listBody)) {
            edges.add(HookedSubtypeEdge(subClassName = sub, superClassName = supMatch.groupValues[1]))
        }
    }
}

private fun extractIsSubtypeOfEdges(slice: String, edges: MutableSet<HookedSubtypeEdge>) {
    val matchHeader = subtypeMatchHeaderPattern.find(slice)
    val reversedOrder = matchHeader != null &&
        (matchHeader.groupValues[1].startsWith("target") || matchHeader.groupValues[1].startsWith("sup"))
    for (arm in subtypePairArmPattern.findAll(slice)) {
        val first = arm.groupValues[1]
        val second = arm.groupValues[2]
        val (sub, sup) = if (reversedOrder) second to first else first to second
        edges.add(HookedSubtypeEdge(subClassName = sub, superClassName = sup))
    }
    for (conj in subtypeBoolAndPattern.findAll(slice)) {
        val lhsVar = conj.groupValues[1]
        val lhsCls = conj.groupValues[2]
        val rhsCls = conj.groupValues[4]
        val reversed = lhsVar.startsWith("target") || lhsVar.startsWith("sup")
        val (sub, sup) = if (reversed) rhsCls to lhsCls else lhsCls to rhsCls
        edges.add(HookedSubtypeEdge(subClassName = sub, superClassName = sup))
    }
    for (nested in subtypeNestedEqPattern.findAll(slice)) {
        val outerCls = nested.groupValues[1]
        val innerVar = nested.groupValues[2]
        val innerCls = nested.groupValues[3]
        val reversed = innerVar.startsWith("sub")
        val (sub, sup) = if (reversed) innerCls to outerCls else outerCls to innerCls
        edges.add(HookedSubtypeEdge(subClassName = sub, superClassName = sup))
    }
}

internal fun extractHookedInstanceFieldRefs(leanSource: String): List<HookedInstanceFieldRef> {
    val refs = LinkedHashSet<HookedInstanceFieldRef>()
    val matches = subtypeSectionBoundaryPattern.findAll(leanSource).toList()
    for (index in matches.indices) {
        val header = matches[index].value
        if (!header.contains("GetField", ignoreCase = true) && !header.contains("PutField", ignoreCase = true)) {
            continue
        }
        val start = matches[index].range.last + 1
        val end = if (index + 1 < matches.size) matches[index + 1].range.first else leanSource.length
        val slice = leanSource.substring(start, end)
        for (arm in instanceFieldArmPattern.findAll(slice)) {
            refs.add(HookedInstanceFieldRef(internalClassName = arm.groupValues[1], fieldName = arm.groupValues[2]))
        }
    }
    return refs.toList()
}

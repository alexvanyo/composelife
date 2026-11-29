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

import java.io.ByteArrayInputStream
import java.io.DataInputStream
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
    val expectedArgsCount: Int?,
)

internal data class JvmMethodSignature(
    val name: String,
    val descriptor: String,
    val isStatic: Boolean,
    val paramCount: Int,
)

internal data class ParsedClassSignatures(
    val superInternalName: String?,
    val interfaceInternalNames: List<String>,
    val methods: List<JvmMethodSignature>,
)

private val auditedModules = ConcurrentHashMap.newKeySet<Pair<String, Int>>()

private val sectionBoundaryPattern = Regex(
    """\b(?:(?:stepInvoke|userInvoke)(Static|Virtual|Interface|Special)|""" +
        """stepInvokeDynamic|resolveStatic|userGetStatic|invokeComposableLambda|""" +
        """userInstanceOf|userCheckCast|isSubtypeOf)\s*:=""",
)

private val hookArmPattern = Regex(
    """\|\s*"([A-Za-z0-9_$/]+/[A-Za-z0-9_$]+)"\s*,\s*"([^"]+)"(?:\s*,\s*\[([^\]]*)\])?""",
)

private const val CLASS_MAGIC = 0xCAFEBABE.toInt()
private const val ACC_STATIC = 0x0008

internal fun auditModuleHookSignatures(classLoader: ClassLoader, repoRoot: Path, moduleDirName: String) {
    val cacheKey = moduleDirName to System.identityHashCode(classLoader)
    if (!auditedModules.add(cacheKey)) return

    val leanFiles = buildList {
        val composeSemantics = repoRoot.resolve("compose-jvm-lean/ComposeJvmSemantics.lean")
        if (Files.isRegularFile(composeSemantics)) {
            add(composeSemantics)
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
    for (file in leanFiles) {
        val source = file.readText()
        auditLeanHookSignatures(
            classLoader = classLoader,
            leanSource = source,
            sourceLabel = repoRoot.relativize(file).toString(),
            classCache = classCache,
        )
    }
}

internal fun auditLeanHookSignatures(
    classLoader: ClassLoader,
    leanSource: String,
    sourceLabel: String,
    classCache: MutableMap<String, ParsedClassSignatures?> = mutableMapOf(),
) {
    val refs = extractHookedMethodRefs(leanSource)
    for (ref in refs) {
        val methods = collectClassMethods(classLoader, ref.internalClassName, classCache)
        if (methods != null) {
            val matchingName = methods.filter { it.name == ref.methodName }
            assertTrue(
                matchingName.isNotEmpty(),
                "Hook in $sourceLabel references `${ref.internalClassName}.${ref.methodName}` " +
                    "(${ref.kind}), which was not found on the live classpath.",
            )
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
    }
}

internal fun extractHookedMethodRefs(leanSource: String): List<HookedMethodRef> {
    val sections = sectionBoundaryPattern.findAll(leanSource).toList()
    if (sections.isEmpty()) return emptyList()

    val refs = LinkedHashSet<HookedMethodRef>()
    for (index in sections.indices) {
        val match = sections[index]
        val kind = when (match.groupValues[1]) {
            "Static" -> HookInvokeKind.STATIC
            "Virtual" -> HookInvokeKind.VIRTUAL
            "Interface" -> HookInvokeKind.INTERFACE
            "Special" -> HookInvokeKind.SPECIAL
            else -> continue
        }
        val start = match.range.last + 1
        val end = if (index + 1 < sections.size) sections[index + 1].range.first else leanSource.length
        val slice = leanSource.substring(start, end)
        for (arm in hookArmPattern.findAll(slice)) {
            val cls = arm.groupValues[1]
            val method = arm.groupValues[2]
            val listBody = arm.groups[3]?.value
            val expectedArgs = listBody?.let(::countTopLevelListElements)
            refs.add(
                HookedMethodRef(
                    internalClassName = cls,
                    methodName = method,
                    kind = kind,
                    expectedArgsCount = expectedArgs,
                ),
            )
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

internal fun countJvmDescParams(descriptor: String): Int {
    if (!descriptor.startsWith("(")) return 0
    var i = 1
    var count = 0
    while (i < descriptor.length && descriptor[i] != ')') {
        when (descriptor[i]) {
            '[' -> i++

            'L' -> {
                val end = descriptor.indexOf(';', startIndex = i)
                if (end < 0) break
                i = end + 1
                count++
            }

            else -> {
                i++
                count++
            }
        }
    }
    return count
}

private fun collectClassMethods(
    classLoader: ClassLoader,
    internalClassName: String,
    cache: MutableMap<String, ParsedClassSignatures?>,
): List<JvmMethodSignature>? {
    val root = loadParsedClass(classLoader, internalClassName, cache) ?: return null
    val visited = mutableSetOf(internalClassName)
    val queue = ArrayDeque<ParsedClassSignatures>()
    queue.add(root)
    val allMethods = mutableListOf<JvmMethodSignature>()
    while (queue.isNotEmpty()) {
        val current = queue.removeFirst()
        allMethods.addAll(current.methods)
        val parents = buildList {
            current.superInternalName?.let(::add)
            addAll(current.interfaceInternalNames)
        }
        for (parent in parents) {
            if (visited.add(parent)) {
                loadParsedClass(classLoader, parent, cache)?.let(queue::add)
            }
        }
    }
    return allMethods
}

private fun loadParsedClass(
    classLoader: ClassLoader,
    internalClassName: String,
    cache: MutableMap<String, ParsedClassSignatures?>,
): ParsedClassSignatures? = cache.getOrPut(internalClassName) {
    val bytes = classLoader.getResourceAsStream("$internalClassName.class")?.use { it.readBytes() }
        ?: return@getOrPut null
    parseClassMethodSignatures(bytes)
}

internal fun parseClassMethodSignatures(classBytes: ByteArray): ParsedClassSignatures {
    val input = DataInputStream(ByteArrayInputStream(classBytes))
    val magic = input.readInt()
    require(magic == CLASS_MAGIC) { "Invalid JVM class magic: 0x${magic.toUInt().toString(16)}" }
    input.readUnsignedShort() // minor_version
    input.readUnsignedShort() // major_version

    val cpCount = input.readUnsignedShort()
    val utf8 = arrayOfNulls<String>(cpCount)
    val classNameIndex = IntArray(cpCount)
    readConstantPool(input, cpCount, utf8, classNameIndex)

    fun resolveClass(cpIdx: Int): String? {
        if (cpIdx <= 0 || cpIdx >= classNameIndex.size) return null
        val nameIdx = classNameIndex[cpIdx]
        return if (nameIdx in utf8.indices) utf8[nameIdx] else null
    }

    input.readUnsignedShort() // access_flags
    input.readUnsignedShort() // this_class
    val superName = resolveClass(input.readUnsignedShort())

    val ifaceCount = input.readUnsignedShort()
    val interfaces = List(ifaceCount) {
        resolveClass(input.readUnsignedShort())
    }.filterNotNull()

    val fieldCount = input.readUnsignedShort()
    repeat(fieldCount) {
        input.skipNBytes(6) // access_flags, name_index, descriptor_index
        skipAttributes(input)
    }
    val methods = readMethods(input, utf8)
    return ParsedClassSignatures(
        superInternalName = superName,
        interfaceInternalNames = interfaces,
        methods = methods,
    )
}

@Suppress("MagicNumber", "CyclomaticComplexMethod")
private fun readConstantPool(input: DataInputStream, cpCount: Int, utf8: Array<String?>, classNameIndex: IntArray) {
    var i = 1
    while (i < cpCount) {
        when (val tag = input.readUnsignedByte()) {
            1 -> utf8[i] = input.readUTF()

            7 -> classNameIndex[i] = input.readUnsignedShort()

            3, 4, 9, 10, 11, 12, 17, 18 -> input.skipNBytes(4)

            5, 6 -> {
                input.skipNBytes(8)
                i++
            }

            8, 16, 19, 20 -> input.skipNBytes(2)

            15 -> input.skipNBytes(3)

            else -> error("Unsupported JVM constant pool tag $tag at index $i")
        }
        i++
    }
}

private fun readMethods(input: DataInputStream, utf8: Array<String?>): List<JvmMethodSignature> {
    val count = input.readUnsignedShort()
    return List(count) {
        val accessFlags = input.readUnsignedShort()
        val nameIdx = input.readUnsignedShort()
        val descIdx = input.readUnsignedShort()
        skipAttributes(input)
        val name = utf8[nameIdx].orEmpty()
        val desc = utf8[descIdx].orEmpty()
        JvmMethodSignature(
            name = name,
            descriptor = desc,
            isStatic = (accessFlags and ACC_STATIC) != 0,
            paramCount = countJvmDescParams(desc),
        )
    }
}

private fun skipAttributes(input: DataInputStream) {
    val attrCount = input.readUnsignedShort()
    repeat(attrCount) {
        input.readUnsignedShort() // attribute_name_index
        val length = input.readInt().toLong() and 0xFFFFFFFFL
        input.skipNBytes(length)
    }
}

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

internal data class JvmMethodSignature(
    val name: String,
    val descriptor: String,
    val isStatic: Boolean,
    val paramCount: Int,
)

internal data class JvmFieldSignature(val name: String, val descriptor: String, val isStatic: Boolean)

internal data class JvmSamProxySite(
    val samInterfaceInternalName: String,
    val implOwnerInternalName: String,
    val implMethodName: String,
)

internal data class ParsedClassSignatures(
    val thisInternalName: String,
    val superInternalName: String?,
    val interfaceInternalNames: List<String>,
    val isInterfaceOrAbstract: Boolean,
    val fields: List<JvmFieldSignature>,
    val methods: List<JvmMethodSignature>,
    val samProxySites: List<JvmSamProxySite> = emptyList(),
    val usesReflectProxy: Boolean = false,
)

private const val CLASS_MAGIC = 0xCAFEBABE.toInt()
private const val ACC_STATIC = 0x0008
private const val ACC_INTERFACE = 0x0200
private const val ACC_ABSTRACT = 0x0400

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

internal fun collectClassHierarchy(
    classLoader: ClassLoader,
    internalClassName: String,
    cache: MutableMap<String, ParsedClassSignatures?>,
): List<ParsedClassSignatures>? {
    val root = loadParsedClass(classLoader, internalClassName, cache) ?: return null
    val visited = mutableSetOf(internalClassName)
    val queue = ArrayDeque<ParsedClassSignatures>()
    queue.add(root)
    val classes = mutableListOf<ParsedClassSignatures>()
    while (queue.isNotEmpty()) {
        val current = queue.removeFirst()
        classes.add(current)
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
    return classes
}

internal fun findShadowedInstanceFields(
    classLoader: ClassLoader,
    internalClassName: String,
    cache: MutableMap<String, ParsedClassSignatures?>,
): List<Pair<String, List<String>>> {
    val fieldOwners = linkedMapOf<String, MutableList<String>>()
    var currentName: String? = internalClassName
    val visited = mutableSetOf<String>()
    while (currentName != null && visited.add(currentName)) {
        val parsed = loadParsedClass(classLoader, currentName, cache) ?: break
        for (field in parsed.fields) {
            if (!field.isStatic) {
                fieldOwners.getOrPut(field.name) { mutableListOf() }.add(currentName)
            }
        }
        currentName = parsed.superInternalName
    }
    return fieldOwners.entries.filter { it.value.size > 1 }.map { it.key to it.value }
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
    val cp = readConstantPool(input, cpCount)

    val accessFlags = input.readUnsignedShort()
    val thisName = cp.resolveClass(input.readUnsignedShort()).orEmpty()
    val superName = cp.resolveClass(input.readUnsignedShort())

    val ifaceCount = input.readUnsignedShort()
    val interfaces = List(ifaceCount) {
        cp.resolveClass(input.readUnsignedShort())
    }.filterNotNull()

    val fields = readFields(input, cp.utf8)
    val methods = readMethods(input, cp.utf8)
    val bootstrapMethods = readBootstrapMethods(input, cp.utf8)
    val samProxySites = cp.extractSamProxySites(bootstrapMethods)
    val usesReflectProxy = cp.detectReflectProxyUsage()
    return ParsedClassSignatures(
        thisInternalName = thisName,
        superInternalName = superName,
        interfaceInternalNames = interfaces,
        isInterfaceOrAbstract = (accessFlags and (ACC_INTERFACE or ACC_ABSTRACT)) != 0,
        fields = fields,
        methods = methods,
        samProxySites = samProxySites,
        usesReflectProxy = usesReflectProxy,
    )
}

private class ConstantPoolData(
    val utf8: Array<String?>,
    val classNameIndex: IntArray,
    val memberRefClassIndex: IntArray,
    val memberRefNatIndex: IntArray,
    val natNameIndex: IntArray,
    val natDescIndex: IntArray,
    val methodHandleRefIndex: IntArray,
    val invokeDynamicBsmIndex: IntArray,
    val invokeDynamicNatIndex: IntArray,
) {
    fun resolveClass(cpIdx: Int): String? {
        if (cpIdx <= 0 || cpIdx >= classNameIndex.size) return null
        val nameIdx = classNameIndex[cpIdx]
        return if (nameIdx in utf8.indices) utf8[nameIdx] else null
    }

    fun resolveUtf8(cpIdx: Int): String? = if (cpIdx in utf8.indices) utf8[cpIdx] else null

    fun resolveMemberRef(cpIdx: Int): Triple<String, String, String>? {
        val validMember = cpIdx > 0 && cpIdx < memberRefClassIndex.size
        val cls = if (validMember) resolveClass(memberRefClassIndex[cpIdx]) else null
        val natIdx = if (validMember) memberRefNatIndex[cpIdx] else 0
        val validNat = natIdx > 0 && natIdx < natNameIndex.size
        val name = if (validNat) resolveUtf8(natNameIndex[natIdx]) else null
        val desc = if (validNat) resolveUtf8(natDescIndex[natIdx]) else null
        return if (cls != null && name != null && desc != null) Triple(cls, name, desc) else null
    }

    fun resolveMethodHandleTarget(cpIdx: Int): Triple<String, String, String>? =
        if (cpIdx > 0 && cpIdx < methodHandleRefIndex.size) resolveMemberRef(methodHandleRefIndex[cpIdx]) else null

    fun extractSamProxySites(bootstrapMethods: List<BootstrapMethodEntry>): List<JvmSamProxySite> =
        if (bootstrapMethods.isEmpty()) {
            emptyList()
        } else {
            invokeDynamicBsmIndex.indices.mapNotNull { i ->
                resolveSamProxySite(i, bootstrapMethods)
            }.distinct()
        }

    private fun resolveSamProxySite(index: Int, bootstrapMethods: List<BootstrapMethodEntry>): JvmSamProxySite? {
        val bsmIdx = invokeDynamicBsmIndex[index]
        val bsm = bootstrapMethods.getOrNull(bsmIdx)
        val bsmTarget = bsm?.let { resolveMethodHandleTarget(it.bsmMethodHandleIndex) }
        val isLambdaMetafactory = bsmTarget != null &&
            bsmTarget.first == "java/lang/invoke/LambdaMetafactory" &&
            (bsmTarget.second == "metafactory" || bsmTarget.second == "altMetafactory")
        val natIdx = invokeDynamicNatIndex[index]
        val callDesc = if (natIdx in natDescIndex.indices) resolveUtf8(natDescIndex[natIdx]) else null
        val samInterface = parseReturnInternalName(callDesc)
        val implTarget = if (isLambdaMetafactory && bsm.argIndices.size >= 2) {
            resolveMethodHandleTarget(bsm.argIndices[1])
        } else {
            null
        }
        return if (samInterface != null && implTarget != null) {
            JvmSamProxySite(
                samInterfaceInternalName = samInterface,
                implOwnerInternalName = implTarget.first,
                implMethodName = implTarget.second,
            )
        } else {
            null
        }
    }

    private fun parseReturnInternalName(methodDesc: String?): String? {
        val returnType = methodDesc?.substringAfter(')', missingDelimiterValue = "").orEmpty()
        return if (returnType.length > 2 && returnType.startsWith("L") && returnType.endsWith(";")) {
            returnType.substring(1, returnType.length - 1)
        } else {
            null
        }
    }

    fun detectReflectProxyUsage(): Boolean = memberRefClassIndex.indices.any { i ->
        val ref = resolveMemberRef(i)
        ref != null && ref.first == "java/lang/reflect/Proxy" && ref.second == "newProxyInstance"
    }
}

private data class BootstrapMethodEntry(val bsmMethodHandleIndex: Int, val argIndices: IntArray)

@Suppress("MagicNumber", "CyclomaticComplexMethod")
private fun readConstantPool(input: DataInputStream, cpCount: Int): ConstantPoolData {
    val utf8 = arrayOfNulls<String>(cpCount)
    val classNameIndex = IntArray(cpCount)
    val memberRefClassIndex = IntArray(cpCount)
    val memberRefNatIndex = IntArray(cpCount)
    val natNameIndex = IntArray(cpCount)
    val natDescIndex = IntArray(cpCount)
    val methodHandleRefIndex = IntArray(cpCount)
    val invokeDynamicBsmIndex = IntArray(cpCount) { -1 }
    val invokeDynamicNatIndex = IntArray(cpCount)
    var i = 1
    while (i < cpCount) {
        when (val tag = input.readUnsignedByte()) {
            1 -> utf8[i] = input.readUTF()

            7 -> classNameIndex[i] = input.readUnsignedShort()

            9, 10, 11 -> {
                memberRefClassIndex[i] = input.readUnsignedShort()
                memberRefNatIndex[i] = input.readUnsignedShort()
            }

            12 -> {
                natNameIndex[i] = input.readUnsignedShort()
                natDescIndex[i] = input.readUnsignedShort()
            }

            15 -> {
                input.readUnsignedByte() // reference_kind
                methodHandleRefIndex[i] = input.readUnsignedShort()
            }

            18 -> {
                invokeDynamicBsmIndex[i] = input.readUnsignedShort()
                invokeDynamicNatIndex[i] = input.readUnsignedShort()
            }

            3, 4, 17 -> input.skipNBytes(4)

            5, 6 -> {
                input.skipNBytes(8)
                i++
            }

            8, 16, 19, 20 -> input.skipNBytes(2)

            else -> error("Unsupported JVM constant pool tag $tag at index $i")
        }
        i++
    }
    return ConstantPoolData(
        utf8 = utf8,
        classNameIndex = classNameIndex,
        memberRefClassIndex = memberRefClassIndex,
        memberRefNatIndex = memberRefNatIndex,
        natNameIndex = natNameIndex,
        natDescIndex = natDescIndex,
        methodHandleRefIndex = methodHandleRefIndex,
        invokeDynamicBsmIndex = invokeDynamicBsmIndex,
        invokeDynamicNatIndex = invokeDynamicNatIndex,
    )
}

private fun readBootstrapMethods(input: DataInputStream, utf8: Array<String?>): List<BootstrapMethodEntry> {
    val attrCount = input.readUnsignedShort()
    var result: List<BootstrapMethodEntry> = emptyList()
    repeat(attrCount) {
        val nameIdx = input.readUnsignedShort()
        val length = input.readInt().toLong() and 0xFFFFFFFFL
        if (nameIdx in utf8.indices && utf8[nameIdx] == "BootstrapMethods") {
            val numBsm = input.readUnsignedShort()
            result = List(numBsm) {
                val bsmRef = input.readUnsignedShort()
                val numArgs = input.readUnsignedShort()
                val args = IntArray(numArgs) { input.readUnsignedShort() }
                BootstrapMethodEntry(bsmMethodHandleIndex = bsmRef, argIndices = args)
            }
        } else {
            input.skipNBytes(length)
        }
    }
    return result
}

private fun readFields(input: DataInputStream, utf8: Array<String?>): List<JvmFieldSignature> {
    val count = input.readUnsignedShort()
    return List(count) {
        val accessFlags = input.readUnsignedShort()
        val nameIdx = input.readUnsignedShort()
        val descIdx = input.readUnsignedShort()
        skipAttributes(input)
        JvmFieldSignature(
            name = utf8[nameIdx].orEmpty(),
            descriptor = utf8[descIdx].orEmpty(),
            isStatic = (accessFlags and ACC_STATIC) != 0,
        )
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

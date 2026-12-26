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

@file:Suppress("MagicNumber", "CyclomaticComplexMethod")

package com.alexvanyo.composelife.lean

internal fun diffI32Arith(a: Int, b: Int, c: Int): Int {
    val sum = a + b
    val diff = sum - c
    val prod = diff * (a xor b)
    val neg = -prod
    return (neg and (a or 0x5A5A5A5A)) xor (b + c)
}

internal fun diffI32Shifts(x: Int, s: Int): Int {
    val shl = x shl s
    val shr = x shr s
    val ushr = x ushr s
    return (shl xor shr) + ushr
}

internal fun diffI32Div(a: Int, b: Int): Int = a / b

internal fun diffI32Rem(a: Int, b: Int): Int = a % b

internal fun diffI64Arith(a: Long, b: Long): Long {
    val sum = a + b
    val diff = a - b
    val prod = (sum * diff) xor (0L - a)
    return (prod and (b or 0x0F0F0F0F0F0F0F0FL)) + (a xor b)
}

internal fun diffI64Neg(a: Long): Long = -a

internal fun diffI64Shifts(x: Long, s: Int): Long {
    val shl = x shl s
    val shr = x shr s
    val ushr = x ushr s
    return (shl xor shr) + ushr
}

internal fun diffI64Div(a: Long, b: Long): Long = a / b

internal fun diffI64Rem(a: Long, b: Long): Long = a % b

internal fun diffI64Cmp(a: Long, b: Long): Int = when {
    a < b -> -1
    a > b -> 1
    else -> 0
}

internal fun diffIntNarrowing(x: Int): Int {
    val b = x.toByte().toInt()
    val c = x.toChar().code
    val s = x.toShort().toInt()
    val wide = x.toLong()
    val back = (wide + 3L).toInt()
    return (b * 31 + c) * 17 + s + back
}

internal fun diffF32AddBits(aBits: Int, bBits: Int): Int {
    val a = java.lang.Float.intBitsToFloat(aBits)
    val b = java.lang.Float.intBitsToFloat(bBits)
    return (a + b).toRawBits()
}

internal fun diffF32SubBits(aBits: Int, bBits: Int): Int {
    val a = java.lang.Float.intBitsToFloat(aBits)
    val b = java.lang.Float.intBitsToFloat(bBits)
    return (a - b).toRawBits()
}

internal fun diffF32MulBits(aBits: Int, bBits: Int): Int {
    val a = java.lang.Float.intBitsToFloat(aBits)
    val b = java.lang.Float.intBitsToFloat(bBits)
    return (a * b).toRawBits()
}

internal fun diffF32DivBits(aBits: Int, bBits: Int): Int {
    val a = java.lang.Float.intBitsToFloat(aBits)
    val b = java.lang.Float.intBitsToFloat(bBits)
    return (a / b).toRawBits()
}

internal fun diffF32NegBits(aBits: Int): Int = (-java.lang.Float.intBitsToFloat(aBits)).toRawBits()

internal fun diffF32ToInt(aBits: Int): Int = java.lang.Float.intBitsToFloat(aBits).toInt()

internal fun diffF32ToLong(aBits: Int): Long = java.lang.Float.intBitsToFloat(aBits).toLong()

internal fun diffF64ToInt(a: Double): Int = a.toInt()

internal fun diffF64ToLong(a: Double): Long = a.toLong()

internal fun diffIntToFloatBits(x: Int): Int = x.toFloat().toRawBits()

internal fun diffLongToFloatBits(x: Long): Int = x.toFloat().toRawBits()

internal fun diffIntToDouble(x: Int): Double = x.toDouble()

internal fun diffLongToDouble(x: Long): Double = x.toDouble()

internal fun diffF32ToF64(aBits: Int): Double = java.lang.Float.intBitsToFloat(aBits).toDouble()

internal fun diffF64ToF32Bits(a: Double): Int = a.toFloat().toRawBits()

internal fun diffF64Arith(a: Double, b: Double): Double = ((a + b) - (a * 0.5)) / (if (b == 0.0) 1.0 else b) + (-a)

internal fun diffF32CmpMask(aBits: Int, bBits: Int): Int {
    val a = java.lang.Float.intBitsToFloat(aBits)
    val b = java.lang.Float.intBitsToFloat(bBits)
    var mask = 0
    if (a < b) mask = mask or 1
    if (a <= b) mask = mask or 2
    if (a > b) mask = mask or 4
    if (a >= b) mask = mask or 8
    if (a == b) mask = mask or 16
    if (a != b) mask = mask or 32
    return mask
}

internal fun diffF64CmpMask(a: Double, b: Double): Int {
    var mask = 0
    if (a < b) mask = mask or 1
    if (a <= b) mask = mask or 2
    if (a > b) mask = mask or 4
    if (a >= b) mask = mask or 8
    if (a == b) mask = mask or 16
    if (a != b) mask = mask or 32
    return mask
}

internal fun diffTableSwitch(x: Int): Int = when (x) {
    0 -> 10
    1 -> 20
    2 -> 30
    3 -> 40
    else -> -1
}

internal fun diffLookupSwitch(x: Int): Int = when (x) {
    -1000 -> 1
    7 -> 2
    42 -> 3
    999999 -> 4
    else -> 0
}

internal fun diffLoopSum(n: Int): Int {
    var i = 0
    var acc = 0
    while (i < n) {
        acc += i
        i += 1
    }
    var j = n
    while (j > 0) {
        acc += j
        j -= 2
    }
    return acc
}

internal fun diffIntArrayOps(len: Int, idx: Int, value: Int): Int {
    val arr = IntArray(len)
    arr[idx] = value
    return arr[idx] + arr.size
}

internal fun diffByteAndCharArray(b: Int, c: Int): Int {
    val bytes = ByteArray(2)
    bytes[0] = b.toByte()
    bytes[1] = (b + 1).toByte()
    val chars = CharArray(2)
    chars[0] = c.toChar()
    chars[1] = (c + 1).toChar()
    return bytes[0].toInt() * 1000 + bytes[1].toInt() + chars[0].code * 7 + chars[1].code
}

internal fun diffLongArrayOps(a: Long, b: Long): Long {
    val arr = LongArray(2)
    arr[0] = a
    arr[1] = b
    return arr[0] + arr[1] * 3L
}

internal fun diffUnsignedIntOps(a: Int, b: Int): Int {
    val cmp = Integer.compareUnsigned(a, b)
    val div = Integer.divideUnsigned(a, b)
    val rem = Integer.remainderUnsigned(a, b)
    val nlz = Integer.numberOfLeadingZeros(a)
    return cmp + div + rem + nlz
}

internal fun diffUnsignedLongOps(a: Long, b: Long): Int {
    val cmp = java.lang.Long.compareUnsigned(a, b)
    val h = java.lang.Long.hashCode(a xor b)
    return cmp + h
}

internal fun diffMathI32(a: Int, b: Int): Int = Math.abs(a) + Math.max(a, b)

internal fun diffMathI64(a: Long): Long = Math.abs(a)

internal fun diffMathSignumF32Bits(aBits: Int): Int = Math.signum(java.lang.Float.intBitsToFloat(aBits)).toRawBits()

internal fun diffMathFloorF64(a: Double): Double = Math.floor(a)

internal fun diffMathSqrtF64(a: Double): Double = Math.sqrt(a)

internal fun diffCoerceInI32(v: Int, lo: Int, hi: Int): Int = v.coerceIn(lo, hi)

internal fun diffStringOps(a: String, b: String, n: Int): String {
    val sb = StringBuilder()
    sb.append(a)
    sb.append(':')
    sb.append(n)
    sb.append(':')
    sb.append(b)
    return sb.toString()
}

internal fun diffUtf8RoundTrip(s: String): String = s.encodeToByteArray().decodeToString()

internal fun diffCharArrayConcat(c0: Int, c1: Int): String {
    val chars = CharArray(2)
    chars[0] = c0.toChar()
    chars[1] = c1.toChar()
    return chars.concatToString()
}

internal fun diffTemplateConcat(name: String, count: Int): String = "[$name=$count]"

internal fun diffObjArrayStoreLoad(a: String, b: String, idx: Int): String {
    val arr = arrayOfNulls<String>(2)
    arr[0] = a
    arr[1] = b
    return arr[idx] ?: "null"
}

@Suppress("UNCHECKED_CAST")
internal fun diffObjArrayStoreCompat(storeBad: Boolean): Int {
    val arr: Array<Any?> = arrayOfNulls<String>(1) as Array<Any?>
    arr[0] = if (storeBad) Integer.valueOf(7) else "ok"
    return arr.size
}

internal fun diffCollectionDedupAndIter(a: String, b: String): String {
    val dedup: Iterable<String> = listOf(a, b, a).map { "[$it]" }.toSet()
    val sb = StringBuilder()
    for (item in dedup) {
        if (sb.toString() != "") sb.append(',')
        sb.append(item)
    }
    return sb.toString()
}

internal fun diffArraysCopyAndPair(a: String, b: String, newLen: Int): String {
    val arr = arrayOf(a, b)
    val copied = java.util.Arrays.copyOf(arr, newLen)
    val pair = Pair(copied[0] ?: "null", copied[newLen - 1] ?: "null")
    return "${pair.first}:${pair.second}:${pair.first == pair.second}"
}

internal fun diffInstanceOfAndCast(kind: Int): Int {
    val obj: Any? = when (kind) {
        0 -> null
        1 -> "hello"
        else -> ArrayList<String>()
    }
    var mask = 0
    if (obj is CharSequence) mask = mask or 1
    if (obj is List<*>) mask = mask or 2
    if (obj is ArrayList<*>) mask = mask or 4
    if (obj is String) {
        val s = obj
        if (s == "hello") mask = mask or 8
    }
    return mask
}

internal fun diffBadCastFailClosed(): Int {
    val obj: Any = ArrayList<String>()
    val s = obj as String
    return if (s == "x") 1 else 0
}

internal fun diffThrowFailClosed(shouldThrow: Boolean): Int {
    require(!shouldThrow) { "boom" }
    return 42
}

internal fun diffTypedArrays(bVal: Int, sVal: Int, fBits: Int, dVal: Double): Int {
    val bs = BooleanArray(2)
    bs[0] = (bVal and 1) != 0
    bs[1] = bVal > 0
    val ss = ShortArray(2)
    ss[0] = sVal.toShort()
    ss[1] = (-sVal).toShort()
    val fs = FloatArray(2)
    fs[0] = java.lang.Float.intBitsToFloat(fBits)
    fs[1] = fs[0] + 1.0f
    val ds = DoubleArray(2)
    ds[0] = dVal
    ds[1] = dVal - 0.5
    val boolBit = if (bs[0] || bs[1]) 1 else 0
    return boolBit + ss[0].toInt() + ss[1].toInt() + fs[1].toInt() + ds[1].toInt()
}

internal fun diffMultiDimArrayAndJdkSubtypes(): Int {
    val grid: Any = Array(1) { arrayOf("hi") }
    val intGrid: Any = Array(1) { IntArray(0) }
    val sb: Any = StringBuilder().append(1234567890123L).append(null as String?)
    var mask = 0
    if (grid is Array<*>) mask = mask or 1
    if (intGrid is Array<*>) mask = mask or 2
    if (sb is Appendable) mask = mask or 4
    if (sb is Comparable<*>) mask = mask or 8
    if (sb.toString() == "1234567890123null") mask = mask or 16
    return mask
}

internal fun diffRefEqAndAreEqual(same: Boolean, a: String, b: String): Int {
    val x = ArrayList<String>()
    val y = if (same) x else ArrayList<String>()
    var mask = 0
    if (x === y) mask = mask or 1
    if (x !== y) mask = mask or 2
    if (a == b) mask = mask or 4
    return mask
}

internal fun diffClassLiteralAndInstanceOf(same: Boolean): Int {
    val c1: Any = String::class.java
    val c2: Any = if (same) String::class.java else StringBuilder::class.java
    var mask = 0
    if (c1 === c2) mask = mask or 1
    if (c1 !== c2) mask = mask or 2
    if (c1 == c2) mask = mask or 4
    if (c1 is Class<*>) mask = mask or 8
    if (c1 is java.io.Serializable) mask = mask or 16
    return mask
}

internal fun diffFremBits(aBits: Int, bBits: Int): Int {
    val a = java.lang.Float.intBitsToFloat(aBits)
    val b = java.lang.Float.intBitsToFloat(bBits)
    return (a % b).toRawBits()
}

internal fun diffDrem(a: Double, b: Double): Double = a % b

internal fun diffFloatBuiltins(aBits: Int, bBits: Int): Int {
    val a = java.lang.Float.intBitsToFloat(aBits)
    val b = java.lang.Float.intBitsToFloat(bBits)
    val h = java.lang.Float.hashCode(a)
    val cmp = java.lang.Float.compare(a, b)
    val nan = if (java.lang.Float.isNaN(a)) 1 else 0
    val absBits = java.lang.Float.hashCode(Math.abs(a))
    val minBits = java.lang.Float.hashCode(Math.min(a, b))
    val maxBits = java.lang.Float.hashCode(Math.max(a, b))
    return h xor (cmp * 31) xor (nan * 17) xor absBits xor (minBits * 7) xor (maxBits * 13)
}

internal fun diffDoubleBuiltins(a: Double, b: Double): Int {
    val h = java.lang.Double.hashCode(a)
    val cmp = java.lang.Double.compare(a, b)
    val nan = if (java.lang.Double.isNaN(a)) 1 else 0
    val raw = java.lang.Double.doubleToRawLongBits(a)
    return h xor (cmp * 31) xor (nan * 17) xor raw.toInt() xor (raw ushr 32).toInt()
}

internal fun diffPrimitiveAndLongBuiltins(i: Int, b: Boolean, c: Int, x: Long, y: Int): Int {
    val ih = Integer.hashCode(i)
    val bh = java.lang.Boolean.hashCode(b)
    val ch = Character.hashCode(c.toChar())
    val bc = java.lang.Long.bitCount(x)
    val ntz = java.lang.Long.numberOfTrailingZeros(x)
    val mn = Math.min(i, y)
    return ih xor (bh * 3) xor (ch * 5) xor (bc * 7) xor (ntz * 11) xor (mn * 13)
}

internal fun diffStringHashAndEquals(a: String, b: String): Int {
    val ha = a.hashCode()
    val eq = if (a.equals(b)) 1 else 0
    val other: Any? = null
    val eqNull = if (a.equals(other)) 2 else 0
    return ha xor eq xor eqNull
}

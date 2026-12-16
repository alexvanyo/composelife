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

internal fun stripLeanCommentsAndStringsViews(source: String): List<String> {
    val plain = LeanFixturesSourceScanner(
        source = source,
        preserveStrings = false,
        interpolationMode = InterpolationMode.NONE,
    ).strip()
    val builtinInterp = LeanFixturesSourceScanner(
        source = source,
        preserveStrings = false,
        interpolationMode = InterpolationMode.BUILTIN_ONLY,
    ).strip()
    val anyBangInterp = LeanFixturesSourceScanner(
        source = source,
        preserveStrings = false,
        interpolationMode = InterpolationMode.ANY_BANG_PREFIX,
    ).strip()
    val topLevelAllStrings = LeanFixturesSourceScanner(
        source = source,
        preserveStrings = false,
        interpolationMode = InterpolationMode.TOP_LEVEL_ALL_STRINGS,
    ).strip()
    val allStrings = LeanFixturesSourceScanner(
        source = source,
        preserveStrings = false,
        interpolationMode = InterpolationMode.ALL_STRINGS,
    ).strip()
    val allStringsRawHoles = LeanFixturesSourceScanner(
        source = source,
        preserveStrings = false,
        interpolationMode = InterpolationMode.ALL_STRINGS_RAW_HOLES,
    ).strip()
    return listOf(plain, builtinInterp, anyBangInterp, topLevelAllStrings, allStrings, allStringsRawHoles).distinct()
}

internal fun stripLeanCommentsPreservingStrings(source: String): String = LeanFixturesSourceScanner(
    source = source,
    preserveStrings = true,
    interpolationMode = InterpolationMode.NONE,
).strip()

private enum class InterpolationMode {
    NONE,
    BUILTIN_ONLY,
    ANY_BANG_PREFIX,
    TOP_LEVEL_ALL_STRINGS,
    ALL_STRINGS,
    ALL_STRINGS_RAW_HOLES,
}

private val builtinInterpPrefixes = setOf("s!", "f!", "m!", "println!")

private fun isLeanIdentStart(ch: Char): Boolean = ch.isLetter() ||
    ch == '_' ||
    ch.category == CharCategory.MODIFIER_LETTER

private fun isLeanIdentContinue(ch: Char): Boolean = ch.isLetterOrDigit() ||
    ch in "_'!?" ||
    ch in '\u1D62'..'\u1D6A' ||
    ch in '\u2070'..'\u209F' ||
    ch.category == CharCategory.OTHER_NUMBER ||
    ch.category == CharCategory.MODIFIER_LETTER ||
    ch.category == CharCategory.NON_SPACING_MARK

private fun charLiteralCloseIdx(source: String, next: Int, first: Char): Int = if (first == '\\') {
    when (source.getOrNull(next + 1)) {
        null, '\n' -> -1
        'x' -> next + 4
        'u' -> next + 6
        else -> next + 2
    }
} else {
    next + 1
}

private fun precedingLeanToken(out: StringBuilder, minOutIdx: Int): String? {
    var j = out.length - 1
    while (j >= minOutIdx && out[j].isWhitespace()) j--
    if (j < minOutIdx) return null
    var k = if (out[j] == '!') j - 1 else j
    while (k >= minOutIdx && isLeanIdentContinue(out[k])) k--
    return out.substring(k + 1, j + 1)
}

private fun hasPrefixToken(token: String?, anyBang: Boolean): Boolean = when {
    token == null -> false
    token == "dbg_trace" -> true
    !token.endsWith('!') -> false
    anyBang -> token.length >= 2
    else -> token in builtinInterpPrefixes
}

private fun hasInterpolationPrefix(out: StringBuilder, interpolationMode: InterpolationMode, minOutIdx: Int): Boolean =
    when (interpolationMode) {
        InterpolationMode.NONE -> false

        InterpolationMode.ALL_STRINGS,
        InterpolationMode.ALL_STRINGS_RAW_HOLES,
        -> true

        InterpolationMode.TOP_LEVEL_ALL_STRINGS ->
            minOutIdx == 0 || hasPrefixToken(precedingLeanToken(out, minOutIdx), anyBang = false)

        InterpolationMode.BUILTIN_ONLY ->
            hasPrefixToken(precedingLeanToken(out, minOutIdx), anyBang = false)

        InterpolationMode.ANY_BANG_PREFIX ->
            hasPrefixToken(precedingLeanToken(out, minOutIdx), anyBang = true)
    }

internal fun findBalancedLeanAttributeBlocks(stripped: String): List<Pair<Int, String>> {
    val result = mutableListOf<Pair<Int, String>>()
    val startPattern = Regex("""@\[|\battribute\s*\[""")
    for (match in startPattern.findAll(stripped)) {
        val openBracket = match.range.last
        var depth = 1
        var i = openBracket + 1
        while (i < stripped.length && depth > 0) {
            when (stripped[i]) {
                '[' -> depth++
                ']' -> depth--
            }
            i++
        }
        val endIdx = if (depth == 0) i else stripped.length
        result += match.range.first to stripped.substring(match.range.first, endIdx)
    }
    return result
}

private class LeanFixturesSourceScanner(
    private val source: String,
    private val preserveStrings: Boolean,
    private val interpolationMode: InterpolationMode,
) {
    private val out = StringBuilder(source.length)
    private var inIdent = false
    private var prevWasDot = false

    fun strip(): String {
        var i = 0
        while (i < source.length) {
            val next = stepToken(i, preserveStrings, minOutIdx = 0)
            if (next > i) {
                inIdent = false
                prevWasDot = false
                i = next
            } else {
                appendCodeChar(source[i])
                i++
            }
        }
        return out.toString()
    }

    private fun appendCodeChar(ch: Char) {
        out.append(ch)
        inIdent = if (inIdent) isLeanIdentContinue(ch) else isLeanIdentStart(ch)
        prevWasDot = ch == '.'
    }

    private fun stepToken(i: Int, preserve: Boolean, minOutIdx: Int): Int = when {
        source.startsWith("--", i) || source.startsWith("/-", i) -> skipComment(i)
        source[i] == '«' -> copyGuillemetIdent(i)
        source[i] == '\'' -> scanCharLiteralOrKeep(i, preserve)
        source[i] == 'r' -> scanRawStringOrKeep(i, preserve)
        source[i] == '"' -> scanDoubleQuotedString(i, preserve, minOutIdx)
        else -> i
    }

    private fun copyGuillemetIdent(start: Int): Int {
        out.append(source[start])
        var i = start + 1
        var closed = false
        while (i < source.length && source[i] != '\n' && !closed) {
            val ch = source[i]
            out.append(ch)
            i++
            if (ch == '»') closed = true
        }
        check(closed) { "Unterminated Lean guillemet identifier." }
        return i
    }

    private fun scanCharLiteralOrKeep(start: Int, preserve: Boolean): Int {
        val next = start + 1
        val first = source.getOrNull(next)
        val invalid = inIdent || prevWasDot || first == null
        if (invalid || first == '\n' || first == '\'') return start
        val closeIdx = charLiteralCloseIdx(source, next, first)
        val end = if (closeIdx > next && source.getOrNull(closeIdx) == '\'') closeIdx + 1 else start
        if (end > start) {
            if (preserve) out.append(source, start, end) else repeat(end - start) { out.append(' ') }
        }
        return end
    }

    private fun skipComment(start: Int): Int {
        if (source.startsWith("--", start)) {
            var j = start
            while (j < source.length && source[j] != '\n') {
                out.append(' ')
                j++
            }
            return j
        }
        var i = start + 2
        var depth = 1
        out.append("  ")
        while (i < source.length && depth > 0) {
            when {
                source.startsWith("/-", i) -> {
                    depth++
                    out.append("  ")
                    i += 2
                }

                source.startsWith("-/", i) -> {
                    depth--
                    out.append("  ")
                    i += 2
                }

                else -> {
                    out.append(if (source[i] == '\n') '\n' else ' ')
                    i++
                }
            }
        }
        check(depth == 0) { "Unterminated Lean block comment." }
        return i
    }

    private fun appendStringEscape(i: Int, preserve: Boolean) {
        if (preserve) {
            out.append(source[i]).append(source[i + 1])
        } else {
            out.append(' ').append(if (source[i + 1] == '\n') '\n' else ' ')
        }
    }

    private fun scanDoubleQuotedString(start: Int, preserve: Boolean, minOutIdx: Int): Int {
        val parseHoles = !preserve && hasInterpolationPrefix(out, interpolationMode, minOutIdx)
        out.append(if (preserve) '"' else ' ')
        var i = start + 1
        var closed = false
        while (i < source.length && !closed) {
            val ch = source[i]
            if (ch == '\\' && i + 1 < source.length) {
                appendStringEscape(i, preserve)
                i += 2
            } else if (parseHoles && ch == '{') {
                val savedLen = out.length
                val holeEnd = tryScanInterpolatedExpr(i)
                if (holeEnd != null) {
                    i = holeEnd
                } else {
                    out.setLength(savedLen)
                    i = copyStringRemainderFailSafe(i)
                    closed = true
                }
            } else {
                out.append(if (preserve || ch == '\n') ch else ' ')
                i++
                if (ch == '"') closed = true
            }
        }
        check(closed) { "Unterminated Lean string literal." }
        return i
    }

    private fun tryScanInterpolatedExpr(openBrace: Int): Int? {
        out.append(' ')
        inIdent = false
        prevWasDot = false
        val holeMinOutIdx = out.length
        var i = openBrace + 1
        var depth = 1
        while (i < source.length && depth > 0) {
            val next = try {
                if (interpolationMode == InterpolationMode.ALL_STRINGS_RAW_HOLES) {
                    if (source[i] == '"') scanDoubleQuotedString(i, preserve = false, minOutIdx = holeMinOutIdx) else i
                } else {
                    stepToken(i, preserve = false, minOutIdx = holeMinOutIdx)
                }
            } catch (_: IllegalStateException) {
                return null
            }
            i = when {
                next > i -> {
                    inIdent = false
                    prevWasDot = false
                    next
                }

                source[i] == '{' -> {
                    depth++
                    appendCodeChar('{')
                    i + 1
                }

                source[i] == '}' -> {
                    depth--
                    out.append(if (depth == 0) ' ' else '}')
                    inIdent = false
                    prevWasDot = false
                    i + 1
                }

                else -> {
                    appendCodeChar(source[i])
                    i + 1
                }
            }
        }
        return if (depth == 0) i else null
    }

    private fun copyStringRemainderFailSafe(start: Int): Int {
        var i = start
        var closed = false
        while (i < source.length && !closed) {
            val ch = source[i]
            if (ch == '\\' && i + 1 < source.length) {
                out.append(ch).append(source[i + 1])
                i += 2
            } else if (ch == '"') {
                out.append(' ')
                i++
                closed = true
            } else {
                out.append(ch)
                i++
            }
        }
        check(closed) { "Unterminated Lean string literal." }
        return i
    }

    private fun scanRawStringOrKeep(start: Int, preserve: Boolean): Int {
        var i = start + 1
        var hashes = 0
        while (i < source.length && source[i] == '#') {
            hashes++
            i++
        }
        if (inIdent || prevWasDot || source.getOrNull(i) != '"') return start
        val openLen = hashes + 2
        if (preserve) out.append(source, start, start + openLen) else repeat(openLen) { out.append(' ') }
        i++
        val closing = "\"" + "#".repeat(hashes)
        var closed = false
        while (i < source.length && !closed) {
            if (source.startsWith(closing, i)) {
                if (preserve) out.append(closing) else repeat(closing.length) { out.append(' ') }
                i += closing.length
                closed = true
            } else {
                out.append(if (preserve || source[i] == '\n') source[i] else ' ')
                i++
            }
        }
        check(closed) { "Unterminated Lean raw string literal." }
        return i
    }
}

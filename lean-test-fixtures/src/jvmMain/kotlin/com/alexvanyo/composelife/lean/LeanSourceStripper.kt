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
    val noHoleComments = LeanFixturesSourceScanner(
        source = source,
        preserveStrings = false,
        interpolationMode = InterpolationMode.ALL_NONBARE_NO_HOLE_COMMENTS,
    ).strip()
    val allNoHoleComments = LeanFixturesSourceScanner(
        source = source,
        preserveStrings = false,
        interpolationMode = InterpolationMode.ALL_STRINGS_NO_HOLE_COMMENTS,
    ).strip()
    return listOf(
        plain,
        builtinInterp,
        anyBangInterp,
        topLevelAllStrings,
        allStrings,
        noHoleComments,
        allNoHoleComments,
    ).distinct()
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
    ALL_NONBARE_NO_HOLE_COMMENTS,
    ALL_STRINGS_NO_HOLE_COMMENTS,
}

private val builtinInterpPrefixes = setOf("s!", "f!", "m!", "println!")
private val builtinInterpMacroNames = setOf("dbg_trace", "throwError", "logInfo", "logWarning", "logError")

private object LeanIdentChars {
    fun isStart(cp: Int): Boolean = cp in 'a'.code..'z'.code ||
        cp in 'A'.code..'Z'.code ||
        cp == '_'.code ||
        isLetterLike(cp)

    fun isContinue(cp: Int): Boolean = isStart(cp) ||
        cp in '0'.code..'9'.code ||
        cp == '\''.code ||
        cp == '!'.code ||
        cp == '?'.code ||
        isSubScriptAlnum(cp)

    fun copyNumberLiteral(source: String, start: Int, out: StringBuilder): Int {
        val prefix = if (source[start] == '0') source.getOrNull(start + 1)?.lowercaseChar() else null
        val end = if (prefix == 'x' || prefix == 'b' || prefix == 'o') {
            skipRadixDigits(source, start + 2, prefix)
        } else {
            skipDecimalAndExponent(source, start)
        }
        out.append(source, start, end)
        return end
    }

    private fun skipDecimalAndExponent(source: String, start: Int): Int {
        var i = skipRadixDigits(source, start, 'd')
        if (source.getOrNull(i) == '.') {
            val next = source.getOrNull(i + 1)
            val isFieldOrRange = next == '.' || next == '«' ||
                (next != null && isStart(Character.codePointAt(source, i + 1)))
            if (!isFieldOrRange) {
                i = skipRadixDigits(source, i + 1, 'd')
            }
        }
        val exp = source.getOrNull(i)
        if (exp == 'e' || exp == 'E') {
            val sign = source.getOrNull(i + 1)
            val expDigits = if (sign == '+' || sign == '-') i + 2 else i + 1
            if (source.getOrNull(expDigits) in '0'..'9') {
                i = skipRadixDigits(source, expDigits, 'd')
            }
        }
        return i
    }

    private fun skipRadixDigits(source: String, start: Int, radix: Char): Int {
        var i = start
        while (i < source.length) {
            val ch = source[i]
            val ok = ch == '_' || when (radix) {
                'x' -> ch in '0'..'9' || ch in 'a'..'f' || ch in 'A'..'F'
                'b' -> ch == '0' || ch == '1'
                'o' -> ch in '0'..'7'
                else -> ch in '0'..'9'
            }
            if (!ok) break
            i++
        }
        return i
    }

    private fun isLetterLike(cp: Int): Boolean = (cp in 0x03B1..0x03C9 && cp != 0x03BB) ||
        (cp in 0x0391..0x03A9 && cp != 0x03A0 && cp != 0x03A3) ||
        cp in 0x03CA..0x03FB ||
        cp in 0x1F00..0x1FFE ||
        cp in 0x2100..0x214F ||
        cp in 0x1D49C..0x1D59F ||
        (cp in 0x00C0..0x00FF && cp != 0x00D7 && cp != 0x00F7) ||
        cp in 0x0100..0x017F

    private fun isSubScriptAlnum(cp: Int): Boolean = cp in 0x2080..0x2089 ||
        cp in 0x2090..0x209C ||
        cp in 0x1D62..0x1D6A ||
        cp == 0x2C7C
}

private fun charLiteralCloseIdx(source: String, next: Int, first: Char): Int = if (first == '\\') {
    when (source.getOrNull(next + 1)) {
        null, '\n' -> -1
        'x' -> next + 4
        'u' -> next + 6
        else -> next + 2
    }
} else if (first.isHighSurrogate() && source.getOrNull(next + 1)?.isLowSurrogate() == true) {
    next + 2
} else {
    next + 1
}

private fun precedingLeanToken(out: StringBuilder, minOutIdx: Int): String? {
    var j = out.length - 1
    while (j >= minOutIdx && out[j].isWhitespace()) j--
    if (j < minOutIdx) return null
    var k = if (out[j] == '!') j else j + 1
    while (k > minOutIdx) {
        val cp = Character.codePointBefore(out, k)
        val count = Character.charCount(cp)
        if (k - count < minOutIdx || !LeanIdentChars.isContinue(cp)) break
        k -= count
    }
    return out.substring(k, j + 1)
}

private fun hasNonBareInterpPrefix(out: StringBuilder, minOutIdx: Int): Boolean {
    var j = out.length - 1
    while (j >= minOutIdx && out[j].isWhitespace()) j--
    if (j < minOutIdx) return false
    val ch = out[j]
    return ch == ']' || ch == ')' || ch == '!' || LeanIdentChars.isContinue(Character.codePointBefore(out, j + 1))
}

private fun hasPrefixToken(token: String?, anyBang: Boolean): Boolean = when {
    token == null -> false
    token in builtinInterpMacroNames -> true
    !token.endsWith('!') -> false
    anyBang -> token.length >= 2
    else -> token in builtinInterpPrefixes
}

private fun hasInterpolationPrefix(out: StringBuilder, interpolationMode: InterpolationMode, minOutIdx: Int): Boolean =
    when (interpolationMode) {
        InterpolationMode.NONE -> false

        InterpolationMode.ALL_STRINGS,
        InterpolationMode.ALL_STRINGS_NO_HOLE_COMMENTS,
        -> true

        InterpolationMode.ALL_NONBARE_NO_HOLE_COMMENTS ->
            minOutIdx == 0 || hasNonBareInterpPrefix(out, minOutIdx)

        InterpolationMode.TOP_LEVEL_ALL_STRINGS ->
            minOutIdx == 0 || hasPrefixToken(precedingLeanToken(out, minOutIdx), anyBang = false)

        InterpolationMode.BUILTIN_ONLY ->
            hasPrefixToken(precedingLeanToken(out, minOutIdx), anyBang = false)

        InterpolationMode.ANY_BANG_PREFIX ->
            hasPrefixToken(precedingLeanToken(out, minOutIdx), anyBang = true)
    }

internal fun normalizeLeanGuillemets(text: String): String {
    if ('«' !in text && '»' !in text) return text
    val out = StringBuilder(text.length)
    for (i in text.indices) {
        when (val ch = text[i]) {
            '«' -> if (i > 0 && text[i - 1] != '.' && text[i - 1] != '`') out.append(' ')
            '»' -> if (i + 1 < text.length && text[i + 1] != '.') out.append(' ')
            else -> out.append(ch)
        }
    }
    return out.toString()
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
                '«' -> {
                    val closeGuillemet = stripped.indexOf('»', i + 1)
                    i = if (closeGuillemet >= 0) closeGuillemet + 1 else stripped.length
                }

                '[' -> {
                    depth++
                    i++
                }

                ']' -> {
                    depth--
                    i++
                }

                else -> i++
            }
        }
        val endIdx = if (depth == 0) i else stripped.length
        val block = normalizeLeanGuillemets(stripped.substring(match.range.first, endIdx))
        result += match.range.first to block
    }
    return result
}

private object LeanCommentScanner {
    fun skipComment(source: String, out: StringBuilder, start: Int): Int = when {
        source.startsWith("--", start) -> skipLineComment(source, out, start)

        source.startsWith("/-!", start) || source.startsWith("/--", start) ->
            skipDocComment(source, out, start)

        else -> skipPlainBlockComment(source, out, start)
    }

    private fun skipLineComment(source: String, out: StringBuilder, start: Int): Int {
        var j = start
        while (j < source.length && source[j] != '\n') {
            out.append(' ')
            j++
        }
        return j
    }

    private fun skipBlockCommentBody(source: String, out: StringBuilder, start: Int): Int {
        var i = start
        var depth = 1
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

    private fun skipPlainBlockComment(source: String, out: StringBuilder, start: Int): Int {
        out.append("  ")
        var i = start + 2
        if (i < source.length) {
            val cp = Character.codePointAt(source, i)
            val count = Character.charCount(cp)
            out.append(if (cp == '\n'.code) '\n' else ' ')
            if (count > 1) out.append(' ')
            i += count
        }
        return skipBlockCommentBody(source, out, i)
    }

    private fun skipDocComment(source: String, out: StringBuilder, start: Int): Int {
        // Lean 4.34.0 parses `/-!` and `/--` via `symbolNoAntiquot`, which runs `whitespace`
        // (skipping whitespace, `--` line comments, and plain `/- ... -/` block comments)
        // before entering `commentBody` (`finishCommentBlock 1`).
        out.append("   ")
        var i = start + 3
        var scanning = true
        while (i < source.length && scanning) {
            val ch = source[i]
            val isPlainBlock = source.startsWith("/-", i) &&
                !source.startsWith("/-!", i) &&
                !source.startsWith("/--", i)
            when {
                ch.isWhitespace() -> {
                    out.append(if (ch == '\n') '\n' else ' ')
                    i++
                }

                source.startsWith("--", i) -> i = skipLineComment(source, out, i)

                isPlainBlock -> i = skipPlainBlockComment(source, out, i)

                else -> scanning = false
            }
        }
        return skipBlockCommentBody(source, out, i)
    }
}

private class LeanFixturesSourceScanner(
    private val source: String,
    private val preserveStrings: Boolean,
    private val interpolationMode: InterpolationMode,
) {
    private val out = StringBuilder(source.length)
    private var inIdent = false
    private var prevWasDot = false
    private var prevWasBacktick = false

    fun strip(): String {
        var i = 0
        while (i < source.length) {
            val next = stepToken(i, preserveStrings, minOutIdx = 0)
            if (next > i) {
                inIdent = false
                prevWasDot = false
                prevWasBacktick = false
                i = next
            } else {
                i = appendCodePoint(i)
            }
        }
        return out.toString()
    }

    private fun appendCodePoint(i: Int): Int {
        val cp = Character.codePointAt(source, i)
        val count = Character.charCount(cp)
        out.append(source, i, i + count)
        inIdent = if (inIdent) LeanIdentChars.isContinue(cp) else LeanIdentChars.isStart(cp)
        prevWasDot = cp == '.'.code
        prevWasBacktick = cp == '`'.code
        return i + count
    }

    private fun stepToken(i: Int, preserve: Boolean, minOutIdx: Int): Int = when {
        source.startsWith("--", i) || source.startsWith("/-", i) -> LeanCommentScanner.skipComment(source, out, i)
        source[i] == '«' -> copyGuillemetIdent(i)
        !inIdent && source[i] in '0'..'9' -> LeanIdentChars.copyNumberLiteral(source, i, out)
        source[i] == '\'' -> scanCharLiteralOrKeep(i, preserve)
        source[i] == 'r' -> scanRawStringOrKeep(i, preserve)
        source[i] == '"' -> scanDoubleQuotedString(i, preserve, minOutIdx)
        else -> i
    }

    private fun copyGuillemetIdent(start: Int): Int {
        out.append(source[start])
        var i = start + 1
        var closed = false
        while (i < source.length && !closed) {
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
        val blocked = inIdent || prevWasDot || prevWasBacktick
        if (blocked || first == null || first == '\'') return start
        val closeIdx = charLiteralCloseIdx(source, next, first)
        val end = if (closeIdx > next && source.getOrNull(closeIdx) == '\'') closeIdx + 1 else start
        if (end > start) {
            if (preserve) {
                out.append(source, start, end)
            } else {
                for (k in start until end) {
                    out.append(if (source[k] == '\n') '\n' else ' ')
                }
            }
        }
        return end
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
        prevWasBacktick = false
        val holeMinOutIdx = out.length
        var i = openBrace + 1
        var depth = 1
        while (i < source.length && depth > 0) {
            val next = try {
                val skipComments = interpolationMode != InterpolationMode.ALL_NONBARE_NO_HOLE_COMMENTS &&
                    interpolationMode != InterpolationMode.ALL_STRINGS_NO_HOLE_COMMENTS
                if (!skipComments && (source.startsWith("--", i) || source.startsWith("/-", i))) {
                    i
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
                    prevWasBacktick = false
                    next
                }

                source[i] == '{' -> {
                    depth++
                    appendCodePoint(i)
                }

                source[i] == '}' -> {
                    depth--
                    out.append(if (depth == 0) ' ' else '}')
                    inIdent = false
                    prevWasDot = false
                    prevWasBacktick = false
                    i + 1
                }

                else -> appendCodePoint(i)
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
        val blocked = inIdent || prevWasDot || prevWasBacktick
        if (blocked || source.getOrNull(i) != '"') return start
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

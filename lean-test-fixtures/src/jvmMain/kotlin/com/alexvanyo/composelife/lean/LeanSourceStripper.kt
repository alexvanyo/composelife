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

internal fun stripLeanCommentsAndStrings(source: String, allowMessageInterpolation: Boolean = false): String =
    LeanFixturesSourceScanner(
        source = source,
        preserveStrings = false,
        allowMessageInterpolation = allowMessageInterpolation,
    ).strip()

internal fun stripLeanCommentsPreservingStrings(source: String): String = LeanFixturesSourceScanner(
    source = source,
    preserveStrings = true,
    allowMessageInterpolation = false,
).strip()

private class LeanFixturesSourceScanner(
    private val source: String,
    private val preserveStrings: Boolean,
    private val allowMessageInterpolation: Boolean,
) {
    private val out = StringBuilder(source.length)

    fun strip(): String {
        var i = 0
        while (i < source.length) {
            val next = stepToken(i, preserveStrings)
            if (next > i) {
                i = next
            } else {
                out.append(source[i])
                i++
            }
        }
        return out.toString()
    }

    private fun isTokenStart(index: Int): Boolean {
        if (index == 0) return true
        val ch = source[index - 1]
        val isIdRest = ch.isLetterOrDigit() ||
            ch in "_'!?»" ||
            ch in '\u1D62'..'\u1D6A' ||
            ch in '\u2070'..'\u209F' ||
            ch.category == CharCategory.OTHER_NUMBER ||
            ch.category == CharCategory.MODIFIER_LETTER ||
            ch.category == CharCategory.NON_SPACING_MARK
        return !isIdRest && ch != '.'
    }

    private fun isInterpStart(i: Int): Boolean {
        val ch = source[i]
        return (ch == 's' || ch == 'f' || ch == 'm') && isTokenStart(i) && source.startsWith("!\"", i + 1)
    }

    private fun stepToken(i: Int, preserve: Boolean): Int = when {
        source.startsWith("--", i) || source.startsWith("/-", i) -> skipComment(i)
        source[i] == '«' -> copyGuillemetIdent(i)
        source[i] == '\'' -> scanCharLiteralOrKeep(i, preserve)
        source[i] == 'r' -> scanRawStringOrKeep(i, preserve)
        isInterpStart(i) -> scanInterpolatedString(i, preserve)
        source[i] == '"' -> scanDoubleQuotedString(i, preserve)
        else -> i
    }

    private fun copyGuillemetIdent(start: Int): Int {
        out.append(source[start])
        var i = start + 1
        var closed = false
        while (i < source.length && source[i] != '\n') {
            val ch = source[i]
            out.append(ch)
            i++
            if (ch == '»') {
                closed = true
                break
            }
        }
        check(closed) { "Unterminated Lean guillemet identifier." }
        return i
    }

    private fun scanCharLiteralOrKeep(start: Int, preserve: Boolean): Int {
        val next = start + 1
        val first = source.getOrNull(next)
        val invalid = !isTokenStart(start) || first == null
        if (invalid || first == '\n' || first == '\'') return start
        val closeIdx = if (first == '\\') {
            when (source.getOrNull(next + 1)) {
                null, '\n' -> -1
                'x' -> next + 4
                'u' -> next + 6
                else -> next + 2
            }
        } else {
            next + 1
        }
        val end = if (closeIdx > next && source.getOrNull(closeIdx) == '\'') closeIdx + 1 else start
        if (end > start) {
            if (preserve) out.append(source, start, end) else repeat(end - start) { out.append(' ') }
        }
        return end
    }

    private fun scanInterpolatedString(start: Int, preserve: Boolean): Int {
        if (preserve || (source[start] == 'm' && !allowMessageInterpolation)) {
            out.append(source, start, start + 3)
        } else {
            out.append("   ")
        }
        var i = start + 3
        var closed = false
        while (i < source.length) {
            val ch = source[i]
            if (ch == '\\' && i + 1 < source.length) {
                if (preserve) {
                    out.append(source, i, i + 2)
                } else {
                    out.append(' ').append(if (source[i + 1] == '\n') '\n' else ' ')
                }
                i += 2
            } else if (ch == '{') {
                i = scanInterpolatedExpr(i, preserve)
            } else {
                out.append(if (preserve || ch == '\n') ch else ' ')
                i++
                if (ch == '"') {
                    closed = true
                    break
                }
            }
        }
        check(closed) { "Unterminated Lean interpolated string literal." }
        return i
    }

    private fun scanInterpolatedExpr(openBrace: Int, preserve: Boolean): Int {
        out.append(if (preserve) '{' else ' ')
        var i = openBrace + 1
        var depth = 1
        while (i < source.length && depth > 0) {
            val next = stepToken(i, preserve = preserve)
            i = when {
                next > i -> next

                source[i] == '{' -> {
                    depth++
                    out.append('{')
                    i + 1
                }

                source[i] == '}' -> {
                    depth--
                    out.append(if (depth == 0 && !preserve) ' ' else '}')
                    i + 1
                }

                else -> {
                    out.append(source[i])
                    i + 1
                }
            }
        }
        check(depth == 0) { "Unterminated Lean string interpolation hole." }
        return i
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

    private fun scanDoubleQuotedString(start: Int, preserve: Boolean): Int {
        out.append(if (preserve) '"' else ' ')
        var i = start + 1
        var closed = false
        while (i < source.length) {
            val ch = source[i]
            if (ch == '\\' && i + 1 < source.length) {
                if (preserve) {
                    out.append(ch).append(source[i + 1])
                } else {
                    out.append(' ').append(if (source[i + 1] == '\n') '\n' else ' ')
                }
                i += 2
            } else {
                out.append(
                    if (preserve) {
                        ch
                    } else if (ch == '\n') {
                        '\n'
                    } else {
                        ' '
                    },
                )
                i++
                if (ch == '"') {
                    closed = true
                    break
                }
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
        if (!isTokenStart(start) || source.getOrNull(i) != '"') return start
        val openLen = hashes + 2
        if (preserve) out.append(source, start, start + openLen) else repeat(openLen) { out.append(' ') }
        i++
        val closing = "\"" + "#".repeat(hashes)
        var closed = false
        while (i < source.length) {
            if (source.startsWith(closing, i)) {
                if (preserve) out.append(closing) else repeat(closing.length) { out.append(' ') }
                i += closing.length
                closed = true
                break
            }
            out.append(if (preserve || source[i] == '\n') source[i] else ' ')
            i++
        }
        check(closed) { "Unterminated Lean raw string literal." }
        return i
    }
}

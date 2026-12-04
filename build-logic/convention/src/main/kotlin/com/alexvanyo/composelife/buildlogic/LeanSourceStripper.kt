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

package com.alexvanyo.composelife.buildlogic

internal fun stripLeanCommentsAndStringsImpl(source: String, allowMessageInterpolation: Boolean = false): String =
    LeanBuildLogicSourceScanner(
        source = source,
        allowMessageInterpolation = allowMessageInterpolation,
    ).strip()

private class LeanBuildLogicSourceScanner(private val source: String, private val allowMessageInterpolation: Boolean) {
    private val out = StringBuilder(source.length)

    fun strip(): String {
        var i = 0
        while (i < source.length) {
            val next = stepToken(i)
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

    private fun stepToken(i: Int): Int = when {
        source.startsWith("--", i) || source.startsWith("/-", i) -> skipComment(i)
        source[i] == '«' -> copyGuillemetIdent(i)
        source[i] == '\'' -> skipCharLiteralOrKeep(i)
        source[i] == 'r' -> skipRawStringOrKeep(i)
        isInterpStart(i) -> skipInterpolatedString(i)
        source[i] == '"' -> skipDoubleQuotedString(i)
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

    private fun skipCharLiteralOrKeep(start: Int): Int {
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
            repeat(end - start) { out.append(' ') }
        }
        return end
    }

    private fun skipInterpolatedString(start: Int): Int {
        out.append(if (source[start] == 'm' && !allowMessageInterpolation) "m!\"" else "   ")
        var i = start + 3
        var closed = false
        while (i < source.length) {
            val ch = source[i]
            if (ch == '\\' && i + 1 < source.length) {
                out.append(' ').append(if (source[i + 1] == '\n') '\n' else ' ')
                i += 2
            } else if (ch == '{') {
                i = skipInterpolatedHole(i)
            } else {
                out.append(if (ch == '\n') '\n' else ' ')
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

    private fun skipInterpolatedHole(openBraceIdx: Int): Int {
        out.append(' ')
        var i = openBraceIdx + 1
        var depth = 1
        while (i < source.length && depth > 0) {
            val next = stepToken(i)
            i = when {
                next > i -> next

                source[i] == '{' -> {
                    depth++
                    out.append('{')
                    i + 1
                }

                source[i] == '}' -> {
                    depth--
                    out.append(if (depth == 0) ' ' else '}')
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

    private fun skipDoubleQuotedString(start: Int): Int {
        out.append(' ')
        var i = start + 1
        var closed = false
        while (i < source.length) {
            val ch = source[i]
            if (ch == '\\' && i + 1 < source.length) {
                out.append(' ').append(if (source[i + 1] == '\n') '\n' else ' ')
                i += 2
            } else {
                out.append(if (ch == '\n' && ch != '"') '\n' else ' ')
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

    private fun skipRawStringOrKeep(start: Int): Int {
        var i = start + 1
        var hashes = 0
        while (i < source.length && source[i] == '#') {
            hashes++
            i++
        }
        if (!isTokenStart(start) || source.getOrNull(i) != '"') return start
        repeat(hashes + 2) { out.append(' ') }
        i++
        val closing = "\"" + "#".repeat(hashes)
        var closed = false
        while (i < source.length) {
            if (source.startsWith(closing, i)) {
                repeat(closing.length) { out.append(' ') }
                i += closing.length
                closed = true
                break
            }
            out.append(if (source[i] == '\n') '\n' else ' ')
            i++
        }
        check(closed) { "Unterminated Lean raw string literal." }
        return i
    }
}

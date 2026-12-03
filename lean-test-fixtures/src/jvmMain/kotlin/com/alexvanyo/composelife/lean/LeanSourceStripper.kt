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

internal fun stripLeanCommentsAndStrings(source: String): String =
    stripLeanSource(source = source, preserveStrings = false)

internal fun stripLeanCommentsPreservingStrings(source: String): String =
    stripLeanSource(source = source, preserveStrings = true)

private fun stripLeanSource(source: String, preserveStrings: Boolean): String {
    val out = StringBuilder(source.length)
    var i = 0
    while (i < source.length) {
        val next = stepLeanToken(source, i, out, preserveStrings)
        if (next > i) {
            i = next
        } else {
            out.append(source[i])
            i++
        }
    }
    return out.toString()
}

private fun stepLeanToken(source: String, i: Int, out: StringBuilder, preserveStrings: Boolean): Int = when {
    source.startsWith("--", i) || source.startsWith("/-", i) -> skipComment(source, i, out)

    source[i] == '«' -> copyGuillemetIdent(source, i, out)

    source[i] == '\'' -> {
        val end = findCharLiteralEnd(source, i)
        if (end > i) {
            for (idx in i until end) out.append(if (preserveStrings) source[idx] else ' ')
            end
        } else {
            i
        }
    }

    source[i] == 'r' -> scanRawStringOrKeep(source, i, out, preserve = preserveStrings)

    !preserveStrings && source[i] == '!' && source.getOrNull(i + 1) == '"' -> scanInterpolatedString(source, i, out)

    source[i] == '"' -> scanDoubleQuotedString(source, i, out, preserve = preserveStrings)

    else -> i
}

private fun copyGuillemetIdent(source: String, start: Int, out: StringBuilder): Int {
    out.append(source[start])
    var i = start + 1
    while (i < source.length && source[i] != '\n') {
        val ch = source[i]
        out.append(ch)
        i++
        if (ch == '»') break
    }
    return i
}

private fun findCharLiteralEnd(source: String, start: Int): Int {
    val prev = if (start > 0) source[start - 1] else ' '
    val next = start + 1
    val first = source.getOrNull(next)
    val invalidStart = prev.isLetterOrDigit() || prev in "_'»" || first == null
    if (invalidStart || first == '\n' || first == '\'') return start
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
    return if (closeIdx > next && source.getOrNull(closeIdx) == '\'') closeIdx + 1 else start
}

private fun scanInterpolatedString(source: String, start: Int, out: StringBuilder): Int {
    out.append("  ")
    var i = start + 2
    while (i < source.length) {
        val ch = source[i]
        if (ch == '\\' && i + 1 < source.length) {
            out.append(' ')
            out.append(if (source[i + 1] == '\n') '\n' else ' ')
            i += 2
        } else if (ch == '{') {
            i = scanInterpolatedExpr(source, i, out)
        } else {
            out.append(if (ch == '\n') '\n' else ' ')
            i++
            if (ch == '"') break
        }
    }
    return i
}

private fun scanInterpolatedExpr(source: String, openBrace: Int, out: StringBuilder): Int {
    out.append(' ')
    var i = openBrace + 1
    var depth = 1
    while (i < source.length && depth > 0) {
        val next = stepLeanToken(source, i, out, preserveStrings = false)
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
    return i
}

private fun skipComment(source: String, start: Int, out: StringBuilder): Int {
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
    return i
}

private fun scanDoubleQuotedString(source: String, start: Int, out: StringBuilder, preserve: Boolean): Int {
    out.append(if (preserve) '"' else ' ')
    var i = start + 1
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
            if (ch == '"') break
        }
    }
    return i
}

private fun scanRawStringOrKeep(source: String, start: Int, out: StringBuilder, preserve: Boolean): Int {
    val prev = if (start > 0) source[start - 1] else ' '
    var i = start + 1
    var hashes = 0
    while (i < source.length && source[i] == '#') {
        hashes++
        i++
    }
    if (prev.isLetterOrDigit() || prev == '_' || source.getOrNull(i) != '"') return start
    val openLen = hashes + 2
    if (preserve) out.append(source, start, start + openLen) else repeat(openLen) { out.append(' ') }
    i++
    val closing = "\"" + "#".repeat(hashes)
    while (i < source.length) {
        if (source.startsWith(closing, i)) {
            if (preserve) out.append(closing) else repeat(closing.length) { out.append(' ') }
            i += closing.length
            break
        }
        out.append(if (preserve || source[i] == '\n') source[i] else ' ')
        i++
    }
    return i
}

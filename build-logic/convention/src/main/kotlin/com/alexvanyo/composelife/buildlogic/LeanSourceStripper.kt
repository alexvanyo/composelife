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

internal fun stripLeanCommentsAndStringsImpl(source: String): String {
    val out = StringBuilder(source.length)
    var i = 0
    while (i < source.length) {
        val next = stepStrippedToken(source, i, out)
        if (next > i) {
            i = next
        } else {
            out.append(source[i])
            i++
        }
    }
    return out.toString()
}

private fun stepStrippedToken(source: String, i: Int, out: StringBuilder): Int = when {
    source.startsWith("--", i) -> skipLineComment(source, i, out)

    source.startsWith("/-", i) -> skipBlockComment(source, i, out)

    source[i] == '«' -> copyGuillemetIdent(source, i, out)

    source[i] == '\'' -> {
        val end = findCharLiteralEnd(source, i)
        if (end > i) {
            repeat(end - i) { out.append(' ') }
            end
        } else {
            i
        }
    }

    isRawStringStart(source, i) -> skipRawString(source, i, out)

    source[i] == '!' && i + 1 < source.length && source[i + 1] == '"' ->
        skipInterpolatedString(source, i, out)

    source[i] == '"' -> skipDoubleQuotedString(source, i, out)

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

private fun skipInterpolatedString(source: String, start: Int, out: StringBuilder): Int {
    out.append("  ")
    var i = start + 2
    while (i < source.length) {
        val ch = source[i]
        if (ch == '\\' && i + 1 < source.length) {
            out.append(' ')
            out.append(if (source[i + 1] == '\n') '\n' else ' ')
            i += 2
        } else if (ch == '{') {
            i = skipInterpolatedHole(source, i, out)
        } else {
            out.append(if (ch == '\n') '\n' else ' ')
            i++
            if (ch == '"') break
        }
    }
    return i
}

private fun skipInterpolatedHole(source: String, openBraceIdx: Int, out: StringBuilder): Int {
    out.append(' ')
    var i = openBraceIdx + 1
    var depth = 1
    while (i < source.length && depth > 0) {
        val next = stepStrippedToken(source, i, out)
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

private fun skipLineComment(source: String, start: Int, out: StringBuilder): Int {
    var i = start
    while (i < source.length && source[i] != '\n') {
        out.append(' ')
        i++
    }
    return i
}

private fun skipBlockComment(source: String, start: Int, out: StringBuilder): Int {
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

private fun skipDoubleQuotedString(source: String, start: Int, out: StringBuilder): Int {
    out.append(' ')
    var i = start + 1
    while (i < source.length) {
        val ch = source[i]
        if (ch == '\\' && i + 1 < source.length) {
            out.append(' ')
            out.append(if (source[i + 1] == '\n') '\n' else ' ')
            i += 2
        } else {
            out.append(if (ch == '\n' && ch != '"') '\n' else ' ')
            i++
            if (ch == '"') {
                break
            }
        }
    }
    return i
}

private fun isRawStringStart(source: String, start: Int): Boolean {
    val prevIsIdent = start > 0 && (source[start - 1].isLetterOrDigit() || source[start - 1] == '_')
    if (source[start] != 'r' || prevIsIdent) return false
    var i = start + 1
    while (i < source.length && source[i] == '#') {
        i++
    }
    return i < source.length && source[i] == '"'
}

private fun skipRawString(source: String, start: Int, out: StringBuilder): Int {
    var i = start + 1
    var hashes = 0
    while (i < source.length && source[i] == '#') {
        hashes++
        i++
    }
    // Consume opening `r#*"`
    repeat(hashes + 2) { out.append(' ') }
    i++
    val closing = "\"" + "#".repeat(hashes)
    while (i < source.length) {
        if (source.startsWith(closing, i)) {
            repeat(closing.length) { out.append(' ') }
            return i + closing.length
        }
        out.append(if (source[i] == '\n') '\n' else ' ')
        i++
    }
    return i
}

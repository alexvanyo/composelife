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

internal fun stripLeanCommentsAndStrings(source: String): String {
    val out = StringBuilder(source.length)
    var i = 0
    while (i < source.length) {
        i = when {
            source.startsWith("--", i) -> skipLineComment(source, i, out)

            source.startsWith("/-", i) -> skipBlockComment(source, i, out)

            source.startsWith("'\\\"'", i) || source.startsWith("'\"'", i) -> {
                val len = if (source[i + 1] == '\\') 4 else 3
                repeat(len) { out.append(' ') }
                i + len
            }

            isRawStringStart(source, i) -> scanRawString(source, i, out, preserve = false)

            isInterpolatedStringStart(source, i) -> scanInterpolatedString(source, i, out)

            source[i] == '"' -> skipDoubleQuotedString(source, i, out)

            else -> {
                out.append(source[i])
                i + 1
            }
        }
    }
    return out.toString()
}

internal fun stripLeanCommentsPreservingStrings(source: String): String {
    val out = StringBuilder(source.length)
    var i = 0
    while (i < source.length) {
        i = when {
            source.startsWith("--", i) -> skipLineComment(source, i, out)

            source.startsWith("/-", i) -> skipBlockComment(source, i, out)

            isRawStringStart(source, i) -> scanRawString(source, i, out, preserve = true)

            source[i] == '"' -> copyQuotedString(source, i, out)

            else -> {
                out.append(source[i])
                i + 1
            }
        }
    }
    return out.toString()
}

private fun isInterpolatedStringStart(source: String, start: Int): Boolean =
    source[start] == '!' && start + 1 < source.length && source[start + 1] == '"'

private fun scanInterpolatedString(source: String, start: Int, out: StringBuilder): Int {
    out.append("  ")
    var i = start + 2
    while (i < source.length) {
        val ch = source[i]
        i = when {
            ch == '\\' && i + 1 < source.length -> {
                out.append(' ')
                out.append(if (source[i + 1] == '\n') '\n' else ' ')
                i + 2
            }

            ch == '{' -> scanInterpolatedExpr(source, i, out)

            ch == '"' -> {
                out.append(' ')
                return i + 1
            }

            else -> {
                out.append(if (ch == '\n') '\n' else ' ')
                i + 1
            }
        }
    }
    return i
}

private fun scanInterpolatedExpr(source: String, openBrace: Int, out: StringBuilder): Int {
    out.append(' ')
    var i = openBrace + 1
    var depth = 1
    while (i < source.length && depth > 0) {
        i = when {
            source.startsWith("--", i) -> skipLineComment(source, i, out)

            source.startsWith("/-", i) -> skipBlockComment(source, i, out)

            isInterpolatedStringStart(source, i) -> scanInterpolatedString(source, i, out)

            source[i] == '"' -> skipDoubleQuotedString(source, i, out)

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
            if (ch == '"') break
        }
    }
    return i
}

private fun isRawStringStart(source: String, start: Int): Boolean {
    val precededByIdent = start > 0 && (source[start - 1].isLetterOrDigit() || source[start - 1] == '_')
    if (source[start] != 'r' || precededByIdent) return false
    var i = start + 1
    while (i < source.length && source[i] == '#') {
        i++
    }
    return i < source.length && source[i] == '"'
}

private fun scanRawString(source: String, start: Int, out: StringBuilder, preserve: Boolean): Int {
    var i = start + 1
    var hashes = 0
    while (i < source.length && source[i] == '#') {
        hashes++
        i++
    }
    val openingEnd = i + 1
    if (preserve) out.append(source, start, openingEnd) else repeat(hashes + 2) { out.append(' ') }
    i = openingEnd
    val closing = "\"" + "#".repeat(hashes)
    while (i < source.length) {
        if (source.startsWith(closing, i)) {
            if (preserve) out.append(closing) else repeat(closing.length) { out.append(' ') }
            return i + closing.length
        }
        out.append(if (preserve || source[i] == '\n') source[i] else ' ')
        i++
    }
    return i
}

private fun copyQuotedString(source: String, start: Int, out: StringBuilder): Int {
    out.append('"')
    var i = start + 1
    while (i < source.length) {
        val ch = source[i]
        out.append(ch)
        if (ch == '\\' && i + 1 < source.length) {
            out.append(source[i + 1])
            i += 2
        } else {
            i++
            if (ch == '"') break
        }
    }
    return i
}

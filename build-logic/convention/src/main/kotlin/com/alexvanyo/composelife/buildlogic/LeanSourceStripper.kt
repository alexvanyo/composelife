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

/**
 * Returns all security-scanning views of a Lean source file:
 * 1. Plain-string view (comments and `"..."` strings stripped, immune to `x!"{"` quote-desync).
 * 2. Built-in interpolation view (`{ ... }` holes parsed only after Lean's built-in interpolation
 *    prefixes `s!`, `f!`, `m!`, `println!`, `dbg_trace`, so nested plain strings like `"{"` or
 *    `x!"{"` inside a hole cannot desync quotes).
 * 3. General `!`-prefix interpolation view (`{ ... }` holes parsed after any `!`-terminated
 *    identifier or `dbg_trace` to catch library-defined interpolation macros).
 */
internal fun stripLeanCommentsAndStringsViews(source: String): List<String> {
    val plain = LeanBuildLogicSourceScanner(source, InterpolationMode.NONE).strip()
    val builtinInterp = LeanBuildLogicSourceScanner(source, InterpolationMode.BUILTIN_ONLY).strip()
    val anyBangInterp = LeanBuildLogicSourceScanner(source, InterpolationMode.ANY_BANG_PREFIX).strip()
    return listOf(plain, builtinInterp, anyBangInterp).distinct()
}

private enum class InterpolationMode {
    NONE,
    BUILTIN_ONLY,
    ANY_BANG_PREFIX,
}

private val builtinInterpPrefixes = setOf("s!", "f!", "m!", "println!")

private fun isLeanIdentChar(ch: Char): Boolean = ch.isLetterOrDigit() ||
    ch in "_'!?»" ||
    ch in '\u1D62'..'\u1D6A' ||
    ch in '\u2070'..'\u209F' ||
    ch.category == CharCategory.OTHER_NUMBER ||
    ch.category == CharCategory.MODIFIER_LETTER ||
    ch.category == CharCategory.NON_SPACING_MARK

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

private class LeanBuildLogicSourceScanner(
    private val source: String,
    private val interpolationMode: InterpolationMode,
) {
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
        return !isLeanIdentChar(ch) && ch != '.'
    }

    private fun hasInterpolationPrefix(): Boolean {
        var j = out.length - 1
        while (j >= 0 && out[j].isWhitespace()) j--
        return if (interpolationMode == InterpolationMode.NONE || j < 0) {
            false
        } else if (out[j] == '!') {
            var k = j - 1
            while (k >= 0 && isLeanIdentChar(out[k])) k--
            val ident = out.substring(k + 1, j + 1)
            when (interpolationMode) {
                InterpolationMode.NONE -> false
                InterpolationMode.BUILTIN_ONLY -> ident in builtinInterpPrefixes
                InterpolationMode.ANY_BANG_PREFIX -> ident.length >= 2
            }
        } else {
            var k = j
            while (k >= 0 && isLeanIdentChar(out[k])) k--
            out.substring(k + 1, j + 1) == "dbg_trace"
        }
    }

    private fun stepToken(i: Int): Int = when {
        source.startsWith("--", i) || source.startsWith("/-", i) -> skipComment(i)
        source[i] == '«' -> copyGuillemetIdent(i)
        source[i] == '\'' -> skipCharLiteralOrKeep(i)
        source[i] == 'r' -> skipRawStringOrKeep(i)
        source[i] == '"' -> skipDoubleQuotedString(i)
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
        val parseHoles = hasInterpolationPrefix()
        out.append(' ')
        var i = start + 1
        var closed = false
        while (i < source.length && !closed) {
            val ch = source[i]
            if (ch == '\\' && i + 1 < source.length) {
                out.append(' ').append(if (source[i + 1] == '\n') '\n' else ' ')
                i += 2
            } else if (parseHoles && ch == '{') {
                val savedLen = out.length
                val holeEnd = trySkipInterpolatedHole(i)
                if (holeEnd != null) {
                    i = holeEnd
                } else {
                    out.setLength(savedLen)
                    i = copyStringRemainderFailSafe(i)
                    closed = true
                }
            } else {
                out.append(if (ch == '\n') '\n' else ' ')
                i++
                if (ch == '"') closed = true
            }
        }
        check(closed) { "Unterminated Lean string literal." }
        return i
    }

    private fun trySkipInterpolatedHole(openBraceIdx: Int): Int? {
        out.append(' ')
        var i = openBraceIdx + 1
        var depth = 1
        while (i < source.length && depth > 0) {
            val next = try {
                stepToken(i)
            } catch (_: IllegalStateException) {
                return null
            }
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
        while (i < source.length && !closed) {
            if (source.startsWith(closing, i)) {
                repeat(closing.length) { out.append(' ') }
                i += closing.length
                closed = true
            } else {
                out.append(if (source[i] == '\n') '\n' else ' ')
                i++
            }
        }
        check(closed) { "Unterminated Lean raw string literal." }
        return i
    }
}

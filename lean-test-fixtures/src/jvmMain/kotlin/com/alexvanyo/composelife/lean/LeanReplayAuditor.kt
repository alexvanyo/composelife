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

import java.nio.channels.FileChannel
import java.nio.file.Files
import java.nio.file.Path
import java.nio.file.StandardCopyOption
import java.nio.file.StandardOpenOption
import java.security.MessageDigest
import java.util.HexFormat
import java.util.concurrent.ConcurrentHashMap
import kotlin.io.path.exists
import kotlin.io.path.isExecutable
import kotlin.io.path.isRegularFile
import kotlin.io.path.readBytes

/**
 * Builds and caches the standalone native `Lean.Replay` kernel auditor (`script/lean-replay-audit.lean` +
 * `jvm-lean/Jvm/Audit.lean`) per active Lean toolchain, and runs it in a fresh process against compiled `.olean`
 * outputs with `loadExts := false` and `trustLevel := 0`.
 */
internal data class LeanReplayAuditorBinary(val binary: Path, val sysroot: String)

internal object LeanReplayAuditor {
    private val binaryCache = ConcurrentHashMap<Path, LeanReplayAuditorBinary>()

    fun ensureBinary(repoRoot: Path, leanDir: Path): LeanReplayAuditorBinary =
        binaryCache.computeIfAbsent(leanDir.toAbsolutePath().normalize()) {
            val auditLeanFile = repoRoot.resolve("jvm-lean/Jvm/Audit.lean")
            val replayScriptFile = repoRoot.resolve("script/lean-replay-audit.lean")
            val cacheRootDir = repoRoot.resolve("build/lean-replay-audit")
            val sysroot = captureLeanOutput(leanDir, listOf("--print-prefix"))
            val version = captureLeanOutput(leanDir, listOf("--version"))
            val cacheKey = computeCacheKey(sysroot, version, auditLeanFile, replayScriptFile)
            val targetDir = cacheRootDir.resolve(cacheKey)
            val targetBinary = targetDir.resolve("lean-replay-audit")
            if (!isExecutable(targetBinary)) {
                synchronized(this) {
                    if (!isExecutable(targetBinary)) {
                        Files.createDirectories(cacheRootDir)
                        val lockFile = cacheRootDir.resolve("$cacheKey.lock")
                        FileChannel.open(
                            lockFile,
                            StandardOpenOption.CREATE,
                            StandardOpenOption.WRITE,
                        ).use { channel ->
                            channel.lock().use {
                                if (!isExecutable(targetBinary)) {
                                    buildBinary(
                                        sysroot = Path.of(sysroot),
                                        auditLeanFile = auditLeanFile,
                                        replayScriptFile = replayScriptFile,
                                        targetDir = targetDir,
                                        targetBinary = targetBinary,
                                    )
                                }
                            }
                        }
                    }
                }
            }
            LeanReplayAuditorBinary(targetBinary, sysroot)
        }

    private fun isExecutable(path: Path): Boolean = path.isRegularFile() && path.isExecutable()

    fun runAudit(
        workingDir: Path,
        env: Map<String, String>,
        auditor: LeanReplayAuditorBinary,
        args: List<String>,
    ): String {
        val processEnv = env + mapOf(
            "ELAN_NO_OVERRIDE_NOTICE" to "1",
            "LEAN_SYSROOT" to auditor.sysroot,
        )
        return runProcess(
            workingDir = workingDir,
            env = processEnv,
            command = listOf(auditor.binary.toString()) + args,
        )
    }

    private fun captureLeanOutput(leanDir: Path, leanArgs: List<String>): String = runProcess(
        workingDir = leanDir,
        env = mapOf("ELAN_NO_OVERRIDE_NOTICE" to "1"),
        command = listOf("lake", "env", "lean") + leanArgs,
    ).trim()

    private fun computeCacheKey(
        sysroot: String,
        version: String,
        auditLeanFile: Path,
        replayScriptFile: Path,
    ): String {
        val digest = MessageDigest.getInstance("SHA-256")
        listOf(sysroot, version).forEach { value ->
            digest.update(value.toByteArray())
            digest.update(0)
        }
        listOf(auditLeanFile, replayScriptFile).forEach { path ->
            digest.update(path.fileName.toString().toByteArray())
            digest.update(0)
            digest.update(path.readBytes())
            digest.update(0)
        }
        return HexFormat.of().formatHex(digest.digest()).substring(0, 16)
    }

    private data class LeanCompileSpec(
        val workDir: Path,
        val sysroot: Path,
        val leanPath: String,
        val rootDir: Path,
        val sourceFile: Path,
        val cOutFile: Path,
        val oleanOutFile: Path? = null,
    )

    private fun buildBinary(
        sysroot: Path,
        auditLeanFile: Path,
        replayScriptFile: Path,
        targetDir: Path,
        targetBinary: Path,
    ) {
        Files.createDirectories(targetDir)
        val tmpDir = Files.createTempDirectory(targetDir, "build-")
        try {
            val libDir = tmpDir.resolve("lib")
            val auditOlean = libDir.resolve("Jvm/Audit.olean")
            Files.createDirectories(auditOlean.parent)
            val auditC = tmpDir.resolve("audit.c")
            val mainC = tmpDir.resolve("main.c")
            val builtBinary = tmpDir.resolve("lean-replay-audit")

            compileLeanToC(
                LeanCompileSpec(
                    workDir = tmpDir,
                    sysroot = sysroot,
                    leanPath = "",
                    rootDir = auditLeanFile.parent.parent,
                    sourceFile = auditLeanFile,
                    cOutFile = auditC,
                    oleanOutFile = auditOlean,
                ),
            )
            compileLeanToC(
                LeanCompileSpec(
                    workDir = tmpDir,
                    sysroot = sysroot,
                    leanPath = libDir.toString(),
                    rootDir = replayScriptFile.parent,
                    sourceFile = replayScriptFile,
                    cOutFile = mainC,
                ),
            )
            linkBinary(tmpDir, sysroot, listOf(auditC, mainC), builtBinary)
            check(builtBinary.exists()) { "Expected compiled replay auditor at $builtBinary" }
            Files.move(
                builtBinary,
                targetBinary,
                StandardCopyOption.ATOMIC_MOVE,
                StandardCopyOption.REPLACE_EXISTING,
            )
        } finally {
            tmpDir.toFile().deleteRecursively()
        }
    }

    private fun compileLeanToC(spec: LeanCompileSpec) {
        val leanBin = spec.sysroot.resolve("bin/lean").toString()
        val cmd = buildList {
            add(leanBin)
            add("-DwarningAsError=true")
            add("-j")
            add("2")
            add("-M")
            add("4096")
            add("--root=${spec.rootDir}")
            if (spec.oleanOutFile != null) {
                add("-o")
                add(spec.oleanOutFile.toString())
            }
            add("-c")
            add(spec.cOutFile.toString())
            add(spec.sourceFile.toString())
        }
        runProcess(
            workingDir = spec.workDir,
            env = mapOf(
                "LEAN_PATH" to spec.leanPath,
                "LEAN_SYSROOT" to spec.sysroot.toString(),
            ),
            command = cmd,
        )
    }

    private fun linkBinary(workDir: Path, sysroot: Path, cFiles: List<Path>, outBinary: Path) {
        val leancBin = sysroot.resolve("bin/leanc").toString()
        val leanLibDir = sysroot.resolve("lib/lean").toString()
        runProcess(
            workingDir = workDir,
            env = mapOf("LEAN_SYSROOT" to sysroot.toString()),
            command = listOf(leancBin, "-O2", "-rdynamic") +
                cFiles.map { it.toString() } +
                listOf("-L$leanLibDir", "-Wl,-rpath,$leanLibDir", "-lleanshared", "-o", outBinary.toString()),
        )
    }
}

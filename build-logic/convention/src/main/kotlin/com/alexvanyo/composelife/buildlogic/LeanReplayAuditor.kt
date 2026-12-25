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

import org.gradle.process.ExecOperations
import java.io.ByteArrayOutputStream
import java.io.File
import java.nio.channels.FileChannel
import java.nio.file.Files
import java.nio.file.StandardCopyOption
import java.nio.file.StandardOpenOption
import java.security.MessageDigest
import java.util.HexFormat

internal data class LeanReplayAuditorHandle(val binary: File, val sysroot: String)

internal object LeanReplayAuditor {
    fun ensureBinary(
        execOperations: ExecOperations,
        workingDir: File,
        auditLeanFile: File,
        replayScriptFile: File,
        cacheRootDir: File,
    ): LeanReplayAuditorHandle {
        val sysroot = captureLakeLeanOutput(execOperations, workingDir, listOf("--print-prefix"))
        val version = captureLakeLeanOutput(execOperations, workingDir, listOf("--version"))
        val cacheKey = computeCacheKey(sysroot, version, auditLeanFile, replayScriptFile)
        val targetDir = File(cacheRootDir, cacheKey)
        val targetBinary = File(targetDir, "lean-replay-audit")
        if (!isExecutable(targetBinary)) {
            synchronized(this) {
                if (!isExecutable(targetBinary)) {
                    cacheRootDir.mkdirs()
                    val lockFile = File(cacheRootDir, "$cacheKey.lock")
                    FileChannel.open(
                        lockFile.toPath(),
                        StandardOpenOption.CREATE,
                        StandardOpenOption.WRITE,
                    ).use { channel ->
                        channel.lock().use {
                            if (!isExecutable(targetBinary)) {
                                buildBinary(
                                    execOperations = execOperations,
                                    sysroot = sysroot,
                                    auditLeanFile = auditLeanFile,
                                    replayScriptFile = replayScriptFile,
                                    targetBinary = targetBinary,
                                )
                            }
                        }
                    }
                }
            }
        }
        return LeanReplayAuditorHandle(binary = targetBinary, sysroot = sysroot)
    }

    private fun isExecutable(file: File): Boolean = file.isFile && file.canExecute()

    fun runAudit(
        execOperations: ExecOperations,
        workingDir: File,
        auditor: LeanReplayAuditorHandle,
        args: List<String>,
    ) {
        execOperations.exec {
            this.workingDir = workingDir
            environment("ELAN_NO_OVERRIDE_NOTICE", "1")
            environment("LEAN_SYSROOT", auditor.sysroot)
            commandLine(listOf("lake", "env", auditor.binary.absolutePath) + args)
        }
    }

    private fun captureLakeLeanOutput(
        execOperations: ExecOperations,
        workingDir: File,
        leanArgs: List<String>,
    ): String {
        val stdout = ByteArrayOutputStream()
        execOperations.exec {
            this.workingDir = workingDir
            environment("ELAN_NO_OVERRIDE_NOTICE", "1")
            commandLine(listOf("lake", "env", "lean") + leanArgs)
            standardOutput = stdout
        }
        return stdout.toString(Charsets.UTF_8).trim()
    }

    private fun computeCacheKey(
        sysroot: String,
        version: String,
        auditLeanFile: File,
        replayScriptFile: File,
    ): String {
        val digest = MessageDigest.getInstance("SHA-256")
        listOf(sysroot, version).forEach { value ->
            digest.update(value.toByteArray())
            digest.update(0)
        }
        listOf(auditLeanFile, replayScriptFile).forEach { file ->
            digest.update(file.name.toByteArray())
            digest.update(0)
            digest.update(file.readBytes())
            digest.update(0)
        }
        return HexFormat.of().formatHex(digest.digest()).substring(0, 16)
    }

    private data class LeanCompileSpec(
        val sysroot: String,
        val leanPath: String,
        val rootDir: File,
        val sourceFile: File,
        val cOutFile: File,
        val oleanOutFile: File? = null,
    )

    private fun buildBinary(
        execOperations: ExecOperations,
        sysroot: String,
        auditLeanFile: File,
        replayScriptFile: File,
        targetBinary: File,
    ) {
        targetBinary.parentFile.mkdirs()
        val tmpDir = Files.createTempDirectory(targetBinary.parentFile.toPath(), "build-").toFile()
        try {
            val libDir = File(tmpDir, "lib")
            val auditOlean = File(libDir, "Jvm/Audit.olean").apply { parentFile.mkdirs() }
            val auditC = File(tmpDir, "audit.c")
            val mainC = File(tmpDir, "main.c")
            val builtBinary = File(tmpDir, "lean-replay-audit")

            compileLeanToC(
                execOperations = execOperations,
                spec = LeanCompileSpec(
                    sysroot = sysroot,
                    leanPath = "",
                    rootDir = auditLeanFile.parentFile.parentFile,
                    sourceFile = auditLeanFile,
                    cOutFile = auditC,
                    oleanOutFile = auditOlean,
                ),
            )
            compileLeanToC(
                execOperations = execOperations,
                spec = LeanCompileSpec(
                    sysroot = sysroot,
                    leanPath = libDir.absolutePath,
                    rootDir = replayScriptFile.parentFile,
                    sourceFile = replayScriptFile,
                    cOutFile = mainC,
                ),
            )
            linkBinary(execOperations, sysroot, listOf(auditC, mainC), builtBinary)
            check(builtBinary.isFile) { "Expected compiled replay auditor at ${builtBinary.absolutePath}" }
            Files.move(
                builtBinary.toPath(),
                targetBinary.toPath(),
                StandardCopyOption.ATOMIC_MOVE,
                StandardCopyOption.REPLACE_EXISTING,
            )
        } finally {
            tmpDir.deleteRecursively()
        }
    }

    private fun compileLeanToC(execOperations: ExecOperations, spec: LeanCompileSpec) {
        val leanBin = File(spec.sysroot, "bin/lean").absolutePath
        val cmd = buildList {
            add(leanBin)
            add("-DwarningAsError=true")
            add("-j")
            add("2")
            add("-M")
            add("4096")
            add("--root=${spec.rootDir.absolutePath}")
            if (spec.oleanOutFile != null) {
                add("-o")
                add(spec.oleanOutFile.absolutePath)
            }
            add("-c")
            add(spec.cOutFile.absolutePath)
            add(spec.sourceFile.absolutePath)
        }
        execOperations.exec {
            environment("LEAN_PATH", spec.leanPath)
            environment("LEAN_SYSROOT", spec.sysroot)
            commandLine(cmd)
        }
    }

    private fun linkBinary(execOperations: ExecOperations, sysroot: String, cFiles: List<File>, outBinary: File) {
        val leancBin = File(sysroot, "bin/leanc").absolutePath
        val leanLibDir = File(sysroot, "lib/lean").absolutePath
        val cFilePaths = cFiles.map { file -> file.absolutePath }
        execOperations.exec {
            environment("LEAN_SYSROOT", sysroot)
            commandLine(
                listOf(leancBin, "-O2", "-rdynamic") +
                    cFilePaths +
                    listOf("-L$leanLibDir", "-Wl,-rpath,$leanLibDir", "-lleanshared", "-o", outBinary.absolutePath),
            )
        }
    }
}

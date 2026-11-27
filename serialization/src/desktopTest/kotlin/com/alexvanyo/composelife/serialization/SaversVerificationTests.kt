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

package com.alexvanyo.composelife.serialization

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `SealedEnumSaverKt`, `KSerializerSaverKt`, and `UuidSaverKt` in
 * `:serialization` by lifting the live compiled `.class` bytecode into Lean 4 and proving round-trip theorems.
 */
class SaversVerificationTests {
    @Test
    fun savers_bytecode_roundtrip() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_savers_roundtrip",
            leanBody = """
                |theorem real_savers_roundtrip
                |    (seId serId cfgId : Nat) (descName uuidStr : String) (x : SerPayload)
                |    (hp : SerHeap) (jh : Jvm.JvmHeap SerExt)
                |    (hSeInv : hp.sealedGet seId (hp.sealedOrdinal seId x) = x)
                |    (hSerInv : hp.decodeSavedState serId (hp.encodeSavedState serId x cfgId) cfgId = x) :
                |    (∃ ord,
                |      Jvm.runJvm serBaseHooks 15
                |        Serialization.RealJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_lambda_0_prog
                |        (initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .ext .saverScope), (2, .ext (.payload x))] hp jh) =
                |        some (.boxedInt ord) ∧
                |      Jvm.runJvm serBaseHooks 15
                |        Serialization.RealJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog
                |        (initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .boxedInt ord)] hp jh) =
                |        some (.ext (.payload x))) ∧
                |    (∃ sid,
                |      Jvm.runJvm serBaseHooks 15
                |        Serialization.RealJvmBytecode.KSerializerSaverKt_saver_lambda_0_prog
                |        (initSerJvmState
                |          [(0, .ext (.surrogateSer serId descName)), (1, .ext (.savedStateConfig cfgId)),
                |           (2, .ext .saverScope), (3, .ext (.payload x))] hp jh) =
                |        some (.ext (.savedState sid)) ∧
                |      Jvm.runJvm serBaseHooks 15
                |        Serialization.RealJvmBytecode.KSerializerSaverKt_saver_lambda_1_prog
                |        (initSerJvmState
                |          [(0, .ext (.surrogateSer serId descName)), (1, .ext (.savedStateConfig cfgId)),
                |           (2, .ext (.savedState sid))] hp jh) =
                |        some (.ext (.payload x))) ∧
                |    Jvm.runJvm serBaseHooks 15
                |      Serialization.RealJvmBytecode.UuidSaverKt_uuidSaver_lambda_0_prog
                |      (initSerJvmState [(0, .ext .saverScope), (1, .ext (.uuid uuidStr))] hp jh) =
                |      some (.str uuidStr) := by
                |  have h1 : Serialization.RealJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_lambda_0_prog =
                |      Serialization.KotlinJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_lambda_0_prog := rfl
                |  have h2 : Serialization.RealJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog =
                |      Serialization.KotlinJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog := rfl
                |  have h3 : Serialization.RealJvmBytecode.KSerializerSaverKt_saver_lambda_0_prog =
                |      Serialization.KotlinJvmBytecode.KSerializerSaverKt_saver_lambda_0_prog := rfl
                |  have h4 : Serialization.RealJvmBytecode.KSerializerSaverKt_saver_lambda_1_prog =
                |      Serialization.KotlinJvmBytecode.KSerializerSaverKt_saver_lambda_1_prog := rfl
                |  have h5 : Serialization.RealJvmBytecode.UuidSaverKt_uuidSaver_lambda_0_prog =
                |      Serialization.KotlinJvmBytecode.UuidSaverKt_uuidSaver_lambda_0_prog := rfl
                |  rw [h1, h2, h3, h4, h5]
                |  exact ⟨sealedEnumSaver_bytecode_roundtrip seId x hp jh hSeInv,
                |    kSerializerSaver_bytecode_roundtrip serId cfgId descName x hp jh hSerInv,
                |    uuidSaver_save_equiv uuidStr hp jh⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "serialization",
            classResourcePath = "com/alexvanyo/composelife/serialization/SealedEnumSaverKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/serialization/KSerializerSaverKt.class",
                "com/alexvanyo/composelife/serialization/UuidSaverKt.class",
            ),
            realBytecodeNamespace = "Serialization.RealJvmBytecode",
            instrType = "Serialization.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "SealedEnumSaverKt_sealedEnumSaver_lambda_0_prog",
                "SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog",
                "KSerializerSaverKt_saver_lambda_0_prog",
                "KSerializerSaverKt_saver_lambda_1_prog",
                "UuidSaverKt_uuidSaver_lambda_0_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "JvmSemantics",
                "KotlinJvmBytecode",
                "models.SaversModel",
                "theorems.SaversModelTheorems",
                "proofs.KotlinJvmEquiv.Savers",
            ),
            defaultOpens = listOf(
                "Serialization.JvmVerification",
                "Serialization.Model",
                "Serialization.KotlinJvmVerification",
            ),
        )
    }
}

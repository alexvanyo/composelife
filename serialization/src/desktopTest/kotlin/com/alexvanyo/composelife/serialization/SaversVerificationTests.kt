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
                |    (hSeNonneg : (hp.sealedOrdinal seId x).toBitVec.slt 0#32 = false)
                |    (hSeLt : (hp.sealedOrdinal seId x).toNat < hp.sealedLen seId)
                |    (hSeInv : hp.sealedGet seId (hp.sealedOrdinal seId x) = x)
                |    (hSerInv : hp.decodeSavedState serId (hp.encodeSavedState serId x cfgId) cfgId = x) :
                |    (∃ ord,
                |      Jvm.runJvm serBaseHooks 15
                |        Serialization.RealJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_lambda_0_prog
                |        (initSerJvmState
                |          [(0, .ext (.sealedEnum seId)), (1, .ext .saverScope),
                |           (2, .ext (.payload x))] hp jh) =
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
                |  exact ⟨sealedEnumSaver_bytecode_roundtrip seId x hp jh hSeNonneg hSeLt hSeInv,
                |    kSerializerSaver_bytecode_roundtrip serId cfgId descName x hp jh hSerInv,
                |    uuidSaver_save_equiv uuidStr hp jh⟩
            """.trimMargin(),
        )
    }

    @Test
    fun savers_all_lifted_progs_and_factories_bytecode_equiv() {
        val seSaveFn = "REF_invokeStatic com/alexvanyo/composelife/serialization/" +
            "SealedEnumSaverKt.sealedEnumSaver\$lambda\$0:" +
            "(Lcom/livefront/sealedenum/SealedEnum;" +
            "Landroidx/compose/runtime/saveable/SaverScope;" +
            "Ljava/lang/Object;)Ljava/lang/Object;"
        val seRestoreFn = "REF_invokeStatic com/alexvanyo/composelife/serialization/" +
            "SealedEnumSaverKt.sealedEnumSaver\$lambda\$1:" +
            "(Lcom/livefront/sealedenum/SealedEnum;" +
            "Ljava/lang/Object;)Ljava/lang/Object;"
        val ksSaveFn = "REF_invokeStatic com/alexvanyo/composelife/serialization/" +
            "KSerializerSaverKt.saver\$lambda\$0:" +
            "(Lkotlinx/serialization/KSerializer;" +
            "Landroidx/savedstate/serialization/SavedStateConfiguration;" +
            "Landroidx/compose/runtime/saveable/SaverScope;" +
            "Ljava/lang/Object;)Landroidx/savedstate/SavedState;"
        val ksRestoreFn = "REF_invokeStatic com/alexvanyo/composelife/serialization/" +
            "KSerializerSaverKt.saver\$lambda\$1:" +
            "(Lkotlinx/serialization/KSerializer;" +
            "Landroidx/savedstate/serialization/SavedStateConfiguration;" +
            "Landroidx/savedstate/SavedState;)Ljava/lang/Object;"
        val uuidSaveFn = "REF_invokeStatic com/alexvanyo/composelife/serialization/" +
            "UuidSaverKt.uuidSaver\$lambda\$0:" +
            "(Landroidx/compose/runtime/saveable/SaverScope;" +
            "Lkotlin/uuid/Uuid;)Ljava/lang/String;"
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_savers_all_progs_equiv",
            leanBody = """
                |theorem real_savers_all_progs_equiv
                |    (seId serId cfgId : Nat) (descName : String) (mask : UInt32) (sv : SerVal)
                |    (hp : SerHeap) (jh : Jvm.JvmHeap SerExt) :
                |    Serialization.RealJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_prog =
                |      Serialization.KotlinJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_prog ∧
                |    Serialization.RealJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_lambda_0_prog =
                |      Serialization.KotlinJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_lambda_0_prog ∧
                |    Serialization.RealJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog =
                |      Serialization.KotlinJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog ∧
                |    Serialization.RealJvmBytecode.KSerializerSaverKt_saver_prog =
                |      Serialization.KotlinJvmBytecode.KSerializerSaverKt_saver_prog ∧
                |    Serialization.RealJvmBytecode.KSerializerSaverKt_saver_default_prog =
                |      Serialization.KotlinJvmBytecode.KSerializerSaverKt_saver_default_prog ∧
                |    Serialization.RealJvmBytecode.KSerializerSaverKt_saver_lambda_0_prog =
                |      Serialization.KotlinJvmBytecode.KSerializerSaverKt_saver_lambda_0_prog ∧
                |    Serialization.RealJvmBytecode.KSerializerSaverKt_saver_lambda_1_prog =
                |      Serialization.KotlinJvmBytecode.KSerializerSaverKt_saver_lambda_1_prog ∧
                |    Serialization.RealJvmBytecode.UuidSaverKt_getUuidSaver_prog =
                |      Serialization.KotlinJvmBytecode.UuidSaverKt_getUuidSaver_prog ∧
                |    Serialization.RealJvmBytecode.UuidSaverKt_uuidSaver_lambda_0_prog =
                |      Serialization.KotlinJvmBytecode.UuidSaverKt_uuidSaver_lambda_0_prog ∧
                |    Serialization.RealJvmBytecode.UuidSaverKt_clinit_prog =
                |      Serialization.KotlinJvmBytecode.UuidSaverKt_clinit_prog ∧
                |    (Jvm.runJvm serBaseHooks 15
                |      Serialization.RealJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_prog
                |      (initSerJvmState [(0, .ext (.sealedEnum seId))] hp jh) =
                |      some (.ext (.saver "$seSaveFn" "$seRestoreFn" [.obj seId] [.obj seId]))) ∧
                |    (Jvm.runJvm serBaseHooks 20
                |      Serialization.RealJvmBytecode.KSerializerSaverKt_saver_prog
                |      (initSerJvmState
                |        [(0, .ext (.surrogateSer serId descName)),
                |         (1, .ext (.savedStateConfig cfgId))] hp jh) =
                |      some (.ext (.saver "$ksSaveFn" "$ksRestoreFn"
                |        [.obj serId, .obj cfgId] [.obj serId, .obj cfgId]))) ∧
                |    (Jvm.runJvm saversHooks 15
                |      Serialization.RealJvmBytecode.KSerializerSaverKt_saver_default_prog
                |      (initSerJvmState
                |        [(0, .ext (.surrogateSer serId descName)),
                |         (1, .ext (.savedStateConfig cfgId)), (2, .i32 mask)] hp {}) =
                |      some (.ext (.saver "$ksSaveFn" "$ksRestoreFn"
                |        [.obj serId, .obj (resolveSavedStateConfig 0 cfgId mask)]
                |        [.obj serId, .obj (resolveSavedStateConfig 0 cfgId mask)]))) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes serBaseHooks 15
                |        Serialization.RealJvmBytecode.UuidSaverKt_clinit_prog
                |        (initSerJvmState [] hp {}) = some (.unit, endSt) ∧
                |      endSt.jvmHeap.getStatic?
                |        "com/alexvanyo/composelife/serialization/UuidSaverKt" "uuidSaver" =
                |        some (.ext (.saver "$uuidSaveFn" "Uuid::parse" [] []))) ∧
                |    (Jvm.runJvm serBaseHooks 5
                |      Serialization.RealJvmBytecode.UuidSaverKt_getUuidSaver_prog
                |      (initSerJvmState [] hp
                |        { statics :=
                |            [("com/alexvanyo/composelife/serialization/UuidSaverKt",
                |              "uuidSaver", sv)] }) =
                |      some sv) := by
                |  have h1 : Serialization.RealJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_prog =
                |      Serialization.KotlinJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_prog := rfl
                |  have h4 : Serialization.RealJvmBytecode.KSerializerSaverKt_saver_prog =
                |      Serialization.KotlinJvmBytecode.KSerializerSaverKt_saver_prog := rfl
                |  have h5 : Serialization.RealJvmBytecode.KSerializerSaverKt_saver_default_prog =
                |      Serialization.KotlinJvmBytecode.KSerializerSaverKt_saver_default_prog := rfl
                |  have h8 : Serialization.RealJvmBytecode.UuidSaverKt_getUuidSaver_prog =
                |      Serialization.KotlinJvmBytecode.UuidSaverKt_getUuidSaver_prog := rfl
                |  have h10 : Serialization.RealJvmBytecode.UuidSaverKt_clinit_prog =
                |      Serialization.KotlinJvmBytecode.UuidSaverKt_clinit_prog := rfl
                |  refine ⟨h1, rfl, rfl, h4, h5, rfl, rfl, h8, rfl, h10, ?_, ?_, ?_, ?_, ?_⟩
                |  · rw [h1]; exact sealedEnumSaver_factory_equiv seId hp jh
                |  · rw [h4]; exact kSerializerSaver_factory_equiv serId cfgId descName hp jh
                |  · rw [h5]; exact kSerializerSaver_default_equiv serId cfgId descName mask hp
                |  · rw [h10]; exact uuidSaver_clinit_equiv hp
                |  · rw [h8]; exact uuidSaver_getUuidSaver_equiv sv hp
            """.trimMargin(),
        )
    }

    @Test
    fun sealedEnumSaver_restore_oob_traps_bytecode() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_sealedEnumSaver_restore_oob_traps",
            leanBody = """
                |theorem real_sealedEnumSaver_restore_oob_traps
                |    (seId : Nat) (ordIn ordOob : UInt32) (hp hpOob : SerHeap) (jh : Jvm.JvmHeap SerExt)
                |    (hnonneg : ordIn.toBitVec.slt 0#32 = false)
                |    (hlt : ordIn.toNat < hp.sealedLen seId)
                |    (hoob : ordOob.toBitVec.slt 0#32 = true ∨ hpOob.sealedLen seId ≤ ordOob.toNat) :
                |    Jvm.runJvm serBaseHooks 15
                |      Serialization.RealJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog
                |      (initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .boxedInt ordIn)] hp jh) =
                |      some (.ext (.payload (hp.sealedGet seId ordIn))) ∧
                |    Jvm.runJvm serBaseHooks 15
                |      Serialization.RealJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog
                |      (initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .boxedInt ordOob)] hpOob jh) =
                |      none := by
                |  have hprog :
                |      Serialization.RealJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog =
                |      Serialization.KotlinJvmBytecode.SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog := rfl
                |  rw [hprog]
                |  exact ⟨sealedEnumSaver_restore_equiv seId ordIn hp jh hnonneg hlt,
                |    sealedEnumSaver_restore_oob_traps seId ordOob hpOob jh hoob⟩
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
                "SealedEnumSaverKt_sealedEnumSaver_prog",
                "SealedEnumSaverKt_sealedEnumSaver_lambda_0_prog",
                "SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog",
                "KSerializerSaverKt_saver_prog",
                "KSerializerSaverKt_saver_default_prog",
                "KSerializerSaverKt_saver_lambda_0_prog",
                "KSerializerSaverKt_saver_lambda_1_prog",
                "UuidSaverKt_getUuidSaver_prog",
                "UuidSaverKt_uuidSaver_lambda_0_prog",
                "UuidSaverKt_clinit_prog",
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

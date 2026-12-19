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

package com.alexvanyo.composelife.parameterizedstring

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `:parameterized-string` by lifting all 10 compiled `.class` files
 * (94 methods, 1,086 JVM instructions) from the live test runtime classpath into Lean 4 and proving
 * bytecode equivalence theorems with `lake env lean`.
 */
class ParameterizedStringVerificationTests {
    @Test
    fun getParameterizedString_and_composable_bytecode_equiv() {
        val rb = "ParameterizedString.RealJvmBytecode"
        val kb = "ParameterizedString.KotlinJvmBytecode"
        val getPs = "ParameterizedString_desktopKt_getParameterizedString_prog"
        val lam = "ParameterizedString_desktopKt_parameterizedStringResolver_lambda_0_0_prog"
        val res = "ParameterizedString_desktopKt_parameterizedStringResource_prog"
        val rsv = "ParameterizedString_desktopKt_parameterizedStringResolver_prog"
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_getParameterizedString_and_composable_equiv",
            leanBody = """
                |theorem real_getParameterizedString_and_composable_equiv
                |    (d subFuel psAddr fuel composerId : Nat) (changed : UInt32)
                |    (localeTag cachedTag : String) (ps : ParameterizedStringModel)
                |    (hp hpMiss hpHit : PsHeap) (jh : Jvm.JvmHeap PsExt)
                |    (hdepth : psDepth ps ≤ d)
                |    (hsubFuel : getPsFrameFuel (psMaxArgsLen ps) ≤ subFuel)
                |    (hfuel : getPsFrameFuel (psMaxArgsLen ps) ≤ fuel)
                |    (hrep : RepresentsPs jh psAddr ps)
                |    (hclean : HasPsCleanStatics jh)
                |    (hmiss : hpMiss.localeChanged = true ∨ hpMiss.rememberedVal = .ext .composerEmpty)
                |    (hunchanged : hpHit.localeChanged = false)
                |    (hcached : hpHit.rememberedVal = .ext (.resolverLambda cachedTag)) :
                |    (∃ endSt,
                |      Jvm.runJvmRes (psHooks subFuel d) fuel
                |        $rb.$getPs
                |        (initPsJvmState
                |          [(0, .ext (.composeLocale localeTag)), (1, .heapRef psAddr)] hp jh) =
                |        some (.str (resolveParameterizedString hp.formatFn localeTag ps), endSt) ∧
                |      endSt.heap = hp ∧
                |      HeapExtends jh endSt.jvmHeap) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (psHooks subFuel (d + 1)) 15
                |        $rb.$lam
                |        (initPsJvmState
                |          [(0, .ext (.composeLocale localeTag)), (1, .heapRef psAddr)] hp jh) =
                |        some (.str (parameterizedStringResolverModel hp.formatFn localeTag ps), endSt) ∧
                |      endSt.heap = hp ∧
                |      HeapExtends jh endSt.jvmHeap) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (psHooks subFuel (d + 1)) 60
                |        $rb.$res
                |        (initPsJvmState
                |          [(0, .heapRef psAddr), (1, .ext (.composer composerId)),
                |           (2, .i32 changed)] hp jh) =
                |        some (.str
                |          (parameterizedStringResourceModel hp.formatFn hp.currentLocaleTag ps), endSt) ∧
                |      endSt.heap = hp ∧
                |      HeapExtends jh endSt.jvmHeap) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes psBaseHooks 90
                |        $rb.$rsv
                |        (initPsJvmState
                |          [(0, .ext (.composer composerId)), (1, .i32 changed)] hpMiss jh) =
                |        some (.ext (.resolverLambda hpMiss.currentLocaleTag), endSt) ∧
                |      endSt.heap.updatedRememberedVal =
                |        some (.ext (.resolverLambda hpMiss.currentLocaleTag))) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes psBaseHooks 90
                |        $rb.$rsv
                |        (initPsJvmState
                |          [(0, .ext (.composer composerId)), (1, .i32 changed)] hpHit jh) =
                |        some (.ext (.resolverLambda cachedTag), endSt) ∧
                |      endSt.heap.updatedRememberedVal = hpHit.updatedRememberedVal) := by
                |  have h1 : $rb.$getPs = $kb.$getPs := rfl
                |  have h2 : $rb.$lam = $kb.$lam := rfl
                |  have h3 : $rb.$res = $kb.$res := rfl
                |  have h4 : $rb.$rsv = $kb.$rsv := rfl
                |  rw [h1, h2, h3, h4]
                |  exact ⟨
                |    getParameterizedString_equiv d subFuel ps psAddr fuel localeTag hp jh
                |      hdepth hsubFuel hfuel hrep,
                |    parameterizedStringResolver_lambda_0_0_equiv d subFuel psAddr localeTag ps hp jh
                |      hdepth hsubFuel hrep,
                |    parameterizedStringResource_equiv d subFuel psAddr composerId changed ps hp jh
                |      hdepth hsubFuel hrep,
                |    parameterizedStringResolver_cacheMiss_equiv composerId changed hpMiss jh
                |      hclean hmiss,
                |    parameterizedStringResolver_cacheHit_equiv composerId changed cachedTag hpHit jh
                |      hclean hunchanged hcached⟩
            """.trimMargin(),
        )
    }

    @Test
    fun factories_and_data_classes_bytecode_equiv() {
        val rb = "ParameterizedString.RealJvmBytecode"
        val kb = "ParameterizedString.KotlinJvmBytecode"
        val f0 = "ParameterizedString_jbKt_ParameterizedStringArgument_prog"
        val f1 = "ParameterizedString_jbKt_ParameterizedStringArgument_1_prog"
        val f2 = "ParameterizedString_jbKt_ParameterizedStringArgument_2_prog"
        val f3 = "ParameterizedString_jbKt_ParameterizedStringArgument_3_prog"
        val f4 = "ParameterizedString_jbKt_ParameterizedStringArgument_4_prog"
        val f5 = "ParameterizedString_jbKt_ParameterizedStringArgument_5_prog"
        val fp = "ParameterizedString_jbNonAndroidKt_ParameterizedString_prog"
        val cl = "ParameterizedString_BasicString_clinit_prog"
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_factories_and_data_classes_equiv",
            leanBody = """
                |theorem real_factories_and_data_classes_equiv
                |    (valStr s elemCls : String) (psAddr arrAddr : Nat)
                |    (elems : Array PsVal) (iv : UInt32) (cv : UInt16) (fv : Float32) (dv : Float)
                |    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
                |    (harr : jh.get? arrAddr = some (.objArray elemCls elems))
                |    (hclean : HasPsCleanStatics jh) :
                |    (let newAddr := jh.objects.size
                |     ∃ endSt,
                |       Jvm.runJvmRes psBaseHooks 15 $rb.$f0
                |         (initPsJvmState [(0, .heapRef psAddr)] hp jh) =
                |         some (.heapRef newAddr, endSt) ∧
                |       endSt.jvmHeap.get? newAddr =
                |         some (.instance clsParamStrArg [("value", .heapRef psAddr)])) ∧
                |    (let newAddr := jh.objects.size
                |     ∃ endSt,
                |       Jvm.runJvmRes psBaseHooks 15 $rb.$f1
                |         (initPsJvmState [(0, .str s)] hp jh) = some (.heapRef newAddr, endSt) ∧
                |       endSt.jvmHeap.get? newAddr =
                |         some (.instance clsStringArg [("value", .str s)])) ∧
                |    (let newAddr := jh.objects.size
                |     ∃ endSt,
                |       Jvm.runJvmRes psBaseHooks 10 $rb.$f2
                |         (initPsJvmState [(0, .i32 iv)] hp jh) = some (.heapRef newAddr, endSt) ∧
                |       endSt.jvmHeap.get? newAddr =
                |         some (.instance clsIntArg [("value", .i32 iv)])) ∧
                |    (let newAddr := jh.objects.size
                |     ∃ endSt,
                |       Jvm.runJvmRes psBaseHooks 10 $rb.$f3
                |         (initPsJvmState [(0, .i32 cv.toUInt32)] hp jh) =
                |         some (.heapRef newAddr, endSt) ∧
                |       endSt.jvmHeap.get? newAddr =
                |         some (.instance clsCharArg [("value", .i32 cv.toUInt32)])) ∧
                |    (let newAddr := jh.objects.size
                |     ∃ endSt,
                |       Jvm.runJvmRes psBaseHooks 10 $rb.$f4
                |         (initPsJvmState [(0, .f32 fv)] hp jh) = some (.heapRef newAddr, endSt) ∧
                |       endSt.jvmHeap.get? newAddr =
                |         some (.instance clsFloatArg [("value", .f32 fv)])) ∧
                |    (let newAddr := jh.objects.size
                |     ∃ endSt,
                |       Jvm.runJvmRes psBaseHooks 10 $rb.$f5
                |         (initPsJvmState [(0, .f64 dv)] hp jh) = some (.heapRef newAddr, endSt) ∧
                |       endSt.jvmHeap.get? newAddr =
                |         some (.instance clsDoubleArg [("value", .f64 dv)])) ∧
                |    (let newAddr := jh.objects.size
                |     let listAddr := jh.objects.size + 1
                |     ∃ endSt,
                |       Jvm.runJvmRes psBaseHooks 20 $rb.$fp
                |         (initPsJvmState [(0, .str valStr), (1, .heapRef arrAddr)] hp jh) =
                |         some (.heapRef newAddr, endSt) ∧
                |       endSt.jvmHeap.get? newAddr =
                |         some (.instance clsBasicString
                |           [("args", .heapRef listAddr), ("value", .str valStr)]) ∧
                |       endSt.jvmHeap.get? listAddr =
                |         some (.instance "java/util/List" [("arr", .heapRef arrAddr)])) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes psBaseHooks 30 $rb.$cl
                |        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
                |      endSt.jvmHeap.getStatic? clsBasicString "${'$'}stable" = some (.i32 8) ∧
                |      ∃ arrAddr,
                |        endSt.jvmHeap.getStatic? clsBasicString "${'$'}childSerializers" =
                |          some (.heapRef arrAddr)) := by
                |  have hf0 : $rb.$f0 = $kb.$f0 := rfl
                |  have hf1 : $rb.$f1 = $kb.$f1 := rfl
                |  have hf2 : $rb.$f2 = $kb.$f2 := rfl
                |  have hf3 : $rb.$f3 = $kb.$f3 := rfl
                |  have hf4 : $rb.$f4 = $kb.$f4 := rfl
                |  have hf5 : $rb.$f5 = $kb.$f5 := rfl
                |  have hps : $rb.$fp = $kb.$fp := rfl
                |  have hcl : $rb.$cl = $kb.$cl := rfl
                |  rw [hf0, hf1, hf2, hf3, hf4, hf5, hps, hcl]
                |  refine ⟨
                |    jbKt_paramStrArg_equiv psAddr hp jh,
                |    jbKt_stringArg_equiv s hp jh,
                |    jbKt_intArg_equiv iv hp jh,
                |    jbKt_charArg_equiv cv hp jh,
                |    jbKt_floatArg_equiv fv hp jh,
                |    jbKt_doubleArg_equiv dv hp jh,
                |    jbNonAndroidKt_parameterizedString_equiv valStr elemCls arrAddr elems hp jh harr,
                |    ?_⟩
                |  rcases basicString_clinit_equiv hp jh hclean with ⟨e, hr, hs, a, hc, _⟩
                |  exact ⟨e, hr, hs, a, hc⟩
            """.trimMargin(),
        )
    }

    @Test
    fun desktop_factories_basicString_and_stringArgs_progs_equiv() {
        val rb = "ParameterizedString.RealJvmBytecode"
        val kb = "ParameterizedString.KotlinJvmBytecode"
        val batch = spec.requiredProgs.take(50)
        val eqLines = batch.joinToString(" ∧\n") { prog ->
            "    $rb.$prog =\n      $kb.$prog"
        }
        val rflProof = List(batch.size) { "rfl" }.joinToString(", ")
        val paCl = "ParameterizedStringArgument_ParameterizedStringArg_clinit_prog"
        val saCl = "ParameterizedStringArgument_StringArg_clinit_prog"
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_first_50_progs_equiv",
            leanBody = """
                |theorem real_first_50_progs_equiv
                |    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
                |    (hclean : HasPsCleanStatics jh) :
                |    ($eqLines) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes psBaseHooks 25 $rb.$paCl
                |        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
                |      endSt.jvmHeap.getStatic? clsParamStrArg "${'$'}stable" = some (.i32 8) ∧
                |      ∃ arrAddr,
                |        endSt.jvmHeap.getStatic? clsParamStrArg "${'$'}childSerializers" =
                |          some (.heapRef arrAddr)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes psBaseHooks 15 $rb.$saCl
                |        (initPsJvmState [] hp jh) = some (.unit, endSt)) := by
                |  have hpa : $rb.$paCl = $kb.$paCl := rfl
                |  have hsa : $rb.$saCl = $kb.$saCl := rfl
                |  refine ⟨?_, ?_, ?_⟩
                |  · exact ⟨$rflProof⟩
                |  · rw [hpa]
                |    rcases paramStrArg_clinit_equiv hp jh hclean with ⟨e, hr, hs, a, hc, _⟩
                |    exact ⟨e, hr, hs, a, hc⟩
                |  · rw [hsa]; rcases stringArg_clinit_equiv hp jh with ⟨e, hr, _⟩; exact ⟨e, hr⟩
            """.trimMargin(),
        )
    }

    @Test
    fun primitiveArgs_44_progs_equiv() {
        val rb = "ParameterizedString.RealJvmBytecode"
        val kb = "ParameterizedString.KotlinJvmBytecode"
        val batch = spec.requiredProgs.drop(50)
        val eqLines = batch.joinToString(" ∧\n") { prog ->
            "    $rb.$prog =\n      $kb.$prog"
        }
        val rflProof = List(batch.size) { "rfl" }.joinToString(", ")
        val iaCl = "ParameterizedStringArgument_IntArg_clinit_prog"
        val faCl = "ParameterizedStringArgument_FloatArg_clinit_prog"
        val daCl = "ParameterizedStringArgument_DoubleArg_clinit_prog"
        val caCl = "ParameterizedStringArgument_CharArg_clinit_prog"
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_last_44_progs_equiv",
            leanBody = """
                |theorem real_last_44_progs_equiv
                |    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
                |    ($eqLines) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes psBaseHooks 15 $rb.$iaCl
                |        (initPsJvmState [] hp jh) = some (.unit, endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes psBaseHooks 15 $rb.$faCl
                |        (initPsJvmState [] hp jh) = some (.unit, endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes psBaseHooks 15 $rb.$daCl
                |        (initPsJvmState [] hp jh) = some (.unit, endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes psBaseHooks 15 $rb.$caCl
                |        (initPsJvmState [] hp jh) = some (.unit, endSt)) := by
                |  have hi1 : $rb.$iaCl = $kb.$iaCl := rfl
                |  have hf1 : $rb.$faCl = $kb.$faCl := rfl
                |  have hd1 : $rb.$daCl = $kb.$daCl := rfl
                |  have hc1 : $rb.$caCl = $kb.$caCl := rfl
                |  refine ⟨?_, ?_, ?_, ?_, ?_⟩
                |  · exact ⟨$rflProof⟩
                |  · rw [hi1]; rcases intArg_clinit_equiv hp jh with ⟨e, hr, _⟩; exact ⟨e, hr⟩
                |  · rw [hf1]; rcases floatArg_clinit_equiv hp jh with ⟨e, hr, _⟩; exact ⟨e, hr⟩
                |  · rw [hd1]; rcases doubleArg_clinit_equiv hp jh with ⟨e, hr, _⟩; exact ⟨e, hr⟩
                |  · rw [hc1]; rcases charArg_clinit_equiv hp jh with ⟨e, hr, _⟩; exact ⟨e, hr⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "parameterized-string",
            classResourcePath =
            "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbKt.class",
                "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbNonAndroidKt.class",
                "com/alexvanyo/composelife/parameterizedstring/ParameterizedString\$BasicString.class",
                "com/alexvanyo/composelife/parameterizedstring/" +
                    "ParameterizedStringArgument\$ParameterizedStringArg.class",
                "com/alexvanyo/composelife/parameterizedstring/" +
                    "ParameterizedStringArgument\$StringArg.class",
                "com/alexvanyo/composelife/parameterizedstring/" +
                    "ParameterizedStringArgument\$IntArg.class",
                "com/alexvanyo/composelife/parameterizedstring/" +
                    "ParameterizedStringArgument\$FloatArg.class",
                "com/alexvanyo/composelife/parameterizedstring/" +
                    "ParameterizedStringArgument\$DoubleArg.class",
                "com/alexvanyo/composelife/parameterizedstring/" +
                    "ParameterizedStringArgument\$CharArg.class",
            ),
            realBytecodeNamespace = "ParameterizedString.RealJvmBytecode",
            instrType = "ParameterizedString.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "ParameterizedString_desktopKt_getParameterizedString_prog",
                "ParameterizedString_desktopKt_parameterizedStringResolver_prog",
                "ParameterizedString_desktopKt_parameterizedStringResource_prog",
                "ParameterizedString_desktopKt_parameterizedStringResolver_lambda_0_0_prog",
                "ParameterizedString_jbKt_ParameterizedStringArgument_prog",
                "ParameterizedString_jbKt_ParameterizedStringArgument_1_prog",
                "ParameterizedString_jbKt_ParameterizedStringArgument_2_prog",
                "ParameterizedString_jbKt_ParameterizedStringArgument_3_prog",
                "ParameterizedString_jbKt_ParameterizedStringArgument_4_prog",
                "ParameterizedString_jbKt_ParameterizedStringArgument_5_prog",
                "ParameterizedString_jbNonAndroidKt_ParameterizedString_prog",
                "ParameterizedString_BasicString_init_prog",
                "ParameterizedString_BasicString_getValue_prog",
                "ParameterizedString_BasicString_getArgs_ComposeLife_parameterized_string_prog",
                "ParameterizedString_BasicString_component1_prog",
                "ParameterizedString_BasicString_component2_ComposeLife_parameterized_string_prog",
                "ParameterizedString_BasicString_copy_prog",
                "ParameterizedString_BasicString_copy_default_prog",
                "ParameterizedString_BasicString_toString_prog",
                "ParameterizedString_BasicString_hashCode_prog",
                "ParameterizedString_BasicString_equals_prog",
                "ParameterizedString_BasicString_write_Self_ComposeLife_parameterized_string_prog",
                "ParameterizedString_BasicString_init_1_prog",
                "ParameterizedString_BasicString__childSerializers__anonymous__prog",
                "ParameterizedString_BasicString_access_get_childSerializers_cp_prog",
                "ParameterizedString_BasicString_clinit_prog",
                "ParameterizedStringArgument_ParameterizedStringArg_init_prog",
                "ParameterizedStringArgument_ParameterizedStringArg_getValue_prog",
                "ParameterizedStringArgument_ParameterizedStringArg_component1_prog",
                "ParameterizedStringArgument_ParameterizedStringArg_copy_prog",
                "ParameterizedStringArgument_ParameterizedStringArg_copy_default_prog",
                "ParameterizedStringArgument_ParameterizedStringArg_toString_prog",
                "ParameterizedStringArgument_ParameterizedStringArg_hashCode_prog",
                "ParameterizedStringArgument_ParameterizedStringArg_equals_prog",
                "ParameterizedStringArgument_ParameterizedStringArg_" +
                    "write_Self_ComposeLife_parameterized_string_prog",
                "ParameterizedStringArgument_ParameterizedStringArg_init_1_prog",
                "ParameterizedStringArgument_ParameterizedStringArg__childSerializers__anonymous__prog",
                "ParameterizedStringArgument_ParameterizedStringArg_access_get_childSerializers_cp_prog",
                "ParameterizedStringArgument_ParameterizedStringArg_clinit_prog",
                "ParameterizedStringArgument_StringArg_init_prog",
                "ParameterizedStringArgument_StringArg_getValue_prog",
                "ParameterizedStringArgument_StringArg_component1_prog",
                "ParameterizedStringArgument_StringArg_copy_prog",
                "ParameterizedStringArgument_StringArg_copy_default_prog",
                "ParameterizedStringArgument_StringArg_toString_prog",
                "ParameterizedStringArgument_StringArg_hashCode_prog",
                "ParameterizedStringArgument_StringArg_equals_prog",
                "ParameterizedStringArgument_StringArg_write_Self_ComposeLife_parameterized_string_prog",
                "ParameterizedStringArgument_StringArg_init_1_prog",
                "ParameterizedStringArgument_StringArg_clinit_prog",
                "ParameterizedStringArgument_IntArg_init_prog",
                "ParameterizedStringArgument_IntArg_getValue_prog",
                "ParameterizedStringArgument_IntArg_component1_prog",
                "ParameterizedStringArgument_IntArg_copy_prog",
                "ParameterizedStringArgument_IntArg_copy_default_prog",
                "ParameterizedStringArgument_IntArg_toString_prog",
                "ParameterizedStringArgument_IntArg_hashCode_prog",
                "ParameterizedStringArgument_IntArg_equals_prog",
                "ParameterizedStringArgument_IntArg_write_Self_ComposeLife_parameterized_string_prog",
                "ParameterizedStringArgument_IntArg_init_1_prog",
                "ParameterizedStringArgument_IntArg_clinit_prog",
                "ParameterizedStringArgument_FloatArg_init_prog",
                "ParameterizedStringArgument_FloatArg_getValue_prog",
                "ParameterizedStringArgument_FloatArg_component1_prog",
                "ParameterizedStringArgument_FloatArg_copy_prog",
                "ParameterizedStringArgument_FloatArg_copy_default_prog",
                "ParameterizedStringArgument_FloatArg_toString_prog",
                "ParameterizedStringArgument_FloatArg_hashCode_prog",
                "ParameterizedStringArgument_FloatArg_equals_prog",
                "ParameterizedStringArgument_FloatArg_write_Self_ComposeLife_parameterized_string_prog",
                "ParameterizedStringArgument_FloatArg_init_1_prog",
                "ParameterizedStringArgument_FloatArg_clinit_prog",
                "ParameterizedStringArgument_DoubleArg_init_prog",
                "ParameterizedStringArgument_DoubleArg_getValue_prog",
                "ParameterizedStringArgument_DoubleArg_component1_prog",
                "ParameterizedStringArgument_DoubleArg_copy_prog",
                "ParameterizedStringArgument_DoubleArg_copy_default_prog",
                "ParameterizedStringArgument_DoubleArg_toString_prog",
                "ParameterizedStringArgument_DoubleArg_hashCode_prog",
                "ParameterizedStringArgument_DoubleArg_equals_prog",
                "ParameterizedStringArgument_DoubleArg_write_Self_ComposeLife_parameterized_string_prog",
                "ParameterizedStringArgument_DoubleArg_init_1_prog",
                "ParameterizedStringArgument_DoubleArg_clinit_prog",
                "ParameterizedStringArgument_CharArg_init_prog",
                "ParameterizedStringArgument_CharArg_getValue_prog",
                "ParameterizedStringArgument_CharArg_component1_prog",
                "ParameterizedStringArgument_CharArg_copy_prog",
                "ParameterizedStringArgument_CharArg_copy_default_prog",
                "ParameterizedStringArgument_CharArg_toString_prog",
                "ParameterizedStringArgument_CharArg_hashCode_prog",
                "ParameterizedStringArgument_CharArg_equals_prog",
                "ParameterizedStringArgument_CharArg_write_Self_ComposeLife_parameterized_string_prog",
                "ParameterizedStringArgument_CharArg_init_1_prog",
                "ParameterizedStringArgument_CharArg_clinit_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "JvmSemantics",
                "KotlinJvmBytecode",
                "models.ParameterizedStringModel",
                "theorems.ParameterizedStringModelTheorems",
                "proofs.KotlinJvmEquiv.Common",
                "proofs.KotlinJvmEquiv.BasicStringData",
                "proofs.KotlinJvmEquiv.PrimitiveArgsData",
                "proofs.KotlinJvmEquiv.ParameterizedStringFactories",
                "proofs.KotlinJvmEquiv.ParameterizedStringResolve",
                "proofs.KotlinJvmEquiv.ParameterizedStringCompose",
            ),
            defaultOpens = listOf(
                "ParameterizedString.JvmVerification",
                "ParameterizedString.Model",
                "ParameterizedString.KotlinJvmVerification",
            ),
        )
    }
}

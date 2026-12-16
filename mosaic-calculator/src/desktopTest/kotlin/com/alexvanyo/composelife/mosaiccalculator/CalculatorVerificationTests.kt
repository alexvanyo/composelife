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

package com.alexvanyo.composelife.mosaiccalculator

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals

class CalculatorVerificationTests {
    @Test
    fun whenMappings_and_enumOrdinals_match_lean_model() {
        val whenMappingsClass = Class.forName(
            "com.alexvanyo.composelife.mosaiccalculator.CalculatorEngineKt\$WhenMappings",
        )
        fun readMapping(name: String): IntArray =
            whenMappingsClass.getDeclaredField(name).apply { isAccessible = true }.get(null) as IntArray

        assertContentEquals(intArrayOf(1, 2, 3, 4), readMapping("\$EnumSwitchMapping\$0"))
        assertContentEquals(intArrayOf(1, 2), readMapping("\$EnumSwitchMapping\$1"))
        assertEquals(
            listOf(CalculatorOp.Add, CalculatorOp.Sub, CalculatorOp.Mul, CalculatorOp.Div),
            CalculatorOp.entries,
        )
        assertEquals(
            listOf(CalculatorError.DivideByZero, CalculatorError.Overflow),
            CalculatorError.entries,
        )
    }

    private val verificationSpec = JvmBytecodeVerificationSpec(
        moduleDirName = "mosaic-calculator",
        classResourcePath = "com/alexvanyo/composelife/mosaiccalculator/CalculatorScreenKt.class",
        semanticsImport = "JvmSemantics",
        realBytecodeNamespace = "MosaicCalculator.RealJvmBytecode",
        instrType = "MosaicCalculator.JvmVerification.JvmInstr",
        requiredProgs = listOf(
            "CalculatorEngineKt_checkedAdd_prog",
            "CalculatorEngineKt_checkedSub_prog",
            "CalculatorEngineKt_checkedMul_prog",
            "CalculatorEngineKt_checkedDiv_prog",
            "CalculatorEngineKt_applyOp_prog",
            "CalculatorEngineKt_reduceCalculatorState_prog",
            "CalculatorEngineKt_mapTerminalKey_prog",
            "CalculatorEngineKt_formatDisplayLine_prog",
            "CalculatorScreenKt_CalculatorApp_prog",
            "CalculatorScreenKt_CalculatorScreen_prog",
            "CalculatorScreenKt_CalculatorApp_lambda_1_prog",
            "CalculatorScreenKt_CalculatorApp_lambda_2_prog",
            "CalculatorScreenKt_CalculatorApp_lambda_3_0_prog",
            "CalculatorScreenKt_CalculatorApp_lambda_4_prog",
            "CalculatorScreenKt_CalculatorScreen_lambda_0_0_prog",
            "CalculatorScreenKt_CalculatorScreen_lambda_1_prog",
            "CalculatorScreenKt_CalculatorScreen_lambda_2_prog",
            "ComposableSingletons_CalculatorScreenKt_init_prog",
            "ComposableSingletons_CalculatorScreenKt_getLambda_125313259_ComposeLife_mosaic_calculator_prog",
            "ComposableSingletons_CalculatorScreenKt_getLambda_9509460_ComposeLife_mosaic_calculator_prog",
            "ComposableSingletons_CalculatorScreenKt_getLambda_2033009011_ComposeLife_mosaic_calculator_prog",
            "ComposableSingletons_CalculatorScreenKt_getLambda__238458734_ComposeLife_mosaic_calculator_prog",
            "ComposableSingletons_CalculatorScreenKt_lambda_125313259_lambda_0_prog",
            "ComposableSingletons_CalculatorScreenKt_lambda_9509460_lambda_0_prog",
            "ComposableSingletons_CalculatorScreenKt_lambda_2033009011_lambda_0_prog",
            "ComposableSingletons_CalculatorScreenKt_lambda__238458734_lambda_0_prog",
            "ComposableSingletons_CalculatorScreenKt_clinit_prog",
        ),
        defaultImports = listOf(
            "models.CalculatorModel",
            "ComposerRuntime",
            "MosaicSemantics",
            "proofs.KotlinJvmEquiv.CalculatorComposeUi",
        ),
        defaultOpens = listOf(
            "ComposeJvm",
            "MosaicCalculator",
            "MosaicCalculator.Model",
            "MosaicCalculator.JvmVerification",
            "MosaicCalculator.KotlinJvmVerification",
        ),
        extraClassResourcePaths = listOf(
            "com/alexvanyo/composelife/mosaiccalculator/CalculatorEngineKt.class",
            "com/alexvanyo/composelife/mosaiccalculator/ComposableSingletons\$CalculatorScreenKt.class",
        ),
    )

    @Test
    fun engine_bytecode_evaluates_symbolically_for_all_states_and_keys() {
        verificationSpec.verifyTheorem(
            ownerClass = CalculatorVerificationTests::class.java,
            theoremName = "live_engine_bytecode_equiv",
            leanBody = """
                |theorem live_engine_bytecode_equiv
                |    (cSt : CalculatorState) (k : CalculatorKey) (keyStr : String) :
                |    (RealJvmBytecode.CalculatorEngineKt_checkedAdd_prog =
                |      KotlinJvmBytecode.CalculatorEngineKt_checkedAdd_prog) ∧
                |    (RealJvmBytecode.CalculatorEngineKt_checkedSub_prog =
                |      KotlinJvmBytecode.CalculatorEngineKt_checkedSub_prog) ∧
                |    (RealJvmBytecode.CalculatorEngineKt_checkedMul_prog =
                |      KotlinJvmBytecode.CalculatorEngineKt_checkedMul_prog) ∧
                |    (RealJvmBytecode.CalculatorEngineKt_checkedDiv_prog =
                |      KotlinJvmBytecode.CalculatorEngineKt_checkedDiv_prog) ∧
                |    (RealJvmBytecode.CalculatorEngineKt_applyOp_prog =
                |      KotlinJvmBytecode.CalculatorEngineKt_applyOp_prog) ∧
                |    (RealJvmBytecode.CalculatorEngineKt_mapTerminalKey_prog =
                |      KotlinJvmBytecode.CalculatorEngineKt_mapTerminalKey_prog) ∧
                |    (RealJvmBytecode.CalculatorEngineKt_reduceCalculatorState_prog =
                |      KotlinJvmBytecode.CalculatorEngineKt_reduceCalculatorState_prog) ∧
                |    (RealJvmBytecode.CalculatorEngineKt_formatDisplayLine_prog =
                |      KotlinJvmBytecode.CalculatorEngineKt_formatDisplayLine_prog) ∧
                |    (∃ s1,
                |      Jvm.runJvmRes (mkCalcHooks calcProgLookup 1 0) 25
                |          RealJvmBytecode.CalculatorEngineKt_mapTerminalKey_prog
                |          (initCalcJvmState
                |            [(0, .str keyStr)] { closures := calcUiInitClosures } calcUiInitJvmHeap) =
                |        some (
                |          match mapTerminalKeyModel keyStr with
                |          | some ck => .ext (.calcKey ck)
                |          | none => .null,
                |          s1)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkCalcHooks calcProgLookup 1 0) 35
                |          RealJvmBytecode.CalculatorEngineKt_formatDisplayLine_prog
                |          (initCalcJvmState [(0, .ext (.calcState cSt))] {} calcUiInitJvmHeap) =
                |        some (.str (formatDisplayLineModel cSt), endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (mkCalcHooks calcProgLookup 3 60) 80
                |          RealJvmBytecode.CalculatorEngineKt_reduceCalculatorState_prog
                |          (initCalcJvmState
                |            [(0, .ext (.calcState cSt)), (1, .ext (.calcKey k))]
                |            {} calcUiInitJvmHeap) =
                |        some (.ext (.calcState (reduceCalculatorStateModel cSt k)), endSt)) := by
                |  have hAdd : RealJvmBytecode.CalculatorEngineKt_checkedAdd_prog =
                |      KotlinJvmBytecode.CalculatorEngineKt_checkedAdd_prog := rfl
                |  have hSub : RealJvmBytecode.CalculatorEngineKt_checkedSub_prog =
                |      KotlinJvmBytecode.CalculatorEngineKt_checkedSub_prog := rfl
                |  have hMul : RealJvmBytecode.CalculatorEngineKt_checkedMul_prog =
                |      KotlinJvmBytecode.CalculatorEngineKt_checkedMul_prog := rfl
                |  have hDiv : RealJvmBytecode.CalculatorEngineKt_checkedDiv_prog =
                |      KotlinJvmBytecode.CalculatorEngineKt_checkedDiv_prog := rfl
                |  have hOp : RealJvmBytecode.CalculatorEngineKt_applyOp_prog =
                |      KotlinJvmBytecode.CalculatorEngineKt_applyOp_prog := rfl
                |  have hMap : RealJvmBytecode.CalculatorEngineKt_mapTerminalKey_prog =
                |      KotlinJvmBytecode.CalculatorEngineKt_mapTerminalKey_prog := rfl
                |  have hRed : RealJvmBytecode.CalculatorEngineKt_reduceCalculatorState_prog =
                |      KotlinJvmBytecode.CalculatorEngineKt_reduceCalculatorState_prog := rfl
                |  have hFmt : RealJvmBytecode.CalculatorEngineKt_formatDisplayLine_prog =
                |      KotlinJvmBytecode.CalculatorEngineKt_formatDisplayLine_prog := rfl
                |  refine ⟨hAdd, hSub, hMul, hDiv, hOp, hMap, hRed, hFmt, ?_, ?_, ?_⟩
                |  · rw [hMap]
                |    obtain ⟨s1, h1, _, _⟩ := mapTerminalKey_equiv calcProgLookup 1 0 25
                |      (by omega) (by omega) keyStr
                |      { closures := calcUiInitClosures } calcUiInitJvmHeap
                |      calcUiInitJvmHeap_hasWhenMappings.staticsClean
                |    exact ⟨s1, h1⟩
                |  · rw [hFmt]
                |    obtain ⟨endSt, hfmt, _, _⟩ := formatDisplayLine_equiv calcProgLookup 1 0 35
                |      (by omega) (by omega) cSt
                |      {} calcUiInitJvmHeap calcUiInitJvmHeap_hasWhenMappings.errSwitch
                |    exact ⟨endSt, hfmt⟩
                |  · rw [hRed]
                |    obtain ⟨endSt, hred, _, _⟩ := reduceCalculatorState_equiv calcProgLookup
                |      calcProgLookup_extends 3 60 80 (by omega) (by omega) (by omega)
                |      cSt k {} calcUiInitJvmHeap calcUiInitJvmHeap_hasWhenMappings
                |    exact ⟨endSt, hred⟩
            """.trimMargin(),
        )
    }

    @Test
    fun calculator_screen_bytecode_skips_when_state_unchanged() {
        verificationSpec.verifyTheorem(
            ownerClass = CalculatorVerificationTests::class.java,
            theoremName = "live_calculator_screen_skip_equiv",
            leanBody = """
                |theorem live_calculator_screen_skip_equiv (cSt : CalculatorState) :
                |    (RealJvmBytecode.CalculatorScreenKt_CalculatorScreen_prog =
                |      KotlinJvmBytecode.CalculatorScreenKt_CalculatorScreen_prog) ∧
                |    (let gScr : Compose.GroupEntry (Jvm.JvmVal CalcExt) := {
                |      path := [(0, (2094116101 : Int32))]
                |      key := (2094116101 : Int32)
                |      slots := [.ext (.calcState cSt), .ext (.closureRef 4 1), .ext (.closureRef 5 3)]
                |      dirty := false
                |    }
                |    let hp : CalcHeap := {
                |      composer := { inserting := false, groups := [gScr] }
                |      closures := calcUiInitClosures
                |      emittedRoot? := some (calculatorScreenMosaicNode cSt 4)
                |    }
                |    ∃ endSt,
                |      Jvm.runJvmRes (mkCalcHooks calcProgLookup 1 110) 80
                |          RealJvmBytecode.CalculatorScreenKt_CalculatorScreen_prog
                |          (initCalcJvmState
                |            [(0, .ext (.calcState cSt)), (1, .ext (.closureRef 0 1)),
                |             (2, .ext (.modifier none)), (3, .ext .composer),
                |             (4, .i32 176), (5, .i32 0)]
                |            hp calcUiInitJvmHeap) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.nodeStack = [] ∧
                |      endSt.heap.emittedRoot? = some (calculatorScreenMosaicNode cSt 4)) := by
                |  have hScrProg : RealJvmBytecode.CalculatorScreenKt_CalculatorScreen_prog =
                |      KotlinJvmBytecode.CalculatorScreenKt_CalculatorScreen_prog := rfl
                |  refine ⟨hScrProg, ?_⟩
                |  dsimp only
                |  rw [hScrProg]
                |  let gScr : Compose.GroupEntry (Jvm.JvmVal CalcExt) := {
                |    path := [(0, (2094116101 : Int32))]
                |    key := (2094116101 : Int32)
                |    slots := [.ext (.calcState cSt), .ext (.closureRef 4 1), .ext (.closureRef 5 3)]
                |    dirty := false
                |  }
                |  let hp : CalcHeap := {
                |    composer := { inserting := false, groups := [gScr] }
                |    closures := calcUiInitClosures
                |    emittedRoot? := some (calculatorScreenMosaicNode cSt 4)
                |  }
                |  obtain ⟨endSt, hrun, _, hhp⟩ := CalculatorScreen_skip_equiv 1 110 80
                |    (by omega) (by omega) cSt (.ext (.closureRef 0 1)) rfl 4 5
                |    hp calcUiInitJvmHeap rfl gScr rfl rfl rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)
                |  refine ⟨endSt, hrun, ?_, ?_⟩ <;> rw [hhp] <;> rfl
            """.trimMargin(),
        )
    }

    @Test
    fun calculator_app_live_bytecode_processes_arbitrary_keys_and_renders_display() {
        verificationSpec.verifyTheorem(
            ownerClass = CalculatorVerificationTests::class.java,
            theoremName = "live_calculator_app_end_to_end_render",
            leanBody = """
|theorem live_calculator_app_end_to_end_render (keys : List String) :
|    (RealJvmBytecode.CalculatorEngineKt_checkedAdd_prog =
|      KotlinJvmBytecode.CalculatorEngineKt_checkedAdd_prog) ∧
|    (RealJvmBytecode.CalculatorEngineKt_checkedSub_prog =
|      KotlinJvmBytecode.CalculatorEngineKt_checkedSub_prog) ∧
|    (RealJvmBytecode.CalculatorEngineKt_checkedMul_prog =
|      KotlinJvmBytecode.CalculatorEngineKt_checkedMul_prog) ∧
|    (RealJvmBytecode.CalculatorEngineKt_checkedDiv_prog =
|      KotlinJvmBytecode.CalculatorEngineKt_checkedDiv_prog) ∧
|    (RealJvmBytecode.CalculatorEngineKt_applyOp_prog =
|      KotlinJvmBytecode.CalculatorEngineKt_applyOp_prog) ∧
|    (RealJvmBytecode.CalculatorEngineKt_reduceCalculatorState_prog =
|      KotlinJvmBytecode.CalculatorEngineKt_reduceCalculatorState_prog) ∧
|    (RealJvmBytecode.CalculatorEngineKt_mapTerminalKey_prog =
|      KotlinJvmBytecode.CalculatorEngineKt_mapTerminalKey_prog) ∧
|    (RealJvmBytecode.CalculatorEngineKt_formatDisplayLine_prog =
|      KotlinJvmBytecode.CalculatorEngineKt_formatDisplayLine_prog) ∧
|    (RealJvmBytecode.CalculatorScreenKt_CalculatorApp_prog =
|      KotlinJvmBytecode.CalculatorScreenKt_CalculatorApp_prog) ∧
|    (RealJvmBytecode.CalculatorScreenKt_CalculatorScreen_prog =
|      KotlinJvmBytecode.CalculatorScreenKt_CalculatorScreen_prog) ∧
|    (RealJvmBytecode.CalculatorScreenKt_CalculatorApp_lambda_1_prog =
|      KotlinJvmBytecode.CalculatorScreenKt_CalculatorApp_lambda_1_prog) ∧
|    (RealJvmBytecode.CalculatorScreenKt_CalculatorApp_lambda_2_prog =
|      KotlinJvmBytecode.CalculatorScreenKt_CalculatorApp_lambda_2_prog) ∧
|    (RealJvmBytecode.CalculatorScreenKt_CalculatorApp_lambda_3_0_prog =
|      KotlinJvmBytecode.CalculatorScreenKt_CalculatorApp_lambda_3_0_prog) ∧
|    (RealJvmBytecode.CalculatorScreenKt_CalculatorApp_lambda_4_prog =
|      KotlinJvmBytecode.CalculatorScreenKt_CalculatorApp_lambda_4_prog) ∧
|    (RealJvmBytecode.CalculatorScreenKt_CalculatorScreen_lambda_0_0_prog =
|      KotlinJvmBytecode.CalculatorScreenKt_CalculatorScreen_lambda_0_0_prog) ∧
|    (RealJvmBytecode.CalculatorScreenKt_CalculatorScreen_lambda_1_prog =
|      KotlinJvmBytecode.CalculatorScreenKt_CalculatorScreen_lambda_1_prog) ∧
|    (RealJvmBytecode.CalculatorScreenKt_CalculatorScreen_lambda_2_prog =
|      KotlinJvmBytecode.CalculatorScreenKt_CalculatorScreen_lambda_2_prog) ∧
|    (RealJvmBytecode.ComposableSingletons_CalculatorScreenKt_init_prog =
|      KotlinJvmBytecode.ComposableSingletons_CalculatorScreenKt_init_prog) ∧
|  (RealJvmBytecode.ComposableSingletons_CalculatorScreenKt_getLambda_125313259_ComposeLife_mosaic_calculator_prog =
|    KotlinJvmBytecode.ComposableSingletons_CalculatorScreenKt_getLambda_125313259_ComposeLife_mosaic_calculator_prog) ∧
|  (RealJvmBytecode.ComposableSingletons_CalculatorScreenKt_getLambda_9509460_ComposeLife_mosaic_calculator_prog =
|    KotlinJvmBytecode.ComposableSingletons_CalculatorScreenKt_getLambda_9509460_ComposeLife_mosaic_calculator_prog) ∧
|  (RealJvmBytecode.ComposableSingletons_CalculatorScreenKt_getLambda_2033009011_ComposeLife_mosaic_calculator_prog =
|   KotlinJvmBytecode.ComposableSingletons_CalculatorScreenKt_getLambda_2033009011_ComposeLife_mosaic_calculator_prog) ∧
|  (RealJvmBytecode.ComposableSingletons_CalculatorScreenKt_getLambda__238458734_ComposeLife_mosaic_calculator_prog =
|   KotlinJvmBytecode.ComposableSingletons_CalculatorScreenKt_getLambda__238458734_ComposeLife_mosaic_calculator_prog) ∧
|    (RealJvmBytecode.ComposableSingletons_CalculatorScreenKt_lambda_125313259_lambda_0_prog =
|      KotlinJvmBytecode.ComposableSingletons_CalculatorScreenKt_lambda_125313259_lambda_0_prog) ∧
|    (RealJvmBytecode.ComposableSingletons_CalculatorScreenKt_lambda_9509460_lambda_0_prog =
|      KotlinJvmBytecode.ComposableSingletons_CalculatorScreenKt_lambda_9509460_lambda_0_prog) ∧
|    (RealJvmBytecode.ComposableSingletons_CalculatorScreenKt_lambda_2033009011_lambda_0_prog =
|      KotlinJvmBytecode.ComposableSingletons_CalculatorScreenKt_lambda_2033009011_lambda_0_prog) ∧
|    (RealJvmBytecode.ComposableSingletons_CalculatorScreenKt_lambda__238458734_lambda_0_prog =
|      KotlinJvmBytecode.ComposableSingletons_CalculatorScreenKt_lambda__238458734_lambda_0_prog) ∧
|    (RealJvmBytecode.ComposableSingletons_CalculatorScreenKt_clinit_prog =
|      KotlinJvmBytecode.ComposableSingletons_CalculatorScreenKt_clinit_prog) ∧
|    (let expectedSt := keys.foldl (fun s k =>
|      match mapTerminalKeyModel k with
|      | some ck => reduceCalculatorStateModel s ck
|      | none => s) .initial
|    ∃ initSt finalSt tree,
|      Jvm.runJvmRes (mkCalcHooks calcProgLookup 6 200) 200
|          RealJvmBytecode.CalculatorScreenKt_CalculatorApp_prog
|          (initCalcJvmState
|            [(0, .null), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 3)]
|            { closures := calcUiInitClosures } calcUiInitJvmHeap) =
|        some (.unit, initSt) ∧
|      runUiKeysJvm 6 200 initSt keys = some finalSt ∧
|      finalSt.heap.emittedRoot? = some tree ∧
|      Mosaic.renderMosaic tree = expectedCalculatorScreen expectedSt) := by
|  have hAppProg : RealJvmBytecode.CalculatorScreenKt_CalculatorApp_prog =
|      KotlinJvmBytecode.CalculatorScreenKt_CalculatorApp_prog := rfl
|  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hAppProg, rfl, rfl, rfl, rfl, rfl,
|    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
|  obtain ⟨initSt, finalSt, tree, hinit, hkeys, _, hroot, hrend⟩ :=
|    CalculatorApp_runKeys_renders_expected 6 200 (by omega) (by omega) keys
|  rw [hAppProg]
|  exact ⟨initSt, finalSt, tree, hinit, hkeys, hroot, hrend⟩
            """.trimMargin(),
        )
    }
}

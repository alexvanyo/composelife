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

package com.alexvanyo.composelife.ui.mobile.component

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `DialogScene`, `DialogSceneStrategy`, `ListDetailPaneScene`,
 * `ListDetailSceneStrategy`, and `ComposableSingletons$ListDetailSceneStrategyKt` by lifting their
 * live compiled `.class` bytecode into Lean 4.
 */
class SceneStrategiesVerificationTests {
    @Test
    fun composableSingletons_listDetailSceneStrategy_bytecode_equiv() {
        singletonsSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_composableSingletons_listDetail_equiv",
            leanBody = singletonsLeanBody,
        )
    }

    @Test
    fun dialogScene_bytecode_equiv() {
        dialogSceneSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_dialogScene_equiv",
            leanBody = dialogSceneLeanBody,
        )
    }

    @Test
    fun dialogSceneStrategy_bytecode_equiv() {
        dialogSceneStrategySpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_dialogSceneStrategy_equiv",
            leanBody = dialogSceneStrategyLeanBody,
        )
    }

    @Test
    fun listDetailPaneScene_bytecode_equiv() {
        listDetailPaneSceneSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_listDetailPaneScene_equiv",
            leanBody = listDetailPaneSceneLeanBody,
        )
    }

    @Test
    fun listDetailSceneStrategy_bytecode_equiv() {
        listDetailSceneStrategySpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_listDetailSceneStrategy_equiv",
            leanBody = listDetailSceneStrategyLeanBody,
        )
    }

    companion object {
        private val sceneImports = listOf(
            "Jvm.Semantics",
            "ComposeJvmSemantics",
            "SceneStrategiesJvmSemantics",
            "KotlinJvmBytecode",
            "models.SceneStrategiesModel",
            "proofs.KotlinJvmEquiv.DialogSceneStrategy",
            "proofs.KotlinJvmEquiv.ListDetailSceneStrategy",
        )
        private val sceneOpens = listOf(
            "ComposeJvm",
            "UiMobile.SceneStrategiesModel",
            "UiMobile.SceneStrategiesJvmSemantics",
            "UiMobile.KotlinJvmVerification",
        )

        private val singletonsLeanBody = SINGLETONS_LEAN_BODY

        private val dialogSceneLeanBody = """
            |open UiMobile in
            |theorem real_dialogScene_equiv (s : DialogSceneModel) :
            |    let (addr0, jh0) := allocUninitDialogScene {}
            |    let (addr, jh) := allocDialogScene {} s
            |    RealJvmBytecode.DialogScene_getKey_prog =
            |      KotlinJvmBytecode.DialogScene_getKey_prog ∧
            |    RealJvmBytecode.DialogScene_getWrappedScene_prog =
            |      KotlinJvmBytecode.DialogScene_getWrappedScene_prog ∧
            |    RealJvmBytecode.DialogScene_getOnBackButtonPressed_prog =
            |      KotlinJvmBytecode.DialogScene_getOnBackButtonPressed_prog ∧
            |    RealJvmBytecode.DialogScene_getEntries_prog =
            |      KotlinJvmBytecode.DialogScene_getEntries_prog ∧
            |    RealJvmBytecode.DialogScene_getPreviousEntries_prog =
            |      KotlinJvmBytecode.DialogScene_getPreviousEntries_prog ∧
            |    RealJvmBytecode.DialogScene_getOverlaidEntries_prog =
            |      KotlinJvmBytecode.DialogScene_getOverlaidEntries_prog ∧
            |    RealJvmBytecode.DialogScene_getContent_prog =
            |      KotlinJvmBytecode.DialogScene_getContent_prog ∧
            |    RealJvmBytecode.DialogScene_component1_prog =
            |      KotlinJvmBytecode.DialogScene_component1_prog ∧
            |    RealJvmBytecode.DialogScene_component2_prog =
            |      KotlinJvmBytecode.DialogScene_component2_prog ∧
            |    RealJvmBytecode.DialogScene_component3_prog =
            |      KotlinJvmBytecode.DialogScene_component3_prog ∧
            |    RealJvmBytecode.DialogScene_copy_prog =
            |      KotlinJvmBytecode.DialogScene_copy_prog ∧
            |    RealJvmBytecode.DialogScene_copy_default_prog =
            |      KotlinJvmBytecode.DialogScene_copy_default_prog ∧
            |    RealJvmBytecode.DialogScene_toString_prog =
            |      KotlinJvmBytecode.DialogScene_toString_prog ∧
            |    RealJvmBytecode.DialogScene_hashCode_prog =
            |      KotlinJvmBytecode.DialogScene_hashCode_prog ∧
            |    RealJvmBytecode.DialogScene_equals_prog =
            |      KotlinJvmBytecode.DialogScene_equals_prog ∧
            |    RealJvmBytecode.DialogScene_onRemove_prog =
            |      KotlinJvmBytecode.DialogScene_onRemove_prog ∧
            |    RealJvmBytecode.DialogScene_getMetadata_prog =
            |      KotlinJvmBytecode.DialogScene_getMetadata_prog ∧
            |    RealJvmBytecode.DialogScene_content_lambda_0_0_0_0_prog =
            |      KotlinJvmBytecode.DialogScene_content_lambda_0_0_0_0_prog ∧
            |    RealJvmBytecode.DialogScene_content_lambda_0_0_0_prog =
            |      KotlinJvmBytecode.DialogScene_content_lambda_0_0_0_prog ∧
            |    RealJvmBytecode.DialogScene_content_lambda_0_0_prog =
            |      KotlinJvmBytecode.DialogScene_content_lambda_0_0_prog ∧
            |    RealJvmBytecode.DialogScene_clinit_prog =
            |      KotlinJvmBytecode.DialogScene_clinit_prog ∧
            |    (∃ endSt,
            |      Jvm.runJvmRes dialogSceneInitHooks 50 RealJvmBytecode.DialogScene_init_prog
            |        (initComposeState
            |          [(0, .heapRef addr0), (1, .str s.key), (2, .ext (.user (.scene s.wrappedScene))),
            |           (3, .ext (.user (.onBackFn s.onBackButtonPressed)))]
            |          default jh0) = some (.unit, endSt) ∧
            |      readDialogScene? endSt.jvmHeap addr0 =
            |        some (s, s.entries, s.previousEntries, s.overlaidEntries)) ∧
            |    (∃ endSt,
            |      Jvm.runJvmRes dialogSceneContentL1Hooks 80 RealJvmBytecode.DialogScene_content_lambda_0_prog
            |        (initComposeState [(0, .heapRef addr), (1, .ext .composer), (2, .i32 0)]
            |          sceneLambdaInitHeap jh) =
            |        some (.ext .unitObj, endSt) ∧
            |      endSt.heap.rootNodes = dialogSceneContentUi s.onBackButtonPressed s.wrappedScene.contentUi) := by
            |  have hInit : RealJvmBytecode.DialogScene_init_prog = KotlinJvmBytecode.DialogScene_init_prog := rfl
            |  have hContent : RealJvmBytecode.DialogScene_content_lambda_0_prog =
            |      KotlinJvmBytecode.DialogScene_content_lambda_0_prog := rfl
            |  rw [hInit, hContent]
            |  rcases dialogScene_content_lambdas_equiv s with ⟨_, _, _, hL0⟩
            |  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            |    rfl, rfl, rfl, rfl, dialogScene_init_equiv s, hL0⟩
        """.trimMargin()

        private val dialogSceneStrategyLeanBody = """
            |open UiMobile in
            |theorem real_dialogSceneStrategy_equiv
            |    (wrappedResult : Option SceneModel) (entries : List NavEntryModel) (onBack : String) :
            |    let (stratAddr, jh0) := allocDialogSceneStrategy {} wrappedResult
            |    let fuel := (wrappedResult.map (fun s => s.entries.length)).getD 0 * 40 + 80
            |    let st0 := initComposeState
            |      [(0, .heapRef stratAddr), (1, .ext (.user (.strategyScope onBack))),
            |       (2, .ext (.user (.entryList entries)))]
            |      default jh0
            |    RealJvmBytecode.DialogSceneStrategy_init_prog =
            |      KotlinJvmBytecode.DialogSceneStrategy_init_prog ∧
            |    RealJvmBytecode.DialogSceneStrategy_then_prog =
            |      KotlinJvmBytecode.DialogSceneStrategy_then_prog ∧
            |    RealJvmBytecode.DialogSceneStrategy_clinit_prog =
            |      KotlinJvmBytecode.DialogSceneStrategy_clinit_prog ∧
            |    match calculateDialogScene wrappedResult onBack with
            |    | .none =>
            |      ∃ endSt,
            |        Jvm.runJvmRes dialogSceneCopyHooks fuel
            |          RealJvmBytecode.DialogSceneStrategy_calculateScene_prog st0 =
            |          some (.null, endSt)
            |    | .wrapped ws =>
            |      ∃ endSt,
            |        Jvm.runJvmRes dialogSceneCopyHooks fuel
            |          RealJvmBytecode.DialogSceneStrategy_calculateScene_prog st0 =
            |          some (.ext (.user (.scene ws)), endSt)
            |    | .dialog ds =>
            |      ∃ dlgAddr endSt,
            |        Jvm.runJvmRes dialogSceneCopyHooks fuel
            |          RealJvmBytecode.DialogSceneStrategy_calculateScene_prog st0 =
            |          some (.heapRef dlgAddr, endSt) ∧
            |        readDialogScene? endSt.jvmHeap dlgAddr =
            |          some (ds, ds.entries, ds.previousEntries, ds.overlaidEntries) := by
            |  have hCalc : RealJvmBytecode.DialogSceneStrategy_calculateScene_prog =
            |      KotlinJvmBytecode.DialogSceneStrategy_calculateScene_prog := rfl
            |  rw [hCalc]
            |  exact ⟨rfl, rfl, rfl, dialogSceneStrategy_calculateScene_equiv wrappedResult entries onBack⟩
        """.trimMargin()

        private val listDetailPaneSceneLeanBody = """
            |open UiMobile in
            |theorem real_listDetailPaneScene_equiv
            |    (key onBack listCk detailCk listTag detailTag : String)
            |    (listDlg detailDlg listDetVis detailListVis : Option Bool)
            |    (showList showDetail : Bool) (prev : List NavEntryModel) :
            |    let listEntry : NavEntryModel := ⟨listCk, listDlg, some showList, listDetVis, listTag⟩
            |    let detailEntry : NavEntryModel := ⟨detailCk, detailDlg, detailListVis, some showDetail, detailTag⟩
            |    let s : ListDetailPaneSceneModel := ⟨key, listEntry, detailEntry, prev, onBack⟩
            |    let (addr0, jh0) := allocUninitListDetailPaneScene {}
            |    let (addr, jh) := allocListDetailPaneScene {} s
            |    RealJvmBytecode.ListDetailPaneScene_getKey_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_getKey_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_getListEntry_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_getListEntry_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_getDetailEntry_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_getDetailEntry_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_getPreviousEntries_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_getPreviousEntries_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_getOnBackButtonPressed_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_getOnBackButtonPressed_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_getEntries_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_getEntries_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_getContent_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_getContent_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_component1_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_component1_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_component2_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_component2_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_component3_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_component3_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_component4_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_component4_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_component5_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_component5_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_copy_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_copy_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_copy_default_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_copy_default_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_toString_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_toString_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_hashCode_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_hashCode_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_equals_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_equals_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_getMetadata_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_getMetadata_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_content_lambda_0_0_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_content_lambda_0_0_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_content_lambda_0_1_0_0_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_content_lambda_0_1_0_0_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_content_lambda_0_1_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_content_lambda_0_1_prog ∧
            |    RealJvmBytecode.ListDetailPaneScene_clinit_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_clinit_prog ∧
            |    (∃ endSt,
            |      Jvm.runJvmRes listDetailBaseHooks 60 RealJvmBytecode.ListDetailPaneScene_init_prog
            |        (initComposeState
            |          [(0, .heapRef addr0), (1, .str s.key), (2, .ext (.user (.navEntry s.listEntry))),
            |           (3, .ext (.user (.navEntry s.detailEntry))),
            |           (4, .ext (.user (.entryList s.previousEntries))),
            |           (5, .ext (.user (.onBackFn s.onBackButtonPressed)))]
            |          default jh0) = some (.unit, endSt) ∧
            |      readListDetailPaneScene? endSt.jvmHeap addr0 = some (s, s.entries)) ∧
            |    (∃ endSt,
            |      Jvm.runJvmRes listDetailContentL0Hooks 120 RealJvmBytecode.ListDetailPaneScene_content_lambda_0_prog
            |        (initComposeState [(0, .heapRef addr), (1, .ext .composer), (2, .i32 0)]
            |          listDetailLambdaInitHeap jh) =
            |        some (.ext .unitObj, endSt) ∧
            |      endSt.heap.rootNodes =
            |        listDetailPaneSceneContentUi showList showDetail onBack
            |          detailEntry.contentKey listEntry.contentUi detailEntry.contentUi) := by
            |  have hInit : RealJvmBytecode.ListDetailPaneScene_init_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_init_prog := rfl
            |  have hContent : RealJvmBytecode.ListDetailPaneScene_content_lambda_0_prog =
            |      KotlinJvmBytecode.ListDetailPaneScene_content_lambda_0_prog := rfl
            |  rw [hInit, hContent]
            |  rcases listDetailPaneScene_content_lambdas_equiv key onBack listCk detailCk listTag detailTag
            |    listDlg detailDlg listDetVis detailListVis showList showDetail prev with ⟨_, _, _, hL0⟩
            |  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            |    rfl, rfl, rfl, rfl, listDetailPaneScene_init_equiv _, hL0⟩
        """.trimMargin()

        private val listDetailSceneStrategyLeanBody = """
            |open UiMobile in
            |theorem real_listDetailSceneStrategy_equiv
            |    (entries : List NavEntryModel) (onBack : String) (hBound : entries.length < 2 ^ 31) :
            |    let (stratAddr, jh0) := allocListDetailSceneStrategy {}
            |    let st0 := initComposeState
            |      [(0, .heapRef stratAddr), (1, .ext (.user (.strategyScope onBack))),
            |       (2, .ext (.user (.entryList entries)))]
            |      default jh0
            |    RealJvmBytecode.ListDetailSceneStrategy_init_prog =
            |      KotlinJvmBytecode.ListDetailSceneStrategy_init_prog ∧
            |    RealJvmBytecode.ListDetailSceneStrategy_then_prog =
            |      KotlinJvmBytecode.ListDetailSceneStrategy_then_prog ∧
            |    RealJvmBytecode.ListDetailSceneStrategy_clinit_prog =
            |      KotlinJvmBytecode.ListDetailSceneStrategy_clinit_prog ∧
            |    match calculateListDetailScene entries onBack with
            |    | none =>
            |      ∃ endSt,
            |        Jvm.runJvmRes listDetailCopyHooks 150
            |          RealJvmBytecode.ListDetailSceneStrategy_calculateScene_prog st0 =
            |          some (.null, endSt)
            |    | some expected =>
            |      ∃ sceneAddr endSt,
            |        Jvm.runJvmRes listDetailCopyHooks 150
            |          RealJvmBytecode.ListDetailSceneStrategy_calculateScene_prog st0 =
            |          some (.heapRef sceneAddr, endSt) ∧
            |        readListDetailPaneScene? endSt.jvmHeap sceneAddr = some (expected, expected.entries) := by
            |  have hCalc : RealJvmBytecode.ListDetailSceneStrategy_calculateScene_prog =
            |      KotlinJvmBytecode.ListDetailSceneStrategy_calculateScene_prog := rfl
            |  rw [hCalc]
            |  exact ⟨rfl, rfl, rfl, listDetailSceneStrategy_calculateScene_equiv entries onBack hBound⟩
        """.trimMargin()

        private val singletonsSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-mobile",
            classResourcePath =
            "com/alexvanyo/composelife/ui/mobile/component/ComposableSingletons\$ListDetailSceneStrategyKt.class",
            realBytecodeNamespace = "UiMobile.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "ComposableSingletons_ListDetailSceneStrategyKt_init_prog",
                "ComposableSingletons_ListDetailSceneStrategyKt_getLambda__1588483373_ComposeLife_ui_mobile_prog",
                "ComposableSingletons_ListDetailSceneStrategyKt__get_lambda__1588483373__lambda_0_prog",
                "ComposableSingletons_ListDetailSceneStrategyKt_clinit_prog",
            ),
            defaultImports = sceneImports,
            defaultOpens = sceneOpens,
        )

        private val dialogSceneSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-mobile",
            classResourcePath = "com/alexvanyo/composelife/ui/mobile/component/DialogScene.class",
            realBytecodeNamespace = "UiMobile.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "DialogScene_init_prog",
                "DialogScene_getKey_prog",
                "DialogScene_getWrappedScene_prog",
                "DialogScene_getOnBackButtonPressed_prog",
                "DialogScene_getEntries_prog",
                "DialogScene_getPreviousEntries_prog",
                "DialogScene_getOverlaidEntries_prog",
                "DialogScene_getContent_prog",
                "DialogScene_component1_prog",
                "DialogScene_component2_prog",
                "DialogScene_component3_prog",
                "DialogScene_copy_prog",
                "DialogScene_copy_default_prog",
                "DialogScene_toString_prog",
                "DialogScene_hashCode_prog",
                "DialogScene_equals_prog",
                "DialogScene_onRemove_prog",
                "DialogScene_getMetadata_prog",
                "DialogScene_content_lambda_0_0_0_0_prog",
                "DialogScene_content_lambda_0_0_0_prog",
                "DialogScene_content_lambda_0_0_prog",
                "DialogScene_content_lambda_0_prog",
                "DialogScene_clinit_prog",
            ),
            defaultImports = sceneImports,
            defaultOpens = sceneOpens,
        )

        private val dialogSceneStrategySpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-mobile",
            classResourcePath = "com/alexvanyo/composelife/ui/mobile/component/DialogSceneStrategy.class",
            realBytecodeNamespace = "UiMobile.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "DialogSceneStrategy_init_prog",
                "DialogSceneStrategy_calculateScene_prog",
                "DialogSceneStrategy_then_prog",
                "DialogSceneStrategy_clinit_prog",
            ),
            defaultImports = sceneImports,
            defaultOpens = sceneOpens,
        )

        private val listDetailPaneSceneSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-mobile",
            classResourcePath = "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScene.class",
            realBytecodeNamespace = "UiMobile.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "ListDetailPaneScene_init_prog",
                "ListDetailPaneScene_getKey_prog",
                "ListDetailPaneScene_getListEntry_prog",
                "ListDetailPaneScene_getDetailEntry_prog",
                "ListDetailPaneScene_getPreviousEntries_prog",
                "ListDetailPaneScene_getOnBackButtonPressed_prog",
                "ListDetailPaneScene_getEntries_prog",
                "ListDetailPaneScene_getContent_prog",
                "ListDetailPaneScene_component1_prog",
                "ListDetailPaneScene_component2_prog",
                "ListDetailPaneScene_component3_prog",
                "ListDetailPaneScene_component4_prog",
                "ListDetailPaneScene_component5_prog",
                "ListDetailPaneScene_copy_prog",
                "ListDetailPaneScene_copy_default_prog",
                "ListDetailPaneScene_toString_prog",
                "ListDetailPaneScene_hashCode_prog",
                "ListDetailPaneScene_equals_prog",
                "ListDetailPaneScene_getMetadata_prog",
                "ListDetailPaneScene_content_lambda_0_0_prog",
                "ListDetailPaneScene_content_lambda_0_1_0_0_prog",
                "ListDetailPaneScene_content_lambda_0_1_prog",
                "ListDetailPaneScene_content_lambda_0_prog",
                "ListDetailPaneScene_clinit_prog",
            ),
            defaultImports = sceneImports,
            defaultOpens = sceneOpens,
        )

        private val listDetailSceneStrategySpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-mobile",
            classResourcePath = "com/alexvanyo/composelife/ui/mobile/component/ListDetailSceneStrategy.class",
            realBytecodeNamespace = "UiMobile.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "ListDetailSceneStrategy_init_prog",
                "ListDetailSceneStrategy_calculateScene_prog",
                "ListDetailSceneStrategy_then_prog",
                "ListDetailSceneStrategy_clinit_prog",
            ),
            defaultImports = sceneImports,
            defaultOpens = sceneOpens,
        )
    }
}

private val SINGLETONS_LEAN_BODY = """
|open UiMobile in
|theorem real_composableSingletons_listDetail_equiv (detailEntry : NavEntryModel) :
|    RealJvmBytecode.ComposableSingletons_ListDetailSceneStrategyKt_init_prog =
|      KotlinJvmBytecode.ComposableSingletons_ListDetailSceneStrategyKt_init_prog ∧
|    RealJvmBytecode.ComposableSingletons_ListDetailSceneStrategyKt_clinit_prog =
|      KotlinJvmBytecode.ComposableSingletons_ListDetailSceneStrategyKt_clinit_prog ∧
|  RealJvmBytecode.ComposableSingletons_ListDetailSceneStrategyKt_getLambda__1588483373_ComposeLife_ui_mobile_prog =
|  KotlinJvmBytecode.ComposableSingletons_ListDetailSceneStrategyKt_getLambda__1588483373_ComposeLife_ui_mobile_prog ∧
|    (∃ endSt,
|      Jvm.runJvmRes listDetailBaseHooks 80
|        RealJvmBytecode.ComposableSingletons_ListDetailSceneStrategyKt__get_lambda__1588483373__lambda_0_prog
|        (initComposeState [(0, .ext (.user (.navEntry detailEntry))), (1, .ext .composer), (2, .i32 0)]
|          sceneLambdaInitHeap) =
|        some (.ext .unitObj, endSt) ∧
|      endSt.heap.rootNodes = detailEntry.contentUi) := by
|  have hLam :
|      RealJvmBytecode.ComposableSingletons_ListDetailSceneStrategyKt__get_lambda__1588483373__lambda_0_prog =
|      KotlinJvmBytecode.ComposableSingletons_ListDetailSceneStrategyKt__get_lambda__1588483373__lambda_0_prog := rfl
|  rw [hLam]
|  rcases composableSingletons_listDetail_equiv detailEntry with ⟨_, _, _, _, hRun⟩
|  exact ⟨rfl, rfl, rfl, hRun⟩
""".trimMargin()

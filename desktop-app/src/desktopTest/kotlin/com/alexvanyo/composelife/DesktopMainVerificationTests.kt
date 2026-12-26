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

package com.alexvanyo.composelife

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.JvmClosedWorldInterfaceAuditor
import com.alexvanyo.composelife.lean.verifyTheorem
import java.io.File
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `:desktop-app`'s `Main.kt` entry point and Layer-5
 * `NavigationEventDispatcher(onBackCompletedFallback = { currentExitApplication() })` closure by
 * lifting live compiled `.class` bytecode into Lean 4 and checking against `RealJvmBytecode`.
 */
class DesktopMainVerificationTests {
    @Test
    fun desktopMain_layer5_exit_fallback_and_entry_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_desktop_main_layer5_exit_equiv",
            leanBody = """
                |theorem real_desktop_main_layer5_exit_equiv (scopeId : Nat) (h : DesktopHostState) :
                |    (let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast
                |        (.instance dmClsExitAppRef [("receiver", .ext (.applicationScope scopeId))])).2
                |      ∃ endSt,
                |        Jvm.runJvmRes dmHooks 20
                |          DesktopApp.RealJvmBytecode.$EXIT_INVOKE_PROG
                |          (dmInit [(0, .heapRef 0)] jh0 { host := h }) =
                |          some (.unit, endSt) ∧
                |        endSt.heap.host = desktopExitApplication h ∧
                |        endSt.heap.host.exited = true) ∧
                |    (let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast
                |        (.instance dmClsExitAppRef [("receiver", .ext (.applicationScope scopeId))])).2
                |      ∃ endSt,
                |        Jvm.runJvmRes dmHooks 20
                |          DesktopApp.RealJvmBytecode.$FALLBACK_LAMBDA_PROG
                |          (dmInit [(0, .ext (.stateOfRef 0))] jh0 { host := h }) =
                |          some (.unit, endSt) ∧
                |        endSt.heap.host = desktopExitApplication h ∧
                |        endSt.heap.host.exited = true) := by
                |  have heqExit :
                |      DesktopApp.RealJvmBytecode.$EXIT_INVOKE_PROG =
                |      DesktopApp.KotlinJvmBytecode.$EXIT_INVOKE_PROG := rfl
                |  have heqFallback :
                |      DesktopApp.RealJvmBytecode.$FALLBACK_LAMBDA_PROG =
                |      DesktopApp.KotlinJvmBytecode.$FALLBACK_LAMBDA_PROG := rfl
                |  have heqMain :
                |      DesktopApp.RealJvmBytecode.MainKt_main_prog =
                |      DesktopApp.KotlinJvmBytecode.MainKt_main_prog := rfl
                |  have _ := heqMain
                |  rw [heqExit, heqFallback]
                |  exact ⟨currentExitApplication_2_1_invoke_equiv scopeId h,
                |    navigationEventDispatcherOwner_1_1_fallback_lambda_equiv scopeId h⟩
            """.trimMargin(),
        )
    }

    @Test
    fun desktopApp_allAppAndUiScopeUpdatables_haveUpdateCalled_bytecode_equiv() {
        val eqChecks = (
            listOf(
                "MainKt_main_prog",
                LAMBDA_0_PROG,
                LAMBDA_0_HANDLERS,
                LAMBDA_0_5_1_0_PROG,
            ) + UPDATABLE_COROUTINE_PROGS
            ).joinToString("\n") { prog ->
            "  have _ : DesktopApp.RealJvmBytecode.$prog =\n" +
                "      DesktopApp.KotlinJvmBytecode.$prog := rfl"
        }
        updatablesSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_desktop_app_all_updatables_called_metro_equiv",
            leanBody = """
                |inductive MetroUpdExt where
                |  | traceCtx
                |  | provider (id : Nat)
                |  | setFactoryBuilder
                |  | setFactory (ids : List Nat)
                |  | updatablesSet (ids : List Nat)
                |
                |structure MetroUpdHeap where
                |  builderProviders : List Nat := []
                |  deriving Inhabited
                |
                |private def metroUpdIsSubtypeOf (sub sup : String) : Bool :=
                |  match sup with
                |  | "java/lang/Object" => true
                |  | "dev/zacsweers/metro/Provider" =>
                |    sub == "dev/zacsweers/metro/trace/internal/TracedProvider"
                |  | _ => sub == sup
                |
                |private def metroUpdExtCheckCast (cls : String) (ext : MetroUpdExt) :
                |    Option (Jvm.JvmVal MetroUpdExt) :=
                |  match cls, ext with
                |  | "java/lang/Object", _ => some (.ext ext)
                |  | "dev/zacsweers/metro/Provider", .setFactory _ => some (.ext ext)
                |  | "java/util/Set", .updatablesSet _ => some (.ext ext)
                |  | _, _ => none
                |
                |private def metroUpdStepNewClass
                |    (st : Jvm.JvmState MetroUpdExt MetroUpdHeap) (cls : String) :
                |    Option (Jvm.JvmState MetroUpdExt MetroUpdHeap) ⊕
                |      Option (Jvm.JvmVal MetroUpdExt) :=
                |  let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
                |  .inl (some { st with
                |    pc := st.pc + 1
                |    stack := .heapRef addr :: st.stack
                |    jvmHeap := jh' })
                |
                |private def metroUpdStepInvokeStatic
                |    (st : Jvm.JvmState MetroUpdExt MetroUpdHeap)
                |    (cls method _desc : String) :
                |    Option (Jvm.JvmState MetroUpdExt MetroUpdHeap) ⊕
                |      Option (Jvm.JvmVal MetroUpdExt) :=
                |  match cls, method, st.stack with
                |  | "dev/zacsweers/metro/internal/SetFactory", "builder",
                |      .i32 _ :: .i32 _ :: rest =>
                |    .inl (some { st with
                |      pc := st.pc + 1
                |      stack := .ext .setFactoryBuilder :: rest
                |      heap := { st.heap with builderProviders := [] } })
                |  | "dev/zacsweers/metro/internal/SetFactory", "empty", rest =>
                |    .inl (some { st with
                |      pc := st.pc + 1
                |      stack := .ext (.setFactory []) :: rest })
                |  | _, _, _ => .inr none
                |
                |private def metroUpdStepInvokeVirtual
                |    (st : Jvm.JvmState MetroUpdExt MetroUpdHeap)
                |    (cls method _desc : String) :
                |    Option (Jvm.JvmState MetroUpdExt MetroUpdHeap) ⊕
                |      Option (Jvm.JvmVal MetroUpdExt) :=
                |  match cls, method, st.stack with
                |  | "dev/zacsweers/metro/trace/internal/MetroTraceContext", "instant",
                |      _ :: _ :: _ :: _ :: _ :: _ :: .ext .traceCtx :: rest =>
                |    .inl (some { st with pc := st.pc + 1, stack := rest })
                |  | "dev/zacsweers/metro/internal/SetFactory${'$'}Builder", "addProvider",
                |      .ext (.provider id) :: .ext .setFactoryBuilder :: rest =>
                |    .inl (some { st with
                |      pc := st.pc + 1
                |      stack := .ext .setFactoryBuilder :: rest
                |      heap := { st.heap with
                |        builderProviders := st.heap.builderProviders ++ [id] } })
                |  | "dev/zacsweers/metro/internal/SetFactory${'$'}Builder", "build",
                |      .ext .setFactoryBuilder :: rest =>
                |    .inl (some { st with
                |      pc := st.pc + 1
                |      stack := .ext (.setFactory st.heap.builderProviders) :: rest })
                |  | _, _, _ => .inr none
                |
                |private def metroUpdStepInvokeSpecial
                |    (st : Jvm.JvmState MetroUpdExt MetroUpdHeap)
                |    (cls method _desc : String) :
                |    Option (Jvm.JvmState MetroUpdExt MetroUpdHeap) ⊕
                |      Option (Jvm.JvmVal MetroUpdExt) :=
                |  match cls, method, st.stack with
                |  | "dev/zacsweers/metro/trace/internal/TracedProvider", "<init>",
                |      delegate :: _ :: _ :: _ :: _ :: .heapRef addr :: rest =>
                |    let jh' := st.jvmHeap.writeField addr "delegate" delegate
                |    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
                |  | _, _, _ => .inr none
                |
                |private def metroUpdStepInvokeInterface
                |    (st : Jvm.JvmState MetroUpdExt MetroUpdHeap)
                |    (cls method _desc : String) :
                |    Option (Jvm.JvmState MetroUpdExt MetroUpdHeap) ⊕
                |      Option (Jvm.JvmVal MetroUpdExt) :=
                |  match cls, method, st.stack with
                |  | "dev/zacsweers/metro/Provider", "invoke", .heapRef addr :: rest =>
                |    match st.jvmHeap.get? addr with
                |    | some (.instance _ fields) =>
                |      match fields.find? (fun p => p.1 == "delegate") with
                |      | some (_, .ext (.setFactory ids)) =>
                |        .inl (some { st with
                |          pc := st.pc + 1
                |          stack := .ext (.updatablesSet ids) :: rest })
                |      | _ => .inl none
                |    | _ => .inl none
                |  | _, _, _ => .inr none
                |
                |private def metroUpdHooks : Jvm.JvmHooks MetroUpdExt MetroUpdHeap where
                |  stepNewClass := metroUpdStepNewClass
                |  checkCast := Jvm.defaultCheckCast metroUpdExtCheckCast
                |  isSubtypeOf := metroUpdIsSubtypeOf
                |  stepInvokeStatic := metroUpdStepInvokeStatic
                |  stepInvokeVirtual := metroUpdStepInvokeVirtual
                |  stepInvokeSpecial := metroUpdStepInvokeSpecial
                |  stepInvokeInterface := metroUpdStepInvokeInterface
                |
                |local instance : Jvm.HasDefaultIsZero metroUpdHooks := ⟨rfl⟩
                |
                |theorem real_desktop_app_all_updatables_called_metro_equiv
                |    (idPrefs idDiskCache idPatternRepo idDataStore : Nat)
                |    (uiUpds : List Nat)
                |    (scopeId appGraphId wsId storeId cbId : Nat)
                |    (winSz : UInt64)
                |    (prefsRes : ResourceState.Model.ResourceState
                |      Preferences.Model.LoadedPreferencesModel)
                |    (systemDark traceEnabled : Bool) :
                |    let metroAppUpds : List Nat :=
                |      [idPrefs, idDiskCache, idPatternRepo, idDataStore]
                |    let appGraphJh := (({} : Jvm.JvmHeap MetroUpdExt).allocFast
                |      (.instance "com/alexvanyo/composelife/DesktopApplicationGraph${'$'}Impl" [
                |        ("metroTraceContext", .ext .traceCtx),
                |        ("defaultComposeLifePreferencesProvider", .ext (.provider idPrefs)),
                |        ("providesDiskCacheShutdownIntoUpdatableProvider",
                |          .ext (.provider idDiskCache)),
                |        ("patternCollectionRepositoryImplProvider",
                |          .ext (.provider idPatternRepo)),
                |        ("okioDiskPreferencesDataStoreProvider",
                |          .ext (.provider idDataStore))
                |      ])).2
                |    let uiGraphJh := (({} : Jvm.JvmHeap MetroUpdExt).allocFast
                |      (.instance
                |        "com/alexvanyo/composelife/DesktopApplicationGraph${'$'}Impl${'$'}DesktopUiGraphImpl"
                |        [("metroTraceContext", .ext .traceCtx)])).2
                |    (∃ endMetroApp,
                |      Jvm.runJvmRes metroUpdHooks 60
                |        DesktopApp.RealJvmBytecode.$METRO_GET_APP_UPDATABLES_PROG
                |        (Jvm.initJvmState [(0, .heapRef 0)] .null {} appGraphJh) =
                |        some (.ext (.updatablesSet metroAppUpds), endMetroApp)) ∧
                |    (∃ endMetroUi,
                |      Jvm.runJvmRes metroUpdHooks 30
                |        DesktopApp.RealJvmBytecode.$METRO_GET_UI_UPDATABLES_PROG
                |        (Jvm.initJvmState [(0, .heapRef 0)] .null {} uiGraphJh) =
                |        some (.ext (.updatablesSet []), endMetroUi)) ∧
                |    (∃ stMain,
                |      Jvm.runJvmRes (updAllHooks 0) 25
                |        DesktopApp.RealJvmBytecode.MainKt_main_prog (updAllInit []) =
                |        some (.unit, stMain) ∧
                |      stMain.heap.applicationLaunched =
                |        some (0, .ext (.composableLambda 3133588036 false .appEntry), 1)) ∧
                |    (∃ stApp,
                |      Jvm.runJvmResWithHandlers (updAllHooks metroAppUpds.length)
                |        DesktopApp.RealJvmBytecode.$LAMBDA_0_HANDLERS
                |        (fun _ _ => none) 500
                |        DesktopApp.RealJvmBytecode.$LAMBDA_0_PROG
                |        (updAllInit [(0, .ext (.applicationScope scopeId)),
                |          (1, .ext .composer), (2, .i32 0)] {}
                |          { appUpdatables := metroAppUpds
                |            traceEnabled := traceEnabled
                |            initialAppGraphId := appGraphId
                |            initialWindowStateId := wsId
                |            initialWindowSize := winSz
                |            initialRetainedStoreId := storeId }) =
                |        some (.returned .unit, stApp) ∧
                |      stApp.heap.updatedAppUpdatables = metroAppUpds ∧
                |      idPrefs ∈ stApp.heap.updatedAppUpdatables ∧
                |      idDiskCache ∈ stApp.heap.updatedAppUpdatables ∧
                |      idPatternRepo ∈ stApp.heap.updatedAppUpdatables ∧
                |      idDataStore ∈ stApp.heap.updatedAppUpdatables) ∧
                |    (∃ stMetroUi,
                |      Jvm.runJvmRes (updAllHooks 0) 300
                |        DesktopApp.RealJvmBytecode.$LAMBDA_0_5_1_0_PROG
                |        (updAllInit [(0, .ext (.applicationGraph appGraphId)),
                |          (1, .ext (.windowState wsId winSz)),
                |          (2, .ext .composer), (3, .i32 0)] {}
                |          { uiUpdatables := []
                |            prefsRes := prefsRes
                |            systemDark := systemDark
                |            clipboardId := cbId }) =
                |        some (.unit, stMetroUi) ∧
                |      stMetroUi.heap.updatedUiUpdatables = []) ∧
                |    (∃ stUi,
                |      Jvm.runJvmRes (updAllHooks uiUpds.length) 300
                |        DesktopApp.RealJvmBytecode.$LAMBDA_0_5_1_0_PROG
                |        (updAllInit [(0, .ext (.applicationGraph appGraphId)),
                |          (1, .ext (.windowState wsId winSz)),
                |          (2, .ext .composer), (3, .i32 0)] {}
                |          { uiUpdatables := uiUpds
                |            prefsRes := prefsRes
                |            systemDark := systemDark
                |            clipboardId := cbId }) =
                |        some (.unit, stUi) ∧
                |      stUi.heap.updatedUiUpdatables = uiUpds ∧
                |      ∀ uid ∈ uiUpds, uid ∈ stUi.heap.updatedUiUpdatables) := by
                |$eqChecks
                |  have hMetroApp :
                |      ∃ endMetroApp,
                |        Jvm.runJvmRes metroUpdHooks 60
                |          DesktopApp.RealJvmBytecode.$METRO_GET_APP_UPDATABLES_PROG
                |          (Jvm.initJvmState [(0, .heapRef 0)] .null {}
                |            (({} : Jvm.JvmHeap MetroUpdExt).allocFast
                |              (.instance
                |                "com/alexvanyo/composelife/DesktopApplicationGraph${'$'}Impl" [
                |                ("metroTraceContext", .ext .traceCtx),
                |                ("defaultComposeLifePreferencesProvider",
                |                  .ext (.provider idPrefs)),
                |                ("providesDiskCacheShutdownIntoUpdatableProvider",
                |                  .ext (.provider idDiskCache)),
                |                ("patternCollectionRepositoryImplProvider",
                |                  .ext (.provider idPatternRepo)),
                |                ("okioDiskPreferencesDataStoreProvider",
                |                  .ext (.provider idDataStore))
                |              ])).2) =
                |          some (.ext (.updatablesSet
                |            [idPrefs, idDiskCache, idPatternRepo, idDataStore]),
                |            endMetroApp) := by
                |    jvm_prove
                |  have hMetroUi :
                |      ∃ endMetroUi,
                |        Jvm.runJvmRes metroUpdHooks 30
                |          DesktopApp.RealJvmBytecode.$METRO_GET_UI_UPDATABLES_PROG
                |          (Jvm.initJvmState [(0, .heapRef 0)] .null {}
                |            (({} : Jvm.JvmHeap MetroUpdExt).allocFast
                |              (.instance
                |                "com/alexvanyo/composelife/DesktopApplicationGraph${'$'}Impl${'$'}DesktopUiGraphImpl"
                |                [("metroTraceContext", .ext .traceCtx)])).2) =
                |          some (.ext (.updatablesSet []), endMetroUi) := by
                |    jvm_prove
                |  have heqMain :
                |      DesktopApp.RealJvmBytecode.MainKt_main_prog =
                |      DesktopApp.KotlinJvmBytecode.MainKt_main_prog := rfl
                |  have heqL0 :
                |      DesktopApp.RealJvmBytecode.$LAMBDA_0_PROG =
                |      DesktopApp.KotlinJvmBytecode.$LAMBDA_0_PROG := rfl
                |  have heqL0H :
                |      DesktopApp.RealJvmBytecode.$LAMBDA_0_HANDLERS =
                |      DesktopApp.KotlinJvmBytecode.$LAMBDA_0_HANDLERS := rfl
                |  have heqL5 :
                |      DesktopApp.RealJvmBytecode.$LAMBDA_0_5_1_0_PROG =
                |      DesktopApp.KotlinJvmBytecode.$LAMBDA_0_5_1_0_PROG := rfl
                |  obtain ⟨hMain, hApp, hUi⟩ :=
                |    all_app_and_ui_scope_updatables_have_update_called
                |      [idPrefs, idDiskCache, idPatternRepo, idDataStore] uiUpds
                |      scopeId appGraphId wsId storeId cbId winSz prefsRes systemDark traceEnabled
                |  obtain ⟨stApp, hAppRun, hAppEq, _⟩ := hApp
                |  obtain ⟨stMetroUi, hMetroUiRun, hMetroUiEq, _⟩ :=
                |    all_ui_scope_updatables_have_update_called
                |      [] appGraphId wsId cbId winSz prefsRes systemDark
                |  refine ⟨hMetroApp, hMetroUi, ?_, ?_, ?_, ?_⟩
                |  · rw [heqMain]; exact hMain
                |  · rw [heqL0, heqL0H]
                |    refine ⟨stApp, hAppRun, hAppEq, ?_, ?_, ?_, ?_⟩ <;>
                |      simp [hAppEq]
                |  · rw [heqL5]; exact ⟨stMetroUi, hMetroUiRun, hMetroUiEq⟩
                |  · rw [heqL5]; exact hUi
            """.trimMargin(),
        )
    }

    @Test
    fun desktopApp_closedWorldInterfaces_matchRuntimeClasspath() {
        val cwd = File(System.getProperty("user.dir"))
        val repoRoot = if (File(cwd, "desktop-app/lean").isDirectory) cwd else cwd.parentFile
        val manifestFile = File(repoRoot, "desktop-app/lean/ComposeLife/DesktopApp/ClosedWorld.lean")
        JvmClosedWorldInterfaceAuditor.auditClosedWorldInterfaces(
            manifestFile = manifestFile,
            repoRoot = repoRoot,
        )
    }

    companion object {
        private const val LAMBDA_PREFIX =
            "ComposableSingletons_MainKt_lambda__1161379260_1"
        private const val EXIT_INVOKE_PROG =
            "${LAMBDA_PREFIX}_currentExitApplication_2_1_invoke_prog"
        private const val FALLBACK_LAMBDA_PROG =
            "${LAMBDA_PREFIX}_3_navigationEventDispatcherOwner_1_1_navigationEventDispatcher_lambda_0_prog"

        private const val CLASS_PREFIX =
            "com/alexvanyo/composelife/ComposableSingletons\$MainKt\$lambda\$-1161379260\$1"

        private const val LAMBDA_0_PROG =
            "ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog"
        private const val LAMBDA_0_HANDLERS =
            "ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers"
        private const val LAMBDA_0_5_1_0_PROG =
            "ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_prog"
        private const val METRO_GET_APP_UPDATABLES_PROG =
            "DesktopApplicationGraph_Impl_getAppUpdatables_prog"
        private const val METRO_GET_UI_UPDATABLES_PROG =
            "DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getUiUpdatables_prog"

        private val UPDATABLE_COROUTINE_PROGS = listOf(
            "2_1",
            "2_1_1",
            "2_1_1_1_1",
            "3_1_1_2_1",
            "3_1_1_2_1_1",
            "3_1_1_2_1_1_1_1",
        ).flatMap { suffix ->
            listOf("init", "create", "invoke", "invoke_1", "invokeSuspend").map { method ->
                "${LAMBDA_PREFIX}_${suffix}_${method}_prog"
            }
        }

        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "desktop-app",
            classResourcePath = "com/alexvanyo/composelife/MainKt.class",
            extraClassResourcePaths = listOf(
                "$CLASS_PREFIX\$currentExitApplication\$2\$1.class",
                "$CLASS_PREFIX\$3\$navigationEventDispatcherOwner\$1\$1.class",
            ),
            realBytecodeNamespace = "DesktopApp.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "MainKt_main_prog",
                EXIT_INVOKE_PROG,
                FALLBACK_LAMBDA_PROG,
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "KotlinJvmBytecode",
                "ComposeLife.DesktopApp.Model",
                "theorems.DesktopMainModelTheorems",
                "proofs.KotlinJvmEquiv.DesktopMainEquiv",
            ),
            defaultOpens = listOf(
                "ComposeLife.DesktopApp.Model",
                "DesktopApp.KotlinJvmVerification",
            ),
        )

        private val updatablesSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "desktop-app",
            classResourcePath = "com/alexvanyo/composelife/MainKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/ComposableSingletons\$MainKt.class",
                "$CLASS_PREFIX\$2\$1.class",
                "$CLASS_PREFIX\$2\$1\$1.class",
                "$CLASS_PREFIX\$2\$1\$1\$1\$1.class",
                "$CLASS_PREFIX\$3\$1\$1\$2\$1.class",
                "$CLASS_PREFIX\$3\$1\$1\$2\$1\$1.class",
                "$CLASS_PREFIX\$3\$1\$1\$2\$1\$1\$1\$1.class",
                "com/alexvanyo/composelife/DesktopApplicationGraph\$Impl.class",
                "com/alexvanyo/composelife/DesktopApplicationGraph\$Impl\$DesktopUiGraphImpl.class",
            ),
            realBytecodeNamespace = "DesktopApp.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "MainKt_main_prog",
                LAMBDA_0_PROG,
                LAMBDA_0_5_1_0_PROG,
                METRO_GET_APP_UPDATABLES_PROG,
                METRO_GET_UI_UPDATABLES_PROG,
            ) + UPDATABLE_COROUTINE_PROGS,
            defaultImports = listOf(
                "Jvm.Semantics",
                "Jvm.Proofs",
                "Jvm.Tactics",
                "KotlinJvmBytecode",
                "ComposeLife.DesktopApp.Model",
                "proofs.KotlinJvmEquiv.DesktopUpdatablesAllCalled",
            ),
            defaultOpens = listOf(
                "ComposeLife.DesktopApp.Model",
                "DesktopApp.KotlinJvmVerification",
            ),
        )
    }
}

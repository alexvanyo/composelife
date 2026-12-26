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

package com.alexvanyo.composelife.navigation

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying all Wave 2 Navigation3 decorator and `DecoratedNavEntries` classes by
 * lifting ALL 10 live compiled `.class` files into Lean 4 and asserting identity with
 * `Navigation.KotlinJvmBytecode` plus live bytecode equivalence theorems.
 */
class NavEntryDecoratorsVerificationTests {
    @Test
    fun navEntryDecorators_and_decoratedNavEntries_bytecode_equiv() {
        val equalityGoals = allDecoratorProgs.joinToString(" ∧\n    ") { prog ->
            "Navigation.RealJvmBytecode.$prog = Navigation.KotlinJvmBytecode.$prog"
        }
        val equalityProofs = allDecoratorProgs.joinToString(", ") { "rfl" }
        val bsLam1 = "BackStackAwareLifecycleNavEntryDecoratorKt_" +
            "rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_prog"
        val ssOnPop = "SceneSetupNavEntryDecorator__init__lambda_0_prog"
        val retOnPop = "RetainedValuesStoreNavEntryDecorator__init__lambda_0_prog"
        val getNavEntry = "DecoratedNavEntriesKt_getNavigationEntry_prog"
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_navEntryDecorators_bytecode_equiv",
            leanBody = """
                |theorem real_navEntryDecorators_bytecode_equiv
                |    (slots reg : List (Nat × Nat)) (xs : List (Nat × Nat))
                |    (eid ck compId targetEid : Nat) (md : List (String × Nat)) (hp : DecHeap)
                |    (hmd : assocLookup md navKeyMetadataKey = some targetEid) :
                |    $equalityGoals ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes decBaseHooks 20 Navigation.RealJvmBytecode.$ssOnPop
                |        (initDecJvmState [(0, .ext (.slotMapRef 0)), (1, .ext (.keyVal ck))]
                |          { hp with slotMaps := #[slots] } {}) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.slotMaps[0]? = some (sceneSetupOnPop slots ck)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes decoratorsHooks (18 * xs.length + 110) Navigation.RealJvmBytecode.$bsLam1
                |        (initDecJvmState
                |          [(0, .ext (.stateObj xs)), (1, .ext (.navEntry eid (.key ck) [])),
                |           (2, .ext (.composer compId)), (3, .i32 0)]
                |          { hp with shouldExecute := true, changedFlag := false, iters := #[] } {}) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.lastMaxLifecycle = some (backStackMaxLifecycle (xs.map Prod.snd) ck) ∧
                |      endSt.heap.lastProvidedLifecycle = some (backStackMaxLifecycle (xs.map Prod.snd) ck) ∧
                |      endSt.heap.contentRendered = some eid) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes decBaseHooks 15 Navigation.RealJvmBytecode.$retOnPop
                |        (initDecJvmState [(0, .ext (.registryRef 0)), (1, .ext (.keyVal ck))]
                |          { hp with registries := #[reg] } {}) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.registries[0]? = some (retainedValuesOnPop reg ck)) ∧
                |    Jvm.runJvm decBaseHooks 20 Navigation.RealJvmBytecode.$getNavEntry
                |      (initDecJvmState [(0, .ext (.navEntry eid (.uuid ck) md))] hp {}) =
                |      some (.ext (.backstackEntry targetEid)) := by
                |  have heq1 : Navigation.RealJvmBytecode.$ssOnPop =
                |      Navigation.KotlinJvmBytecode.$ssOnPop := rfl
                |  have heq2 : Navigation.RealJvmBytecode.$bsLam1 =
                |      Navigation.KotlinJvmBytecode.$bsLam1 := rfl
                |  have heq3 : Navigation.RealJvmBytecode.$retOnPop =
                |      Navigation.KotlinJvmBytecode.$retOnPop := rfl
                |  have heq4 : Navigation.RealJvmBytecode.$getNavEntry =
                |      Navigation.KotlinJvmBytecode.$getNavEntry := rfl
                |  rw [heq1, heq2, heq3, heq4]
                |  exact ⟨$equalityProofs,
                |    sceneSetupNavEntryDecorator_onPop_equiv slots ck hp,
                |    backStackAwareLifecycle_lambda1_equiv xs eid ck compId hp,
                |    retainedValuesStoreNavEntryDecorator_onPop_equiv reg ck hp,
                |    decoratedNavEntries_getNavigationEntry_equiv eid ck md targetEid hp hmd⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val allDecoratorProgs = listOf(
            "BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_prog",
            "BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_0_prog",
            "BackStackAwareLifecycleNavEntryDecoratorKt_" +
                "rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_1_prog",
            "BackStackAwareLifecycleNavEntryDecoratorKt_rememberBackStackAwareLifecycleNavEntryDecorator_lambda_1_prog",
            "ComposableSingletons_SceneSetupNavEntryDecoratorKt_init_prog",
            "ComposableSingletons_SceneSetupNavEntryDecoratorKt_getLambda_1959066646_ComposeLife_navigation_prog",
            "ComposableSingletons_SceneSetupNavEntryDecoratorKt__get_lambda_1959066646__lambda_0_prog",
            "ComposableSingletons_SceneSetupNavEntryDecoratorKt_clinit_prog",
            "ComposableSingletons_SharedEntryInSceneNavEntryDecoratorKt_init_prog",
            "ComposableSingletons_SharedEntryInSceneNavEntryDecoratorKt_" +
                "getLambda__252068992_ComposeLife_navigation_prog",
            "ComposableSingletons_SharedEntryInSceneNavEntryDecoratorKt__get_lambda__252068992__lambda_0_prog",
            "ComposableSingletons_SharedEntryInSceneNavEntryDecoratorKt_clinit_prog",
            "SceneSetupNavEntryDecorator_init_prog",
            "SceneSetupNavEntryDecorator_init_1_prog",
            "SceneSetupNavEntryDecorator_getMovableContentMap_prog",
            "SceneSetupNavEntryDecorator_init_2_prog",
            "SceneSetupNavEntryDecorator__init__lambda_0_prog",
            "SceneSetupNavEntryDecorator__init__lambda_1_1_prog",
            "SceneSetupNavEntryDecorator__init__lambda_1_prog",
            "SceneSetupNavEntryDecorator_clinit_prog",
            "SceneSetupNavEntryDecoratorKt_rememberSceneSetupNavEntryDecorator_prog",
            "SceneSetupNavEntryDecoratorKt_getLocalEntriesToExcludeFromCurrentScene_prog",
            "SceneSetupNavEntryDecoratorKt_LocalEntriesToExcludeFromCurrentScene_lambda_0_prog",
            "SceneSetupNavEntryDecoratorKt_clinit_prog",
            "SharedEntryInSceneNavEntryDecorator_init_prog",
            "SharedEntryInSceneNavEntryDecorator_clinit_prog",
            "SharedEntryInSceneNavEntryDecoratorKt_rememberSharedEntryInSceneNavEntryDecorator_prog",
            "DecoratedNavEntriesKt_rememberDecoratedNavEntries_prog",
            "DecoratedNavEntriesKt_getNavigationEntry_prog",
            "DecoratedNavEntriesKt_getNavigationEntry_annotations_prog",
            "DecoratedNavEntriesKt_getNavKeyMetadataKey_annotations_prog",
            "DecoratedNavEntriesKt_rememberDecoratedNavEntries_lambda_0_0_prog",
            "RetainedValuesStoreNavEntryDecorator_init_prog",
            "RetainedValuesStoreNavEntryDecorator__init__lambda_0_prog",
            "RetainedValuesStoreNavEntryDecorator__init__lambda_1_0_prog",
            "RetainedValuesStoreNavEntryDecorator__init__lambda_1_prog",
            "RetainedValuesStoreNavEntryDecorator_clinit_prog",
            "RetainedValuesStoreNavEntryDecoratorKt_rememberRetainedValuesStoreNavEntryDecorator_prog",
        )

        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "navigation",
            classResourcePath =
            "com/alexvanyo/composelife/navigation3/scene/BackStackAwareLifecycleNavEntryDecoratorKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/navigation3/scene/" +
                    "ComposableSingletons\$SceneSetupNavEntryDecoratorKt.class",
                "com/alexvanyo/composelife/navigation3/scene/" +
                    "ComposableSingletons\$SharedEntryInSceneNavEntryDecoratorKt.class",
                "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator.class",
                "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecoratorKt.class",
                "com/alexvanyo/composelife/navigation3/scene/SharedEntryInSceneNavEntryDecorator.class",
                "com/alexvanyo/composelife/navigation3/scene/SharedEntryInSceneNavEntryDecoratorKt.class",
                "com/alexvanyo/composelife/navigation/DecoratedNavEntriesKt.class",
                "com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecorator.class",
                "com/alexvanyo/composelife/navigation/RetainedValuesStoreNavEntryDecoratorKt.class",
            ),
            realBytecodeNamespace = "Navigation.RealJvmBytecode",
            instrType = "Navigation.JvmVerification.JvmInstr",
            requiredProgs = allDecoratorProgs,
            defaultImports = listOf(
                "Jvm.Semantics",
                "DecoratorsJvmSemantics",
                "KotlinJvmBytecode",
                "models.NavEntryDecoratorsModel",
                "theorems.NavEntryDecoratorsModelTheorems",
                "proofs.KotlinJvmEquiv.SceneSetupDecorator",
                "proofs.KotlinJvmEquiv.NavEntryDecorators",
                "proofs.KotlinJvmEquiv.DecoratedNavEntries",
            ),
            defaultOpens = listOf(
                "Navigation.DecoratorsJvmSemantics",
                "Navigation.DecoratorsModel",
                "Navigation.KotlinJvmVerification",
            ),
        )
    }
}

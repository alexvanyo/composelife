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

package com.alexvanyo.composelife.navigation3.scene

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying Navigation3 [SceneStrategy], [SinglePaneScene], [SinglePaneSceneStrategy],
 * and [SceneState] by lifting the live compiled `.class` bytecode into Lean 4.
 */
class SceneStrategyVerificationTests {
    @Test
    fun sceneStrategy_and_singlePaneScene_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_sceneStrategy_bytecode_equiv",
            leanBody = """
                |theorem real_sceneStrategy_bytecode_equiv
                |    (s1 s2 scopeId sc1 k eid ck : Nat) (xs : List (Nat × Nat)) (hp : SceneHeap)
                |    (h1 : hp.evalStrategy s1 xs = some sc1) :
                |    Jvm.runJvm sceneBaseHooks 15 Navigation.RealJvmBytecode.SceneStrategy_then_prog
                |      (initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2))] hp {}) =
                |      some (.ext (.chainedStrategy s1 s2)) ∧
                |    Jvm.runJvm sceneBaseHooks 35 Navigation.RealJvmBytecode.SceneStrategy_then_lambda_0_prog
                |      (initSceneJvmState [(0, .ext (.strategy s1)), (1, .ext (.strategy s2)),
                |        (2, .ext (.scope scopeId)), (3, .ext (.entryList xs))] hp {}) =
                |      some (.ext (.scene sc1)) ∧
                |    Jvm.runJvm sceneHooks 35 Navigation.RealJvmBytecode.SinglePaneScene_hashCode_prog
                |      (initSceneJvmState [(0, .heapRef 0)] hp
                |        { objects := #[.instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene"
                |            [("key", .ext (.keyVal k)), ("entry", .ext (.navEntry eid ck)),
                |             ("previousEntries", .ext (.entryList xs)), ("entries", .ext (.entryList [(eid, ck)])),
                |             ("content", .ext (.composableLambda "content"))]] }) =
                |      some (.i32 (scene4HashCode (hp.hashOf (.keyVal k)) (hp.hashOf (.navEntry eid ck))
                |        (hp.hashOf (.entryList xs)) (hp.hashOf (.entryList [(eid, ck)])))) := by
                |  have heq1 : Navigation.RealJvmBytecode.SceneStrategy_then_prog =
                |      Navigation.KotlinJvmBytecode.SceneStrategy_then_prog := rfl
                |  have heq2 : Navigation.RealJvmBytecode.SceneStrategy_then_lambda_0_prog =
                |      Navigation.KotlinJvmBytecode.SceneStrategy_then_lambda_0_prog := rfl
                |  have heq3 : Navigation.RealJvmBytecode.SinglePaneScene_hashCode_prog =
                |      Navigation.KotlinJvmBytecode.SinglePaneScene_hashCode_prog := rfl
                |  rw [heq1, heq2, heq3]
                |  exact ⟨sceneStrategy_then_equiv s1 s2 hp,
                |    sceneStrategy_then_lambda_first_equiv s1 s2 scopeId sc1 xs hp h1,
                |    singlePaneScene_hashCode_equiv k eid ck xs hp⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "navigation",
            classResourcePath = "com/alexvanyo/composelife/navigation3/scene/SceneStrategy.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/navigation3/scene/SceneStrategyScope.class",
                "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene.class",
                "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy.class",
                "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneKt.class",
                "com/alexvanyo/composelife/navigation3/scene/SceneState.class",
            ),
            realBytecodeNamespace = "Navigation.RealJvmBytecode",
            instrType = "Navigation.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "SceneStrategy_then_prog",
                "SceneStrategy_then_lambda_0_prog",
                "SinglePaneScene_hashCode_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "SceneJvmSemantics",
                "KotlinJvmBytecode",
                "models.SceneStrategyModel",
                "theorems.SceneStrategyModelTheorems",
                "proofs.KotlinJvmEquiv.SceneStrategy",
            ),
            defaultOpens = listOf(
                "Navigation.SceneJvmSemantics",
                "Navigation.SceneModel",
                "Navigation.KotlinJvmVerification",
            ),
        )
    }
}

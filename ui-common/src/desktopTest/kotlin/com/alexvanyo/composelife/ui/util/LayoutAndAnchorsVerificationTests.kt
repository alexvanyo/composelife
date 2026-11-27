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

package com.alexvanyo.composelife.ui.util

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `LayoutDirectionAwareScopeExtensionsKt`, `PlaceableExtensionsKt`,
 * `LayoutCoordinatesExtensionsKt`, `DraggableAnchors2DConfig`, and `MapDraggableAnchors2D` by lifting
 * the live compiled `.class` bytecode into Lean 4.
 */
class LayoutAndAnchorsVerificationTests {
    @Test
    fun layoutExtensions_and_mapAnchors_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_layoutAndAnchors_bytecode_equiv",
            leanBody = """
                |theorem real_layoutAndAnchors_bytecode_equiv
                |    (w h : UInt32) (pos sz o : UInt64) (k : Nat) (hp : LayHeap) :
                |    Jvm.runJvm layBaseHooks 35 UiCommon.RealJvmBytecode.PlaceableExtensionsKt_getSize_prog
                |      (initLayJvmState [(0, .ext (.placeable w h))] hp {}) = some (.i64 (packIntSize w h)) ∧
                |    Jvm.runJvm layBaseHooks 20 UiCommon.RealJvmBytecode.LayoutCoordinatesExtensionsKt_realBoundsInParent_prog
                |      (initLayJvmState [(0, .ext (.layoutCoords pos sz))] hp {}) =
                |      some (.ext (.rectFromPosSize pos (hp.intSizeToSize sz))) ∧
                |    Jvm.runJvm layBaseHooks 40 UiCommon.RealJvmBytecode.MapDraggableAnchors2D_closestAnchor_prog
                |      (initLayJvmState [(0, .heapRef 0), (1, .i64 pos)] hp
                |        { objects := #[.instance "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D"
                |            [("anchors", .ext (.anchorMap [(k, o)]))]] }) =
                |      some (.ext (.anchorKey k)) := by
                |  have heq1 : UiCommon.RealJvmBytecode.PlaceableExtensionsKt_getSize_prog =
                |      UiCommon.KotlinJvmBytecode.PlaceableExtensionsKt_getSize_prog := rfl
                |  have heq2 : UiCommon.RealJvmBytecode.LayoutCoordinatesExtensionsKt_realBoundsInParent_prog =
                |      UiCommon.KotlinJvmBytecode.LayoutCoordinatesExtensionsKt_realBoundsInParent_prog := rfl
                |  have heq3 : UiCommon.RealJvmBytecode.MapDraggableAnchors2D_closestAnchor_prog =
                |      UiCommon.KotlinJvmBytecode.MapDraggableAnchors2D_closestAnchor_prog := rfl
                |  rw [heq1, heq2, heq3]
                |  exact ⟨placeable_getSize_equiv w h hp,
                |    layoutCoordinates_realBoundsInParent_equiv pos sz hp,
                |    mapAnchors_closestAnchor_singleton_equiv k o pos hp⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-common",
            classResourcePath = "com/alexvanyo/composelife/ui/util/PlaceableExtensionsKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/ui/util/LayoutDirectionAwareScopeExtensionsKt.class",
                "com/alexvanyo/composelife/ui/util/LayoutCoordinatesExtensionsKt.class",
                "com/alexvanyo/composelife/ui/util/DraggableAnchors2DConfig.class",
                "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D.class",
            ),
            realBytecodeNamespace = "UiCommon.RealJvmBytecode",
            instrType = "UiCommon.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "PlaceableExtensionsKt_getSize_prog",
                "LayoutCoordinatesExtensionsKt_realBoundsInParent_prog",
                "MapDraggableAnchors2D_closestAnchor_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "LayoutAnchorsJvmSemantics",
                "KotlinJvmBytecode",
                "models.LayoutAndAnchorsModel",
                "theorems.LayoutAndAnchorsModelTheorems",
                "proofs.KotlinJvmEquiv.LayoutAndAnchors",
            ),
            defaultOpens = listOf(
                "UiCommon.LayoutAnchorsJvmSemantics",
                "UiCommon.LayoutAnchorsModel",
                "UiCommon.KotlinJvmVerification",
            ),
        )
    }
}

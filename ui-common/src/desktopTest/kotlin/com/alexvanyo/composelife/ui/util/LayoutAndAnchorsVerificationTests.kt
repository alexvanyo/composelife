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
                |    (w h : UInt32) (pos sz : UInt64) (xs : List (Nat × UInt64)) (hp : LayHeap) :
                |    UiCommon.RealJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getTopStart_prog =
                |      UiCommon.KotlinJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getTopStart_prog ∧
                |    UiCommon.RealJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getTopEnd_prog =
                |      UiCommon.KotlinJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getTopEnd_prog ∧
                |    UiCommon.RealJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getCenterStart_prog =
                |      UiCommon.KotlinJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getCenterStart_prog ∧
                |    UiCommon.RealJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getCenterEnd_prog =
                |      UiCommon.KotlinJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getCenterEnd_prog ∧
                |    UiCommon.RealJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getBottomStart_prog =
                |      UiCommon.KotlinJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getBottomStart_prog ∧
                |    UiCommon.RealJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getBottomEnd_prog =
                |      UiCommon.KotlinJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getBottomEnd_prog ∧
                |    UiCommon.RealJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getTopStart_1_prog =
                |      UiCommon.KotlinJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getTopStart_1_prog ∧
                |    UiCommon.RealJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getTopEnd_1_prog =
                |      UiCommon.KotlinJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getTopEnd_1_prog ∧
                |    UiCommon.RealJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getCenterStart_1_prog =
                |      UiCommon.KotlinJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getCenterStart_1_prog ∧
                |    UiCommon.RealJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getCenterEnd_1_prog =
                |      UiCommon.KotlinJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getCenterEnd_1_prog ∧
                |    UiCommon.RealJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getBottomStart_1_prog =
                |      UiCommon.KotlinJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getBottomStart_1_prog ∧
                |    UiCommon.RealJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getBottomEnd_1_prog =
                |      UiCommon.KotlinJvmBytecode.LayoutDirectionAwareScopeExtensionsKt_getBottomEnd_1_prog ∧
                |    UiCommon.RealJvmBytecode.DraggableAnchors2DConfig_init_prog =
                |      UiCommon.KotlinJvmBytecode.DraggableAnchors2DConfig_init_prog ∧
                |    UiCommon.RealJvmBytecode.DraggableAnchors2DConfig_getAnchors_ComposeLife_ui_common_prog =
                |      UiCommon.KotlinJvmBytecode.DraggableAnchors2DConfig_getAnchors_ComposeLife_ui_common_prog ∧
                |    UiCommon.RealJvmBytecode.DraggableAnchors2DConfig_at_prog =
                |      UiCommon.KotlinJvmBytecode.DraggableAnchors2DConfig_at_prog ∧
                |    UiCommon.RealJvmBytecode.DraggableAnchors2DConfig_clinit_prog =
                |      UiCommon.KotlinJvmBytecode.DraggableAnchors2DConfig_clinit_prog ∧
                |    UiCommon.RealJvmBytecode.MapDraggableAnchors2D_init_prog =
                |      UiCommon.KotlinJvmBytecode.MapDraggableAnchors2D_init_prog ∧
                |    UiCommon.RealJvmBytecode.MapDraggableAnchors2D_positionOf_prog =
                |      UiCommon.KotlinJvmBytecode.MapDraggableAnchors2D_positionOf_prog ∧
                |    UiCommon.RealJvmBytecode.MapDraggableAnchors2D_hasPositionFor_prog =
                |      UiCommon.KotlinJvmBytecode.MapDraggableAnchors2D_hasPositionFor_prog ∧
                |    UiCommon.RealJvmBytecode.MapDraggableAnchors2D_getSize_prog =
                |      UiCommon.KotlinJvmBytecode.MapDraggableAnchors2D_getSize_prog ∧
                |    UiCommon.RealJvmBytecode.MapDraggableAnchors2D_equals_prog =
                |      UiCommon.KotlinJvmBytecode.MapDraggableAnchors2D_equals_prog ∧
                |    UiCommon.RealJvmBytecode.MapDraggableAnchors2D_hashCode_prog =
                |      UiCommon.KotlinJvmBytecode.MapDraggableAnchors2D_hashCode_prog ∧
                |    UiCommon.RealJvmBytecode.MapDraggableAnchors2D_toString_prog =
                |      UiCommon.KotlinJvmBytecode.MapDraggableAnchors2D_toString_prog ∧
                |    Jvm.runJvm layBaseHooks 35 UiCommon.RealJvmBytecode.PlaceableExtensionsKt_getSize_prog
                |      (initLayJvmState [(0, .ext (.placeable w h))] hp {}) = some (.i64 (packIntSize w h)) ∧
                |    Jvm.runJvm layBaseHooks 20
                |      UiCommon.RealJvmBytecode.LayoutCoordinatesExtensionsKt_realBoundsInParent_prog
                |      (initLayJvmState [(0, .ext (.layoutCoords pos sz))] hp {}) =
                |      some (.ext (.rectFromPosSize pos (hp.intSizeToSize sz))) ∧
                |    Jvm.runJvm layBaseHooks (30 * xs.length + 45)
                |      UiCommon.RealJvmBytecode.MapDraggableAnchors2D_closestAnchor_prog
                |      (initLayJvmState [(0, .heapRef 0), (1, .i64 pos)] hp
                |        { objects := #[.instance "com/alexvanyo/composelife/ui/util/MapDraggableAnchors2D"
                |            [("anchors", .ext (.anchorMap xs))]] }) =
                |      some (match closestAnchorModel hp pos xs with
                |        | some k => .ext (.anchorKey k)
                |        | none => .null) := by
                |  have heq1 : UiCommon.RealJvmBytecode.PlaceableExtensionsKt_getSize_prog =
                |      UiCommon.KotlinJvmBytecode.PlaceableExtensionsKt_getSize_prog := rfl
                |  have heq2 : UiCommon.RealJvmBytecode.LayoutCoordinatesExtensionsKt_realBoundsInParent_prog =
                |      UiCommon.KotlinJvmBytecode.LayoutCoordinatesExtensionsKt_realBoundsInParent_prog := rfl
                |  have heq3 : UiCommon.RealJvmBytecode.MapDraggableAnchors2D_closestAnchor_prog =
                |      UiCommon.KotlinJvmBytecode.MapDraggableAnchors2D_closestAnchor_prog := rfl
                |  rw [heq1, heq2, heq3]
                |  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    placeable_getSize_equiv w h hp,
                |    layoutCoordinates_realBoundsInParent_equiv pos sz hp,
                |    mapAnchors_closestAnchor_equiv xs pos hp (30 * xs.length + 45) (Nat.le_refl _)⟩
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
                "LayoutDirectionAwareScopeExtensionsKt_getTopStart_prog",
                "LayoutDirectionAwareScopeExtensionsKt_getTopEnd_prog",
                "LayoutDirectionAwareScopeExtensionsKt_getCenterStart_prog",
                "LayoutDirectionAwareScopeExtensionsKt_getCenterEnd_prog",
                "LayoutDirectionAwareScopeExtensionsKt_getBottomStart_prog",
                "LayoutDirectionAwareScopeExtensionsKt_getBottomEnd_prog",
                "LayoutDirectionAwareScopeExtensionsKt_getTopStart_1_prog",
                "LayoutDirectionAwareScopeExtensionsKt_getTopEnd_1_prog",
                "LayoutDirectionAwareScopeExtensionsKt_getCenterStart_1_prog",
                "LayoutDirectionAwareScopeExtensionsKt_getCenterEnd_1_prog",
                "LayoutDirectionAwareScopeExtensionsKt_getBottomStart_1_prog",
                "LayoutDirectionAwareScopeExtensionsKt_getBottomEnd_1_prog",
                "PlaceableExtensionsKt_getSize_prog",
                "LayoutCoordinatesExtensionsKt_realBoundsInParent_prog",
                "DraggableAnchors2DConfig_init_prog",
                "DraggableAnchors2DConfig_getAnchors_ComposeLife_ui_common_prog",
                "DraggableAnchors2DConfig_at_prog",
                "DraggableAnchors2DConfig_clinit_prog",
                "MapDraggableAnchors2D_init_prog",
                "MapDraggableAnchors2D_positionOf_prog",
                "MapDraggableAnchors2D_hasPositionFor_prog",
                "MapDraggableAnchors2D_getSize_prog",
                "MapDraggableAnchors2D_closestAnchor_prog",
                "MapDraggableAnchors2D_equals_prog",
                "MapDraggableAnchors2D_hashCode_prog",
                "MapDraggableAnchors2D_toString_prog",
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

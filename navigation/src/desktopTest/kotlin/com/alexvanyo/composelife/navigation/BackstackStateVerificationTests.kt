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
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.uuid.Uuid

class BackstackStateVerificationTests {
    private val entryVerificationSpec = JvmBytecodeVerificationSpec(
        moduleDirName = "navigation",
        classResourcePath = "com/alexvanyo/composelife/navigation/BackstackEntry.class",
        extraClassResourcePaths = listOf(
            "com/alexvanyo/composelife/navigation/BackstackEntry\$iterator\$1.class",
            "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt.class",
            "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt" +
                "\$rememberMutableBackstackNavigationController\$2\$1.class",
            "com/alexvanyo/composelife/navigation/BackstackStateKt.class",
            "com/alexvanyo/composelife/navigation/BackstackStateKt" +
                "\$BackstackMapSerializer\$\$inlined\$SurrogatingSerializer\$1.class",
        ),
        semanticsImport = "JvmSemantics",
        realBytecodeNamespace = "Navigation.RealJvmBytecode",
        instrType = "Navigation.JvmVerification.JvmInstr",
        requiredProgs = allBackstackStateProgs,
        defaultImports = listOf(
            "models.BackstackStateModel",
            "theorems.BackstackStateModelTheorems",
            "proofs.KotlinJvmEquiv.BackstackState",
            "proofs.KotlinJvmEquiv.BackstackInnerClasses",
            "proofs.KotlinJvmEquiv.BackstackSerializer",
        ),
        defaultOpens = listOf(
            "Navigation",
            "Navigation.KotlinModel",
            "Navigation.KotlinJvmVerification",
        ),
    )

    @Test
    fun verifyBackstackStateModelAgainstLiveBytecode() {
        val equalityGoals = allBackstackStateProgs.joinToString(" ∧\n    ") { prog ->
            "RealJvmBytecode.$prog = KotlinJvmBytecode.$prog"
        }
        val equalityProofs = allBackstackStateProgs.joinToString(", ") { "rfl" }
        entryVerificationSpec.verifyTheorem(
            ownerClass = BackstackStateVerificationTests::class.java,
            theoremName = "live_backstackEntry_verified",
            leanBody = """
                |theorem live_backstackEntry_verified
                |    (val prev : BsVal) (id idA idB valA valB : String)
                |    (hne : (idB == idA) = false) :
                |    $equalityGoals ∧
                |    (let (addr, h0) := ({} : Jvm.JvmHeap BsExt).alloc
                |      (.instance "com/alexvanyo/composelife/navigation/BackstackEntry"
                |        [("value", val), ("previous", prev), ("id", .ext (.uuid id))])
                |     Jvm.runJvm bsHooks 10 RealJvmBytecode.BackstackEntry_getId_prog
                |       (initBsSt [(0, .heapRef addr)] h0) = some (.ext (.uuid id))) ∧
                |    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc
                |      (.instance "com/alexvanyo/composelife/navigation/BackstackEntry"
                |        [("id", .ext (.uuid idA)), ("previous", .null)])
                |     let (mAddr, h1) := allocMap h0 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0)]
                |     let (cAddr, h2) := h1.alloc
                |      (.instance "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController"
                |        [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idA))])
                |     (∃ endSt,
                |       Jvm.runJvmRes bsHooks 40
                |         RealJvmBytecode.MutableBackstackNavigationControllerKt_withExpectedActor_prog
                |         (initBsSt [(0, .heapRef cAddr), (1, .ext (.uuid idA)), (2, .ext (.fn2 "block"))] h2) =
                |         some (.i32 (if withExpectedActorModel idA (some idA) then 1 else 0), endSt) ∧
                |       endSt.heap.blockInvoked = true ∧
                |       endSt.heap.blockInvokedArgs = some (.heapRef cAddr, .heapRef e0)) ∧
                |     (∃ endSt,
                |       Jvm.runJvmRes bsHooks 40
                |         RealJvmBytecode.MutableBackstackNavigationControllerKt_withExpectedActor_prog
                |         (initBsSt [(0, .heapRef cAddr), (1, .ext (.uuid idB)), (2, .ext (.fn2 "block"))] h2) =
                |         some (.i32 (if withExpectedActorModel idA (some idB) then 1 else 0), endSt) ∧
                |       endSt.heap.blockInvoked = false ∧
                |       endSt.heap.blockInvokedArgs = none)) ∧
                |    (let (eRoot, h0) := ({} : Jvm.JvmHeap BsExt).alloc
                |      (.instance "com/alexvanyo/composelife/navigation/BackstackEntry"
                |        [("id", .ext (.uuid idA)), ("previous", .null), ("value", .str valA)])
                |     let (eChild, h1) := h0.alloc
                |      (.instance "com/alexvanyo/composelife/navigation/BackstackEntry"
                |        [("id", .ext (.uuid idB)), ("previous", .heapRef eRoot), ("value", .str valB)])
                |     let (mAddr, h2) := allocMap h1 "java/util/Map"
                |      #[(.ext (.uuid idB), .heapRef eChild), (.ext (.uuid idA), .heapRef eRoot)]
                |     ∃ listAddr midSt mapAddr endSt e0 e1,
                |       Jvm.runJvmRes bsHooks 80 RealJvmBytecode.BackstackStateKt_BackstackMapSerializer_lambda_0_prog
                |         (initBsSt [(0, .ext (.fn1 "conv")), (1, .heapRef mAddr)] h2) =
                |         some (.heapRef listAddr, midSt) ∧
                |       Jvm.runJvmRes bsHooks 120 RealJvmBytecode.BackstackStateKt_BackstackMapSerializer_lambda_1_prog
                |         (initBsSt [(0, .heapRef listAddr)] midSt.jvmHeap) = some (.heapRef mapAddr, endSt) ∧
                |       getMapEntries? endSt.jvmHeap mapAddr =
                |         some #[(.ext (.uuid idA), .heapRef e0), (.ext (.uuid idB), .heapRef e1)]) := by
                |  rw [show RealJvmBytecode.BackstackEntry_getId_prog =
                |        KotlinJvmBytecode.BackstackEntry_getId_prog from rfl,
                |      show RealJvmBytecode.MutableBackstackNavigationControllerKt_withExpectedActor_prog =
                |        KotlinJvmBytecode.MutableBackstackNavigationControllerKt_withExpectedActor_prog from rfl,
                |      show RealJvmBytecode.BackstackStateKt_BackstackMapSerializer_lambda_0_prog =
                |        KotlinJvmBytecode.BackstackStateKt_BackstackMapSerializer_lambda_0_prog from rfl,
                |      show RealJvmBytecode.BackstackStateKt_BackstackMapSerializer_lambda_1_prog =
                |        KotlinJvmBytecode.BackstackStateKt_BackstackMapSerializer_lambda_1_prog from rfl]
                |  have ⟨_, hActorMatch, hActorMismatch⟩ := controller_withExpectedActor_equiv idA idB hne
                |  obtain ⟨listAddr, midSt, mapAddr, endSt, e0, e1, hSer, hDeser, hMap, _⟩ :=
                |    backstackMapSerializer_roundtrip_equiv idA idB valA valB hne
                |  exact ⟨$equalityProofs, backstackEntry_getId_equiv val prev id,
                |    ⟨hActorMatch, hActorMismatch⟩, ⟨listAddr, midSt, mapAddr, endSt, e0, e1, hSer, hDeser, hMap⟩⟩
            """.trimMargin(),
        )
    }

    @Test
    fun backstackEntryIterationAndPreviousMatchVerifiedModel() {
        val root = BackstackEntry(value = "root", previous = null)
        val child = BackstackEntry(value = "child", previous = root)
        val entries = child.iterator().asSequence().toList()
        assertEquals(listOf(child, root), entries)

        val map = mutableMapOf(root.id to root, child.id to child)
        val controller = object : MutableBackstackNavigationController<String> {
            override val entryMap = map
            override var currentEntryId: Uuid = child.id
        }

        assertTrue(controller.canNavigateBack)
        assertEquals(root.id, controller.previousEntryId)
        assertEquals(root, controller.previousEntry)

        assertTrue(controller.withExpectedActor(null) { /* no-op */ })
        assertTrue(controller.withExpectedActor(child.id) { /* no-op */ })
        assertFalse(controller.withExpectedActor(root.id) { /* no-op */ })

        controller.popBackstack()
        assertFalse(controller.canNavigateBack)
        assertNull(controller.previousEntryId)
        assertNull(controller.previousEntry)
    }

    companion object {
        private val allBackstackStateProgs = listOf(
            "BackstackEntry_init_prog",
            "BackstackEntry_init_1_prog",
            "BackstackEntry_getValue_prog",
            "BackstackEntry_getPrevious_prog",
            "BackstackEntry_getId_prog",
            "BackstackEntry_iterator_prog",
            "BackstackEntry_toString_prog",
            "BackstackEntry_clinit_prog",
            "BackstackStateKt_getPreviousEntryId_prog",
            "BackstackStateKt_getPreviousEntry_prog",
            "BackstackStateKt_rememberBackstackMap_prog",
            "BackstackStateKt_rememberBackstackMap_1_prog",
            "BackstackStateKt_BackstackMapSerializer_prog",
            "BackstackStateKt_BackstackMapSerializer_1_prog",
            "BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog",
            "BackstackStateKt_rememberBackstackMap_lambda_1_0_prog",
            "BackstackStateKt_BackstackMapSerializer_lambda_0_prog",
            "BackstackStateKt_BackstackMapSerializer_lambda_1_prog",
            "MutableBackstackNavigationControllerKt_getCanNavigateBack_prog",
            "MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_prog",
            "MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog",
            "MutableBackstackNavigationControllerKt_withExpectedActor_prog",
            "MutableBackstackNavigationControllerKt_popUpTo_prog",
            "MutableBackstackNavigationControllerKt_popUpTo_default_prog",
            "MutableBackstackNavigationControllerKt_popUpTo_1_prog",
            "MutableBackstackNavigationControllerKt_popUpTo_default_1_prog",
            "MutableBackstackNavigationControllerKt_popUpToValue_prog",
            "MutableBackstackNavigationControllerKt_popUpToValue_default_prog",
            "MutableBackstackNavigationControllerKt_navigate_prog",
            "MutableBackstackNavigationControllerKt_navigate_default_prog",
            "MutableBackstackNavigationControllerKt_navigate_1_prog",
            "MutableBackstackNavigationControllerKt_navigate_default_1_prog",
            "MutableBackstackNavigationControllerKt_popBackstack_prog",
            "MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_lambda_2_prog",
            "MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_lambda_3_prog",
            "MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_lambda_1_0_prog",
            "MutableBackstackNavigationControllerKt_popUpTo_lambda_0_prog",
            "MutableBackstackNavigationControllerKt_popUpTo_lambda_1_prog",
            "MutableBackstackNavigationControllerKt_navigate_lambda_0_prog",
            "MutableBackstackNavigationControllerKt_access_rememberMutableBackstackNavigationController_lambda_2_prog",
            "MutableBackstackNavigationControllerKt_access_rememberMutableBackstackNavigationController_lambda_3_prog",
            "BackstackEntry_iterator_1_init_prog",
            "BackstackEntry_iterator_1_invokeSuspend_prog",
            "BackstackEntry_iterator_1_create_prog",
            "BackstackEntry_iterator_1_invoke_prog",
            "BackstackEntry_iterator_1_invoke_1_prog",
            "BackstackStateKt_BackstackMapSerializer__inlined_SurrogatingSerializer_1_init_prog",
            "BackstackStateKt_BackstackMapSerializer__inlined_SurrogatingSerializer_1_getDescriptor_prog",
            "BackstackStateKt_BackstackMapSerializer__inlined_SurrogatingSerializer_1_deserialize_prog",
            "BackstackStateKt_BackstackMapSerializer__inlined_SurrogatingSerializer_1_serialize_prog",
            "MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_2_1_init_prog",
            "MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_2_1_getEntryMap_prog",
            "MutableBackstackNavigationControllerKt_" +
                "rememberMutableBackstackNavigationController_2_1_getCurrentEntryId_prog",
            "MutableBackstackNavigationControllerKt_" +
                "rememberMutableBackstackNavigationController_2_1_setCurrentEntryId_prog",
        )
    }
}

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

package com.alexvanyo.composelife.sessionvalue

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `SessionValueHolderKt`, `SessionValueHolderImpl`, `MappedSessionValueHolder`,
 * and `SessionValueSaverKt` by lifting the live compiled `.class` bytecode into Lean 4.
 */
class SessionValueHolderVerificationTests {
    @Test
    fun removeStaleUpdates_and_mappedHolder_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_sessionValueHolder_bytecode_equiv",
            leanBody = """
                |theorem real_sessionValueHolder_bytecode_equiv
                |    (listId holderId fTo fFrom v : Nat) (vid : Uuid) (info : LocalSessionInfo)
                |    (hp : HolderHeap) (jh : Jvm.JvmHeap HolderExt) :
                |    let mjh : Jvm.JvmHeap HolderExt :=
                |      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/MappedSessionValueHolder"
                |          [("sessionValueHolder", .ext (.holderRef holderId)),
                |           ("transformTo", .ext (.fn1 fTo)),
                |           ("transformFrom", .ext (.fn1 fFrom))]] }
                |    (∃ endSt,
                |      Jvm.runJvmRes holderBaseHooks (25 * hp.updateQueue.length + 35)
                |        SessionValue.RealJvmBytecode.SessionValueHolderKt_removeStaleUpdates_prog
                |        (initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))] hp jh) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.updateQueue = removeStaleUpdates info hp.updateQueue) ∧
                |    Jvm.runJvm holderBaseHooks 20
                |      SessionValue.RealJvmBytecode.MappedSessionValueHolder_getSessionValue_prog
                |      (initHolderJvmState [(0, .heapRef 0)] hp mjh) =
                |      some (.ext (.sv (mappedSessionValue (hp.holderSv holderId) (hp.fn1Eval fTo)))) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes holderBaseHooks 25
                |        SessionValue.RealJvmBytecode.MappedSessionValueHolder_setValue_prog
                |        (initHolderJvmState [(0, .heapRef 0), (1, .ext (.obj v)), (2, .ext (.uuid vid))] hp mjh) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.lastHolderSetValue = some (mappedSetValueInput (hp.fn1Eval fFrom) v vid)) := by
                |  have h1 : SessionValue.RealJvmBytecode.SessionValueHolderKt_removeStaleUpdates_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_removeStaleUpdates_prog := rfl
                |  have h2 : SessionValue.RealJvmBytecode.MappedSessionValueHolder_getSessionValue_prog =
                |      SessionValue.KotlinJvmBytecode.MappedSessionValueHolder_getSessionValue_prog := rfl
                |  have h3 : SessionValue.RealJvmBytecode.MappedSessionValueHolder_setValue_prog =
                |      SessionValue.KotlinJvmBytecode.MappedSessionValueHolder_setValue_prog := rfl
                |  rw [h1, h2, h3]
                |  exact ⟨removeStaleUpdates_equiv listId info hp jh,
                |    mappedHolder_getSessionValue_equiv holderId fTo fFrom hp,
                |    mappedHolder_setValue_equiv holderId fTo fFrom v vid hp⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "session-value",
            classResourcePath = "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl.class",
                "com/alexvanyo/composelife/sessionvalue/MappedSessionValueHolder.class",
                "com/alexvanyo/composelife/sessionvalue/SessionValueSaverKt.class",
            ),
            realBytecodeNamespace = "SessionValue.RealJvmBytecode",
            instrType = "SessionValue.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "SessionValueHolderKt_removeStaleUpdates_prog",
                "MappedSessionValueHolder_getSessionValue_prog",
                "MappedSessionValueHolder_setValue_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "KotlinJvmSemantics",
                "KotlinJvmBytecode",
                "models.SessionValueHolderModel",
                "theorems.SessionValueHolderModelTheorems",
                "proofs.KotlinJvmEquiv.SessionValueHolder",
            ),
            defaultOpens = listOf(
                "SessionValue",
                "SessionValue.KotlinJvmSemantics",
                "SessionValue.HolderModel",
                "SessionValue.KotlinJvmVerification",
            ),
        )
    }
}

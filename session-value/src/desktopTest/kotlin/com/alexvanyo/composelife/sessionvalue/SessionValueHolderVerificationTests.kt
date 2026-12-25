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
 * Standard `@Test` suite verifying `SessionValueHolderKt`, `SessionValueHolderImpl`,
 * `SessionValueHolderImpl$Companion`, `SurrogatingSerializer$1`, `MappedSessionValueHolder`,
 * `SessionValueSaverKt`, `SessionValueLeanKt`, and `SessionValueStateLeanKt` by lifting the live
 * compiled `.class` bytecode into Lean 4.
 */
class SessionValueHolderVerificationTests {
    @Test
    fun all_kotlin_holder_progs_match_live_classpath_and_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_sessionValueHolder_all_progs_equiv",
            leanBody = """
                |theorem real_sessionValueHolder_all_progs_equiv
                |    (listId holderId fTo fFrom v fnId fn3Id : Nat)
                |    (n : UInt32) (msg : String)
                |    (upBefore locId vid : Uuid) (upVal staleExp staleV exp1 v1 exp2 v2 : SessionValue Nat)
                |    (locVal : Option (SessionValue Nat)) (info : LocalSessionInfo)
                |    (hp : HolderHeap) (jh : Jvm.JvmHeap HolderExt)
                |    (hStale : (hp.holderInfo holderId).isCurrentSessionUpdate staleV = false)
                |    (hFresh : (hp.holderInfo holderId).isCurrentSessionUpdate v1 = true) :
                |    let mjh : Jvm.JvmHeap HolderExt :=
                |      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/MappedSessionValueHolder"
                |          [("sessionValueHolder", .ext (.holderRef holderId)),
                |           ("transformTo", .ext (.fn1 fTo)),
                |           ("transformFrom", .ext (.fn1 fFrom))]] }
                |    (SessionValue.RealJvmBytecode.MappedSessionValueHolder_init_prog =
                |      SessionValue.KotlinJvmBytecode.MappedSessionValueHolder_init_prog) ∧
                |    (SessionValue.RealJvmBytecode.MappedSessionValueHolder_getSessionValue_prog =
                |      SessionValue.KotlinJvmBytecode.MappedSessionValueHolder_getSessionValue_prog) ∧
                |    (SessionValue.RealJvmBytecode.MappedSessionValueHolder_getInfo_prog =
                |      SessionValue.KotlinJvmBytecode.MappedSessionValueHolder_getInfo_prog) ∧
                |    (SessionValue.RealJvmBytecode.MappedSessionValueHolder_setValue_prog =
                |      SessionValue.KotlinJvmBytecode.MappedSessionValueHolder_setValue_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_init_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_init_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_getState_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_getState_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_setState_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_setState_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_getSetUpstreamSessionValue_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_getSetUpstreamSessionValue_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_setSetUpstreamSessionValue_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_setSetUpstreamSessionValue_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_getSessionValue_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_getSessionValue_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_getInfo_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_getInfo_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_setValue_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_setValue_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_setValueFromUpstream_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_setValueFromUpstream_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_getSurrogate_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_getSurrogate_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_access_getSurrogate_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_access_getSurrogate_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_clinit_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_clinit_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_Companion_init_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_Companion_init_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_Companion_init_1_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_Companion_init_1_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_Companion_serializer_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_Companion_serializer_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_Companion_serializer_lambda_0_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_Companion_serializer_lambda_0_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_init_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_init_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_getDescriptor_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_getDescriptor_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_deserialize_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_deserialize_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_serialize_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_serialize_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberSessionValueHolder_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberSessionValueHolder_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberSessionValueHolder_1_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberSessionValueHolder_1_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_removeStaleUpdates_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_removeStaleUpdates_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_map_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_map_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberSessionValueHolder_lambda_0_0_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberSessionValueHolder_lambda_0_0_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_lambda_0_0_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_lambda_0_0_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_lambda_1_0_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_lambda_1_0_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueSaverKt_Saver_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueSaverKt_Saver_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueSaverKt_Saver_1_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueSaverKt_Saver_1_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_init_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_init_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_create_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_create_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invoke_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invoke_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_lambda_0_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_lambda_0_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invoke_1_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invoke_1_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_init_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_init_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invokeSuspend_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invokeSuspend_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_create_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_create_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invoke_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invoke_prog) ∧
                |    (SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invoke_1_prog =
                |      SessionValue.KotlinJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invoke_1_prog) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes holderBaseHooks (25 * (hp.updateQueues listId).length + 35)
                |        SessionValue.RealJvmBytecode.SessionValueHolderKt_removeStaleUpdates_prog
                |        (initHolderJvmState [(0, .ext (.mutableListRef listId)), (1, .ext (.info info))] hp jh) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.updateQueues listId = removeStaleUpdates info (hp.updateQueues listId)) ∧
                |    Jvm.runJvm holderBaseHooks 20
                |      SessionValue.RealJvmBytecode.MappedSessionValueHolder_getSessionValue_prog
                |      (initHolderJvmState [(0, .heapRef 0)] hp mjh) =
                |      some (.ext (.sv (mappedSessionValue (hp.holderSv holderId) (hp.fn1Eval fTo)))) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes holderBaseHooks 25
                |        SessionValue.RealJvmBytecode.MappedSessionValueHolder_setValue_prog
                |        (initHolderJvmState [(0, .heapRef 0), (1, .ext (.obj v)), (2, .ext (.uuid vid))] hp mjh) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.lastHolderSetValue =
                |        some (holderId, (mappedSetValueInput (hp.fn1Eval fFrom) v vid).1,
                |          (mappedSetValueInput (hp.fn1Eval fFrom) v vid).2)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes holderHooks 40
                |        SessionValue.RealJvmBytecode.SessionValueHolderImpl_Companion_serializer_lambda_0_prog
                |        (initHolderJvmState
                |          [(0, .ext (.fn2 fnId)), (1, .ext (.surrogate upBefore upVal locId locVal))] hp {}) =
                |        some (.heapRef 0, endSt) ∧
                |      getField? endSt.jvmHeap 2 "value" =
                |        some (.ext (.st (convertFromSurrogate upBefore upVal locId locVal)))) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes holderHooks2 120
                |        SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_prog
                |        (initHolderJvmState [(0, .heapRef 0), (1, .ext .unitObj)]
                |          (setUpdateQueue { hp with suspendSetUpstream := true } listId
                |            [(staleExp, staleV), (exp1, v1), (exp2, v2)])
                |          (mkAsyncBlockHeap listId holderId fn3Id 0)) =
                |        some (.ext .coroutineSuspended, endSt) ∧
                |      endSt.heap.updateQueues listId = [] ∧
                |      endSt.heap.lastAsyncUpstreamUpdate = some (fn3Id, exp1, v2)) ∧
                |    Jvm.runJvm holderBaseHooks 25
                |      SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invokeSuspend_prog
                |      (initHolderJvmState [(0, .heapRef 0), (1, .ext .unitObj)] hp
                |        { objects := #[.instance asyncPredCls [("label", .i32 0), ("I$0", .i32 n)]] }) =
                |      some (.boxedBool (!n.toBitVec.sle 0#32)) ∧
                |    Jvm.runJvm holderBaseHooks 25
                |      SessionValue.RealJvmBytecode.SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invokeSuspend_prog
                |      (initHolderJvmState [(0, .heapRef 0), (1, .ext (.resultFailure msg))] hp
                |        { objects := #[.instance asyncPredCls [("label", .i32 0), ("I$0", .i32 n)]] }) = none := by
                |  obtain ⟨eSurr, hSurr, -, -, hSurrState, -⟩ :=
                |    holderImplCompanion_convertFromSurrogate_equiv upBefore locId upVal locVal fnId hp
                |  obtain ⟨eBatch, hBatch, hBatchQ, hBatchUpd, -, -, -⟩ :=
                |    asyncEffectBlock_invokeSuspend_batch_suspend_equiv
                |      listId holderId fn3Id staleExp staleV exp1 v1 exp2 v2 hp hStale hFresh
                |  obtain ⟨-, -, hPredOk, hPredTrap, -, -, -⟩ := asyncEffectPred_all_equiv n msg hp
                |  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    removeStaleUpdates_equiv listId info hp jh,
                |    mappedHolder_getSessionValue_equiv holderId fTo fFrom hp,
                |    mappedHolder_setValue_equiv holderId fTo fFrom v vid hp,
                |    ⟨eSurr, hSurr, hSurrState⟩,
                |    ⟨eBatch, hBatch, hBatchQ, hBatchUpd⟩,
                |    hPredOk,
                |    hPredTrap⟩
            """.trimMargin(),
        )
    }

    @Test
    fun lean_generated_sessionValue_and_state_progs_match_live_classpath() {
        leanGeneratedSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_sessionValue_lean_generated_progs_equiv",
            leanBody = """
                |theorem real_sessionValue_lean_generated_progs_equiv
                |    (sv newUp : SessionValue Nat) (f : Nat → Nat) (info : LocalSessionInfo)
                |    (st : State Nat) (v : Nat) (vid fresh : Uuid) :
                |    (SessionValue.RealLeanJvmBytecode.SessionValueLeanKt_f_SessionValue_SessionValue_map___redArg_prog =
                |      SessionValue.JvmBytecode.f_SessionValue_SessionValue_map___redArg_prog) ∧
                |    (SessionValue.RealLeanJvmBytecode.SessionValueLeanKt_getLocalSessionId_prog =
                |      SessionValue.JvmBytecode.getLocalSessionId_prog) ∧
                |    (SessionValue.RealLeanJvmBytecode.SessionValueLeanKt_getPreLocalSessionId_prog =
                |      SessionValue.JvmBytecode.getPreLocalSessionId_prog) ∧
                |    (SessionValue.RealLeanJvmBytecode.SessionValueLeanKt_isLocalSessionActive_prog =
                |      SessionValue.JvmBytecode.isLocalSessionActive_prog) ∧
                |    (SessionValue.RealLeanJvmBytecode.SessionValueStateLeanKt_f_SessionValue_State_sessionValue___redArg_prog =
                |      SessionValue.JvmBytecode.f_SessionValue_State_sessionValue___redArg_prog) ∧
                |    (SessionValue.RealLeanJvmBytecode.SessionValueStateLeanKt_f_SessionValue_State_info___redArg_prog =
                |      SessionValue.JvmBytecode.f_SessionValue_State_info___redArg_prog) ∧
                |    (SessionValue.RealLeanJvmBytecode.SessionValueStateLeanKt_f_SessionValue_stepSetValue___redArg_prog =
                |      SessionValue.JvmBytecode.f_SessionValue_stepSetValue___redArg_prog) ∧
                |    (SessionValue.RealLeanJvmBytecode.SessionValueStateLeanKt_stepSetValue_prog =
                |      SessionValue.JvmBytecode.stepSetValue_prog) ∧
                |    (SessionValue.RealLeanJvmBytecode.SessionValueStateLeanKt_f_SessionValue_stepSetValueFromUpstream___redArg_prog =
                |      SessionValue.JvmBytecode.f_SessionValue_stepSetValueFromUpstream___redArg_prog) ∧
                |    (SessionValue.RealLeanJvmBytecode.SessionValueStateLeanKt_stepSetValueFromUpstream_prog =
                |      SessionValue.JvmBytecode.stepSetValueFromUpstream_prog) ∧
                |    (SessionValue.RealLeanJvmBytecode.SessionValueStateLeanKt_f_SessionValue_LocalSessionInfo_isCurrentSessionUpdate___redArg_prog =
                |      SessionValue.JvmBytecode.f_SessionValue_LocalSessionInfo_isCurrentSessionUpdate___redArg_prog) ∧
                |    (SessionValue.RealLeanJvmBytecode.SessionValueStateLeanKt_isCurrentSessionUpdate_prog =
                |      SessionValue.JvmBytecode.isCurrentSessionUpdate_prog) ∧
                |    SessionValue.JvmVerification.runJvm 30
                |      SessionValue.RealLeanJvmBytecode.SessionValueLeanKt_f_SessionValue_SessionValue_map___redArg_prog
                |      (SessionValue.JvmVerification.initJvmState [(0, .ext (.sv sv)), (1, .ext (.fn f))]) =
                |      some (.ext (.sv (sv.map f))) ∧
                |    SessionValue.JvmVerification.runJvm 30
                |      SessionValue.RealLeanJvmBytecode.SessionValueStateLeanKt_stepSetValueFromUpstream_prog
                |      (SessionValue.JvmVerification.initJvmState
                |        [(0, .ext (.st st)), (1, .ext (.sv newUp)), (2, .ext (.uuid fresh))]) =
                |      some (.ext (.st (SessionValue.stepSetValueFromUpstream st newUp fresh))) ∧
                |    (SessionValue.JvmVerification.runJvm 80
                |      SessionValue.RealLeanJvmBytecode.SessionValueStateLeanKt_stepSetValue_prog
                |      (SessionValue.JvmVerification.initJvmState
                |        [(0, .ext (.st st)), (1, .ext (.obj v)), (2, .ext (.uuid vid))]) =
                |      let res := SessionValue.stepSetValue st v vid
                |      some (.pair (.ext (.st res.1)) (.pair (.ext (.sv res.2.1)) (.ext (.sv res.2.2))))) ∧
                |    SessionValue.JvmVerification.runJvm 30
                |      SessionValue.RealLeanJvmBytecode.SessionValueStateLeanKt_isCurrentSessionUpdate_prog
                |      (SessionValue.JvmVerification.initJvmState [(0, .ext (.info info)), (1, .ext (.sv newUp))]) =
                |      some (.bool (info.isCurrentSessionUpdate newUp)) := by
                |  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    SessionValue.JvmVerification.svMap_equiv sv f,
                |    SessionValue.JvmVerification.stepSetValueFromUpstream_equiv st newUp fresh,
                |    SessionValue.JvmVerification.stepSetValue_equiv st v vid,
                |    SessionValue.JvmVerification.isCurrentSessionUpdate_equiv info newUp⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "session-value",
            classResourcePath = "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/sessionvalue/" +
                    "SessionValueHolderKt\$rememberAsyncSessionValueHolder\$1\$1.class",
                "com/alexvanyo/composelife/sessionvalue/" +
                    "SessionValueHolderKt\$rememberAsyncSessionValueHolder\$1\$1\$2.class",
                "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl.class",
                "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl\$Companion.class",
                "com/alexvanyo/composelife/sessionvalue/" +
                    "SessionValueHolderImpl\$Companion\$serializer\$\$inlined\$SurrogatingSerializer\$1.class",
                "com/alexvanyo/composelife/sessionvalue/MappedSessionValueHolder.class",
                "com/alexvanyo/composelife/sessionvalue/SessionValueSaverKt.class",
            ),
            realBytecodeNamespace = "SessionValue.RealJvmBytecode",
            instrType = "SessionValue.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "MappedSessionValueHolder_init_prog",
                "MappedSessionValueHolder_getSessionValue_prog",
                "MappedSessionValueHolder_getInfo_prog",
                "MappedSessionValueHolder_setValue_prog",
                "SessionValueHolderImpl_init_prog",
                "SessionValueHolderImpl_getState_prog",
                "SessionValueHolderImpl_setState_prog",
                "SessionValueHolderImpl_getSetUpstreamSessionValue_prog",
                "SessionValueHolderImpl_setSetUpstreamSessionValue_prog",
                "SessionValueHolderImpl_getSessionValue_prog",
                "SessionValueHolderImpl_getInfo_prog",
                "SessionValueHolderImpl_setValue_prog",
                "SessionValueHolderImpl_setValueFromUpstream_prog",
                "SessionValueHolderImpl_getSurrogate_prog",
                "SessionValueHolderImpl_access_getSurrogate_prog",
                "SessionValueHolderImpl_clinit_prog",
                "SessionValueHolderImpl_Companion_init_prog",
                "SessionValueHolderImpl_Companion_init_1_prog",
                "SessionValueHolderImpl_Companion_serializer_prog",
                "SessionValueHolderImpl_Companion_serializer_lambda_0_prog",
                "SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_init_prog",
                "SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_getDescriptor_prog",
                "SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_deserialize_prog",
                "SessionValueHolderImpl_Companion_serializer__inlined_SurrogatingSerializer_1_serialize_prog",
                "SessionValueHolderKt_rememberSessionValueHolder_prog",
                "SessionValueHolderKt_rememberSessionValueHolder_1_prog",
                "SessionValueHolderKt_rememberAsyncSessionValueHolder_prog",
                "SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog",
                "SessionValueHolderKt_removeStaleUpdates_prog",
                "SessionValueHolderKt_map_prog",
                "SessionValueHolderKt_rememberSessionValueHolder_lambda_0_0_prog",
                "SessionValueHolderKt_rememberAsyncSessionValueHolder_lambda_0_0_prog",
                "SessionValueHolderKt_rememberAsyncSessionValueHolder_lambda_1_0_prog",
                "SessionValueSaverKt_Saver_prog",
                "SessionValueSaverKt_Saver_1_prog",
                "SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_init_prog",
                "SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_prog",
                "SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_create_prog",
                "SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invoke_prog",
                "SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_lambda_0_prog",
                "SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invoke_1_prog",
                "SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_init_prog",
                "SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invokeSuspend_prog",
                "SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_create_prog",
                "SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invoke_prog",
                "SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invoke_1_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "KotlinJvmSemantics",
                "KotlinJvmBytecode",
                "models.SessionValueHolderModel",
                "theorems.SessionValueHolderModelTheorems",
                "proofs.KotlinJvmEquiv.SessionValueHolder",
                "proofs.KotlinJvmEquiv.AsyncSessionValueHolder",
            ),
            defaultOpens = listOf(
                "SessionValue",
                "SessionValue.KotlinJvmSemantics",
                "SessionValue.HolderModel",
                "SessionValue.KotlinJvmVerification",
            ),
        )

        private val leanGeneratedSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "session-value",
            classResourcePath = "com/alexvanyo/composelife/sessionvalue/SessionValueLeanKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/sessionvalue/SessionValueStateLeanKt.class",
            ),
            realBytecodeNamespace = "SessionValue.RealLeanJvmBytecode",
            instrType = "SessionValue.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "SessionValueLeanKt_f_SessionValue_SessionValue_map___redArg_prog",
                "SessionValueLeanKt_getLocalSessionId_prog",
                "SessionValueLeanKt_getPreLocalSessionId_prog",
                "SessionValueLeanKt_isLocalSessionActive_prog",
                "SessionValueStateLeanKt_f_SessionValue_State_sessionValue___redArg_prog",
                "SessionValueStateLeanKt_f_SessionValue_State_info___redArg_prog",
                "SessionValueStateLeanKt_f_SessionValue_stepSetValue___redArg_prog",
                "SessionValueStateLeanKt_stepSetValue_prog",
                "SessionValueStateLeanKt_f_SessionValue_stepSetValueFromUpstream___redArg_prog",
                "SessionValueStateLeanKt_stepSetValueFromUpstream_prog",
                "SessionValueStateLeanKt_f_SessionValue_LocalSessionInfo_isCurrentSessionUpdate___redArg_prog",
                "SessionValueStateLeanKt_isCurrentSessionUpdate_prog",
            ),
            defaultImports = listOf(
                "JvmSemantics",
                "JvmBytecode",
                "proofs.JvmEquiv.SessionValue",
            ),
            defaultOpens = listOf(
                "SessionValue",
                "SessionValue.JvmVerification",
            ),
        )
    }
}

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

package com.alexvanyo.composelife.database

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Live-classpath `@Test` suite verifying `:database` SQLDelight adapters and query wrappers by
 * lifting compiled `.class` files into Lean 4 and checking equivalence proofs with `LeanReplayAuditor`.
 */
class DatabaseVerificationTests {
    @Test
    fun adapters_bytecode_equiv() {
        val rb = "Database.RealJvmBytecode"
        val kb = "Database.KotlinJvmBytecode"
        val csDec = "CellStateIdAdapter_decode_prog"
        val csEnc = "CellStateIdAdapter_encode_prog"
        val pcDec = "PatternCollectionIdAdapter_decode_prog"
        val pcEnc = "PatternCollectionIdAdapter_encode_prog"
        val instDec = "InstantAdapter_decode_prog"
        val instEnc = "InstantAdapter_encode_prog"
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_adapters_bytecode_equiv",
            leanBody = """
                |theorem real_adapters_bytecode_equiv
                |    (selfVal : DbVal) (raw : UInt64) (csId : CellStateIdModel)
                |    (pcId : PatternCollectionIdModel) (iso : String)
                |    (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
                |    (hclean : jh.getStatic? "kotlin/time/Instant" "Companion" = none) :
                |    (∃ endSt,
                |      Jvm.runJvmRes dbBaseHooks 15 $rb.$csDec
                |        (initDbJvmState [(0, selfVal), (1, .i64 raw)] hp jh) =
                |        some (.i64 (decodeCellStateId raw).value, endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes dbBaseHooks 15 $rb.$csEnc
                |        (initDbJvmState [(0, selfVal), (1, .i64 csId.value)] hp jh) =
                |        some (.boxedLong (encodeCellStateId csId), endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes dbBaseHooks 15 $rb.$pcDec
                |        (initDbJvmState [(0, selfVal), (1, .i64 raw)] hp jh) =
                |        some (.i64 (decodePatternCollectionId raw).value, endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes dbBaseHooks 15 $rb.$pcEnc
                |        (initDbJvmState [(0, selfVal), (1, .i64 pcId.value)] hp jh) =
                |        some (.boxedLong (encodePatternCollectionId pcId), endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes dbBaseHooks 20 $rb.$instDec
                |        (initDbJvmState [(0, selfVal), (1, .str iso)] hp jh) =
                |        some (.ext (.instant (decodeInstant hp.parseInstant iso)), endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes dbBaseHooks 20 $rb.$instEnc
                |        (initDbJvmState [(0, selfVal), (1, .ext (.instant iso))] hp jh) =
                |        some (.str (encodeInstant hp.formatInstant iso), endSt)) := by
                |  have h1 : $rb.$csDec = $kb.$csDec := rfl
                |  have h2 : $rb.$csEnc = $kb.$csEnc := rfl
                |  have h3 : $rb.$pcDec = $kb.$pcDec := rfl
                |  have h4 : $rb.$pcEnc = $kb.$pcEnc := rfl
                |  have h5 : $rb.$instDec = $kb.$instDec := rfl
                |  have h6 : $rb.$instEnc = $kb.$instEnc := rfl
                |  rw [h1, h2, h3, h4, h5, h6]
                |  exact ⟨
                |    cellStateIdAdapter_decode_equiv selfVal raw hp jh,
                |    cellStateIdAdapter_encode_equiv selfVal csId hp jh,
                |    patternCollectionIdAdapter_decode_equiv selfVal raw hp jh,
                |    patternCollectionIdAdapter_encode_equiv selfVal pcId hp jh,
                |    instantAdapter_decode_equiv selfVal iso hp jh hclean,
                |    instantAdapter_encode_equiv selfVal iso hp jh⟩
            """.trimMargin(),
        )
    }

    @Test
    fun upsert_and_queries_bytecode_equiv() {
        val rb = "Database.RealJvmBytecode"
        val kb = "Database.KotlinJvmBytecode"
        val up = "CellStateQueriesWrapper_upsertCellState_2_invokeSuspend_prog"
        val insPc = "PatternCollectionQueriesWrapper_insertPatternCollection_2_invokeSuspend_prog"
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_upsert_and_insert_pc_equiv",
            leanBody = """
                |theorem real_upsert_and_insert_pc_equiv
                |    (qId : Nat) (existingId gen rowId : UInt64)
                |    (name desc ext ser serFile url okTs errTs msg : String)
                |    (hp : DbHeap) (hins : hp.insertReturnsSuspended = false)
                |    (hupd : hp.updateReturnsSuspended = false)
                |    (haw : hp.awaitAsOneReturnsSuspended = false)
                |    (hrow : hp.lastInsertedRowId = rowId) :
                |    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
                |       (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])).2
                |     let jh1 := (jh0.alloc (.instance clsUpsertLambda
                |       [("label", .i32 0), ("${'$'}id", .null), ("this${'$'}0", .heapRef 0),
                |        ("${'$'}name", .str name), ("${'$'}description", .str desc), ("${'$'}formatExtension", .str ext),
                |        ("${'$'}serializedCellState", .str ser), ("${'$'}serializedCellStateFile", .str serFile),
                |        ("${'$'}generation", .i64 gen), ("${'$'}wasAutosaved", .i32 1),
                |        ("${'$'}patternCollectionId", .null)])).2
                |     ∃ endSt,
                |       Jvm.runJvmRes dbQueryHooks 120 $rb.$up
                |         (initDbJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
                |         some (.heapRef 2, endSt) ∧
                |       endSt.jvmHeap.get? 2 = some (.instance clsCellStateId [("value", .i64 rowId)]) ∧
                |       endSt.heap.ops = hp.ops ++
                |         [.insertCellState (some name) (some desc) (some ext) (some ser)
                |           (some serFile) gen true none]) ∧
                |    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
                |       (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])).2
                |     let jh1 := (jh0.alloc (.instance clsCellStateId [("value", .i64 existingId)])).2
                |     let jh2 := (jh1.alloc (.instance clsUpsertLambda
                |       [("label", .i32 0), ("${'$'}id", .heapRef 1), ("this${'$'}0", .heapRef 0),
                |        ("${'$'}name", .str name), ("${'$'}description", .str desc), ("${'$'}formatExtension", .str ext),
                |        ("${'$'}serializedCellState", .str ser), ("${'$'}serializedCellStateFile", .str serFile),
                |        ("${'$'}generation", .i64 gen), ("${'$'}wasAutosaved", .i32 0),
                |        ("${'$'}patternCollectionId", .null)])).2
                |     ∃ endSt,
                |       Jvm.runJvmRes dbQueryHooks 120 $rb.$up
                |         (initDbJvmState [(0, .heapRef 2), (1, .ext .unit)] hp jh2) =
                |         some (.heapRef 3, endSt) ∧
                |       endSt.jvmHeap.get? 3 = some (.instance clsCellStateId [("value", .i64 existingId)]) ∧
                |       endSt.heap.ops = hp.ops ++
                |         [.updateCellState existingId (some name) (some desc) (some ext) (some ser)
                |           (some serFile) gen false none]) ∧
                |    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
                |       (.instance clsPatternCollectionQueriesWrapper
                |         [("queries", .ext (.patternCollectionQueries qId))])).2
                |     let jh1 := (jh0.alloc (.instance clsInsertPcLambda
                |       [("label", .i32 0), ("this${'$'}0", .heapRef 0), ("${'$'}sourceUrl", .str url),
                |        ("${'$'}lastSuccessfulSynchronizationTimestamp", .ext (.instant okTs)),
                |        ("${'$'}lastUnsuccessfulSynchronizationTimestamp", .ext (.instant errTs)),
                |        ("${'$'}synchronizationFailureMessage", .str msg)])).2
                |     ∃ endSt,
                |       Jvm.runJvmRes dbQueryHooks 100 $rb.$insPc
                |         (initDbJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
                |         some (.heapRef 2, endSt) ∧
                |       endSt.jvmHeap.get? 2 = some (.instance clsPatternCollectionId [("value", .i64 rowId)]) ∧
                |       endSt.heap.ops = hp.ops ++
                |         [.insertPatternCollection url (some okTs) (some errTs) (some msg)]) := by
                |  have h1 : $rb.$up = $kb.$up := rfl
                |  have h2 : $rb.$insPc = $kb.$insPc := rfl
                |  rw [h1, h2]
                |  exact ⟨
                |    upsertCellState_2_invokeSuspend_insert_equiv qId name desc ext ser serFile gen rowId
                |      hp hins haw hrow,
                |    upsertCellState_2_invokeSuspend_update_equiv qId existingId name desc ext ser serFile gen
                |      hp hupd,
                |    insertPatternCollection_2_invokeSuspend_equiv qId url okTs errTs msg rowId
                |      hp hins haw hrow⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "database",
            classResourcePath = "com/alexvanyo/composelife/database/CellStateId.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/database/CellStateIdAdapter.class",
                "com/alexvanyo/composelife/database/PatternCollectionId.class",
                "com/alexvanyo/composelife/database/PatternCollectionIdAdapter.class",
                "com/alexvanyo/composelife/database/InstantAdapter.class",
                "com/alexvanyo/composelife/database/CellState\$Adapter.class",
                "com/alexvanyo/composelife/database/PatternCollection\$Adapter.class",
                "com/alexvanyo/composelife/database/CellStateQueriesExtensionsKt.class",
                "com/alexvanyo/composelife/database/CellStateQueriesExtensionsKt\$awaitLastInsertedId\$1.class",
                "com/alexvanyo/composelife/database/CellStateQueriesWrapper.class",
                "com/alexvanyo/composelife/database/CellStateQueriesWrapper\$upsertCellState\$2.class",
                "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper.class",
                "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper\$insertPatternCollection\$2.class",
            ),
            realBytecodeNamespace = "Database.RealJvmBytecode",
            instrType = "Database.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "CellStateIdAdapter_decode_prog",
                "CellStateIdAdapter_encode_prog",
                "PatternCollectionIdAdapter_decode_prog",
                "PatternCollectionIdAdapter_encode_prog",
                "InstantAdapter_decode_prog",
                "InstantAdapter_encode_prog",
                "CellStateQueriesWrapper_upsertCellState_2_invokeSuspend_prog",
                "PatternCollectionQueriesWrapper_insertPatternCollection_2_invokeSuspend_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "JvmSemantics",
                "KotlinJvmBytecode",
                "models.DatabaseModel",
                "theorems.DatabaseModelTheorems",
                "proofs.KotlinJvmEquiv.IdsAndAdapters",
                "proofs.KotlinJvmEquiv.QueriesWrappers",
            ),
            defaultOpens = listOf(
                "Database.JvmVerification",
                "Database.Model",
                "Database.KotlinJvmVerification",
            ),
        )
    }
}

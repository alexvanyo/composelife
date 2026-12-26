/-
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
 -/

import Jvm.Semantics
import ComposeLife.Database.Model

namespace ComposeLife.Database.Contract

open Database.Model

/-- Exact JVM class, method, and descriptor strings for `CellStateIdAdapter` and
    `CellStateQueriesWrapper.upsertCellState`. -/
def cellStateIdClass : String := "com/alexvanyo/composelife/database/CellStateId"
def cellStateIdAdapterClass : String := "com/alexvanyo/composelife/database/CellStateIdAdapter"
def cellStateIdAdapterDecodeMethod : String := "decode-jJQ4iw8"
def cellStateIdAdapterDecodeDesc : String := "(J)J"
def cellStateIdAdapterEncodeMethod : String := "encode-yJf6jx8"
def cellStateIdAdapterEncodeDesc : String := "(J)Ljava/lang/Long;"
def cellStateQueriesWrapperClass : String :=
  "com/alexvanyo/composelife/database/CellStateQueriesWrapper"
def upsertCellStateMethod : String := "upsertCellState-gIV4j7Q"
def upsertCellStateDesc : String :=
  "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
def upsertCellStateLambdaClass : String :=
  "com/alexvanyo/composelife/database/CellStateQueriesWrapper$upsertCellState$2"
def invokeSuspendMethod : String := "invokeSuspend"
def invokeSuspendDesc : String := "(Ljava/lang/Object;)Ljava/lang/Object;"

/-- Cross-module assume-guarantee contract for `CellStateIdAdapter` and
    `CellStateQueriesWrapper.upsertCellState`:
    - `adapterDecode`: `CellStateIdAdapter.decode-jJQ4iw8` matches `Database.Model.decodeCellStateId`.
    - `adapterEncode`: `CellStateIdAdapter.encode-yJf6jx8` matches `Database.Model.encodeCellStateId`.
    - `upsertInsert`: inserting (`$id = null`) returns a boxed `CellStateId(rowId)` matching the
      last inserted row id.
    - `upsertUpdate`: updating (`$id = some existingId`) returns a boxed `CellStateId(existingId)`.
    - `upsertDispatch`: `CellStateQueriesWrapper.upsertCellState-gIV4j7Q` dispatches through the
      suspending transaction and returns the transaction result.
    Discharged against compiled `:database` JVM bytecode in
    `database/lean/proofs/KotlinJvmEquiv/QueriesWrappers.lean`. -/
structure DatabaseCalleeContract {Ext Heap : Type}
    (canInsert : Heap → UInt64 → Prop)
    (canUpdate : Heap → Prop)
    (hasTxResult : Heap → Jvm.JvmVal Ext → Prop)
    (invokeAdapterDecode : Jvm.JvmVal Ext → UInt64 → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (invokeAdapterEncode : Jvm.JvmVal Ext → CellStateIdModel → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (invokeUpsertInsert : Nat → String → String → String → String → String → UInt64 → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (invokeUpsertUpdate : Nat → UInt64 → String → String → String → String → String → UInt64 → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (invokeUpsertWrapper : Nat → Nat → Jvm.JvmVal Ext → Jvm.JvmVal Ext → Jvm.JvmVal Ext →
      Jvm.JvmVal Ext → Jvm.JvmVal Ext → Jvm.JvmVal Ext → Jvm.JvmVal Ext → UInt64 → UInt32 → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap)) : Prop where
  adapterDecode :
    ∀ (selfVal : Jvm.JvmVal Ext) (raw : UInt64) (jh : Jvm.JvmHeap Ext) (hp : Heap),
      ∃ jh' hp',
        invokeAdapterDecode selfVal raw jh hp = some (.i64 (decodeCellStateId raw).value, jh', hp')
  adapterEncode :
    ∀ (selfVal : Jvm.JvmVal Ext) (id : CellStateIdModel) (jh : Jvm.JvmHeap Ext) (hp : Heap),
      ∃ jh' hp',
        invokeAdapterEncode selfVal id jh hp = some (.boxedLong (encodeCellStateId id), jh', hp')
  upsertInsert :
    ∀ (qId : Nat) (name desc ext ser serFile : String) (gen rowId : UInt64) (hp : Heap),
      canInsert hp rowId →
      ∃ retAddr jh' hp',
        invokeUpsertInsert qId name desc ext ser serFile gen hp =
          some (.heapRef retAddr, jh', hp') ∧
        jh'.get? retAddr = some (.instance cellStateIdClass [("value", .i64 rowId)])
  upsertUpdate :
    ∀ (qId : Nat) (existingId : UInt64) (name desc ext ser serFile : String) (gen : UInt64) (hp : Heap),
      canUpdate hp →
      ∃ retAddr jh' hp',
        invokeUpsertUpdate qId existingId name desc ext ser serFile gen hp =
          some (.heapRef retAddr, jh', hp') ∧
        jh'.get? retAddr = some (.instance cellStateIdClass [("value", .i64 existingId)])
  upsertDispatch :
    ∀ (qId contId : Nat) (idVal nameVal descVal extVal serVal serFileVal pcVal rv : Jvm.JvmVal Ext)
      (gen : UInt64) (auto : UInt32) (hp : Heap),
      [idVal, nameVal, descVal, extVal, serVal, serFileVal, pcVal].all
        (fun v => match v with | .heapRef _ => false | _ => v.isRef) = true →
      hasTxResult hp rv →
      ∃ jh' hp',
        invokeUpsertWrapper qId contId idVal nameVal descVal extVal serVal serFileVal pcVal gen auto hp =
          some (rv, jh', hp')

end ComposeLife.Database.Contract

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

/-- Exact JVM class names for SQLDelight entities, driver, lifecycle, and database. -/
def cellStateClass : String := "com/alexvanyo/composelife/database/CellState"
def patternCollectionClass : String := "com/alexvanyo/composelife/database/PatternCollection"
def composeLifeDriverClass : String := "com/alexvanyo/composelife/database/ComposeLifeDriver"
def desktopComposeLifeDriverClass : String :=
  "com/alexvanyo/composelife/database/DesktopComposeLifeDriver"
def composeLifeDriverLifecycleClass : String :=
  "com/alexvanyo/composelife/database/di/ComposeLifeDriverLifecycle"
def composeLifeDatabaseClass : String := "com/alexvanyo/composelife/database/ComposeLifeDatabase"
def composeLifeDatabaseImplClass : String :=
  "com/alexvanyo/composelife/database/database/ComposeLifeDatabaseImpl"

/-- Model of `java.lang.Long.hashCode(long)`. -/
def longHashCodeModel (v : UInt64) : UInt32 :=
  (v ^^^ (v >>> 32)).toUInt32

/-- Model of `CellState.hashCode()`. -/
def cellStateHashCodeModel (row : CellStateRow) : UInt32 :=
  let h0 := longHashCodeModel row.id.value
  let h1 := h0 * 31 + match row.name with | none => 0 | some s => Jvm.javaStringHashCode s
  let h2 := h1 * 31 + match row.description with | none => 0 | some s => Jvm.javaStringHashCode s
  let h3 := h2 * 31 + match row.formatExtension with | none => 0 | some s => Jvm.javaStringHashCode s
  let h4 := h3 * 31 + match row.serializedCellState with | none => 0 | some s => Jvm.javaStringHashCode s
  let h5 := h4 * 31 + match row.serializedCellStateFile with | none => 0 | some s => Jvm.javaStringHashCode s
  let h6 := h5 * 31 + longHashCodeModel row.generation
  let h7 := h6 * 31 + if row.wasAutosaved then 1231 else 1237
  h7 * 31 + match row.patternCollectionId with | none => 0 | some pcId => longHashCodeModel pcId.value

/-- Model of `CellState.toString()`. -/
def cellStateToStringModel (row : CellStateRow) : String :=
  let optStr (o : Option String) : String := match o with | none => "null" | some s => s
  let optPcId (o : Option PatternCollectionIdModel) : String :=
    match o with
    | none => "null"
    | some pcId => "PatternCollectionId(value=" ++ Jvm.i64ToDecimalString pcId.value ++ ")"
  "CellState(id=CellStateId(value=" ++ Jvm.i64ToDecimalString row.id.value ++ ")" ++
    ", name=" ++ optStr row.name ++
    ", description=" ++ optStr row.description ++
    ", formatExtension=" ++ optStr row.formatExtension ++
    ", serializedCellState=" ++ optStr row.serializedCellState ++
    ", serializedCellStateFile=" ++ optStr row.serializedCellStateFile ++
    ", generation=" ++ Jvm.i64ToDecimalString row.generation ++
    ", wasAutosaved=" ++ (if row.wasAutosaved then "true" else "false") ++
    ", patternCollectionId=" ++ optPcId row.patternCollectionId ++ ")"

/-- Model of `PatternCollection.hashCode()`, parameterized by `Instant.hashCode`. -/
def patternCollectionHashCodeModel (hashInstant : String → UInt32) (row : PatternCollectionRow) : UInt32 :=
  let h0 := longHashCodeModel row.id.value
  let h1 := h0 * 31 + Jvm.javaStringHashCode row.sourceUrl
  let h2 := h1 * 31 + match row.lastSuccessfulSync with | none => 0 | some iso => hashInstant iso
  let h3 := h2 * 31 + match row.lastUnsuccessfulSync with | none => 0 | some iso => hashInstant iso
  h3 * 31 + match row.syncFailureMessage with | none => 0 | some s => Jvm.javaStringHashCode s

/-- Model of `PatternCollection.toString()`, parameterized by `Instant.toString`. -/
def patternCollectionToStringModel (formatInstant : String → String) (row : PatternCollectionRow) : String :=
  let optStr (o : Option String) : String := match o with | none => "null" | some s => s
  let optInst (o : Option String) : String :=
    match o with | none => "null" | some iso => formatInstant iso
  "PatternCollection(id=PatternCollectionId(value=" ++ Jvm.i64ToDecimalString row.id.value ++ ")" ++
    ", sourceUrl=" ++ row.sourceUrl ++
    ", lastSuccessfulSynchronizationTimestamp=" ++ optInst row.lastSuccessfulSync ++
    ", lastUnsuccessfulSynchronizationTimestamp=" ++ optInst row.lastUnsuccessfulSync ++
    ", synchronizationFailureMessage=" ++ optStr row.syncFailureMessage ++ ")"

/-- Cross-module assume-guarantee contract for the `CellState` SQLDelight data class:
    constructor, all 9 getters, `copy`, `equals`, `hashCode`, and `toString` match `CellStateRow`.
    Discharged in `database/lean/proofs/KotlinJvmEquiv/EntitiesEquiv.lean`. -/
structure CellStateEntityContract {Ext Heap : Type}
    (mkCellStateHeap : CellStateRow → Jvm.JvmHeap Ext → Nat × Jvm.JvmHeap Ext)
    (optStrVal : Option String → Jvm.JvmVal Ext)
    (optPcIdMatches : Jvm.JvmHeap Ext → Jvm.JvmVal Ext → Option PatternCollectionIdModel → Prop)
    (invokeGetId : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeGetName : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeGetDesc : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeGetFormatExt : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeGetSer : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeGetSerFile : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeGetGen : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeGetWasAutosaved : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeGetPcId : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeHashCode : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeToString : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeEquals : Nat → Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext)) : Prop where
  getId : ∀ row jh hp,
    let (addr, jh') := mkCellStateHeap row jh
    invokeGetId addr jh' hp = some (.i64 row.id.value)
  getName : ∀ row jh hp,
    let (addr, jh') := mkCellStateHeap row jh
    invokeGetName addr jh' hp = some (optStrVal row.name)
  getDescription : ∀ row jh hp,
    let (addr, jh') := mkCellStateHeap row jh
    invokeGetDesc addr jh' hp = some (optStrVal row.description)
  getFormatExtension : ∀ row jh hp,
    let (addr, jh') := mkCellStateHeap row jh
    invokeGetFormatExt addr jh' hp = some (optStrVal row.formatExtension)
  getSerializedCellState : ∀ row jh hp,
    let (addr, jh') := mkCellStateHeap row jh
    invokeGetSer addr jh' hp = some (optStrVal row.serializedCellState)
  getSerializedCellStateFile : ∀ row jh hp,
    let (addr, jh') := mkCellStateHeap row jh
    invokeGetSerFile addr jh' hp = some (optStrVal row.serializedCellStateFile)
  getGeneration : ∀ row jh hp,
    let (addr, jh') := mkCellStateHeap row jh
    invokeGetGen addr jh' hp = some (.i64 row.generation)
  getWasAutosaved : ∀ row jh hp,
    let (addr, jh') := mkCellStateHeap row jh
    invokeGetWasAutosaved addr jh' hp = some (.i32 (if row.wasAutosaved then 1 else 0))
  getPatternCollectionId : ∀ row jh hp,
    let (addr, jh') := mkCellStateHeap row jh
    ∃ v, invokeGetPcId addr jh' hp = some v ∧ optPcIdMatches jh' v row.patternCollectionId
  hashCode : ∀ row jh hp,
    let (addr, jh') := mkCellStateHeap row jh
    invokeHashCode addr jh' hp = some (.i32 (cellStateHashCodeModel row))
  toString : ∀ row jh hp,
    let (addr, jh') := mkCellStateHeap row jh
    invokeToString addr jh' hp = some (.str (cellStateToStringModel row))
  equals : ∀ row1 row2 jh hp,
    let (addr1, jh1) := mkCellStateHeap row1 jh
    let (addr2, jh2) := mkCellStateHeap row2 jh1
    invokeEquals addr1 addr2 jh2 hp = some (.i32 (if row1 == row2 then 1 else 0))

/-- Cross-module assume-guarantee contract for the `PatternCollection` SQLDelight data class:
    constructor, all 5 getters, `copy`, `equals`, `hashCode`, and `toString` match
    `PatternCollectionRow`.
    Discharged in `database/lean/proofs/KotlinJvmEquiv/EntitiesEquiv.lean`. -/
structure PatternCollectionEntityContract {Ext Heap : Type}
    (mkPcHeap : PatternCollectionRow → Jvm.JvmHeap Ext → Nat × Jvm.JvmHeap Ext)
    (optStrVal : Option String → Jvm.JvmVal Ext)
    (optInstantVal : Option String → Jvm.JvmVal Ext)
    (hashInstantOf : Heap → String → UInt32)
    (formatInstantOf : Heap → String → String)
    (invokeGetId : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeGetSourceUrl : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeGetLastOk : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeGetLastErr : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeGetFailMsg : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeHashCode : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeToString : Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext))
    (invokeEquals : Nat → Nat → Jvm.JvmHeap Ext → Heap → Option (Jvm.JvmVal Ext)) : Prop where
  getId : ∀ row jh hp,
    let (addr, jh') := mkPcHeap row jh
    invokeGetId addr jh' hp = some (.i64 row.id.value)
  getSourceUrl : ∀ row jh hp,
    let (addr, jh') := mkPcHeap row jh
    invokeGetSourceUrl addr jh' hp = some (.str row.sourceUrl)
  getLastSuccessfulSync : ∀ row jh hp,
    let (addr, jh') := mkPcHeap row jh
    invokeGetLastOk addr jh' hp = some (optInstantVal row.lastSuccessfulSync)
  getLastUnsuccessfulSync : ∀ row jh hp,
    let (addr, jh') := mkPcHeap row jh
    invokeGetLastErr addr jh' hp = some (optInstantVal row.lastUnsuccessfulSync)
  getSyncFailureMessage : ∀ row jh hp,
    let (addr, jh') := mkPcHeap row jh
    invokeGetFailMsg addr jh' hp = some (optStrVal row.syncFailureMessage)
  hashCode : ∀ row jh hp,
    let (addr, jh') := mkPcHeap row jh
    invokeHashCode addr jh' hp = some (.i32 (patternCollectionHashCodeModel (hashInstantOf hp) row))
  toString : ∀ row jh hp,
    let (addr, jh') := mkPcHeap row jh
    invokeToString addr jh' hp = some (.str (patternCollectionToStringModel (formatInstantOf hp) row))
  equals : ∀ row1 row2 jh hp,
    let (addr1, jh1) := mkPcHeap row1 jh
    let (addr2, jh2) := mkPcHeap row2 jh1
    invokeEquals addr1 addr2 jh2 hp = some (.i32 (if row1 == row2 then 1 else 0))

/-- Cross-module assume-guarantee contract for `ComposeLifeDriverLifecycle.closeDriver(lazyDriver)`:
    - When `lazyDriver.isInitialized() == false`, neither `getValue()` nor `SqlDriver.close()` is
      invoked (no spurious driver initialization on shutdown).
    - When `lazyDriver.isInitialized() == true`, `getValue()`, `getSqlDriver()`, and `close()` are
      invoked in order and close the underlying driver.
    Discharged in `database/lean/proofs/KotlinJvmEquiv/DriverAndLifecycleEquiv.lean`. -/
structure DriverLifecycleContract {Ext Heap : Type}
    (closedDrivers : Heap → List Nat)
    (getValueCalls : Heap → Nat)
    (invokeCloseDriver : Bool → Nat → Jvm.JvmHeap Ext → Heap →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap)) : Prop where
  uninitializedNoOp : ∀ drvId jh hp,
    ∃ jh' hp',
      invokeCloseDriver false drvId jh hp = some (.unit, jh', hp') ∧
      closedDrivers hp' = closedDrivers hp ∧
      getValueCalls hp' = getValueCalls hp
  initializedCloses : ∀ drvId jh hp,
    ∃ jh' hp',
      invokeCloseDriver true drvId jh hp = some (.unit, jh', hp') ∧
      closedDrivers hp' = closedDrivers hp ++ [drvId] ∧
      getValueCalls hp' = getValueCalls hp + 1

end ComposeLife.Database.Contract

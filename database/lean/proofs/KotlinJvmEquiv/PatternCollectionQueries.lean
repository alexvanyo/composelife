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

import Jvm.FastExec
import Jvm.Proofs
import Jvm.Semantics
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode

namespace Database.KotlinJvmVerification
open Database.JvmVerification
open Database.KotlinJvmBytecode

set_option maxRecDepth 2000

/-!
# Symbolic JVM Bytecode Equivalence Proofs for `PatternCollectionQueries`

Covers all 35 lifted JVM bytecode methods for `PatternCollectionQueries` and its nested classes:
- `PatternCollectionQueries$GetPatternCollectionByIdQuery` (8 methods)
- `PatternCollectionQueries$deletePatternCollection$1` (2 methods)
- `PatternCollectionQueries$insertPatternCollection$1` (2 methods)
- `PatternCollectionQueries$updatePatternCollection$1` (2 methods)
- `PatternCollectionQueries` (21 methods)
-/

private def pcqClsQueries : String :=
  "com/alexvanyo/composelife/database/PatternCollectionQueries"

private def pcqClsGetByIdQuery : String :=
  "com/alexvanyo/composelife/database/PatternCollectionQueries$GetPatternCollectionByIdQuery"

private def pcqClsDeleteCont : String :=
  "com/alexvanyo/composelife/database/PatternCollectionQueries$deletePatternCollection$1"

private def pcqClsInsertCont : String :=
  "com/alexvanyo/composelife/database/PatternCollectionQueries$insertPatternCollection$1"

private def pcqClsUpdateCont : String :=
  "com/alexvanyo/composelife/database/PatternCollectionQueries$updatePatternCollection$1"

private def pcqClsPatternCollectionId : String :=
  "com/alexvanyo/composelife/database/PatternCollectionId"

/-- Column adapter slots exposed by `PatternCollection$Adapter`. -/
inductive PcqAdapterKind where
  | idAdapter
  | lastSuccessTsAdapter
  | lastFailureTsAdapter
  deriving DecidableEq, Repr, Inhabited

/-- Auditable driver, statement, and notification events recorded during execution. -/
inductive PcqEvent where
  | addListener (driverId : Nat) (keys : List String) (listenerId : Nat)
  | removeListener (driverId : Nat) (keys : List String) (listenerId : Nat)
  | executeQuery (driverId : Nat) (id : UInt32) (sql : String) (paramCount : UInt32)
  | execute (driverId : Nat) (id : UInt32) (sql : String) (paramCount : UInt32)
  | notifyQueries (id : UInt32) (bsmArg : String)
  | bindLong (stmtId : Nat) (idx : UInt32) (val : Option UInt64)
  | bindString (stmtId : Nat) (idx : UInt32) (val : Option String)
  | emitTable (emitId : Nat) (table : String)
  deriving DecidableEq, Repr, Inhabited

/-- Domain-specific JVM extension values for `PatternCollectionQueries` verification. -/
inductive PcqExt where
  | driver (id : Nat)
  | listener (id : Nat)
  | cursor (id : Nat)
  | stmt (id : Nat)
  | pcAdapter (id : Nat)
  | colAdapter (kind : PcqAdapterKind)
  | instant (iso : String)
  | fn1 (id : Nat)
  | fn5 (id : Nat)
  | getPatternCollectionsMapper2
  | getPatternCollectionByIdMapper2
  | lambda (bsmArg : String)
  | query (id : UInt32) (keys : List String) (fileName methodName sql bsmArg : String)
  | execQuery (id : UInt32) (fileName methodName sql bsmArg : String)
  | queryResult (tag : String) (rows : UInt64)
  | mappedRow (fn5Id : Nat) (id : UInt64) (url : String) (okTs errTs msg : Option String)
  | continuation (id : Nat)
  | coroutineSuspended
  | longBox (v : UInt64)
  | unit
  | throwable (msg : String)
  deriving DecidableEq, Repr, Inhabited

/-- Abstract SQLDelight driver/cursor/adapter heap state for `PatternCollectionQueries`.
`eventLog` records driver/statement/notification events in reverse chronological order (head = most recent). -/
structure PcqHeap where
  eventLog : List PcqEvent := []
  cursorId : UInt64 := 0
  cursorUrl : String := ""
  cursorOkTs : Option String := none
  cursorErrTs : Option String := none
  cursorMsg : Option String := none
  encodeInstant : String → String := id
  decodeInstant : String → String := id
  awaitRows : UInt64 := 1
  awaitSuspended : Bool := false

abbrev PcqVal := Jvm.JvmVal PcqExt
abbrev PcqState := Jvm.JvmState PcqExt PcqHeap

def pcqInitState (slots : List (Nat × PcqVal))
    (hp : PcqHeap := {}) (jh : Jvm.JvmHeap PcqExt := {}) : PcqState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def pcqExtractStrArray (jh : Jvm.JvmHeap PcqExt) (addr : Nat) : Option (List String) :=
  match jh.get? addr with
  | some (.objArray _ elems) =>
    some (elems.toList.filterMap fun v => match v with | .str s => some s | _ => none)
  | _ => none

private def pcqValToOptStr? : PcqVal → Option (Option String)
  | .null => some none
  | .str s => some (some s)
  | _ => none

private def pcqValToOptInstant? : PcqVal → Option (Option String)
  | .null => some none
  | .ext (.instant iso) => some (some iso)
  | _ => none

private def pcqValToOptLong? : PcqVal → Option (Option UInt64)
  | .null => some none
  | .boxedLong v => some (some v)
  | .ext (.longBox v) => some (some v)
  | _ => none

private def pcqReadField (jh : Jvm.JvmHeap PcqExt) (addr : Nat) (expectedCls field : String) :
    Option PcqVal :=
  match jh.get? addr with
  | some (.instance objCls fields) =>
    if objCls == expectedCls then
      (fields.find? (fun (f, _) => f == field)).map Prod.snd
    else none
  | _ => none

private def pcqSupertypes (subCls : String) : List String :=
  match subCls with
  | "com/alexvanyo/composelife/database/PatternCollectionQueries$GetPatternCollectionByIdQuery" =>
    ["app/cash/sqldelight/Query", "app/cash/sqldelight/ExecutableQuery"]
  | "com/alexvanyo/composelife/database/PatternCollectionQueries$deletePatternCollection$1" =>
    ["kotlin/coroutines/jvm/internal/ContinuationImpl", "kotlin/coroutines/Continuation"]
  | "com/alexvanyo/composelife/database/PatternCollectionQueries$insertPatternCollection$1" =>
    ["kotlin/coroutines/jvm/internal/ContinuationImpl", "kotlin/coroutines/Continuation"]
  | "com/alexvanyo/composelife/database/PatternCollectionQueries$updatePatternCollection$1" =>
    ["kotlin/coroutines/jvm/internal/ContinuationImpl", "kotlin/coroutines/Continuation"]
  | "com/alexvanyo/composelife/database/PatternCollectionQueries" =>
    ["app/cash/sqldelight/SuspendingTransacterImpl", "app/cash/sqldelight/BaseTransacterImpl",
     "app/cash/sqldelight/SuspendingTransacter"]
  | "com/alexvanyo/composelife/database/PatternCollectionQueries$getPatternCollections$2" =>
    ["kotlin/jvm/functions/Function5"]
  | "com/alexvanyo/composelife/database/PatternCollectionQueries$getPatternCollectionById$2" =>
    ["kotlin/jvm/functions/Function5"]
  | _ => []

private def pcqIsSubtypeOf (subCls supCls : String) : Bool :=
  (pcqSupertypes subCls).contains supCls || Jvm.defaultIsSubtypeOf subCls supCls

private def pcqExtInstanceOf (c : String) (ext : PcqExt) : Bool :=
  if c == "java/lang/Object" then true
  else match ext with
  | .driver _ => c == "app/cash/sqldelight/db/SqlDriver"
  | .listener _ => c == "app/cash/sqldelight/Query$Listener"
  | .cursor _ => c == "app/cash/sqldelight/db/SqlCursor"
  | .stmt _ => c == "app/cash/sqldelight/db/SqlPreparedStatement"
  | .pcAdapter _ => c == "com/alexvanyo/composelife/database/PatternCollection$Adapter"
  | .colAdapter _ => c == "app/cash/sqldelight/ColumnAdapter"
  | .instant _ => c == "kotlin/time/Instant"
  | .fn1 _ => c == "kotlin/jvm/functions/Function1"
  | .lambda _ => c == "kotlin/jvm/functions/Function1"
  | .fn5 _ => c == "kotlin/jvm/functions/Function5"
  | .getPatternCollectionsMapper2 => c == "kotlin/jvm/functions/Function5"
  | .getPatternCollectionByIdMapper2 => c == "kotlin/jvm/functions/Function5"
  | .query _ _ _ _ _ _ => c == "app/cash/sqldelight/Query" || c == "app/cash/sqldelight/ExecutableQuery"
  | .execQuery _ _ _ _ _ => c == "app/cash/sqldelight/ExecutableQuery"
  | .queryResult _ _ => c == "app/cash/sqldelight/db/QueryResult"
  | .continuation _ => c == "kotlin/coroutines/Continuation"
  | .longBox _ => c == "java/lang/Number" || c == "java/lang/Long"
  | _ => false

private def pcqCheckInstanceOf (cls : String) (v : PcqVal) : Bool :=
  Jvm.defaultCheckInstanceOf pcqExtInstanceOf cls v

private def pcqCheckCast (cls : String) (v : PcqVal) : Option PcqVal :=
  match v with
  | .boxedLong _ =>
    if cls == "java/lang/Number" || cls == "java/lang/Long" || cls == "java/lang/Object" then some v else none
  | .str _ =>
    if cls == "java/lang/String" || cls == "java/lang/CharSequence" || cls == "java/lang/Object" then some v else none
  | _ =>
    Jvm.defaultCheckCast (fun c ext => if pcqExtInstanceOf c ext then some (.ext ext) else none) cls v

private def pcqBeqRefExt : PcqExt → PcqExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, .longBox _ | .longBox _, .coroutineSuspended => some false
  | .coroutineSuspended, .unit | .unit, .coroutineSuspended => some false
  | .unit, .unit => some true
  | _, _ => none

private def pcqExtDisjointFromHeap : PcqExt → Bool
  | .coroutineSuspended => true
  | _ => false

private def pcqResolveStatic (st : PcqState) (cls field _desc : String) : Option PcqVal :=
  match cls, field with
  | "kotlin/Unit", "INSTANCE" => some (.ext .unit)
  | "com/alexvanyo/composelife/database/PatternCollectionQueries$getPatternCollections$2", "INSTANCE" =>
    some (.ext .getPatternCollectionsMapper2)
  | "com/alexvanyo/composelife/database/PatternCollectionQueries$getPatternCollectionById$2", "INSTANCE" =>
    some (.ext .getPatternCollectionByIdMapper2)
  | _, _ => st.jvmHeap.getStatic? cls field

private def pcqBaseStepInvokeSpecial (st : PcqState) (cls method _desc : String) :
    Sum (Option PcqState) (Option PcqVal) :=
  match cls with
  | "app/cash/sqldelight/Query" =>
    match method with
    | "<init>" =>
      match st.stack with
      | _mapper :: .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if pcqIsSubtypeOf objCls "app/cash/sqldelight/Query" then
            .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | _ => .inr none
      | _ => .inr none
    | _ => .inr none
  | "app/cash/sqldelight/SuspendingTransacterImpl" =>
    match method with
    | "<init>" =>
      match st.stack with
      | driverVal :: .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls fields) =>
          if pcqIsSubtypeOf objCls "app/cash/sqldelight/SuspendingTransacterImpl" then
            let fields' := ("driver", driverVal) :: fields.filter (fun (f, _) => f != "driver")
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              jvmHeap := st.jvmHeap.set addr (.instance objCls fields')
            })
          else .inr none
        | _ => .inr none
      | _ => .inr none
    | _ => .inr none
  | "kotlin/coroutines/jvm/internal/ContinuationImpl" =>
    match method with
    | "<init>" =>
      match st.stack with
      | _cont :: .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if pcqIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/ContinuationImpl" then
            .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | _ => .inr none
      | _ => .inr none
    | _ => .inr none
  | "java/lang/IllegalStateException" =>
    match method with
    | "<init>" =>
      match st.stack with
      | .str msg :: .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance "java/lang/IllegalStateException" _) =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            jvmHeap := st.jvmHeap.set addr (.instance "java/lang/IllegalStateException" [("message", .str msg)])
          })
        | _ => .inr none
      | _ => .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueries$GetPatternCollectionByIdQuery" =>
    match method with
    | "<init>" =>
      match st.stack with
      | .null :: mapperVal :: .i64 id :: outerVal :: .heapRef addr :: rest =>
        if mapperVal.isNull then .inr none
        else match st.jvmHeap.get? addr with
          | some (.instance _ _) =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              jvmHeap := st.jvmHeap.set addr (.instance pcqClsGetByIdQuery [("id", .i64 id), ("this$0", outerVal)])
            })
          | _ => .inr none
      | mapperVal :: .i64 id :: outerVal :: .heapRef addr :: rest =>
        if mapperVal.isNull then .inr none
        else match st.jvmHeap.get? addr with
          | some (.instance _ _) =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              jvmHeap := st.jvmHeap.set addr (.instance pcqClsGetByIdQuery [("id", .i64 id), ("this$0", outerVal)])
            })
          | _ => .inr none
      | _ => .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueries$deletePatternCollection$1" =>
    match method with
    | "<init>" =>
      match st.stack with
      | _cont :: outerVal :: .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance _ _) =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            jvmHeap := st.jvmHeap.set addr
              (.instance pcqClsDeleteCont [("label", .i32 0), ("result", .ext .unit), ("this$0", outerVal)])
          })
        | _ => .inr none
      | _ => .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueries$insertPatternCollection$1" =>
    match method with
    | "<init>" =>
      match st.stack with
      | _cont :: outerVal :: .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance _ _) =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            jvmHeap := st.jvmHeap.set addr
              (.instance pcqClsInsertCont [("label", .i32 0), ("result", .ext .unit), ("this$0", outerVal)])
          })
        | _ => .inr none
      | _ => .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueries$updatePatternCollection$1" =>
    match method with
    | "<init>" =>
      match st.stack with
      | _cont :: outerVal :: .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance _ _) =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            jvmHeap := st.jvmHeap.set addr
              (.instance pcqClsUpdateCont [("label", .i32 0), ("result", .ext .unit), ("this$0", outerVal)])
          })
        | _ => .inr none
      | _ => .inr none
    | _ => .inr none
  | _ => .inr none

private def pcqBaseStepInvokeStatic (st : PcqState) (cls method _desc : String) :
    Sum (Option PcqState) (Option PcqVal) :=
  match cls with
  | "kotlin/jvm/internal/Intrinsics" =>
    match method with
    | "checkNotNull" =>
      match st.stack with
      | obj :: rest =>
        if obj.isNull then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _ => .inr none
  | "kotlin/coroutines/intrinsics/IntrinsicsKt" =>
    match method with
    | "getCOROUTINE_SUSPENDED" =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: st.stack })
    | _ => .inr none
  | "kotlin/ResultKt" =>
    match method with
    | "throwOnFailure" =>
      match st.stack with
      | v :: rest =>
        match v with
        | .ext (.throwable _) => .inr none
        | _ => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _ => .inr none
  | "kotlin/coroutines/jvm/internal/SpillingKt" =>
    match method with
    | "nullOutSpilledVariable" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
      | _ => .inr none
    | _ => .inr none
  | "kotlin/coroutines/jvm/internal/Boxing" =>
    match method with
    | "boxInt" =>
      match st.stack with
      | .i32 v :: rest => .inl (some { st with pc := st.pc + 1, stack := .boxedInt v :: rest })
      | _ => .inr none
    | "boxLong" =>
      match st.stack with
      | .i64 v :: rest => .inl (some { st with pc := st.pc + 1, stack := .boxedLong v :: rest })
      | _ => .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionId" =>
    match method with
    | "box-impl" =>
      match st.stack with
      | .i64 v :: rest =>
        let (addr, jh') := st.jvmHeap.alloc (.instance pcqClsPatternCollectionId [("value", .i64 v)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
      | _ => .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueries" =>
    match method with
    | "access$getDriver" =>
      match st.stack with
      | .heapRef addr :: rest =>
        match pcqReadField st.jvmHeap addr pcqClsQueries "driver" with
        | some drv => .inl (some { st with pc := st.pc + 1, stack := drv :: rest })
        | none => .inr none
      | _ => .inr none
    | "access$getPatternCollectionAdapter$p" =>
      match st.stack with
      | .heapRef addr :: rest =>
        match pcqReadField st.jvmHeap addr pcqClsQueries "patternCollectionAdapter" with
        | some ad => .inl (some { st with pc := st.pc + 1, stack := ad :: rest })
        | none => .inr none
      | _ => .inr none
    | _ => .inr none
  | "app/cash/sqldelight/QueryKt" =>
    match method with
    | "Query" =>
      match st.stack with
      | .ext (.lambda bsmArg) :: .str sql :: .str methodName :: .str fileName ::
          .ext (.driver _) :: .heapRef arrAddr :: .i32 id :: rest =>
        match pcqExtractStrArray st.jvmHeap arrAddr with
        | some keys =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .ext (.query id keys fileName methodName sql bsmArg) :: rest
          })
        | none => .inr none
      | .ext (.lambda bsmArg) :: .str sql :: .str methodName :: .str fileName ::
          .ext (.driver _) :: .i32 id :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.execQuery id fileName methodName sql bsmArg) :: rest
        })
      | _ => .inr none
    | _ => .inr none
  | _ => .inr none

private def pcqBaseStepInvokeVirtual (st : PcqState) (cls method _desc : String) :
    Sum (Option PcqState) (Option PcqVal) :=
  match cls with
  | "java/lang/Number" =>
    match method with
    | "longValue" =>
      match st.stack with
      | .ext (.longBox v) :: rest => .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
      | _ => .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueries" =>
    match method with
    | "getDriver" =>
      match st.stack with
      | .heapRef addr :: rest =>
        match pcqReadField st.jvmHeap addr pcqClsQueries "driver" with
        | some drv => .inl (some { st with pc := st.pc + 1, stack := drv :: rest })
        | none => .inr none
      | _ => .inr none
    | "notifyQueries" =>
      match st.stack with
      | .ext (.lambda bsmArg) :: .i32 id :: .heapRef _ :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with eventLog := .notifyQueries id bsmArg :: st.heap.eventLog }
        })
      | _ => .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollection$Adapter" =>
    match method with
    | "getIdAdapter" =>
      match st.stack with
      | .ext (.pcAdapter _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.colAdapter .idAdapter) :: rest })
      | _ => .inr none
    | "getLastSuccessfulSynchronizationTimestampAdapter" =>
      match st.stack with
      | .ext (.pcAdapter _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.colAdapter .lastSuccessTsAdapter) :: rest })
      | _ => .inr none
    | "getLastUnsuccessfulSynchronizationTimestampAdapter" =>
      match st.stack with
      | .ext (.pcAdapter _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.colAdapter .lastFailureTsAdapter) :: rest })
      | _ => .inr none
    | _ => .inr none
  | _ => .inr none

private def pcqBaseStepInvokeInterface (st : PcqState) (cls method _desc : String) :
    Sum (Option PcqState) (Option PcqVal) :=
  match cls with
  | "app/cash/sqldelight/db/SqlDriver" =>
    match method with
    | "addListener" =>
      match st.stack with
      | .ext (.listener listenerId) :: .heapRef arrAddr :: .ext (.driver driverId) :: rest =>
        match pcqExtractStrArray st.jvmHeap arrAddr with
        | some keys =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with eventLog := .addListener driverId keys listenerId :: st.heap.eventLog }
          })
        | none => .inr none
      | _ => .inr none
    | "removeListener" =>
      match st.stack with
      | .ext (.listener listenerId) :: .heapRef arrAddr :: .ext (.driver driverId) :: rest =>
        match pcqExtractStrArray st.jvmHeap arrAddr with
        | some keys =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with eventLog := .removeListener driverId keys listenerId :: st.heap.eventLog }
          })
        | none => .inr none
      | _ => .inr none
    | "executeQuery" =>
      match st.stack with
      | .ext (.lambda _) :: .i32 paramCount :: _mapper :: .str sql :: .boxedInt id ::
          .ext (.driver driverId) :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.queryResult sql st.heap.awaitRows) :: rest
          heap := { st.heap with eventLog := .executeQuery driverId id sql paramCount :: st.heap.eventLog }
        })
      | _ => .inr none
    | "execute" =>
      match st.stack with
      | .ext (.lambda _) :: .i32 paramCount :: .str sql :: .boxedInt id ::
          .ext (.driver driverId) :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.queryResult sql st.heap.awaitRows) :: rest
          heap := { st.heap with eventLog := .execute driverId id sql paramCount :: st.heap.eventLog }
        })
      | _ => .inr none
    | _ => .inr none
  | "app/cash/sqldelight/db/QueryResult" =>
    match method with
    | "await" =>
      match st.stack with
      | _cont :: .ext (.queryResult _ rows) :: rest =>
        let ret : PcqVal :=
          if st.heap.awaitSuspended then .ext .coroutineSuspended
          else .ext (.longBox rows)
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _ => .inr none
    | _ => .inr none
  | "app/cash/sqldelight/db/SqlCursor" =>
    match method with
    | "getLong" =>
      match st.stack with
      | .i32 idx :: .ext (.cursor _) :: rest =>
        if idx == 0 then
          .inl (some { st with pc := st.pc + 1, stack := .boxedLong st.heap.cursorId :: rest })
        else .inr none
      | _ => .inr none
    | "getString" =>
      match st.stack with
      | .i32 idx :: .ext (.cursor _) :: rest =>
        if idx == 1 then
          .inl (some { st with pc := st.pc + 1, stack := .str st.heap.cursorUrl :: rest })
        else if idx == 2 then
          let v : PcqVal := match st.heap.cursorOkTs with | some s => .str s | none => .null
          .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        else if idx == 3 then
          let v : PcqVal := match st.heap.cursorErrTs with | some s => .str s | none => .null
          .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        else if idx == 4 then
          let v : PcqVal := match st.heap.cursorMsg with | some s => .str s | none => .null
          .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        else .inr none
      | _ => .inr none
    | _ => .inr none
  | "app/cash/sqldelight/db/SqlPreparedStatement" =>
    match method with
    | "bindLong" =>
      match st.stack with
      | val :: .i32 idx :: .ext (.stmt stmtId) :: rest =>
        match pcqValToOptLong? val with
        | some v? =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with eventLog := .bindLong stmtId idx v? :: st.heap.eventLog }
          })
        | none => .inr none
      | _ => .inr none
    | "bindString" =>
      match st.stack with
      | val :: .i32 idx :: .ext (.stmt stmtId) :: rest =>
        match pcqValToOptStr? val with
        | some s? =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with eventLog := .bindString stmtId idx s? :: st.heap.eventLog }
          })
        | none => .inr none
      | _ => .inr none
    | _ => .inr none
  | "app/cash/sqldelight/ColumnAdapter" =>
    match method with
    | "decode" =>
      match st.stack with
      | arg :: .ext (.colAdapter kind) :: rest =>
        match kind, arg with
        | .idAdapter, .boxedLong v =>
          let (addr, jh') := st.jvmHeap.alloc (.instance pcqClsPatternCollectionId [("value", .i64 v)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
        | .lastSuccessTsAdapter, .str s =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.instant (st.heap.decodeInstant s)) :: rest })
        | .lastFailureTsAdapter, .str s =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.instant (st.heap.decodeInstant s)) :: rest })
        | _, _ => .inr none
      | _ => .inr none
    | "encode" =>
      match st.stack with
      | arg :: .ext (.colAdapter kind) :: rest =>
        match kind, arg with
        | .idAdapter, .heapRef addr =>
          match pcqReadField st.jvmHeap addr pcqClsPatternCollectionId "value" with
          | some (.i64 v) => .inl (some { st with pc := st.pc + 1, stack := .boxedLong v :: rest })
          | _ => .inr none
        | .lastSuccessTsAdapter, .ext (.instant iso) =>
          .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.encodeInstant iso) :: rest })
        | .lastFailureTsAdapter, .ext (.instant iso) =>
          .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.encodeInstant iso) :: rest })
        | _, _ => .inr none
      | _ => .inr none
    | _ => .inr none
  | "kotlin/jvm/functions/Function1" =>
    match method with
    | "invoke" =>
      match st.stack with
      | .str tbl :: .ext (.fn1 emitId) :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext .unit :: rest
          heap := { st.heap with eventLog := .emitTable emitId tbl :: st.heap.eventLog }
        })
      | _ => .inr none
    | _ => .inr none
  | "kotlin/jvm/functions/Function5" =>
    match method with
    | "invoke" =>
      match st.stack with
      | msgVal :: errTsVal :: okTsVal :: .str url :: .heapRef idAddr :: .ext (.fn5 fn5Id) :: rest =>
        match pcqReadField st.jvmHeap idAddr pcqClsPatternCollectionId "value",
            pcqValToOptInstant? okTsVal, pcqValToOptInstant? errTsVal, pcqValToOptStr? msgVal with
        | some (.i64 id), some okTs, some errTs, some msg =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .ext (.mappedRow fn5Id id url okTs errTs msg) :: rest
          })
        | _, _, _, _ => .inr none
      | _ => .inr none
    | _ => .inr none
  | _ => .inr none

private def pcqBaseStepInvokeDynamic (st : PcqState) (bsmKind bsmArg _desc : String) :
    Sum (Option PcqState) (Option PcqVal) :=
  if bsmKind != "LambdaMetafactory" then .inr none
  else match st.stack with
  | .str _ :: _ =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda bsmArg) :: st.stack })
  | .i32 _ :: _ =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda bsmArg) :: st.stack })
  | .i64 _ :: .heapRef _ :: .i32 n :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda bsmArg) :: .i32 n :: rest })
  | .i64 _ :: .heapRef _ :: _ :: _ :: _ :: _ :: .i32 n :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda bsmArg) :: .i32 n :: rest })
  | .heapRef _ :: .heapRef _ :: .i32 n :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda bsmArg) :: .i32 n :: rest })
  | .heapRef _ :: .ext _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda bsmArg) :: rest })
  | .heapRef _ :: _ :: _ :: _ :: _ :: .i32 n :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda bsmArg) :: .i32 n :: rest })
  | _ => .inr none

/-- Non-recursive base hooks for `PatternCollectionQueries` leaf JVM operations. -/
def pcqBaseHooks : Jvm.JvmHooks PcqExt PcqHeap where
  isSubtypeOf := pcqIsSubtypeOf
  checkInstanceOf := pcqCheckInstanceOf
  checkCast := pcqCheckCast
  beqRefExt := pcqBeqRefExt
  extDisjointFromHeap := pcqExtDisjointFromHeap
  resolveStatic := pcqResolveStatic
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := pcqBaseStepInvokeSpecial
  stepInvokeStatic := pcqBaseStepInvokeStatic
  stepInvokeVirtual := pcqBaseStepInvokeVirtual
  stepInvokeInterface := pcqBaseStepInvokeInterface
  stepInvokeDynamic := pcqBaseStepInvokeDynamic

local instance : Jvm.HasDefaultIsZero pcqBaseHooks := ⟨rfl⟩

private def pcqStepInvokeSpecial (st : PcqState) (cls method desc : String) :
    Sum (Option PcqState) (Option PcqVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/PatternCollectionQueries$GetPatternCollectionByIdQuery" =>
    match method with
    | "<init>" =>
      match st.stack with
      | .ext (.fn1 mapperId) :: .i64 id :: outerVal :: .heapRef addr :: rest =>
        match Jvm.runJvmRes pcqBaseHooks 20 PatternCollectionQueries_GetPatternCollectionByIdQuery_init_prog
            (pcqInitState [(0, .heapRef addr), (1, outerVal), (2, .i64 id), (4, .ext (.fn1 mapperId))]
              st.heap st.jvmHeap) with
        | some (.unit, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | _ => .inr none
      | _ => pcqBaseHooks.stepInvokeSpecial st cls method desc
    | _ => pcqBaseHooks.stepInvokeSpecial st cls method desc
  | _ => pcqBaseHooks.stepInvokeSpecial st cls method desc

private def pcqStepInvokeVirtual (st : PcqState) (cls method desc : String) :
    Sum (Option PcqState) (Option PcqVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/PatternCollectionQueries" =>
    match method with
    | "getPatternCollections" =>
      match st.stack with
      | mapperVal :: self :: rest =>
        match Jvm.runJvmRes pcqBaseHooks 30 PatternCollectionQueries_getPatternCollections_prog
            (pcqInitState [(0, self), (1, mapperVal)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _ => .inr none
    | "getPatternCollectionById-C90Xh4g" =>
      match st.stack with
      | mapperVal :: .i64 id :: self :: rest =>
        match Jvm.runJvmRes pcqBaseHooks 30 PatternCollectionQueries_getPatternCollectionById_prog
            (pcqInitState [(0, self), (1, .i64 id), (3, mapperVal)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _ => .inr none
    | "deletePatternCollection-C90Xh4g" =>
      match st.stack with
      | cont :: .i64 id :: self :: rest =>
        match Jvm.runJvmRes pcqBaseHooks 100 PatternCollectionQueries_deletePatternCollection_prog
            (pcqInitState [(0, self), (1, .i64 id), (3, cont)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _ => .inr none
    | "insertPatternCollection" =>
      match st.stack with
      | cont :: msg :: errTs :: okTs :: url :: self :: rest =>
        match Jvm.runJvmRes pcqBaseHooks 140 PatternCollectionQueries_insertPatternCollection_prog
            (pcqInitState [(0, self), (1, url), (2, okTs), (3, errTs), (4, msg), (5, cont)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _ => .inr none
    | "updatePatternCollection-pDrpMUY" =>
      match st.stack with
      | cont :: .i64 id :: msg :: errTs :: okTs :: url :: self :: rest =>
        match Jvm.runJvmRes pcqBaseHooks 150 PatternCollectionQueries_updatePatternCollection_prog
            (pcqInitState [(0, self), (1, url), (2, okTs), (3, errTs), (4, msg), (5, .i64 id), (7, cont)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _ => .inr none
    | _ => pcqBaseHooks.stepInvokeVirtual st cls method desc
  | _ => pcqBaseHooks.stepInvokeVirtual st cls method desc

/-- 1-level dispatch hooks extending `pcqBaseHooks` for intra-class delegating methods and continuations. -/
def pcqHooks : Jvm.JvmHooks PcqExt PcqHeap :=
  { pcqBaseHooks with
    stepInvokeSpecial := pcqStepInvokeSpecial
    stepInvokeVirtual := pcqStepInvokeVirtual }

local instance : Jvm.HasDefaultIsZero pcqHooks := ⟨rfl⟩

private theorem pcq_step_getByIdQuery_init
    {pc addr mapperId : Nat} {id : UInt64} {outerVal : PcqVal} {rest : List PcqVal}
    {locs : Nat → PcqVal} {jh : Jvm.JvmHeap PcqExt} {hp : PcqHeap} {endSt : PcqState}
    (hsub : Jvm.runJvmRes pcqBaseHooks 20 PatternCollectionQueries_GetPatternCollectionByIdQuery_init_prog
      (pcqInitState [(0, .heapRef addr), (1, outerVal), (2, .i64 id), (4, .ext (.fn1 mapperId))] hp jh) =
      some (.unit, endSt)) :
    Jvm.stepInstr pcqHooks
      (.invokespecial pcqClsGetByIdQuery "<init>"
        "(Lcom/alexvanyo/composelife/database/PatternCollectionQueries;JLkotlin/jvm/functions/Function1;)V")
      ⟨pc, .ext (.fn1 mapperId) :: .i64 id :: outerVal :: .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  have h1 :
      Jvm.stepInstr pcqHooks
        (.invokespecial pcqClsGetByIdQuery "<init>"
          "(Lcom/alexvanyo/composelife/database/PatternCollectionQueries;JLkotlin/jvm/functions/Function1;)V")
        ⟨pc, .ext (.fn1 mapperId) :: .i64 id :: outerVal :: .heapRef addr :: rest, locs, jh, hp⟩ =
      (match Jvm.runJvmRes pcqBaseHooks 20 PatternCollectionQueries_GetPatternCollectionByIdQuery_init_prog
          (pcqInitState [(0, .heapRef addr), (1, outerVal), (2, .i64 id), (4, .ext (.fn1 mapperId))] hp jh) with
        | some (.unit, st') =>
          Sum.inl (some (⟨pc + 1, rest, locs, st'.jvmHeap, st'.heap⟩ : PcqState))
        | _ => Sum.inr none) := by jvm_rfl
  rw [h1, hsub]

private theorem pcq_step_getPatternCollections
    {pc : Nat} {self mapperVal retVal : PcqVal} {rest : List PcqVal}
    {locs : Nat → PcqVal} {jh : Jvm.JvmHeap PcqExt} {hp : PcqHeap} {endSt : PcqState}
    (hsub : Jvm.runJvmRes pcqBaseHooks 30 PatternCollectionQueries_getPatternCollections_prog
      (pcqInitState [(0, self), (1, mapperVal)] hp jh) = some (retVal, endSt)) :
    Jvm.stepInstr pcqHooks
      (.invokevirtual pcqClsQueries "getPatternCollections"
        "(Lkotlin/jvm/functions/Function5;)Lapp/cash/sqldelight/Query;")
      ⟨pc, mapperVal :: self :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, retVal :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  have h1 :
      Jvm.stepInstr pcqHooks
        (.invokevirtual pcqClsQueries "getPatternCollections"
          "(Lkotlin/jvm/functions/Function5;)Lapp/cash/sqldelight/Query;")
        ⟨pc, mapperVal :: self :: rest, locs, jh, hp⟩ =
      (match Jvm.runJvmRes pcqBaseHooks 30 PatternCollectionQueries_getPatternCollections_prog
          (pcqInitState [(0, self), (1, mapperVal)] hp jh) with
        | some (rv, st') =>
          Sum.inl (some (⟨pc + 1, rv :: rest, locs, st'.jvmHeap, st'.heap⟩ : PcqState))
        | none => Sum.inr none) := by jvm_rfl
  rw [h1, hsub]

private theorem pcq_step_getPatternCollectionById
    {pc : Nat} {id : UInt64} {self mapperVal retVal : PcqVal} {rest : List PcqVal}
    {locs : Nat → PcqVal} {jh : Jvm.JvmHeap PcqExt} {hp : PcqHeap} {endSt : PcqState}
    (hsub : Jvm.runJvmRes pcqBaseHooks 30 PatternCollectionQueries_getPatternCollectionById_prog
      (pcqInitState [(0, self), (1, .i64 id), (3, mapperVal)] hp jh) = some (retVal, endSt)) :
    Jvm.stepInstr pcqHooks
      (.invokevirtual pcqClsQueries "getPatternCollectionById-C90Xh4g"
        "(JLkotlin/jvm/functions/Function5;)Lapp/cash/sqldelight/Query;")
      ⟨pc, mapperVal :: .i64 id :: self :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, retVal :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  have h1 :
      Jvm.stepInstr pcqHooks
        (.invokevirtual pcqClsQueries "getPatternCollectionById-C90Xh4g"
          "(JLkotlin/jvm/functions/Function5;)Lapp/cash/sqldelight/Query;")
        ⟨pc, mapperVal :: .i64 id :: self :: rest, locs, jh, hp⟩ =
      (match Jvm.runJvmRes pcqBaseHooks 30 PatternCollectionQueries_getPatternCollectionById_prog
          (pcqInitState [(0, self), (1, .i64 id), (3, mapperVal)] hp jh) with
        | some (rv, st') =>
          Sum.inl (some (⟨pc + 1, rv :: rest, locs, st'.jvmHeap, st'.heap⟩ : PcqState))
        | none => Sum.inr none) := by jvm_rfl
  rw [h1, hsub]

private theorem pcq_step_deletePatternCollection
    {pc : Nat} {id : UInt64} {self cont retVal : PcqVal} {rest : List PcqVal}
    {locs : Nat → PcqVal} {jh : Jvm.JvmHeap PcqExt} {hp : PcqHeap} {endSt : PcqState}
    (hsub : Jvm.runJvmRes pcqBaseHooks 100 PatternCollectionQueries_deletePatternCollection_prog
      (pcqInitState [(0, self), (1, .i64 id), (3, cont)] hp jh) = some (retVal, endSt)) :
    Jvm.stepInstr pcqHooks
      (.invokevirtual pcqClsQueries "deletePatternCollection-C90Xh4g"
        "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;")
      ⟨pc, cont :: .i64 id :: self :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, retVal :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  have h1 :
      Jvm.stepInstr pcqHooks
        (.invokevirtual pcqClsQueries "deletePatternCollection-C90Xh4g"
          "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        ⟨pc, cont :: .i64 id :: self :: rest, locs, jh, hp⟩ =
      (match Jvm.runJvmRes pcqBaseHooks 100 PatternCollectionQueries_deletePatternCollection_prog
          (pcqInitState [(0, self), (1, .i64 id), (3, cont)] hp jh) with
        | some (rv, st') =>
          Sum.inl (some (⟨pc + 1, rv :: rest, locs, st'.jvmHeap, st'.heap⟩ : PcqState))
        | none => Sum.inr none) := by jvm_rfl
  rw [h1, hsub]

private theorem pcq_step_insertPatternCollection
    {pc : Nat} {self url okTs errTs msg cont retVal : PcqVal} {rest : List PcqVal}
    {locs : Nat → PcqVal} {jh : Jvm.JvmHeap PcqExt} {hp : PcqHeap} {endSt : PcqState}
    (hsub : Jvm.runJvmRes pcqBaseHooks 140 PatternCollectionQueries_insertPatternCollection_prog
      (pcqInitState [(0, self), (1, url), (2, okTs), (3, errTs), (4, msg), (5, cont)] hp jh) =
      some (retVal, endSt)) :
    Jvm.stepInstr pcqHooks
      (.invokevirtual pcqClsQueries "insertPatternCollection"
        "(Ljava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
      ⟨pc, cont :: msg :: errTs :: okTs :: url :: self :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, retVal :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  have h1 :
      Jvm.stepInstr pcqHooks
        (.invokevirtual pcqClsQueries "insertPatternCollection"
          "(Ljava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        ⟨pc, cont :: msg :: errTs :: okTs :: url :: self :: rest, locs, jh, hp⟩ =
      (match Jvm.runJvmRes pcqBaseHooks 140 PatternCollectionQueries_insertPatternCollection_prog
          (pcqInitState [(0, self), (1, url), (2, okTs), (3, errTs), (4, msg), (5, cont)] hp jh) with
        | some (rv, st') =>
          Sum.inl (some (⟨pc + 1, rv :: rest, locs, st'.jvmHeap, st'.heap⟩ : PcqState))
        | none => Sum.inr none) := by jvm_rfl
  rw [h1, hsub]

private theorem pcq_step_updatePatternCollection
    {pc : Nat} {id : UInt64} {self url okTs errTs msg cont retVal : PcqVal} {rest : List PcqVal}
    {locs : Nat → PcqVal} {jh : Jvm.JvmHeap PcqExt} {hp : PcqHeap} {endSt : PcqState}
    (hsub : Jvm.runJvmRes pcqBaseHooks 150 PatternCollectionQueries_updatePatternCollection_prog
      (pcqInitState [(0, self), (1, url), (2, okTs), (3, errTs), (4, msg), (5, .i64 id), (7, cont)] hp jh) =
      some (retVal, endSt)) :
    Jvm.stepInstr pcqHooks
      (.invokevirtual pcqClsQueries "updatePatternCollection-pDrpMUY"
        "(Ljava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;JLkotlin/coroutines/Continuation;)Ljava/lang/Object;")
      ⟨pc, cont :: .i64 id :: msg :: errTs :: okTs :: url :: self :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, retVal :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  have h1 :
      Jvm.stepInstr pcqHooks
        (.invokevirtual pcqClsQueries "updatePatternCollection-pDrpMUY"
          "(Ljava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;JLkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        ⟨pc, cont :: .i64 id :: msg :: errTs :: okTs :: url :: self :: rest, locs, jh, hp⟩ =
      (match Jvm.runJvmRes pcqBaseHooks 150 PatternCollectionQueries_updatePatternCollection_prog
          (pcqInitState [(0, self), (1, url), (2, okTs), (3, errTs), (4, msg), (5, .i64 id), (7, cont)] hp jh) with
        | some (rv, st') =>
          Sum.inl (some (⟨pc + 1, rv :: rest, locs, st'.jvmHeap, st'.heap⟩ : PcqState))
        | none => Sum.inr none) := by jvm_rfl
  rw [h1, hsub]

private def pcqSqlGetPatternCollections : String :=
  "SELECT patternCollection.id, patternCollection.sourceUrl, patternCollection.lastSuccessfulSynchronizationTimestamp, patternCollection.lastUnsuccessfulSynchronizationTimestamp, patternCollection.synchronizationFailureMessage\nFROM patternCollection"

private def pcqSqlGetPatternCollectionById : String :=
  "SELECT patternCollection.id, patternCollection.sourceUrl, patternCollection.lastSuccessfulSynchronizationTimestamp, patternCollection.lastUnsuccessfulSynchronizationTimestamp, patternCollection.synchronizationFailureMessage\nFROM patternCollection\nWHERE id=?"

private def pcqSqlInsertPatternCollection : String :=
  "INSERT INTO patternCollection (\n    sourceUrl,\n    lastSuccessfulSynchronizationTimestamp,\n    lastUnsuccessfulSynchronizationTimestamp,\n    synchronizationFailureMessage\n)\nVALUES (\n    ?,\n    ?,\n    ?,\n    ?\n)"

private def pcqSqlUpdatePatternCollection : String :=
  "UPDATE patternCollection\nSET\n    sourceUrl=?,\n    lastSuccessfulSynchronizationTimestamp=?,\n    lastUnsuccessfulSynchronizationTimestamp=?,\n    synchronizationFailureMessage=?\nWHERE id=?"

private def pcqSqlDeletePatternCollection : String :=
  "DELETE FROM patternCollection\nWHERE id=?"

private def pcqBsmGetPatternCollectionsMapper : String :=
  "REF_invokeStatic com/alexvanyo/composelife/database/PatternCollectionQueries.getPatternCollections$lambda$0:(Lkotlin/jvm/functions/Function5;Lcom/alexvanyo/composelife/database/PatternCollectionQueries;Lapp/cash/sqldelight/db/SqlCursor;)Ljava/lang/Object;"

private def pcqBsmLastInsertedRowIdMapper : String :=
  "REF_invokeStatic com/alexvanyo/composelife/database/PatternCollectionQueries.lastInsertedRowId$lambda$0:(Lapp/cash/sqldelight/db/SqlCursor;)J"

private def pcqBsmInsertNotify : String :=
  "REF_invokeStatic com/alexvanyo/composelife/database/PatternCollectionQueries.insertPatternCollection$lambda$1:(Lkotlin/jvm/functions/Function1;)Lkotlin/Unit;"

private def pcqBsmUpdateNotify : String :=
  "REF_invokeStatic com/alexvanyo/composelife/database/PatternCollectionQueries.updatePatternCollection_pDrpMUY$lambda$1:(Lkotlin/jvm/functions/Function1;)Lkotlin/Unit;"

private def pcqBsmDeleteNotify : String :=
  "REF_invokeStatic com/alexvanyo/composelife/database/PatternCollectionQueries.deletePatternCollection_C90Xh4g$lambda$1:(Lkotlin/jvm/functions/Function1;)Lkotlin/Unit;"

/-! ### `PatternCollectionQueries$GetPatternCollectionByIdQuery` (8 methods) -/

theorem pcq_getByIdQuery_init_equiv
    (driverId adapterId mapperId : Nat) (id : UInt64) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    let jh1 := (jh0.alloc (.instance pcqClsGetByIdQuery [])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 20 PatternCollectionQueries_GetPatternCollectionByIdQuery_init_prog
        (pcqInitState [(0, .heapRef 1), (1, .heapRef 0), (2, .i64 id), (4, .ext (.fn1 mapperId))] hp jh1) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance pcqClsGetByIdQuery [("id", .i64 id), ("this$0", .heapRef 0)]) := by
  dsimp only
  jvm_prove

theorem pcq_getByIdQuery_init_1_equiv
    (driverId adapterId mapperId : Nat) (id : UInt64) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    let jh1 := (jh0.alloc (.instance pcqClsGetByIdQuery [])).2
    ∃ endSt,
      Jvm.runJvmRes pcqHooks 15 PatternCollectionQueries_GetPatternCollectionByIdQuery_init_1_prog
        (pcqInitState [(0, .heapRef 1), (1, .heapRef 0), (2, .i64 id), (4, .ext (.fn1 mapperId)), (5, .null)] hp jh1) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance pcqClsGetByIdQuery [("id", .i64 id), ("this$0", .heapRef 0)]) := by
  dsimp only
  obtain ⟨subSt, hsub, hsubGet⟩ := pcq_getByIdQuery_init_equiv driverId adapterId mapperId id hp
  jvm_to_fast
  · dsimp only [pcqInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 4; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr pcqHooks rfl (by simp) (pcq_step_getByIdQuery_init hsub) rfl]
    jvm_auto_step
  · exact hsubGet

theorem pcq_getByIdQuery_getId_equiv (id : UInt64) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsGetByIdQuery [("id", .i64 id)])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 10 PatternCollectionQueries_GetPatternCollectionByIdQuery_getId_prog
        (pcqInitState [(0, .heapRef 0)] hp jh0) =
        some (.i64 id, endSt) := by
  dsimp only
  jvm_prove

theorem pcq_getByIdQuery_addListener_equiv
    (driverId adapterId listenerId : Nat) (id : UInt64) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    let jh1 := (jh0.alloc (.instance pcqClsGetByIdQuery [("id", .i64 id), ("this$0", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 25 PatternCollectionQueries_GetPatternCollectionByIdQuery_addListener_prog
        (pcqInitState [(0, .heapRef 1), (1, .ext (.listener listenerId))] hp jh1) =
        some (.unit, endSt) ∧
      endSt.heap.eventLog = .addListener driverId ["patternCollection"] listenerId :: hp.eventLog := by
  dsimp only
  jvm_prove

theorem pcq_getByIdQuery_removeListener_equiv
    (driverId adapterId listenerId : Nat) (id : UInt64) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    let jh1 := (jh0.alloc (.instance pcqClsGetByIdQuery [("id", .i64 id), ("this$0", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 25 PatternCollectionQueries_GetPatternCollectionByIdQuery_removeListener_prog
        (pcqInitState [(0, .heapRef 1), (1, .ext (.listener listenerId))] hp jh1) =
        some (.unit, endSt) ∧
      endSt.heap.eventLog = .removeListener driverId ["patternCollection"] listenerId :: hp.eventLog := by
  dsimp only
  jvm_prove

theorem pcq_getByIdQuery_execute_equiv
    (driverId adapterId mapperId : Nat) (id : UInt64) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    let jh1 := (jh0.alloc (.instance pcqClsGetByIdQuery [("id", .i64 id), ("this$0", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 25 PatternCollectionQueries_GetPatternCollectionByIdQuery_execute_prog
        (pcqInitState [(0, .heapRef 1), (1, .ext (.fn1 mapperId))] hp jh1) =
        some (.ext (.queryResult pcqSqlGetPatternCollectionById hp.awaitRows), endSt) ∧
      endSt.heap.eventLog = .executeQuery driverId 4149795335 pcqSqlGetPatternCollectionById 1 :: hp.eventLog := by
  dsimp only
  jvm_prove

theorem pcq_getByIdQuery_toString_equiv (hp : PcqHeap) :
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 10 PatternCollectionQueries_GetPatternCollectionByIdQuery_toString_prog
        (pcqInitState [] hp {}) =
        some (.str "PatternCollection.sq:getPatternCollectionById", endSt) := by
  jvm_prove

theorem pcq_getByIdQuery_execute_lambda_0_equiv
    (driverId adapterId stmtId : Nat) (id : UInt64) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    let jh1 := (jh0.alloc (.instance pcqClsGetByIdQuery [("id", .i64 id), ("this$0", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 30 PatternCollectionQueries_GetPatternCollectionByIdQuery_execute_lambda_0_prog
        (pcqInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.stmt stmtId))] hp jh1) =
        some (.ext .unit, endSt) ∧
      endSt.heap.eventLog = .bindLong stmtId 0 (some id) :: hp.eventLog := by
  dsimp only
  jvm_prove

/-! ### `PatternCollectionQueries$deletePatternCollection$1` (2 methods) -/

theorem pcq_deleteCont_init_equiv
    (outerVal contVal : PcqVal) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc (.instance pcqClsDeleteCont [])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 15 PatternCollectionQueries_deletePatternCollection_1_init_prog
        (pcqInitState [(0, .heapRef 0), (1, outerVal), (2, contVal)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance pcqClsDeleteCont [("this$0", outerVal)]) := by
  dsimp only
  jvm_prove

theorem pcq_deleteCont_invokeSuspend_equiv
    (driverId adapterId : Nat) (id rows : UInt64) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    let jh1 := (jh0.alloc (.instance pcqClsDeleteCont
      [("label", .i32 1), ("result", .ext .unit), ("this$0", .heapRef 0), ("J$0", .i64 id)])).2
    ∃ endSt,
      Jvm.runJvmRes pcqHooks 30 PatternCollectionQueries_deletePatternCollection_1_invokeSuspend_prog
        (pcqInitState [(0, .heapRef 1), (1, .ext (.longBox rows))] hp jh1) =
        some (.boxedLong rows, endSt) ∧
      endSt.heap.eventLog = .notifyQueries 3679705030 pcqBsmDeleteNotify :: hp.eventLog := by
  dsimp only
  let jhMid : Jvm.JvmHeap PcqExt :=
    ⟨#[.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))],
       .instance pcqClsDeleteCont
         [("label", .i32 (1 ||| 2147483648)), ("result", .ext (.longBox rows)), ("this$0", .heapRef 0), ("J$0", .i64 id)]], []⟩
  have hsubEx :
      ∃ subSt,
        Jvm.runJvmRes pcqBaseHooks 100 PatternCollectionQueries_deletePatternCollection_prog
          (pcqInitState [(0, .heapRef 0), (1, .i64 0), (3, .heapRef 1)] hp jhMid) =
          some (.boxedLong rows, subSt) ∧
        subSt.heap.eventLog = .notifyQueries 3679705030 pcqBsmDeleteNotify :: hp.eventLog := by
    dsimp only [jhMid]
    jvm_prove
  obtain ⟨subSt, hsub, hsubEv⟩ := hsubEx
  jvm_to_fast
  · dsimp only [pcqInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 14; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr pcqHooks rfl (by simp) (pcq_step_deletePatternCollection hsub) rfl]
    jvm_auto_step
  · exact hsubEv

/-! ### `PatternCollectionQueries$insertPatternCollection$1` (2 methods) -/

theorem pcq_insertCont_init_equiv
    (outerVal contVal : PcqVal) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc (.instance pcqClsInsertCont [])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 15 PatternCollectionQueries_insertPatternCollection_1_init_prog
        (pcqInitState [(0, .heapRef 0), (1, outerVal), (2, contVal)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance pcqClsInsertCont [("this$0", outerVal)]) := by
  dsimp only
  jvm_prove

theorem pcq_insertCont_invokeSuspend_equiv
    (driverId adapterId : Nat) (rows : UInt64) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    let jh1 := (jh0.alloc (.instance pcqClsInsertCont
      [("label", .i32 1), ("result", .ext .unit), ("this$0", .heapRef 0),
       ("L$0", .null), ("L$1", .null), ("L$2", .null), ("L$3", .null)])).2
    ∃ endSt,
      Jvm.runJvmRes pcqHooks 30 PatternCollectionQueries_insertPatternCollection_1_invokeSuspend_prog
        (pcqInitState [(0, .heapRef 1), (1, .ext (.longBox rows))] hp jh1) =
        some (.boxedLong rows, endSt) ∧
      endSt.heap.eventLog = .notifyQueries 1248172152 pcqBsmInsertNotify :: hp.eventLog := by
  dsimp only
  let jhMid : Jvm.JvmHeap PcqExt :=
    ⟨#[.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))],
       .instance pcqClsInsertCont
         [("label", .i32 (1 ||| 2147483648)), ("result", .ext (.longBox rows)), ("this$0", .heapRef 0),
          ("L$0", .null), ("L$1", .null), ("L$2", .null), ("L$3", .null)]], []⟩
  have hsubEx :
      ∃ subSt,
        Jvm.runJvmRes pcqBaseHooks 140 PatternCollectionQueries_insertPatternCollection_prog
          (pcqInitState [(0, .heapRef 0), (1, .null), (2, .null), (3, .null), (4, .null), (5, .heapRef 1)] hp jhMid) =
          some (.boxedLong rows, subSt) ∧
        subSt.heap.eventLog = .notifyQueries 1248172152 pcqBsmInsertNotify :: hp.eventLog := by
    dsimp only [jhMid]
    jvm_prove
  obtain ⟨subSt, hsub, hsubEv⟩ := hsubEx
  jvm_to_fast
  · dsimp only [pcqInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 17; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr pcqHooks rfl (by simp) (pcq_step_insertPatternCollection hsub) rfl]
    jvm_auto_step
  · exact hsubEv

/-! ### `PatternCollectionQueries$updatePatternCollection$1` (2 methods) -/

theorem pcq_updateCont_init_equiv
    (outerVal contVal : PcqVal) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc (.instance pcqClsUpdateCont [])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 15 PatternCollectionQueries_updatePatternCollection_1_init_prog
        (pcqInitState [(0, .heapRef 0), (1, outerVal), (2, contVal)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance pcqClsUpdateCont [("this$0", outerVal)]) := by
  dsimp only
  jvm_prove

theorem pcq_updateCont_invokeSuspend_equiv
    (driverId adapterId : Nat) (id rows : UInt64) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    let jh1 := (jh0.alloc (.instance pcqClsUpdateCont
      [("label", .i32 1), ("result", .ext .unit), ("this$0", .heapRef 0),
       ("L$0", .null), ("L$1", .null), ("L$2", .null), ("L$3", .null), ("J$0", .i64 id)])).2
    ∃ endSt,
      Jvm.runJvmRes pcqHooks 30 PatternCollectionQueries_updatePatternCollection_1_invokeSuspend_prog
        (pcqInitState [(0, .heapRef 1), (1, .ext (.longBox rows))] hp jh1) =
        some (.boxedLong rows, endSt) ∧
      endSt.heap.eventLog = .notifyQueries 2366571624 pcqBsmUpdateNotify :: hp.eventLog := by
  dsimp only
  let jhMid : Jvm.JvmHeap PcqExt :=
    ⟨#[.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))],
       .instance pcqClsUpdateCont
         [("label", .i32 (1 ||| 2147483648)), ("result", .ext (.longBox rows)), ("this$0", .heapRef 0),
          ("L$0", .null), ("L$1", .null), ("L$2", .null), ("L$3", .null), ("J$0", .i64 id)]], []⟩
  have hsubEx :
      ∃ subSt,
        Jvm.runJvmRes pcqBaseHooks 150 PatternCollectionQueries_updatePatternCollection_prog
          (pcqInitState
            [(0, .heapRef 0), (1, .null), (2, .null), (3, .null), (4, .null), (5, .i64 0), (7, .heapRef 1)]
            hp jhMid) =
          some (.boxedLong rows, subSt) ∧
        subSt.heap.eventLog = .notifyQueries 2366571624 pcqBsmUpdateNotify :: hp.eventLog := by
    dsimp only [jhMid]
    jvm_prove
  obtain ⟨subSt, hsub, hsubEv⟩ := hsubEx
  jvm_to_fast
  · dsimp only [pcqInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 18; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr pcqHooks rfl (by simp) (pcq_step_updatePatternCollection hsub) rfl]
    jvm_auto_step
  · exact hsubEv

/-! ### `PatternCollectionQueries` (21 methods) -/

theorem pcq_init_equiv (driverId adapterId : Nat) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc (.instance pcqClsQueries [])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 20 PatternCollectionQueries_init_prog
        (pcqInitState [(0, .heapRef 0), (1, .ext (.driver driverId)), (2, .ext (.pcAdapter adapterId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance pcqClsQueries
          [("patternCollectionAdapter", .ext (.pcAdapter adapterId)), ("driver", .ext (.driver driverId))]) := by
  dsimp only
  jvm_prove

theorem pcq_getPatternCollections_equiv (driverId adapterId mapperId : Nat) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 30 PatternCollectionQueries_getPatternCollections_prog
        (pcqInitState [(0, .heapRef 0), (1, .ext (.fn5 mapperId))] hp jh0) =
        some (.ext (.query 3797431934 ["patternCollection"] "PatternCollection.sq" "getPatternCollections"
          pcqSqlGetPatternCollections pcqBsmGetPatternCollectionsMapper), endSt) := by
  dsimp only
  jvm_prove

theorem pcq_getPatternCollections_1_equiv (driverId adapterId : Nat) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqHooks 15 PatternCollectionQueries_getPatternCollections_1_prog
        (pcqInitState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.query 3797431934 ["patternCollection"] "PatternCollection.sq" "getPatternCollections"
          pcqSqlGetPatternCollections pcqBsmGetPatternCollectionsMapper), endSt) := by
  dsimp only
  let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
    (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
  have hsubEx :
      ∃ subSt,
        Jvm.runJvmRes pcqBaseHooks 30 PatternCollectionQueries_getPatternCollections_prog
          (pcqInitState [(0, .heapRef 0), (1, .ext .getPatternCollectionsMapper2)] hp jh0) =
          some (.ext (.query 3797431934 ["patternCollection"] "PatternCollection.sq" "getPatternCollections"
            pcqSqlGetPatternCollections pcqBsmGetPatternCollectionsMapper), subSt) := by
    dsimp only [jh0]
    jvm_prove
  obtain ⟨subSt, hsub⟩ := hsubEx
  jvm_to_fast
  dsimp only [pcqInitState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 3; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr pcqHooks rfl (by simp) (pcq_step_getPatternCollections hsub) rfl]
  jvm_auto_step

theorem pcq_getPatternCollectionById_equiv
    (driverId adapterId mapperId : Nat) (id : UInt64) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 25 PatternCollectionQueries_getPatternCollectionById_prog
        (pcqInitState [(0, .heapRef 0), (1, .i64 id), (3, .ext (.fn5 mapperId))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance pcqClsGetByIdQuery [("id", .i64 id), ("this$0", .heapRef 0)]) := by
  dsimp only
  jvm_prove

theorem pcq_getPatternCollectionById_1_equiv
    (driverId adapterId : Nat) (id : UInt64) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqHooks 15 PatternCollectionQueries_getPatternCollectionById_1_prog
        (pcqInitState [(0, .heapRef 0), (1, .i64 id)] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance pcqClsGetByIdQuery [("id", .i64 id), ("this$0", .heapRef 0)]) := by
  dsimp only
  let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
    (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
  have hsubEx :
      ∃ subSt,
        Jvm.runJvmRes pcqBaseHooks 30 PatternCollectionQueries_getPatternCollectionById_prog
          (pcqInitState [(0, .heapRef 0), (1, .i64 id), (3, .ext .getPatternCollectionByIdMapper2)] hp jh0) =
          some (.heapRef 1, subSt) ∧
        subSt.jvmHeap.get? 1 =
          some (.instance pcqClsGetByIdQuery [("id", .i64 id), ("this$0", .heapRef 0)]) := by
    dsimp only [jh0]
    jvm_prove
  obtain ⟨subSt, hsub, hsubGet⟩ := hsubEx
  jvm_to_fast
  · dsimp only [pcqInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 4; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr pcqHooks rfl (by simp) (pcq_step_getPatternCollectionById hsub) rfl]
    jvm_auto_step
  · exact hsubGet

theorem pcq_lastInsertedRowId_equiv (driverId adapterId : Nat) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 20 PatternCollectionQueries_lastInsertedRowId_prog
        (pcqInitState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.execQuery 2862007690 "PatternCollection.sq" "lastInsertedRowId"
          "SELECT last_insert_rowid()" pcqBsmLastInsertedRowIdMapper), endSt) := by
  dsimp only
  jvm_prove

theorem pcq_insertPatternCollection_complete_equiv
    (driverId adapterId contId : Nat) (url okTs errTs msg : String) (rows : UInt64)
    (hp : PcqHeap) (hnoSusp : hp.awaitSuspended = false) (hrows : hp.awaitRows = rows) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 140 PatternCollectionQueries_insertPatternCollection_prog
        (pcqInitState
          [(0, .heapRef 0), (1, .str url), (2, .ext (.instant okTs)),
           (3, .ext (.instant errTs)), (4, .str msg), (5, .ext (.continuation contId))] hp jh0) =
        some (.boxedLong rows, endSt) ∧
      endSt.heap.eventLog =
        .notifyQueries 1248172152 pcqBsmInsertNotify ::
        .execute driverId 1248172152 pcqSqlInsertPatternCollection 4 :: hp.eventLog := by
  rcases hp with ⟨ev, cid, curl, cok, cerr, cmsg, encI, decI, awR, awS⟩
  dsimp only at hnoSusp hrows
  subst hnoSusp hrows
  dsimp only
  jvm_prove

theorem pcq_insertPatternCollection_suspend_equiv
    (driverId adapterId contId : Nat) (url okTs errTs msg : String)
    (hp : PcqHeap) (hSusp : hp.awaitSuspended = true) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 140 PatternCollectionQueries_insertPatternCollection_prog
        (pcqInitState
          [(0, .heapRef 0), (1, .str url), (2, .ext (.instant okTs)),
           (3, .ext (.instant errTs)), (4, .str msg), (5, .ext (.continuation contId))] hp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.eventLog =
        .execute driverId 1248172152 pcqSqlInsertPatternCollection 4 :: hp.eventLog := by
  rcases hp with ⟨ev, cid, curl, cok, cerr, cmsg, encI, decI, awR, awS⟩
  dsimp only at hSusp
  subst hSusp
  dsimp only
  jvm_prove

theorem pcq_updatePatternCollection_complete_equiv
    (driverId adapterId contId : Nat) (url okTs errTs msg : String) (id rows : UInt64)
    (hp : PcqHeap) (hnoSusp : hp.awaitSuspended = false) (hrows : hp.awaitRows = rows) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 150 PatternCollectionQueries_updatePatternCollection_prog
        (pcqInitState
          [(0, .heapRef 0), (1, .str url), (2, .ext (.instant okTs)),
           (3, .ext (.instant errTs)), (4, .str msg), (5, .i64 id), (7, .ext (.continuation contId))] hp jh0) =
        some (.boxedLong rows, endSt) ∧
      endSt.heap.eventLog =
        .notifyQueries 2366571624 pcqBsmUpdateNotify ::
        .execute driverId 2366571624 pcqSqlUpdatePatternCollection 5 :: hp.eventLog := by
  rcases hp with ⟨ev, cid, curl, cok, cerr, cmsg, encI, decI, awR, awS⟩
  dsimp only at hnoSusp hrows
  subst hnoSusp hrows
  dsimp only
  jvm_prove

theorem pcq_updatePatternCollection_suspend_equiv
    (driverId adapterId contId : Nat) (url okTs errTs msg : String) (id : UInt64)
    (hp : PcqHeap) (hSusp : hp.awaitSuspended = true) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 150 PatternCollectionQueries_updatePatternCollection_prog
        (pcqInitState
          [(0, .heapRef 0), (1, .str url), (2, .ext (.instant okTs)),
           (3, .ext (.instant errTs)), (4, .str msg), (5, .i64 id), (7, .ext (.continuation contId))] hp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.eventLog =
        .execute driverId 2366571624 pcqSqlUpdatePatternCollection 5 :: hp.eventLog := by
  rcases hp with ⟨ev, cid, curl, cok, cerr, cmsg, encI, decI, awR, awS⟩
  dsimp only at hSusp
  subst hSusp
  dsimp only
  jvm_prove

theorem pcq_deletePatternCollection_complete_equiv
    (driverId adapterId contId : Nat) (id rows : UInt64)
    (hp : PcqHeap) (hnoSusp : hp.awaitSuspended = false) (hrows : hp.awaitRows = rows) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 100 PatternCollectionQueries_deletePatternCollection_prog
        (pcqInitState [(0, .heapRef 0), (1, .i64 id), (3, .ext (.continuation contId))] hp jh0) =
        some (.boxedLong rows, endSt) ∧
      endSt.heap.eventLog =
        .notifyQueries 3679705030 pcqBsmDeleteNotify ::
        .execute driverId 3679705030 pcqSqlDeletePatternCollection 1 :: hp.eventLog := by
  rcases hp with ⟨ev, cid, curl, cok, cerr, cmsg, encI, decI, awR, awS⟩
  dsimp only at hnoSusp hrows
  subst hnoSusp hrows
  dsimp only
  jvm_prove

theorem pcq_deletePatternCollection_suspend_equiv
    (driverId adapterId contId : Nat) (id : UInt64)
    (hp : PcqHeap) (hSusp : hp.awaitSuspended = true) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 100 PatternCollectionQueries_deletePatternCollection_prog
        (pcqInitState [(0, .heapRef 0), (1, .i64 id), (3, .ext (.continuation contId))] hp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.eventLog =
        .execute driverId 3679705030 pcqSqlDeletePatternCollection 1 :: hp.eventLog := by
  rcases hp with ⟨ev, cid, curl, cok, cerr, cmsg, encI, decI, awR, awS⟩
  dsimp only at hSusp
  subst hSusp
  dsimp only
  jvm_prove

theorem pcq_getPatternCollections_lambda_0_equiv
    (driverId adapterId fn5Id cursorId : Nat) (okTs errTs msg : String) (hp : PcqHeap)
    (hok : hp.cursorOkTs = some okTs) (herr : hp.cursorErrTs = some errTs)
    (hmsg : hp.cursorMsg = some msg) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 90 PatternCollectionQueries_getPatternCollections_lambda_0_prog
        (pcqInitState [(0, .ext (.fn5 fn5Id)), (1, .heapRef 0), (2, .ext (.cursor cursorId))] hp jh0) =
        some (.ext (.mappedRow fn5Id hp.cursorId hp.cursorUrl
          (some (hp.decodeInstant okTs)) (some (hp.decodeInstant errTs)) (some msg)), endSt) := by
  rcases hp with ⟨ev, cid, curl, cok, cerr, cmsg, encI, decI, awR, awS⟩
  dsimp only at hok herr hmsg
  subst hok herr hmsg
  dsimp only
  jvm_prove

theorem pcq_getPatternCollections_lambda_0_null_equiv
    (driverId adapterId fn5Id cursorId : Nat) (hp : PcqHeap)
    (hok : hp.cursorOkTs = none) (herr : hp.cursorErrTs = none)
    (hmsg : hp.cursorMsg = none) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 90 PatternCollectionQueries_getPatternCollections_lambda_0_prog
        (pcqInitState [(0, .ext (.fn5 fn5Id)), (1, .heapRef 0), (2, .ext (.cursor cursorId))] hp jh0) =
        some (.ext (.mappedRow fn5Id hp.cursorId hp.cursorUrl none none none), endSt) := by
  rcases hp with ⟨ev, cid, curl, cok, cerr, cmsg, encI, decI, awR, awS⟩
  dsimp only at hok herr hmsg
  subst hok herr hmsg
  dsimp only
  jvm_prove

theorem pcq_getPatternCollectionById_lambda_0_equiv
    (driverId adapterId fn5Id cursorId : Nat) (okTs errTs msg : String) (hp : PcqHeap)
    (hok : hp.cursorOkTs = some okTs) (herr : hp.cursorErrTs = some errTs)
    (hmsg : hp.cursorMsg = some msg) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 90 PatternCollectionQueries_getPatternCollectionById_C90Xh4g_lambda_0_prog
        (pcqInitState [(0, .ext (.fn5 fn5Id)), (1, .heapRef 0), (2, .ext (.cursor cursorId))] hp jh0) =
        some (.ext (.mappedRow fn5Id hp.cursorId hp.cursorUrl
          (some (hp.decodeInstant okTs)) (some (hp.decodeInstant errTs)) (some msg)), endSt) := by
  rcases hp with ⟨ev, cid, curl, cok, cerr, cmsg, encI, decI, awR, awS⟩
  dsimp only at hok herr hmsg
  subst hok herr hmsg
  dsimp only
  jvm_prove

theorem pcq_getPatternCollectionById_lambda_0_null_equiv
    (driverId adapterId fn5Id cursorId : Nat) (hp : PcqHeap)
    (hok : hp.cursorOkTs = none) (herr : hp.cursorErrTs = none)
    (hmsg : hp.cursorMsg = none) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 90 PatternCollectionQueries_getPatternCollectionById_C90Xh4g_lambda_0_prog
        (pcqInitState [(0, .ext (.fn5 fn5Id)), (1, .heapRef 0), (2, .ext (.cursor cursorId))] hp jh0) =
        some (.ext (.mappedRow fn5Id hp.cursorId hp.cursorUrl none none none), endSt) := by
  rcases hp with ⟨ev, cid, curl, cok, cerr, cmsg, encI, decI, awR, awS⟩
  dsimp only at hok herr hmsg
  subst hok herr hmsg
  dsimp only
  jvm_prove

theorem pcq_lastInsertedRowId_lambda_0_equiv (cursorId : Nat) (hp : PcqHeap) :
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 15 PatternCollectionQueries_lastInsertedRowId_lambda_0_prog
        (pcqInitState [(0, .ext (.cursor cursorId))] hp {}) =
        some (.i64 hp.cursorId, endSt) := by
  jvm_prove

theorem pcq_insertPatternCollection_lambda_0_equiv
    (driverId adapterId stmtId : Nat) (url okTs errTs msg : String) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 80 PatternCollectionQueries_insertPatternCollection_lambda_0_prog
        (pcqInitState
          [(0, .str url), (1, .ext (.instant okTs)), (2, .ext (.instant errTs)), (3, .str msg),
           (4, .heapRef 0), (5, .ext (.stmt stmtId))] hp jh0) =
        some (.ext .unit, endSt) ∧
      endSt.heap.eventLog =
        .bindString stmtId 3 (some msg) ::
        .bindString stmtId 2 (some (hp.encodeInstant errTs)) ::
        .bindString stmtId 1 (some (hp.encodeInstant okTs)) ::
        .bindString stmtId 0 (some url) :: hp.eventLog := by
  dsimp only
  jvm_prove

theorem pcq_insertPatternCollection_lambda_0_null_equiv
    (driverId adapterId stmtId : Nat) (url : String) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 80 PatternCollectionQueries_insertPatternCollection_lambda_0_prog
        (pcqInitState
          [(0, .str url), (1, .null), (2, .null), (3, .null),
           (4, .heapRef 0), (5, .ext (.stmt stmtId))] hp jh0) =
        some (.ext .unit, endSt) ∧
      endSt.heap.eventLog =
        .bindString stmtId 3 none ::
        .bindString stmtId 2 none ::
        .bindString stmtId 1 none ::
        .bindString stmtId 0 (some url) :: hp.eventLog := by
  dsimp only
  jvm_prove

theorem pcq_insertPatternCollection_lambda_1_equiv (emitId : Nat) (hp : PcqHeap) :
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 15 PatternCollectionQueries_insertPatternCollection_lambda_1_prog
        (pcqInitState [(0, .ext (.fn1 emitId))] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.eventLog = .emitTable emitId "patternCollection" :: hp.eventLog := by
  jvm_prove

theorem pcq_updatePatternCollection_lambda_0_equiv
    (driverId adapterId stmtId : Nat) (url okTs errTs msg : String) (id : UInt64)
    (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 95 PatternCollectionQueries_updatePatternCollection_pDrpMUY_lambda_0_prog
        (pcqInitState
          [(0, .str url), (1, .ext (.instant okTs)), (2, .ext (.instant errTs)), (3, .str msg),
           (4, .heapRef 0), (5, .i64 id), (7, .ext (.stmt stmtId))] hp jh0) =
        some (.ext .unit, endSt) ∧
      endSt.heap.eventLog =
        .bindLong stmtId 4 (some id) ::
        .bindString stmtId 3 (some msg) ::
        .bindString stmtId 2 (some (hp.encodeInstant errTs)) ::
        .bindString stmtId 1 (some (hp.encodeInstant okTs)) ::
        .bindString stmtId 0 (some url) :: hp.eventLog := by
  dsimp only
  jvm_prove

theorem pcq_updatePatternCollection_lambda_0_null_equiv
    (driverId adapterId stmtId : Nat) (url : String) (id : UInt64) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 95 PatternCollectionQueries_updatePatternCollection_pDrpMUY_lambda_0_prog
        (pcqInitState
          [(0, .str url), (1, .null), (2, .null), (3, .null),
           (4, .heapRef 0), (5, .i64 id), (7, .ext (.stmt stmtId))] hp jh0) =
        some (.ext .unit, endSt) ∧
      endSt.heap.eventLog =
        .bindLong stmtId 4 (some id) ::
        .bindString stmtId 3 none ::
        .bindString stmtId 2 none ::
        .bindString stmtId 1 none ::
        .bindString stmtId 0 (some url) :: hp.eventLog := by
  dsimp only
  jvm_prove

theorem pcq_updatePatternCollection_lambda_1_equiv (emitId : Nat) (hp : PcqHeap) :
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 15 PatternCollectionQueries_updatePatternCollection_pDrpMUY_lambda_1_prog
        (pcqInitState [(0, .ext (.fn1 emitId))] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.eventLog = .emitTable emitId "patternCollection" :: hp.eventLog := by
  jvm_prove

theorem pcq_deletePatternCollection_lambda_0_equiv
    (driverId adapterId stmtId : Nat) (id : UInt64) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 30 PatternCollectionQueries_deletePatternCollection_C90Xh4g_lambda_0_prog
        (pcqInitState [(0, .heapRef 0), (1, .i64 id), (3, .ext (.stmt stmtId))] hp jh0) =
        some (.ext .unit, endSt) ∧
      endSt.heap.eventLog = .bindLong stmtId 0 (some id) :: hp.eventLog := by
  dsimp only
  jvm_prove

theorem pcq_deletePatternCollection_lambda_1_equiv (emitId : Nat) (hp : PcqHeap) :
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 20 PatternCollectionQueries_deletePatternCollection_C90Xh4g_lambda_1_prog
        (pcqInitState [(0, .ext (.fn1 emitId))] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.eventLog =
        .emitTable emitId "patternCollection" :: .emitTable emitId "cellState" :: hp.eventLog := by
  jvm_prove

theorem pcq_access_getDriver_equiv (driverId adapterId : Nat) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 10 PatternCollectionQueries_access_getDriver_prog
        (pcqInitState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.driver driverId), endSt) := by
  dsimp only
  jvm_prove

theorem pcq_access_getPatternCollectionAdapter_p_equiv (driverId adapterId : Nat) (hp : PcqHeap) :
    let jh0 := (({} : Jvm.JvmHeap PcqExt).alloc
      (.instance pcqClsQueries [("driver", .ext (.driver driverId)), ("patternCollectionAdapter", .ext (.pcAdapter adapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 10 PatternCollectionQueries_access_getPatternCollectionAdapter_p_prog
        (pcqInitState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.pcAdapter adapterId), endSt) := by
  dsimp only
  jvm_prove

theorem pcq_clinit_equiv (hp : PcqHeap) (jh : Jvm.JvmHeap PcqExt) :
    ∃ endSt,
      Jvm.runJvmRes pcqBaseHooks 10 PatternCollectionQueries_clinit_prog
        (pcqInitState [] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? pcqClsQueries "$stable" = some (.i32 8) := by
  jvm_to_fast
  · dsimp only [pcqInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · simp [Jvm.JvmHeap.getStatic?, Jvm.JvmHeap.setStatic, pcqClsQueries]

end Database.KotlinJvmVerification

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

import Jvm
import models.DatabaseModel

namespace Database.JvmVerification

export Jvm (JvmInstr setLocal)

/-- Recorded SQLDelight query operations performed during JVM execution. -/
inductive DbOp where
  | insertCellState (name desc ext ser serFile : Option String) (gen : UInt64) (auto : Bool)
      (pcId : Option UInt64)
  | updateCellState (id : UInt64) (name desc ext ser serFile : Option String) (gen : UInt64)
      (auto : Bool) (pcId : Option UInt64)
  | deleteCellState (id : UInt64)
  | insertPatternCollection (url : String) (okTs errTs msg : Option String)
  | updatePatternCollection (id : UInt64) (url : String) (okTs errTs msg : Option String)
  | deletePatternCollection (id : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- Query token representing an active SQLDelight `Query` / `ExecutableQuery`. -/
inductive DbQueryKind where
  | getCellStates
  | getAutosavedCellStates
  | getMostRecentAutosavedCellState
  | getCellStatesByPatternCollectionId (pcId : UInt64)
  | cellStateLastInsertedRowId
  | getPatternCollections
  | patternCollectionLastInsertedRowId
  deriving DecidableEq, Repr, Inhabited

/-- Domain-specific JVM extension values for `:database`. -/
inductive DbExt where
  | instant (iso : String)
  | instantCompanion
  | cellStateQueries (id : Nat)
  | patternCollectionQueries (id : Nat)
  | query (kind : DbQueryKind)
  | queryFlow (kind : DbQueryKind) (mappedToList : Bool)
  | emptyCoroutineContext
  | coroutineSuspended
  | continuation (id : Nat)
  | txWithReturn (id : Nat)
  | unit
  | resultList (tag : String)
  | resultOpt (tag : String)
  | columnAdapter (id : Nat)
  | throwable (msg : String)
  | longBox (v : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- Module heap capturing SQLDelight query side effects and coroutine results. -/
structure DbHeap where
  ops : List DbOp := []
  lastInsertedRowId : UInt64 := 1
  parseInstant : String → String := id
  formatInstant : String → String := id
  awaitAsOneReturnsSuspended : Bool := false
  insertReturnsSuspended : Bool := false
  updateReturnsSuspended : Bool := false
  txResult : Option (Jvm.JvmVal DbExt) := none

abbrev DbVal := Jvm.JvmVal DbExt
abbrev DbState := Jvm.JvmState DbExt DbHeap

def clsCellStateId : String := "com/alexvanyo/composelife/database/CellStateId"
def clsCellStateIdAdapter : String := "com/alexvanyo/composelife/database/CellStateIdAdapter"
def clsPatternCollectionId : String := "com/alexvanyo/composelife/database/PatternCollectionId"
def clsPatternCollectionIdAdapter : String := "com/alexvanyo/composelife/database/PatternCollectionIdAdapter"
def clsInstantAdapter : String := "com/alexvanyo/composelife/database/InstantAdapter"
def clsCellStateAdapter : String := "com/alexvanyo/composelife/database/CellState$Adapter"
def clsPatternCollectionAdapter : String := "com/alexvanyo/composelife/database/PatternCollection$Adapter"
def clsCellStateQueries : String := "com/alexvanyo/composelife/database/CellStateQueries"
def clsCellStateQueriesWrapper : String := "com/alexvanyo/composelife/database/CellStateQueriesWrapper"
def clsUpsertLambda : String := "com/alexvanyo/composelife/database/CellStateQueriesWrapper$upsertCellState$2"
def clsPatternCollectionQueries : String := "com/alexvanyo/composelife/database/PatternCollectionQueries"
def clsPatternCollectionQueriesWrapper : String := "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper"
def clsInsertPcLambda : String :=
  "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$insertPatternCollection$2"
def clsAwaitLastCont : String :=
  "com/alexvanyo/composelife/database/CellStateQueriesExtensionsKt$awaitLastInsertedId$1"

def initDbJvmState (slots : List (Nat × DbVal))
    (hp : DbHeap := {}) (jh : Jvm.JvmHeap DbExt := {}) : DbState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def dbValToOptStr? : DbVal → Option (Option String)
  | .null => some none
  | .str s => some (some s)
  | _ => none

def dbValToOptInstant? : DbVal → Option (Option String)
  | .null => some none
  | .ext (.instant iso) => some (some iso)
  | _ => none

def dbValToOptPcId? (jh : Jvm.JvmHeap DbExt) : DbVal → Option (Option UInt64)
  | .null => some none
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance "com/alexvanyo/composelife/database/PatternCollectionId" fields) =>
      match (fields.find? (fun (f, _) => f == "value")).map Prod.snd with
      | some (.i64 v) => some (some v)
      | _ => none
    | _ => none
  | _ => none

def dbIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/database/CellStateQueriesExtensionsKt$awaitLastInsertedId$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/database/CellStateQueriesExtensionsKt$awaitLastInsertedId$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper$upsertCellState$2",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper$upsertCellState$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper$upsertCellState$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$insertPatternCollection$2",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$insertPatternCollection$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$insertPatternCollection$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/database/CellStateIdAdapter", "app/cash/sqldelight/ColumnAdapter"
  | "com/alexvanyo/composelife/database/PatternCollectionIdAdapter", "app/cash/sqldelight/ColumnAdapter"
  | "com/alexvanyo/composelife/database/InstantAdapter", "app/cash/sqldelight/ColumnAdapter" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

def dbCheckInstanceOf (cls : String) (v : DbVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c ext =>
    match c, ext with
    | "kotlin/time/Instant", .instant _ => true
    | "app/cash/sqldelight/ExecutableQuery", .query _ => true
    | "app/cash/sqldelight/Query", .query _ => true
    | "app/cash/sqldelight/SuspendingTransacter", .cellStateQueries _ => true
    | "app/cash/sqldelight/SuspendingTransacter", .patternCollectionQueries _ => true
    | "app/cash/sqldelight/SuspendingTransactionWithReturn", .txWithReturn _ => true
    | "kotlin/coroutines/CoroutineContext", .emptyCoroutineContext => true
    | "kotlin/coroutines/Continuation", .continuation _ => true
    | "com/alexvanyo/composelife/database/CellStateQueries", .cellStateQueries _ => true
    | "com/alexvanyo/composelife/database/PatternCollectionQueries", .patternCollectionQueries _ => true
    | "app/cash/sqldelight/ColumnAdapter", .columnAdapter _ => true
    | "java/lang/Object", _ => true
    | _, _ => false) cls v

def dbCheckCast (cls : String) (v : DbVal) : Option DbVal :=
  match cls, v with
  | "java/lang/Number", .boxedLong _ => some v
  | "java/lang/CharSequence", .str _ => some v
  | "java/lang/String", .str _ => some v
  | _, _ =>
    Jvm.defaultCheckCast (fun c ext =>
      match c, ext with
      | "kotlin/time/Instant", .instant _ => some (.ext ext)
      | "app/cash/sqldelight/ExecutableQuery", .query _ => some (.ext ext)
      | "app/cash/sqldelight/Query", .query _ => some (.ext ext)
      | "app/cash/sqldelight/SuspendingTransacter", .cellStateQueries _ => some (.ext ext)
      | "app/cash/sqldelight/SuspendingTransacter", .patternCollectionQueries _ => some (.ext ext)
      | "app/cash/sqldelight/SuspendingTransactionWithReturn", .txWithReturn _ => some (.ext ext)
      | "kotlin/coroutines/CoroutineContext", .emptyCoroutineContext => some (.ext ext)
      | "kotlin/coroutines/Continuation", .continuation _ => some (.ext ext)
      | "com/alexvanyo/composelife/database/CellStateQueries", .cellStateQueries _ => some (.ext ext)
      | "com/alexvanyo/composelife/database/PatternCollectionQueries", .patternCollectionQueries _ => some (.ext ext)
      | "app/cash/sqldelight/ColumnAdapter", .columnAdapter _ => some (.ext ext)
      | "java/lang/Number", .longBox _ => some (.ext ext)
      | "java/lang/Object", _ => some (.ext ext)
      | _, _ => none) cls v

def beqRefDbExt : DbExt → DbExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, .unit | .unit, .coroutineSuspended => some false
  | .coroutineSuspended, .longBox _ | .longBox _, .coroutineSuspended => some false
  | .coroutineSuspended, .resultList _ | .resultList _, .coroutineSuspended => some false
  | .coroutineSuspended, .resultOpt _ | .resultOpt _, .coroutineSuspended => some false
  | .unit, .unit => some true
  | _, _ => none

def dbExtDisjointFromHeap : DbExt → Bool
  | .coroutineSuspended => true
  | _ => false

/-- Non-recursive base hooks for `:database` leaf operations. -/
def dbBaseHooks : Jvm.JvmHooks DbExt DbHeap where
  isSubtypeOf := dbIsSubtypeOf
  checkInstanceOf := dbCheckInstanceOf
  checkCast := dbCheckCast
  beqRefExt := beqRefDbExt
  extDisjointFromHeap := dbExtDisjointFromHeap
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/time/Instant", "Companion" => some (.ext .instantCompanion)
    | "kotlin/coroutines/EmptyCoroutineContext", "INSTANCE" => some (.ext .emptyCoroutineContext)
    | "kotlin/Unit", "INSTANCE" => some (.ext .unit)
    | "com/alexvanyo/composelife/database/CellStateQueries", "$stable" => some (.i32 8)
    | "com/alexvanyo/composelife/database/PatternCollectionQueries", "$stable" => some (.i32 8)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "kotlin/coroutines/jvm/internal/ContinuationImpl", "<init>", "(Lkotlin/coroutines/Continuation;)V",
        _cont :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if dbIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/ContinuationImpl" then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _ => .inr none
    | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>", "(ILkotlin/coroutines/Continuation;)V",
        _cont :: _arity :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if dbIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/SuspendLambda" then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _ => .inr none
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalStateException" _) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance "java/lang/IllegalStateException" [("message", .str msg)])
        })
      | _ => .inr none
    | "com/alexvanyo/composelife/database/CellStateId", "<init>", "(J)V",
        .i64 v :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/database/CellStateId" _) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance clsCellStateId [("value", .i64 v)])
        })
      | _ => .inr none
    | "com/alexvanyo/composelife/database/PatternCollectionId", "<init>", "(J)V",
        .i64 v :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/database/PatternCollectionId" _) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance clsPatternCollectionId [("value", .i64 v)])
        })
      | _ => .inr none
    | "com/alexvanyo/composelife/database/CellStateQueriesExtensionsKt$awaitLastInsertedId$1",
        "<init>", "(Lkotlin/coroutines/Continuation;)V",
        _cont :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/database/CellStateQueriesExtensionsKt$awaitLastInsertedId$1" _) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance clsAwaitLastCont [("label", .i32 0), ("result", .ext .unit)])
        })
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Long", "valueOf", "(J)Ljava/lang/Long;", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedLong v :: rest })
    | "com/alexvanyo/composelife/database/CellStateId", "constructor-impl", "(J)J",
        .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "com/alexvanyo/composelife/database/CellStateId", "box-impl",
        "(J)Lcom/alexvanyo/composelife/database/CellStateId;", .i64 v :: rest =>
      let (addr, jh') := st.jvmHeap.alloc (.instance clsCellStateId [("value", .i64 v)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/database/CellStateId", "toString-impl", "(J)Ljava/lang/String;",
        .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str ("CellStateId(value=" ++ Jvm.i64ToDecimalString v ++ ")") :: rest })
    | "com/alexvanyo/composelife/database/CellStateId", "hashCode-impl", "(J)I",
        .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (v ^^^ (v >>> 32)).toUInt32 :: rest })
    | "com/alexvanyo/composelife/database/CellStateId", "equals-impl", "(JLjava/lang/Object;)Z",
        other :: .i64 v :: rest =>
      match other with
      | .heapRef addr =>
        match st.jvmHeap.get? addr with
        | some (.instance "com/alexvanyo/composelife/database/CellStateId" fields) =>
          match (fields.find? (fun (f, _) => f == "value")).map Prod.snd with
          | some (.i64 ov) =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (if v == ov then 1 else 0) :: rest })
          | _ => .inr none
        | some _ => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
        | none => .inr none
      | .null => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | _ => .inr none
    | "com/alexvanyo/composelife/database/PatternCollectionId", "constructor-impl", "(J)J",
        .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "com/alexvanyo/composelife/database/PatternCollectionId", "box-impl",
        "(J)Lcom/alexvanyo/composelife/database/PatternCollectionId;", .i64 v :: rest =>
      let (addr, jh') := st.jvmHeap.alloc (.instance clsPatternCollectionId [("value", .i64 v)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/database/PatternCollectionId", "toString-impl", "(J)Ljava/lang/String;",
        .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str ("PatternCollectionId(value=" ++ Jvm.i64ToDecimalString v ++ ")") :: rest })
    | "com/alexvanyo/composelife/database/PatternCollectionId", "hashCode-impl", "(J)I",
        .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (v ^^^ (v >>> 32)).toUInt32 :: rest })
    | "com/alexvanyo/composelife/database/PatternCollectionId", "equals-impl", "(JLjava/lang/Object;)Z",
        other :: .i64 v :: rest =>
      match other with
      | .heapRef addr =>
        match st.jvmHeap.get? addr with
        | some (.instance "com/alexvanyo/composelife/database/PatternCollectionId" fields) =>
          match (fields.find? (fun (f, _) => f == "value")).map Prod.snd with
          | some (.i64 ov) =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (if v == ov then 1 else 0) :: rest })
          | _ => .inr none
        | some _ => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
        | none => .inr none
      | .null => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | _ => .inr none
    | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
    | "kotlin/ResultKt", "throwOnFailure", "(Ljava/lang/Object;)V", v :: rest =>
      match v with
      | .ext (.throwable _) => .inr none
      | _ => .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/coroutines/jvm/internal/SpillingKt", "nullOutSpilledVariable",
        "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | "app/cash/sqldelight/async/coroutines/QueryExtensionsKt", "awaitAsList",
        "(Lapp/cash/sqldelight/ExecutableQuery;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.query kind) :: rest =>
      let tag := match kind with
        | .getCellStates => "cellStates"
        | .getAutosavedCellStates => "autosavedCellStates"
        | .getCellStatesByPatternCollectionId pcId => "byPc:" ++ toString pcId
        | .getPatternCollections => "patternCollections"
        | _ => "other"
      .inl (some { st with pc := st.pc + 1, stack := .ext (.resultList tag) :: rest })
    | "app/cash/sqldelight/async/coroutines/QueryExtensionsKt", "awaitAsOneOrNull",
        "(Lapp/cash/sqldelight/ExecutableQuery;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.query .getMostRecentAutosavedCellState) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.resultOpt "mostRecentAutosaved") :: rest })
    | "app/cash/sqldelight/async/coroutines/QueryExtensionsKt", "awaitAsOne",
        "(Lapp/cash/sqldelight/ExecutableQuery;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.query _) :: rest =>
      let ret : DbVal :=
        if st.heap.awaitAsOneReturnsSuspended then .ext .coroutineSuspended
        else .ext (.longBox st.heap.lastInsertedRowId)
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
    | "app/cash/sqldelight/coroutines/FlowQuery", "toFlow",
        "(Lapp/cash/sqldelight/Query;)Lkotlinx/coroutines/flow/Flow;",
        .ext (.query kind) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.queryFlow kind false) :: rest })
    | "app/cash/sqldelight/coroutines/FlowQuery", "mapToList",
        "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/CoroutineContext;)Lkotlinx/coroutines/flow/Flow;",
        .ext .emptyCoroutineContext :: .ext (.queryFlow kind _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.queryFlow kind true) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Number", "longValue", "()J", .boxedLong v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "java/lang/Number", "longValue", "()J", .ext (.longBox v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "com/alexvanyo/composelife/database/CellStateId", "unbox-impl", "()J",
        .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/database/CellStateId" fields) =>
        match (fields.find? (fun (f, _) => f == "value")).map Prod.snd with
        | some (.i64 v) => .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
        | _ => .inr none
      | _ => .inr none
    | "com/alexvanyo/composelife/database/PatternCollectionId", "unbox-impl", "()J",
        .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/database/PatternCollectionId" fields) =>
        match (fields.find? (fun (f, _) => f == "value")).map Prod.snd with
        | some (.i64 v) => .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
        | _ => .inr none
      | _ => .inr none
    | "kotlin/time/Instant$Companion", "parse", "(Ljava/lang/CharSequence;)Lkotlin/time/Instant;",
        .str s :: .ext .instantCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.instant (st.heap.parseInstant s)) :: rest })
    | "kotlin/time/Instant", "toString", "()Ljava/lang/String;",
        .ext (.instant iso) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.formatInstant iso) :: rest })
    | "com/alexvanyo/composelife/database/CellStateQueries", "getCellStates",
        "()Lapp/cash/sqldelight/Query;", .ext (.cellStateQueries _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.query .getCellStates) :: rest })
    | "com/alexvanyo/composelife/database/CellStateQueries", "getAutosavedCellStates",
        "()Lapp/cash/sqldelight/Query;", .ext (.cellStateQueries _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.query .getAutosavedCellStates) :: rest })
    | "com/alexvanyo/composelife/database/CellStateQueries", "getMostRecentAutosavedCellState",
        "()Lapp/cash/sqldelight/Query;", .ext (.cellStateQueries _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.query .getMostRecentAutosavedCellState) :: rest })
    | "com/alexvanyo/composelife/database/CellStateQueries", "getCellStatesByPatternCollectionId-HBC3gkI",
        "(Lcom/alexvanyo/composelife/database/PatternCollectionId;)Lapp/cash/sqldelight/Query;",
        .heapRef pcAddr :: .ext (.cellStateQueries _) :: rest =>
      match st.jvmHeap.get? pcAddr with
      | some (.instance "com/alexvanyo/composelife/database/PatternCollectionId" fields) =>
        match (fields.find? (fun (f, _) => f == "value")).map Prod.snd with
        | some (.i64 pcId) =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.query (.getCellStatesByPatternCollectionId pcId)) :: rest })
        | _ => .inr none
      | _ => .inr none
    | "com/alexvanyo/composelife/database/CellStateQueries", "lastInsertedRowId",
        "()Lapp/cash/sqldelight/ExecutableQuery;", .ext (.cellStateQueries _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.query .cellStateLastInsertedRowId) :: rest })
    | "com/alexvanyo/composelife/database/CellStateQueries", "deleteCellState-s7NAHtg",
        "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i64 id :: .ext (.cellStateQueries _) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext .unit :: rest
        heap := { st.heap with ops := st.heap.ops ++ [.deleteCellState id] }
      })
    | "com/alexvanyo/composelife/database/CellStateQueries", "insertCellState-VynPDCs",
        "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: pcVal :: autoVal :: .i64 gen :: serFileVal :: serVal :: extVal :: descVal :: nameVal ::
          .ext (.cellStateQueries _) :: rest =>
      match dbValToOptStr? nameVal, dbValToOptStr? descVal, dbValToOptStr? extVal,
          dbValToOptStr? serVal, dbValToOptStr? serFileVal, autoVal.asI32?,
          dbValToOptPcId? st.jvmHeap pcVal with
      | some nm, some ds, some ex, some sr, some sf, some ab, some pcId =>
        let op := DbOp.insertCellState nm ds ex sr sf gen (ab != 0) pcId
        let ret : DbVal := if st.heap.insertReturnsSuspended then .ext .coroutineSuspended else .ext .unit
        .inl (some {
          st with
          pc := st.pc + 1
          stack := ret :: rest
          heap := { st.heap with ops := st.heap.ops ++ [op] }
        })
      | _, _, _, _, _, _, _ => .inr none
    | "com/alexvanyo/composelife/database/CellStateQueries", "updateCellState-lpoGn-U",
        "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i64 id :: pcVal :: autoVal :: .i64 gen :: serFileVal :: serVal :: extVal :: descVal :: nameVal ::
          .ext (.cellStateQueries _) :: rest =>
      match dbValToOptStr? nameVal, dbValToOptStr? descVal, dbValToOptStr? extVal,
          dbValToOptStr? serVal, dbValToOptStr? serFileVal, autoVal.asI32?,
          dbValToOptPcId? st.jvmHeap pcVal with
      | some nm, some ds, some ex, some sr, some sf, some ab, some pcId =>
        let op := DbOp.updateCellState id nm ds ex sr sf gen (ab != 0) pcId
        let ret : DbVal := if st.heap.updateReturnsSuspended then .ext .coroutineSuspended else .ext .unit
        .inl (some {
          st with
          pc := st.pc + 1
          stack := ret :: rest
          heap := { st.heap with ops := st.heap.ops ++ [op] }
        })
      | _, _, _, _, _, _, _ => .inr none
    | "com/alexvanyo/composelife/database/PatternCollectionQueries", "getPatternCollections",
        "()Lapp/cash/sqldelight/Query;", .ext (.patternCollectionQueries _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.query .getPatternCollections) :: rest })
    | "com/alexvanyo/composelife/database/PatternCollectionQueries", "lastInsertedRowId",
        "()Lapp/cash/sqldelight/ExecutableQuery;", .ext (.patternCollectionQueries _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.query .patternCollectionLastInsertedRowId) :: rest })
    | "com/alexvanyo/composelife/database/PatternCollectionQueries", "insertPatternCollection",
        "(Ljava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: msgVal :: errTsVal :: okTsVal :: .str url :: .ext (.patternCollectionQueries _) :: rest =>
      match dbValToOptInstant? okTsVal, dbValToOptInstant? errTsVal, dbValToOptStr? msgVal with
      | some okTs, some errTs, some msg =>
        let op := DbOp.insertPatternCollection url okTs errTs msg
        let ret : DbVal := if st.heap.insertReturnsSuspended then .ext .coroutineSuspended else .ext .unit
        .inl (some {
          st with
          pc := st.pc + 1
          stack := ret :: rest
          heap := { st.heap with ops := st.heap.ops ++ [op] }
        })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/database/PatternCollectionQueries", "updatePatternCollection-pDrpMUY",
        "(Ljava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i64 id :: msgVal :: errTsVal :: okTsVal :: .str url :: .ext (.patternCollectionQueries _) :: rest =>
      match dbValToOptInstant? okTsVal, dbValToOptInstant? errTsVal, dbValToOptStr? msgVal with
      | some okTs, some errTs, some msg =>
        let op := DbOp.updatePatternCollection id url okTs errTs msg
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext .unit :: rest
          heap := { st.heap with ops := st.heap.ops ++ [op] }
        })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/database/PatternCollectionQueries", "deletePatternCollection-C90Xh4g",
        "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i64 id :: .ext (.patternCollectionQueries _) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext .unit :: rest
        heap := { st.heap with ops := st.heap.ops ++ [.deletePatternCollection id] }
      })
    | _, _, _, _ => .inr none

end Database.JvmVerification

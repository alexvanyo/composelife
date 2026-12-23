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
import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode

namespace Database.KotlinJvmVerification
open Database.JvmVerification
open Database.KotlinJvmBytecode

set_option maxRecDepth 2000

/-! ### Local JVM Model & Hooks for `CellStateQueries` (52 lifted methods) -/

/-- Recorded SQL prepared statement parameter bindings for `CellStateQueries`. -/
inductive CsqBind where
  | long (idx : UInt32) (val : Option UInt64)
  | str (idx : UInt32) (val : Option String)
  | bool (idx : UInt32) (val : Option Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Recorded SQLDelight driver and query-notification operations for `CellStateQueries`. -/
inductive CsqDriverOp where
  | addListener (tables : List String) (listenerId : Nat)
  | removeListener (tables : List String) (listenerId : Nat)
  | executeQuery (id : Option UInt32) (sql : String) (params : UInt32)
  | execute (id : Option UInt32) (sql : String) (params : UInt32)
  | notifyQueries (id : UInt32)
  | emitTable (table : String)
  deriving DecidableEq, Repr, Inhabited

/-- Column adapter discriminator for `CellState$Adapter`. -/
inductive CsqAdapterKind where
  | cellStateId
  | patternCollectionId
  deriving DecidableEq, Repr, Inhabited

/-- Symbolic row returned by `SqlCursor` reads in `CellStateQueries` cursor mappers. -/
structure CsqCursorRow where
  id : UInt64 := 0
  name : Option String := none
  description : Option String := none
  formatExtension : Option String := none
  serializedCellState : Option String := none
  serializedCellStateFile : Option String := none
  generation : UInt64 := 0
  wasAutosaved : Bool := false
  patternCollectionId : Option UInt64 := none
  deriving DecidableEq, Repr, Inhabited

/-- Domain-specific JVM extension values for `CellStateQueries` bytecode verification. -/
inductive CsqExt where
  | driver (id : Nat)
  | listener (id : Nat)
  | mapper1 (id : Nat)
  | mapper9 (id : Nat)
  | cursor (id : Nat)
  | stmt (id : Nat)
  | queryResult (id : Nat)
  | queryObj (id : UInt32) (tables : List String) (fileName name sql : String)
  | executableQueryObj (id : UInt32) (fileName name sql : String)
  | columnAdapter (kind : CsqAdapterKind)
  | lambda (target : String) (arity : Nat)
  | continuation (id : Nat)
  | coroutineSuspended
  | unit
  | throwable (msg : String)
  | longBox (v : UInt64)
  | defaultMapper9 (tag : String)
  | mappedRow (idVal : UInt64) (name desc ext ser serFile : Option String)
      (gen : UInt64) (wasAutosaved : Bool) (pcId : Option UInt64)
  | delegatedQuery (tag : String)
  | delegatedSuspend (tag : String)
  deriving DecidableEq, Repr, Inhabited

/-- Symbolic heap for `CellStateQueries` driver operations, bindings, cursor rows, and await behavior. -/
structure CsqHeap where
  ops : List CsqDriverOp := []
  binds : List CsqBind := []
  cursorRow : CsqCursorRow := {}
  nextQueryResultId : Nat := 0
  awaitReturnsSuspended : Bool := false
  awaitRowsAffected : UInt64 := 1
  deriving DecidableEq, Repr, Inhabited

abbrev CsqVal := Jvm.JvmVal CsqExt
abbrev CsqState := Jvm.JvmState CsqExt CsqHeap

private def csqClsCellStateQueries : String :=
  "com/alexvanyo/composelife/database/CellStateQueries"
private def csqClsGetByIdQuery : String :=
  "com/alexvanyo/composelife/database/CellStateQueries$GetCellStateByIdQuery"
private def csqClsGetByPcIdQuery : String :=
  "com/alexvanyo/composelife/database/CellStateQueries$GetCellStatesByPatternCollectionIdQuery"
private def csqClsDeleteCont : String :=
  "com/alexvanyo/composelife/database/CellStateQueries$deleteCellState$1"
private def csqClsInsertCont : String :=
  "com/alexvanyo/composelife/database/CellStateQueries$insertCellState$1"
private def csqClsUpdateCont : String :=
  "com/alexvanyo/composelife/database/CellStateQueries$updateCellState$1"
private def csqClsCellStateAdapter : String :=
  "com/alexvanyo/composelife/database/CellState$Adapter"
private def csqClsCellStateId : String :=
  "com/alexvanyo/composelife/database/CellStateId"
private def csqClsPatternCollectionId : String :=
  "com/alexvanyo/composelife/database/PatternCollectionId"

private def initCsqState (slots : List (Nat × CsqVal))
    (hp : CsqHeap := {}) (jh : Jvm.JvmHeap CsqExt := {}) : CsqState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def csqOptStrToVal : Option String → CsqVal
  | none => .null
  | some s => .str s

private def csqValToOptStr? : CsqVal → Option (Option String)
  | .null => some none
  | .str s => some (some s)
  | _ => none

private def csqReadStrArray? (jh : Jvm.JvmHeap CsqExt) : CsqVal → Option (List String)
  | .heapRef addr =>
    match jh.get? addr with
    | some (.objArray "java/lang/String" elems) =>
      elems.toList.mapM (fun v => match v with | .str s => some s | _ => none)
    | _ => none
  | _ => none

private def csqReadIdValue? (jh : Jvm.JvmHeap CsqExt) (cls : String) (addr : Nat) : Option UInt64 :=
  match jh.get? addr with
  | some (.instance objCls fields) =>
    if objCls == cls then
      match (fields.find? (fun (f, _) => f == "value")).map Prod.snd with
      | some (.i64 v) => some v
      | _ => none
    else none
  | _ => none

private def csqReadOptPcId? (jh : Jvm.JvmHeap CsqExt) : CsqVal → Option (Option UInt64)
  | .null => some none
  | .heapRef addr => (csqReadIdValue? jh csqClsPatternCollectionId addr).map some
  | _ => none

private def csqIsBlankChars : List Char → Bool
  | [] => true
  | c :: cs => (c == ' ' || c == '\t' || c == '\r') && csqIsBlankChars cs

private def csqSplitLinesAux (cur : List Char) : List Char → List (List Char)
  | [] => [cur.reverse]
  | '\n' :: cs => cur.reverse :: csqSplitLinesAux [] cs
  | c :: cs => csqSplitLinesAux (c :: cur) cs

private def csqStripLeadingWs : List Char → List Char
  | ' ' :: cs => csqStripLeadingWs cs
  | '\t' :: cs => csqStripLeadingWs cs
  | '\r' :: cs => csqStripLeadingWs cs
  | cs => cs

private def csqDropPrefix? : List Char → List Char → Option (List Char)
  | [], ys => some ys
  | _ :: _, [] => none
  | x :: xs, y :: ys => if x == y then csqDropPrefix? xs ys else none

private def csqTrimMarginLine (prefixChars line : List Char) : List Char :=
  match csqDropPrefix? prefixChars (csqStripLeadingWs line) with
  | some rest => rest
  | none => line

private def csqDropLastBlank : List (List Char) → List (List Char)
  | [] => []
  | [last] => if csqIsBlankChars last then [] else [last]
  | x :: xs => x :: csqDropLastBlank xs

private def csqJoinLines : List (List Char) → List Char
  | [] => []
  | [l] => l
  | l :: ls => l ++ '\n' :: csqJoinLines ls

/-- Faithful model of Kotlin `StringsKt.trimMargin`. -/
@[irreducible]
def csqTrimMargin (s : String) (marginPrefix : String := "|") : String :=
  let lines0 := csqSplitLinesAux [] s.toList
  let lines1 := match lines0 with
    | first :: rest => if csqIsBlankChars first then rest else first :: rest
    | [] => []
  let lines2 := csqDropLastBlank lines1
  let pfx := marginPrefix.toList
  String.ofList (csqJoinLines (lines2.map (csqTrimMarginLine pfx)))

private def csqIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/database/CellStateQueries",
      "app/cash/sqldelight/SuspendingTransacterImpl"
  | "com/alexvanyo/composelife/database/CellStateQueries$GetCellStateByIdQuery",
      "app/cash/sqldelight/Query"
  | "com/alexvanyo/composelife/database/CellStateQueries$GetCellStatesByPatternCollectionIdQuery",
      "app/cash/sqldelight/Query"
  | "com/alexvanyo/composelife/database/CellStateQueries$deleteCellState$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/database/CellStateQueries$deleteCellState$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/database/CellStateQueries$insertCellState$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/database/CellStateQueries$insertCellState$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/database/CellStateQueries$updateCellState$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/database/CellStateQueries$updateCellState$1",
      "kotlin/coroutines/Continuation" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def csqCheckInstanceOf (cls : String) (v : CsqVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c ext =>
    match c, ext with
    | "app/cash/sqldelight/db/SqlDriver", .driver _ => true
    | "app/cash/sqldelight/Query$Listener", .listener _ => true
    | "app/cash/sqldelight/db/SqlCursor", .cursor _ => true
    | "app/cash/sqldelight/db/SqlPreparedStatement", .stmt _ => true
    | "app/cash/sqldelight/db/QueryResult", .queryResult _ => true
    | "app/cash/sqldelight/Query", .queryObj _ _ _ _ _ => true
    | "app/cash/sqldelight/Query", .delegatedQuery _ => true
    | "app/cash/sqldelight/ExecutableQuery", .executableQueryObj _ _ _ _ => true
    | "app/cash/sqldelight/ColumnAdapter", .columnAdapter _ => true
    | "kotlin/jvm/functions/Function1", .mapper1 _ => true
    | "kotlin/jvm/functions/Function1", .lambda _ _ => true
    | "kotlin/jvm/functions/Function9", .mapper9 _ => true
    | "kotlin/jvm/functions/Function9", .defaultMapper9 _ => true
    | "kotlin/coroutines/Continuation", .continuation _ => true
    | "java/lang/Number", .longBox _ => true
    | "java/lang/Long", .longBox _ => true
    | "java/lang/Object", _ => true
    | _, _ => false) cls v

private def csqCheckCast (cls : String) (v : CsqVal) : Option CsqVal :=
  match cls, v with
  | "java/lang/Number", .boxedLong _ => some v
  | "java/lang/Long", .boxedLong _ => some v
  | "java/lang/String", .str _ => some v
  | _, _ =>
    Jvm.defaultCheckCast (fun c ext =>
      match c, ext with
      | "app/cash/sqldelight/db/SqlDriver", .driver _ => some (.ext ext)
      | "app/cash/sqldelight/Query$Listener", .listener _ => some (.ext ext)
      | "app/cash/sqldelight/db/SqlCursor", .cursor _ => some (.ext ext)
      | "app/cash/sqldelight/db/SqlPreparedStatement", .stmt _ => some (.ext ext)
      | "app/cash/sqldelight/db/QueryResult", .queryResult _ => some (.ext ext)
      | "app/cash/sqldelight/Query", .queryObj _ _ _ _ _ => some (.ext ext)
      | "app/cash/sqldelight/Query", .delegatedQuery _ => some (.ext ext)
      | "app/cash/sqldelight/ExecutableQuery", .executableQueryObj _ _ _ _ => some (.ext ext)
      | "app/cash/sqldelight/ColumnAdapter", .columnAdapter _ => some (.ext ext)
      | "kotlin/jvm/functions/Function1", .mapper1 _ => some (.ext ext)
      | "kotlin/jvm/functions/Function1", .lambda _ _ => some (.ext ext)
      | "kotlin/jvm/functions/Function9", .mapper9 _ => some (.ext ext)
      | "kotlin/jvm/functions/Function9", .defaultMapper9 _ => some (.ext ext)
      | "kotlin/coroutines/Continuation", .continuation _ => some (.ext ext)
      | "java/lang/Number", .longBox _ => some (.ext ext)
      | "java/lang/Long", .longBox _ => some (.ext ext)
      | "java/lang/Object", _ => some (.ext ext)
      | _, _ => none) cls v

private def csqBeqRefExt : CsqExt → CsqExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, .longBox _ | .longBox _, .coroutineSuspended => some false
  | .coroutineSuspended, .unit | .unit, .coroutineSuspended => some false
  | .unit, .unit => some true
  | _, _ => none

private def csqExtDisjointFromHeap : CsqExt → Bool
  | .coroutineSuspended => true
  | _ => false

private def csqResolveStatic (st : CsqState) (cls field _desc : String) : Option CsqVal :=
  match cls, field with
  | "kotlin/Unit", "INSTANCE" => some (.ext .unit)
  | "com/alexvanyo/composelife/database/CellStateQueries$getCellStates$2", "INSTANCE" =>
    some (.ext (.defaultMapper9 "getCellStates"))
  | "com/alexvanyo/composelife/database/CellStateQueries$getCellStateById$2", "INSTANCE" =>
    some (.ext (.defaultMapper9 "getCellStateById"))
  | "com/alexvanyo/composelife/database/CellStateQueries$getAutosavedCellStates$2", "INSTANCE" =>
    some (.ext (.defaultMapper9 "getAutosavedCellStates"))
  | "com/alexvanyo/composelife/database/CellStateQueries$getCellStatesByPatternCollectionId$2", "INSTANCE" =>
    some (.ext (.defaultMapper9 "getCellStatesByPatternCollectionId"))
  | "com/alexvanyo/composelife/database/CellStateQueries$getMostRecentAutosavedCellState$2", "INSTANCE" =>
    some (.ext (.defaultMapper9 "getMostRecentAutosavedCellState"))
  | _, _ => st.jvmHeap.getStatic? cls field

private def csqStepInvokeSpecial (st : CsqState) (cls method desc : String) :
    Option CsqState ⊕ Option CsqVal :=
  match cls with
  | "app/cash/sqldelight/Query" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/functions/Function1;)V", _mapper :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if csqIsSubtypeOf objCls "app/cash/sqldelight/Query" then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "app/cash/sqldelight/SuspendingTransacterImpl" =>
    match method, desc, st.stack with
    | "<init>", "(Lapp/cash/sqldelight/db/SqlDriver;)V", drvVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls fields) =>
        if csqIsSubtypeOf objCls "app/cash/sqldelight/SuspendingTransacterImpl" then
          let fields' := ("driver", drvVal) :: fields.filter (fun (f, _) => f != "driver")
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            jvmHeap := st.jvmHeap.set addr (.instance objCls fields')
          })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/ContinuationImpl" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/coroutines/Continuation;)V", _cont :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if csqIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/ContinuationImpl" then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/lang/IllegalStateException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalStateException" _) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance "java/lang/IllegalStateException" [("message", .str msg)])
        })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/CellStateQueries$GetCellStateByIdQuery" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/database/CellStateQueries;JLkotlin/jvm/functions/Function1;)V",
        _mapper :: .i64 idVal :: qVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/database/CellStateQueries$GetCellStateByIdQuery" _) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance csqClsGetByIdQuery [("this$0", qVal), ("id", .i64 idVal)])
        })
      | _ => .inr none
    | "<init>", "(Lcom/alexvanyo/composelife/database/CellStateQueries;JLkotlin/jvm/functions/Function1;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: _mapper :: .i64 idVal :: qVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/database/CellStateQueries$GetCellStateByIdQuery" _) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance csqClsGetByIdQuery [("this$0", qVal), ("id", .i64 idVal)])
        })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/CellStateQueries$GetCellStatesByPatternCollectionIdQuery" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/database/CellStateQueries;Lcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/jvm/functions/Function1;)V",
        _mapper :: pcIdVal :: qVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/database/CellStateQueries$GetCellStatesByPatternCollectionIdQuery" _) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance csqClsGetByPcIdQuery [("this$0", qVal), ("patternCollectionId", pcIdVal)])
        })
      | _ => .inr none
    | "<init>", "(Lcom/alexvanyo/composelife/database/CellStateQueries;Lcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: _mapper :: pcIdVal :: qVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/database/CellStateQueries$GetCellStatesByPatternCollectionIdQuery" _) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance csqClsGetByPcIdQuery [("this$0", qVal), ("patternCollectionId", pcIdVal)])
        })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/CellStateQueries$deleteCellState$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/database/CellStateQueries;Lkotlin/coroutines/Continuation;)V",
        _cont :: qVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/database/CellStateQueries$deleteCellState$1" _) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance csqClsDeleteCont
            [("this$0", qVal), ("label", .i32 0), ("result", .ext .unit)])
        })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/CellStateQueries$insertCellState$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/database/CellStateQueries;Lkotlin/coroutines/Continuation;)V",
        _cont :: qVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/database/CellStateQueries$insertCellState$1" _) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance csqClsInsertCont
            [("this$0", qVal), ("label", .i32 0), ("result", .ext .unit)])
        })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/CellStateQueries$updateCellState$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/database/CellStateQueries;Lkotlin/coroutines/Continuation;)V",
        _cont :: qVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/database/CellStateQueries$updateCellState$1" _) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance csqClsUpdateCont
            [("this$0", qVal), ("label", .i32 0), ("result", .ext .unit)])
        })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

private def csqStepInvokeStatic (st : CsqState) (cls method desc : String) :
    Option CsqState ⊕ Option CsqVal :=
  match cls with
  | "com/alexvanyo/composelife/database/CellStateQueries" =>
    match method, desc, st.stack with
    | "access$getDriver", "(Lcom/alexvanyo/composelife/database/CellStateQueries;)Lapp/cash/sqldelight/db/SqlDriver;",
        .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ fields) =>
        match (fields.find? (fun (f, _) => f == "driver")).map Prod.snd with
        | some drv => .inl (some { st with pc := st.pc + 1, stack := drv :: rest })
        | none => .inr none
      | _ => .inr none
    | "access$getCellStateAdapter$p",
        "(Lcom/alexvanyo/composelife/database/CellStateQueries;)Lcom/alexvanyo/composelife/database/CellState$Adapter;",
        .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ fields) =>
        match (fields.find? (fun (f, _) => f == "cellStateAdapter")).map Prod.snd with
        | some ad => .inl (some { st with pc := st.pc + 1, stack := ad :: rest })
        | none => .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "app/cash/sqldelight/QueryKt" =>
    match method, desc, st.stack with
    | "Query",
        "(I[Ljava/lang/String;Lapp/cash/sqldelight/db/SqlDriver;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Lkotlin/jvm/functions/Function1;)Lapp/cash/sqldelight/Query;",
        _mapper :: .str sql :: .str name :: .str fileName :: .ext (.driver _) :: arrVal :: idVal :: rest =>
      match idVal.asI32?, csqReadStrArray? st.jvmHeap arrVal with
      | some qid, some tables =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.queryObj qid tables fileName name sql) :: rest })
      | _, _ => .inr none
    | "Query",
        "(ILapp/cash/sqldelight/db/SqlDriver;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Lkotlin/jvm/functions/Function1;)Lapp/cash/sqldelight/ExecutableQuery;",
        _mapper :: .str sql :: .str name :: .str fileName :: .ext (.driver _) :: idVal :: rest =>
      match idVal.asI32? with
      | some qid =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.executableQueryObj qid fileName name sql) :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/SpillingKt" =>
    match method, desc, st.stack with
    | "nullOutSpilledVariable", "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | _, _, _ => .inr none
  | "kotlin/jvm/internal/Intrinsics" =>
    match method, desc, st.stack with
    | "checkNotNull", "(Ljava/lang/Object;)V", obj :: rest =>
      if obj.isNull then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "java/lang/Long" =>
    match method, desc, st.stack with
    | "valueOf", "(J)Ljava/lang/Long;", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedLong v :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/CellStateId" =>
    match method, desc, st.stack with
    | "box-impl", "(J)Lcom/alexvanyo/composelife/database/CellStateId;", .i64 v :: rest =>
      let (addr, jh') := st.jvmHeap.alloc (.instance csqClsCellStateId [("value", .i64 v)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionId" =>
    match method, desc, st.stack with
    | "box-impl", "(J)Lcom/alexvanyo/composelife/database/PatternCollectionId;", .i64 v :: rest =>
      let (addr, jh') := st.jvmHeap.alloc (.instance csqClsPatternCollectionId [("value", .i64 v)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/Boxing" =>
    match method, desc, st.stack with
    | "boxInt", "(I)Ljava/lang/Integer;", v :: rest =>
      match v.asI32? with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .boxedInt x :: rest })
      | none => .inr none
    | "boxLong", "(J)Ljava/lang/Long;", v :: rest =>
      match v.asI64? with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .boxedLong x :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlin/coroutines/intrinsics/IntrinsicsKt" =>
    match method, desc, st.stack with
    | "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
    | _, _, _ => .inr none
  | "kotlin/ResultKt" =>
    match method, desc, st.stack with
    | "throwOnFailure", "(Ljava/lang/Object;)V", v :: rest =>
      match v with
      | .ext (.throwable _) => .inr none
      | _ => .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "kotlin/text/StringsKt" =>
    match method, desc, st.stack with
    | "trimMargin$default", "(Ljava/lang/String;Ljava/lang/String;ILjava/lang/Object;)Ljava/lang/String;",
        _obj :: maskVal :: prefixVal :: .str s :: rest =>
      match maskVal.asI32? with
      | some mask =>
        let pfx? : Option String :=
          if (mask &&& 1) != 0 then some "|"
          else match prefixVal with | .str p => some p | _ => none
        match pfx? with
        | some pfx => .inl (some { st with pc := st.pc + 1, stack := .str (csqTrimMargin s pfx) :: rest })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

private def csqStepInvokeVirtual (st : CsqState) (cls method desc : String) :
    Option CsqState ⊕ Option CsqVal :=
  match cls with
  | "com/alexvanyo/composelife/database/CellStateQueries" =>
    match method, desc, st.stack with
    | "getDriver", "()Lapp/cash/sqldelight/db/SqlDriver;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ fields) =>
        match (fields.find? (fun (f, _) => f == "driver")).map Prod.snd with
        | some drv => .inl (some { st with pc := st.pc + 1, stack := drv :: rest })
        | none => .inr none
      | _ => .inr none
    | "notifyQueries", "(ILkotlin/jvm/functions/Function1;)V", _emit :: idVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, idVal.asI32? with
      | some (.instance _ _), some qid =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with ops := st.heap.ops ++ [.notifyQueries qid] }
        })
      | _, _ => .inr none
    | "getCellStates", "(Lkotlin/jvm/functions/Function9;)Lapp/cash/sqldelight/Query;",
        _mapper :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.delegatedQuery "getCellStates") :: rest })
      | _ => .inr none
    | "getCellStateById-s7NAHtg", "(JLkotlin/jvm/functions/Function9;)Lapp/cash/sqldelight/Query;",
        _mapper :: .i64 _ :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.delegatedQuery "getCellStateById") :: rest })
      | _ => .inr none
    | "getAutosavedCellStates", "(Lkotlin/jvm/functions/Function9;)Lapp/cash/sqldelight/Query;",
        _mapper :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.delegatedQuery "getAutosavedCellStates") :: rest })
      | _ => .inr none
    | "getCellStatesByPatternCollectionId-PiycyME",
        "(Lcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/jvm/functions/Function9;)Lapp/cash/sqldelight/Query;",
        _mapper :: _pcId :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.delegatedQuery "getCellStatesByPatternCollectionId") :: rest
        })
      | _ => .inr none
    | "getMostRecentAutosavedCellState", "(Lkotlin/jvm/functions/Function9;)Lapp/cash/sqldelight/Query;",
        _mapper :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.delegatedQuery "getMostRecentAutosavedCellState") :: rest
        })
      | _ => .inr none
    | "deleteCellState-s7NAHtg", "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i64 _ :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.delegatedSuspend "deleteCellState") :: rest })
      | _ => .inr none
    | "insertCellState-VynPDCs",
        "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _pcId :: _auto :: .i64 _ :: _serFile :: _ser :: _ext :: _desc :: _name ::
          .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.delegatedSuspend "insertCellState") :: rest })
      | _ => .inr none
    | "updateCellState-lpoGn-U",
        "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .i64 _ :: _pcId :: _auto :: .i64 _ :: _serFile :: _ser :: _ext :: _desc :: _name ::
          .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.delegatedSuspend "updateCellState") :: rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/CellState$Adapter" =>
    match method, desc, st.stack with
    | "getIdAdapter", "()Lapp/cash/sqldelight/ColumnAdapter;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ fields) =>
        match (fields.find? (fun (f, _) => f == "idAdapter")).map Prod.snd with
        | some ad => .inl (some { st with pc := st.pc + 1, stack := ad :: rest })
        | none => .inr none
      | _ => .inr none
    | "getPatternCollectionIdAdapter", "()Lapp/cash/sqldelight/ColumnAdapter;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ fields) =>
        match (fields.find? (fun (f, _) => f == "patternCollectionIdAdapter")).map Prod.snd with
        | some ad => .inl (some { st with pc := st.pc + 1, stack := ad :: rest })
        | none => .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionId" =>
    match method, desc, st.stack with
    | "unbox-impl", "()J", .heapRef addr :: rest =>
      match csqReadIdValue? st.jvmHeap csqClsPatternCollectionId addr with
      | some v => .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "java/lang/Number" =>
    match method, desc, st.stack with
    | "longValue", "()J", .ext (.longBox v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "longValue", "()J", .boxedLong v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _, _ => .inr none
  | "java/lang/Long" =>
    match method, desc, st.stack with
    | "longValue", "()J", .ext (.longBox v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "longValue", "()J", .boxedLong v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

private def csqStepInvokeInterface (st : CsqState) (cls method desc : String) :
    Option CsqState ⊕ Option CsqVal :=
  match cls with
  | "app/cash/sqldelight/db/SqlDriver" =>
    match method, desc, st.stack with
    | "addListener", "([Ljava/lang/String;Lapp/cash/sqldelight/Query$Listener;)V",
        .ext (.listener lId) :: arrVal :: .ext (.driver _) :: rest =>
      match csqReadStrArray? st.jvmHeap arrVal with
      | some tables =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with ops := st.heap.ops ++ [.addListener tables lId] }
        })
      | none => .inr none
    | "removeListener", "([Ljava/lang/String;Lapp/cash/sqldelight/Query$Listener;)V",
        .ext (.listener lId) :: arrVal :: .ext (.driver _) :: rest =>
      match csqReadStrArray? st.jvmHeap arrVal with
      | some tables =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with ops := st.heap.ops ++ [.removeListener tables lId] }
        })
      | none => .inr none
    | "executeQuery",
        "(Ljava/lang/Integer;Ljava/lang/String;Lkotlin/jvm/functions/Function1;ILkotlin/jvm/functions/Function1;)Lapp/cash/sqldelight/db/QueryResult;",
        _binder :: paramsVal :: _mapper :: .str sql :: idVal :: .ext (.driver _) :: rest =>
      let idOpt? : Option (Option UInt32) := match idVal with
        | .null => some none
        | .boxedInt i => some (some i)
        | _ => none
      match idOpt?, paramsVal.asI32? with
      | some idOpt, some params =>
        let resId := st.heap.nextQueryResultId
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.queryResult resId) :: rest
          heap := {
            st.heap with
            ops := st.heap.ops ++ [.executeQuery idOpt sql params]
            nextQueryResultId := resId + 1
          }
        })
      | _, _ => .inr none
    | "execute",
        "(Ljava/lang/Integer;Ljava/lang/String;ILkotlin/jvm/functions/Function1;)Lapp/cash/sqldelight/db/QueryResult;",
        _binder :: paramsVal :: .str sql :: idVal :: .ext (.driver _) :: rest =>
      let idOpt? : Option (Option UInt32) := match idVal with
        | .null => some none
        | .boxedInt i => some (some i)
        | _ => none
      match idOpt?, paramsVal.asI32? with
      | some idOpt, some params =>
        let resId := st.heap.nextQueryResultId
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.queryResult resId) :: rest
          heap := {
            st.heap with
            ops := st.heap.ops ++ [.execute idOpt sql params]
            nextQueryResultId := resId + 1
          }
        })
      | _, _ => .inr none
    | _, _, _ => .inr none
  | "app/cash/sqldelight/db/QueryResult" =>
    match method, desc, st.stack with
    | "await", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .ext (.queryResult _) :: rest =>
      let ret : CsqVal :=
        if st.heap.awaitReturnsSuspended then .ext .coroutineSuspended
        else .ext (.longBox st.heap.awaitRowsAffected)
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
    | _, _, _ => .inr none
  | "app/cash/sqldelight/ColumnAdapter" =>
    match method, desc, st.stack with
    | "encode", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .heapRef addr :: .ext (.columnAdapter kind) :: rest =>
      let targetCls := match kind with
        | .cellStateId => csqClsCellStateId
        | .patternCollectionId => csqClsPatternCollectionId
      match csqReadIdValue? st.jvmHeap targetCls addr with
      | some v => .inl (some { st with pc := st.pc + 1, stack := .boxedLong v :: rest })
      | none => .inr none
    | "decode", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .boxedLong v :: .ext (.columnAdapter kind) :: rest =>
      let targetCls := match kind with
        | .cellStateId => csqClsCellStateId
        | .patternCollectionId => csqClsPatternCollectionId
      let (addr, jh') := st.jvmHeap.alloc (.instance targetCls [("value", .i64 v)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  | "app/cash/sqldelight/db/SqlCursor" =>
    match method, desc, st.stack with
    | "getLong", "(I)Ljava/lang/Long;", idxVal :: .ext (.cursor _) :: rest =>
      match idxVal.asI32? with
      | some 0 => .inl (some { st with pc := st.pc + 1, stack := .boxedLong st.heap.cursorRow.id :: rest })
      | some 6 => .inl (some { st with pc := st.pc + 1, stack := .boxedLong st.heap.cursorRow.generation :: rest })
      | some 8 =>
        let v : CsqVal := match st.heap.cursorRow.patternCollectionId with
          | some pc => .boxedLong pc
          | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | _ => .inr none
    | "getString", "(I)Ljava/lang/String;", idxVal :: .ext (.cursor _) :: rest =>
      match idxVal.asI32? with
      | some 1 => .inl (some { st with pc := st.pc + 1, stack := csqOptStrToVal st.heap.cursorRow.name :: rest })
      | some 2 => .inl (some { st with pc := st.pc + 1, stack := csqOptStrToVal st.heap.cursorRow.description :: rest })
      | some 3 => .inl (some { st with pc := st.pc + 1, stack := csqOptStrToVal st.heap.cursorRow.formatExtension :: rest })
      | some 4 => .inl (some { st with pc := st.pc + 1, stack := csqOptStrToVal st.heap.cursorRow.serializedCellState :: rest })
      | some 5 => .inl (some { st with pc := st.pc + 1, stack := csqOptStrToVal st.heap.cursorRow.serializedCellStateFile :: rest })
      | _ => .inr none
    | "getBoolean", "(I)Ljava/lang/Boolean;", idxVal :: .ext (.cursor _) :: rest =>
      match idxVal.asI32? with
      | some 7 => .inl (some { st with pc := st.pc + 1, stack := .boxedBool st.heap.cursorRow.wasAutosaved :: rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "app/cash/sqldelight/db/SqlPreparedStatement" =>
    match method, desc, st.stack with
    | "bindLong", "(ILjava/lang/Long;)V", valObj :: idxVal :: .ext (.stmt _) :: rest =>
      let valOpt? : Option (Option UInt64) := match valObj with
        | .null => some none
        | .boxedLong v => some (some v)
        | _ => none
      match idxVal.asI32?, valOpt? with
      | some idx, some valOpt =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with binds := st.heap.binds ++ [.long idx valOpt] }
        })
      | _, _ => .inr none
    | "bindString", "(ILjava/lang/String;)V", valObj :: idxVal :: .ext (.stmt _) :: rest =>
      match idxVal.asI32?, csqValToOptStr? valObj with
      | some idx, some valOpt =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with binds := st.heap.binds ++ [.str idx valOpt] }
        })
      | _, _ => .inr none
    | "bindBoolean", "(ILjava/lang/Boolean;)V", valObj :: idxVal :: .ext (.stmt _) :: rest =>
      let valOpt? : Option (Option Bool) := match valObj with
        | .null => some none
        | .boxedBool b => some (some b)
        | _ => none
      match idxVal.asI32?, valOpt? with
      | some idx, some valOpt =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with binds := st.heap.binds ++ [.bool idx valOpt] }
        })
      | _, _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/jvm/functions/Function1" =>
    match method, desc, st.stack with
    | "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;", .str tbl :: .ext (.mapper1 _) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext .unit :: rest
        heap := { st.heap with ops := st.heap.ops ++ [.emitTable tbl] }
      })
    | _, _, _ => .inr none
  | "kotlin/jvm/functions/Function9" =>
    match method, desc, st.stack with
    | "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        pcIdVal :: .boxedBool auto :: .boxedLong gen :: serFileVal :: serVal :: extVal ::
          descVal :: nameVal :: .heapRef idAddr :: .ext (.mapper9 _) :: rest =>
      match csqReadIdValue? st.jvmHeap csqClsCellStateId idAddr,
          csqValToOptStr? nameVal, csqValToOptStr? descVal, csqValToOptStr? extVal,
          csqValToOptStr? serVal, csqValToOptStr? serFileVal,
          csqReadOptPcId? st.jvmHeap pcIdVal with
      | some idVal, some nm, some ds, some ex, some sr, some sf, some pcOpt =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.mappedRow idVal nm ds ex sr sf gen auto pcOpt) :: rest
        })
      | _, _, _, _, _, _, _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

private def csqLambdaArity? (desc : String) : Option Nat :=
  match desc.utf8ByteSize with
  | 34 => some 0
  | 88 | 119 | 162 | 180 => some 2
  | 235 => some 9
  | 236 => some 10
  | _ => none

private def csqStepInvokeDynamic (st : CsqState) (bsmKind bsmArg desc : String) :
    Option CsqState ⊕ Option CsqVal :=
  if bsmKind == "LambdaMetafactory" then
    match csqLambdaArity? desc with
    | some arity => Jvm.stepInvokeDynamicPopN st arity (fun _ => .ext (.lambda bsmArg arity))
    | none => .inr none
  else
    .inr none

/-- JVM hooks for verifying all 52 lifted `CellStateQueries` bytecode programs. -/
def csqHooks : Jvm.JvmHooks CsqExt CsqHeap where
  isSubtypeOf := csqIsSubtypeOf
  checkInstanceOf := csqCheckInstanceOf
  checkCast := csqCheckCast
  beqRefExt := csqBeqRefExt
  extDisjointFromHeap := csqExtDisjointFromHeap
  resolveStatic := csqResolveStatic
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := csqStepInvokeSpecial
  stepInvokeStatic := csqStepInvokeStatic
  stepInvokeVirtual := csqStepInvokeVirtual
  stepInvokeInterface := csqStepInvokeInterface
  stepInvokeDynamic := csqStepInvokeDynamic

local instance : Jvm.HasDefaultIsZero csqHooks := ⟨rfl⟩

/-! ### Group 1: `CellStateQueries$GetCellStateByIdQuery` (8 methods) -/

theorem csq_getCellStateByIdQuery_init_equiv
    (drvId mId : Nat) (idVal : UInt64) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    let jh1 := (jh0.alloc (.instance csqClsGetByIdQuery [])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 20 CellStateQueries_GetCellStateByIdQuery_init_prog
        (initCsqState [(0, .heapRef 1), (1, .heapRef 0), (2, .i64 idVal), (4, .ext (.mapper1 mId))] hp jh1) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance csqClsGetByIdQuery [("id", .i64 idVal), ("this$0", .heapRef 0)]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_getCellStateByIdQuery_getId_equiv (idVal : UInt64) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsGetByIdQuery [("id", .i64 idVal)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 10 CellStateQueries_GetCellStateByIdQuery_getId_prog
        (initCsqState [(0, .heapRef 0)] hp jh0) = some (.i64 idVal, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem csq_getCellStateByIdQuery_addListener_equiv (drvId lId : Nat) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    let jh1 := (jh0.alloc (.instance csqClsGetByIdQuery [("this$0", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 25 CellStateQueries_GetCellStateByIdQuery_addListener_prog
        (initCsqState [(0, .heapRef 1), (1, .ext (.listener lId))] hp jh1) =
        some (.unit, endSt) ∧
      endSt.heap.ops = hp.ops ++ [.addListener ["cellState"] lId] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_getCellStateByIdQuery_removeListener_equiv (drvId lId : Nat) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    let jh1 := (jh0.alloc (.instance csqClsGetByIdQuery [("this$0", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 25 CellStateQueries_GetCellStateByIdQuery_removeListener_prog
        (initCsqState [(0, .heapRef 1), (1, .ext (.listener lId))] hp jh1) =
        some (.unit, endSt) ∧
      endSt.heap.ops = hp.ops ++ [.removeListener ["cellState"] lId] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_getCellStateByIdQuery_execute_equiv (drvId mId : Nat) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    let jh1 := (jh0.alloc (.instance csqClsGetByIdQuery [("this$0", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 25 CellStateQueries_GetCellStateByIdQuery_execute_prog
        (initCsqState [(0, .heapRef 1), (1, .ext (.mapper1 mId))] hp jh1) =
        some (.ext (.queryResult hp.nextQueryResultId), endSt) ∧
      endSt.heap.ops = hp.ops ++
        [.executeQuery (some 3086080777)
          "SELECT cellState.id, cellState.name, cellState.description, cellState.formatExtension, cellState.serializedCellState, cellState.serializedCellStateFile, cellState.generation, cellState.wasAutosaved, cellState.patternCollectionId\nFROM cellState\nWHERE id=?"
          1] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_getCellStateByIdQuery_toString_equiv (hp : CsqHeap) :
    ∃ endSt,
      Jvm.runJvmRes csqHooks 10 CellStateQueries_GetCellStateByIdQuery_toString_prog
        (initCsqState [(0, .null)] hp {}) =
        some (.str "CellState.sq:getCellStateById", endSt) := by
  jvm_to_fast
  dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem csq_getCellStateByIdQuery_execute_lambda_0_equiv
    (sId : Nat) (idVal : UInt64) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateAdapter
        [("idAdapter", .ext (.columnAdapter .cellStateId)),
         ("patternCollectionIdAdapter", .ext (.columnAdapter .patternCollectionId))])).2
    let jh1 := (jh0.alloc
      (.instance csqClsCellStateQueries [("cellStateAdapter", .heapRef 0)])).2
    let jh2 := (jh1.alloc
      (.instance csqClsGetByIdQuery [("this$0", .heapRef 1), ("id", .i64 idVal)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 30 CellStateQueries_GetCellStateByIdQuery_execute_lambda_0_prog
        (initCsqState [(0, .heapRef 1), (1, .heapRef 2), (2, .ext (.stmt sId))] hp jh2) =
        some (.ext .unit, endSt) ∧
      endSt.heap.binds = hp.binds ++ [.long 0 (some idVal)] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_getCellStateByIdQuery_init_1_equiv
    (drvId mId : Nat) (idVal : UInt64) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    let jh1 := (jh0.alloc (.instance csqClsGetByIdQuery [])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 15 CellStateQueries_GetCellStateByIdQuery_init_1_prog
        (initCsqState
          [(0, .heapRef 1), (1, .heapRef 0), (2, .i64 idVal), (4, .ext (.mapper1 mId)), (5, .null)]
          hp jh1) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance csqClsGetByIdQuery [("this$0", .heapRef 0), ("id", .i64 idVal)]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

/-! ### Group 2: `CellStateQueries$GetCellStatesByPatternCollectionIdQuery` (8 methods) -/

theorem csq_getCellStatesByPcIdQuery_init_equiv
    (drvId mId : Nat) (pcIdVal : CsqVal) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    let jh1 := (jh0.alloc (.instance csqClsGetByPcIdQuery [])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 20 CellStateQueries_GetCellStatesByPatternCollectionIdQuery_init_prog
        (initCsqState [(0, .heapRef 1), (1, .heapRef 0), (2, pcIdVal), (3, .ext (.mapper1 mId))] hp jh1) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance csqClsGetByPcIdQuery [("patternCollectionId", pcIdVal), ("this$0", .heapRef 0)]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_getCellStatesByPcIdQuery_getPatternCollectionId_equiv (pcIdVal : CsqVal) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsGetByPcIdQuery [("patternCollectionId", pcIdVal)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 10 CellStateQueries_GetCellStatesByPatternCollectionIdQuery_getPatternCollectionId_prog
        (initCsqState [(0, .heapRef 0)] hp jh0) = some (pcIdVal, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem csq_getCellStatesByPcIdQuery_addListener_equiv (drvId lId : Nat) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    let jh1 := (jh0.alloc (.instance csqClsGetByPcIdQuery [("this$0", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 25 CellStateQueries_GetCellStatesByPatternCollectionIdQuery_addListener_prog
        (initCsqState [(0, .heapRef 1), (1, .ext (.listener lId))] hp jh1) =
        some (.unit, endSt) ∧
      endSt.heap.ops = hp.ops ++ [.addListener ["cellState"] lId] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_getCellStatesByPcIdQuery_removeListener_equiv (drvId lId : Nat) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    let jh1 := (jh0.alloc (.instance csqClsGetByPcIdQuery [("this$0", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 25 CellStateQueries_GetCellStatesByPatternCollectionIdQuery_removeListener_prog
        (initCsqState [(0, .heapRef 1), (1, .ext (.listener lId))] hp jh1) =
        some (.unit, endSt) ∧
      endSt.heap.ops = hp.ops ++ [.removeListener ["cellState"] lId] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_getCellStatesByPcIdQuery_execute_equiv
    (drvId mId : Nat) (pcId : UInt64) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    let jh1 := (jh0.alloc (.instance csqClsPatternCollectionId [("value", .i64 pcId)])).2
    let jh2 := (jh1.alloc
      (.instance csqClsGetByPcIdQuery [("this$0", .heapRef 0), ("patternCollectionId", .heapRef 1)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 35 CellStateQueries_GetCellStatesByPatternCollectionIdQuery_execute_prog
        (initCsqState [(0, .heapRef 2), (1, .ext (.mapper1 mId))] hp jh2) =
        some (.ext (.queryResult hp.nextQueryResultId), endSt) ∧
      ∃ rawSql, endSt.heap.ops = hp.ops ++ [.executeQuery none (csqTrimMargin rawSql "|") 1] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · exact ⟨_, rfl⟩

theorem csq_getCellStatesByPcIdQuery_toString_equiv (hp : CsqHeap) :
    ∃ endSt,
      Jvm.runJvmRes csqHooks 10 CellStateQueries_GetCellStatesByPatternCollectionIdQuery_toString_prog
        (initCsqState [(0, .null)] hp {}) =
        some (.str "CellState.sq:getCellStatesByPatternCollectionId", endSt) := by
  jvm_to_fast
  dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem csq_getCellStatesByPcIdQuery_execute_lambda_0_null_equiv
    (sId : Nat) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateAdapter
        [("idAdapter", .ext (.columnAdapter .cellStateId)),
         ("patternCollectionIdAdapter", .ext (.columnAdapter .patternCollectionId))])).2
    let jh1 := (jh0.alloc
      (.instance csqClsCellStateQueries [("cellStateAdapter", .heapRef 0)])).2
    let jh2 := (jh1.alloc
      (.instance csqClsGetByPcIdQuery [("this$0", .heapRef 1), ("patternCollectionId", .null)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 45 CellStateQueries_GetCellStatesByPatternCollectionIdQuery_execute_lambda_0_prog
        (initCsqState [(0, .heapRef 2), (1, .heapRef 1), (2, .ext (.stmt sId))] hp jh2) =
        some (.ext .unit, endSt) ∧
      endSt.heap.binds = hp.binds ++ [.long 0 none] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_getCellStatesByPcIdQuery_execute_lambda_0_nonNull_equiv
    (sId : Nat) (pcId : UInt64) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateAdapter
        [("idAdapter", .ext (.columnAdapter .cellStateId)),
         ("patternCollectionIdAdapter", .ext (.columnAdapter .patternCollectionId))])).2
    let jh1 := (jh0.alloc
      (.instance csqClsCellStateQueries [("cellStateAdapter", .heapRef 0)])).2
    let jh2 := (jh1.alloc (.instance csqClsPatternCollectionId [("value", .i64 pcId)])).2
    let jh3 := (jh2.alloc
      (.instance csqClsGetByPcIdQuery [("this$0", .heapRef 1), ("patternCollectionId", .heapRef 2)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 50 CellStateQueries_GetCellStatesByPatternCollectionIdQuery_execute_lambda_0_prog
        (initCsqState [(0, .heapRef 3), (1, .heapRef 1), (2, .ext (.stmt sId))] hp jh3) =
        some (.ext .unit, endSt) ∧
      endSt.heap.binds = hp.binds ++ [.long 0 (some pcId)] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_getCellStatesByPcIdQuery_init_1_equiv
    (drvId mId : Nat) (pcIdVal : CsqVal) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    let jh1 := (jh0.alloc (.instance csqClsGetByPcIdQuery [])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 15 CellStateQueries_GetCellStatesByPatternCollectionIdQuery_init_1_prog
        (initCsqState
          [(0, .heapRef 1), (1, .heapRef 0), (2, pcIdVal), (3, .ext (.mapper1 mId)), (4, .null)]
          hp jh1) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance csqClsGetByPcIdQuery [("this$0", .heapRef 0), ("patternCollectionId", pcIdVal)]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

/-! ### Groups 3, 4, 5: Coroutine Continuations (`deleteCellState$1`, `insertCellState$1`, `updateCellState$1`) (6 methods) -/

theorem csq_deleteCellState_1_init_equiv (qVal contVal : CsqVal) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc (.instance csqClsDeleteCont [])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 15 CellStateQueries_deleteCellState_1_init_prog
        (initCsqState [(0, .heapRef 0), (1, qVal), (2, contVal)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance csqClsDeleteCont [("this$0", qVal)]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_deleteCellState_1_invokeSuspend_equiv
    (lbl : UInt32) (resVal : CsqVal) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc (.instance csqClsCellStateQueries [])).2
    let jh1 := (jh0.alloc
      (.instance csqClsDeleteCont [("this$0", .heapRef 0), ("label", .i32 lbl), ("result", .ext .unit)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 25 CellStateQueries_deleteCellState_1_invokeSuspend_prog
        (initCsqState [(0, .heapRef 1), (1, resVal)] hp jh1) =
        some (.ext (.delegatedSuspend "deleteCellState"), endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance csqClsDeleteCont
          [("label", .i32 (lbl ||| 2147483648)), ("result", resVal), ("this$0", .heapRef 0)]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_insertCellState_1_init_equiv (qVal contVal : CsqVal) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc (.instance csqClsInsertCont [])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 15 CellStateQueries_insertCellState_1_init_prog
        (initCsqState [(0, .heapRef 0), (1, qVal), (2, contVal)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance csqClsInsertCont [("this$0", qVal)]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_insertCellState_1_invokeSuspend_equiv
    (lbl : UInt32) (resVal : CsqVal) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc (.instance csqClsCellStateQueries [])).2
    let jh1 := (jh0.alloc
      (.instance csqClsInsertCont [("this$0", .heapRef 0), ("label", .i32 lbl), ("result", .ext .unit)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 30 CellStateQueries_insertCellState_1_invokeSuspend_prog
        (initCsqState [(0, .heapRef 1), (1, resVal)] hp jh1) =
        some (.ext (.delegatedSuspend "insertCellState"), endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance csqClsInsertCont
          [("label", .i32 (lbl ||| 2147483648)), ("result", resVal), ("this$0", .heapRef 0)]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_updateCellState_1_init_equiv (qVal contVal : CsqVal) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc (.instance csqClsUpdateCont [])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 15 CellStateQueries_updateCellState_1_init_prog
        (initCsqState [(0, .heapRef 0), (1, qVal), (2, contVal)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance csqClsUpdateCont [("this$0", qVal)]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_updateCellState_1_invokeSuspend_equiv
    (lbl : UInt32) (resVal : CsqVal) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc (.instance csqClsCellStateQueries [])).2
    let jh1 := (jh0.alloc
      (.instance csqClsUpdateCont [("this$0", .heapRef 0), ("label", .i32 lbl), ("result", .ext .unit)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 30 CellStateQueries_updateCellState_1_invokeSuspend_prog
        (initCsqState [(0, .heapRef 1), (1, resVal)] hp jh1) =
        some (.ext (.delegatedSuspend "updateCellState"), endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance csqClsUpdateCont
          [("label", .i32 (lbl ||| 2147483648)), ("result", resVal), ("this$0", .heapRef 0)]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

/-! ### Group 6: `CellStateQueries` Core Methods, Query Factories, Mutations, Lambdas, Accessors, `<clinit>` (30 methods) -/

theorem csq_init_equiv (drvId : Nat) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc (.instance csqClsCellStateAdapter [])).2
    let jh1 := (jh0.alloc (.instance csqClsCellStateQueries [])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 20 CellStateQueries_init_prog
        (initCsqState [(0, .heapRef 1), (1, .ext (.driver drvId)), (2, .heapRef 0)] hp jh1) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance csqClsCellStateQueries
          [("cellStateAdapter", .heapRef 0), ("driver", .ext (.driver drvId))]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_getCellStates_equiv (drvId mId : Nat) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 25 CellStateQueries_getCellStates_prog
        (initCsqState [(0, .heapRef 0), (1, .ext (.mapper9 mId))] hp jh0) =
        some (.ext (.queryObj 1163699388 ["cellState"] "CellState.sq" "getCellStates"
          "SELECT cellState.id, cellState.name, cellState.description, cellState.formatExtension, cellState.serializedCellState, cellState.serializedCellStateFile, cellState.generation, cellState.wasAutosaved, cellState.patternCollectionId\nFROM cellState"),
          endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem csq_getCellStates_1_equiv (drvId : Nat) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 15 CellStateQueries_getCellStates_1_prog
        (initCsqState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.delegatedQuery "getCellStates"), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem csq_getCellStateById_equiv (drvId mId : Nat) (idVal : UInt64) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 25 CellStateQueries_getCellStateById_prog
        (initCsqState [(0, .heapRef 0), (1, .i64 idVal), (3, .ext (.mapper9 mId))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance csqClsGetByIdQuery [("this$0", .heapRef 0), ("id", .i64 idVal)]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_getCellStateById_1_equiv (drvId : Nat) (idVal : UInt64) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 15 CellStateQueries_getCellStateById_1_prog
        (initCsqState [(0, .heapRef 0), (1, .i64 idVal)] hp jh0) =
        some (.ext (.delegatedQuery "getCellStateById"), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem csq_getAutosavedCellStates_equiv (drvId mId : Nat) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 25 CellStateQueries_getAutosavedCellStates_prog
        (initCsqState [(0, .heapRef 0), (1, .ext (.mapper9 mId))] hp jh0) =
        some (.ext (.queryObj 3058666148 ["cellState"] "CellState.sq" "getAutosavedCellStates"
          "SELECT cellState.id, cellState.name, cellState.description, cellState.formatExtension, cellState.serializedCellState, cellState.serializedCellStateFile, cellState.generation, cellState.wasAutosaved, cellState.patternCollectionId\nFROM cellState\nWHERE wasAutosaved=1\nORDER BY id DESC"),
          endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem csq_getAutosavedCellStates_1_equiv (drvId : Nat) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 15 CellStateQueries_getAutosavedCellStates_1_prog
        (initCsqState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.delegatedQuery "getAutosavedCellStates"), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem csq_getCellStatesByPatternCollectionId_equiv
    (drvId mId : Nat) (pcIdVal : CsqVal) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 25 CellStateQueries_getCellStatesByPatternCollectionId_prog
        (initCsqState [(0, .heapRef 0), (1, pcIdVal), (2, .ext (.mapper9 mId))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance csqClsGetByPcIdQuery [("this$0", .heapRef 0), ("patternCollectionId", pcIdVal)]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_getCellStatesByPatternCollectionId_1_equiv
    (drvId : Nat) (pcIdVal : CsqVal) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 15 CellStateQueries_getCellStatesByPatternCollectionId_1_prog
        (initCsqState [(0, .heapRef 0), (1, pcIdVal)] hp jh0) =
        some (.ext (.delegatedQuery "getCellStatesByPatternCollectionId"), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem csq_getMostRecentAutosavedCellState_equiv (drvId mId : Nat) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 25 CellStateQueries_getMostRecentAutosavedCellState_prog
        (initCsqState [(0, .heapRef 0), (1, .ext (.mapper9 mId))] hp jh0) =
        some (.ext (.queryObj 1868230157 ["cellState"] "CellState.sq" "getMostRecentAutosavedCellState"
          "SELECT cellState.id, cellState.name, cellState.description, cellState.formatExtension, cellState.serializedCellState, cellState.serializedCellStateFile, cellState.generation, cellState.wasAutosaved, cellState.patternCollectionId\nFROM cellState\nWHERE wasAutosaved=1\nORDER BY id DESC\nLIMIT 1"),
          endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem csq_getMostRecentAutosavedCellState_1_equiv (drvId : Nat) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 15 CellStateQueries_getMostRecentAutosavedCellState_1_prog
        (initCsqState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.delegatedQuery "getMostRecentAutosavedCellState"), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem csq_lastInsertedRowId_equiv (drvId : Nat) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 15 CellStateQueries_lastInsertedRowId_prog
        (initCsqState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.executableQueryObj 3762141481 "CellState.sq" "lastInsertedRowId"
          "SELECT last_insert_rowid()"),
          endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem csq_insertCellState_equiv
    (drvId contId : Nat) (nameVal descVal extVal serVal serFileVal pcVal : CsqVal)
    (gen rows : UInt64) (hp : CsqHeap)
    (hnoSusp : hp.awaitReturnsSuspended = false) (hrows : hp.awaitRowsAffected = rows) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 160 CellStateQueries_insertCellState_prog
        (initCsqState
          [(0, .heapRef 0), (1, nameVal), (2, descVal), (3, extVal), (4, serVal),
           (5, serFileVal), (6, .i64 gen), (8, .i32 1),
           (9, pcVal), (10, .ext (.continuation contId))] hp jh0) =
        some (.boxedLong rows, endSt) ∧
      endSt.heap.ops = hp.ops ++
        [.execute (some 1190086616)
          "INSERT INTO cellState (\n    name,\n    description,\n    formatExtension,\n    serializedCellState,\n    serializedCellStateFile,\n    generation,\n    wasAutosaved,\n    patternCollectionId\n)\nVALUES (\n    ?,\n    ?,\n    ?,\n    ?,\n    ?,\n    ?,\n    ?,\n    ?\n)"
          8,
         .notifyQueries 1190086616] := by
  rcases hp with ⟨ops, binds, row, nextId, susp, rows'⟩
  dsimp only at hnoSusp hrows; subst hnoSusp hrows
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · change (ops ++ [_]) ++ [_] = _; simp only [List.append_assoc]; rfl

theorem csq_updateCellState_equiv
    (drvId contId : Nat) (nameVal descVal extVal serVal serFileVal pcVal : CsqVal)
    (gen idVal rows : UInt64) (hp : CsqHeap)
    (hnoSusp : hp.awaitReturnsSuspended = false) (hrows : hp.awaitRowsAffected = rows) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 170 CellStateQueries_updateCellState_prog
        (initCsqState
          [(0, .heapRef 0), (1, nameVal), (2, descVal), (3, extVal), (4, serVal),
           (5, serFileVal), (6, .i64 gen), (8, .i32 1),
           (9, pcVal), (10, .i64 idVal), (12, .ext (.continuation contId))] hp jh0) =
        some (.boxedLong rows, endSt) ∧
      endSt.heap.ops = hp.ops ++
        [.execute (some 33268680)
          "UPDATE cellState\nSET\n    name=?,\n    description=?,\n    formatExtension=?,\n    serializedCellState=?,\n    serializedCellStateFile=?,\n    generation=?,\n    wasAutosaved=?,\n    patternCollectionId=?\nWHERE id=?"
          9,
         .notifyQueries 33268680] := by
  rcases hp with ⟨ops, binds, row, nextId, susp, rows'⟩
  dsimp only at hnoSusp hrows; subst hnoSusp hrows
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · change (ops ++ [_]) ++ [_] = _; simp only [List.append_assoc]; rfl

theorem csq_deleteCellState_equiv
    (drvId contId : Nat) (idVal rows : UInt64) (hp : CsqHeap)
    (hnoSusp : hp.awaitReturnsSuspended = false) (hrows : hp.awaitRowsAffected = rows) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 100 CellStateQueries_deleteCellState_prog
        (initCsqState
          [(0, .heapRef 0), (1, .i64 idVal), (3, .ext (.continuation contId))] hp jh0) =
        some (.boxedLong rows, endSt) ∧
      endSt.heap.ops = hp.ops ++
        [.execute (some 3904943398) "DELETE FROM cellState\nWHERE id=?" 1,
         .notifyQueries 3904943398] := by
  rcases hp with ⟨ops, binds, row, nextId, susp, rows'⟩
  dsimp only at hnoSusp hrows; subst hnoSusp hrows
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · change (ops ++ [_]) ++ [_] = _; simp only [List.append_assoc]; rfl

/-! #### Cursor-Mapping Lambdas (6 methods) -/

theorem csq_getCellStates_lambda_0_equiv
    (mId cId : Nat) (idVal gen : UInt64) (nm ds ex sr sf : String)
    (auto : Bool) (pcOpt : Option UInt64) (hp : CsqHeap)
    (hrow : hp.cursorRow = ⟨idVal, some nm, some ds, some ex, some sr, some sf, gen, auto, pcOpt⟩) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateAdapter
        [("idAdapter", .ext (.columnAdapter .cellStateId)),
         ("patternCollectionIdAdapter", .ext (.columnAdapter .patternCollectionId))])).2
    let jh1 := (jh0.alloc
      (.instance csqClsCellStateQueries [("cellStateAdapter", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 110 CellStateQueries_getCellStates_lambda_0_prog
        (initCsqState [(0, .ext (.mapper9 mId)), (1, .heapRef 1), (2, .ext (.cursor cId))] hp jh1) =
        some (.ext (.mappedRow idVal (some nm) (some ds) (some ex) (some sr) (some sf)
          gen auto pcOpt), endSt) := by
  rcases hp with ⟨ops, binds, r', nextId, susp, rows'⟩
  dsimp only at hrow; subst hrow
  cases pcOpt <;> (
    dsimp only
    jvm_to_fast
    dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem csq_getCellStateById_lambda_0_equiv
    (mId cId : Nat) (idVal gen : UInt64) (nm ds ex sr sf : String)
    (auto : Bool) (pcOpt : Option UInt64) (hp : CsqHeap)
    (hrow : hp.cursorRow = ⟨idVal, some nm, some ds, some ex, some sr, some sf, gen, auto, pcOpt⟩) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateAdapter
        [("idAdapter", .ext (.columnAdapter .cellStateId)),
         ("patternCollectionIdAdapter", .ext (.columnAdapter .patternCollectionId))])).2
    let jh1 := (jh0.alloc
      (.instance csqClsCellStateQueries [("cellStateAdapter", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 110 CellStateQueries_getCellStateById_s7NAHtg_lambda_0_prog
        (initCsqState [(0, .ext (.mapper9 mId)), (1, .heapRef 1), (2, .ext (.cursor cId))] hp jh1) =
        some (.ext (.mappedRow idVal (some nm) (some ds) (some ex) (some sr) (some sf)
          gen auto pcOpt), endSt) := by
  have hprog :
      CellStateQueries_getCellStateById_s7NAHtg_lambda_0_prog =
        CellStateQueries_getCellStates_lambda_0_prog := rfl
  rw [hprog]
  exact csq_getCellStates_lambda_0_equiv mId cId idVal gen nm ds ex sr sf auto pcOpt hp hrow

theorem csq_getAutosavedCellStates_lambda_0_equiv
    (mId cId : Nat) (idVal gen : UInt64) (nm ds ex sr sf : String)
    (auto : Bool) (pcOpt : Option UInt64) (hp : CsqHeap)
    (hrow : hp.cursorRow = ⟨idVal, some nm, some ds, some ex, some sr, some sf, gen, auto, pcOpt⟩) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateAdapter
        [("idAdapter", .ext (.columnAdapter .cellStateId)),
         ("patternCollectionIdAdapter", .ext (.columnAdapter .patternCollectionId))])).2
    let jh1 := (jh0.alloc
      (.instance csqClsCellStateQueries [("cellStateAdapter", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 110 CellStateQueries_getAutosavedCellStates_lambda_0_prog
        (initCsqState [(0, .ext (.mapper9 mId)), (1, .heapRef 1), (2, .ext (.cursor cId))] hp jh1) =
        some (.ext (.mappedRow idVal (some nm) (some ds) (some ex) (some sr) (some sf)
          gen auto pcOpt), endSt) := by
  have hprog :
      CellStateQueries_getAutosavedCellStates_lambda_0_prog =
        CellStateQueries_getCellStates_lambda_0_prog := rfl
  rw [hprog]
  exact csq_getCellStates_lambda_0_equiv mId cId idVal gen nm ds ex sr sf auto pcOpt hp hrow

theorem csq_getCellStatesByPatternCollectionId_lambda_0_equiv
    (mId cId : Nat) (idVal gen : UInt64) (nm ds ex sr sf : String)
    (auto : Bool) (pcOpt : Option UInt64) (hp : CsqHeap)
    (hrow : hp.cursorRow = ⟨idVal, some nm, some ds, some ex, some sr, some sf, gen, auto, pcOpt⟩) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateAdapter
        [("idAdapter", .ext (.columnAdapter .cellStateId)),
         ("patternCollectionIdAdapter", .ext (.columnAdapter .patternCollectionId))])).2
    let jh1 := (jh0.alloc
      (.instance csqClsCellStateQueries [("cellStateAdapter", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 110 CellStateQueries_getCellStatesByPatternCollectionId_PiycyME_lambda_0_prog
        (initCsqState [(0, .ext (.mapper9 mId)), (1, .heapRef 1), (2, .ext (.cursor cId))] hp jh1) =
        some (.ext (.mappedRow idVal (some nm) (some ds) (some ex) (some sr) (some sf)
          gen auto pcOpt), endSt) := by
  have hprog :
      CellStateQueries_getCellStatesByPatternCollectionId_PiycyME_lambda_0_prog =
        CellStateQueries_getCellStates_lambda_0_prog := rfl
  rw [hprog]
  exact csq_getCellStates_lambda_0_equiv mId cId idVal gen nm ds ex sr sf auto pcOpt hp hrow

theorem csq_getMostRecentAutosavedCellState_lambda_0_equiv
    (mId cId : Nat) (idVal gen : UInt64) (nm ds ex sr sf : String)
    (auto : Bool) (pcOpt : Option UInt64) (hp : CsqHeap)
    (hrow : hp.cursorRow = ⟨idVal, some nm, some ds, some ex, some sr, some sf, gen, auto, pcOpt⟩) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateAdapter
        [("idAdapter", .ext (.columnAdapter .cellStateId)),
         ("patternCollectionIdAdapter", .ext (.columnAdapter .patternCollectionId))])).2
    let jh1 := (jh0.alloc
      (.instance csqClsCellStateQueries [("cellStateAdapter", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 110 CellStateQueries_getMostRecentAutosavedCellState_lambda_0_prog
        (initCsqState [(0, .ext (.mapper9 mId)), (1, .heapRef 1), (2, .ext (.cursor cId))] hp jh1) =
        some (.ext (.mappedRow idVal (some nm) (some ds) (some ex) (some sr) (some sf)
          gen auto pcOpt), endSt) := by
  have hprog :
      CellStateQueries_getMostRecentAutosavedCellState_lambda_0_prog =
        CellStateQueries_getCellStates_lambda_0_prog := rfl
  rw [hprog]
  exact csq_getCellStates_lambda_0_equiv mId cId idVal gen nm ds ex sr sf auto pcOpt hp hrow

theorem csq_lastInsertedRowId_lambda_0_equiv
    (cId : Nat) (rowId : UInt64) (hp : CsqHeap) (hrow : hp.cursorRow.id = rowId) :
    ∃ endSt,
      Jvm.runJvmRes csqHooks 15 CellStateQueries_lastInsertedRowId_lambda_0_prog
        (initCsqState [(0, .ext (.cursor cId))] hp {}) =
        some (.i64 rowId, endSt) := by
  rcases hp with ⟨ops, binds, ⟨id0, nm, ds, ex, sr, sf, gen, auto, pc⟩, nextId, susp, rows'⟩
  dsimp only at hrow; subst hrow
  jvm_to_fast
  dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step

/-! #### Mutation Statement-Binding & Notification Lambdas (6 methods) -/

theorem csq_insertCellState_lambda_0_equiv
    (sId : Nat) (nm ds ex sr sf : String) (gen pcId : UInt64) (auto : UInt32) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateAdapter
        [("idAdapter", .ext (.columnAdapter .cellStateId)),
         ("patternCollectionIdAdapter", .ext (.columnAdapter .patternCollectionId))])).2
    let jh1 := (jh0.alloc
      (.instance csqClsCellStateQueries [("cellStateAdapter", .heapRef 0)])).2
    let jh2 := (jh1.alloc (.instance csqClsPatternCollectionId [("value", .i64 pcId)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 110 CellStateQueries_insertCellState_VynPDCs_lambda_0_prog
        (initCsqState
          [(0, .str nm), (1, .str ds), (2, .str ex), (3, .str sr), (4, .str sf),
           (5, .i64 gen), (7, .i32 auto), (8, .heapRef 2), (9, .heapRef 1), (10, .ext (.stmt sId))]
          hp jh2) =
        some (.ext .unit, endSt) ∧
      endSt.heap.binds = hp.binds ++
        [.str 0 (some nm), .str 1 (some ds), .str 2 (some ex), .str 3 (some sr), .str 4 (some sf),
         .long 5 (some gen), .bool 6 (some (auto != 0)), .long 7 (some pcId)] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · change (((((((hp.binds ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_] = _
    simp only [List.append_assoc]; rfl

theorem csq_insertCellState_lambda_1_equiv (eId : Nat) (hp : CsqHeap) :
    ∃ endSt,
      Jvm.runJvmRes csqHooks 15 CellStateQueries_insertCellState_VynPDCs_lambda_1_prog
        (initCsqState [(0, .ext (.mapper1 eId))] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.ops = hp.ops ++ [.emitTable "cellState"] := by
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_updateCellState_lambda_0_equiv
    (sId : Nat) (nm ds ex sr sf : String) (gen pcId idVal : UInt64) (auto : UInt32) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateAdapter
        [("idAdapter", .ext (.columnAdapter .cellStateId)),
         ("patternCollectionIdAdapter", .ext (.columnAdapter .patternCollectionId))])).2
    let jh1 := (jh0.alloc
      (.instance csqClsCellStateQueries [("cellStateAdapter", .heapRef 0)])).2
    let jh2 := (jh1.alloc (.instance csqClsPatternCollectionId [("value", .i64 pcId)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 130 CellStateQueries_updateCellState_lpoGn_U_lambda_0_prog
        (initCsqState
          [(0, .str nm), (1, .str ds), (2, .str ex), (3, .str sr), (4, .str sf),
           (5, .i64 gen), (7, .i32 auto), (8, .heapRef 2), (9, .heapRef 1), (10, .i64 idVal),
           (12, .ext (.stmt sId))]
          hp jh2) =
        some (.ext .unit, endSt) ∧
      endSt.heap.binds = hp.binds ++
        [.str 0 (some nm), .str 1 (some ds), .str 2 (some ex), .str 3 (some sr), .str 4 (some sf),
         .long 5 (some gen), .bool 6 (some (auto != 0)), .long 7 (some pcId), .long 8 (some idVal)] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · change ((((((((hp.binds ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_] = _
    simp only [List.append_assoc]; rfl

theorem csq_updateCellState_lambda_1_equiv (eId : Nat) (hp : CsqHeap) :
    ∃ endSt,
      Jvm.runJvmRes csqHooks 15 CellStateQueries_updateCellState_lpoGn_U_lambda_1_prog
        (initCsqState [(0, .ext (.mapper1 eId))] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.ops = hp.ops ++ [.emitTable "cellState"] := by
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_deleteCellState_lambda_0_equiv (sId : Nat) (idVal : UInt64) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateAdapter
        [("idAdapter", .ext (.columnAdapter .cellStateId)),
         ("patternCollectionIdAdapter", .ext (.columnAdapter .patternCollectionId))])).2
    let jh1 := (jh0.alloc
      (.instance csqClsCellStateQueries [("cellStateAdapter", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 30 CellStateQueries_deleteCellState_s7NAHtg_lambda_0_prog
        (initCsqState [(0, .heapRef 1), (1, .i64 idVal), (3, .ext (.stmt sId))] hp jh1) =
        some (.ext .unit, endSt) ∧
      endSt.heap.binds = hp.binds ++ [.long 0 (some idVal)] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem csq_deleteCellState_lambda_1_equiv (eId : Nat) (hp : CsqHeap) :
    ∃ endSt,
      Jvm.runJvmRes csqHooks 15 CellStateQueries_deleteCellState_s7NAHtg_lambda_1_prog
        (initCsqState [(0, .ext (.mapper1 eId))] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.ops = hp.ops ++ [.emitTable "cellState"] := by
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

/-! #### Synthetic Accessors & `<clinit>` (3 methods) -/

theorem csq_access_getDriver_equiv (drvId : Nat) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("driver", .ext (.driver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 10 CellStateQueries_access_getDriver_prog
        (initCsqState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.driver drvId), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem csq_access_getCellStateAdapter_p_equiv (adapterVal : CsqVal) (hp : CsqHeap) :
    let jh0 := (({} : Jvm.JvmHeap CsqExt).alloc
      (.instance csqClsCellStateQueries [("cellStateAdapter", adapterVal)])).2
    ∃ endSt,
      Jvm.runJvmRes csqHooks 10 CellStateQueries_access_getCellStateAdapter_p_prog
        (initCsqState [(0, .heapRef 0)] hp jh0) =
        some (adapterVal, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem csq_clinit_equiv (hp : CsqHeap) (jh : Jvm.JvmHeap CsqExt) :
    ∃ endSt,
      Jvm.runJvmRes csqHooks 10 CellStateQueries_clinit_prog
        (initCsqState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? csqClsCellStateQueries "$stable" = some (.i32 8) := by
  jvm_to_fast
  · dsimp only [initCsqState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · simp [Jvm.JvmHeap.getStatic?, Jvm.JvmHeap.setStatic, csqClsCellStateQueries]

end Database.KotlinJvmVerification

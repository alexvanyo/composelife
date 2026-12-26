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
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode

/-!
# JVM Bytecode Equivalence for `CellStateParserKt`, `CellStateParser`, and `FlexibleCellStateSerializer`

Proves full JVM operational-semantics equivalence for all 24 lifted methods across 6 classes:
1. `CellStateParserKt` (1 method):
   - `parseCellState(CellStateParser, CharSequence?, Continuation)` — null/empty guard returning
     `DeserializationResult.Unsuccessful(warnings = emptyList(), errors = listOf(EmptyInput))` and
     non-empty delegation via `text.lineSequence()` to
     `flexibleCellStateSerializer.deserializeToCellState(CellStateFormat.Unknown, lines, cont)`.
2. `CellStateParser` (4 methods):
   - `<init>`, `getFlexibleCellStateSerializer$ComposeLife_algorithm`, `parseCellState(DragData, Continuation)`, `<clinit>`.
3. `FlexibleCellStateSerializer` (4 methods):
   - `<init>`, `deserializeToCellState`, `serializeToString`, `<clinit>`.
4. `FlexibleCellStateSerializer$deserializeToCellState$2` (5 methods):
   - `<init>`, `invokeSuspend`, `create`, `invoke`, `invoke(Object, Object)`.
5. `FlexibleCellStateSerializer$deserializeToCellState$2$1` (5 methods):
   - `<init>`, `invokeSuspend`, `create`, `invoke`, `invoke(Object, Object)`.
6. `FlexibleCellStateSerializer$deserializeToCellState$2$1$1$1` (5 methods):
   - `<init>`, `invokeSuspend`, `create`, `invoke`, `invoke(Object, Object)`.
-/

/-! ### Domain Model and JVM Hooks -/

/-- Mathematical model of `CellStateFormat`. -/
private inductive CspFormat where
  | plaintext
  | life105
  | rle
  | life106
  | macrocell
  | life
  | unknown
  deriving DecidableEq, Repr, Inhabited

/-- Mathematical model of the 5 `FixedFormatCellStateSerializer` singletons. -/
private inductive CspFixedSerializer where
  | plaintext
  | life105
  | rle
  | life106
  | macrocell
  deriving DecidableEq, Repr, Inhabited

/-- Mathematical model of `DeserializationResult` (opaque successful/unsuccessful tags). -/
private inductive CspDeserResult where
  | successful (id : Nat)
  | unsuccessful (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Mathematical model of a `Deferred<DeserializationResult>` created in `deserializeToCellState$2$1`. -/
private inductive CspDeferred where
  | completed (res : CspDeserResult)
  | asyncTask (ser : CspFixedSerializer) (lines : List String)
  deriving DecidableEq, Repr, Inhabited

/-- Specification: targeted serializer chosen for a `CellStateFormat`. -/
private def cspTargetedSerializer : CspFormat → Option CspFixedSerializer
  | .plaintext => some .plaintext
  | .life105 => some .life105
  | .rle => some .rle
  | .life106 => some .life106
  | .macrocell => some .macrocell
  | .life | .unknown => none

/-- Specification: the 4 fallback serializers tried in parallel by `FlexibleCellStateSerializer`. -/
private def cspFallbackSerializers : List CspFixedSerializer :=
  [.plaintext, .life105, .life106, .rle]

/-- Specification: `Deferred` list constructed by `FlexibleCellStateSerializer$deserializeToCellState$2$1`. -/
private def cspBuildFallbackDeferreds
    (targetedSer : Option CspFixedSerializer) (targetedRes : Option CspDeserResult)
    (lines : List String) : List CspDeferred :=
  cspFallbackSerializers.map fun s =>
    match targetedSer, targetedRes with
    | some ts, some tr => if s == ts then .completed tr else .asyncTask s lines
    | _, _ => .asyncTask s lines

/-- Domain extension values for `CellStateParserKt`, `CellStateParser`, and `FlexibleCellStateSerializer`. -/
private inductive CspExt where
  | cellStateParser (serId : Nat)
  | flexibleSerializer (id : Nat)
  | dispatchers (id : Nat)
  | coroutineContext (id : Nat)
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | coroutineSuspended
  | unitObj
  | format (f : CspFormat)
  | fixedSerializer (s : CspFixedSerializer)
  | deserResult (r : CspDeserResult)
  | cellState (id : Nat)
  | lineSeq (lines : List String)
  | paramStr (msg : String)
  | paramList (items : List String)
  | dragDataText (text : String)
  | dragDataOther
  | deferred (d : CspDeferred)
  | deserResultList (results : List CspDeserResult)
  | charSeq (content : String)
  deriving Inhabited

private abbrev CspVal := Jvm.JvmVal CspExt

/-- Recorded delegation call to `FlexibleCellStateSerializer.deserializeToCellState`. -/
private structure CspFlexCall where
  serId : Nat
  format : CspFormat
  lines : List String
  contId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Recorded call to `BuildersKt.withContext`. -/
private structure CspWithContextCall where
  ctxId : Nat
  format : CspFormat
  lines : List String
  contId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Recorded call to `CoroutineScopeKt.coroutineScope` from `deserializeToCellState$2`. -/
private structure CspScopeCall where
  serializers : List CspFixedSerializer
  targetedSer : Option CspFixedSerializer
  targetedRes : Option CspDeserResult
  lines : List String
  deriving DecidableEq, Repr, Inhabited

/-- Recorded call to `CellStateParserKt.parseCellState` from `CellStateParser.parseCellState(DragData)`. -/
private structure CspParserKtCall where
  text : String
  contId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Auxiliary oracle/trace heap for `CellStateParserKt`, `CellStateParser`, and `FlexibleCellStateSerializer`. -/
private structure CspHeap where
  splitLinesFn : String → List String := fun s => [s]
  charSeqLenFn : String → UInt32 := fun s => UInt32.ofNat s.length
  emptyInputMsg : String := "Input was empty, could not parse"
  flexDeserializeFn : Nat → CspFormat → List String → Nat → Option CspDeserResult :=
    fun _ _ _ _ => some (.successful 0)
  parserKtResultFn : String → Nat → Option CspDeserResult := fun _ _ => some (.successful 0)
  defaultCtxFn : Nat → Nat := id
  withContextResultFn : Nat → CspFormat → List String → Nat → Option CspDeserResult :=
    fun _ _ _ _ => some (.successful 0)
  fixedDeserializeFn : CspFixedSerializer → List String → CspDeserResult :=
    fun _ _ => .unsuccessful 0
  fixedSerializeFn : CspFixedSerializer → Nat → List String := fun _ _ => []
  coroutineScopeResultFn : List CspFixedSerializer → Option CspFixedSerializer →
      Option CspDeserResult → List String → Option CspDeserResult :=
    fun _ _ _ _ => some (.successful 0)
  awaitAllResultFn : List CspDeferred → Option (List CspDeserResult) := fun _ => some []
  reduceToSuccessfulFn : List CspDeserResult → CspDeserResult := fun _ => .unsuccessful 0
  invoke2ResultFn : Nat → Nat → Option CspDeserResult := fun _ _ => some (.successful 0)
  invoke21ResultFn : Nat → Nat → Option CspDeserResult := fun _ _ => some (.successful 0)
  invoke2111ResultFn : Nat → Nat → Option CspDeserResult := fun _ _ => some (.successful 0)
  flexCalls : List CspFlexCall := []
  withContextCalls : List CspWithContextCall := []
  scopeCalls : List CspScopeCall := []
  parserKtCalls : List CspParserKtCall := []
  awaitedDeferreds : List (List CspDeferred) := []
  deriving Inhabited

private abbrev CspState := Jvm.JvmState CspExt CspHeap

private def cspInitState (slots : List (Nat × CspVal)) (hp : CspHeap := {})
    (jh : Jvm.JvmHeap CspExt := {}) : CspState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def cspSingleObjHeap (cls : String) (fields : List (String × CspVal) := []) :
    Jvm.JvmHeap CspExt :=
  { objects := #[.instance cls fields] }

private def cspBeqExt : CspExt → CspExt → Bool
  | .format a, .format b => a == b
  | .fixedSerializer a, .fixedSerializer b => a == b
  | .deserResult a, .deserResult b => a == b
  | .paramStr a, .paramStr b => a == b
  | .paramList a, .paramList b => a == b
  | .lineSeq a, .lineSeq b => a == b
  | .coroutineSuspended, .coroutineSuspended => true
  | .unitObj, .unitObj => true
  | _, _ => false

private def cspBeqRefExt : CspExt → CspExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ | _, .coroutineSuspended => some false
  | .unitObj, .unitObj => some true
  | .unitObj, _ | _, .unitObj => some false
  | _, _ => none

private def cspExtDisjointFromHeap : CspExt → Bool
  | .coroutineSuspended | .unitObj => true
  | _ => false

private def cspIsSubtypeOf (sub sup : String) : Bool :=
  sub == sup || sup == "java/lang/Object" ||
  match sub, sup with
  | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful",
      "com/alexvanyo/composelife/model/DeserializationResult"
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful",
      "com/alexvanyo/composelife/model/DeserializationResult"
  | "com/alexvanyo/composelife/model/CellStateFormat$Unknown",
      "com/alexvanyo/composelife/model/CellStateFormat"
  | "com/alexvanyo/composelife/model/CellStateFormat$Life",
      "com/alexvanyo/composelife/model/CellStateFormat"
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Plaintext",
      "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat"
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Plaintext",
      "com/alexvanyo/composelife/model/CellStateFormat"
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Life105",
      "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat"
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Life105",
      "com/alexvanyo/composelife/model/CellStateFormat"
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$RunLengthEncoding",
      "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat"
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$RunLengthEncoding",
      "com/alexvanyo/composelife/model/CellStateFormat"
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Life106",
      "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat"
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Life106",
      "com/alexvanyo/composelife/model/CellStateFormat"
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Macrocell",
      "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat"
  | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Macrocell",
      "com/alexvanyo/composelife/model/CellStateFormat"
  | "com/alexvanyo/composelife/model/PlaintextCellStateSerializer",
      "com/alexvanyo/composelife/model/FixedFormatCellStateSerializer"
  | "com/alexvanyo/composelife/model/Life105CellStateSerializer",
      "com/alexvanyo/composelife/model/FixedFormatCellStateSerializer"
  | "com/alexvanyo/composelife/model/Life106CellStateSerializer",
      "com/alexvanyo/composelife/model/FixedFormatCellStateSerializer"
  | "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer",
      "com/alexvanyo/composelife/model/FixedFormatCellStateSerializer"
  | "com/alexvanyo/composelife/model/MacrocellCellStateSerializer",
      "com/alexvanyo/composelife/model/FixedFormatCellStateSerializer"
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1$1$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1$1$1",
      "kotlin/coroutines/Continuation"
  | "java/util/ArrayList", "java/util/List"
  | "java/util/ArrayList", "java/util/Collection"
  | "java/util/ArrayList", "java/lang/Iterable"
  | "java/util/List", "java/util/Collection"
  | "java/util/List", "java/lang/Iterable"
  | "java/lang/String", "java/lang/CharSequence"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable"
  | "kotlinx/coroutines/CompletableDeferred", "kotlinx/coroutines/Deferred"
  | "androidx/compose/ui/draganddrop/DragData$Text", "androidx/compose/ui/draganddrop/DragData" => true
  | _, _ => false

private def cspCheckInstanceOfExt (e : CspExt) (cls : String) : Bool :=
  match e, cls with
  | _, "java/lang/Object" => true
  | .cellStateParser _, "com/alexvanyo/composelife/model/CellStateParser" => true
  | .flexibleSerializer _, "com/alexvanyo/composelife/model/FlexibleCellStateSerializer" => true
  | .dispatchers _, "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" => true
  | .coroutineContext _, "kotlin/coroutines/CoroutineContext" => true
  | .coroutineScope _, "kotlinx/coroutines/CoroutineScope" => true
  | .continuation _, "kotlin/coroutines/Continuation" => true
  | .unitObj, "kotlin/Unit" => true
  | .format _, "com/alexvanyo/composelife/model/CellStateFormat" => true
  | .format .plaintext, "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat"
  | .format .life105, "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat"
  | .format .rle, "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat"
  | .format .life106, "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat"
  | .format .macrocell, "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat" => true
  | .fixedSerializer _, "com/alexvanyo/composelife/model/FixedFormatCellStateSerializer" => true
  | .deserResult (.successful _), "com/alexvanyo/composelife/model/DeserializationResult$Successful" => true
  | .deserResult (.unsuccessful _), "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful" => true
  | .deserResult _, "com/alexvanyo/composelife/model/DeserializationResult" => true
  | .cellState _, "com/alexvanyo/composelife/model/CellState" => true
  | .lineSeq _, "kotlin/sequences/Sequence" => true
  | .paramStr _, "com/alexvanyo/composelife/parameterizedstring/ParameterizedString" => true
  | .paramList _, "java/util/List" => true
  | .paramList _, "java/util/Collection" => true
  | .paramList _, "java/lang/Iterable" => true
  | .dragDataText _, "androidx/compose/ui/draganddrop/DragData$Text" => true
  | .dragDataText _, "androidx/compose/ui/draganddrop/DragData" => true
  | .dragDataOther, "androidx/compose/ui/draganddrop/DragData" => true
  | .deferred _, "kotlinx/coroutines/Deferred" => true
  | .deferred (.completed _), "kotlinx/coroutines/CompletableDeferred" => true
  | .deserResultList _, "java/lang/Iterable" => true
  | .deserResultList _, "java/util/List" => true
  | .charSeq _, "java/lang/CharSequence" => true
  | _, _ => false

private def cspCheckInstanceOf (cls : String) (v : CspVal) : Bool :=
  match v with
  | .ext e => cspCheckInstanceOfExt e cls
  | .str _ => cspIsSubtypeOf "java/lang/String" cls
  | _ => false

private def cspCheckCast (cls : String) (v : CspVal) : Option CspVal :=
  match v with
  | .null => some .null
  | .ext e => if cspCheckInstanceOfExt e cls then some (.ext e) else none
  | .str _ => if cspIsSubtypeOf "java/lang/String" cls then some v else none
  | _ => none

private def cspOptResultToVal : Option CspDeserResult → CspVal
  | some r => .ext (.deserResult r)
  | none => .ext .coroutineSuspended

private def cspExtractFixedSerializers? (jh : Jvm.JvmHeap CspExt) (listRef : CspVal) :
    Option (List CspFixedSerializer) :=
  match listRef with
  | .heapRef addr =>
    match Jvm.extractListArray? jh addr with
    | some elems =>
      elems.toList.mapM fun
        | .ext (.fixedSerializer s) => some s
        | _ => none
    | none => none
  | _ => none

private def cspExtractDeferreds? (jh : Jvm.JvmHeap CspExt) (listRef : CspVal) :
    Option (List CspDeferred) :=
  match listRef with
  | .heapRef addr =>
    match Jvm.extractListArray? jh addr with
    | some elems =>
      elems.toList.mapM fun
        | .ext (.deferred d) => some d
        | _ => none
    | none => none
  | _ => none

private def cspFormatOfVal? : CspVal → Option CspFormat
  | .ext (.format f) => some f
  | _ => none

private def cspLinesOfVal? : CspVal → Option (List String)
  | .ext (.lineSeq ls) => some ls
  | _ => none

private def cspOptFixedSerializerOfVal? : CspVal → Option (Option CspFixedSerializer)
  | .null => some none
  | .ext (.fixedSerializer s) => some (some s)
  | _ => none

private def cspOptDeserResultOfVal? : CspVal → Option (Option CspDeserResult)
  | .null => some none
  | .ext (.deserResult r) => some (some r)
  | _ => none

private def cspHooks : Jvm.JvmHooks CspExt CspHeap where
  isSubtypeOf := cspIsSubtypeOf
  beqExt := cspBeqExt
  beqRefExt := cspBeqRefExt
  extDisjointFromHeap := cspExtDisjointFromHeap
  checkInstanceOf := cspCheckInstanceOf
  checkCast := cspCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Plaintext", "INSTANCE" =>
      some (.ext (.format .plaintext))
    | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Life105", "INSTANCE" =>
      some (.ext (.format .life105))
    | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$RunLengthEncoding", "INSTANCE" =>
      some (.ext (.format .rle))
    | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Life106", "INSTANCE" =>
      some (.ext (.format .life106))
    | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Macrocell", "INSTANCE" =>
      some (.ext (.format .macrocell))
    | "com/alexvanyo/composelife/model/CellStateFormat$Life", "INSTANCE" =>
      some (.ext (.format .life))
    | "com/alexvanyo/composelife/model/CellStateFormat$Unknown", "INSTANCE" =>
      some (.ext (.format .unknown))
    | "com/alexvanyo/composelife/model/PlaintextCellStateSerializer", "INSTANCE" =>
      some (.ext (.fixedSerializer .plaintext))
    | "com/alexvanyo/composelife/model/Life105CellStateSerializer", "INSTANCE" =>
      some (.ext (.fixedSerializer .life105))
    | "com/alexvanyo/composelife/model/Life106CellStateSerializer", "INSTANCE" =>
      some (.ext (.fixedSerializer .life106))
    | "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer", "INSTANCE" =>
      some (.ext (.fixedSerializer .rle))
    | "com/alexvanyo/composelife/model/MacrocellCellStateSerializer", "INSTANCE" =>
      some (.ext (.fixedSerializer .macrocell))
    | "kotlin/Unit", "INSTANCE" =>
      some (.ext .unitObj)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    if cls == "java/util/ArrayList" then
      .inl (some { st with pc := st.pc + 1, stack := .allocRef "java/util/ArrayList" :: st.stack })
    else
      let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  stepInvokeStatic st cls method desc :=
    match cls with
    | "kotlin/collections/CollectionsKt" =>
      match method, desc, st.stack with
      | "emptyList", "()Ljava/util/List;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.paramList []) :: rest })
      | "listOf", "(Ljava/lang/Object;)Ljava/util/List;", .ext (.paramStr msg) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.paramList [msg]) :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/SerializationMessages_jbNonAndroidMainKt" =>
      match method, desc, st.stack with
      | "getEmptyInput", "()Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr st.heap.emptyInputMsg) :: rest })
      | _, _, _ => .inr none
    | "kotlin/text/StringsKt" =>
      match method, desc, st.stack with
      | "lineSequence", "(Ljava/lang/CharSequence;)Lkotlin/sequences/Sequence;", .str s :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lineSeq (st.heap.splitLinesFn s)) :: rest })
      | "lineSequence", "(Ljava/lang/CharSequence;)Lkotlin/sequences/Sequence;", .ext (.charSeq s) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lineSeq (st.heap.splitLinesFn s)) :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/CellStateParserKt" =>
      match method, desc, st.stack with
      | "parseCellState",
          "(Lcom/alexvanyo/composelife/model/CellStateParser;Ljava/lang/CharSequence;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          .ext (.continuation contId) :: .str text :: .heapRef _ :: rest =>
        let rv := cspOptResultToVal (st.heap.parserKtResultFn text contId)
        let hp' := { st.heap with parserKtCalls := st.heap.parserKtCalls ++ [{ text, contId }] }
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/DeserializationResultKt" =>
      match method, desc, st.stack with
      | "reduceToSuccessful", "(Ljava/lang/Iterable;)Lcom/alexvanyo/composelife/model/DeserializationResult;",
          .ext (.deserResultList results) :: rest =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext (.deserResult (st.heap.reduceToSuccessfulFn results)) :: rest })
      | _, _, _ => .inr none
    | "kotlin/coroutines/intrinsics/IntrinsicsKt" =>
      match method, desc, st.stack with
      | "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
      | _, _, _ => .inr none
    | "kotlin/ResultKt" =>
      match method, desc, st.stack with
      | "throwOnFailure", "(Ljava/lang/Object;)V", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "kotlin/coroutines/jvm/internal/SpillingKt" =>
      match method, desc, st.stack with
      | "nullOutSpilledVariable", "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/BuildersKt" =>
      match method, desc, st.stack with
      | "withContext",
          "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          .ext (.continuation contId) :: .heapRef blockAddr :: .ext (.coroutineContext ctxId) :: rest =>
        match st.jvmHeap.readField? (.heapRef blockAddr) "$format" >>= cspFormatOfVal?,
              st.jvmHeap.readField? (.heapRef blockAddr) "$lines" >>= cspLinesOfVal? with
        | some fmt, some ls =>
          let rv := cspOptResultToVal (st.heap.withContextResultFn ctxId fmt ls contId)
          let hp' := { st.heap with
            withContextCalls := st.heap.withContextCalls ++ [{ ctxId, format := fmt, lines := ls, contId }] }
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := hp' })
        | _, _ => .inr none
      | "async$default",
          "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/CoroutineContext;Lkotlinx/coroutines/CoroutineStart;Lkotlin/jvm/functions/Function2;ILjava/lang/Object;)Lkotlinx/coroutines/Deferred;",
          .null :: .i32 3 :: .heapRef blockAddr :: .null :: .null :: .ext (.coroutineScope _) :: rest =>
        match st.jvmHeap.readField? (.heapRef blockAddr) "$it",
              st.jvmHeap.readField? (.heapRef blockAddr) "$lines" >>= cspLinesOfVal? with
        | some (.ext (.fixedSerializer ser)), some ls =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.deferred (.asyncTask ser ls)) :: rest })
        | _, _ => .inr none
      | _, _, _ => .inr none
    | "kotlinx/coroutines/CoroutineScopeKt" =>
      match method, desc, st.stack with
      | "coroutineScope",
          "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          .heapRef _ :: .heapRef blockAddr :: rest =>
        match st.jvmHeap.readField? (.heapRef blockAddr) "$allSerializers" >>= cspExtractFixedSerializers? st.jvmHeap,
              st.jvmHeap.readField? (.heapRef blockAddr) "$targetedSerializer" >>= cspOptFixedSerializerOfVal?,
              st.jvmHeap.readField? (.heapRef blockAddr) "$targetedResult" >>= cspOptDeserResultOfVal?,
              st.jvmHeap.readField? (.heapRef blockAddr) "$lines" >>= cspLinesOfVal? with
        | some sers, some tSer, some tRes, some ls =>
          let rv := cspOptResultToVal (st.heap.coroutineScopeResultFn sers tSer tRes ls)
          let hp' := { st.heap with
            scopeCalls := st.heap.scopeCalls ++
              [{ serializers := sers, targetedSer := tSer, targetedRes := tRes, lines := ls }] }
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := hp' })
        | _, _, _, _ => .inr none
      | _, _, _ => .inr none
    | "kotlinx/coroutines/CompletableDeferredKt" =>
      match method, desc, st.stack with
      | "CompletableDeferred", "(Ljava/lang/Object;)Lkotlinx/coroutines/CompletableDeferred;",
          .ext (.deserResult res) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.deferred (.completed res)) :: rest })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/AwaitKt" =>
      match method, desc, st.stack with
      | "awaitAll", "(Ljava/util/Collection;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          .heapRef _ :: colVal :: rest =>
        match cspExtractDeferreds? st.jvmHeap colVal with
        | some defs =>
          let rv : CspVal := match st.heap.awaitAllResultFn defs with
            | some rs => .ext (.deserResultList rs)
            | none => .ext .coroutineSuspended
          let hp' := { st.heap with awaitedDeferreds := st.heap.awaitedDeferreds ++ [defs] }
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := hp' })
        | none => .inr none
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls with
    | "com/alexvanyo/composelife/model/CellStateParser" =>
      match method, desc, st.stack with
      | "getFlexibleCellStateSerializer$ComposeLife_algorithm",
          "()Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;",
          .ext (.cellStateParser serId) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.flexibleSerializer serId) :: rest })
      | "getFlexibleCellStateSerializer$ComposeLife_algorithm",
          "()Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;",
          .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "flexibleCellStateSerializer" with
        | some serVal => .inl (some { st with pc := st.pc + 1, stack := serVal :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer" =>
      match method, desc, st.stack with
      | "deserializeToCellState",
          "(Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/sequences/Sequence;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          .ext (.continuation contId) :: .ext (.lineSeq ls) :: .ext (.format fmt) :: .ext (.flexibleSerializer serId) :: rest =>
        let rv := cspOptResultToVal (st.heap.flexDeserializeFn serId fmt ls contId)
        let hp' := { st.heap with
          flexCalls := st.heap.flexCalls ++ [{ serId, format := fmt, lines := ls, contId }] }
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2" =>
      match method, desc, st.stack with
      | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          .ext (.continuation contId) :: .ext (.coroutineScope scopeId) :: .heapRef addr :: rest =>
        let (newAddr, jh') := st.jvmHeap.allocFast
          (.instance "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2"
            [("createdFrom", .heapRef addr), ("scope", .ext (.coroutineScope scopeId)),
             ("cont", .ext (.continuation contId))])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
      | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;",
          .ext .unitObj :: .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "scope",
              st.jvmHeap.readField? (.heapRef addr) "cont" with
        | some (.ext (.coroutineScope sid)), some (.ext (.continuation cid)) =>
          let rv := cspOptResultToVal (st.heap.invoke2ResultFn sid cid)
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
        | _, _ => .inr none
      | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          .ext (.continuation contId) :: .ext (.coroutineScope scopeId) :: .heapRef _ :: rest =>
        let rv := cspOptResultToVal (st.heap.invoke2ResultFn scopeId contId)
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1" =>
      match method, desc, st.stack with
      | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          .ext (.continuation contId) :: .ext (.coroutineScope scopeId) :: .heapRef addr :: rest =>
        let (newAddr, jh') := st.jvmHeap.allocFast
          (.instance "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1"
            [("createdFrom", .heapRef addr), ("scope", .ext (.coroutineScope scopeId)),
             ("cont", .ext (.continuation contId))])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
      | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;",
          .ext .unitObj :: .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "scope",
              st.jvmHeap.readField? (.heapRef addr) "cont" with
        | some (.ext (.coroutineScope sid)), some (.ext (.continuation cid)) =>
          let rv := cspOptResultToVal (st.heap.invoke21ResultFn sid cid)
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
        | _, _ => .inr none
      | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          .ext (.continuation contId) :: .ext (.coroutineScope scopeId) :: .heapRef _ :: rest =>
        let rv := cspOptResultToVal (st.heap.invoke21ResultFn scopeId contId)
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1$1$1" =>
      match method, desc, st.stack with
      | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          .ext (.continuation contId) :: .ext (.coroutineScope scopeId) :: .heapRef addr :: rest =>
        let (newAddr, jh') := st.jvmHeap.allocFast
          (.instance "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1$1$1"
            [("createdFrom", .heapRef addr), ("scope", .ext (.coroutineScope scopeId)),
             ("cont", .ext (.continuation contId))])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
      | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;",
          .ext .unitObj :: .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "scope",
              st.jvmHeap.readField? (.heapRef addr) "cont" with
        | some (.ext (.coroutineScope sid)), some (.ext (.continuation cid)) =>
          let rv := cspOptResultToVal (st.heap.invoke2111ResultFn sid cid)
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
        | _, _ => .inr none
      | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          .ext (.continuation contId) :: .ext (.coroutineScope scopeId) :: .heapRef _ :: rest =>
        let rv := cspOptResultToVal (st.heap.invoke2111ResultFn scopeId contId)
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls with
    | "java/lang/CharSequence" =>
      match method, desc, st.stack with
      | "length", "()I", .str s :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat s.length) :: rest })
      | "length", "()I", .ext (.charSeq s) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.charSeqLenFn s) :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/ui/draganddrop/DragData$Text" =>
      match method, desc, st.stack with
      | "readText", "()Ljava/lang/String;", .ext (.dragDataText text) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str text :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" =>
      match method, desc, st.stack with
      | "getDefault", "()Lkotlin/coroutines/CoroutineContext;", .ext (.dispatchers id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineContext (st.heap.defaultCtxFn id)) :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/FixedFormatCellStateSerializer" =>
      match method, desc, st.stack with
      | "deserializeToCellState", "(Lkotlin/sequences/Sequence;)Lcom/alexvanyo/composelife/model/DeserializationResult;",
          .ext (.lineSeq ls) :: .ext (.fixedSerializer ser) :: rest =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext (.deserResult (st.heap.fixedDeserializeFn ser ls)) :: rest })
      | "serializeToString", "(Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/sequences/Sequence;",
          .ext (.cellState csId) :: .ext (.fixedSerializer ser) :: rest =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext (.lineSeq (st.heap.fixedSerializeFn ser csId)) :: rest })
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match cls with
    | "java/lang/Object" =>
      match method, desc, st.stack with
      | "<init>", "()V", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "java/lang/IllegalStateException" =>
      match method, desc, st.stack with
      | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
        .inl (some { st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.writeField addr "message" (.str msg) })
      | _, _, _ => .inr none
    | "kotlin/KotlinNothingValueException" =>
      match method, desc, st.stack with
      | "<init>", "()V", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
      match method, desc, st.stack with
      | "<init>", "(ILkotlin/coroutines/Continuation;)V", contVal :: .i32 arity :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.writeField addr "arity" (.i32 arity)
        let jh2 := jh1.writeField addr "completion" contVal
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh2 })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful" =>
      match method, desc, st.stack with
      | "<init>", "(Ljava/util/List;Ljava/util/List;)V", errorsVal :: warningsVal :: .heapRef addr :: rest =>
        if warningsVal.isNull || errorsVal.isNull then .inr none
        else
          let jh1 := st.jvmHeap.writeField addr "warnings" warningsVal
          let jh2 := jh1.writeField addr "errors" errorsVal
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh2 })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2" =>
      match method, desc, st.stack with
      | "<init>",
          "(Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/sequences/Sequence;Lkotlin/coroutines/Continuation;)V",
          contVal :: linesVal :: fmtVal :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.writeField addr "$format" fmtVal
        let jh2 := jh1.writeField addr "$lines" linesVal
        let jh3 := jh2.writeField addr "completion" contVal
        let jh4 := jh3.writeField addr "label" (.i32 0)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh4 })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1" =>
      match method, desc, st.stack with
      | "<init>",
          "(Ljava/util/List;Lcom/alexvanyo/composelife/model/FixedFormatCellStateSerializer;Lcom/alexvanyo/composelife/model/DeserializationResult;Lkotlin/sequences/Sequence;Lkotlin/coroutines/Continuation;)V",
          contVal :: linesVal :: tResVal :: tSerVal :: allSersVal :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.writeField addr "$allSerializers" allSersVal
        let jh2 := jh1.writeField addr "$targetedSerializer" tSerVal
        let jh3 := jh2.writeField addr "$targetedResult" tResVal
        let jh4 := jh3.writeField addr "$lines" linesVal
        let jh5 := jh4.writeField addr "completion" contVal
        let jh6 := jh5.writeField addr "label" (.i32 0)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh6 })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1$1$1" =>
      match method, desc, st.stack with
      | "<init>",
          "(Lcom/alexvanyo/composelife/model/FixedFormatCellStateSerializer;Lkotlin/sequences/Sequence;Lkotlin/coroutines/Continuation;)V",
          contVal :: linesVal :: itVal :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.writeField addr "$it" itVal
        let jh2 := jh1.writeField addr "$lines" linesVal
        let jh3 := jh2.writeField addr "completion" contVal
        let jh4 := jh3.writeField addr "label" (.i32 0)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh4 })
      | _, _, _ => .inr none
    | _ => .inr none

/-! ## 1. `CellStateParserKt` (1 program) -/

/-- When `text == null`, `CellStateParserKt.parseCellState` short-circuits and returns
`DeserializationResult.Unsuccessful(warnings = emptyList(), errors = listOf(EmptyInput))`
without invoking `FlexibleCellStateSerializer.deserializeToCellState`. -/
theorem cellStateParserKt_parseCellState_null_equiv
    (serId contId : Nat) (hp : CspHeap) :
    ∃ endSt,
      Jvm.runJvmRes cspHooks 30 CellStateParserKt_parseCellState_prog
        (cspInitState
          [(0, .ext (.cellStateParser serId)), (1, .null), (2, .ext (.continuation contId))] hp) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "warnings" = some (.ext (.paramList [])) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "errors" = some (.ext (.paramList [hp.emptyInputMsg])) ∧
      endSt.heap.flexCalls = hp.flexCalls := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-- When `text == ""` (empty `String`), `CellStateParserKt.parseCellState` returns
`DeserializationResult.Unsuccessful(warnings = emptyList(), errors = listOf(EmptyInput))`
without delegating to `FlexibleCellStateSerializer`. -/
theorem cellStateParserKt_parseCellState_emptyStr_equiv
    (serId contId : Nat) (hp : CspHeap) :
    ∃ endSt,
      Jvm.runJvmRes cspHooks 30 CellStateParserKt_parseCellState_prog
        (cspInitState
          [(0, .ext (.cellStateParser serId)), (1, .str ""), (2, .ext (.continuation contId))] hp) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "warnings" = some (.ext (.paramList [])) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "errors" = some (.ext (.paramList [hp.emptyInputMsg])) ∧
      endSt.heap.flexCalls = hp.flexCalls := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

private theorem evalResBranch_ifne_taken
    (fuel1 : Nat) (prog : List Jvm.JvmInstr) (pc target : Nat)
    (rest : List Jvm.JvmInstr) (st : CspState) (v : UInt32) (stk : List CspVal)
    (hstk : st.stack = .i32 v :: stk) (hne : v ≠ 0) :
    Jvm.evalResBranchInstrCons cspHooks fuel1 prog pc (.ifne target) rest st =
      Jvm.runJvmResFast cspHooks fuel1 prog target (prog.drop target) { st with pc := target, stack := stk } := by
  have hz : cspHooks.isZero? (.i32 v) = some false := by
    change Option.map (fun x => x == 0) (some v) = some false
    simp [beq_false_of_ne hne]
  simp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, ite_true, hstk,
    Jvm.dispatchBranch, hz, Bool.false_eq_true, ite_false]

/-- For any `CharSequence` whose `length()` is `0`, `CellStateParserKt.parseCellState` returns
`DeserializationResult.Unsuccessful(warnings = emptyList(), errors = listOf(EmptyInput))`
without delegating to `FlexibleCellStateSerializer`. -/
theorem cellStateParserKt_parseCellState_emptyCharSeq_equiv
    (serId contId : Nat) (content : String) (hp : CspHeap)
    (hlen : hp.charSeqLenFn content = 0) :
    ∃ endSt,
      Jvm.runJvmRes cspHooks 30 CellStateParserKt_parseCellState_prog
        (cspInitState
          [(0, .ext (.cellStateParser serId)), (1, .ext (.charSeq content)),
           (2, .ext (.continuation contId))] hp) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "warnings" = some (.ext (.paramList [])) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "errors" = some (.ext (.paramList [hp.emptyInputMsg])) ∧
      endSt.heap.flexCalls = hp.flexCalls := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  have hproj :
      ∃ endSt,
        Jvm.runJvmRes cspHooks 30 CellStateParserKt_parseCellState_prog
          { pc := 0, stack := [],
            locals := Jvm.setLocal
              (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.ext (.cellStateParser serId))) 1
                (.ext (.charSeq content)))
              2 (.ext (.continuation contId)),
            heap := hp } =
          some (.heapRef 0, endSt) ∧
        (endSt.jvmHeap.readField? (.heapRef 0) "warnings",
         endSt.jvmHeap.readField? (.heapRef 0) "errors",
         endSt.heap.flexCalls) =
          (some (.ext (.paramList [])), some (.ext (.paramList [hp.emptyInputMsg])), hp.flexCalls) := by
    refine Jvm.runJvmRes_exists_of_proj cspHooks _ _ _ _
      (fun st =>
        (st.jvmHeap.readField? (.heapRef 0) "warnings",
         st.jvmHeap.readField? (.heapRef 0) "errors",
         st.heap.flexCalls)) _ rfl ?_
    have hstep :=
      Jvm.runJvmResFast_of_stepFastN cspHooks 6 30 CellStateParserKt_parseCellState_prog 0
        CellStateParserKt_parseCellState_prog
        { pc := 0, stack := [],
          locals := Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.ext (.cellStateParser serId))) 1
              (.ext (.charSeq content)))
            2 (.ext (.continuation contId)),
          heap := hp }
        24 6 (CellStateParserKt_parseCellState_prog.drop 6)
        { pc := 6, stack := [.i32 (hp.charSeqLenFn content)],
          locals := Jvm.setLocal
            (Jvm.setLocal
              (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.ext (.cellStateParser serId))) 1
                (.ext (.charSeq content)))
              2 (.ext (.continuation contId)))
            3 (.ext (.charSeq content)),
          heap := hp }
        (by jvm_rfl)
    rw [hstep, hlen]
    jvm_rfl
  rcases hproj with ⟨endSt, hrun, htup⟩
  rcases Prod.mk.inj htup with ⟨hw, htup2⟩
  rcases Prod.mk.inj htup2 with ⟨he, hf⟩
  exact ⟨endSt, hrun, hw, he, hf⟩

/-- For any non-empty `CharSequence` (`length() != 0`), `CellStateParserKt.parseCellState` splits
`text` with `StringsKt.lineSequence` and delegates cleanly to
`flexibleCellStateSerializer.deserializeToCellState(CellStateFormat.Unknown, lineSequence(text), cont)`,
propagating both completed `DeserializationResult`s and `COROUTINE_SUSPENDED`. -/
theorem cellStateParserKt_parseCellState_nonEmptyCharSeq_equiv
    (serId contId : Nat) (content : String) (hp : CspHeap)
    (hlen : hp.charSeqLenFn content ≠ 0) :
    let lines := hp.splitLinesFn content
    let expected := cspOptResultToVal (hp.flexDeserializeFn serId .unknown lines contId)
    ∃ endSt,
      Jvm.runJvmRes cspHooks 60 CellStateParserKt_parseCellState_prog
        (cspInitState
          [(0, .ext (.cellStateParser serId)), (1, .ext (.charSeq content)),
           (2, .ext (.continuation contId))] hp) =
        some (expected, endSt) ∧
      endSt.heap.flexCalls =
        hp.flexCalls ++ [{ serId := serId, format := .unknown, lines := lines, contId := contId }] := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  refine Jvm.runJvmRes_exists_of_proj cspHooks _ _ _ _ (fun st => st.heap.flexCalls) _ rfl ?_
  have hstep :=
    Jvm.runJvmResFast_of_stepFastN cspHooks 6 60 CellStateParserKt_parseCellState_prog 0
      CellStateParserKt_parseCellState_prog
      { pc := 0, stack := [],
        locals := Jvm.setLocal
          (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.ext (.cellStateParser serId))) 1
            (.ext (.charSeq content)))
          2 (.ext (.continuation contId)),
        heap := hp }
      54 6 (CellStateParserKt_parseCellState_prog.drop 6)
      { pc := 6, stack := [.i32 (hp.charSeqLenFn content)],
        locals := Jvm.setLocal
          (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.ext (.cellStateParser serId))) 1
              (.ext (.charSeq content)))
            2 (.ext (.continuation contId)))
          3 (.ext (.charSeq content)),
        heap := hp }
      (by jvm_rfl)
  rw [hstep]
  have hdrop : CellStateParserKt_parseCellState_prog.drop 6 =
      .ifne 16 :: CellStateParserKt_parseCellState_prog.drop 7 := rfl
  rw [hdrop, Jvm.runJvmResFast_at_branch_cons cspHooks 53 CellStateParserKt_parseCellState_prog 6
        (.ifne 16) (CellStateParserKt_parseCellState_prog.drop 7) _ rfl,
      evalResBranch_ifne_taken 53 CellStateParserKt_parseCellState_prog 6 16
        (CellStateParserKt_parseCellState_prog.drop 7) _ (hp.charSeqLenFn content) [] rfl hlen]
  jvm_rfl

/-- For any non-empty `String` (`UInt32.ofNat s.length ≠ 0`), `CellStateParserKt.parseCellState`
splits `s` with `StringsKt.lineSequence` and delegates cleanly to
`flexibleCellStateSerializer.deserializeToCellState(CellStateFormat.Unknown, lineSequence(s), cont)`. -/
theorem cellStateParserKt_parseCellState_nonEmptyStr_equiv
    (serId contId : Nat) (s : String) (hp : CspHeap)
    (hlen : UInt32.ofNat s.length ≠ 0) :
    let lines := hp.splitLinesFn s
    let expected := cspOptResultToVal (hp.flexDeserializeFn serId .unknown lines contId)
    ∃ endSt,
      Jvm.runJvmRes cspHooks 60 CellStateParserKt_parseCellState_prog
        (cspInitState
          [(0, .ext (.cellStateParser serId)), (1, .str s), (2, .ext (.continuation contId))] hp) =
        some (expected, endSt) ∧
      endSt.heap.flexCalls =
        hp.flexCalls ++ [{ serId := serId, format := .unknown, lines := lines, contId := contId }] := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  refine Jvm.runJvmRes_exists_of_proj cspHooks _ _ _ _ (fun st => st.heap.flexCalls) _ rfl ?_
  have hstep :=
    Jvm.runJvmResFast_of_stepFastN cspHooks 6 60 CellStateParserKt_parseCellState_prog 0
      CellStateParserKt_parseCellState_prog
      { pc := 0, stack := [],
        locals := Jvm.setLocal
          (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.ext (.cellStateParser serId))) 1
            (.str s))
          2 (.ext (.continuation contId)),
        heap := hp }
      54 6 (CellStateParserKt_parseCellState_prog.drop 6)
      { pc := 6, stack := [.i32 (UInt32.ofNat s.length)],
        locals := Jvm.setLocal
          (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.ext (.cellStateParser serId))) 1
              (.str s))
            2 (.ext (.continuation contId)))
          3 (.str s),
        heap := hp }
      (by jvm_rfl)
  rw [hstep]
  have hdrop : CellStateParserKt_parseCellState_prog.drop 6 =
      .ifne 16 :: CellStateParserKt_parseCellState_prog.drop 7 := rfl
  rw [hdrop, Jvm.runJvmResFast_at_branch_cons cspHooks 53 CellStateParserKt_parseCellState_prog 6
        (.ifne 16) (CellStateParserKt_parseCellState_prog.drop 7) _ rfl,
      evalResBranch_ifne_taken 53 CellStateParserKt_parseCellState_prog 6 16
        (CellStateParserKt_parseCellState_prog.drop 7) _ (UInt32.ofNat s.length) [] rfl hlen]
  jvm_rfl

/-- Behavioral postcondition for `CellStateParserKt.parseCellState` over `Option String`. -/
private def parseCellStatePost (serId contId : Nat) (text : Option String) (hp : CspHeap) : Prop :=
  match text with
  | none =>
    ∃ endSt,
      Jvm.runJvmRes cspHooks 60 CellStateParserKt_parseCellState_prog
        (cspInitState
          [(0, .ext (.cellStateParser serId)), (1, .null), (2, .ext (.continuation contId))] hp) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "warnings" = some (.ext (.paramList [])) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "errors" = some (.ext (.paramList [hp.emptyInputMsg])) ∧
      endSt.heap.flexCalls = hp.flexCalls
  | some s =>
    if s = "" then
      ∃ endSt,
        Jvm.runJvmRes cspHooks 60 CellStateParserKt_parseCellState_prog
          (cspInitState
            [(0, .ext (.cellStateParser serId)), (1, .str s), (2, .ext (.continuation contId))] hp) =
          some (.heapRef 0, endSt) ∧
        endSt.jvmHeap.readField? (.heapRef 0) "warnings" = some (.ext (.paramList [])) ∧
        endSt.jvmHeap.readField? (.heapRef 0) "errors" = some (.ext (.paramList [hp.emptyInputMsg])) ∧
        endSt.heap.flexCalls = hp.flexCalls
    else
      let lines := hp.splitLinesFn s
      let expected := cspOptResultToVal (hp.flexDeserializeFn serId .unknown lines contId)
      ∃ endSt,
        Jvm.runJvmRes cspHooks 60 CellStateParserKt_parseCellState_prog
          (cspInitState
            [(0, .ext (.cellStateParser serId)), (1, .str s), (2, .ext (.continuation contId))] hp) =
          some (expected, endSt) ∧
        endSt.heap.flexCalls =
          hp.flexCalls ++ [{ serId := serId, format := .unknown, lines := lines, contId := contId }]

/-- Behavioral dispatch theorem for `CellStateParserKt.parseCellState` over `Option String`:
null or empty strings yield `Unsuccessful([], [EmptyInput])`, while every non-empty string
splits into lines via `lineSequence` and delegates to `FlexibleCellStateSerializer.deserializeToCellState`
with `CellStateFormat.Unknown`. -/
theorem cellStateParserKt_parseCellState_behavior_equiv
    (serId contId : Nat) (text : Option String) (hp : CspHeap)
    (hNonEmptyLen : ∀ s, text = some s → s ≠ "" → UInt32.ofNat s.length ≠ 0) :
    parseCellStatePost serId contId text hp := by
  cases text with
  | none =>
    dsimp only [parseCellStatePost, cspInitState, Jvm.initJvmState, List.foldl]
    jvm_prove
  | some s =>
    dsimp only [parseCellStatePost]
    by_cases hs : s = ""
    · subst hs
      simp only [ite_true]
      dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
      jvm_prove
    · simp only [hs, ite_false]
      exact cellStateParserKt_parseCellState_nonEmptyStr_equiv serId contId s hp (hNonEmptyLen s rfl hs)

/-! ## 2. `CellStateParser` (4 programs) -/

theorem cellStateParser_init_equiv (serId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes cspHooks 20 CellStateParser_init_prog
        (cspInitState [(0, .heapRef 0), (1, .ext (.flexibleSerializer serId))] {}
          (cspSingleObjHeap "com/alexvanyo/composelife/model/CellStateParser")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "flexibleCellStateSerializer" =
        some (.ext (.flexibleSerializer serId)) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem cellStateParser_getFlexibleCellStateSerializer_equiv (serId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes cspHooks 10 CellStateParser_getFlexibleCellStateSerializer_ComposeLife_algorithm_prog
        (cspInitState [(0, .heapRef 0)] {}
          (cspSingleObjHeap "com/alexvanyo/composelife/model/CellStateParser"
            [("flexibleCellStateSerializer", .ext (.flexibleSerializer serId))])) =
        some (.ext (.flexibleSerializer serId), endSt) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem cellStateParser_parseCellState_dragText_equiv
    (serId contId : Nat) (text : String) (hp : CspHeap) :
    let expected := cspOptResultToVal (hp.parserKtResultFn text contId)
    ∃ endSt,
      Jvm.runJvmRes cspHooks 60 CellStateParser_parseCellState_prog
        (cspInitState
          [(0, .heapRef 0), (1, .ext (.dragDataText text)), (2, .ext (.continuation contId))] hp
          (cspSingleObjHeap "com/alexvanyo/composelife/model/CellStateParser"
            [("flexibleCellStateSerializer", .ext (.flexibleSerializer serId))])) =
        some (expected, endSt) ∧
      endSt.heap.parserKtCalls = hp.parserKtCalls ++ [{ text := text, contId := contId }] := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem cellStateParser_parseCellState_dragOther_equiv
    (serId contId : Nat) (hp : CspHeap) :
    ∃ endSt,
      Jvm.runJvmRes cspHooks 30 CellStateParser_parseCellState_prog
        (cspInitState
          [(0, .heapRef 0), (1, .ext .dragDataOther), (2, .ext (.continuation contId))] hp
          (cspSingleObjHeap "com/alexvanyo/composelife/model/CellStateParser"
            [("flexibleCellStateSerializer", .ext (.flexibleSerializer serId))])) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "warnings" = some (.ext (.paramList [])) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "errors" = some (.ext (.paramList [])) ∧
      endSt.heap.parserKtCalls = hp.parserKtCalls := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem cellStateParser_clinit_equiv (flexStable : UInt32) :
    let initJh : Jvm.JvmHeap CspExt :=
      { statics := [("com/alexvanyo/composelife/model/FlexibleCellStateSerializer", "$stable", .i32 flexStable)] }
    ∃ endSt,
      Jvm.runJvmRes cspHooks 10 CellStateParser_clinit_prog
        (cspInitState [] {} initJh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/CellStateParser" "$stable" =
        some (.i32 flexStable) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 3. `FlexibleCellStateSerializer` (4 programs) -/

theorem flexibleCellStateSerializer_init_equiv (dispId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes cspHooks 20 FlexibleCellStateSerializer_init_prog
        (cspInitState [(0, .heapRef 0), (1, .ext (.dispatchers dispId))] {}
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.dispatchers dispId)) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem flexibleCellStateSerializer_deserializeToCellState_equiv
    (dispId contId : Nat) (fmt : CspFormat) (lines : List String) (hp : CspHeap) :
    let ctxId := hp.defaultCtxFn dispId
    let expected := cspOptResultToVal (hp.withContextResultFn ctxId fmt lines contId)
    ∃ endSt,
      Jvm.runJvmRes cspHooks 70 FlexibleCellStateSerializer_deserializeToCellState_prog
        (cspInitState
          [(0, .heapRef 0), (1, .ext (.format fmt)), (2, .ext (.lineSeq lines)),
           (3, .ext (.continuation contId))] hp
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer"
            [("dispatchers", .ext (.dispatchers dispId))])) =
        some (expected, endSt) ∧
      endSt.heap.withContextCalls =
        hp.withContextCalls ++ [{ ctxId := ctxId, format := fmt, lines := lines, contId := contId }] := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem flexibleCellStateSerializer_serializeToString_equiv
    (fmt : CspFixedSerializer) (csId contId : Nat) (hp : CspHeap) :
    let fmtVal : CspFormat := match fmt with
      | .plaintext => .plaintext
      | .life105 => .life105
      | .rle => .rle
      | .life106 => .life106
      | .macrocell => .macrocell
    ∃ endSt,
      Jvm.runJvmRes cspHooks 60 FlexibleCellStateSerializer_serializeToString_prog
        (cspInitState
          [(0, .heapRef 0), (1, .ext (.format fmtVal)), (2, .ext (.cellState csId)),
           (3, .ext (.continuation contId))] hp
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer")) =
        some (.ext (.lineSeq (hp.fixedSerializeFn fmt csId)), endSt) := by
  cases fmt <;> (dsimp only [cspInitState, Jvm.initJvmState, List.foldl]; jvm_prove)

theorem flexibleCellStateSerializer_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cspHooks 10 FlexibleCellStateSerializer_clinit_prog
        (cspInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/FlexibleCellStateSerializer" "$stable" =
        some (.i32 8) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 4. `FlexibleCellStateSerializer$deserializeToCellState$2` (5 programs) -/

theorem flexibleDeser2_init_equiv (fmt : CspFormat) (lines : List String) (contId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes cspHooks 25 FlexibleCellStateSerializer_deserializeToCellState_2_init_prog
        (cspInitState
          [(0, .heapRef 0), (1, .ext (.format fmt)), (2, .ext (.lineSeq lines)),
           (3, .ext (.continuation contId))] {}
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$format" = some (.ext (.format fmt)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$lines" = some (.ext (.lineSeq lines)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.continuation contId)) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-- When `format` is a `FixedFormat` and its targeted serializer succeeds,
`deserializeToCellState$2.invokeSuspend` returns that `Successful` result immediately
without invoking `coroutineScope`. -/
theorem flexibleDeser2_invokeSuspend_targetedSuccess_equiv
    (ser : CspFixedSerializer) (lines : List String) (resId : Nat) (hp : CspHeap) :
    let hp' : CspHeap := { hp with fixedDeserializeFn := fun _ _ => .successful resId }
    let fmt : CspFormat := match ser with
      | .plaintext => .plaintext
      | .life105 => .life105
      | .rle => .rle
      | .life106 => .life106
      | .macrocell => .macrocell
    ∃ endSt,
      Jvm.runJvmRes cspHooks 120 FlexibleCellStateSerializer_deserializeToCellState_2_invokeSuspend_prog
        (cspInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp'
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2"
            [("label", .i32 0), ("$format", .ext (.format fmt)), ("$lines", .ext (.lineSeq lines))])) =
        some (.ext (.deserResult (.successful resId)), endSt) ∧
      endSt.heap.scopeCalls = hp.scopeCalls := by
  cases ser <;> (dsimp only [cspInitState, Jvm.initJvmState, List.foldl]; jvm_prove)

/-- When `format` is a `FixedFormat` and its targeted serializer returns `Unsuccessful`,
`deserializeToCellState$2.invokeSuspend` falls back to `coroutineScope` with the 4 fallback
serializers `[Plaintext, Life105, Life106, RLE]` plus the targeted serializer & unsuccessful result. -/
theorem flexibleDeser2_invokeSuspend_targetedFallback_equiv
    (ser : CspFixedSerializer) (lines : List String) (errId : Nat)
    (scopeOutcome : Option CspDeserResult) (hp : CspHeap) :
    let hp' : CspHeap :=
      { hp with
        fixedDeserializeFn := fun _ _ => .unsuccessful errId
        coroutineScopeResultFn := fun _ _ _ _ => scopeOutcome }
    let fmt : CspFormat := match ser with
      | .plaintext => .plaintext
      | .life105 => .life105
      | .rle => .rle
      | .life106 => .life106
      | .macrocell => .macrocell
    let expected := cspOptResultToVal scopeOutcome
    ∃ endSt,
      Jvm.runJvmRes cspHooks 200 FlexibleCellStateSerializer_deserializeToCellState_2_invokeSuspend_prog
        (cspInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp'
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2"
            [("label", .i32 0), ("$format", .ext (.format fmt)), ("$lines", .ext (.lineSeq lines))])) =
        some (expected, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.scopeCalls = hp.scopeCalls ++
        [{ serializers := cspFallbackSerializers, targetedSer := some ser,
           targetedRes := some (.unsuccessful errId), lines := lines }] := by
  cases ser <;> cases scopeOutcome <;>
    (dsimp only [cspInitState, Jvm.initJvmState, List.foldl, cspFallbackSerializers, cspOptResultToVal]
     jvm_prove)

/-- When `format` is `CellStateFormat.Life` or `CellStateFormat.Unknown`,
`deserializeToCellState$2.invokeSuspend` skips targeted deserialization (`targetedSerializer = null`,
`targetedResult = null`) and enters `coroutineScope` with all 4 fallback serializers. -/
theorem flexibleDeser2_invokeSuspend_untargeted_equiv
    (isUnknown : Bool) (lines : List String) (scopeOutcome : Option CspDeserResult) (hp : CspHeap) :
    let hp' : CspHeap := { hp with coroutineScopeResultFn := fun _ _ _ _ => scopeOutcome }
    let fmt : CspFormat := if isUnknown then .unknown else .life
    let expected := cspOptResultToVal scopeOutcome
    ∃ endSt,
      Jvm.runJvmRes cspHooks 200 FlexibleCellStateSerializer_deserializeToCellState_2_invokeSuspend_prog
        (cspInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp'
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2"
            [("label", .i32 0), ("$format", .ext (.format fmt)), ("$lines", .ext (.lineSeq lines))])) =
        some (expected, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.scopeCalls = hp.scopeCalls ++
        [{ serializers := cspFallbackSerializers, targetedSer := none,
           targetedRes := none, lines := lines }] := by
  cases isUnknown <;> cases scopeOutcome <;>
    (dsimp only [cspInitState, Jvm.initJvmState, List.foldl, cspFallbackSerializers, cspOptResultToVal]
     jvm_prove)

theorem flexibleDeser2_invokeSuspend_resume_equiv (res : CspDeserResult) :
    ∃ endSt,
      Jvm.runJvmRes cspHooks 40 FlexibleCellStateSerializer_deserializeToCellState_2_invokeSuspend_prog
        (cspInitState [(0, .heapRef 0), (1, .ext (.deserResult res))] {}
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2"
            [("label", .i32 1), ("L$0", .null), ("L$1", .null), ("L$2", .null)])) =
        some (.ext (.deserResult res), endSt) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem flexibleDeser2_invokeSuspend_invalidLabel_throws :
    ∃ endSt,
      Jvm.runJvmResWithHandlers cspHooks [] (fun _ _ => none) 30
        FlexibleCellStateSerializer_deserializeToCellState_2_invokeSuspend_prog
        (cspInitState [(0, .heapRef 0), (1, .ext .unitObj)] {}
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2"
            [("label", .i32 2)])) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem flexibleDeser2_create_equiv
    (fmt : CspFormat) (lines : List String) (scopeId contId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes cspHooks 25 FlexibleCellStateSerializer_deserializeToCellState_2_create_prog
        (cspInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] {}
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2"
            [("$format", .ext (.format fmt)), ("$lines", .ext (.lineSeq lines))])) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$format" = some (.ext (.format fmt)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$lines" = some (.ext (.lineSeq lines)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.ext (.continuation contId)) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem flexibleDeser2_invoke_equiv (scopeId contId : Nat) (hp : CspHeap) :
    let expected := cspOptResultToVal (hp.invoke2ResultFn scopeId contId)
    ∃ endSt,
      Jvm.runJvmRes cspHooks 20 FlexibleCellStateSerializer_deserializeToCellState_2_invoke_prog
        (cspInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] hp
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2")) =
        some (expected, endSt) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem flexibleDeser2_invoke_bridge_equiv (scopeId contId : Nat) (hp : CspHeap) :
    let expected := cspOptResultToVal (hp.invoke2ResultFn scopeId contId)
    ∃ endSt,
      Jvm.runJvmRes cspHooks 20 FlexibleCellStateSerializer_deserializeToCellState_2_invoke_1_prog
        (cspInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] hp
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2")) =
        some (expected, endSt) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 5. `FlexibleCellStateSerializer$deserializeToCellState$2$1` (5 programs) -/

theorem flexibleDeser21_init_equiv
    (tSer : Option CspFixedSerializer) (tRes : Option CspDeserResult)
    (lines : List String) (contId : Nat) :
    let tSerVal : CspVal := match tSer with | some s => .ext (.fixedSerializer s) | none => .null
    let tResVal : CspVal := match tRes with | some r => .ext (.deserResult r) | none => .null
    ∃ endSt,
      Jvm.runJvmRes cspHooks 30 FlexibleCellStateSerializer_deserializeToCellState_2_1_init_prog
        (cspInitState
          [(0, .heapRef 0), (1, .heapRef 1), (2, tSerVal), (3, tResVal),
           (4, .ext (.lineSeq lines)), (5, .ext (.continuation contId))] {}
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$allSerializers" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$targetedSerializer" = some tSerVal ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$targetedResult" = some tResVal ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$lines" = some (.ext (.lineSeq lines)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.continuation contId)) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

private def cspFallbackHeap (scopeId : Nat) (tSerVal tResVal : CspVal) (lines : List String) :
    Jvm.JvmHeap CspExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1"
        [("label", .i32 0), ("L$0", .ext (.coroutineScope scopeId)),
         ("$allSerializers", .heapRef 2), ("$targetedSerializer", tSerVal),
         ("$targetedResult", tResVal), ("$lines", .ext (.lineSeq lines))],
      .objArray "com/alexvanyo/composelife/model/FixedFormatCellStateSerializer"
        #[.ext (.fixedSerializer .plaintext), .ext (.fixedSerializer .life105),
          .ext (.fixedSerializer .life106), .ext (.fixedSerializer .rle)],
      .instance "java/util/List" [("arr", .heapRef 1)]
    ] }

/-- When `targetedSerializer = null`, `deserializeToCellState$2$1.invokeSuspend` maps all 4
fallback serializers `[Plaintext, Life105, Life106, RLE]` to `async` tasks, awaits them via
`AwaitKt.awaitAll`, and reduces the awaited results via `DeserializationResultKt.reduceToSuccessful`
(or propagates `COROUTINE_SUSPENDED`). -/
theorem flexibleDeser21_invokeSuspend_untargeted_equiv
    (scopeId : Nat) (lines : List String) (awaitOutcome : Option (List CspDeserResult)) (hp : CspHeap) :
    let hp' : CspHeap := { hp with awaitAllResultFn := fun _ => awaitOutcome }
    let expectedDefs := cspBuildFallbackDeferreds none none lines
    let expected : CspVal := match awaitOutcome with
      | some rs => .ext (.deserResult (hp.reduceToSuccessfulFn rs))
      | none => .ext .coroutineSuspended
    ∃ endSt,
      Jvm.runJvmRes cspHooks 400 FlexibleCellStateSerializer_deserializeToCellState_2_1_invokeSuspend_prog
        (cspInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp'
          (cspFallbackHeap scopeId .null .null lines)) =
        some (expected, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$0" = some .null ∧
      endSt.heap.awaitedDeferreds = hp.awaitedDeferreds ++ [expectedDefs] := by
  cases awaitOutcome <;>
    (dsimp only [cspInitState, Jvm.initJvmState, List.foldl, cspFallbackHeap,
       cspBuildFallbackDeferreds, cspFallbackSerializers, List.map]
     jvm_prove)

/-- When `targetedSerializer = some s` with a non-null `targetedResult`,
`deserializeToCellState$2$1.invokeSuspend` reuses `CompletableDeferred(targetedResult)` for `s`
(when `s` is one of the 4 fallback serializers) and launches `async` tasks for the remaining serializers,
then calls `awaitAll` and `reduceToSuccessful`. -/
theorem flexibleDeser21_invokeSuspend_targeted_equiv
    (scopeId : Nat) (tSer : CspFixedSerializer) (tRes : CspDeserResult)
    (lines : List String) (awaitOutcome : Option (List CspDeserResult)) (hp : CspHeap) :
    let hp' : CspHeap := { hp with awaitAllResultFn := fun _ => awaitOutcome }
    let expectedDefs := cspBuildFallbackDeferreds (some tSer) (some tRes) lines
    let expected : CspVal := match awaitOutcome with
      | some rs => .ext (.deserResult (hp.reduceToSuccessfulFn rs))
      | none => .ext .coroutineSuspended
    ∃ endSt,
      Jvm.runJvmRes cspHooks 400 FlexibleCellStateSerializer_deserializeToCellState_2_1_invokeSuspend_prog
        (cspInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp'
          (cspFallbackHeap scopeId (.ext (.fixedSerializer tSer)) (.ext (.deserResult tRes)) lines)) =
        some (expected, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$0" = some .null ∧
      endSt.heap.awaitedDeferreds = hp.awaitedDeferreds ++ [expectedDefs] := by
  cases tSer <;> cases awaitOutcome <;>
    (dsimp only [cspInitState, Jvm.initJvmState, List.foldl, cspFallbackHeap,
       cspBuildFallbackDeferreds, cspFallbackSerializers, List.map]
     jvm_prove)

/-- When `targetedSerializer` matches an element of `allSerializers` but `targetedResult == null`,
`checkNotNull(targetedResult)` throws `IllegalStateException("Required value was null.")`. -/
theorem flexibleDeser21_invokeSuspend_nullTargetedResult_throws
    (scopeId : Nat) (lines : List String) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers cspHooks [] (fun _ _ => none) 120
        FlexibleCellStateSerializer_deserializeToCellState_2_1_invokeSuspend_prog
        (cspInitState [(0, .heapRef 0), (1, .ext .unitObj)] {}
          (cspFallbackHeap scopeId (.ext (.fixedSerializer .plaintext)) .null lines)) =
        some (.thrown (.heapRef 6), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "message" = some (.str "Required value was null.") := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl, cspFallbackHeap]
  jvm_prove

theorem flexibleDeser21_invokeSuspend_resume_equiv
    (scopeId : Nat) (results : List CspDeserResult) (hp : CspHeap) :
    ∃ endSt,
      Jvm.runJvmRes cspHooks 30 FlexibleCellStateSerializer_deserializeToCellState_2_1_invokeSuspend_prog
        (cspInitState [(0, .heapRef 0), (1, .ext (.deserResultList results))] hp
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1"
            [("label", .i32 1), ("L$0", .ext (.coroutineScope scopeId))])) =
        some (.ext (.deserResult (hp.reduceToSuccessfulFn results)), endSt) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem flexibleDeser21_invokeSuspend_invalidLabel_throws (scopeId : Nat) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers cspHooks [] (fun _ _ => none) 30
        FlexibleCellStateSerializer_deserializeToCellState_2_1_invokeSuspend_prog
        (cspInitState [(0, .heapRef 0), (1, .ext .unitObj)] {}
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1"
            [("label", .i32 2), ("L$0", .ext (.coroutineScope scopeId))])) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem flexibleDeser21_create_equiv
    (tSer : Option CspFixedSerializer) (tRes : Option CspDeserResult)
    (lines : List String) (scopeId contId : Nat) :
    let tSerVal : CspVal := match tSer with | some s => .ext (.fixedSerializer s) | none => .null
    let tResVal : CspVal := match tRes with | some r => .ext (.deserResult r) | none => .null
    ∃ endSt,
      Jvm.runJvmRes cspHooks 30 FlexibleCellStateSerializer_deserializeToCellState_2_1_create_prog
        (cspInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] {}
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1"
            [("$allSerializers", .heapRef 1), ("$targetedSerializer", tSerVal),
             ("$targetedResult", tResVal), ("$lines", .ext (.lineSeq lines))])) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$allSerializers" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$targetedSerializer" = some tSerVal ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$targetedResult" = some tResVal ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$lines" = some (.ext (.lineSeq lines)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "L$0" = some (.ext (.coroutineScope scopeId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.ext (.continuation contId)) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem flexibleDeser21_invoke_equiv (scopeId contId : Nat) (hp : CspHeap) :
    let expected := cspOptResultToVal (hp.invoke21ResultFn scopeId contId)
    ∃ endSt,
      Jvm.runJvmRes cspHooks 20 FlexibleCellStateSerializer_deserializeToCellState_2_1_invoke_prog
        (cspInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] hp
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1")) =
        some (expected, endSt) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem flexibleDeser21_invoke_bridge_equiv (scopeId contId : Nat) (hp : CspHeap) :
    let expected := cspOptResultToVal (hp.invoke21ResultFn scopeId contId)
    ∃ endSt,
      Jvm.runJvmRes cspHooks 20 FlexibleCellStateSerializer_deserializeToCellState_2_1_invoke_1_prog
        (cspInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] hp
          (cspSingleObjHeap "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1")) =
        some (expected, endSt) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

/-! ## 6. `FlexibleCellStateSerializer$deserializeToCellState$2$1$1$1` (5 programs) -/

theorem flexibleDeser2111_init_equiv
    (ser : CspFixedSerializer) (lines : List String) (contId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes cspHooks 25 FlexibleCellStateSerializer_deserializeToCellState_2_1_1_1_init_prog
        (cspInitState
          [(0, .heapRef 0), (1, .ext (.fixedSerializer ser)), (2, .ext (.lineSeq lines)),
           (3, .ext (.continuation contId))] {}
          (cspSingleObjHeap
            "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1$1$1")) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$it" = some (.ext (.fixedSerializer ser)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$lines" = some (.ext (.lineSeq lines)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.continuation contId)) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem flexibleDeser2111_invokeSuspend_equiv
    (ser : CspFixedSerializer) (lines : List String) (hp : CspHeap) :
    ∃ endSt,
      Jvm.runJvmRes cspHooks 30 FlexibleCellStateSerializer_deserializeToCellState_2_1_1_1_invokeSuspend_prog
        (cspInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp
          (cspSingleObjHeap
            "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1$1$1"
            [("label", .i32 0), ("$it", .ext (.fixedSerializer ser)), ("$lines", .ext (.lineSeq lines))])) =
        some (.ext (.deserResult (hp.fixedDeserializeFn ser lines)), endSt) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem flexibleDeser2111_invokeSuspend_invalidLabel_throws :
    ∃ endSt,
      Jvm.runJvmResWithHandlers cspHooks [] (fun _ _ => none) 30
        FlexibleCellStateSerializer_deserializeToCellState_2_1_1_1_invokeSuspend_prog
        (cspInitState [(0, .heapRef 0), (1, .ext .unitObj)] {}
          (cspSingleObjHeap
            "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1$1$1"
            [("label", .i32 1)])) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem flexibleDeser2111_create_equiv
    (ser : CspFixedSerializer) (lines : List String) (scopeId contId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes cspHooks 25 FlexibleCellStateSerializer_deserializeToCellState_2_1_1_1_create_prog
        (cspInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] {}
          (cspSingleObjHeap
            "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1$1$1"
            [("$it", .ext (.fixedSerializer ser)), ("$lines", .ext (.lineSeq lines))])) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$it" = some (.ext (.fixedSerializer ser)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$lines" = some (.ext (.lineSeq lines)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.ext (.continuation contId)) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem flexibleDeser2111_invoke_equiv (scopeId contId : Nat) (hp : CspHeap) :
    let expected := cspOptResultToVal (hp.invoke2111ResultFn scopeId contId)
    ∃ endSt,
      Jvm.runJvmRes cspHooks 20 FlexibleCellStateSerializer_deserializeToCellState_2_1_1_1_invoke_prog
        (cspInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] hp
          (cspSingleObjHeap
            "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1$1$1")) =
        some (expected, endSt) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

theorem flexibleDeser2111_invoke_bridge_equiv (scopeId contId : Nat) (hp : CspHeap) :
    let expected := cspOptResultToVal (hp.invoke2111ResultFn scopeId contId)
    ∃ endSt,
      Jvm.runJvmRes cspHooks 20 FlexibleCellStateSerializer_deserializeToCellState_2_1_1_1_invoke_1_prog
        (cspInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] hp
          (cspSingleObjHeap
            "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$deserializeToCellState$2$1$1$1")) =
        some (expected, endSt) := by
  dsimp only [cspInitState, Jvm.initJvmState, List.foldl]
  jvm_prove

end Algorithm.KotlinJvmVerification

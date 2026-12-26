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
import Jvm.Tactics
import KotlinJvmBytecode

namespace Algorithm.KotlinJvmVerification

open Algorithm.KotlinJvmBytecode
open Jvm (setLocal)

set_option maxRecDepth 4000

/-! ### Local JVM Semantics & Hooks for `TemporalGameOfLifeState` Core Classes -/

/-- Domain extension values for `DefaultComposeLifeDispatchers`, `ComputationRecord`,
`GameOfLifeGenealogy`, `TemporalGameOfLifeState` companions/status/surrogate/serializers,
`TemporalGameOfLifeStateKt`, and `TemporalGameOfLifeStateMutator`. -/
private inductive TgsExt where
  | dispatcher (name : String)
  | limitedDispatcher (base : String) (parallelism : UInt32) (name : Option String)
  | instantVal (id : Nat)
  | cellStateVal (id : Nat)
  | algorithmVal (id : Nat)
  | clockVal (id : Nat)
  | dispatchersVal (id : Nat)
  | temporalStateVal (id : Nat)
  | continuationVal (id : Nat)
  | coroutineSuspended
  | pausedStatus
  | otherStatus
  | mutationPolicy (name : String)
  | kSerializer (name : String)
  | serialDescriptor (name : String)
  | encoder (id : Nat)
  | compositeEncoder (id : Nat)
  | decoder (id : Nat)
  | compositeDecoder (id : Nat)
  | composer (id : Nat)
  | composerCompanion
  | composerEmpty
  | lambdaFn0 (target : String) (seedId : Nat) (isRunning : UInt32) (genPerStep : UInt32) (targetSps : Float)
  | cachedFn0 (id : Nat)
  | companionObj (cls : String)
  deriving Inhabited

private abbrev TgsVal := Jvm.JvmVal TgsExt

/-- Recorded `kotlinx.serialization` encoder events during `serialize` / `write$Self`. -/
private inductive TgsEncodedElem where
  | beginStructure (encId : Nat) (descName : String)
  | endStructure (encId : Nat) (descName : String)
  | serializable (encId : Nat) (descName : String) (idx : UInt32) (serName : String) (val : TgsVal)
  | boolElem (encId : Nat) (descName : String) (idx : UInt32) (val : Bool)
  | intElem (encId : Nat) (descName : String) (idx : UInt32) (val : UInt32)
  | doubleElem (encId : Nat) (descName : String) (idx : UInt32) (val : Float)

/-- Recorded Compose `Composer` / `RememberSerializableKt` events. -/
private inductive TgsComposeEvent where
  | markerStart (composerId : Nat) (key : UInt32)
  | markerEnd (composerId : Nat)
  | traceStart (key : UInt32) (dirty : UInt32)
  | traceEnd
  | updateRemembered (composerId : Nat) (val : TgsVal)
  | rememberSerializable (composerId : Nat) (serName : String) (initFn : TgsVal)

/-- Recorded `TemporalGameOfLifeState.evolve` invocation. -/
private structure TgsEvolveCall where
  stateId : Nat
  algId : Nat
  clockId : Nat
  dispatchersId : Nat
  contVal : TgsVal

/-- Heap/oracle state for `TemporalGameOfLifeStateCore` bytecode verification. -/
private structure TgsHeap where
  instantHash : Nat → UInt32 := fun _ => 0
  instantStr : Nat → String := fun _ => "<instant>"
  cellStateHash : Nat → UInt32 := fun _ => 0
  cellStateStr : Nat → String := fun _ => "<cellState>"
  doubleHash : Float → UInt32 := fun _ => 0
  doubleCompare : Float → Float → UInt32 := fun _ _ => 0
  doubleStr : Float → String := fun _ => "<double>"
  emptyCellStateId : Nat := 0
  encodedElems : List TgsEncodedElem := []
  decodeSeq : Bool := true
  decodeIndices : List UInt32 := [0xFFFFFFFF]
  decodeSerializable : UInt32 → String → TgsVal := fun _ _ => .null
  decodeBool : UInt32 → UInt32 := fun _ => 0
  decodeInt : UInt32 → UInt32 := fun _ => 0
  decodeDouble : UInt32 → Float := fun _ => 0.0
  decoderEvents : List String := []
  statusOf : Nat → TgsVal := fun _ => .ext .pausedStatus
  traceInProgress : Bool := false
  composerChangedObj : Bool := false
  composerChangedBool : Bool := false
  composerChangedInt : Bool := false
  composerChangedDouble : Bool := false
  composerRemembered : TgsVal := .ext .composerEmpty
  composeEvents : List TgsComposeEvent := []
  evolveResult : TgsVal := .ext .coroutineSuspended
  evolveCalls : List TgsEvolveCall := []

private abbrev TgsState := Jvm.JvmState TgsExt TgsHeap

private def tgsInitJvmState (slots : List (Nat × TgsVal))
    (hp : TgsHeap := {}) (jh : Jvm.JvmHeap TgsExt := {}) : TgsState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def tgsGetField? (jh : Jvm.JvmHeap TgsExt) (addr : Nat) (field : String) : Option TgsVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

/-- Structural equality on `TgsExt` value types (`Instant`, `CellState`, `Paused`, `otherStatus`). -/
private def tgsBeqExt : TgsExt → TgsExt → Bool
  | .instantVal a, .instantVal b => a == b
  | .cellStateVal a, .cellStateVal b => a == b
  | .pausedStatus, .pausedStatus => true
  | .otherStatus, .otherStatus => true
  | _, _ => false

/-- Reference identity on `TgsExt` sentinel / cached values (`COROUTINE_SUSPENDED`, `Composer.Empty`). -/
private def tgsBeqRefExt : TgsExt → TgsExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ | _, .coroutineSuspended => some false
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ | _, .composerEmpty => some false
  | .cachedFn0 a, .cachedFn0 b => some (a == b)
  | _, _ => none

/-- Sentinel extensions guaranteed distinct from any heap-allocated `.heapRef`. -/
private def tgsExtDisjointFromHeap : TgsExt → Bool
  | .composerEmpty | .coroutineSuspended => true
  | _ => false

/-- Subtype relation for `TemporalGameOfLifeStateCore` classes and runtime types. -/
private def tgsIsSubtypeOf (subCls supCls : String) : Bool :=
  subCls == supCls ||
  (match subCls, supCls with
  | "androidx/compose/runtime/MutableState", "androidx/compose/runtime/State"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl",
      "com/alexvanyo/composelife/model/TemporalGameOfLifeState"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running",
      "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer",
      "kotlinx/serialization/internal/GeneratedSerializer"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer",
      "kotlinx/serialization/KSerializer"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer",
      "kotlinx/serialization/SerializationStrategy"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer",
      "kotlinx/serialization/DeserializationStrategy"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Serializer",
      "kotlinx/serialization/KSerializer"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Serializer",
      "kotlinx/serialization/SerializationStrategy"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Serializer",
      "kotlinx/serialization/DeserializationStrategy"
  | "com/alexvanyo/composelife/model/JsonCellStateSerialization",
      "kotlinx/serialization/KSerializer"
  | "com/alexvanyo/composelife/model/JsonCellStateSerialization",
      "kotlinx/serialization/SerializationStrategy"
  | "com/alexvanyo/composelife/model/JsonCellStateSerialization",
      "kotlinx/serialization/DeserializationStrategy"
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor",
      "kotlinx/serialization/descriptors/SerialDescriptor"
  | "kotlinx/serialization/KSerializer", "kotlinx/serialization/SerializationStrategy"
  | "kotlinx/serialization/KSerializer", "kotlinx/serialization/DeserializationStrategy"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator$update$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator$update$1",
      "kotlin/coroutines/Continuation"
  | "kotlinx/serialization/UnknownFieldException", "kotlinx/serialization/SerializationException"
  | "kotlinx/serialization/UnknownFieldException", "java/lang/IllegalArgumentException"
  | "kotlinx/serialization/UnknownFieldException", "java/lang/RuntimeException"
  | "kotlinx/serialization/UnknownFieldException", "java/lang/Exception"
  | "kotlinx/serialization/UnknownFieldException", "java/lang/Throwable"
  | "kotlin/NoWhenBranchMatchedException", "java/lang/RuntimeException"
  | "kotlin/NoWhenBranchMatchedException", "java/lang/Exception"
  | "kotlin/NoWhenBranchMatchedException", "java/lang/Throwable"
  | "kotlin/KotlinNothingValueException", "java/lang/RuntimeException"
  | "kotlin/KotlinNothingValueException", "java/lang/Exception"
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls)

/-- Extracts the serial name from either a modeled `.serialDescriptor` or a heap `PluginGeneratedSerialDescriptor`. -/
private def tgsExtractDescName? (jh : Jvm.JvmHeap TgsExt) : TgsVal → Option String
  | .ext (.serialDescriptor name) => some name
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" fields) =>
      match fields.lookup "serialName" with
      | some (.str name) => some name
      | _ => none
    | _ => none
  | _ => none

/-- Non-recursive base hooks for `TemporalGameOfLifeStateCore` bytecode verification. -/
private def tgsBaseHooks : Jvm.JvmHooks TgsExt TgsHeap where
  beqExt := tgsBeqExt
  beqRefExt := tgsBeqRefExt
  extDisjointFromHeap := tgsExtDisjointFromHeap
  isSubtypeOf := tgsIsSubtypeOf
  iteZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => jump | some false => fall | none => none
  iteNonZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => fall | some false => jump | none => none
  formatConcatArgExt _ hp v :=
    match v with
    | .f64 d => some (hp.doubleStr d)
    | .ext (.instantVal t) => some (hp.instantStr t)
    | .ext (.cellStateVal c) => some (hp.cellStateStr c)
    | _ => none
  checkInstanceOf cls v :=
    match cls, v with
    | "kotlin/coroutines/CoroutineContext", .ext (.dispatcher _) => true
    | "kotlin/coroutines/CoroutineContext", .ext (.limitedDispatcher _ _ _) => true
    | "kotlin/time/Instant", .ext (.instantVal _) => true
    | "com/alexvanyo/composelife/model/CellState", .ext (.cellStateVal _) => true
    | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm", .ext (.algorithmVal _) => true
    | "kotlin/time/Clock", .ext (.clockVal _) => true
    | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .ext (.dispatchersVal _) => true
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeState", .ext (.temporalStateVal _) => true
    | "kotlin/coroutines/Continuation", .ext (.continuationVal _) => true
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus", .ext .pausedStatus => true
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus", .ext .otherStatus => true
    | "kotlinx/serialization/KSerializer", .ext (.kSerializer _) => true
    | "kotlinx/serialization/SerializationStrategy", .ext (.kSerializer _) => true
    | "kotlinx/serialization/DeserializationStrategy", .ext (.kSerializer _) => true
    | "kotlinx/serialization/descriptors/SerialDescriptor", .ext (.serialDescriptor _) => true
    | "kotlinx/serialization/encoding/Encoder", .ext (.encoder _) => true
    | "kotlinx/serialization/encoding/CompositeEncoder", .ext (.compositeEncoder _) => true
    | "kotlinx/serialization/encoding/Decoder", .ext (.decoder _) => true
    | "kotlinx/serialization/encoding/CompositeDecoder", .ext (.compositeDecoder _) => true
    | "androidx/compose/runtime/Composer", .ext (.composer _) => true
    | "kotlin/jvm/functions/Function0", .ext (.lambdaFn0 _ _ _ _ _) => true
    | "kotlin/jvm/functions/Function0", .ext (.cachedFn0 _) => true
    | "java/lang/Object", .ext _ => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "kotlin/coroutines/CoroutineContext", .ext (.dispatcher _) => some v
    | "kotlin/coroutines/CoroutineContext", .ext (.limitedDispatcher _ _ _) => some v
    | "kotlin/time/Instant", .ext (.instantVal _) => some v
    | "com/alexvanyo/composelife/model/CellState", .ext (.cellStateVal _) => some v
    | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm", .ext (.algorithmVal _) => some v
    | "kotlin/time/Clock", .ext (.clockVal _) => some v
    | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .ext (.dispatchersVal _) => some v
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeState", .ext (.temporalStateVal _) => some v
    | "kotlin/coroutines/Continuation", .ext (.continuationVal _) => some v
    | "kotlinx/serialization/KSerializer", .ext (.kSerializer _) => some v
    | "kotlinx/serialization/SerializationStrategy", .ext (.kSerializer _) => some v
    | "kotlinx/serialization/DeserializationStrategy", .ext (.kSerializer _) => some v
    | "kotlinx/serialization/descriptors/SerialDescriptor", .ext (.serialDescriptor _) => some v
    | "kotlinx/serialization/encoding/Encoder", .ext (.encoder _) => some v
    | "kotlinx/serialization/encoding/CompositeEncoder", .ext (.compositeEncoder _) => some v
    | "kotlinx/serialization/encoding/Decoder", .ext (.decoder _) => some v
    | "kotlinx/serialization/encoding/CompositeDecoder", .ext (.compositeDecoder _) => some v
    | "androidx/compose/runtime/Composer", .ext (.composer _) => some v
    | "kotlin/jvm/functions/Function0", .ext (.lambdaFn0 _ _ _ _ _) => some v
    | "kotlin/jvm/functions/Function0", .ext (.cachedFn0 _) => some v
    | "java/lang/Object", .ext _ => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/coroutines/EmptyCoroutineContext", "INSTANCE" =>
      some (.ext (.dispatcher "Empty"))
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Paused", "INSTANCE" =>
      some (.ext .pausedStatus)
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Serializer", "INSTANCE" =>
      some (.ext (.kSerializer "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Serializer"))
    | "com/alexvanyo/composelife/model/JsonCellStateSerialization", "INSTANCE" =>
      some (.ext (.kSerializer "com/alexvanyo/composelife/model/JsonCellStateSerialization"))
    | "kotlinx/serialization/internal/BooleanSerializer", "INSTANCE" =>
      some (.ext (.kSerializer "kotlinx/serialization/internal/BooleanSerializer"))
    | "kotlinx/serialization/internal/IntSerializer", "INSTANCE" =>
      some (.ext (.kSerializer "kotlinx/serialization/internal/IntSerializer"))
    | "kotlinx/serialization/internal/DoubleSerializer", "INSTANCE" =>
      some (.ext (.kSerializer "kotlinx/serialization/internal/DoubleSerializer"))
    | "androidx/compose/runtime/Composer", "Companion" =>
      some (.ext .composerCompanion)
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeState", "Companion" =>
      match st.jvmHeap.getStatic? cls field with
      | some v => some v
      | none => some (.ext (.companionObj "com/alexvanyo/composelife/model/TemporalGameOfLifeState$Companion"))
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "Companion" =>
      match st.jvmHeap.getStatic? cls field with
      | some v => some v
      | none => some (.ext (.companionObj "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Companion"))
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer", "INSTANCE" =>
      match st.jvmHeap.getStatic? cls field with
      | some v => some v
      | none => some (.ext (.kSerializer "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer"))
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let initFields : List (String × TgsVal) :=
      if cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator$update$1" then
        [("result", .null), ("label", .i32 0)]
      else []
    let (addr, h') := st.jvmHeap.alloc (.instance cls initFields)
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind bsmArg desc :=
    match bsmKind, desc, st.stack with
    | "LambdaMetafactory",
        "(Lcom/alexvanyo/composelife/model/CellState;ZID)Lkotlin/jvm/functions/Function0;",
        .f64 sps :: genVal :: runVal :: .ext (.cellStateVal seedId) :: rest =>
      match genVal.asI32?, runVal.asI32? with
      | some gen, some run =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.lambdaFn0 bsmArg seedId run gen sps) :: rest
        })
      | _, _ => .inr none
    | _, _, _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "kotlin/coroutines/jvm/internal/ContinuationImpl", "<init>",
        "(Lkotlin/coroutines/Continuation;)V", comp :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls fields) =>
        let h' := st.jvmHeap.set addr (.instance objCls (("completion", comp) :: fields))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "<init>",
        "(Lcom/alexvanyo/composelife/model/CellState;ZID)V",
        .f64 sps :: genVal :: runVal :: seedVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, genVal.asI32?, runVal.asI32? with
      | some (.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl" _),
          some gen, some run =>
        let h' := st.jvmHeap.set addr
          (.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl"
            [("seedCellState", seedVal),
             ("isRunning", .i32 run),
             ("generationsPerStep", .i32 gen),
             ("targetStepsPerSecond", .f64 sps)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _, _ => .inr none
    | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor", "<init>",
        "(Ljava/lang/String;Lkotlinx/serialization/internal/GeneratedSerializer;I)V",
        cntVal :: serVal :: .str serialName :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, cntVal.asI32? with
      | some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" _), some cnt =>
        let h' := st.jvmHeap.set addr
          (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
            [("serialName", .str serialName), ("generatedSerializer", serVal), ("elementsCount", .i32 cnt)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | "kotlinx/serialization/UnknownFieldException", "<init>", "(I)V",
        idxVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, idxVal.asI32? with
      | some (.instance "kotlinx/serialization/UnknownFieldException" _), some idx =>
        let h' := st.jvmHeap.set addr
          (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 idx)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | "kotlin/NoWhenBranchMatchedException", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlin/NoWhenBranchMatchedException" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "kotlin/KotlinNothingValueException", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlin/KotlinNothingValueException" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalStateException" _) =>
        let h' := st.jvmHeap.set addr (.instance "java/lang/IllegalStateException" [("message", .str msg)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "kotlinx/serialization/internal/GeneratedSerializer", "typeParametersSerializers",
        "()[Lkotlinx/serialization/KSerializer;", .heapRef _ :: rest =>
      let (arrAddr, h') := st.jvmHeap.alloc (.objArray "kotlinx/serialization/KSerializer" #[])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef arrAddr :: rest, jvmHeap := h' })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlinx/coroutines/Dispatchers", "getDefault", "()Lkotlinx/coroutines/CoroutineDispatcher;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.dispatcher "Default") :: rest })
    | "kotlinx/coroutines/Dispatchers", "getMain", "()Lkotlinx/coroutines/MainCoroutineDispatcher;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.dispatcher "Main") :: rest })
    | "kotlinx/coroutines/Dispatchers", "getUnconfined", "()Lkotlinx/coroutines/CoroutineDispatcher;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.dispatcher "Unconfined") :: rest })
    | "kotlinx/coroutines/Dispatchers", "getIO", "()Lkotlinx/coroutines/CoroutineDispatcher;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.dispatcher "IO") :: rest })
    | "kotlinx/coroutines/CoroutineDispatcher", "limitedParallelism$default",
        "(Lkotlinx/coroutines/CoroutineDispatcher;ILjava/lang/String;ILjava/lang/Object;)Lkotlinx/coroutines/CoroutineDispatcher;",
        _marker :: maskVal :: nameVal :: parVal :: .ext (.dispatcher base) :: rest =>
      match parVal.asI32?, maskVal.asI32? with
      | some par, some mask =>
        let nameOpt : Option String :=
          if (mask &&& 2) != 0 then none
          else match nameVal with | .str s => some s | _ => none
        .inl (some { st with pc := st.pc + 1, stack := .ext (.limitedDispatcher base par nameOpt) :: rest })
      | _, _ => .inr none
    | "java/lang/Integer", "hashCode", "(I)I", v :: rest =>
      match v.asI32? with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .i32 x :: rest })
      | none => .inr none
    | "java/lang/Boolean", "hashCode", "(Z)I", v :: rest =>
      match v.asI32? with
      | some x =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if x != 0 then 1231 else 1237) :: rest })
      | none => .inr none
    | "java/lang/Double", "hashCode", "(D)I", .f64 d :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.doubleHash d) :: rest })
    | "java/lang/Double", "compare", "(DD)I", .f64 b :: .f64 a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.doubleCompare a b) :: rest })
    | "androidx/compose/runtime/SnapshotStateKt", "referentialEqualityPolicy",
        "()Landroidx/compose/runtime/SnapshotMutationPolicy;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.mutationPolicy "referentialEqualityPolicy") :: rest })
    | "androidx/compose/runtime/SnapshotStateKt", "mutableStateOf",
        "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;)Landroidx/compose/runtime/MutableState;",
        pol :: initVal :: rest =>
      let (addr, h') := st.jvmHeap.alloc
        (.instance "androidx/compose/runtime/MutableState" [("value", initVal), ("policy", pol)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/model/CellStateKt", "emptyCellState",
        "()Lcom/alexvanyo/composelife/model/CellState;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.cellStateVal st.heap.emptyCellStateId) :: rest })
    | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
        .ext .pausedStatus :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running" _) =>
        .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
      | _ => .inr none
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart",
        "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V",
        .str _ :: keyVal :: .ext (.composer cid) :: rest =>
      match keyVal.asI32? with
      | some k =>
        let hp' := { st.heap with composeEvents := .markerStart cid k :: st.heap.composeEvents }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd",
        "(Landroidx/compose/runtime/Composer;)V", .ext (.composer cid) :: rest =>
      let hp' := { st.heap with composeEvents := .markerEnd cid :: st.heap.composeEvents }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.traceInProgress :: rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventStart",
        "(IIILjava/lang/String;)V", .str _ :: _ :: dirtyVal :: keyVal :: rest =>
      match keyVal.asI32?, dirtyVal.asI32? with
      | some k, some dirty =>
        let hp' := { st.heap with composeEvents := .traceStart k dirty :: st.heap.composeEvents }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "androidx/compose/runtime/ComposerKt", "traceEventEnd", "()V", rest =>
      let hp' := { st.heap with composeEvents := .traceEnd :: st.heap.composeEvents }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/runtime/saveable/RememberSerializableKt", "rememberSerializable",
        "([Ljava/lang/Object;Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)Ljava/lang/Object;",
        _defVal :: _chgVal :: .ext (.composer cid) :: initFn :: _cfg :: .ext (.kSerializer serName) :: _inputs :: rest =>
      let (addr, h') := st.jvmHeap.alloc
        (.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl"
          [("serializer", .ext (.kSerializer serName)), ("initFn", initFn)])
      let hp' := {
        st.heap with
        composeEvents := .rememberSerializable cid serName initFn :: st.heap.composeEvents
      }
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h', heap := hp' })
    | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
    | "kotlin/ResultKt", "throwOnFailure", "(Ljava/lang/Object;)V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/coroutines/jvm/internal/SpillingKt", "nullOutSpilledVariable",
        "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | "kotlinx/serialization/internal/PluginExceptionsKt", "throwMissingFieldException",
        "(IILkotlinx/serialization/descriptors/SerialDescriptor;)V", _ :: _ :: _ :: _ =>
      .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlinx/coroutines/MainCoroutineDispatcher", "getImmediate",
        "()Lkotlinx/coroutines/MainCoroutineDispatcher;", .ext (.dispatcher "Main") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.dispatcher "MainImmediate") :: rest })
    | "kotlin/time/Instant", "hashCode", "()I", .ext (.instantVal t) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.instantHash t) :: rest })
    | "com/alexvanyo/composelife/model/CellState", "hashCode", "()I", .ext (.cellStateVal c) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.cellStateHash c) :: rest })
    | "androidx/compose/runtime/Composer$Companion", "getEmpty", "()Ljava/lang/Object;",
        .ext .composerCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor", "addElement",
        "(Ljava/lang/String;Z)V", isOptVal :: .str elemName :: .heapRef descAddr :: rest =>
      match st.jvmHeap.get? descAddr, isOptVal.asI32? with
      | some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" fields), some optBits =>
        let h' := st.jvmHeap.set descAddr
          (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
            (("elem:" ++ elemName, .bool (optBits != 0)) :: fields))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/State", "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "androidx/compose/runtime/MutableState" fields) =>
        match fields.lookup "value" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | "androidx/compose/runtime/MutableState", "setValue", "(Ljava/lang/Object;)V",
        newVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "androidx/compose/runtime/MutableState" fields) =>
        let h' := st.jvmHeap.set addr
          (.instance "androidx/compose/runtime/MutableState" (("value", newVal) :: fields))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeState", "getStatus",
        "()Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus;",
        .ext (.temporalStateVal sid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.statusOf sid :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeState", "evolve",
        "(Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;Lkotlin/time/Clock;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        contVal :: .ext (.dispatchersVal did) :: .ext (.clockVal clkid) :: .ext (.algorithmVal aid) ::
          .ext (.temporalStateVal sid) :: rest =>
      let call : TgsEvolveCall := ⟨sid, aid, clkid, did, contVal⟩
      let hp' := { st.heap with evolveCalls := call :: st.heap.evolveCalls }
      .inl (some { st with pc := st.pc + 1, stack := st.heap.evolveResult :: rest, heap := hp' })
    | "androidx/compose/runtime/Composer", "changed", "(Ljava/lang/Object;)Z",
        _ :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerChangedObj :: rest })
    | "androidx/compose/runtime/Composer", "changed", "(Z)Z",
        _ :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerChangedBool :: rest })
    | "androidx/compose/runtime/Composer", "changed", "(I)Z",
        _ :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerChangedInt :: rest })
    | "androidx/compose/runtime/Composer", "changed", "(D)Z",
        _ :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerChangedDouble :: rest })
    | "androidx/compose/runtime/Composer", "rememberedValue", "()Ljava/lang/Object;",
        .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.composerRemembered :: rest })
    | "androidx/compose/runtime/Composer", "updateRememberedValue", "(Ljava/lang/Object;)V",
        v :: .ext (.composer cid) :: rest =>
      let hp' := {
        st.heap with
        composerRemembered := v
        composeEvents := .updateRemembered cid v :: st.heap.composeEvents
      }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "kotlinx/serialization/encoding/Encoder", "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeEncoder;",
        descVal :: .ext (.encoder encId) :: rest =>
      match tgsExtractDescName? st.jvmHeap descVal with
      | some descName =>
        let hp' := { st.heap with encodedElems := .beginStructure encId descName :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.compositeEncoder encId) :: rest, heap := hp' })
      | none => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/SerializationStrategy;Ljava/lang/Object;)V",
        val :: .ext (.kSerializer serName) :: idxVal :: descVal :: .ext (.compositeEncoder encId) :: rest =>
      match tgsExtractDescName? st.jvmHeap descVal, idxVal.asI32? with
      | some descName, some idx =>
        let hp' := { st.heap with
          encodedElems := .serializable encId descName idx serName val :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeBooleanElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;IZ)V",
        bVal :: idxVal :: descVal :: .ext (.compositeEncoder encId) :: rest =>
      match tgsExtractDescName? st.jvmHeap descVal, idxVal.asI32?, bVal.asI32? with
      | some descName, some idx, some b =>
        let hp' := { st.heap with
          encodedElems := .boolElem encId descName idx (b != 0) :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeIntElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;II)V",
        iVal :: idxVal :: descVal :: .ext (.compositeEncoder encId) :: rest =>
      match tgsExtractDescName? st.jvmHeap descVal, idxVal.asI32?, iVal.asI32? with
      | some descName, some idx, some iv =>
        let hp' := { st.heap with
          encodedElems := .intElem encId descName idx iv :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeDoubleElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ID)V",
        .f64 dv :: idxVal :: descVal :: .ext (.compositeEncoder encId) :: rest =>
      match tgsExtractDescName? st.jvmHeap descVal, idxVal.asI32? with
      | some descName, some idx =>
        let hp' := { st.heap with
          encodedElems := .doubleElem encId descName idx dv :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "endStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        descVal :: .ext (.compositeEncoder encId) :: rest =>
      match tgsExtractDescName? st.jvmHeap descVal with
      | some descName =>
        let hp' := { st.heap with encodedElems := .endStructure encId descName :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "kotlinx/serialization/encoding/Decoder", "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeDecoder;",
        descVal :: .ext (.decoder decId) :: rest =>
      match tgsExtractDescName? st.jvmHeap descVal with
      | some descName =>
        let hp' := { st.heap with decoderEvents := ("begin:" ++ descName) :: st.heap.decoderEvents }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.compositeDecoder decId) :: rest, heap := hp' })
      | none => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeSequentially", "()Z",
        .ext (.compositeDecoder _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.decodeSeq :: rest })
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeElementIndex",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)I",
        descVal :: .ext (.compositeDecoder _) :: rest =>
      match tgsExtractDescName? st.jvmHeap descVal with
      | some _ =>
        match st.heap.decodeIndices with
        | idx :: tail =>
          let hp' := { st.heap with decodeIndices := tail }
          .inl (some { st with pc := st.pc + 1, stack := .i32 idx :: rest, heap := hp' })
        | [] =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 0xFFFFFFFF :: rest })
      | none => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/DeserializationStrategy;Ljava/lang/Object;)Ljava/lang/Object;",
        _prev :: .ext (.kSerializer serName) :: idxVal :: descVal :: .ext (.compositeDecoder _) :: rest =>
      match tgsExtractDescName? st.jvmHeap descVal, idxVal.asI32? with
      | some _, some idx =>
        .inl (some { st with pc := st.pc + 1, stack := st.heap.decodeSerializable idx serName :: rest })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeBooleanElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;I)Z",
        idxVal :: descVal :: .ext (.compositeDecoder _) :: rest =>
      match tgsExtractDescName? st.jvmHeap descVal, idxVal.asI32? with
      | some _, some idx =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.decodeBool idx) :: rest })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeIntElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;I)I",
        idxVal :: descVal :: .ext (.compositeDecoder _) :: rest =>
      match tgsExtractDescName? st.jvmHeap descVal, idxVal.asI32? with
      | some _, some idx =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.decodeInt idx) :: rest })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeDoubleElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;I)D",
        idxVal :: descVal :: .ext (.compositeDecoder _) :: rest =>
      match tgsExtractDescName? st.jvmHeap descVal, idxVal.asI32? with
      | some _, some idx =>
        .inl (some { st with pc := st.pc + 1, stack := .f64 (st.heap.decodeDouble idx) :: rest })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "endStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        descVal :: .ext (.compositeDecoder _) :: rest =>
      match tgsExtractDescName? st.jvmHeap descVal with
      | some descName =>
        let hp' := { st.heap with decoderEvents := ("end:" ++ descName) :: st.heap.decoderEvents }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | _, _, _, _ => .inr none

private def tgsRunSub (subHooks : Jvm.JvmHooks TgsExt TgsHeap) (subFuel : Nat)
    (prog : List Jvm.JvmInstr)
    (args : List (Nat × TgsVal)) (st : TgsState) (rest : List TgsVal) (pushRet : Bool) :
    Option TgsState ⊕ Option TgsVal :=
  match Jvm.runJvmResFast subHooks subFuel prog 0 prog (tgsInitJvmState args st.heap st.jvmHeap) with
  | some (retVal, endSt) =>
    .inl (some {
      st with
      pc := st.pc + 1
      stack := if pushRet then retVal :: rest else rest
      heap := endSt.heap
      jvmHeap := endSt.jvmHeap
    })
  | none => .inr none

/-- Depth-indexed dispatch hooks for cross-method calls within `TemporalGameOfLifeStateCore`. -/
private def tgsMkHooksDepth (depth subFuel : Nat) : Jvm.JvmHooks TgsExt TgsHeap :=
  match depth with
  | 0 => tgsBaseHooks
  | d + 1 =>
    let subHooks := tgsMkHooksDepth d subFuel
    { tgsBaseHooks with
      stepInvokeSpecial := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/model/ComputationRecord", "<init>",
            "(ILkotlin/time/Instant;)V", t :: g :: recv :: rest =>
          tgsRunSub subHooks subFuel ComputationRecord_init_prog
            [(0, recv), (1, g), (2, t)] st rest false
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeState$Companion", "<init>", "()V",
            recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeState_Companion_init_prog
            [(0, recv)] st rest false
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running", "<init>",
            "(D)V", avg :: recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeState_EvolutionStatus_Running_init_prog
            [(0, recv), (1, avg)] st rest false
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Companion", "<init>", "()V",
            recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeStateImpl_Companion_init_prog
            [(0, recv)] st rest false
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate", "<init>",
            "(Lcom/alexvanyo/composelife/model/CellState;ZID)V",
            sps :: gen :: run :: seed :: recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeStateImpl_Surrogate_init_prog
            [(0, recv), (1, seed), (2, run), (3, gen), (4, sps)] st rest false
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate", "<init>",
            "(ILcom/alexvanyo/composelife/model/CellState;ZIDLkotlinx/serialization/internal/SerializationConstructorMarker;)V",
            marker :: sps :: gen :: run :: seed :: seen :: recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeStateImpl_Surrogate_init_1_prog
            [(0, recv), (1, seen), (2, seed), (3, run), (4, gen), (5, sps), (7, marker)] st rest false
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer", "<init>", "()V",
            recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeStateImpl_Surrogate__serializer_init_prog
            [(0, recv)] st rest false
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$Companion", "<init>", "()V",
            recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeStateImpl_Surrogate_Companion_init_prog
            [(0, recv)] st rest false
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$Companion", "<init>",
            "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeStateImpl_Surrogate_Companion_init_1_prog
            [(0, recv), (1, marker)] st rest false
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator", "<init>",
            "(Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;Lkotlin/time/Clock;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState;)V",
            stateVal :: dispVal :: clkVal :: algVal :: recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeStateMutator_init_prog
            [(0, recv), (1, algVal), (2, clkVal), (3, dispVal), (4, stateVal)] st rest false
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator$update$1", "<init>",
            "(Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator;Lkotlin/coroutines/Continuation;)V",
            comp :: outer :: recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeStateMutator_update_1_init_prog
            [(0, recv), (1, outer), (2, comp)] st rest false
        | _, _, _, _ => tgsBaseHooks.stepInvokeSpecial st cls method desc
      stepInvokeStatic := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate",
            "write$Self$ComposeLife_algorithm",
            "(Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
            descVal :: output :: selfVal :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeStateImpl_Surrogate_write_Self_ComposeLife_algorithm_prog
            [(0, selfVal), (1, output), (2, descVal)] st rest false
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateKt",
            "TemporalGameOfLifeState",
            "(Lcom/alexvanyo/composelife/model/CellState;ZID)Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState;",
            sps :: gen :: run :: seed :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeStateKt_TemporalGameOfLifeState_prog
            [(0, seed), (1, run), (2, gen), (3, sps)] st rest true
        | _, _, _, _ => tgsBaseHooks.stepInvokeStatic st cls method desc
      stepInvokeVirtual := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/model/ComputationRecord", "copy",
            "(ILkotlin/time/Instant;)Lcom/alexvanyo/composelife/model/ComputationRecord;",
            t :: g :: recv :: rest =>
          tgsRunSub subHooks subFuel ComputationRecord_copy_prog
            [(0, recv), (1, g), (2, t)] st rest true
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeState$Companion", "getDefaultCellState",
            "()Lcom/alexvanyo/composelife/model/CellState;", recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeState_Companion_getDefaultCellState_prog
            [(0, recv)] st rest true
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running", "copy",
            "(D)Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running;",
            avg :: recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeState_EvolutionStatus_Running_copy_prog
            [(0, recv), (1, avg)] st rest true
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Companion", "serializer",
            "()Lkotlinx/serialization/KSerializer;", recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeStateImpl_Companion_serializer_prog
            [(0, recv)] st rest true
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate", "copy",
            "(Lcom/alexvanyo/composelife/model/CellState;ZID)Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate;",
            sps :: gen :: run :: seed :: recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeStateImpl_Surrogate_copy_prog
            [(0, recv), (1, seed), (2, run), (3, gen), (4, sps)] st rest true
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer", "getDescriptor",
            "()Lkotlinx/serialization/descriptors/SerialDescriptor;", recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeStateImpl_Surrogate__serializer_getDescriptor_prog
            [(0, recv)] st rest true
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer", "serialize",
            "(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate;)V",
            val :: enc :: recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeStateImpl_Surrogate__serializer_serialize_prog
            [(0, recv), (1, enc), (2, val)] st rest false
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer", "deserialize",
            "(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate;",
            dec :: recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeStateImpl_Surrogate__serializer_deserialize_prog
            [(0, recv), (1, dec)] st rest true
        | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator", "update",
            "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;", cont :: recv :: rest =>
          tgsRunSub subHooks subFuel TemporalGameOfLifeStateMutator_update_prog
            [(0, recv), (1, cont)] st rest true
        | _, _, _, _ => tgsBaseHooks.stepInvokeVirtual st cls method desc }

private def tgsHooks1 : Jvm.JvmHooks TgsExt TgsHeap :=
  tgsMkHooksDepth 1 60

private def tgsHooks2 : Jvm.JvmHooks TgsExt TgsHeap :=
  tgsMkHooksDepth 2 100

private def tgsHooks3 : Jvm.JvmHooks TgsExt TgsHeap :=
  tgsMkHooksDepth 3 160

/-! ### Heap Constructors & Helper Lemmas -/

private def tgsMkDispatchersHeap : Jvm.JvmHeap TgsExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers"
        [("CellTicker", .ext (.dispatcher "Empty")),
         ("IO", .ext (.dispatcher "IO")),
         ("Unconfined", .ext (.dispatcher "Unconfined")),
         ("MainImmediate", .ext (.dispatcher "MainImmediate")),
         ("Main", .ext (.dispatcher "Main")),
         ("Default", .ext (.dispatcher "Default"))]
    ] }

private def tgsMkCompRecordHeap (g : UInt32) (t : Nat) : Jvm.JvmHeap TgsExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/model/ComputationRecord"
        [("computedTime", .ext (.instantVal t)),
         ("computedGenerations", .i32 g)]
    ] }

private def tgsMkGenealogyHeap (seed cur : Nat) (gen : UInt32) : Jvm.JvmHeap TgsExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/model/GameOfLifeGenealogy"
        [("computedCellState$delegate", .heapRef 1),
         ("generationsPerStep", .i32 gen),
         ("seedCellState", .ext (.cellStateVal seed))],
      .instance "androidx/compose/runtime/MutableState"
        [("value", .ext (.cellStateVal cur)),
         ("policy", .ext (.mutationPolicy "referentialEqualityPolicy"))]
    ] }

private def tgsMkRunningHeap (avg : Float) : Jvm.JvmHeap TgsExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running"
        [("averageGenerationsPerSecond", .f64 avg)]
    ] }

private def tgsMkSurrogateHeap (c : Nat) (run gen : UInt32) (sps : Float) : Jvm.JvmHeap TgsExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate"
        [("targetStepsPerSecond", .f64 sps),
         ("generationsPerStep", .i32 gen),
         ("isRunning", .i32 run),
         ("seedCellState", .ext (.cellStateVal c))]
    ] }

private def tgsMkSurrogateSerHeap (c : Nat) (run gen : UInt32) (sps : Float)
    (descName : String) : Jvm.JvmHeap TgsExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer" [],
      .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate"
        [("targetStepsPerSecond", .f64 sps),
         ("generationsPerStep", .i32 gen),
         ("isRunning", .i32 run),
         ("seedCellState", .ext (.cellStateVal c))]
    ],
    statics := [
      ("com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer",
        "descriptor", .ext (.serialDescriptor descName))
    ] }

private def tgsMkMutatorHeap (algId clkId dispId stateId : Nat) : Jvm.JvmHeap TgsExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator"
        [("temporalGameOfLifeState", .ext (.temporalStateVal stateId)),
         ("dispatchers", .ext (.dispatchersVal dispId)),
         ("clock", .ext (.clockVal clkId)),
         ("gameOfLifeAlgorithm", .ext (.algorithmVal algId))]
    ] }

private theorem tgsBeqExt_instant_self (a : Nat) : tgsBeqExt (.instantVal a) (.instantVal a) = true :=
  beq_self_eq_true a

private theorem tgsBeqExt_cellState_self (a : Nat) :
    tgsBeqExt (.cellStateVal a) (.cellStateVal a) = true :=
  beq_self_eq_true a

private theorem tgsRunJvmRes_step_inl {hooks : Jvm.JvmHooks TgsExt TgsHeap}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {st st' : TgsState} {instr : Jvm.JvmInstr}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr st = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog st instr hfetch hnobr, hstep]

private theorem tgsRunJvmRes_ifeq {hooks : Jvm.JvmHooks TgsExt TgsHeap}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {pc target : Nat} {v : TgsVal} {rest : List TgsVal}
    {locs : Nat → TgsVal} {jh : Jvm.JvmHeap TgsExt} {hp : TgsHeap} {b : Bool}
    (hfetch : prog[pc]? = some (.ifeq target))
    (hzero : hooks.isZero? v = some b) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, v :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨if b then target else pc + 1, rest, locs, jh, hp⟩ := by
  cases b <;> simp [Jvm.runJvmRes, hfetch, hzero]

private theorem tgsRunJvmRes_if_icmpeq {hooks : Jvm.JvmHooks TgsExt TgsHeap}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {pc target : Nat} {av bv : UInt32} {rest : List TgsVal}
    {locs : Nat → TgsVal} {jh : Jvm.JvmHeap TgsExt} {hp : TgsHeap}
    (hfetch : prog[pc]? = some (.if_icmpeq target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .i32 bv :: .i32 av :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨if av == bv then target else pc + 1, rest, locs, jh, hp⟩ := by
  by_cases h : av == bv <;> simp [Jvm.runJvmRes, hfetch, h]

private theorem tgsRunJvmResFast_if_icmpeq {hooks : Jvm.JvmHooks TgsExt TgsHeap}
    {fuel pc target : Nat} {prog restInstrs : List Jvm.JvmInstr}
    {av bv : UInt32} {stkRest : List TgsVal} {locs : Nat → TgsVal}
    {jh : Jvm.JvmHeap TgsExt} {hp : TgsHeap} :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.if_icmpeq target :: restInstrs)
      ⟨pc, .i32 bv :: .i32 av :: stkRest, locs, jh, hp⟩ =
    if av == bv then
      Jvm.runJvmResFast hooks fuel prog target (prog.drop target) ⟨target, stkRest, locs, jh, hp⟩
    else
      Jvm.runJvmResFast hooks fuel prog (pc + 1) restInstrs ⟨pc + 1, stkRest, locs, jh, hp⟩ := by
  by_cases h : av == bv <;> simp [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem tgsRunJvmResFast_ifeq_i32 {hooks : Jvm.JvmHooks TgsExt TgsHeap}
    {fuel pc target : Nat} {prog restInstrs : List Jvm.JvmInstr}
    {x : UInt32} {stkRest : List TgsVal} {locs : Nat → TgsVal}
    {jh : Jvm.JvmHeap TgsExt} {hp : TgsHeap}
    (hzero : hooks.isZero? (.i32 x) = some (x == 0) := by rfl) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.ifeq target :: restInstrs)
      ⟨pc, .i32 x :: stkRest, locs, jh, hp⟩ =
    if x == 0 then
      Jvm.runJvmResFast hooks fuel prog target (prog.drop target) ⟨target, stkRest, locs, jh, hp⟩
    else
      Jvm.runJvmResFast hooks fuel prog (pc + 1) restInstrs ⟨pc + 1, stkRest, locs, jh, hp⟩ := by
  cases hx : (x == 0) <;> simp [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, hzero, hx]

private theorem tgsRunWithHandlersFast_tableswitch
    {hooks : Jvm.JvmHooks TgsExt TgsHeap} {handlers : List Jvm.JvmExceptionHandler}
    {throwHook : Jvm.JvmThrowHook TgsExt TgsHeap} {fuel pc : Nat}
    {prog restInstrs : List Jvm.JvmInstr} {low : Int32} {targets : List Nat} {defTgt tgt : Nat}
    {kv : UInt32} {stkRest : List TgsVal} {locs : Nat → TgsVal}
    {jh : Jvm.JvmHeap TgsExt} {hp : TgsHeap}
    (htgt : Jvm.tableswitchTarget kv low targets defTgt = tgt) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
      (.tableswitch low targets defTgt :: restInstrs) ⟨pc, .i32 kv :: stkRest, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog tgt (prog.drop tgt)
      ⟨tgt, stkRest, locs, jh, hp⟩ := by
  simp [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.dispatchBranch, htgt]

private theorem tgsTableswitchTarget_surrogate_unknown (badIdx : UInt32)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) (h1 : badIdx ≠ 1) (h2 : badIdx ≠ 2) (h3 : badIdx ≠ 3) :
    Jvm.tableswitchTarget badIdx (-1) [73, 76, 90, 100, 110] 120 = 120 := by
  unfold Jvm.tableswitchTarget
  have hlow : ((-1 : Int32).toInt) = -1 := by decide
  have hlen : ([73, 76, 90, 100, 110] : List Nat).length = 5 := rfl
  rw [hlow, hlen]
  dsimp only
  have hne : ¬ (0 ≤ badIdx.toBitVec.toInt - -1 ∧ badIdx.toBitVec.toInt - -1 < 5) := by
    intro ⟨hle, hlt⟩
    have hcases : badIdx.toBitVec.toInt = -1 ∨ badIdx.toBitVec.toInt = 0 ∨
        badIdx.toBitVec.toInt = 1 ∨ badIdx.toBitVec.toInt = 2 ∨ badIdx.toBitVec.toInt = 3 := by omega
    have hnat : badIdx.toBitVec.toNat < 2 ^ 32 := badIdx.toBitVec.isLt
    have htoInt : badIdx.toBitVec.toInt =
        if 2 * badIdx.toBitVec.toNat < 2 ^ 32 then (badIdx.toBitVec.toNat : Int)
        else (badIdx.toBitVec.toNat : Int) - (2 ^ 32 : Nat) := rfl
    rcases hcases with h | h | h | h | h
    · apply hneg
      have : badIdx.toBitVec.toNat = 0xFFFFFFFF := by rw [htoInt] at h; split at h <;> omega
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)
    · apply h0
      have : badIdx.toBitVec.toNat = 0 := by rw [htoInt] at h; split at h <;> omega
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)
    · apply h1
      have : badIdx.toBitVec.toNat = 1 := by rw [htoInt] at h; split at h <;> omega
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)
    · apply h2
      have : badIdx.toBitVec.toNat = 2 := by rw [htoInt] at h; split at h <;> omega
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)
    · apply h3
      have : badIdx.toBitVec.toNat = 3 := by rw [htoInt] at h; split at h <;> omega
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)
  exact ite_eq_right hne

/-! ### 1. `DefaultComposeLifeDispatchers` (8 programs) -/

theorem defaultComposeLifeDispatchers_init_equiv (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers" []] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 40 DefaultComposeLifeDispatchers_init_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.unit, endSt) ∧
      tgsGetField? endSt.jvmHeap 0 "Default" = some (.ext (.dispatcher "Default")) ∧
      tgsGetField? endSt.jvmHeap 0 "Main" = some (.ext (.dispatcher "Main")) ∧
      tgsGetField? endSt.jvmHeap 0 "MainImmediate" = some (.ext (.dispatcher "MainImmediate")) ∧
      tgsGetField? endSt.jvmHeap 0 "Unconfined" = some (.ext (.dispatcher "Unconfined")) ∧
      tgsGetField? endSt.jvmHeap 0 "IO" = some (.ext (.dispatcher "IO")) ∧
      tgsGetField? endSt.jvmHeap 0 "CellTicker" = some (.ext (.dispatcher "Empty")) := by
  jvm_prove

theorem defaultComposeLifeDispatchers_getDefault_equiv (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 DefaultComposeLifeDispatchers_getDefault_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp tgsMkDispatchersHeap) =
        some (.ext (.dispatcher "Default"), endSt) := by
  jvm_prove

theorem defaultComposeLifeDispatchers_getMain_equiv (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 DefaultComposeLifeDispatchers_getMain_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp tgsMkDispatchersHeap) =
        some (.ext (.dispatcher "Main"), endSt) := by
  jvm_prove

theorem defaultComposeLifeDispatchers_getMainImmediate_equiv (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 DefaultComposeLifeDispatchers_getMainImmediate_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp tgsMkDispatchersHeap) =
        some (.ext (.dispatcher "MainImmediate"), endSt) := by
  jvm_prove

theorem defaultComposeLifeDispatchers_getUnconfined_equiv (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 DefaultComposeLifeDispatchers_getUnconfined_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp tgsMkDispatchersHeap) =
        some (.ext (.dispatcher "Unconfined"), endSt) := by
  jvm_prove

theorem defaultComposeLifeDispatchers_getIO_equiv (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 DefaultComposeLifeDispatchers_getIO_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp tgsMkDispatchersHeap) =
        some (.ext (.dispatcher "IO"), endSt) := by
  jvm_prove

theorem defaultComposeLifeDispatchers_ioWithLimitedParallelism_equiv
    (parallelism : UInt32) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 15 DefaultComposeLifeDispatchers_IOWithLimitedParallelism_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .i32 parallelism)] hp tgsMkDispatchersHeap) =
        some (.ext (.limitedDispatcher "IO" parallelism none), endSt) := by
  jvm_prove

theorem defaultComposeLifeDispatchers_getCellTicker_equiv (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 DefaultComposeLifeDispatchers_getCellTicker_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp tgsMkDispatchersHeap) =
        some (.ext (.dispatcher "Empty"), endSt) := by
  jvm_prove

/-! ### 2. `ComputationRecord` (10 programs) -/

theorem computationRecord_init_equiv (g : UInt32) (t : Nat) (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/ComputationRecord" []] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 20 ComputationRecord_init_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .i32 g), (2, .ext (.instantVal t))] hp jh) =
        some (.unit, endSt) ∧
      tgsGetField? endSt.jvmHeap 0 "computedGenerations" = some (.i32 g) ∧
      tgsGetField? endSt.jvmHeap 0 "computedTime" = some (.ext (.instantVal t)) := by
  jvm_prove

theorem computationRecord_getComputedGenerations_equiv (g : UInt32) (t : Nat) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 ComputationRecord_getComputedGenerations_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkCompRecordHeap g t)) =
        some (.i32 g, endSt) := by
  jvm_prove

theorem computationRecord_getComputedTime_equiv (g : UInt32) (t : Nat) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 ComputationRecord_getComputedTime_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkCompRecordHeap g t)) =
        some (.ext (.instantVal t), endSt) := by
  jvm_prove

theorem computationRecord_component1_equiv (g : UInt32) (t : Nat) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 ComputationRecord_component1_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkCompRecordHeap g t)) =
        some (.i32 g, endSt) := by
  jvm_prove

theorem computationRecord_component2_equiv (g : UInt32) (t : Nat) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 ComputationRecord_component2_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkCompRecordHeap g t)) =
        some (.ext (.instantVal t), endSt) := by
  jvm_prove

theorem computationRecord_copy_equiv (origG newG : UInt32) (origT newT : Nat) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsHooks1 20 ComputationRecord_copy_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .i32 newG), (2, .ext (.instantVal newT))]
          hp (tgsMkCompRecordHeap origG origT)) =
        some (.heapRef 1, endSt) ∧
      tgsGetField? endSt.jvmHeap 1 "computedGenerations" = some (.i32 newG) ∧
      tgsGetField? endSt.jvmHeap 1 "computedTime" = some (.ext (.instantVal newT)) := by
  jvm_prove

theorem computationRecord_copy_default_equiv
    (origG newG : UInt32) (origT newT : Nat) (mask : UInt32) (hp : TgsHeap) :
    let expG := if (mask &&& 1) == 0 then newG else origG
    let expT := if (mask &&& 2) == 0 then newT else origT
    ∃ endSt,
      Jvm.runJvmRes tgsHooks2 30 ComputationRecord_copy_default_prog
        (tgsInitJvmState
          [(0, .heapRef 0), (1, .i32 newG), (2, .ext (.instantVal newT)),
           (3, .i32 mask), (4, .null)]
          hp (tgsMkCompRecordHeap origG origT)) =
        some (.heapRef 1, endSt) ∧
      tgsGetField? endSt.jvmHeap 1 "computedGenerations" = some (.i32 expG) ∧
      tgsGetField? endSt.jvmHeap 1 "computedTime" = some (.ext (.instantVal expT)) := by
  intro expG expT
  let jh0 := tgsMkCompRecordHeap origG origT
  have hCopy : ∀ (f : Nat) (locs : Nat → TgsVal),
      locs 0 = .heapRef 0 → locs 1 = .i32 expG → locs 2 = .ext (.instantVal expT) →
      ∃ endSt,
        Jvm.runJvmRes tgsHooks2 (f + 5) ComputationRecord_copy_default_prog ⟨14, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        tgsGetField? endSt.jvmHeap 1 "computedGenerations" = some (.i32 expG) ∧
        tgsGetField? endSt.jvmHeap 1 "computedTime" = some (.ext (.instantVal expT)) := by
    intro f locs h0 h1 h2
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h1]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h2]
    exact ⟨_, rfl, rfl, rfl⟩
  have hAfter1 : ∀ (f : Nat) (locs : Nat → TgsVal),
      locs 0 = .heapRef 0 → locs 1 = .i32 expG →
      locs 2 = .ext (.instantVal newT) → locs 3 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes tgsHooks2 (f + 12) ComputationRecord_copy_default_prog ⟨7, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        tgsGetField? endSt.jvmHeap 1 "computedGenerations" = some (.i32 expG) ∧
        tgsGetField? endSt.jvmHeap 1 "computedTime" = some (.ext (.instantVal expT)) := by
    intro f locs h0 h1 h2 h3
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h3]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_ifeq (b := ((mask &&& 2) == 0)) rfl rfl]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 2) == 0))) (fun hm2 => ?_) (fun hm2 => ?_)
    · rw [hm2]; dsimp only
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      exact hCopy f _ (by simp [setLocal, h0]) (by simp [setLocal, h1]) (by simp [setLocal, expT, hm2])
    · rw [hm2]; dsimp only
      exact hCopy (f + 3) locs h0 h1 (by simp [h2, expT, hm2])
  let locs0 :=
    (tgsInitJvmState
      [(0, .heapRef 0), (1, .i32 newG), (2, .ext (.instantVal newT)),
       (3, .i32 mask), (4, .null)] hp jh0).locals
  change ∃ endSt, Jvm.runJvmRes tgsHooks2 30 ComputationRecord_copy_default_prog ⟨0, [], locs0, jh0, hp⟩ = _ ∧ _
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_ifeq (b := ((mask &&& 1) == 0)) rfl rfl]
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 1) == 0))) (fun hm1 => ?_) (fun hm1 => ?_)
  · rw [hm1]; dsimp only
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    exact hAfter1 11 _ (by rfl) (by simp [setLocal, expG, hm1]) (by rfl) (by rfl)
  · rw [hm1]; dsimp only
    exact hAfter1 14 locs0 (by rfl)
      (by simp [locs0, tgsInitJvmState, Jvm.initJvmState, List.foldl, setLocal, expG, hm1])
      (by rfl) (by rfl)

theorem computationRecord_toString_equiv (g : UInt32) (t : Nat) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 15 ComputationRecord_toString_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkCompRecordHeap g t)) =
        some (.str ("ComputationRecord(computedGenerations=" ++ Jvm.i32ToDecimalString g ++
          ", computedTime=" ++ hp.instantStr t ++ ")"), endSt) := by
  have h :
      ∃ endSt,
        Jvm.runJvmRes tgsBaseHooks 15 ComputationRecord_toString_prog
          (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkCompRecordHeap g t)) =
          some (.str ("ComputationRecord(computedGenerations=" ++ (Jvm.i32ToDecimalString g ++
            (", computedTime=" ++ (hp.instantStr t ++ ")")))), endSt) := by
    jvm_prove
  simpa only [String.append_assoc] using h

theorem computationRecord_hashCode_equiv (g : UInt32) (t : Nat) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 25 ComputationRecord_hashCode_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkCompRecordHeap g t)) =
        some (.i32 (g * 31 + hp.instantHash t), endSt) := by
  jvm_prove

theorem computationRecord_equals_refl_equiv (g : UInt32) (t : Nat) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 ComputationRecord_equals_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp (tgsMkCompRecordHeap g t)) =
        some (.i32 1, endSt) := by
  jvm_prove

theorem computationRecord_equals_null_equiv (g : UInt32) (t : Nat) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 15 ComputationRecord_equals_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .null)] hp (tgsMkCompRecordHeap g t)) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem computationRecord_equals_otherClass_equiv (g : UInt32) (t : Nat) (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/model/ComputationRecord"
            [("computedTime", .ext (.instantVal t)), ("computedGenerations", .i32 g)],
          .instance "java/lang/Object" []
        ] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 15 ComputationRecord_equals_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem computationRecord_equals_fields_equiv (g1 g2 : UInt32) (t1 t2 : Nat) (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/model/ComputationRecord"
            [("computedTime", .ext (.instantVal t1)), ("computedGenerations", .i32 g1)],
          .instance "com/alexvanyo/composelife/model/ComputationRecord"
            [("computedTime", .ext (.instantVal t2)), ("computedGenerations", .i32 g2)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 40 ComputationRecord_equals_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 (if g1 == g2 && t1 == t2 then 1 else 0), endSt) := by
  intro jh
  refine Jvm.runJvmRes_exists_of_fast _ _ _ _ _ rfl ?_
  let locs2 := setLocal (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh).locals 2 (.heapRef 1)
  have h0to17 : ∀ k,
      Jvm.runJvmResFast tgsBaseHooks (k + 13) ComputationRecord_equals_prog
        0 ComputationRecord_equals_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
      Jvm.runJvmResFast tgsBaseHooks k ComputationRecord_equals_prog 17
        (.if_icmpeq 20 :: ComputationRecord_equals_prog.drop 18)
        ⟨17, [.i32 g2, .i32 g1], locs2, jh, hp⟩ := fun _ => by jvm_rfl
  rw [h0to17 27]
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (g1 == g2))) (fun hg => ?_) (fun hg => ?_)
  · rw [hg]; simp only [Bool.false_and]
    rw [tgsRunJvmResFast_if_icmpeq]; rw [hg]; jvm_rfl
  · rw [hg]; simp only [Bool.true_and]
    rw [tgsRunJvmResFast_if_icmpeq]; rw [hg]; simp only [ite_true]
    have h20to24 : ∀ k,
        Jvm.runJvmResFast tgsBaseHooks (k + 4) ComputationRecord_equals_prog 20
          (ComputationRecord_equals_prog.drop 20)
          ⟨20, [], locs2, jh, hp⟩ =
        Jvm.runJvmResFast tgsBaseHooks k ComputationRecord_equals_prog 24
          (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
            ComputationRecord_equals_prog.drop 25)
          ⟨24, [.ext (.instantVal t2), .ext (.instantVal t1)], locs2, jh, hp⟩ := fun _ => by jvm_rfl
    rw [h20to24 22]
    rw [Jvm.runJvmResFast_step_of_stepInstr tgsBaseHooks rfl (by simp)
      (Jvm.stepInstr_areEqual tgsBaseHooks (a := .ext (.instantVal t1)) (b := .ext (.instantVal t2))
        (tgsBeqExt_instant_self t1) (tgsBeqExt_instant_self t2)) rfl]
    have hTEq : Jvm.JvmVal.beqVal tgsBaseHooks.beqExt (.ext (.instantVal t1)) (.ext (.instantVal t2)) = (t1 == t2) := rfl
    rw [hTEq]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (t1 == t2))) (fun ht => ?_) (fun ht => ?_)
    · rw [ht]; jvm_rfl
    · rw [ht]; jvm_rfl

/-! ### 3. `GameOfLifeGenealogy` (5 programs) -/

theorem gameOfLifeGenealogy_init_equiv (seed : Nat) (gen : UInt32) (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/GameOfLifeGenealogy" []] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 25 GameOfLifeGenealogy_init_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .ext (.cellStateVal seed)), (2, .i32 gen)] hp jh) =
        some (.unit, endSt) ∧
      tgsGetField? endSt.jvmHeap 0 "seedCellState" = some (.ext (.cellStateVal seed)) ∧
      tgsGetField? endSt.jvmHeap 0 "generationsPerStep" = some (.i32 gen) ∧
      tgsGetField? endSt.jvmHeap 0 "computedCellState$delegate" = some (.heapRef 1) ∧
      tgsGetField? endSt.jvmHeap 1 "value" = some (.ext (.cellStateVal seed)) ∧
      tgsGetField? endSt.jvmHeap 1 "policy" = some (.ext (.mutationPolicy "referentialEqualityPolicy")) := by
  jvm_prove

theorem gameOfLifeGenealogy_getSeedCellState_equiv (seed cur : Nat) (gen : UInt32) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 GameOfLifeGenealogy_getSeedCellState_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkGenealogyHeap seed cur gen)) =
        some (.ext (.cellStateVal seed), endSt) := by
  jvm_prove

theorem gameOfLifeGenealogy_getGenerationsPerStep_equiv (seed cur : Nat) (gen : UInt32) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 GameOfLifeGenealogy_getGenerationsPerStep_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkGenealogyHeap seed cur gen)) =
        some (.i32 gen, endSt) := by
  jvm_prove

theorem gameOfLifeGenealogy_getComputedCellState_equiv (seed cur : Nat) (gen : UInt32) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 25 GameOfLifeGenealogy_getComputedCellState_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkGenealogyHeap seed cur gen)) =
        some (.ext (.cellStateVal cur), endSt) := by
  jvm_prove

theorem gameOfLifeGenealogy_setComputedCellState_equiv
    (seed cur next : Nat) (gen : UInt32) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 30 GameOfLifeGenealogy_setComputedCellState_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .ext (.cellStateVal next))]
          hp (tgsMkGenealogyHeap seed cur gen)) =
        some (.unit, endSt) ∧
      tgsGetField? endSt.jvmHeap 1 "value" = some (.ext (.cellStateVal next)) := by
  jvm_prove

/-! ### 4. `TemporalGameOfLifeState$Companion` (3 programs) -/

theorem temporalGameOfLifeStateCompanion_init_equiv (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeState$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeState_Companion_init_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.unit, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateCompanion_getDefaultCellState_equiv (c : Nat) (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeState$Companion" []],
        statics := [
          ("com/alexvanyo/composelife/model/TemporalGameOfLifeState$Companion",
            "defaultCellState", .ext (.cellStateVal c))
        ] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeState_Companion_getDefaultCellState_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.ext (.cellStateVal c), endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateCompanion_clinit_equiv (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsHooks1 20 TemporalGameOfLifeState_Companion_clinit_prog
        (tgsInitJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/TemporalGameOfLifeState$Companion" "$$INSTANCE" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeState$Companion" []) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/TemporalGameOfLifeState$Companion" "defaultCellState" =
        some (.ext (.cellStateVal hp.emptyCellStateId)) := by
  jvm_prove

/-! ### 5. `TemporalGameOfLifeState$EvolutionStatus$Running` (9 programs) -/

theorem temporalGameOfLifeStateEvolutionStatusRunning_init_equiv (avg : Float) (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running" []] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 15 TemporalGameOfLifeState_EvolutionStatus_Running_init_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .f64 avg)] hp jh) =
        some (.unit, endSt) ∧
      tgsGetField? endSt.jvmHeap 0 "averageGenerationsPerSecond" = some (.f64 avg) := by
  jvm_prove

theorem temporalGameOfLifeStateEvolutionStatusRunning_getAverageGenerationsPerSecond_equiv
    (avg : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10
        TemporalGameOfLifeState_EvolutionStatus_Running_getAverageGenerationsPerSecond_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkRunningHeap avg)) =
        some (.f64 avg, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateEvolutionStatusRunning_component1_equiv
    (avg : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeState_EvolutionStatus_Running_component1_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkRunningHeap avg)) =
        some (.f64 avg, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateEvolutionStatusRunning_copy_equiv
    (origAvg newAvg : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsHooks1 15 TemporalGameOfLifeState_EvolutionStatus_Running_copy_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .f64 newAvg)] hp (tgsMkRunningHeap origAvg)) =
        some (.heapRef 1, endSt) ∧
      tgsGetField? endSt.jvmHeap 1 "averageGenerationsPerSecond" = some (.f64 newAvg) := by
  jvm_prove

theorem temporalGameOfLifeStateEvolutionStatusRunning_copy_default_equiv
    (origAvg newAvg : Float) (mask : UInt32) (hp : TgsHeap) :
    let expAvg := if (mask &&& 1) == 0 then newAvg else origAvg
    ∃ endSt,
      Jvm.runJvmRes tgsHooks2 20 TemporalGameOfLifeState_EvolutionStatus_Running_copy_default_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .f64 newAvg), (3, .i32 mask), (4, .null)]
          hp (tgsMkRunningHeap origAvg)) =
        some (.heapRef 1, endSt) ∧
      tgsGetField? endSt.jvmHeap 1 "averageGenerationsPerSecond" = some (.f64 expAvg) := by
  intro expAvg
  let jh0 := tgsMkRunningHeap origAvg
  have hCopy : ∀ (f : Nat) (locs : Nat → TgsVal),
      locs 0 = .heapRef 0 → locs 1 = .f64 expAvg →
      ∃ endSt,
        Jvm.runJvmRes tgsHooks2 (f + 4)
          TemporalGameOfLifeState_EvolutionStatus_Running_copy_default_prog ⟨7, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        tgsGetField? endSt.jvmHeap 1 "averageGenerationsPerSecond" = some (.f64 expAvg) := by
    intro f locs h0 h1
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h1]
    exact ⟨_, rfl, rfl⟩
  let locs0 :=
    (tgsInitJvmState [(0, .heapRef 0), (1, .f64 newAvg), (3, .i32 mask), (4, .null)] hp jh0).locals
  change ∃ endSt,
    Jvm.runJvmRes tgsHooks2 20
      TemporalGameOfLifeState_EvolutionStatus_Running_copy_default_prog ⟨0, [], locs0, jh0, hp⟩ = _ ∧ _
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_ifeq (b := ((mask &&& 1) == 0)) rfl rfl]
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 1) == 0))) (fun hm1 => ?_) (fun hm1 => ?_)
  · rw [hm1]; dsimp only
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    exact hCopy 9 _ (by rfl) (by simp [setLocal, expAvg, hm1])
  · rw [hm1]; dsimp only
    exact hCopy 12 locs0 (by rfl)
      (by simp [locs0, tgsInitJvmState, Jvm.initJvmState, List.foldl, setLocal, expAvg, hm1])

theorem temporalGameOfLifeStateEvolutionStatusRunning_toString_equiv (avg : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeState_EvolutionStatus_Running_toString_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkRunningHeap avg)) =
        some (.str ("Running(averageGenerationsPerSecond=" ++ hp.doubleStr avg ++ ")"), endSt) := by
  have h :
      ∃ endSt,
        Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeState_EvolutionStatus_Running_toString_prog
          (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkRunningHeap avg)) =
          some (.str ("Running(averageGenerationsPerSecond=" ++ (hp.doubleStr avg ++ ")")), endSt) := by
    jvm_prove
  simpa only [String.append_assoc] using h

theorem temporalGameOfLifeStateEvolutionStatusRunning_hashCode_equiv (avg : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeState_EvolutionStatus_Running_hashCode_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkRunningHeap avg)) =
        some (.i32 (Jvm.doubleHashCode avg), endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateEvolutionStatusRunning_equals_refl_equiv (avg : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeState_EvolutionStatus_Running_equals_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp (tgsMkRunningHeap avg)) =
        some (.i32 1, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateEvolutionStatusRunning_equals_null_equiv (avg : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 15 TemporalGameOfLifeState_EvolutionStatus_Running_equals_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .null)] hp (tgsMkRunningHeap avg)) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateEvolutionStatusRunning_equals_otherClass_equiv
    (avg : Float) (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running"
            [("averageGenerationsPerSecond", .f64 avg)],
          .instance "java/lang/Object" []
        ] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 15 TemporalGameOfLifeState_EvolutionStatus_Running_equals_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateEvolutionStatusRunning_equals_fields_equiv
    (d1 d2 : Float) (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running"
            [("averageGenerationsPerSecond", .f64 d1)],
          .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running"
            [("averageGenerationsPerSecond", .f64 d2)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 30 TemporalGameOfLifeState_EvolutionStatus_Running_equals_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 (if Jvm.doubleCompare d1 d2 == 0 then 1 else 0), endSt) := by
  intro jh
  refine Jvm.runJvmRes_exists_of_fast _ _ _ _ _ rfl ?_
  let locs2 := setLocal (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh).locals 2 (.heapRef 1)
  have h0to18 : ∀ k,
      Jvm.runJvmResFast tgsBaseHooks (k + 14)
        TemporalGameOfLifeState_EvolutionStatus_Running_equals_prog
        0 TemporalGameOfLifeState_EvolutionStatus_Running_equals_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
      Jvm.runJvmResFast tgsBaseHooks k
        TemporalGameOfLifeState_EvolutionStatus_Running_equals_prog 18
        (.ifeq 21 :: TemporalGameOfLifeState_EvolutionStatus_Running_equals_prog.drop 19)
        ⟨18, [.i32 (Jvm.doubleCompare d1 d2)], locs2, jh, hp⟩ := fun _ => by jvm_rfl
  rw [h0to18 16]
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (Jvm.doubleCompare d1 d2 == 0)))
    (fun hc => ?_) (fun hc => ?_)
  · rw [tgsRunJvmResFast_ifeq_i32, hc]; jvm_rfl
  · rw [tgsRunJvmResFast_ifeq_i32, hc]; jvm_rfl

theorem temporalGameOfLifeStateEvolutionStatusRunning_clinit_equiv (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 5 TemporalGameOfLifeState_EvolutionStatus_Running_clinit_prog
        (tgsInitJvmState [] hp {}) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### 6. `TemporalGameOfLifeStateImpl$Companion` (3 programs) -/

theorem temporalGameOfLifeStateImplCompanion_init_equiv (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeStateImpl_Companion_init_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.unit, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplCompanion_serializer_equiv (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeStateImpl_Companion_serializer_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.ext (.kSerializer "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Serializer"), endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplCompanion_init_1_equiv (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes tgsHooks1 10 TemporalGameOfLifeStateImpl_Companion_init_1_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .null)] hp jh) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### 7. `TemporalGameOfLifeStateImpl$Surrogate`, `$$serializer`, and `$Companion` (29 programs) -/

theorem temporalGameOfLifeStateImplSurrogate_init_equiv
    (c : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate" []] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 25 TemporalGameOfLifeStateImpl_Surrogate_init_prog
        (tgsInitJvmState
          [(0, .heapRef 0), (1, .ext (.cellStateVal c)), (2, .i32 run), (3, .i32 gen), (4, .f64 sps)]
          hp jh) =
        some (.unit, endSt) ∧
      tgsGetField? endSt.jvmHeap 0 "seedCellState" = some (.ext (.cellStateVal c)) ∧
      tgsGetField? endSt.jvmHeap 0 "isRunning" = some (.i32 (run &&& 1)) ∧
      tgsGetField? endSt.jvmHeap 0 "generationsPerStep" = some (.i32 gen) ∧
      tgsGetField? endSt.jvmHeap 0 "targetStepsPerSecond" = some (.f64 sps) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogate_getSeedCellState_equiv
    (c : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeStateImpl_Surrogate_getSeedCellState_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkSurrogateHeap c run gen sps)) =
        some (.ext (.cellStateVal c), endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogate_isRunning_equiv
    (c : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeStateImpl_Surrogate_isRunning_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkSurrogateHeap c run gen sps)) =
        some (.i32 run, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogate_getGenerationsPerStep_equiv
    (c : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeStateImpl_Surrogate_getGenerationsPerStep_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkSurrogateHeap c run gen sps)) =
        some (.i32 gen, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogate_getTargetStepsPerSecond_equiv
    (c : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeStateImpl_Surrogate_getTargetStepsPerSecond_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkSurrogateHeap c run gen sps)) =
        some (.f64 sps, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogate_component1_equiv
    (c : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeStateImpl_Surrogate_component1_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkSurrogateHeap c run gen sps)) =
        some (.ext (.cellStateVal c), endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogate_component2_equiv
    (c : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeStateImpl_Surrogate_component2_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkSurrogateHeap c run gen sps)) =
        some (.i32 run, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogate_component3_equiv
    (c : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeStateImpl_Surrogate_component3_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkSurrogateHeap c run gen sps)) =
        some (.i32 gen, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogate_component4_equiv
    (c : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeStateImpl_Surrogate_component4_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkSurrogateHeap c run gen sps)) =
        some (.f64 sps, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogate_copy_equiv
    (origC newC : Nat) (origR newR origG newG : UInt32) (origS newS : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsHooks1 25 TemporalGameOfLifeStateImpl_Surrogate_copy_prog
        (tgsInitJvmState
          [(0, .heapRef 0), (1, .ext (.cellStateVal newC)), (2, .i32 newR),
           (3, .i32 newG), (4, .f64 newS)]
          hp (tgsMkSurrogateHeap origC origR origG origS)) =
        some (.heapRef 1, endSt) ∧
      tgsGetField? endSt.jvmHeap 1 "seedCellState" = some (.ext (.cellStateVal newC)) ∧
      tgsGetField? endSt.jvmHeap 1 "isRunning" = some (.i32 (newR &&& 1)) ∧
      tgsGetField? endSt.jvmHeap 1 "generationsPerStep" = some (.i32 newG) ∧
      tgsGetField? endSt.jvmHeap 1 "targetStepsPerSecond" = some (.f64 newS) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogate_copy_default_equiv
    (origC newC : Nat) (origR newR origG newG : UInt32) (origS newS : Float)
    (mask : UInt32) (hp : TgsHeap) :
    let expC := if (mask &&& 1) == 0 then newC else origC
    let expR := if (mask &&& 2) == 0 then newR else origR
    let expG := if (mask &&& 4) == 0 then newG else origG
    let expS := if (mask &&& 8) == 0 then newS else origS
    ∃ endSt,
      Jvm.runJvmRes tgsHooks2 50 TemporalGameOfLifeStateImpl_Surrogate_copy_default_prog
        (tgsInitJvmState
          [(0, .heapRef 0), (1, .ext (.cellStateVal newC)), (2, .i32 newR),
           (3, .i32 newG), (4, .f64 newS), (6, .i32 mask), (7, .null)]
          hp (tgsMkSurrogateHeap origC origR origG origS)) =
        some (.heapRef 1, endSt) ∧
      tgsGetField? endSt.jvmHeap 1 "seedCellState" = some (.ext (.cellStateVal expC)) ∧
      tgsGetField? endSt.jvmHeap 1 "isRunning" = some (.i32 (expR &&& 1)) ∧
      tgsGetField? endSt.jvmHeap 1 "generationsPerStep" = some (.i32 expG) ∧
      tgsGetField? endSt.jvmHeap 1 "targetStepsPerSecond" = some (.f64 expS) := by
  intro expC expR expG expS
  let jh0 := tgsMkSurrogateHeap origC origR origG origS
  have hCopy : ∀ (f : Nat) (locs : Nat → TgsVal),
      locs 0 = .heapRef 0 → locs 1 = .ext (.cellStateVal expC) →
      locs 2 = .i32 expR → locs 3 = .i32 expG → locs 4 = .f64 expS →
      ∃ endSt,
        Jvm.runJvmRes tgsHooks2 (f + 7) TemporalGameOfLifeStateImpl_Surrogate_copy_default_prog
          ⟨28, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        tgsGetField? endSt.jvmHeap 1 "seedCellState" = some (.ext (.cellStateVal expC)) ∧
        tgsGetField? endSt.jvmHeap 1 "isRunning" = some (.i32 (expR &&& 1)) ∧
        tgsGetField? endSt.jvmHeap 1 "generationsPerStep" = some (.i32 expG) ∧
        tgsGetField? endSt.jvmHeap 1 "targetStepsPerSecond" = some (.f64 expS) := by
    intro f locs h0 h1 h2 h3 h4
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h1]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h2]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h3]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h4]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  have hAfter3 : ∀ (f : Nat) (locs : Nat → TgsVal),
      locs 0 = .heapRef 0 → locs 1 = .ext (.cellStateVal expC) →
      locs 2 = .i32 expR → locs 3 = .i32 expG → locs 4 = .f64 newS → locs 6 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes tgsHooks2 (f + 14) TemporalGameOfLifeStateImpl_Surrogate_copy_default_prog
          ⟨21, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        tgsGetField? endSt.jvmHeap 1 "seedCellState" = some (.ext (.cellStateVal expC)) ∧
        tgsGetField? endSt.jvmHeap 1 "isRunning" = some (.i32 (expR &&& 1)) ∧
        tgsGetField? endSt.jvmHeap 1 "generationsPerStep" = some (.i32 expG) ∧
        tgsGetField? endSt.jvmHeap 1 "targetStepsPerSecond" = some (.f64 expS) := by
    intro f locs h0 h1 h2 h3 h4 h6
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h6]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_ifeq (b := ((mask &&& 8) == 0)) rfl rfl]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 8) == 0))) (fun hm8 => ?_) (fun hm8 => ?_)
    · rw [hm8]; dsimp only
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      exact hCopy f _ (by simp [setLocal, h0]) (by simp [setLocal, h1])
        (by simp [setLocal, h2]) (by simp [setLocal, h3]) (by simp [setLocal, expS, hm8])
    · rw [hm8]; dsimp only
      exact hCopy (f + 3) locs h0 h1 h2 h3 (by simp [h4, expS, hm8])
  have hAfter2 : ∀ (f : Nat) (locs : Nat → TgsVal),
      locs 0 = .heapRef 0 → locs 1 = .ext (.cellStateVal expC) →
      locs 2 = .i32 expR → locs 3 = .i32 newG → locs 4 = .f64 newS → locs 6 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes tgsHooks2 (f + 21) TemporalGameOfLifeStateImpl_Surrogate_copy_default_prog
          ⟨14, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        tgsGetField? endSt.jvmHeap 1 "seedCellState" = some (.ext (.cellStateVal expC)) ∧
        tgsGetField? endSt.jvmHeap 1 "isRunning" = some (.i32 (expR &&& 1)) ∧
        tgsGetField? endSt.jvmHeap 1 "generationsPerStep" = some (.i32 expG) ∧
        tgsGetField? endSt.jvmHeap 1 "targetStepsPerSecond" = some (.f64 expS) := by
    intro f locs h0 h1 h2 h3 h4 h6
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h6]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_ifeq (b := ((mask &&& 4) == 0)) rfl rfl]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 4) == 0))) (fun hm4 => ?_) (fun hm4 => ?_)
    · rw [hm4]; dsimp only
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      exact hAfter3 f _ (by simp [setLocal, h0]) (by simp [setLocal, h1])
        (by simp [setLocal, h2]) (by simp [setLocal, expG, hm4])
        (by simp [setLocal, h4]) (by simp [setLocal, h6])
    · rw [hm4]; dsimp only
      exact hAfter3 (f + 3) locs h0 h1 h2 (by simp [h3, expG, hm4]) h4 h6
  have hAfter1 : ∀ (f : Nat) (locs : Nat → TgsVal),
      locs 0 = .heapRef 0 → locs 1 = .ext (.cellStateVal expC) →
      locs 2 = .i32 newR → locs 3 = .i32 newG → locs 4 = .f64 newS → locs 6 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes tgsHooks2 (f + 28) TemporalGameOfLifeStateImpl_Surrogate_copy_default_prog
          ⟨7, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        tgsGetField? endSt.jvmHeap 1 "seedCellState" = some (.ext (.cellStateVal expC)) ∧
        tgsGetField? endSt.jvmHeap 1 "isRunning" = some (.i32 (expR &&& 1)) ∧
        tgsGetField? endSt.jvmHeap 1 "generationsPerStep" = some (.i32 expG) ∧
        tgsGetField? endSt.jvmHeap 1 "targetStepsPerSecond" = some (.f64 expS) := by
    intro f locs h0 h1 h2 h3 h4 h6
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h6]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_ifeq (b := ((mask &&& 2) == 0)) rfl rfl]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 2) == 0))) (fun hm2 => ?_) (fun hm2 => ?_)
    · rw [hm2]; dsimp only
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      exact hAfter2 f _ (by simp [setLocal, h0]) (by simp [setLocal, h1])
        (by simp [setLocal, expR, hm2]) (by simp [setLocal, h3])
        (by simp [setLocal, h4]) (by simp [setLocal, h6])
    · rw [hm2]; dsimp only
      exact hAfter2 (f + 3) locs h0 h1 (by simp [h2, expR, hm2]) h3 h4 h6
  let locs0 :=
    (tgsInitJvmState
      [(0, .heapRef 0), (1, .ext (.cellStateVal newC)), (2, .i32 newR),
       (3, .i32 newG), (4, .f64 newS), (6, .i32 mask), (7, .null)] hp jh0).locals
  change ∃ endSt,
    Jvm.runJvmRes tgsHooks2 50 TemporalGameOfLifeStateImpl_Surrogate_copy_default_prog
      ⟨0, [], locs0, jh0, hp⟩ = _ ∧ _
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_ifeq (b := ((mask &&& 1) == 0)) rfl rfl]
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 1) == 0))) (fun hm1 => ?_) (fun hm1 => ?_)
  · rw [hm1]; dsimp only
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    exact hAfter1 15 _ (by rfl) (by simp [setLocal, expC, hm1]) (by rfl) (by rfl) (by rfl) (by rfl)
  · rw [hm1]; dsimp only
    exact hAfter1 18 locs0 (by rfl)
      (by simp [locs0, tgsInitJvmState, Jvm.initJvmState, List.foldl, setLocal, expC, hm1])
      (by rfl) (by rfl) (by rfl) (by rfl)

theorem temporalGameOfLifeStateImplSurrogate_toString_equiv
    (c : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 20 TemporalGameOfLifeStateImpl_Surrogate_toString_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkSurrogateHeap c run gen sps)) =
        some (.str ("Surrogate(seedCellState=" ++ hp.cellStateStr c ++
          ", isRunning=" ++ (if run != 0 then "true" else "false") ++
          ", generationsPerStep=" ++ Jvm.i32ToDecimalString gen ++
          ", targetStepsPerSecond=" ++ hp.doubleStr sps ++ ")"), endSt) := by
  have h :
      ∃ endSt,
        Jvm.runJvmRes tgsBaseHooks 20 TemporalGameOfLifeStateImpl_Surrogate_toString_prog
          (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkSurrogateHeap c run gen sps)) =
          some (.str ("Surrogate(seedCellState=" ++ (hp.cellStateStr c ++
            (", isRunning=" ++ ((if run != 0 then "true" else "false") ++
              (", generationsPerStep=" ++ (Jvm.i32ToDecimalString gen ++
                (", targetStepsPerSecond=" ++ (hp.doubleStr sps ++ ")")))))))), endSt) := by
    jvm_prove
  simpa only [String.append_assoc] using h

theorem temporalGameOfLifeStateImplSurrogate_hashCode_equiv
    (c : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 40 TemporalGameOfLifeStateImpl_Surrogate_hashCode_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkSurrogateHeap c run gen sps)) =
        some (.i32 ((((hp.cellStateHash c * 31 + (if run != 0 then 1231 else 1237)) * 31) + gen) * 31 +
          Jvm.doubleHashCode sps), endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogate_equals_refl_equiv
    (c : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeStateImpl_Surrogate_equals_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp (tgsMkSurrogateHeap c run gen sps)) =
        some (.i32 1, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogate_equals_null_equiv
    (c : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 15 TemporalGameOfLifeStateImpl_Surrogate_equals_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .null)] hp (tgsMkSurrogateHeap c run gen sps)) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogate_equals_otherClass_equiv
    (c : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate"
            [("targetStepsPerSecond", .f64 sps), ("generationsPerStep", .i32 gen),
             ("isRunning", .i32 run), ("seedCellState", .ext (.cellStateVal c))],
          .instance "java/lang/Object" []
        ] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 15 TemporalGameOfLifeStateImpl_Surrogate_equals_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogate_equals_fields_equiv
    (c1 c2 : Nat) (r1 r2 g1 g2 : UInt32) (s1 s2 : Float) (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate"
            [("targetStepsPerSecond", .f64 s1), ("generationsPerStep", .i32 g1),
             ("isRunning", .i32 r1), ("seedCellState", .ext (.cellStateVal c1))],
          .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate"
            [("targetStepsPerSecond", .f64 s2), ("generationsPerStep", .i32 g2),
             ("isRunning", .i32 r2), ("seedCellState", .ext (.cellStateVal c2))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 55 TemporalGameOfLifeStateImpl_Surrogate_equals_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 (if c1 == c2 && r1 == r2 && g1 == g2 && (Jvm.doubleCompare s1 s2 == 0) then 1 else 0), endSt) := by
  intro jh
  refine Jvm.runJvmRes_exists_of_fast _ _ _ _ _ rfl ?_
  let locs2 := setLocal (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh).locals 2 (.heapRef 1)
  have h0to17 : ∀ k,
      Jvm.runJvmResFast tgsBaseHooks (k + 13) TemporalGameOfLifeStateImpl_Surrogate_equals_prog
        0 TemporalGameOfLifeStateImpl_Surrogate_equals_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
      Jvm.runJvmResFast tgsBaseHooks k TemporalGameOfLifeStateImpl_Surrogate_equals_prog 17
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
          TemporalGameOfLifeStateImpl_Surrogate_equals_prog.drop 18)
        ⟨17, [.ext (.cellStateVal c2), .ext (.cellStateVal c1)], locs2, jh, hp⟩ := fun _ => by jvm_rfl
  rw [h0to17 42]
  rw [Jvm.runJvmResFast_step_of_stepInstr tgsBaseHooks rfl (by simp)
    (Jvm.stepInstr_areEqual tgsBaseHooks (a := .ext (.cellStateVal c1)) (b := .ext (.cellStateVal c2))
      (tgsBeqExt_cellState_self c1) (tgsBeqExt_cellState_self c2)) rfl]
  have hCEq : Jvm.JvmVal.beqVal tgsBaseHooks.beqExt (.ext (.cellStateVal c1)) (.ext (.cellStateVal c2)) = (c1 == c2) := rfl
  rw [hCEq]
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (c1 == c2))) (fun hc => ?_) (fun hc => ?_)
  · rw [hc]; simp only [Bool.false_and]; jvm_rfl
  · rw [hc]; simp only [Bool.true_and]
    have h18to25 : ∀ k,
        Jvm.runJvmResFast tgsBaseHooks (k + 5) TemporalGameOfLifeStateImpl_Surrogate_equals_prog 18
          (TemporalGameOfLifeStateImpl_Surrogate_equals_prog.drop 18)
          ⟨18, [.bool true], locs2, jh, hp⟩ =
        Jvm.runJvmResFast tgsBaseHooks k TemporalGameOfLifeStateImpl_Surrogate_equals_prog 25
          (.if_icmpeq 28 :: TemporalGameOfLifeStateImpl_Surrogate_equals_prog.drop 26)
          ⟨25, [.i32 r2, .i32 r1], locs2, jh, hp⟩ := fun _ => by jvm_rfl
    rw [h18to25 36]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (r1 == r2))) (fun hr => ?_) (fun hr => ?_)
    · rw [hr]; simp only [Bool.false_and]
      rw [tgsRunJvmResFast_if_icmpeq]; rw [hr]; jvm_rfl
    · rw [hr]; simp only [Bool.true_and]
      rw [tgsRunJvmResFast_if_icmpeq]; rw [hr]; simp only [ite_true]
      have h28to32 : ∀ k,
          Jvm.runJvmResFast tgsBaseHooks (k + 4) TemporalGameOfLifeStateImpl_Surrogate_equals_prog 28
            (TemporalGameOfLifeStateImpl_Surrogate_equals_prog.drop 28)
            ⟨28, [], locs2, jh, hp⟩ =
          Jvm.runJvmResFast tgsBaseHooks k TemporalGameOfLifeStateImpl_Surrogate_equals_prog 32
            (.if_icmpeq 35 :: TemporalGameOfLifeStateImpl_Surrogate_equals_prog.drop 33)
            ⟨32, [.i32 g2, .i32 g1], locs2, jh, hp⟩ := fun _ => by jvm_rfl
      rw [h28to32 31]
      refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (g1 == g2))) (fun hg => ?_) (fun hg => ?_)
      · rw [hg]; simp only [Bool.false_and]
        rw [tgsRunJvmResFast_if_icmpeq]; rw [hg]; jvm_rfl
      · rw [hg]; simp only [Bool.true_and]
        rw [tgsRunJvmResFast_if_icmpeq]; rw [hg]; simp only [ite_true]
        have h35to40 : ∀ k,
            Jvm.runJvmResFast tgsBaseHooks (k + 5) TemporalGameOfLifeStateImpl_Surrogate_equals_prog 35
              (TemporalGameOfLifeStateImpl_Surrogate_equals_prog.drop 35)
              ⟨35, [], locs2, jh, hp⟩ =
            Jvm.runJvmResFast tgsBaseHooks k TemporalGameOfLifeStateImpl_Surrogate_equals_prog 40
              (.ifeq 43 :: TemporalGameOfLifeStateImpl_Surrogate_equals_prog.drop 41)
              ⟨40, [.i32 (Jvm.doubleCompare s1 s2)], locs2, jh, hp⟩ := fun _ => by jvm_rfl
        rw [h35to40 25]
        refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (Jvm.doubleCompare s1 s2 == 0)))
          (fun hs => ?_) (fun hs => ?_)
        · rw [tgsRunJvmResFast_ifeq_i32, hs]; jvm_rfl
        · rw [tgsRunJvmResFast_ifeq_i32, hs]; jvm_rfl

theorem temporalGameOfLifeStateImplSurrogate_writeSelf_equiv
    (c encId : Nat) (run gen : UInt32) (sps : Float) (descName : String) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 40 TemporalGameOfLifeStateImpl_Surrogate_write_Self_ComposeLife_algorithm_prog
        (tgsInitJvmState
          [(0, .heapRef 1), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))]
          hp (tgsMkSurrogateSerHeap c run gen sps descName)) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .doubleElem encId descName 3 sps ::
        .intElem encId descName 2 gen ::
        .boolElem encId descName 1 (run != 0) ::
        .serializable encId descName 0 "com/alexvanyo/composelife/model/JsonCellStateSerialization"
          (.ext (.cellStateVal c)) ::
        hp.encodedElems := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogate_init_1_equiv
    (seen : UInt32) (hseen : (15 &&& seen) == 15)
    (c : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate" []] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 30 TemporalGameOfLifeStateImpl_Surrogate_init_1_prog
        (tgsInitJvmState
          [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.cellStateVal c)),
           (3, .i32 run), (4, .i32 gen), (5, .f64 sps), (7, .null)]
          hp jh) =
        some (.unit, endSt) ∧
      tgsGetField? endSt.jvmHeap 0 "seedCellState" = some (.ext (.cellStateVal c)) ∧
      tgsGetField? endSt.jvmHeap 0 "isRunning" = some (.i32 (run &&& 1)) ∧
      tgsGetField? endSt.jvmHeap 0 "generationsPerStep" = some (.i32 gen) ∧
      tgsGetField? endSt.jvmHeap 0 "targetStepsPerSecond" = some (.f64 sps) := by
  intro jh
  have hEq : (15 == (15 &&& seen)) = true := by
    have h15 : (15 &&& seen) = 15 := beq_iff_eq.mp hseen
    rw [h15]; rfl
  let locs :=
    (tgsInitJvmState
      [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.cellStateVal c)),
       (3, .i32 run), (4, .i32 gen), (5, .f64 sps), (7, .null)]
      hp jh).locals
  change ∃ endSt,
    Jvm.runJvmRes tgsBaseHooks 30 TemporalGameOfLifeStateImpl_Surrogate_init_1_prog ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_if_icmpeq rfl]
  rw [hEq]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem temporalGameOfLifeStateImplSurrogate_init_1_missingField_traps
    (seen : UInt32) (hbad : (15 == (15 &&& seen)) = false)
    (c : Nat) (run gen : UInt32) (sps : Float) (descName : String) (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate" []],
        statics := [
          ("com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer",
            "descriptor", .ext (.serialDescriptor descName))
        ] }
    Jvm.runJvmRes tgsHooks1 30 TemporalGameOfLifeStateImpl_Surrogate_init_1_prog
      (tgsInitJvmState
        [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.cellStateVal c)),
         (3, .i32 run), (4, .i32 gen), (5, .f64 sps), (7, .null)]
        hp jh) = none := by
  intro jh
  let locs :=
    (tgsInitJvmState
      [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.cellStateVal c)),
       (3, .i32 run), (4, .i32 gen), (5, .f64 sps), (7, .null)]
      hp jh).locals
  change Jvm.runJvmRes tgsHooks1 30 TemporalGameOfLifeStateImpl_Surrogate_init_1_prog ⟨0, [], locs, jh, hp⟩ = none
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_if_icmpeq rfl]
  rw [hbad]
  rfl

theorem temporalGameOfLifeStateImplSurrogate_clinit_equiv (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsHooks2 20 TemporalGameOfLifeStateImpl_Surrogate_clinit_prog
        (tgsInitJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate" "Companion" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$Companion" []) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogateSerializer_init_equiv (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer" []] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeStateImpl_Surrogate__serializer_init_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.unit, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogateSerializer_serialize_equiv
    (c encId : Nat) (run gen : UInt32) (sps : Float) (descName : String) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsHooks2 35 TemporalGameOfLifeStateImpl_Surrogate__serializer_serialize_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 1)]
          hp (tgsMkSurrogateSerHeap c run gen sps descName)) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId descName ::
        .doubleElem encId descName 3 sps ::
        .intElem encId descName 2 gen ::
        .boolElem encId descName 1 (run != 0) ::
        .serializable encId descName 0 "com/alexvanyo/composelife/model/JsonCellStateSerialization"
          (.ext (.cellStateVal c)) ::
        .beginStructure encId descName ::
        hp.encodedElems := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogateSerializer_deserialize_seq_equiv
    (c decId : Nat) (run gen : UInt32) (sps : Float) (descName : String) (hp : TgsHeap) :
    let hp0 : TgsHeap :=
      { hp with
        decodeSeq := true
        decodeSerializable := fun _ _ => .ext (.cellStateVal c)
        decodeBool := fun _ => run
        decodeInt := fun _ => gen
        decodeDouble := fun _ => sps }
    ∃ endSt,
      Jvm.runJvmRes tgsHooks1 100 TemporalGameOfLifeStateImpl_Surrogate__serializer_deserialize_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (tgsMkSurrogateSerHeap 0 0 0 0.0 descName)) =
        some (.heapRef 2, endSt) ∧
      tgsGetField? endSt.jvmHeap 2 "seedCellState" = some (.ext (.cellStateVal c)) ∧
      tgsGetField? endSt.jvmHeap 2 "isRunning" = some (.i32 (run &&& 1)) ∧
      tgsGetField? endSt.jvmHeap 2 "generationsPerStep" = some (.i32 gen) ∧
      tgsGetField? endSt.jvmHeap 2 "targetStepsPerSecond" = some (.f64 sps) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ descName) :: ("begin:" ++ descName) :: hp.decoderEvents := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogateSerializer_deserialize_loop_equiv
    (c decId : Nat) (run gen : UInt32) (sps : Float) (descName : String) (hp : TgsHeap) :
    let hp0 : TgsHeap :=
      { hp with
        decodeSeq := false
        decodeIndices := [3, 1, 0, 2, 0xFFFFFFFF]
        decodeSerializable := fun _ _ => .ext (.cellStateVal c)
        decodeBool := fun _ => run
        decodeInt := fun _ => gen
        decodeDouble := fun _ => sps }
    ∃ endSt,
      Jvm.runJvmRes tgsHooks1 150 TemporalGameOfLifeStateImpl_Surrogate__serializer_deserialize_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (tgsMkSurrogateSerHeap 0 0 0 0.0 descName)) =
        some (.heapRef 2, endSt) ∧
      tgsGetField? endSt.jvmHeap 2 "seedCellState" = some (.ext (.cellStateVal c)) ∧
      tgsGetField? endSt.jvmHeap 2 "isRunning" = some (.i32 (run &&& 1)) ∧
      tgsGetField? endSt.jvmHeap 2 "generationsPerStep" = some (.i32 gen) ∧
      tgsGetField? endSt.jvmHeap 2 "targetStepsPerSecond" = some (.f64 sps) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ descName) :: ("begin:" ++ descName) :: hp.decoderEvents := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogateSerializer_deserialize_unknownField_throws
    (decId : Nat) (descName : String) (badIdx : UInt32) (tail : List UInt32) (hp : TgsHeap)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) (h1 : badIdx ≠ 1) (h2 : badIdx ≠ 2) (h3 : badIdx ≠ 3) :
    let hp0 : TgsHeap :=
      { hp with decodeSeq := false, decodeIndices := badIdx :: tail }
    ∃ endSt,
      Jvm.runJvmResWithHandlers tgsHooks1 [] (fun _ _ => none) 60
        TemporalGameOfLifeStateImpl_Surrogate__serializer_deserialize_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (tgsMkSurrogateSerHeap 0 0 0 0.0 descName)) =
        some (.thrown (.heapRef 2), endSt) ∧
      endSt.jvmHeap.get? 2 =
        some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)]) := by
  intro hp0
  let jh0 := tgsMkSurrogateSerHeap 0 0 0 0.0 descName
  let locs72 :=
    setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      (tgsInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0 jh0).locals
      2 (.ext (.serialDescriptor descName)))
      3 (.i32 1)) 5 (.i32 0)) 6 .null) 7 (.i32 0)) 8 (.i32 0)) 9 (.f64 0.0))
      11 (.ext (.compositeDecoder decId))) 4 (.i32 badIdx)
  let hp72 : TgsHeap :=
    { hp0 with decodeIndices := tail, decoderEvents := ("begin:" ++ descName) :: hp.decoderEvents }
  refine Jvm.runJvmResWithHandlers_exists_of_proj tgsHooks1 [] (fun _ _ => none) 60
    TemporalGameOfLifeStateImpl_Surrogate__serializer_deserialize_prog _ (.thrown (.heapRef 2))
    (fun st => st.jvmHeap.get? 2)
    (some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)])) rfl ?_
  have h0to72 : ∀ k,
      Jvm.runJvmResWithHandlersFast tgsHooks1 [] (fun _ _ => none) (k + 31)
        TemporalGameOfLifeStateImpl_Surrogate__serializer_deserialize_prog 0
        TemporalGameOfLifeStateImpl_Surrogate__serializer_deserialize_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0 jh0) =
      Jvm.runJvmResWithHandlersFast tgsHooks1 [] (fun _ _ => none) k
        TemporalGameOfLifeStateImpl_Surrogate__serializer_deserialize_prog 72
        (.tableswitch (-1) [73, 76, 90, 100, 110] 120 ::
          TemporalGameOfLifeStateImpl_Surrogate__serializer_deserialize_prog.drop 73)
        ⟨72, [.i32 badIdx], locs72, jh0, hp72⟩ := fun _ => by jvm_rfl
  rw [h0to72 29]
  rw [tgsRunWithHandlersFast_tableswitch (tgsTableswitchTarget_surrogate_unknown badIdx hneg h0 h1 h2 h3)]
  jvm_rfl

theorem temporalGameOfLifeStateImplSurrogateSerializer_getDescriptor_equiv
    (c : Nat) (run gen : UInt32) (sps : Float) (descName : String) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeStateImpl_Surrogate__serializer_getDescriptor_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp (tgsMkSurrogateSerHeap c run gen sps descName)) =
        some (.ext (.serialDescriptor descName), endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogateSerializer_childSerializers_equiv (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer" []] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 30 TemporalGameOfLifeStateImpl_Surrogate__serializer_childSerializers_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.kSerializer "com/alexvanyo/composelife/model/JsonCellStateSerialization"),
            .ext (.kSerializer "kotlinx/serialization/internal/BooleanSerializer"),
            .ext (.kSerializer "kotlinx/serialization/internal/IntSerializer"),
            .ext (.kSerializer "kotlinx/serialization/internal/DoubleSerializer")]) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogateSerializer_typeParametersSerializers_equiv (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer" []] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10
        TemporalGameOfLifeStateImpl_Surrogate__serializer_typeParametersSerializers_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.objArray "kotlinx/serialization/KSerializer" #[]) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogateSerializer_serialize_1_equiv
    (c encId : Nat) (run gen : UInt32) (sps : Float) (descName : String) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsHooks3 15 TemporalGameOfLifeStateImpl_Surrogate__serializer_serialize_1_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 1)]
          hp (tgsMkSurrogateSerHeap c run gen sps descName)) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId descName ::
        .doubleElem encId descName 3 sps ::
        .intElem encId descName 2 gen ::
        .boolElem encId descName 1 (run != 0) ::
        .serializable encId descName 0 "com/alexvanyo/composelife/model/JsonCellStateSerialization"
          (.ext (.cellStateVal c)) ::
        .beginStructure encId descName ::
        hp.encodedElems := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogateSerializer_deserialize_1_equiv
    (c decId : Nat) (run gen : UInt32) (sps : Float) (descName : String) (hp : TgsHeap) :
    let hp0 : TgsHeap :=
      { hp with
        decodeSeq := true
        decodeSerializable := fun _ _ => .ext (.cellStateVal c)
        decodeBool := fun _ => run
        decodeInt := fun _ => gen
        decodeDouble := fun _ => sps }
    ∃ endSt,
      Jvm.runJvmRes tgsHooks3 15 TemporalGameOfLifeStateImpl_Surrogate__serializer_deserialize_1_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (tgsMkSurrogateSerHeap 0 0 0 0.0 descName)) =
        some (.heapRef 2, endSt) ∧
      tgsGetField? endSt.jvmHeap 2 "seedCellState" = some (.ext (.cellStateVal c)) ∧
      tgsGetField? endSt.jvmHeap 2 "isRunning" = some (.i32 (run &&& 1)) ∧
      tgsGetField? endSt.jvmHeap 2 "generationsPerStep" = some (.i32 gen) ∧
      tgsGetField? endSt.jvmHeap 2 "targetStepsPerSecond" = some (.f64 sps) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ descName) :: ("begin:" ++ descName) :: hp.decoderEvents := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogateSerializer_clinit_equiv (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsHooks1 45 TemporalGameOfLifeStateImpl_Surrogate__serializer_clinit_prog
        (tgsInitJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer" "INSTANCE" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer" []) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer" "descriptor" =
        some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:targetStepsPerSecond", .bool false),
           ("elem:generationsPerStep", .bool false),
           ("elem:isRunning", .bool false),
           ("elem:seedCellState", .bool false),
           ("serialName", .str "TemporalGameOfLifeStateImpl"),
           ("generatedSerializer", .heapRef 0),
           ("elementsCount", .i32 4)]) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogateCompanion_init_equiv (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeStateImpl_Surrogate_Companion_init_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.unit, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogateCompanion_serializer_equiv (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$Companion" [],
          .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer" []
        ],
        statics := [
          ("com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$$serializer",
            "INSTANCE", .heapRef 1)
        ] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 10 TemporalGameOfLifeStateImpl_Surrogate_Companion_serializer_prog
        (tgsInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.heapRef 1, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImplSurrogateCompanion_init_1_equiv (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes tgsHooks1 10 TemporalGameOfLifeStateImpl_Surrogate_Companion_init_1_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .null)] hp jh) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### 8. `TemporalGameOfLifeStateKt` (6 programs) -/

theorem temporalGameOfLifeStateKt_isRunning_paused_equiv (sid : Nat) (hp : TgsHeap) :
    let hp0 : TgsHeap := { hp with statusOf := fun _ => .ext .pausedStatus }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 20 TemporalGameOfLifeStateKt_isRunning_prog
        (tgsInitJvmState [(0, .ext (.temporalStateVal sid))] hp0 {}) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateKt_isRunning_running_equiv (sid : Nat) (avg : Float) (hp : TgsHeap) :
    let hp0 : TgsHeap := { hp with statusOf := fun _ => .heapRef 0 }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 25 TemporalGameOfLifeStateKt_isRunning_prog
        (tgsInitJvmState [(0, .ext (.temporalStateVal sid))] hp0 (tgsMkRunningHeap avg)) =
        some (.i32 1, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateKt_isRunning_unknown_throws (sid : Nat) (hp : TgsHeap) :
    let hp0 : TgsHeap := { hp with statusOf := fun _ => .ext .otherStatus }
    let throwNoWhen : Jvm.JvmThrowHook TgsExt TgsHeap := fun st instr =>
      match instr with
      | .invokestatic "kotlin/internal/ThrowNoWhenBranchMatchedExceptionKt"
          "throwNoWhenBranchMatchedException" "(Ljava/lang/Object;)Ljava/lang/Void;" =>
        let (exAddr, jh') := st.jvmHeap.alloc (.instance "kotlin/NoWhenBranchMatchedException" [])
        some (.heapRef exAddr, jh', st.heap)
      | _ => none
    ∃ endSt,
      Jvm.runJvmResWithHandlers tgsBaseHooks [] throwNoWhen 30
        TemporalGameOfLifeStateKt_isRunning_prog
        (tgsInitJvmState [(0, .ext (.temporalStateVal sid))] hp0 {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance "kotlin/NoWhenBranchMatchedException" []) := by
  jvm_prove

theorem temporalGameOfLifeStateKt_temporalGameOfLifeState_equiv
    (seed : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 20 TemporalGameOfLifeStateKt_TemporalGameOfLifeState_prog
        (tgsInitJvmState
          [(0, .ext (.cellStateVal seed)), (1, .i32 run), (2, .i32 gen), (3, .f64 sps)]
          hp {}) =
        some (.heapRef 0, endSt) ∧
      tgsGetField? endSt.jvmHeap 0 "seedCellState" = some (.ext (.cellStateVal seed)) ∧
      tgsGetField? endSt.jvmHeap 0 "isRunning" = some (.i32 run) ∧
      tgsGetField? endSt.jvmHeap 0 "generationsPerStep" = some (.i32 gen) ∧
      tgsGetField? endSt.jvmHeap 0 "targetStepsPerSecond" = some (.f64 sps) := by
  jvm_prove

theorem temporalGameOfLifeStateKt_temporalGameOfLifeState_default_equiv
    (defSeed seed : Nat) (run gen : UInt32) (sps : Float) (mask : UInt32) (hp : TgsHeap) :
    let expSeed := if (mask &&& 1) == 0 then seed else defSeed
    let expRun : UInt32 := if (mask &&& 2) == 0 then run else 1
    let expGen : UInt32 := if (mask &&& 4) == 0 then gen else 1
    let expSps : Float := if (mask &&& 8) == 0 then sps else Float.ofBits 4633641066610819072
    let jh0 : Jvm.JvmHeap TgsExt :=
      { statics := [
          ("com/alexvanyo/composelife/model/TemporalGameOfLifeState$Companion",
            "defaultCellState", .ext (.cellStateVal defSeed))
        ] }
    ∃ endSt,
      Jvm.runJvmRes tgsHooks2 50 TemporalGameOfLifeStateKt_TemporalGameOfLifeState_default_prog
        (tgsInitJvmState
          [(0, .ext (.cellStateVal seed)), (1, .i32 run), (2, .i32 gen), (3, .f64 sps),
           (5, .i32 mask), (6, .null)]
          hp jh0) =
        some (.heapRef 0, endSt) ∧
      tgsGetField? endSt.jvmHeap 0 "seedCellState" = some (.ext (.cellStateVal expSeed)) ∧
      tgsGetField? endSt.jvmHeap 0 "isRunning" = some (.i32 expRun) ∧
      tgsGetField? endSt.jvmHeap 0 "generationsPerStep" = some (.i32 expGen) ∧
      tgsGetField? endSt.jvmHeap 0 "targetStepsPerSecond" = some (.f64 expSps) := by
  intro expSeed expRun expGen expSps jh0
  have hCall : ∀ (f : Nat) (locs : Nat → TgsVal),
      locs 0 = .ext (.cellStateVal expSeed) → locs 1 = .i32 expRun →
      locs 2 = .i32 expGen → locs 3 = .f64 expSps →
      ∃ endSt,
        Jvm.runJvmRes tgsHooks2 (f + 6) TemporalGameOfLifeStateKt_TemporalGameOfLifeState_default_prog
          ⟨25, [], locs, jh0, hp⟩ =
          some (.heapRef 0, endSt) ∧
        tgsGetField? endSt.jvmHeap 0 "seedCellState" = some (.ext (.cellStateVal expSeed)) ∧
        tgsGetField? endSt.jvmHeap 0 "isRunning" = some (.i32 expRun) ∧
        tgsGetField? endSt.jvmHeap 0 "generationsPerStep" = some (.i32 expGen) ∧
        tgsGetField? endSt.jvmHeap 0 "targetStepsPerSecond" = some (.f64 expSps) := by
    intro f locs h0 h1 h2 h3
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h1]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h2]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h3]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  have hAfter4 : ∀ (f : Nat) (locs : Nat → TgsVal),
      locs 0 = .ext (.cellStateVal expSeed) → locs 1 = .i32 expRun →
      locs 2 = .i32 expGen → locs 3 = .f64 sps → locs 5 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes tgsHooks2 (f + 12) TemporalGameOfLifeStateKt_TemporalGameOfLifeState_default_prog
          ⟨19, [], locs, jh0, hp⟩ =
          some (.heapRef 0, endSt) ∧
        tgsGetField? endSt.jvmHeap 0 "seedCellState" = some (.ext (.cellStateVal expSeed)) ∧
        tgsGetField? endSt.jvmHeap 0 "isRunning" = some (.i32 expRun) ∧
        tgsGetField? endSt.jvmHeap 0 "generationsPerStep" = some (.i32 expGen) ∧
        tgsGetField? endSt.jvmHeap 0 "targetStepsPerSecond" = some (.f64 expSps) := by
    intro f locs h0 h1 h2 h3 h5
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h5]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_ifeq (b := ((mask &&& 8) == 0)) rfl rfl]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 8) == 0))) (fun hm8 => ?_) (fun hm8 => ?_)
    · rw [hm8]; dsimp only
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      exact hCall f _ (by simp [setLocal, h0]) (by simp [setLocal, h1])
        (by simp [setLocal, h2]) (by simp [setLocal, expSps, hm8])
    · rw [hm8]; dsimp only
      exact hCall (f + 2) locs h0 h1 h2 (by simp [h3, expSps, hm8])
  have hAfter2 : ∀ (f : Nat) (locs : Nat → TgsVal),
      locs 0 = .ext (.cellStateVal expSeed) → locs 1 = .i32 expRun →
      locs 2 = .i32 gen → locs 3 = .f64 sps → locs 5 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes tgsHooks2 (f + 18) TemporalGameOfLifeStateKt_TemporalGameOfLifeState_default_prog
          ⟨13, [], locs, jh0, hp⟩ =
          some (.heapRef 0, endSt) ∧
        tgsGetField? endSt.jvmHeap 0 "seedCellState" = some (.ext (.cellStateVal expSeed)) ∧
        tgsGetField? endSt.jvmHeap 0 "isRunning" = some (.i32 expRun) ∧
        tgsGetField? endSt.jvmHeap 0 "generationsPerStep" = some (.i32 expGen) ∧
        tgsGetField? endSt.jvmHeap 0 "targetStepsPerSecond" = some (.f64 expSps) := by
    intro f locs h0 h1 h2 h3 h5
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h5]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_ifeq (b := ((mask &&& 4) == 0)) rfl rfl]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 4) == 0))) (fun hm4 => ?_) (fun hm4 => ?_)
    · rw [hm4]; dsimp only
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      exact hAfter4 f _ (by simp [setLocal, h0]) (by simp [setLocal, h1])
        (by simp [setLocal, expGen, hm4]) (by simp [setLocal, h3]) (by simp [setLocal, h5])
    · rw [hm4]; dsimp only
      exact hAfter4 (f + 2) locs h0 h1 (by simp [h2, expGen, hm4]) h3 h5
  have hAfter1 : ∀ (f : Nat) (locs : Nat → TgsVal),
      locs 0 = .ext (.cellStateVal expSeed) → locs 1 = .i32 run →
      locs 2 = .i32 gen → locs 3 = .f64 sps → locs 5 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes tgsHooks2 (f + 24) TemporalGameOfLifeStateKt_TemporalGameOfLifeState_default_prog
          ⟨7, [], locs, jh0, hp⟩ =
          some (.heapRef 0, endSt) ∧
        tgsGetField? endSt.jvmHeap 0 "seedCellState" = some (.ext (.cellStateVal expSeed)) ∧
        tgsGetField? endSt.jvmHeap 0 "isRunning" = some (.i32 expRun) ∧
        tgsGetField? endSt.jvmHeap 0 "generationsPerStep" = some (.i32 expGen) ∧
        tgsGetField? endSt.jvmHeap 0 "targetStepsPerSecond" = some (.f64 expSps) := by
    intro f locs h0 h1 h2 h3 h5
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h5]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_ifeq (b := ((mask &&& 2) == 0)) rfl rfl]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 2) == 0))) (fun hm2 => ?_) (fun hm2 => ?_)
    · rw [hm2]; dsimp only
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      exact hAfter2 f _ (by simp [setLocal, h0]) (by simp [setLocal, expRun, hm2])
        (by simp [setLocal, h2]) (by simp [setLocal, h3]) (by simp [setLocal, h5])
    · rw [hm2]; dsimp only
      exact hAfter2 (f + 2) locs h0 (by simp [h1, expRun, hm2]) h2 h3 h5
  let locs0 :=
    (tgsInitJvmState
      [(0, .ext (.cellStateVal seed)), (1, .i32 run), (2, .i32 gen), (3, .f64 sps),
       (5, .i32 mask), (6, .null)] hp jh0).locals
  change ∃ endSt,
    Jvm.runJvmRes tgsHooks2 50 TemporalGameOfLifeStateKt_TemporalGameOfLifeState_default_prog
      ⟨0, [], locs0, jh0, hp⟩ = _ ∧ _
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_ifeq (b := ((mask &&& 1) == 0)) rfl rfl]
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 1) == 0))) (fun hm1 => ?_) (fun hm1 => ?_)
  · rw [hm1]; dsimp only
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    exact hAfter1 19 _ (by simp [setLocal, expSeed, hm1]) (by rfl) (by rfl) (by rfl) (by rfl)
  · rw [hm1]; dsimp only
    exact hAfter1 22 locs0
      (by simp [locs0, tgsInitJvmState, Jvm.initJvmState, List.foldl, setLocal, expSeed, hm1])
      (by rfl) (by rfl) (by rfl) (by rfl)

theorem temporalGameOfLifeStateKt_rememberTemporalGameOfLifeState_lambda_0_0_equiv
    (seed : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 15
        TemporalGameOfLifeStateKt_rememberTemporalGameOfLifeState_lambda_0_0_prog
        (tgsInitJvmState
          [(0, .ext (.cellStateVal seed)), (1, .i32 run), (2, .i32 gen), (3, .f64 sps)]
          hp {}) =
        some (.heapRef 0, endSt) ∧
      tgsGetField? endSt.jvmHeap 0 "seedCellState" = some (.ext (.cellStateVal seed)) ∧
      tgsGetField? endSt.jvmHeap 0 "isRunning" = some (.i32 run) ∧
      tgsGetField? endSt.jvmHeap 0 "generationsPerStep" = some (.i32 gen) ∧
      tgsGetField? endSt.jvmHeap 0 "targetStepsPerSecond" = some (.f64 sps) := by
  jvm_prove

private def tgsRememberLambdaTarget : String :=
  "REF_invokeStatic com/alexvanyo/composelife/model/TemporalGameOfLifeStateKt.rememberTemporalGameOfLifeState$lambda$0$0:(Lcom/alexvanyo/composelife/model/CellState;ZID)Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;"

theorem temporalGameOfLifeStateKt_rememberTemporalGameOfLifeState_cacheMiss_equiv
    (defSeed seed cid : Nat) (run gen : UInt32) (sps : Float) (defaultMask : UInt32) (hp : TgsHeap) :
    let expSeed := if (defaultMask &&& 1) == 0 then seed else defSeed
    let expRun : UInt32 := if (defaultMask &&& 2) == 0 then run else 1
    let expGen : UInt32 := if (defaultMask &&& 4) == 0 then gen else 1
    let expSps : Float := if (defaultMask &&& 8) == 0 then sps else Float.ofBits 4633641066610819072
    let expFn : TgsVal := .ext (.lambdaFn0 tgsRememberLambdaTarget expSeed expRun expGen expSps)
    let hp0 : TgsHeap :=
      { hp with
        traceInProgress := false
        composerChangedObj := false
        composerChangedBool := false
        composerChangedInt := false
        composerChangedDouble := false
        composerRemembered := .ext .composerEmpty }
    let jh0 : Jvm.JvmHeap TgsExt :=
      { statics := [
          ("com/alexvanyo/composelife/model/TemporalGameOfLifeState$Companion",
            "defaultCellState", .ext (.cellStateVal defSeed))
        ] }
    ∃ endSt,
      Jvm.runJvmRes tgsHooks2 220 TemporalGameOfLifeStateKt_rememberTemporalGameOfLifeState_prog
        (tgsInitJvmState
          [(0, .ext (.cellStateVal seed)), (1, .i32 run), (2, .i32 gen), (3, .f64 sps),
           (5, .ext (.composer cid)), (6, .i32 0), (7, .i32 defaultMask)]
          hp0 jh0) =
        some (.heapRef 1, endSt) ∧
      tgsGetField? endSt.jvmHeap 1 "serializer" =
        some (.ext (.kSerializer "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Serializer")) ∧
      tgsGetField? endSt.jvmHeap 1 "initFn" = some expFn ∧
      endSt.heap.composerRemembered = expFn := by
  intro expSeed expRun expGen expSps expFn hp0 jh0
  let hp1 : TgsHeap := { hp0 with composeEvents := .markerStart cid 2190590833 :: hp.composeEvents }
  let locs29 :=
    (tgsInitJvmState
      [(0, .ext (.cellStateVal expSeed)), (1, .i32 expRun), (2, .i32 expGen), (3, .f64 expSps),
       (5, .ext (.composer cid)), (6, .i32 0), (7, .i32 defaultMask)] hp1 jh0).locals
  have hTail : ∀ (f : Nat),
      ∃ endSt,
        Jvm.runJvmRes tgsHooks2 (f + 160) TemporalGameOfLifeStateKt_rememberTemporalGameOfLifeState_prog
          ⟨29, [], locs29, jh0, hp1⟩ =
          some (.heapRef 1, endSt) ∧
        tgsGetField? endSt.jvmHeap 1 "serializer" =
          some (.ext (.kSerializer "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Serializer")) ∧
        tgsGetField? endSt.jvmHeap 1 "initFn" = some expFn ∧
        endSt.heap.composerRemembered = expFn := by
    intro f
    have hFast :
        (Jvm.runJvmResFast tgsHooks2 (f + 160)
          TemporalGameOfLifeStateKt_rememberTemporalGameOfLifeState_prog
          29 (TemporalGameOfLifeStateKt_rememberTemporalGameOfLifeState_prog.drop 29)
          ⟨29, [], locs29, jh0, hp1⟩).map
          (fun p => (p.1, tgsGetField? p.2.jvmHeap 1 "serializer",
            tgsGetField? p.2.jvmHeap 1 "initFn", p.2.heap.composerRemembered)) =
        some (.heapRef 1,
          some (.ext (.kSerializer "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Serializer")),
          some expFn, expFn) := by jvm_rfl
    cases hEq : Jvm.runJvmResFast tgsHooks2 (f + 160)
        TemporalGameOfLifeStateKt_rememberTemporalGameOfLifeState_prog
        29 (TemporalGameOfLifeStateKt_rememberTemporalGameOfLifeState_prog.drop 29)
        ⟨29, [], locs29, jh0, hp1⟩ with
    | none => rw [hEq] at hFast; cases hFast
    | some p =>
      rw [hEq] at hFast
      have hTuple := Option.some.inj hFast
      have hVal : p.1 = .heapRef 1 := congrArg Prod.fst hTuple
      have hRest1 := congrArg Prod.snd hTuple
      have hSer : tgsGetField? p.2.jvmHeap 1 "serializer" =
          some (.ext (.kSerializer "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Serializer")) :=
        congrArg Prod.fst hRest1
      have hRest2 := congrArg Prod.snd hRest1
      have hInit : tgsGetField? p.2.jvmHeap 1 "initFn" = some expFn := congrArg Prod.fst hRest2
      have hRem : p.2.heap.composerRemembered = expFn := congrArg Prod.snd hRest2
      have hRun := Jvm.runJvmRes_of_runJvmResFast _ _ _ 29 _ _ p rfl rfl hEq
      cases p with
      | mk retVal endSt =>
        dsimp only at hVal hSer hInit hRem
        rw [hVal] at hRun
        exact ⟨endSt, hRun, hSer, hInit, hRem⟩
  have hAfter4 : ∀ (f : Nat) (locs : Nat → TgsVal),
      (∀ i, i ≠ 3 → locs i = locs29 i) → locs 3 = .f64 sps →
      ∃ endSt,
        Jvm.runJvmRes tgsHooks2 (f + 166) TemporalGameOfLifeStateKt_rememberTemporalGameOfLifeState_prog
          ⟨23, [], locs, jh0, hp1⟩ =
          some (.heapRef 1, endSt) ∧
        tgsGetField? endSt.jvmHeap 1 "serializer" =
          some (.ext (.kSerializer "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Serializer")) ∧
        tgsGetField? endSt.jvmHeap 1 "initFn" = some expFn ∧
        endSt.heap.composerRemembered = expFn := by
    intro f locs hLocs h3
    have h7 : locs 7 = .i32 defaultMask := by
      rw [hLocs 7 (by decide)]
      rfl
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h7]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_ifeq (b := ((defaultMask &&& 8) == 0)) rfl rfl]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((defaultMask &&& 8) == 0))) (fun hm8 => ?_) (fun hm8 => ?_)
    · rw [hm8]; dsimp only
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      have hEqLocs : setLocal locs 3 (.f64 (Float.ofBits 4633641066610819072)) = locs29 := by
        funext i
        by_cases hi : i = 3
        · subst hi
          simp [locs29, tgsInitJvmState, Jvm.initJvmState, List.foldl, setLocal, expSps, hm8]
        · simp [setLocal, hi, hLocs i hi]
      rw [hEqLocs]
      exact hTail f
    · rw [hm8]; dsimp only
      have hEqLocs : locs = locs29 := by
        funext i
        by_cases hi : i = 3
        · subst hi
          simp [h3, locs29, tgsInitJvmState, Jvm.initJvmState, List.foldl, setLocal, expSps, hm8]
        · exact hLocs i hi
      rw [hEqLocs]
      exact hTail (f + 2)
  have hAfter2 : ∀ (f : Nat) (locs : Nat → TgsVal),
      (∀ i, i ≠ 2 → i ≠ 3 → locs i = locs29 i) → locs 2 = .i32 gen → locs 3 = .f64 sps →
      ∃ endSt,
        Jvm.runJvmRes tgsHooks2 (f + 172) TemporalGameOfLifeStateKt_rememberTemporalGameOfLifeState_prog
          ⟨17, [], locs, jh0, hp1⟩ =
          some (.heapRef 1, endSt) ∧
        tgsGetField? endSt.jvmHeap 1 "serializer" =
          some (.ext (.kSerializer "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Serializer")) ∧
        tgsGetField? endSt.jvmHeap 1 "initFn" = some expFn ∧
        endSt.heap.composerRemembered = expFn := by
    intro f locs hLocs h2 h3
    have h7 : locs 7 = .i32 defaultMask := by
      rw [hLocs 7 (by decide) (by decide)]
      rfl
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h7]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_ifeq (b := ((defaultMask &&& 4) == 0)) rfl rfl]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((defaultMask &&& 4) == 0))) (fun hm4 => ?_) (fun hm4 => ?_)
    · rw [hm4]; dsimp only
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      refine hAfter4 f _ (fun i hi3 => ?_) (by simp [setLocal, h3])
      by_cases hi2 : i = 2
      · subst hi2
        simp [locs29, tgsInitJvmState, Jvm.initJvmState, List.foldl, setLocal, expGen, hm4]
      · simp [setLocal, hi2, hLocs i hi2 hi3]
    · rw [hm4]; dsimp only
      refine hAfter4 (f + 2) locs (fun i hi3 => ?_) h3
      by_cases hi2 : i = 2
      · subst hi2
        simp [h2, locs29, tgsInitJvmState, Jvm.initJvmState, List.foldl, setLocal, expGen, hm4]
      · exact hLocs i hi2 hi3
  have hAfter1 : ∀ (f : Nat) (locs : Nat → TgsVal),
      (∀ i, i ≠ 1 → i ≠ 2 → i ≠ 3 → locs i = locs29 i) →
      locs 1 = .i32 run → locs 2 = .i32 gen → locs 3 = .f64 sps →
      ∃ endSt,
        Jvm.runJvmRes tgsHooks2 (f + 178) TemporalGameOfLifeStateKt_rememberTemporalGameOfLifeState_prog
          ⟨11, [], locs, jh0, hp1⟩ =
          some (.heapRef 1, endSt) ∧
        tgsGetField? endSt.jvmHeap 1 "serializer" =
          some (.ext (.kSerializer "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Serializer")) ∧
        tgsGetField? endSt.jvmHeap 1 "initFn" = some expFn ∧
        endSt.heap.composerRemembered = expFn := by
    intro f locs hLocs h1 h2 h3
    have h7 : locs 7 = .i32 defaultMask := by
      rw [hLocs 7 (by decide) (by decide) (by decide)]
      rfl
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h7]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_ifeq (b := ((defaultMask &&& 2) == 0)) rfl rfl]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((defaultMask &&& 2) == 0))) (fun hm2 => ?_) (fun hm2 => ?_)
    · rw [hm2]; dsimp only
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      rw [tgsRunJvmRes_step_inl rfl rfl rfl]
      refine hAfter2 f _ (fun i hi2 hi3 => ?_) (by simp [setLocal, h2]) (by simp [setLocal, h3])
      by_cases hi1 : i = 1
      · subst hi1
        simp [locs29, tgsInitJvmState, Jvm.initJvmState, List.foldl, setLocal, expRun, hm2]
      · simp [setLocal, hi1, hLocs i hi1 hi2 hi3]
    · rw [hm2]; dsimp only
      refine hAfter2 (f + 2) locs (fun i hi2 hi3 => ?_) h2 h3
      by_cases hi1 : i = 1
      · subst hi1
        simp [h1, locs29, tgsInitJvmState, Jvm.initJvmState, List.foldl, setLocal, expRun, hm2]
      · exact hLocs i hi1 hi2 hi3
  let locs0 :=
    (tgsInitJvmState
      [(0, .ext (.cellStateVal seed)), (1, .i32 run), (2, .i32 gen), (3, .f64 sps),
       (5, .ext (.composer cid)), (6, .i32 0), (7, .i32 defaultMask)] hp0 jh0).locals
  change ∃ endSt,
    Jvm.runJvmRes tgsHooks2 220 TemporalGameOfLifeStateKt_rememberTemporalGameOfLifeState_prog
      ⟨0, [], locs0, jh0, hp0⟩ = _ ∧ _
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_step_inl rfl rfl rfl]
  rw [tgsRunJvmRes_ifeq (b := ((defaultMask &&& 1) == 0)) rfl rfl]
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((defaultMask &&& 1) == 0))) (fun hm1 => ?_) (fun hm1 => ?_)
  · rw [hm1]; dsimp only
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    rw [tgsRunJvmRes_step_inl rfl rfl rfl]
    refine hAfter1 31 _ (fun i hi1 hi2 hi3 => ?_) (by rfl) (by rfl) (by rfl)
    by_cases hi0 : i = 0
    · subst hi0
      simp [locs29, tgsInitJvmState, Jvm.initJvmState, List.foldl, setLocal, expSeed, hm1]
    · simp [locs0, locs29, tgsInitJvmState, Jvm.initJvmState, List.foldl, setLocal, hi0, hi1, hi2, hi3]
  · rw [hm1]; dsimp only
    refine hAfter1 34 locs0 (fun i hi1 hi2 hi3 => ?_) (by rfl) (by rfl) (by rfl)
    by_cases hi0 : i = 0
    · subst hi0
      simp [locs0, locs29, tgsInitJvmState, Jvm.initJvmState, List.foldl, setLocal, expSeed, hm1]
    · simp [locs0, locs29, tgsInitJvmState, Jvm.initJvmState, List.foldl, setLocal, hi0, hi1, hi2, hi3]

theorem temporalGameOfLifeStateKt_rememberTemporalGameOfLifeState_cacheHit_trace_equiv
    (seed cid fnId : Nat) (run gen : UInt32) (sps : Float) (hp : TgsHeap) :
    let hp0 : TgsHeap :=
      { hp with
        traceInProgress := true
        composerChangedObj := false
        composerChangedBool := false
        composerChangedInt := false
        composerChangedDouble := false
        composerRemembered := .ext (.cachedFn0 fnId) }
    ∃ endSt,
      Jvm.runJvmRes tgsHooks2 200 TemporalGameOfLifeStateKt_rememberTemporalGameOfLifeState_prog
        (tgsInitJvmState
          [(0, .ext (.cellStateVal seed)), (1, .i32 run), (2, .i32 gen), (3, .f64 sps),
           (5, .ext (.composer cid)), (6, .i32 0), (7, .i32 0)]
          hp0 {}) =
        some (.heapRef 1, endSt) ∧
      tgsGetField? endSt.jvmHeap 1 "initFn" = some (.ext (.cachedFn0 fnId)) ∧
      endSt.heap.composeEvents =
        .markerEnd cid ::
        .traceEnd ::
        .rememberSerializable cid
          "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Serializer"
          (.ext (.cachedFn0 fnId)) ::
        .markerEnd cid ::
        .markerStart cid 623831623 ::
        .traceStart 2190590833 0 ::
        .markerStart cid 2190590833 ::
        hp.composeEvents := by
  jvm_prove

theorem temporalGameOfLifeStateKt_rememberTemporalGameOfLifeStateMutator_cacheMiss_equiv
    (stateId dispId algId clkId cid : Nat) (hp : TgsHeap) :
    let hp0 : TgsHeap :=
      { hp with
        traceInProgress := false
        composerChangedObj := false
        composerRemembered := .ext .composerEmpty }
    ∃ endSt,
      Jvm.runJvmRes tgsHooks2 200 TemporalGameOfLifeStateKt_rememberTemporalGameOfLifeStateMutator_prog
        (tgsInitJvmState
          [(0, .ext (.temporalStateVal stateId)),
           (1, .ext (.dispatchersVal dispId)),
           (2, .ext (.algorithmVal algId)),
           (3, .ext (.clockVal clkId)),
           (4, .ext (.composer cid)),
           (5, .i32 0)]
          hp0 {}) =
        some (.heapRef 0, endSt) ∧
      tgsGetField? endSt.jvmHeap 0 "gameOfLifeAlgorithm" = some (.ext (.algorithmVal algId)) ∧
      tgsGetField? endSt.jvmHeap 0 "clock" = some (.ext (.clockVal clkId)) ∧
      tgsGetField? endSt.jvmHeap 0 "dispatchers" = some (.ext (.dispatchersVal dispId)) ∧
      tgsGetField? endSt.jvmHeap 0 "temporalGameOfLifeState" = some (.ext (.temporalStateVal stateId)) ∧
      endSt.heap.composerRemembered = .heapRef 0 := by
  jvm_prove

theorem temporalGameOfLifeStateKt_rememberTemporalGameOfLifeStateMutator_cacheHit_trace_equiv
    (stateId dispId algId clkId cid : Nat) (hp : TgsHeap) :
    let hp0 : TgsHeap :=
      { hp with
        traceInProgress := true
        composerChangedObj := false
        composerRemembered := .heapRef 0 }
    ∃ endSt,
      Jvm.runJvmRes tgsHooks2 200 TemporalGameOfLifeStateKt_rememberTemporalGameOfLifeStateMutator_prog
        (tgsInitJvmState
          [(0, .ext (.temporalStateVal stateId)),
           (1, .ext (.dispatchersVal dispId)),
           (2, .ext (.algorithmVal algId)),
           (3, .ext (.clockVal clkId)),
           (4, .ext (.composer cid)),
           (5, .i32 0)]
          hp0 (tgsMkMutatorHeap algId clkId dispId stateId)) =
        some (.heapRef 0, endSt) ∧
      endSt.heap.composeEvents =
        .markerEnd cid ::
        .traceEnd ::
        .markerEnd cid ::
        .markerStart cid 2324326324 ::
        .traceStart 1647109556 0 ::
        .markerStart cid 1647109556 ::
        hp.composeEvents := by
  jvm_prove

/-! ### 9. `TemporalGameOfLifeStateMutator` & `$update$1` (5 programs) -/

theorem temporalGameOfLifeStateMutator_init_equiv
    (algId clkId dispId stateId : Nat) (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator" []] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 40 TemporalGameOfLifeStateMutator_init_prog
        (tgsInitJvmState
          [(0, .heapRef 0),
           (1, .ext (.algorithmVal algId)),
           (2, .ext (.clockVal clkId)),
           (3, .ext (.dispatchersVal dispId)),
           (4, .ext (.temporalStateVal stateId))]
          hp jh) =
        some (.unit, endSt) ∧
      tgsGetField? endSt.jvmHeap 0 "gameOfLifeAlgorithm" = some (.ext (.algorithmVal algId)) ∧
      tgsGetField? endSt.jvmHeap 0 "clock" = some (.ext (.clockVal clkId)) ∧
      tgsGetField? endSt.jvmHeap 0 "dispatchers" = some (.ext (.dispatchersVal dispId)) ∧
      tgsGetField? endSt.jvmHeap 0 "temporalGameOfLifeState" = some (.ext (.temporalStateVal stateId)) := by
  jvm_prove

theorem temporalGameOfLifeStateMutator_update_initial_suspends_equiv
    (algId clkId dispId stateId contId : Nat) (hp : TgsHeap) :
    let hp0 : TgsHeap := { hp with evolveResult := .ext .coroutineSuspended }
    ∃ endSt,
      Jvm.runJvmRes tgsHooks1 100 TemporalGameOfLifeStateMutator_update_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .ext (.continuationVal contId))]
          hp0 (tgsMkMutatorHeap algId clkId dispId stateId)) =
        some (.ext .coroutineSuspended, endSt) ∧
      tgsGetField? endSt.jvmHeap 1 "label" = some (.i32 1) ∧
      tgsGetField? endSt.jvmHeap 1 "this$0" = some (.heapRef 0) ∧
      tgsGetField? endSt.jvmHeap 1 "completion" = some (.ext (.continuationVal contId)) ∧
      endSt.heap.evolveCalls =
        ⟨stateId, algId, clkId, dispId, .heapRef 1⟩ :: hp.evolveCalls := by
  jvm_prove

theorem temporalGameOfLifeStateMutator_update_resume_throws_kotlinNothing
    (algId clkId dispId stateId : Nat) (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator"
            [("temporalGameOfLifeState", .ext (.temporalStateVal stateId)),
             ("dispatchers", .ext (.dispatchersVal dispId)),
             ("clock", .ext (.clockVal clkId)),
             ("gameOfLifeAlgorithm", .ext (.algorithmVal algId))],
          .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator$update$1"
            [("this$0", .heapRef 0), ("result", .unit), ("label", .i32 0x80000001),
             ("L$0", .null), ("L$1", .null), ("L$2", .null)]
        ] }
    ∃ endSt,
      Jvm.runJvmResWithHandlers tgsHooks1 [] (fun _ _ => none) 80
        TemporalGameOfLifeStateMutator_update_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.thrown (.heapRef 2), endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance "kotlin/KotlinNothingValueException" []) := by
  jvm_prove

theorem temporalGameOfLifeStateMutator_clinit_equiv (hp : TgsHeap) :
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 5 TemporalGameOfLifeStateMutator_clinit_prog
        (tgsInitJvmState [] hp {}) =
        some (.unit, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateMutator_update_1_init_equiv (contId : Nat) (hp : TgsHeap) :
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator$update$1"
            [("result", .null), ("label", .i32 0)],
          .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator" []
        ] }
    ∃ endSt,
      Jvm.runJvmRes tgsBaseHooks 15 TemporalGameOfLifeStateMutator_update_1_init_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuationVal contId))] hp jh) =
        some (.unit, endSt) ∧
      tgsGetField? endSt.jvmHeap 0 "this$0" = some (.heapRef 1) ∧
      tgsGetField? endSt.jvmHeap 0 "completion" = some (.ext (.continuationVal contId)) := by
  jvm_prove

theorem temporalGameOfLifeStateMutator_update_1_invokeSuspend_equiv
    (algId clkId dispId stateId : Nat) (hp : TgsHeap) :
    let hp0 : TgsHeap := { hp with evolveResult := .ext .coroutineSuspended }
    let jh : Jvm.JvmHeap TgsExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator$update$1"
            [("this$0", .heapRef 1), ("result", .null), ("label", .i32 0)],
          .instance "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator"
            [("temporalGameOfLifeState", .ext (.temporalStateVal stateId)),
             ("dispatchers", .ext (.dispatchersVal dispId)),
             ("clock", .ext (.clockVal clkId)),
             ("gameOfLifeAlgorithm", .ext (.algorithmVal algId))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes tgsHooks2 30 TemporalGameOfLifeStateMutator_update_1_invokeSuspend_prog
        (tgsInitJvmState [(0, .heapRef 0), (1, .unit)] hp0 jh) =
        some (.ext .coroutineSuspended, endSt) ∧
      tgsGetField? endSt.jvmHeap 0 "result" = some .unit ∧
      tgsGetField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
      endSt.heap.evolveCalls =
        ⟨stateId, algId, clkId, dispId, .heapRef 0⟩ :: hp.evolveCalls := by
  jvm_prove

end Algorithm.KotlinJvmVerification

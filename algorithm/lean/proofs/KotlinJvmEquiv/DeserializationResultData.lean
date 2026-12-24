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

/-! ### Local JVM Semantics & Hooks for `DeserializationResult` Data Classes & Serializers -/

/-- Domain extension values for `DeserializationResult` companion, `Successful`, `Unsuccessful`,
and their `kotlinx.serialization` serializers. -/
private inductive DrdExt where
  | listVal (id : Nat)
  | cellStateVal (id : Nat)
  | fixedFormatVal (id : Nat)
  | kClass (cls : String)
  | kSerializer (name : String)
  | serialDescriptor (name : String)
  | encoder (id : Nat)
  | compositeEncoder (id : Nat)
  | decoder (id : Nat)
  | compositeDecoder (id : Nat)
  | lazyMode (name : String)
  | fn0 (target : String)
  | lazyVal (mode : String) (serName : String)
  | saver (serRef : Nat) (defaultMask : UInt32)
  | saverName (name : String)
  | companionObj (cls : String)
  deriving Inhabited

private abbrev DrdVal := Jvm.JvmVal DrdExt

/-- Recorded `kotlinx.serialization` encoder events during `serialize` / `write$Self`. -/
private inductive DrdEncodedElem where
  | beginStructure (encId : Nat) (descName : String)
  | endStructure (encId : Nat) (descName : String)
  | serializable (encId : Nat) (descName : String) (idx : UInt32) (serName : String) (val : DrdVal)

/-- Heap/oracle state for `DeserializationResult` data-class and serializer proofs. -/
private structure DrdHeap where
  listHash : Nat → UInt32 := fun _ => 0
  listStr : Nat → String := fun _ => "[]"
  cellStateHash : Nat → UInt32 := fun _ => 0
  cellStateStr : Nat → String := fun _ => "<cellState>"
  formatHash : Nat → UInt32 := fun _ => 0
  formatStr : Nat → String := fun _ => "<format>"
  encodedElems : List DrdEncodedElem := []
  decodeSeq : Bool := true
  decodeIndices : List UInt32 := [0xFFFFFFFF]
  decodeSerializable : UInt32 → String → DrdVal := fun _ _ => .null
  decoderEvents : List String := []

private abbrev DrdState := Jvm.JvmState DrdExt DrdHeap

private def drdInitJvmState (slots : List (Nat × DrdVal))
    (hp : DrdHeap := {}) (jh : Jvm.JvmHeap DrdExt := {}) : DrdState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def drdGetField? (jh : Jvm.JvmHeap DrdExt) (addr : Nat) (field : String) : Option DrdVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

/-- Structural equality on `DrdExt` value types (`List`, `CellState`, `FixedFormat`). -/
private def drdBeqExt : DrdExt → DrdExt → Bool
  | .listVal a, .listVal b => a == b
  | .cellStateVal a, .cellStateVal b => a == b
  | .fixedFormatVal a, .fixedFormatVal b => a == b
  | _, _ => false

/-- Subtype relation for `DeserializationResult` classes, serializers, and `kotlinx.serialization` runtime types. -/
private def drdIsSubtypeOf (subCls supCls : String) : Bool :=
  subCls == supCls ||
  (match subCls, supCls with
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful",
      "com/alexvanyo/composelife/model/DeserializationResult"
  | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful",
      "com/alexvanyo/composelife/model/DeserializationResult"
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer",
      "kotlinx/serialization/internal/GeneratedSerializer"
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer",
      "kotlinx/serialization/KSerializer"
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer",
      "kotlinx/serialization/SerializationStrategy"
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer",
      "kotlinx/serialization/DeserializationStrategy"
  | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer",
      "kotlinx/serialization/internal/GeneratedSerializer"
  | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer",
      "kotlinx/serialization/KSerializer"
  | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer",
      "kotlinx/serialization/SerializationStrategy"
  | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer",
      "kotlinx/serialization/DeserializationStrategy"
  | "com/alexvanyo/composelife/model/JsonCellStateSerialization",
      "kotlinx/serialization/KSerializer"
  | "com/alexvanyo/composelife/model/JsonCellStateSerialization",
      "kotlinx/serialization/SerializationStrategy"
  | "com/alexvanyo/composelife/model/JsonCellStateSerialization",
      "kotlinx/serialization/DeserializationStrategy"
  | "kotlinx/serialization/SealedClassSerializer",
      "kotlinx/serialization/KSerializer"
  | "kotlinx/serialization/SealedClassSerializer",
      "kotlinx/serialization/SerializationStrategy"
  | "kotlinx/serialization/SealedClassSerializer",
      "kotlinx/serialization/DeserializationStrategy"
  | "kotlinx/serialization/internal/ArrayListSerializer",
      "kotlinx/serialization/KSerializer"
  | "kotlinx/serialization/internal/ArrayListSerializer",
      "kotlinx/serialization/SerializationStrategy"
  | "kotlinx/serialization/internal/ArrayListSerializer",
      "kotlinx/serialization/DeserializationStrategy"
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor",
      "kotlinx/serialization/descriptors/SerialDescriptor"
  | "kotlinx/serialization/UnknownFieldException",
      "kotlinx/serialization/SerializationException"
  | "kotlinx/serialization/UnknownFieldException",
      "java/lang/IllegalArgumentException"
  | "kotlinx/serialization/UnknownFieldException",
      "java/lang/RuntimeException"
  | "kotlinx/serialization/UnknownFieldException",
      "java/lang/Exception"
  | "kotlinx/serialization/UnknownFieldException",
      "java/lang/Throwable"
  | "kotlinx/serialization/KSerializer",
      "kotlinx/serialization/SerializationStrategy"
  | "kotlinx/serialization/KSerializer",
      "kotlinx/serialization/DeserializationStrategy" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls)

/-- Extracts the serial name from either a modeled `.serialDescriptor` or a heap `PluginGeneratedSerialDescriptor`. -/
private def drdExtractDescName? (jh : Jvm.JvmHeap DrdExt) : DrdVal → Option String
  | .ext (.serialDescriptor name) => some name
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" fields) =>
      match fields.lookup "serialName" with
      | some (.str name) => some name
      | _ => none
    | _ => none
  | _ => none

/-- Non-recursive base hooks for `DeserializationResult` data classes and serializers. -/
private def drdBaseHooks : Jvm.JvmHooks DrdExt DrdHeap where
  beqExt := drdBeqExt
  isSubtypeOf := drdIsSubtypeOf
  iteZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => jump | some false => fall | none => none
  iteNonZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => fall | some false => jump | none => none
  formatConcatArgExt _ hp v :=
    match v with
    | .ext (.listVal w) => some (hp.listStr w)
    | .ext (.cellStateVal c) => some (hp.cellStateStr c)
    | .ext (.fixedFormatVal f) => some (hp.formatStr f)
    | _ => none
  checkInstanceOf cls v :=
    match cls, v with
    | "java/util/List", .ext (.listVal _) => true
    | "com/alexvanyo/composelife/model/CellState", .ext (.cellStateVal _) => true
    | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat", .ext (.fixedFormatVal _) => true
    | "kotlin/reflect/KClass", .ext (.kClass _) => true
    | "kotlinx/serialization/KSerializer", .ext (.kSerializer _) => true
    | "kotlinx/serialization/SerializationStrategy", .ext (.kSerializer _) => true
    | "kotlinx/serialization/DeserializationStrategy", .ext (.kSerializer _) => true
    | "kotlinx/serialization/descriptors/SerialDescriptor", .ext (.serialDescriptor _) => true
    | "kotlinx/serialization/encoding/Encoder", .ext (.encoder _) => true
    | "kotlinx/serialization/encoding/CompositeEncoder", .ext (.compositeEncoder _) => true
    | "kotlinx/serialization/encoding/Decoder", .ext (.decoder _) => true
    | "kotlinx/serialization/encoding/CompositeDecoder", .ext (.compositeDecoder _) => true
    | "kotlin/LazyThreadSafetyMode", .ext (.lazyMode _) => true
    | "kotlin/jvm/functions/Function0", .ext (.fn0 _) => true
    | "kotlin/Lazy", .ext (.lazyVal _ _) => true
    | "androidx/compose/runtime/saveable/Saver", .ext (.saver _ _) => true
    | "androidx/compose/runtime/saveable/Saver", .ext (.saverName _) => true
    | "java/lang/Object", .ext _ => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "java/util/List", .ext (.listVal _) => some v
    | "com/alexvanyo/composelife/model/CellState", .ext (.cellStateVal _) => some v
    | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat", .ext (.fixedFormatVal _) => some v
    | "kotlin/reflect/KClass", .ext (.kClass _) => some v
    | "kotlinx/serialization/KSerializer", .ext (.kSerializer _) => some v
    | "kotlinx/serialization/SerializationStrategy", .ext (.kSerializer _) => some v
    | "kotlinx/serialization/DeserializationStrategy", .ext (.kSerializer _) => some v
    | "kotlinx/serialization/descriptors/SerialDescriptor", .ext (.serialDescriptor _) => some v
    | "kotlinx/serialization/encoding/Encoder", .ext (.encoder _) => some v
    | "kotlinx/serialization/encoding/CompositeEncoder", .ext (.compositeEncoder _) => some v
    | "kotlinx/serialization/encoding/Decoder", .ext (.decoder _) => some v
    | "kotlinx/serialization/encoding/CompositeDecoder", .ext (.compositeDecoder _) => some v
    | "kotlin/LazyThreadSafetyMode", .ext (.lazyMode _) => some v
    | "kotlin/jvm/functions/Function0", .ext (.fn0 _) => some v
    | "kotlin/Lazy", .ext (.lazyVal _ _) => some v
    | "androidx/compose/runtime/saveable/Saver", .ext (.saver _ _) => some v
    | "androidx/compose/runtime/saveable/Saver", .ext (.saverName _) => some v
    | "java/lang/Object", .ext _ => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer", "INSTANCE" =>
      some (.ext (.kSerializer "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer"))
    | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer", "INSTANCE" =>
      some (.ext (.kSerializer "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer"))
    | "com/alexvanyo/composelife/model/JsonCellStateSerialization", "INSTANCE" =>
      some (.ext (.kSerializer "com/alexvanyo/composelife/model/JsonCellStateSerialization"))
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "Companion" =>
      some (.ext (.companionObj "com/alexvanyo/composelife/parameterizedstring/ParameterizedString$Companion"))
    | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat", "Companion" =>
      some (.ext (.companionObj "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Companion"))
    | "kotlin/LazyThreadSafetyMode", "PUBLICATION" =>
      some (.ext (.lazyMode "PUBLICATION"))
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind bsmArg desc :=
    match bsmKind, desc with
    | "LambdaMetafactory", "()Lkotlin/jvm/functions/Function0;" =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 bsmArg) :: st.stack })
    | _, _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "kotlinx/serialization/SealedClassSerializer", "<init>",
        "(Ljava/lang/String;Lkotlin/reflect/KClass;[Lkotlin/reflect/KClass;[Lkotlinx/serialization/KSerializer;[Ljava/lang/annotation/Annotation;)V",
        annArr :: subSersArr :: subClssArr :: baseCls :: .str serialName :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlinx/serialization/SealedClassSerializer" _) =>
        let h' := st.jvmHeap.set addr
          (.instance "kotlinx/serialization/SealedClassSerializer"
            [("serialName", .str serialName),
             ("baseClass", baseCls),
             ("subclasses", subClssArr),
             ("subclassSerializers", subSersArr),
             ("classAnnotations", annArr)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "kotlinx/serialization/internal/ArrayListSerializer", "<init>",
        "(Lkotlinx/serialization/KSerializer;)V",
        elemSer :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlinx/serialization/internal/ArrayListSerializer" _) =>
        let h' := st.jvmHeap.set addr
          (.instance "kotlinx/serialization/internal/ArrayListSerializer" [("element", elemSer)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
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
    | "kotlinx/serialization/internal/GeneratedSerializer", "typeParametersSerializers",
        "()[Lkotlinx/serialization/KSerializer;",
        .heapRef _ :: rest =>
      let (arrAddr, h') := st.jvmHeap.alloc (.objArray "kotlinx/serialization/KSerializer" #[])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef arrAddr :: rest, jvmHeap := h' })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/jvm/internal/Reflection", "getOrCreateKotlinClass",
        "(Ljava/lang/Class;)Lkotlin/reflect/KClass;",
        .classRef targetCls :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kClass targetCls) :: rest })
    | "kotlin/LazyKt", "lazy",
        "(Lkotlin/LazyThreadSafetyMode;Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
        .ext (.fn0 target) :: .ext (.lazyMode mode) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lazyVal mode target) :: rest })
    | "com/alexvanyo/composelife/serialization/KSerializerSaverKt", "saver$default",
        "(Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;ILjava/lang/Object;)Landroidx/compose/runtime/saveable/Saver;",
        _marker :: maskVal :: _cfg :: .heapRef serAddr :: rest =>
      match maskVal.asI32? with
      | some mask =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.saver serAddr mask) :: rest })
      | none => .inr none
    | "kotlinx/serialization/internal/PluginExceptionsKt", "throwMissingFieldException",
        "(IILkotlinx/serialization/descriptors/SerialDescriptor;)V", _ :: _ :: _ :: _ =>
      .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "hashCode", "()I", .ext (.listVal w) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.listHash w) :: rest })
    | "java/lang/Object", "hashCode", "()I", .ext (.fixedFormatVal f) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.formatHash f) :: rest })
    | "com/alexvanyo/composelife/model/CellState", "hashCode", "()I", .ext (.cellStateVal c) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.cellStateHash c) :: rest })
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString$Companion", "serializer",
        "()Lkotlinx/serialization/KSerializer;",
        .ext (.companionObj "com/alexvanyo/composelife/parameterizedstring/ParameterizedString$Companion") :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.kSerializer "com/alexvanyo/composelife/parameterizedstring/ParameterizedString") :: rest })
    | "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Companion", "serializer",
        "()Lkotlinx/serialization/KSerializer;",
        .ext (.companionObj "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat$Companion") :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.kSerializer "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat") :: rest })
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
    | "kotlin/Lazy", "getValue", "()Ljava/lang/Object;",
        .ext (.lazyVal _ serName) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kSerializer serName) :: rest })
    | "kotlinx/serialization/encoding/Encoder", "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeEncoder;",
        descVal :: .ext (.encoder encId) :: rest =>
      match drdExtractDescName? st.jvmHeap descVal with
      | some descName =>
        let hp' := { st.heap with encodedElems := .beginStructure encId descName :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.compositeEncoder encId) :: rest, heap := hp' })
      | none => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/SerializationStrategy;Ljava/lang/Object;)V",
        val :: .ext (.kSerializer serName) :: idxVal :: descVal :: .ext (.compositeEncoder encId) :: rest =>
      match drdExtractDescName? st.jvmHeap descVal, idxVal.asI32? with
      | some descName, some idx =>
        let hp' := { st.heap with
          encodedElems := .serializable encId descName idx serName val :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "endStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        descVal :: .ext (.compositeEncoder encId) :: rest =>
      match drdExtractDescName? st.jvmHeap descVal with
      | some descName =>
        let hp' := { st.heap with encodedElems := .endStructure encId descName :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "kotlinx/serialization/encoding/Decoder", "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeDecoder;",
        descVal :: .ext (.decoder decId) :: rest =>
      match drdExtractDescName? st.jvmHeap descVal with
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
      match drdExtractDescName? st.jvmHeap descVal with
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
      match drdExtractDescName? st.jvmHeap descVal, idxVal.asI32? with
      | some _, some idx =>
        .inl (some { st with pc := st.pc + 1, stack := st.heap.decodeSerializable idx serName :: rest })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "endStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        descVal :: .ext (.compositeDecoder _) :: rest =>
      match drdExtractDescName? st.jvmHeap descVal with
      | some descName =>
        let hp' := { st.heap with decoderEvents := ("end:" ++ descName) :: st.heap.decoderEvents }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | _, _, _, _ => .inr none

private def drdRunSub (subHooks : Jvm.JvmHooks DrdExt DrdHeap) (subFuel : Nat)
    (prog : List Jvm.JvmInstr)
    (args : List (Nat × DrdVal)) (st : DrdState) (rest : List DrdVal) (pushRet : Bool) :
    Option DrdState ⊕ Option DrdVal :=
  match Jvm.runJvmResFast subHooks subFuel prog 0 prog (drdInitJvmState args st.heap st.jvmHeap) with
  | some (retVal, endSt) =>
    .inl (some {
      st with
      pc := st.pc + 1
      stack := if pushRet then retVal :: rest else rest
      heap := endSt.heap
      jvmHeap := endSt.jvmHeap
    })
  | none => .inr none

/-- Depth-indexed dispatch hooks for cross-method calls across `DeserializationResult` classes. -/
private def drdMkHooksDepth (depth subFuel : Nat) : Jvm.JvmHooks DrdExt DrdHeap :=
  match depth with
  | 0 => drdBaseHooks
  | d + 1 =>
    let subHooks := drdMkHooksDepth d subFuel
    { drdBaseHooks with
      stepInvokeSpecial := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/model/DeserializationResult$Companion", "<init>", "()V",
            recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Companion_init_prog
            [(0, recv)] st rest false
        | "com/alexvanyo/composelife/model/DeserializationResult$Successful", "<init>",
            "(Ljava/util/List;Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;)V",
            fmt :: cs :: warns :: recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Successful_init_prog
            [(0, recv), (1, warns), (2, cs), (3, fmt)] st rest false
        | "com/alexvanyo/composelife/model/DeserializationResult$Successful", "<init>",
            "(ILjava/util/List;Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V",
            marker :: fmt :: cs :: warns :: seen :: recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Successful_init_1_prog
            [(0, recv), (1, seen), (2, warns), (3, cs), (4, fmt), (5, marker)] st rest false
        | "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer", "<init>", "()V",
            recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Successful__serializer_init_prog
            [(0, recv)] st rest false
        | "com/alexvanyo/composelife/model/DeserializationResult$Successful$Companion", "<init>", "()V",
            recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Successful_Companion_init_prog
            [(0, recv)] st rest false
        | "com/alexvanyo/composelife/model/DeserializationResult$Successful$Companion", "<init>",
            "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
            marker :: recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Successful_Companion_init_1_prog
            [(0, recv), (1, marker)] st rest false
        | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful", "<init>",
            "(Ljava/util/List;Ljava/util/List;)V",
            errs :: warns :: recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Unsuccessful_init_prog
            [(0, recv), (1, warns), (2, errs)] st rest false
        | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful", "<init>",
            "(ILjava/util/List;Ljava/util/List;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V",
            marker :: errs :: warns :: seen :: recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Unsuccessful_init_1_prog
            [(0, recv), (1, seen), (2, warns), (3, errs), (4, marker)] st rest false
        | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer", "<init>", "()V",
            recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Unsuccessful__serializer_init_prog
            [(0, recv)] st rest false
        | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$Companion", "<init>", "()V",
            recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Unsuccessful_Companion_init_prog
            [(0, recv)] st rest false
        | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$Companion", "<init>",
            "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
            marker :: recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Unsuccessful_Companion_init_1_prog
            [(0, recv), (1, marker)] st rest false
        | _, _, _, _ => drdBaseHooks.stepInvokeSpecial st cls method desc
      stepInvokeStatic := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/model/DeserializationResult$Successful",
            "access$get$childSerializers$cp", "()[Lkotlin/Lazy;", rest =>
          drdRunSub subHooks subFuel DeserializationResult_Successful_access_get_childSerializers_cp_prog
            [] st rest true
        | "com/alexvanyo/composelife/model/DeserializationResult$Successful",
            "write$Self$ComposeLife_algorithm",
            "(Lcom/alexvanyo/composelife/model/DeserializationResult$Successful;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
            descVal :: output :: selfVal :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Successful_write_Self_ComposeLife_algorithm_prog
            [(0, selfVal), (1, output), (2, descVal)] st rest false
        | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful",
            "access$get$childSerializers$cp", "()[Lkotlin/Lazy;", rest =>
          drdRunSub subHooks subFuel DeserializationResult_Unsuccessful_access_get_childSerializers_cp_prog
            [] st rest true
        | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful",
            "write$Self$ComposeLife_algorithm",
            "(Lcom/alexvanyo/composelife/model/DeserializationResult$Unsuccessful;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
            descVal :: output :: selfVal :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Unsuccessful_write_Self_ComposeLife_algorithm_prog
            [(0, selfVal), (1, output), (2, descVal)] st rest false
        | _, _, _, _ => drdBaseHooks.stepInvokeStatic st cls method desc
      stepInvokeVirtual := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/model/DeserializationResult$Companion", "serializer",
            "()Lkotlinx/serialization/KSerializer;", recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Companion_serializer_prog
            [(0, recv)] st rest true
        | "com/alexvanyo/composelife/model/DeserializationResult$Successful", "getWarnings",
            "()Ljava/util/List;", recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Successful_getWarnings_prog
            [(0, recv)] st rest true
        | "com/alexvanyo/composelife/model/DeserializationResult$Successful", "copy",
            "(Ljava/util/List;Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;)Lcom/alexvanyo/composelife/model/DeserializationResult$Successful;",
            fmt :: cs :: warns :: recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Successful_copy_prog
            [(0, recv), (1, warns), (2, cs), (3, fmt)] st rest true
        | "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer", "getDescriptor",
            "()Lkotlinx/serialization/descriptors/SerialDescriptor;", recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Successful__serializer_getDescriptor_prog
            [(0, recv)] st rest true
        | "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer", "serialize",
            "(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/model/DeserializationResult$Successful;)V",
            val :: enc :: recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Successful__serializer_serialize_prog
            [(0, recv), (1, enc), (2, val)] st rest false
        | "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer", "deserialize",
            "(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/model/DeserializationResult$Successful;",
            dec :: recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Successful__serializer_deserialize_prog
            [(0, recv), (1, dec)] st rest true
        | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful", "getWarnings",
            "()Ljava/util/List;", recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Unsuccessful_getWarnings_prog
            [(0, recv)] st rest true
        | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful", "copy",
            "(Ljava/util/List;Ljava/util/List;)Lcom/alexvanyo/composelife/model/DeserializationResult$Unsuccessful;",
            errs :: warns :: recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Unsuccessful_copy_prog
            [(0, recv), (1, warns), (2, errs)] st rest true
        | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer", "getDescriptor",
            "()Lkotlinx/serialization/descriptors/SerialDescriptor;", recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Unsuccessful__serializer_getDescriptor_prog
            [(0, recv)] st rest true
        | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer", "serialize",
            "(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/model/DeserializationResult$Unsuccessful;)V",
            val :: enc :: recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Unsuccessful__serializer_serialize_prog
            [(0, recv), (1, enc), (2, val)] st rest false
        | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer", "deserialize",
            "(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/model/DeserializationResult$Unsuccessful;",
            dec :: recv :: rest =>
          drdRunSub subHooks subFuel DeserializationResult_Unsuccessful__serializer_deserialize_prog
            [(0, recv), (1, dec)] st rest true
        | _, _, _, _ => drdBaseHooks.stepInvokeVirtual st cls method desc }

private def drdHooks1 : Jvm.JvmHooks DrdExt DrdHeap :=
  drdMkHooksDepth 1 50

private def drdHooks2 : Jvm.JvmHooks DrdExt DrdHeap :=
  drdMkHooksDepth 2 60

private def drdHooks3 : Jvm.JvmHooks DrdExt DrdHeap :=
  drdMkHooksDepth 3 140

/-- Heap containing an initialized `DeserializationResult$Successful` instance at address `0`. -/
private def drdMkSuccHeap (w c f : Nat) : Jvm.JvmHeap DrdExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/model/DeserializationResult$Successful"
        [("format", .ext (.fixedFormatVal f)),
         ("cellState", .ext (.cellStateVal c)),
         ("warnings", .ext (.listVal w))]
    ] }

/-- Heap containing a `Successful$$serializer` (addr 0), a `Successful` instance (addr 1),
and its `$childSerializers` array (addr 2) with static fields populated. -/
private def drdMkSuccSerHeap (w c f : Nat) (descName ser0 ser2 : String) : Jvm.JvmHeap DrdExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer" [],
      .instance "com/alexvanyo/composelife/model/DeserializationResult$Successful"
        [("format", .ext (.fixedFormatVal f)),
         ("cellState", .ext (.cellStateVal c)),
         ("warnings", .ext (.listVal w))],
      .objArray "kotlin/Lazy"
        #[.ext (.lazyVal "PUBLICATION" ser0), .null, .ext (.lazyVal "PUBLICATION" ser2)]
    ],
    statics := [
      ("com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer",
        "descriptor", .ext (.serialDescriptor descName)),
      ("com/alexvanyo/composelife/model/DeserializationResult$Successful",
        "$childSerializers", .heapRef 2)
    ] }

/-- Heap containing an initialized `DeserializationResult$Unsuccessful` instance at address `0`. -/
private def drdMkUnsuccHeap (w e : Nat) : Jvm.JvmHeap DrdExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful"
        [("errors", .ext (.listVal e)),
         ("warnings", .ext (.listVal w))]
    ] }

/-- Heap containing an `Unsuccessful$$serializer` (addr 0), an `Unsuccessful` instance (addr 1),
and its `$childSerializers` array (addr 2) with static fields populated. -/
private def drdMkUnsuccSerHeap (w e : Nat) (descName ser0 ser1 : String) : Jvm.JvmHeap DrdExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer" [],
      .instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful"
        [("errors", .ext (.listVal e)),
         ("warnings", .ext (.listVal w))],
      .objArray "kotlin/Lazy"
        #[.ext (.lazyVal "PUBLICATION" ser0), .ext (.lazyVal "PUBLICATION" ser1)]
    ],
    statics := [
      ("com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer",
        "descriptor", .ext (.serialDescriptor descName)),
      ("com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful",
        "$childSerializers", .heapRef 2)
    ] }

/-! ### Helper Lemmas -/

private theorem drdBeqExt_list_self (a : Nat) : drdBeqExt (.listVal a) (.listVal a) = true :=
  beq_self_eq_true a

private theorem drdBeqExt_cellState_self (a : Nat) :
    drdBeqExt (.cellStateVal a) (.cellStateVal a) = true :=
  beq_self_eq_true a

private theorem drdBeqExt_format_self (a : Nat) :
    drdBeqExt (.fixedFormatVal a) (.fixedFormatVal a) = true :=
  beq_self_eq_true a

private theorem drdRunJvmRes_step_inl {hooks : Jvm.JvmHooks DrdExt DrdHeap}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {st st' : DrdState} {instr : Jvm.JvmInstr}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr st = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog st instr hfetch hnobr, hstep]

private theorem drdRunJvmRes_ifeq {hooks : Jvm.JvmHooks DrdExt DrdHeap}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {pc target : Nat} {v : DrdVal} {rest : List DrdVal}
    {locs : Nat → DrdVal} {jh : Jvm.JvmHeap DrdExt} {hp : DrdHeap} {b : Bool}
    (hfetch : prog[pc]? = some (.ifeq target))
    (hzero : hooks.isZero? v = some b) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, v :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨if b then target else pc + 1, rest, locs, jh, hp⟩ := by
  cases b <;> simp [Jvm.runJvmRes, hfetch, hzero]

private theorem drdRunJvmRes_if_icmpeq {hooks : Jvm.JvmHooks DrdExt DrdHeap}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {pc target : Nat} {av bv : UInt32} {rest : List DrdVal}
    {locs : Nat → DrdVal} {jh : Jvm.JvmHeap DrdExt} {hp : DrdHeap}
    (hfetch : prog[pc]? = some (.if_icmpeq target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .i32 bv :: .i32 av :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨if av == bv then target else pc + 1, rest, locs, jh, hp⟩ := by
  by_cases h : av == bv <;> simp [Jvm.runJvmRes, hfetch, h]

private theorem drdRunWithHandlersFast_tableswitch
    {hooks : Jvm.JvmHooks DrdExt DrdHeap} {handlers : List Jvm.JvmExceptionHandler}
    {throwHook : Jvm.JvmThrowHook DrdExt DrdHeap} {fuel pc : Nat}
    {prog restInstrs : List Jvm.JvmInstr} {low : Int32} {targets : List Nat} {defTgt tgt : Nat}
    {kv : UInt32} {stkRest : List DrdVal} {locs : Nat → DrdVal}
    {jh : Jvm.JvmHeap DrdExt} {hp : DrdHeap}
    (htgt : Jvm.tableswitchTarget kv low targets defTgt = tgt) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
      (.tableswitch low targets defTgt :: restInstrs) ⟨pc, .i32 kv :: stkRest, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog tgt (prog.drop tgt)
      ⟨tgt, stkRest, locs, jh, hp⟩ := by
  simp [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.dispatchBranch, htgt]

private theorem drdTableswitchTarget_succ_unknown (badIdx : UInt32)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) (h1 : badIdx ≠ 1) (h2 : badIdx ≠ 2) :
    Jvm.tableswitchTarget badIdx (-1) [78, 81, 98, 112] 129 = 129 := by
  unfold Jvm.tableswitchTarget
  have hlow : ((-1 : Int32).toInt) = -1 := by decide
  have hlen : ([78, 81, 98, 112] : List Nat).length = 4 := rfl
  rw [hlow, hlen]
  dsimp only
  have hne : ¬ (0 ≤ badIdx.toBitVec.toInt - -1 ∧ badIdx.toBitVec.toInt - -1 < 4) := by
    intro ⟨hle, hlt⟩
    have hcases : badIdx.toBitVec.toInt = -1 ∨ badIdx.toBitVec.toInt = 0 ∨
        badIdx.toBitVec.toInt = 1 ∨ badIdx.toBitVec.toInt = 2 := by omega
    have hnat : badIdx.toBitVec.toNat < 2 ^ 32 := badIdx.toBitVec.isLt
    have htoInt : badIdx.toBitVec.toInt =
        if 2 * badIdx.toBitVec.toNat < 2 ^ 32 then (badIdx.toBitVec.toNat : Int)
        else (badIdx.toBitVec.toNat : Int) - (2 ^ 32 : Nat) := rfl
    rcases hcases with h | h | h | h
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
  exact ite_eq_right hne

private theorem drdTableswitchTarget_unsucc_unknown (badIdx : UInt32)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) (h1 : badIdx ≠ 1) :
    Jvm.tableswitchTarget badIdx (-1) [63, 66, 83] 100 = 100 := by
  unfold Jvm.tableswitchTarget
  have hlow : ((-1 : Int32).toInt) = -1 := by decide
  have hlen : ([63, 66, 83] : List Nat).length = 3 := rfl
  rw [hlow, hlen]
  dsimp only
  have hne : ¬ (0 ≤ badIdx.toBitVec.toInt - -1 ∧ badIdx.toBitVec.toInt - -1 < 3) := by
    intro ⟨hle, hlt⟩
    have hcases : badIdx.toBitVec.toInt = -1 ∨ badIdx.toBitVec.toInt = 0 ∨
        badIdx.toBitVec.toInt = 1 := by omega
    have hnat : badIdx.toBitVec.toNat < 2 ^ 32 := badIdx.toBitVec.isLt
    have htoInt : badIdx.toBitVec.toInt =
        if 2 * badIdx.toBitVec.toNat < 2 ^ 32 then (badIdx.toBitVec.toNat : Int)
        else (badIdx.toBitVec.toNat : Int) - (2 ^ 32 : Nat) := rfl
    rcases hcases with h | h | h
    · apply hneg
      have : badIdx.toBitVec.toNat = 0xFFFFFFFF := by rw [htoInt] at h; split at h <;> omega
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)
    · apply h0
      have : badIdx.toBitVec.toNat = 0 := by rw [htoInt] at h; split at h <;> omega
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)
    · apply h1
      have : badIdx.toBitVec.toNat = 1 := by rw [htoInt] at h; split at h <;> omega
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)
  exact ite_eq_right hne

/-! ### 1. `DeserializationResult$Companion` (4 programs) -/

theorem deserializationResultCompanion_init_equiv (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Companion_init_prog
        (drdInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.unit, endSt) := by
  jvm_prove

theorem deserializationResultCompanion_getSaver_equiv (name : String) (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Companion" []],
        statics := [
          ("com/alexvanyo/composelife/model/DeserializationResult$Companion",
            "Saver", .ext (.saverName name))
        ] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Companion_getSaver_prog
        (drdInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.ext (.saverName name), endSt) := by
  jvm_prove

theorem deserializationResultCompanion_serializer_equiv (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 50 DeserializationResult_Companion_serializer_prog
        (drdInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.heapRef 1, endSt) ∧
      drdGetField? endSt.jvmHeap 1 "serialName" =
        some (.str "com.alexvanyo.composelife.model.DeserializationResult") ∧
      drdGetField? endSt.jvmHeap 1 "baseClass" =
        some (.ext (.kClass "com/alexvanyo/composelife/model/DeserializationResult")) ∧
      endSt.jvmHeap.get? 2 =
        some (.objArray "kotlin/reflect/KClass"
          #[.ext (.kClass "com/alexvanyo/composelife/model/DeserializationResult$Successful"),
            .ext (.kClass "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful")]) ∧
      endSt.jvmHeap.get? 3 =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.kSerializer "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer"),
            .ext (.kSerializer "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer")]) ∧
      endSt.jvmHeap.get? 4 =
        some (.objArray "java/lang/annotation/Annotation" #[]) := by
  jvm_prove

theorem deserializationResultCompanion_clinit_equiv (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdHooks1 25 DeserializationResult_Companion_clinit_prog
        (drdInitJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/DeserializationResult$Companion" "$$INSTANCE" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "com/alexvanyo/composelife/model/DeserializationResult$Companion" []) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/DeserializationResult$Companion" "Saver" =
        some (.ext (.saver 1 1)) ∧
      drdGetField? endSt.jvmHeap 1 "serialName" =
        some (.str "com.alexvanyo.composelife.model.DeserializationResult") := by
  jvm_prove

/-! ### 2. `DeserializationResult$Successful` (18 programs) -/

theorem deserializationResultSuccessful_init_equiv (w c f : Nat) (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Successful" []] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 30 DeserializationResult_Successful_init_prog
        (drdInitJvmState
          [(0, .heapRef 0), (1, .ext (.listVal w)), (2, .ext (.cellStateVal c)), (3, .ext (.fixedFormatVal f))]
          hp jh) =
        some (.unit, endSt) ∧
      drdGetField? endSt.jvmHeap 0 "warnings" = some (.ext (.listVal w)) ∧
      drdGetField? endSt.jvmHeap 0 "cellState" = some (.ext (.cellStateVal c)) ∧
      drdGetField? endSt.jvmHeap 0 "format" = some (.ext (.fixedFormatVal f)) := by
  jvm_prove

theorem deserializationResultSuccessful_getWarnings_equiv (w c f : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Successful_getWarnings_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkSuccHeap w c f)) =
        some (.ext (.listVal w), endSt) := by
  jvm_prove

theorem deserializationResultSuccessful_getCellState_equiv (w c f : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Successful_getCellState_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkSuccHeap w c f)) =
        some (.ext (.cellStateVal c), endSt) := by
  jvm_prove

theorem deserializationResultSuccessful_getFormat_equiv (w c f : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Successful_getFormat_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkSuccHeap w c f)) =
        some (.ext (.fixedFormatVal f), endSt) := by
  jvm_prove

theorem deserializationResultSuccessful_component1_equiv (w c f : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Successful_component1_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkSuccHeap w c f)) =
        some (.ext (.listVal w), endSt) := by
  jvm_prove

theorem deserializationResultSuccessful_component2_equiv (w c f : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Successful_component2_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkSuccHeap w c f)) =
        some (.ext (.cellStateVal c), endSt) := by
  jvm_prove

theorem deserializationResultSuccessful_component3_equiv (w c f : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Successful_component3_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkSuccHeap w c f)) =
        some (.ext (.fixedFormatVal f), endSt) := by
  jvm_prove

theorem deserializationResultSuccessful_copy_equiv
    (origW newW origC newC origF newF : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdHooks1 25 DeserializationResult_Successful_copy_prog
        (drdInitJvmState
          [(0, .heapRef 0), (1, .ext (.listVal newW)), (2, .ext (.cellStateVal newC)), (3, .ext (.fixedFormatVal newF))]
          hp (drdMkSuccHeap origW origC origF)) =
        some (.heapRef 1, endSt) ∧
      drdGetField? endSt.jvmHeap 1 "warnings" = some (.ext (.listVal newW)) ∧
      drdGetField? endSt.jvmHeap 1 "cellState" = some (.ext (.cellStateVal newC)) ∧
      drdGetField? endSt.jvmHeap 1 "format" = some (.ext (.fixedFormatVal newF)) := by
  jvm_prove

theorem deserializationResultSuccessful_copy_default_equiv
    (origW newW origC newC origF newF : Nat) (mask : UInt32) (hp : DrdHeap) :
    let expW := if (mask &&& 1) == 0 then newW else origW
    let expC := if (mask &&& 2) == 0 then newC else origC
    let expF := if (mask &&& 4) == 0 then newF else origF
    ∃ endSt,
      Jvm.runJvmRes drdHooks2 40 DeserializationResult_Successful_copy_default_prog
        (drdInitJvmState
          [(0, .heapRef 0), (1, .ext (.listVal newW)), (2, .ext (.cellStateVal newC)),
           (3, .ext (.fixedFormatVal newF)), (4, .i32 mask), (5, .null)]
          hp (drdMkSuccHeap origW origC origF)) =
        some (.heapRef 1, endSt) ∧
      drdGetField? endSt.jvmHeap 1 "warnings" = some (.ext (.listVal expW)) ∧
      drdGetField? endSt.jvmHeap 1 "cellState" = some (.ext (.cellStateVal expC)) ∧
      drdGetField? endSt.jvmHeap 1 "format" = some (.ext (.fixedFormatVal expF)) := by
  intro expW expC expF
  let jh0 := drdMkSuccHeap origW origC origF
  have hCopy : ∀ (f : Nat) (locs : Nat → DrdVal),
      locs 0 = .heapRef 0 → locs 1 = .ext (.listVal expW) →
      locs 2 = .ext (.cellStateVal expC) → locs 3 = .ext (.fixedFormatVal expF) →
      ∃ endSt,
        Jvm.runJvmRes drdHooks2 (f + 6) DeserializationResult_Successful_copy_default_prog ⟨21, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        drdGetField? endSt.jvmHeap 1 "warnings" = some (.ext (.listVal expW)) ∧
        drdGetField? endSt.jvmHeap 1 "cellState" = some (.ext (.cellStateVal expC)) ∧
        drdGetField? endSt.jvmHeap 1 "format" = some (.ext (.fixedFormatVal expF)) := by
    intro f locs h0 h1 h2 h3
    rw [drdRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
    rw [drdRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h1]
    rw [drdRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h2]
    rw [drdRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h3]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  have hAfter2 : ∀ (f : Nat) (locs : Nat → DrdVal),
      locs 0 = .heapRef 0 → locs 1 = .ext (.listVal expW) → locs 2 = .ext (.cellStateVal expC) →
      locs 3 = .ext (.fixedFormatVal newF) → locs 4 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes drdHooks2 (f + 13) DeserializationResult_Successful_copy_default_prog ⟨14, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        drdGetField? endSt.jvmHeap 1 "warnings" = some (.ext (.listVal expW)) ∧
        drdGetField? endSt.jvmHeap 1 "cellState" = some (.ext (.cellStateVal expC)) ∧
        drdGetField? endSt.jvmHeap 1 "format" = some (.ext (.fixedFormatVal expF)) := by
    intro f locs h0 h1 h2 h3 h4
    rw [drdRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h4]
    rw [drdRunJvmRes_step_inl rfl rfl rfl]
    rw [drdRunJvmRes_step_inl rfl rfl rfl]
    rw [drdRunJvmRes_ifeq (b := ((mask &&& 4) == 0)) rfl rfl]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 4) == 0))) (fun hm4 => ?_) (fun hm4 => ?_)
    · rw [hm4]; dsimp only
      rw [drdRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
      rw [drdRunJvmRes_step_inl rfl rfl rfl]
      rw [drdRunJvmRes_step_inl rfl rfl rfl]
      exact hCopy f _ (by simp [setLocal, h0]) (by simp [setLocal, h1])
        (by simp [setLocal, h2]) (by simp [setLocal, expF, hm4])
    · rw [hm4]; dsimp only
      exact hCopy (f + 3) locs h0 h1 h2 (by simp [h3, expF, hm4])
  have hAfter1 : ∀ (f : Nat) (locs : Nat → DrdVal),
      locs 0 = .heapRef 0 → locs 1 = .ext (.listVal expW) → locs 2 = .ext (.cellStateVal newC) →
      locs 3 = .ext (.fixedFormatVal newF) → locs 4 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes drdHooks2 (f + 20) DeserializationResult_Successful_copy_default_prog ⟨7, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        drdGetField? endSt.jvmHeap 1 "warnings" = some (.ext (.listVal expW)) ∧
        drdGetField? endSt.jvmHeap 1 "cellState" = some (.ext (.cellStateVal expC)) ∧
        drdGetField? endSt.jvmHeap 1 "format" = some (.ext (.fixedFormatVal expF)) := by
    intro f locs h0 h1 h2 h3 h4
    rw [drdRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h4]
    rw [drdRunJvmRes_step_inl rfl rfl rfl]
    rw [drdRunJvmRes_step_inl rfl rfl rfl]
    rw [drdRunJvmRes_ifeq (b := ((mask &&& 2) == 0)) rfl rfl]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 2) == 0))) (fun hm2 => ?_) (fun hm2 => ?_)
    · rw [hm2]; dsimp only
      rw [drdRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
      rw [drdRunJvmRes_step_inl rfl rfl rfl]
      rw [drdRunJvmRes_step_inl rfl rfl rfl]
      exact hAfter2 f _ (by simp [setLocal, h0]) (by simp [setLocal, h1])
        (by simp [setLocal, expC, hm2]) (by simp [setLocal, h3]) (by simp [setLocal, h4])
    · rw [hm2]; dsimp only
      exact hAfter2 (f + 3) locs h0 h1 (by simp [h2, expC, hm2]) h3 h4
  let locs0 :=
    (drdInitJvmState
      [(0, .heapRef 0), (1, .ext (.listVal newW)), (2, .ext (.cellStateVal newC)),
       (3, .ext (.fixedFormatVal newF)), (4, .i32 mask), (5, .null)] hp jh0).locals
  change ∃ endSt, Jvm.runJvmRes drdHooks2 40 DeserializationResult_Successful_copy_default_prog ⟨0, [], locs0, jh0, hp⟩ = _ ∧ _
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_ifeq (b := ((mask &&& 1) == 0)) rfl rfl]
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 1) == 0))) (fun hm1 => ?_) (fun hm1 => ?_)
  · rw [hm1]; dsimp only
    rw [drdRunJvmRes_step_inl rfl rfl rfl]
    rw [drdRunJvmRes_step_inl rfl rfl rfl]
    rw [drdRunJvmRes_step_inl rfl rfl rfl]
    exact hAfter1 13 _ (by rfl) (by simp [setLocal, expW, hm1]) (by rfl) (by rfl) (by rfl)
  · rw [hm1]; dsimp only
    exact hAfter1 16 locs0 (by rfl)
      (by simp [locs0, drdInitJvmState, Jvm.initJvmState, List.foldl, setLocal, expW, hm1])
      (by rfl) (by rfl) (by rfl)

theorem deserializationResultSuccessful_toString_equiv (w c f : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 15 DeserializationResult_Successful_toString_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkSuccHeap w c f)) =
        some (.str ("Successful(warnings=" ++ hp.listStr w ++ ", cellState=" ++
          hp.cellStateStr c ++ ", format=" ++ hp.formatStr f ++ ")"), endSt) := by
  have h :
      ∃ endSt,
        Jvm.runJvmRes drdBaseHooks 15 DeserializationResult_Successful_toString_prog
          (drdInitJvmState [(0, .heapRef 0)] hp (drdMkSuccHeap w c f)) =
          some (.str ("Successful(warnings=" ++ (hp.listStr w ++ (", cellState=" ++
            (hp.cellStateStr c ++ (", format=" ++ (hp.formatStr f ++ ")")))))), endSt) := by
    jvm_prove
  simpa only [String.append_assoc] using h

theorem deserializationResultSuccessful_hashCode_equiv (w c f : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 30 DeserializationResult_Successful_hashCode_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkSuccHeap w c f)) =
        some (.i32 (((hp.listHash w * 31 + hp.cellStateHash c) * 31) + hp.formatHash f), endSt) := by
  jvm_prove

theorem deserializationResultSuccessful_equals_refl_equiv (w c f : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Successful_equals_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp (drdMkSuccHeap w c f)) =
        some (.i32 1, endSt) := by
  jvm_prove

theorem deserializationResultSuccessful_equals_null_equiv (w c f : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 15 DeserializationResult_Successful_equals_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .null)] hp (drdMkSuccHeap w c f)) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem deserializationResultSuccessful_equals_otherClass_equiv (w c f : Nat) (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/model/DeserializationResult$Successful"
            [("format", .ext (.fixedFormatVal f)),
             ("cellState", .ext (.cellStateVal c)),
             ("warnings", .ext (.listVal w))],
          .instance "java/lang/Object" []
        ] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 15 DeserializationResult_Successful_equals_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem deserializationResultSuccessful_equals_fields_equiv
    (w1 w2 c1 c2 f1 f2 : Nat) (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/model/DeserializationResult$Successful"
            [("format", .ext (.fixedFormatVal f1)),
             ("cellState", .ext (.cellStateVal c1)),
             ("warnings", .ext (.listVal w1))],
          .instance "com/alexvanyo/composelife/model/DeserializationResult$Successful"
            [("format", .ext (.fixedFormatVal f2)),
             ("cellState", .ext (.cellStateVal c2)),
             ("warnings", .ext (.listVal w2))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 45 DeserializationResult_Successful_equals_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 (if w1 == w2 && c1 == c2 && f1 == f2 then 1 else 0), endSt) := by
  intro jh
  refine Jvm.runJvmRes_exists_of_fast _ _ _ _ _ rfl ?_
  let locs2 := setLocal (drdInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh).locals 2 (.heapRef 1)
  have h0to17 : ∀ k,
      Jvm.runJvmResFast drdBaseHooks (k + 13) DeserializationResult_Successful_equals_prog
        0 DeserializationResult_Successful_equals_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
      Jvm.runJvmResFast drdBaseHooks k DeserializationResult_Successful_equals_prog 17
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
          DeserializationResult_Successful_equals_prog.drop 18)
        ⟨17, [.ext (.listVal w2), .ext (.listVal w1)], locs2, jh, hp⟩ := fun _ => by jvm_rfl
  rw [h0to17 32]
  rw [Jvm.runJvmResFast_step_of_stepInstr drdBaseHooks rfl (by simp)
    (Jvm.stepInstr_areEqual drdBaseHooks (a := .ext (.listVal w1)) (b := .ext (.listVal w2))
      (drdBeqExt_list_self w1) (drdBeqExt_list_self w2)) rfl]
  have hWEq : Jvm.JvmVal.beqVal drdBaseHooks.beqExt (.ext (.listVal w1)) (.ext (.listVal w2)) = (w1 == w2) := rfl
  rw [hWEq]
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (w1 == w2))) (fun hw => ?_) (fun hw => ?_)
  · rw [hw]; simp only [Bool.false_and]
    jvm_rfl
  · rw [hw]; simp only [Bool.true_and]
    have h18to25 : ∀ k,
        Jvm.runJvmResFast drdBaseHooks (k + 5) DeserializationResult_Successful_equals_prog 18
          (DeserializationResult_Successful_equals_prog.drop 18)
          ⟨18, [.bool true], locs2, jh, hp⟩ =
        Jvm.runJvmResFast drdBaseHooks k DeserializationResult_Successful_equals_prog 25
          (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
            DeserializationResult_Successful_equals_prog.drop 26)
          ⟨25, [.ext (.cellStateVal c2), .ext (.cellStateVal c1)], locs2, jh, hp⟩ := fun _ => by jvm_rfl
    rw [h18to25 26]
    rw [Jvm.runJvmResFast_step_of_stepInstr drdBaseHooks rfl (by simp)
      (Jvm.stepInstr_areEqual drdBaseHooks (a := .ext (.cellStateVal c1)) (b := .ext (.cellStateVal c2))
        (drdBeqExt_cellState_self c1) (drdBeqExt_cellState_self c2)) rfl]
    have hCEq :
        Jvm.JvmVal.beqVal drdBaseHooks.beqExt (.ext (.cellStateVal c1)) (.ext (.cellStateVal c2)) = (c1 == c2) := rfl
    rw [hCEq]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (c1 == c2))) (fun hc => ?_) (fun hc => ?_)
    · rw [hc]; simp only [Bool.false_and]
      jvm_rfl
    · rw [hc]; simp only [Bool.true_and]
      have h26to33 : ∀ k,
          Jvm.runJvmResFast drdBaseHooks (k + 5) DeserializationResult_Successful_equals_prog 26
            (DeserializationResult_Successful_equals_prog.drop 26)
            ⟨26, [.bool true], locs2, jh, hp⟩ =
          Jvm.runJvmResFast drdBaseHooks k DeserializationResult_Successful_equals_prog 33
            (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
              DeserializationResult_Successful_equals_prog.drop 34)
            ⟨33, [.ext (.fixedFormatVal f2), .ext (.fixedFormatVal f1)], locs2, jh, hp⟩ := fun _ => by jvm_rfl
      rw [h26to33 20]
      rw [Jvm.runJvmResFast_step_of_stepInstr drdBaseHooks rfl (by simp)
        (Jvm.stepInstr_areEqual drdBaseHooks (a := .ext (.fixedFormatVal f1)) (b := .ext (.fixedFormatVal f2))
          (drdBeqExt_format_self f1) (drdBeqExt_format_self f2)) rfl]
      have hFEq :
          Jvm.JvmVal.beqVal drdBaseHooks.beqExt (.ext (.fixedFormatVal f1)) (.ext (.fixedFormatVal f2)) =
            (f1 == f2) := rfl
      rw [hFEq]
      refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (f1 == f2))) (fun hf => ?_) (fun hf => ?_)
      · rw [hf]; jvm_rfl
      · rw [hf]; jvm_rfl

theorem deserializationResultSuccessful_writeSelf_equiv
    (w c f encId : Nat) (descName ser0 ser2 : String) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdHooks1 45 DeserializationResult_Successful_write_Self_ComposeLife_algorithm_prog
        (drdInitJvmState
          [(0, .heapRef 1), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))]
          hp (drdMkSuccSerHeap w c f descName ser0 ser2)) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .serializable encId descName 2 ser2 (.ext (.fixedFormatVal f)) ::
        .serializable encId descName 1 "com/alexvanyo/composelife/model/JsonCellStateSerialization"
          (.ext (.cellStateVal c)) ::
        .serializable encId descName 0 ser0 (.ext (.listVal w)) ::
        hp.encodedElems := by
  jvm_prove

theorem deserializationResultSuccessful_init_1_equiv
    (seen : UInt32) (hseen : (7 &&& seen) == 7) (w c f : Nat) (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Successful" []] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 25 DeserializationResult_Successful_init_1_prog
        (drdInitJvmState
          [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.listVal w)),
           (3, .ext (.cellStateVal c)), (4, .ext (.fixedFormatVal f)), (5, .null)]
          hp jh) =
        some (.unit, endSt) ∧
      drdGetField? endSt.jvmHeap 0 "warnings" = some (.ext (.listVal w)) ∧
      drdGetField? endSt.jvmHeap 0 "cellState" = some (.ext (.cellStateVal c)) ∧
      drdGetField? endSt.jvmHeap 0 "format" = some (.ext (.fixedFormatVal f)) := by
  intro jh
  have hEq : (7 == (7 &&& seen)) = true := by
    have h7 : (7 &&& seen) = 7 := beq_iff_eq.mp hseen
    rw [h7]; rfl
  let locs :=
    (drdInitJvmState
      [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.listVal w)),
       (3, .ext (.cellStateVal c)), (4, .ext (.fixedFormatVal f)), (5, .null)]
      hp jh).locals
  change ∃ endSt, Jvm.runJvmRes drdBaseHooks 25 DeserializationResult_Successful_init_1_prog ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_if_icmpeq rfl]
  rw [hEq]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem deserializationResultSuccessful_init_1_missingField_traps
    (seen : UInt32) (hbad : (7 == (7 &&& seen)) = false) (w c f : Nat) (descName : String) (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Successful" []],
        statics := [
          ("com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer",
            "descriptor", .ext (.serialDescriptor descName))
        ] }
    Jvm.runJvmRes drdHooks1 25 DeserializationResult_Successful_init_1_prog
      (drdInitJvmState
        [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.listVal w)),
         (3, .ext (.cellStateVal c)), (4, .ext (.fixedFormatVal f)), (5, .null)]
        hp jh) = none := by
  intro jh
  let locs :=
    (drdInitJvmState
      [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.listVal w)),
       (3, .ext (.cellStateVal c)), (4, .ext (.fixedFormatVal f)), (5, .null)]
      hp jh).locals
  change Jvm.runJvmRes drdHooks1 25 DeserializationResult_Successful_init_1_prog ⟨0, [], locs, jh, hp⟩ = none
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_if_icmpeq rfl]
  rw [hbad]
  rfl

theorem deserializationResultSuccessful_childSerializers_anonymous_equiv (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 15 DeserializationResult_Successful__childSerializers__anonymous__prog
        (drdInitJvmState [] hp {}) =
        some (.heapRef 0, endSt) ∧
      drdGetField? endSt.jvmHeap 0 "element" =
        some (.ext (.kSerializer "com/alexvanyo/composelife/parameterizedstring/ParameterizedString")) := by
  jvm_prove

theorem deserializationResultSuccessful_childSerializers_anonymous_0_equiv (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Successful__childSerializers__anonymous__0_prog
        (drdInitJvmState [] hp {}) =
        some (.ext (.kSerializer "com/alexvanyo/composelife/model/CellStateFormat$FixedFormat"), endSt) := by
  jvm_prove

theorem deserializationResultSuccessful_accessChildSerializers_equiv
    (w c f : Nat) (descName ser0 ser2 : String) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Successful_access_get_childSerializers_cp_prog
        (drdInitJvmState [] hp (drdMkSuccSerHeap w c f descName ser0 ser2)) =
        some (.heapRef 2, endSt) := by
  jvm_prove

theorem deserializationResultSuccessful_clinit_equiv (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdHooks2 35 DeserializationResult_Successful_clinit_prog
        (drdInitJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/DeserializationResult$Successful" "Companion" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "com/alexvanyo/composelife/model/DeserializationResult$Successful$Companion" []) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/DeserializationResult$Successful" "$childSerializers" =
        some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 =
        some (.objArray "kotlin/Lazy"
          #[.ext (.lazyVal "PUBLICATION"
              "REF_invokeStatic com/alexvanyo/composelife/model/DeserializationResult$Successful._childSerializers$_anonymous_:()Lkotlinx/serialization/KSerializer;"),
            .null,
            .ext (.lazyVal "PUBLICATION"
              "REF_invokeStatic com/alexvanyo/composelife/model/DeserializationResult$Successful._childSerializers$_anonymous_$0:()Lkotlinx/serialization/KSerializer;")]) := by
  jvm_prove

/-! ### 3. `DeserializationResult$Successful$$serializer` (9 programs) -/

theorem deserializationResultSuccessfulSerializer_init_equiv (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer" []] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Successful__serializer_init_prog
        (drdInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.unit, endSt) := by
  jvm_prove

theorem deserializationResultSuccessfulSerializer_serialize_equiv
    (w c f encId : Nat) (descName ser0 ser2 : String) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdHooks2 30 DeserializationResult_Successful__serializer_serialize_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 1)]
          hp (drdMkSuccSerHeap w c f descName ser0 ser2)) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId descName ::
        .serializable encId descName 2 ser2 (.ext (.fixedFormatVal f)) ::
        .serializable encId descName 1 "com/alexvanyo/composelife/model/JsonCellStateSerialization"
          (.ext (.cellStateVal c)) ::
        .serializable encId descName 0 ser0 (.ext (.listVal w)) ::
        .beginStructure encId descName ::
        hp.encodedElems := by
  jvm_prove

theorem deserializationResultSuccessfulSerializer_deserialize_seq_equiv
    (w c f decId : Nat) (descName ser0 ser2 : String) (hp : DrdHeap) :
    let hp0 : DrdHeap :=
      { hp with
        decodeSeq := true
        decodeSerializable := fun idx _ =>
          match idx with
          | 0 => .ext (.listVal w)
          | 1 => .ext (.cellStateVal c)
          | _ => .ext (.fixedFormatVal f) }
    ∃ endSt,
      Jvm.runJvmRes drdHooks1 90 DeserializationResult_Successful__serializer_deserialize_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (drdMkSuccSerHeap 0 0 0 descName ser0 ser2)) =
        some (.heapRef 3, endSt) ∧
      drdGetField? endSt.jvmHeap 3 "warnings" = some (.ext (.listVal w)) ∧
      drdGetField? endSt.jvmHeap 3 "cellState" = some (.ext (.cellStateVal c)) ∧
      drdGetField? endSt.jvmHeap 3 "format" = some (.ext (.fixedFormatVal f)) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ descName) :: ("begin:" ++ descName) :: hp.decoderEvents := by
  jvm_prove

theorem deserializationResultSuccessfulSerializer_deserialize_loop_equiv
    (w c f decId : Nat) (descName ser0 ser2 : String) (hp : DrdHeap) :
    let hp0 : DrdHeap :=
      { hp with
        decodeSeq := false
        decodeIndices := [2, 0, 1, 0xFFFFFFFF]
        decodeSerializable := fun idx _ =>
          match idx with
          | 0 => .ext (.listVal w)
          | 1 => .ext (.cellStateVal c)
          | _ => .ext (.fixedFormatVal f) }
    ∃ endSt,
      Jvm.runJvmRes drdHooks1 130 DeserializationResult_Successful__serializer_deserialize_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (drdMkSuccSerHeap 0 0 0 descName ser0 ser2)) =
        some (.heapRef 3, endSt) ∧
      drdGetField? endSt.jvmHeap 3 "warnings" = some (.ext (.listVal w)) ∧
      drdGetField? endSt.jvmHeap 3 "cellState" = some (.ext (.cellStateVal c)) ∧
      drdGetField? endSt.jvmHeap 3 "format" = some (.ext (.fixedFormatVal f)) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ descName) :: ("begin:" ++ descName) :: hp.decoderEvents := by
  jvm_prove

theorem deserializationResultSuccessfulSerializer_deserialize_unknownField_throws
    (decId : Nat) (descName ser0 ser2 : String) (badIdx : UInt32) (tail : List UInt32) (hp : DrdHeap)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) (h1 : badIdx ≠ 1) (h2 : badIdx ≠ 2) :
    let hp0 : DrdHeap :=
      { hp with decodeSeq := false, decodeIndices := badIdx :: tail }
    ∃ endSt,
      Jvm.runJvmResWithHandlers drdHooks1 [] (fun _ _ => none) 60
        DeserializationResult_Successful__serializer_deserialize_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (drdMkSuccSerHeap 0 0 0 descName ser0 ser2)) =
        some (.thrown (.heapRef 3), endSt) ∧
      endSt.jvmHeap.get? 3 =
        some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)]) := by
  intro hp0
  let jh0 := drdMkSuccSerHeap 0 0 0 descName ser0 ser2
  let locs77 :=
    setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      (drdInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0 jh0).locals
      2 (.ext (.serialDescriptor descName)))
      3 (.i32 1)) 5 (.i32 0)) 6 .null) 7 .null) 8 .null)
      9 (.ext (.compositeDecoder decId))) 10 (.heapRef 2)) 4 (.i32 badIdx)
  let hp77 : DrdHeap :=
    { hp0 with decodeIndices := tail, decoderEvents := ("begin:" ++ descName) :: hp.decoderEvents }
  refine Jvm.runJvmResWithHandlers_exists_of_proj drdHooks1 [] (fun _ _ => none) 60
    DeserializationResult_Successful__serializer_deserialize_prog _ (.thrown (.heapRef 3))
    (fun st => st.jvmHeap.get? 3)
    (some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)])) rfl ?_
  have h0to77 : ∀ k,
      Jvm.runJvmResWithHandlersFast drdHooks1 [] (fun _ _ => none) (k + 31)
        DeserializationResult_Successful__serializer_deserialize_prog 0
        DeserializationResult_Successful__serializer_deserialize_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0 jh0) =
      Jvm.runJvmResWithHandlersFast drdHooks1 [] (fun _ _ => none) k
        DeserializationResult_Successful__serializer_deserialize_prog 77
        (.tableswitch (-1) [78, 81, 98, 112] 129 ::
          DeserializationResult_Successful__serializer_deserialize_prog.drop 78)
        ⟨77, [.i32 badIdx], locs77, jh0, hp77⟩ := fun _ => by jvm_rfl
  rw [h0to77 29]
  rw [drdRunWithHandlersFast_tableswitch (drdTableswitchTarget_succ_unknown badIdx hneg h0 h1 h2)]
  jvm_rfl

theorem deserializationResultSuccessfulSerializer_getDescriptor_equiv
    (w c f : Nat) (descName ser0 ser2 : String) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Successful__serializer_getDescriptor_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkSuccSerHeap w c f descName ser0 ser2)) =
        some (.ext (.serialDescriptor descName), endSt) := by
  jvm_prove

theorem deserializationResultSuccessfulSerializer_childSerializers_equiv
    (w c f : Nat) (descName ser0 ser2 : String) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdHooks1 35 DeserializationResult_Successful__serializer_childSerializers_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkSuccSerHeap w c f descName ser0 ser2)) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.kSerializer ser0),
            .ext (.kSerializer "com/alexvanyo/composelife/model/JsonCellStateSerialization"),
            .ext (.kSerializer ser2)]) := by
  jvm_prove

theorem deserializationResultSuccessfulSerializer_typeParametersSerializers_equiv (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer" []] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Successful__serializer_typeParametersSerializers_prog
        (drdInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.objArray "kotlinx/serialization/KSerializer" #[]) := by
  jvm_prove

theorem deserializationResultSuccessfulSerializer_serialize_1_equiv
    (w c f encId : Nat) (descName ser0 ser2 : String) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdHooks3 15 DeserializationResult_Successful__serializer_serialize_1_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 1)]
          hp (drdMkSuccSerHeap w c f descName ser0 ser2)) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId descName ::
        .serializable encId descName 2 ser2 (.ext (.fixedFormatVal f)) ::
        .serializable encId descName 1 "com/alexvanyo/composelife/model/JsonCellStateSerialization"
          (.ext (.cellStateVal c)) ::
        .serializable encId descName 0 ser0 (.ext (.listVal w)) ::
        .beginStructure encId descName ::
        hp.encodedElems := by
  jvm_prove

theorem deserializationResultSuccessfulSerializer_deserialize_1_equiv
    (w c f decId : Nat) (descName ser0 ser2 : String) (hp : DrdHeap) :
    let hp0 : DrdHeap :=
      { hp with
        decodeSeq := true
        decodeSerializable := fun idx _ =>
          match idx with
          | 0 => .ext (.listVal w)
          | 1 => .ext (.cellStateVal c)
          | _ => .ext (.fixedFormatVal f) }
    ∃ endSt,
      Jvm.runJvmRes drdHooks3 15 DeserializationResult_Successful__serializer_deserialize_1_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (drdMkSuccSerHeap 0 0 0 descName ser0 ser2)) =
        some (.heapRef 3, endSt) ∧
      drdGetField? endSt.jvmHeap 3 "warnings" = some (.ext (.listVal w)) ∧
      drdGetField? endSt.jvmHeap 3 "cellState" = some (.ext (.cellStateVal c)) ∧
      drdGetField? endSt.jvmHeap 3 "format" = some (.ext (.fixedFormatVal f)) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ descName) :: ("begin:" ++ descName) :: hp.decoderEvents := by
  jvm_prove

theorem deserializationResultSuccessfulSerializer_clinit_equiv (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdHooks1 40 DeserializationResult_Successful__serializer_clinit_prog
        (drdInitJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer" "INSTANCE" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer" []) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer" "descriptor" =
        some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:format", .bool false), ("elem:cellState", .bool false), ("elem:warnings", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.model.DeserializationResult.Successful"),
           ("generatedSerializer", .heapRef 0), ("elementsCount", .i32 3)]) := by
  jvm_prove

/-! ### 4. `DeserializationResult$Successful$Companion` (3 programs) -/

theorem deserializationResultSuccessfulCompanion_init_equiv (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Successful$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Successful_Companion_init_prog
        (drdInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.unit, endSt) := by
  jvm_prove

theorem deserializationResultSuccessfulCompanion_serializer_equiv (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/model/DeserializationResult$Successful$Companion" [],
          .instance "com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer" []
        ],
        statics := [
          ("com/alexvanyo/composelife/model/DeserializationResult$Successful$$serializer",
            "INSTANCE", .heapRef 1)
        ] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Successful_Companion_serializer_prog
        (drdInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.heapRef 1, endSt) := by
  jvm_prove

theorem deserializationResultSuccessfulCompanion_init_1_equiv (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Successful$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes drdHooks1 10 DeserializationResult_Successful_Companion_init_1_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .null)] hp jh) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### 5. `DeserializationResult$Unsuccessful` (16 programs) -/

theorem deserializationResultUnsuccessful_init_equiv (w e : Nat) (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful" []] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 25 DeserializationResult_Unsuccessful_init_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .ext (.listVal w)), (2, .ext (.listVal e))] hp jh) =
        some (.unit, endSt) ∧
      drdGetField? endSt.jvmHeap 0 "warnings" = some (.ext (.listVal w)) ∧
      drdGetField? endSt.jvmHeap 0 "errors" = some (.ext (.listVal e)) := by
  jvm_prove

theorem deserializationResultUnsuccessful_getWarnings_equiv (w e : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Unsuccessful_getWarnings_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkUnsuccHeap w e)) =
        some (.ext (.listVal w), endSt) := by
  jvm_prove

theorem deserializationResultUnsuccessful_getErrors_equiv (w e : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Unsuccessful_getErrors_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkUnsuccHeap w e)) =
        some (.ext (.listVal e), endSt) := by
  jvm_prove

theorem deserializationResultUnsuccessful_component1_equiv (w e : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Unsuccessful_component1_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkUnsuccHeap w e)) =
        some (.ext (.listVal w), endSt) := by
  jvm_prove

theorem deserializationResultUnsuccessful_component2_equiv (w e : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Unsuccessful_component2_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkUnsuccHeap w e)) =
        some (.ext (.listVal e), endSt) := by
  jvm_prove

theorem deserializationResultUnsuccessful_copy_equiv
    (origW newW origE newE : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdHooks1 25 DeserializationResult_Unsuccessful_copy_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .ext (.listVal newW)), (2, .ext (.listVal newE))]
          hp (drdMkUnsuccHeap origW origE)) =
        some (.heapRef 1, endSt) ∧
      drdGetField? endSt.jvmHeap 1 "warnings" = some (.ext (.listVal newW)) ∧
      drdGetField? endSt.jvmHeap 1 "errors" = some (.ext (.listVal newE)) := by
  jvm_prove

theorem deserializationResultUnsuccessful_copy_default_equiv
    (origW newW origE newE : Nat) (mask : UInt32) (hp : DrdHeap) :
    let expW := if (mask &&& 1) == 0 then newW else origW
    let expE := if (mask &&& 2) == 0 then newE else origE
    ∃ endSt,
      Jvm.runJvmRes drdHooks2 30 DeserializationResult_Unsuccessful_copy_default_prog
        (drdInitJvmState
          [(0, .heapRef 0), (1, .ext (.listVal newW)), (2, .ext (.listVal newE)),
           (3, .i32 mask), (4, .null)]
          hp (drdMkUnsuccHeap origW origE)) =
        some (.heapRef 1, endSt) ∧
      drdGetField? endSt.jvmHeap 1 "warnings" = some (.ext (.listVal expW)) ∧
      drdGetField? endSt.jvmHeap 1 "errors" = some (.ext (.listVal expE)) := by
  intro expW expE
  let jh0 := drdMkUnsuccHeap origW origE
  have hCopy : ∀ (f : Nat) (locs : Nat → DrdVal),
      locs 0 = .heapRef 0 → locs 1 = .ext (.listVal expW) → locs 2 = .ext (.listVal expE) →
      ∃ endSt,
        Jvm.runJvmRes drdHooks2 (f + 5) DeserializationResult_Unsuccessful_copy_default_prog ⟨14, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        drdGetField? endSt.jvmHeap 1 "warnings" = some (.ext (.listVal expW)) ∧
        drdGetField? endSt.jvmHeap 1 "errors" = some (.ext (.listVal expE)) := by
    intro f locs h0 h1 h2
    rw [drdRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
    rw [drdRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h1]
    rw [drdRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h2]
    exact ⟨_, rfl, rfl, rfl⟩
  have hAfter1 : ∀ (f : Nat) (locs : Nat → DrdVal),
      locs 0 = .heapRef 0 → locs 1 = .ext (.listVal expW) →
      locs 2 = .ext (.listVal newE) → locs 3 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes drdHooks2 (f + 12) DeserializationResult_Unsuccessful_copy_default_prog ⟨7, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        drdGetField? endSt.jvmHeap 1 "warnings" = some (.ext (.listVal expW)) ∧
        drdGetField? endSt.jvmHeap 1 "errors" = some (.ext (.listVal expE)) := by
    intro f locs h0 h1 h2 h3
    rw [drdRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h3]
    rw [drdRunJvmRes_step_inl rfl rfl rfl]
    rw [drdRunJvmRes_step_inl rfl rfl rfl]
    rw [drdRunJvmRes_ifeq (b := ((mask &&& 2) == 0)) rfl rfl]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 2) == 0))) (fun hm2 => ?_) (fun hm2 => ?_)
    · rw [hm2]; dsimp only
      rw [drdRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
      rw [drdRunJvmRes_step_inl rfl rfl rfl]
      rw [drdRunJvmRes_step_inl rfl rfl rfl]
      exact hCopy f _ (by simp [setLocal, h0]) (by simp [setLocal, h1]) (by simp [setLocal, expE, hm2])
    · rw [hm2]; dsimp only
      exact hCopy (f + 3) locs h0 h1 (by simp [h2, expE, hm2])
  let locs0 :=
    (drdInitJvmState
      [(0, .heapRef 0), (1, .ext (.listVal newW)), (2, .ext (.listVal newE)),
       (3, .i32 mask), (4, .null)] hp jh0).locals
  change ∃ endSt, Jvm.runJvmRes drdHooks2 30 DeserializationResult_Unsuccessful_copy_default_prog ⟨0, [], locs0, jh0, hp⟩ = _ ∧ _
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_ifeq (b := ((mask &&& 1) == 0)) rfl rfl]
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 1) == 0))) (fun hm1 => ?_) (fun hm1 => ?_)
  · rw [hm1]; dsimp only
    rw [drdRunJvmRes_step_inl rfl rfl rfl]
    rw [drdRunJvmRes_step_inl rfl rfl rfl]
    rw [drdRunJvmRes_step_inl rfl rfl rfl]
    exact hAfter1 11 _ (by rfl) (by simp [setLocal, expW, hm1]) (by rfl) (by rfl)
  · rw [hm1]; dsimp only
    exact hAfter1 14 locs0 (by rfl)
      (by simp [locs0, drdInitJvmState, Jvm.initJvmState, List.foldl, setLocal, expW, hm1])
      (by rfl) (by rfl)

theorem deserializationResultUnsuccessful_toString_equiv (w e : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 15 DeserializationResult_Unsuccessful_toString_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkUnsuccHeap w e)) =
        some (.str ("Unsuccessful(warnings=" ++ hp.listStr w ++ ", errors=" ++ hp.listStr e ++ ")"), endSt) := by
  have h :
      ∃ endSt,
        Jvm.runJvmRes drdBaseHooks 15 DeserializationResult_Unsuccessful_toString_prog
          (drdInitJvmState [(0, .heapRef 0)] hp (drdMkUnsuccHeap w e)) =
          some (.str ("Unsuccessful(warnings=" ++ (hp.listStr w ++ (", errors=" ++ (hp.listStr e ++ ")")))) , endSt) := by
    jvm_prove
  simpa only [String.append_assoc] using h

theorem deserializationResultUnsuccessful_hashCode_equiv (w e : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 25 DeserializationResult_Unsuccessful_hashCode_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkUnsuccHeap w e)) =
        some (.i32 (hp.listHash w * 31 + hp.listHash e), endSt) := by
  jvm_prove

theorem deserializationResultUnsuccessful_equals_refl_equiv (w e : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Unsuccessful_equals_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp (drdMkUnsuccHeap w e)) =
        some (.i32 1, endSt) := by
  jvm_prove

theorem deserializationResultUnsuccessful_equals_null_equiv (w e : Nat) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 15 DeserializationResult_Unsuccessful_equals_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .null)] hp (drdMkUnsuccHeap w e)) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem deserializationResultUnsuccessful_equals_otherClass_equiv (w e : Nat) (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful"
            [("errors", .ext (.listVal e)), ("warnings", .ext (.listVal w))],
          .instance "java/lang/Object" []
        ] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 15 DeserializationResult_Unsuccessful_equals_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem deserializationResultUnsuccessful_equals_fields_equiv
    (w1 w2 e1 e2 : Nat) (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful"
            [("errors", .ext (.listVal e1)), ("warnings", .ext (.listVal w1))],
          .instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful"
            [("errors", .ext (.listVal e2)), ("warnings", .ext (.listVal w2))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 35 DeserializationResult_Unsuccessful_equals_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 (if w1 == w2 && e1 == e2 then 1 else 0), endSt) := by
  intro jh
  refine Jvm.runJvmRes_exists_of_fast _ _ _ _ _ rfl ?_
  let locs2 := setLocal (drdInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh).locals 2 (.heapRef 1)
  have h0to17 : ∀ k,
      Jvm.runJvmResFast drdBaseHooks (k + 13) DeserializationResult_Unsuccessful_equals_prog
        0 DeserializationResult_Unsuccessful_equals_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
      Jvm.runJvmResFast drdBaseHooks k DeserializationResult_Unsuccessful_equals_prog 17
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
          DeserializationResult_Unsuccessful_equals_prog.drop 18)
        ⟨17, [.ext (.listVal w2), .ext (.listVal w1)], locs2, jh, hp⟩ := fun _ => by jvm_rfl
  rw [h0to17 22]
  rw [Jvm.runJvmResFast_step_of_stepInstr drdBaseHooks rfl (by simp)
    (Jvm.stepInstr_areEqual drdBaseHooks (a := .ext (.listVal w1)) (b := .ext (.listVal w2))
      (drdBeqExt_list_self w1) (drdBeqExt_list_self w2)) rfl]
  have hWEq : Jvm.JvmVal.beqVal drdBaseHooks.beqExt (.ext (.listVal w1)) (.ext (.listVal w2)) = (w1 == w2) := rfl
  rw [hWEq]
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (w1 == w2))) (fun hw => ?_) (fun hw => ?_)
  · rw [hw]; simp only [Bool.false_and]
    jvm_rfl
  · rw [hw]; simp only [Bool.true_and]
    have h18to25 : ∀ k,
        Jvm.runJvmResFast drdBaseHooks (k + 5) DeserializationResult_Unsuccessful_equals_prog 18
          (DeserializationResult_Unsuccessful_equals_prog.drop 18)
          ⟨18, [.bool true], locs2, jh, hp⟩ =
        Jvm.runJvmResFast drdBaseHooks k DeserializationResult_Unsuccessful_equals_prog 25
          (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
            DeserializationResult_Unsuccessful_equals_prog.drop 26)
          ⟨25, [.ext (.listVal e2), .ext (.listVal e1)], locs2, jh, hp⟩ := fun _ => by jvm_rfl
    rw [h18to25 16]
    rw [Jvm.runJvmResFast_step_of_stepInstr drdBaseHooks rfl (by simp)
      (Jvm.stepInstr_areEqual drdBaseHooks (a := .ext (.listVal e1)) (b := .ext (.listVal e2))
        (drdBeqExt_list_self e1) (drdBeqExt_list_self e2)) rfl]
    have hEEq : Jvm.JvmVal.beqVal drdBaseHooks.beqExt (.ext (.listVal e1)) (.ext (.listVal e2)) = (e1 == e2) := rfl
    rw [hEEq]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (e1 == e2))) (fun he => ?_) (fun he => ?_)
    · rw [he]; jvm_rfl
    · rw [he]; jvm_rfl

theorem deserializationResultUnsuccessful_writeSelf_equiv
    (w e encId : Nat) (descName ser0 ser1 : String) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdHooks1 35 DeserializationResult_Unsuccessful_write_Self_ComposeLife_algorithm_prog
        (drdInitJvmState
          [(0, .heapRef 1), (1, .ext (.compositeEncoder encId)), (2, .ext (.serialDescriptor descName))]
          hp (drdMkUnsuccSerHeap w e descName ser0 ser1)) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .serializable encId descName 1 ser1 (.ext (.listVal e)) ::
        .serializable encId descName 0 ser0 (.ext (.listVal w)) ::
        hp.encodedElems := by
  jvm_prove

theorem deserializationResultUnsuccessful_init_1_equiv
    (seen : UInt32) (hseen : (3 &&& seen) == 3) (w e : Nat) (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful" []] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 25 DeserializationResult_Unsuccessful_init_1_prog
        (drdInitJvmState
          [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.listVal w)), (3, .ext (.listVal e)), (4, .null)]
          hp jh) =
        some (.unit, endSt) ∧
      drdGetField? endSt.jvmHeap 0 "warnings" = some (.ext (.listVal w)) ∧
      drdGetField? endSt.jvmHeap 0 "errors" = some (.ext (.listVal e)) := by
  intro jh
  have hEq : (3 == (3 &&& seen)) = true := by
    have h3 : (3 &&& seen) = 3 := beq_iff_eq.mp hseen
    rw [h3]; rfl
  let locs :=
    (drdInitJvmState
      [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.listVal w)), (3, .ext (.listVal e)), (4, .null)]
      hp jh).locals
  change ∃ endSt, Jvm.runJvmRes drdBaseHooks 25 DeserializationResult_Unsuccessful_init_1_prog ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_if_icmpeq rfl]
  rw [hEq]
  exact ⟨_, rfl, rfl, rfl⟩

theorem deserializationResultUnsuccessful_init_1_missingField_traps
    (seen : UInt32) (hbad : (3 == (3 &&& seen)) = false) (w e : Nat) (descName : String) (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful" []],
        statics := [
          ("com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer",
            "descriptor", .ext (.serialDescriptor descName))
        ] }
    Jvm.runJvmRes drdHooks1 25 DeserializationResult_Unsuccessful_init_1_prog
      (drdInitJvmState
        [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.listVal w)), (3, .ext (.listVal e)), (4, .null)]
        hp jh) = none := by
  intro jh
  let locs :=
    (drdInitJvmState
      [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.listVal w)), (3, .ext (.listVal e)), (4, .null)]
      hp jh).locals
  change Jvm.runJvmRes drdHooks1 25 DeserializationResult_Unsuccessful_init_1_prog ⟨0, [], locs, jh, hp⟩ = none
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_step_inl rfl rfl rfl]
  rw [drdRunJvmRes_if_icmpeq rfl]
  rw [hbad]
  rfl

theorem deserializationResultUnsuccessful_childSerializers_anonymous_equiv (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 15 DeserializationResult_Unsuccessful__childSerializers__anonymous__prog
        (drdInitJvmState [] hp {}) =
        some (.heapRef 0, endSt) ∧
      drdGetField? endSt.jvmHeap 0 "element" =
        some (.ext (.kSerializer "com/alexvanyo/composelife/parameterizedstring/ParameterizedString")) := by
  jvm_prove

theorem deserializationResultUnsuccessful_childSerializers_anonymous_0_equiv (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 15 DeserializationResult_Unsuccessful__childSerializers__anonymous__0_prog
        (drdInitJvmState [] hp {}) =
        some (.heapRef 0, endSt) ∧
      drdGetField? endSt.jvmHeap 0 "element" =
        some (.ext (.kSerializer "com/alexvanyo/composelife/parameterizedstring/ParameterizedString")) := by
  jvm_prove

theorem deserializationResultUnsuccessful_accessChildSerializers_equiv
    (w e : Nat) (descName ser0 ser1 : String) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Unsuccessful_access_get_childSerializers_cp_prog
        (drdInitJvmState [] hp (drdMkUnsuccSerHeap w e descName ser0 ser1)) =
        some (.heapRef 2, endSt) := by
  jvm_prove

theorem deserializationResultUnsuccessful_clinit_equiv (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdHooks2 35 DeserializationResult_Unsuccessful_clinit_prog
        (drdInitJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful" "Companion" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$Companion" []) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful" "$childSerializers" =
        some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 =
        some (.objArray "kotlin/Lazy"
          #[.ext (.lazyVal "PUBLICATION"
              "REF_invokeStatic com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful._childSerializers$_anonymous_:()Lkotlinx/serialization/KSerializer;"),
            .ext (.lazyVal "PUBLICATION"
              "REF_invokeStatic com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful._childSerializers$_anonymous_$0:()Lkotlinx/serialization/KSerializer;")]) := by
  jvm_prove

/-! ### 6. `DeserializationResult$Unsuccessful$$serializer` (9 programs) -/

theorem deserializationResultUnsuccessfulSerializer_init_equiv (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer" []] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Unsuccessful__serializer_init_prog
        (drdInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.unit, endSt) := by
  jvm_prove

theorem deserializationResultUnsuccessfulSerializer_serialize_equiv
    (w e encId : Nat) (descName ser0 ser1 : String) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdHooks2 30 DeserializationResult_Unsuccessful__serializer_serialize_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 1)]
          hp (drdMkUnsuccSerHeap w e descName ser0 ser1)) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId descName ::
        .serializable encId descName 1 ser1 (.ext (.listVal e)) ::
        .serializable encId descName 0 ser0 (.ext (.listVal w)) ::
        .beginStructure encId descName ::
        hp.encodedElems := by
  jvm_prove

theorem deserializationResultUnsuccessfulSerializer_deserialize_seq_equiv
    (w e decId : Nat) (descName ser0 ser1 : String) (hp : DrdHeap) :
    let hp0 : DrdHeap :=
      { hp with
        decodeSeq := true
        decodeSerializable := fun idx _ =>
          match idx with
          | 0 => .ext (.listVal w)
          | _ => .ext (.listVal e) }
    ∃ endSt,
      Jvm.runJvmRes drdHooks1 75 DeserializationResult_Unsuccessful__serializer_deserialize_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (drdMkUnsuccSerHeap 0 0 descName ser0 ser1)) =
        some (.heapRef 3, endSt) ∧
      drdGetField? endSt.jvmHeap 3 "warnings" = some (.ext (.listVal w)) ∧
      drdGetField? endSt.jvmHeap 3 "errors" = some (.ext (.listVal e)) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ descName) :: ("begin:" ++ descName) :: hp.decoderEvents := by
  jvm_prove

theorem deserializationResultUnsuccessfulSerializer_deserialize_loop_equiv
    (w e decId : Nat) (descName ser0 ser1 : String) (hp : DrdHeap) :
    let hp0 : DrdHeap :=
      { hp with
        decodeSeq := false
        decodeIndices := [1, 0, 0xFFFFFFFF]
        decodeSerializable := fun idx _ =>
          match idx with
          | 0 => .ext (.listVal w)
          | _ => .ext (.listVal e) }
    ∃ endSt,
      Jvm.runJvmRes drdHooks1 110 DeserializationResult_Unsuccessful__serializer_deserialize_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (drdMkUnsuccSerHeap 0 0 descName ser0 ser1)) =
        some (.heapRef 3, endSt) ∧
      drdGetField? endSt.jvmHeap 3 "warnings" = some (.ext (.listVal w)) ∧
      drdGetField? endSt.jvmHeap 3 "errors" = some (.ext (.listVal e)) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ descName) :: ("begin:" ++ descName) :: hp.decoderEvents := by
  jvm_prove

theorem deserializationResultUnsuccessfulSerializer_deserialize_unknownField_throws
    (decId : Nat) (descName ser0 ser1 : String) (badIdx : UInt32) (tail : List UInt32) (hp : DrdHeap)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) (h1 : badIdx ≠ 1) :
    let hp0 : DrdHeap :=
      { hp with decodeSeq := false, decodeIndices := badIdx :: tail }
    ∃ endSt,
      Jvm.runJvmResWithHandlers drdHooks1 [] (fun _ _ => none) 60
        DeserializationResult_Unsuccessful__serializer_deserialize_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (drdMkUnsuccSerHeap 0 0 descName ser0 ser1)) =
        some (.thrown (.heapRef 3), endSt) ∧
      endSt.jvmHeap.get? 3 =
        some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)]) := by
  intro hp0
  let jh0 := drdMkUnsuccSerHeap 0 0 descName ser0 ser1
  let locs62 :=
    setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      (drdInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0 jh0).locals
      2 (.ext (.serialDescriptor descName)))
      3 (.i32 1)) 5 (.i32 0)) 6 .null) 7 .null)
      8 (.ext (.compositeDecoder decId))) 9 (.heapRef 2)) 4 (.i32 badIdx)
  let hp62 : DrdHeap :=
    { hp0 with decodeIndices := tail, decoderEvents := ("begin:" ++ descName) :: hp.decoderEvents }
  refine Jvm.runJvmResWithHandlers_exists_of_proj drdHooks1 [] (fun _ _ => none) 60
    DeserializationResult_Unsuccessful__serializer_deserialize_prog _ (.thrown (.heapRef 3))
    (fun st => st.jvmHeap.get? 3)
    (some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)])) rfl ?_
  have h0to62 : ∀ k,
      Jvm.runJvmResWithHandlersFast drdHooks1 [] (fun _ _ => none) (k + 29)
        DeserializationResult_Unsuccessful__serializer_deserialize_prog 0
        DeserializationResult_Unsuccessful__serializer_deserialize_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0 jh0) =
      Jvm.runJvmResWithHandlersFast drdHooks1 [] (fun _ _ => none) k
        DeserializationResult_Unsuccessful__serializer_deserialize_prog 62
        (.tableswitch (-1) [63, 66, 83] 100 ::
          DeserializationResult_Unsuccessful__serializer_deserialize_prog.drop 63)
        ⟨62, [.i32 badIdx], locs62, jh0, hp62⟩ := fun _ => by jvm_rfl
  rw [h0to62 31]
  rw [drdRunWithHandlersFast_tableswitch (drdTableswitchTarget_unsucc_unknown badIdx hneg h0 h1)]
  jvm_rfl

theorem deserializationResultUnsuccessfulSerializer_getDescriptor_equiv
    (w e : Nat) (descName ser0 ser1 : String) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Unsuccessful__serializer_getDescriptor_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkUnsuccSerHeap w e descName ser0 ser1)) =
        some (.ext (.serialDescriptor descName), endSt) := by
  jvm_prove

theorem deserializationResultUnsuccessfulSerializer_childSerializers_equiv
    (w e : Nat) (descName ser0 ser1 : String) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdHooks1 30 DeserializationResult_Unsuccessful__serializer_childSerializers_prog
        (drdInitJvmState [(0, .heapRef 0)] hp (drdMkUnsuccSerHeap w e descName ser0 ser1)) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.kSerializer ser0), .ext (.kSerializer ser1)]) := by
  jvm_prove

theorem deserializationResultUnsuccessfulSerializer_typeParametersSerializers_equiv (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer" []] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Unsuccessful__serializer_typeParametersSerializers_prog
        (drdInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.objArray "kotlinx/serialization/KSerializer" #[]) := by
  jvm_prove

theorem deserializationResultUnsuccessfulSerializer_serialize_1_equiv
    (w e encId : Nat) (descName ser0 ser1 : String) (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdHooks3 15 DeserializationResult_Unsuccessful__serializer_serialize_1_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 1)]
          hp (drdMkUnsuccSerHeap w e descName ser0 ser1)) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId descName ::
        .serializable encId descName 1 ser1 (.ext (.listVal e)) ::
        .serializable encId descName 0 ser0 (.ext (.listVal w)) ::
        .beginStructure encId descName ::
        hp.encodedElems := by
  jvm_prove

theorem deserializationResultUnsuccessfulSerializer_deserialize_1_equiv
    (w e decId : Nat) (descName ser0 ser1 : String) (hp : DrdHeap) :
    let hp0 : DrdHeap :=
      { hp with
        decodeSeq := true
        decodeSerializable := fun idx _ =>
          match idx with
          | 0 => .ext (.listVal w)
          | _ => .ext (.listVal e) }
    ∃ endSt,
      Jvm.runJvmRes drdHooks3 15 DeserializationResult_Unsuccessful__serializer_deserialize_1_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (drdMkUnsuccSerHeap 0 0 descName ser0 ser1)) =
        some (.heapRef 3, endSt) ∧
      drdGetField? endSt.jvmHeap 3 "warnings" = some (.ext (.listVal w)) ∧
      drdGetField? endSt.jvmHeap 3 "errors" = some (.ext (.listVal e)) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ descName) :: ("begin:" ++ descName) :: hp.decoderEvents := by
  jvm_prove

theorem deserializationResultUnsuccessfulSerializer_clinit_equiv (hp : DrdHeap) :
    ∃ endSt,
      Jvm.runJvmRes drdHooks1 35 DeserializationResult_Unsuccessful__serializer_clinit_prog
        (drdInitJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer" "INSTANCE" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer" []) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer" "descriptor" =
        some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:errors", .bool false), ("elem:warnings", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.model.DeserializationResult.Unsuccessful"),
           ("generatedSerializer", .heapRef 0), ("elementsCount", .i32 2)]) := by
  jvm_prove

/-! ### 7. `DeserializationResult$Unsuccessful$Companion` (3 programs) -/

theorem deserializationResultUnsuccessfulCompanion_init_equiv (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Unsuccessful_Companion_init_prog
        (drdInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.unit, endSt) := by
  jvm_prove

theorem deserializationResultUnsuccessfulCompanion_serializer_equiv (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$Companion" [],
          .instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer" []
        ],
        statics := [
          ("com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$$serializer",
            "INSTANCE", .heapRef 1)
        ] }
    ∃ endSt,
      Jvm.runJvmRes drdBaseHooks 10 DeserializationResult_Unsuccessful_Companion_serializer_prog
        (drdInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.heapRef 1, endSt) := by
  jvm_prove

theorem deserializationResultUnsuccessfulCompanion_init_1_equiv (hp : DrdHeap) :
    let jh : Jvm.JvmHeap DrdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes drdHooks1 10 DeserializationResult_Unsuccessful_Companion_init_1_prog
        (drdInitJvmState [(0, .heapRef 0), (1, .null)] hp jh) =
        some (.unit, endSt) := by
  jvm_prove

end Algorithm.KotlinJvmVerification

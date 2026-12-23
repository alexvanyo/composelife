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

namespace Navigation.KotlinJvmVerification

open Navigation.KotlinJvmBytecode
open Jvm (setLocal)

set_option maxRecDepth 4000

/-! ### Local JVM Semantics & Hooks for `BackstackEntrySurrogate`, `ValueAsSurrogate`, and `NavigationStateKt` -/

/-- Domain extension values for surrogate data classes, `kotlinx.serialization` serializers, and `NavigationState`. -/
inductive NsgExt where
  | uuid (u : String)
  | obj (v : Nat)
  | kSerializer (name : String)
  | serialDescriptor (name : String)
  | encoder (id : Nat)
  | compositeEncoder (id : Nat)
  | decoder (id : Nat)
  | compositeDecoder (id : Nat)
  | navState (id : Nat)
  | entryMap (id : Nat)
  | navEntry (id : String) (payload : Nat)
  deriving Inhabited

abbrev NsgVal := Jvm.JvmVal NsgExt

/-- Recorded `kotlinx.serialization` encoder events during `serialize` / `write$Self`. -/
inductive NsgEncodedElem where
  | beginStructure (encId : Nat) (descName : String)
  | endStructure (encId : Nat) (descName : String)
  | serializable (encId : Nat) (descName : String) (idx : UInt32) (serName : String) (val : NsgVal)
  | nullableSerializable (encId : Nat) (descName : String) (idx : UInt32) (serName : String) (val : NsgVal)

/-- Lookup a `Uuid` key in an association-list model of `Map<Uuid, NavigationEntry>`. -/
def nsgMapLookup? : List (String × (String × Nat)) → String → Option (String × Nat)
  | [], _ => none
  | (k, v) :: rest, target => if k == target then some v else nsgMapLookup? rest target

/-- Heap/oracle state for surrogate data-class, serializer, and `NavigationStateKt` proofs. -/
structure NsgHeap where
  uuidHash : String → UInt32 := fun _ => 0
  uuidStr : String → String := fun u => u
  objHash : Nat → UInt32 := fun _ => 0
  objStr : Nat → String := fun _ => "<obj>"
  encodedElems : List NsgEncodedElem := []
  decodeSeq : Bool := true
  decodeIndices : List UInt32 := [0xFFFFFFFF]
  decodeSerializable : UInt32 → String → NsgVal := fun _ _ => .null
  decodeNullableSerializable : UInt32 → String → NsgVal := fun _ _ => .null
  decoderEvents : List String := []
  navStateMapId : Nat → Nat := fun _ => 0
  navStateCurrentId : Nat → String := fun _ => ""
  entryMaps : Nat → List (String × (String × Nat)) := fun _ => []

abbrev NsgState := Jvm.JvmState NsgExt NsgHeap

def nsgInitJvmState (slots : List (Nat × NsgVal))
    (hp : NsgHeap := {}) (jh : Jvm.JvmHeap NsgExt := {}) : NsgState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def nsgGetField? (jh : Jvm.JvmHeap NsgExt) (addr : Nat) (field : String) : Option NsgVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

def nsgOptUuidToVal : Option String → NsgVal
  | none => .null
  | some u => .ext (.uuid u)

def nsgOptObjToVal : Option Nat → NsgVal
  | none => .null
  | some v => .ext (.obj v)

def nsgOptStrToVal : Option String → NsgVal
  | none => .null
  | some s => .str s

/-- Structural equality on `NsgExt`: models `Uuid` equality; fails closed on opaque generic `.obj`. -/
def nsgBeqExt : NsgExt → NsgExt → Bool
  | .uuid a, .uuid b => a == b
  | _, _ => false

/-- Subtype relation for surrogate serializers and `kotlinx.serialization` runtime classes. -/
def nsgIsSubtypeOf (subCls supCls : String) : Bool :=
  subCls == supCls ||
  (subCls == "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$$serializer" &&
   (supCls == "kotlinx/serialization/internal/GeneratedSerializer" ||
    supCls == "kotlinx/serialization/KSerializer" ||
    supCls == "kotlinx/serialization/SerializationStrategy" ||
    supCls == "kotlinx/serialization/DeserializationStrategy")) ||
  (subCls == "com/alexvanyo/composelife/navigation/ValueAsSurrogate$$serializer" &&
   (supCls == "kotlinx/serialization/internal/GeneratedSerializer" ||
    supCls == "kotlinx/serialization/KSerializer" ||
    supCls == "kotlinx/serialization/SerializationStrategy" ||
    supCls == "kotlinx/serialization/DeserializationStrategy")) ||
  (subCls == "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" &&
   supCls == "kotlinx/serialization/descriptors/SerialDescriptor") ||
  (subCls == "kotlinx/serialization/UnknownFieldException" &&
   (supCls == "kotlinx/serialization/SerializationException" ||
    supCls == "java/lang/IllegalArgumentException" ||
    supCls == "java/lang/RuntimeException" ||
    supCls == "java/lang/Exception" ||
    supCls == "java/lang/Throwable")) ||
  (subCls == "kotlinx/serialization/internal/UuidSerializer" &&
   (supCls == "kotlinx/serialization/KSerializer" ||
    supCls == "kotlinx/serialization/SerializationStrategy" ||
    supCls == "kotlinx/serialization/DeserializationStrategy")) ||
  (subCls == "kotlinx/serialization/KSerializer" &&
   (supCls == "kotlinx/serialization/SerializationStrategy" ||
    supCls == "kotlinx/serialization/DeserializationStrategy")) ||
  Jvm.defaultIsSubtypeOf subCls supCls

/-- Extracts the serial name from either a modeled `.serialDescriptor` or a heap `PluginGeneratedSerialDescriptor`. -/
def nsgExtractDescName? (jh : Jvm.JvmHeap NsgExt) : NsgVal → Option String
  | .ext (.serialDescriptor name) => some name
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" fields) =>
      match fields.lookup "serialName" with
      | some (.str name) => some name
      | _ => none
    | _ => none
  | _ => none

/-- Non-recursive base hooks for surrogate data classes, serializers, and `NavigationStateKt`. -/
def nsgBaseHooks : Jvm.JvmHooks NsgExt NsgHeap where
  beqExt := nsgBeqExt
  isSubtypeOf := nsgIsSubtypeOf
  iteZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => jump | some false => fall | none => none
  iteNonZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => fall | some false => jump | none => none
  formatConcatArgExt _ hp v :=
    match v with
    | .ext (.uuid u) => some (hp.uuidStr u)
    | .ext (.obj x) => some (hp.objStr x)
    | _ => none
  checkInstanceOf cls v :=
    match cls, v with
    | "kotlin/uuid/Uuid", .ext (.uuid _) => true
    | "kotlinx/serialization/KSerializer", .ext (.kSerializer _) => true
    | "kotlinx/serialization/SerializationStrategy", .ext (.kSerializer _) => true
    | "kotlinx/serialization/DeserializationStrategy", .ext (.kSerializer _) => true
    | "kotlinx/serialization/descriptors/SerialDescriptor", .ext (.serialDescriptor _) => true
    | "kotlinx/serialization/encoding/Encoder", .ext (.encoder _) => true
    | "kotlinx/serialization/encoding/CompositeEncoder", .ext (.compositeEncoder _) => true
    | "kotlinx/serialization/encoding/Decoder", .ext (.decoder _) => true
    | "kotlinx/serialization/encoding/CompositeDecoder", .ext (.compositeDecoder _) => true
    | "com/alexvanyo/composelife/navigation/NavigationState", .ext (.navState _) => true
    | "java/util/Map", .ext (.entryMap _) => true
    | "com/alexvanyo/composelife/navigation/NavigationEntry", .ext (.navEntry _ _) => true
    | "java/lang/Object", .ext _ => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "kotlin/uuid/Uuid", .ext (.uuid _) => some v
    | "kotlinx/serialization/KSerializer", .ext (.kSerializer _) => some v
    | "kotlinx/serialization/SerializationStrategy", .ext (.kSerializer _) => some v
    | "kotlinx/serialization/DeserializationStrategy", .ext (.kSerializer _) => some v
    | "kotlinx/serialization/descriptors/SerialDescriptor", .ext (.serialDescriptor _) => some v
    | "kotlinx/serialization/encoding/Encoder", .ext (.encoder _) => some v
    | "kotlinx/serialization/encoding/CompositeEncoder", .ext (.compositeEncoder _) => some v
    | "kotlinx/serialization/encoding/Decoder", .ext (.decoder _) => some v
    | "kotlinx/serialization/encoding/CompositeDecoder", .ext (.compositeDecoder _) => some v
    | "com/alexvanyo/composelife/navigation/NavigationState", .ext (.navState _) => some v
    | "java/util/Map", .ext (.entryMap _) => some v
    | "com/alexvanyo/composelife/navigation/NavigationEntry", .ext (.navEntry _ _) => some v
    | "java/lang/Object", .ext _ => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlinx/serialization/internal/UuidSerializer", "INSTANCE" =>
      some (.ext (.kSerializer "kotlinx/serialization/internal/UuidSerializer"))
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
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlinx/serialization/builtins/BuiltinSerializersKt", "getNullable",
        "(Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;",
        .ext (.kSerializer serName) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kSerializer ("nullable:" ++ serName)) :: rest })
    | "kotlinx/serialization/internal/PluginExceptionsKt", "throwMissingFieldException",
        "(IILkotlinx/serialization/descriptors/SerialDescriptor;)V", _ :: _ :: _ :: _ =>
      .inr none
    | "kotlin/collections/MapsKt", "getValue",
        "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.uuid key) :: .ext (.entryMap mapId) :: rest =>
      match nsgMapLookup? (st.heap.entryMaps mapId) key with
      | some (entryId, payload) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.navEntry entryId payload) :: rest })
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/uuid/Uuid", "hashCode", "()I", .ext (.uuid u) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.uuidHash u) :: rest })
    | "java/lang/Object", "hashCode", "()I", .ext (.obj x) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.objHash x) :: rest })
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
    | "kotlinx/serialization/encoding/Encoder", "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeEncoder;",
        descVal :: .ext (.encoder encId) :: rest =>
      match nsgExtractDescName? st.jvmHeap descVal with
      | some descName =>
        let hp' := { st.heap with encodedElems := .beginStructure encId descName :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.compositeEncoder encId) :: rest, heap := hp' })
      | none => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/SerializationStrategy;Ljava/lang/Object;)V",
        val :: .ext (.kSerializer serName) :: idxVal :: descVal :: .ext (.compositeEncoder encId) :: rest =>
      match nsgExtractDescName? st.jvmHeap descVal, idxVal.asI32? with
      | some descName, some idx =>
        let hp' := { st.heap with
          encodedElems := .serializable encId descName idx serName val :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeNullableSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/SerializationStrategy;Ljava/lang/Object;)V",
        val :: .ext (.kSerializer serName) :: idxVal :: descVal :: .ext (.compositeEncoder encId) :: rest =>
      match nsgExtractDescName? st.jvmHeap descVal, idxVal.asI32? with
      | some descName, some idx =>
        let hp' := { st.heap with
          encodedElems := .nullableSerializable encId descName idx serName val :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "endStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        descVal :: .ext (.compositeEncoder encId) :: rest =>
      match nsgExtractDescName? st.jvmHeap descVal with
      | some descName =>
        let hp' := { st.heap with encodedElems := .endStructure encId descName :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "kotlinx/serialization/encoding/Decoder", "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeDecoder;",
        descVal :: .ext (.decoder decId) :: rest =>
      match nsgExtractDescName? st.jvmHeap descVal with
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
      match nsgExtractDescName? st.jvmHeap descVal with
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
      match nsgExtractDescName? st.jvmHeap descVal, idxVal.asI32? with
      | some _, some idx =>
        .inl (some { st with pc := st.pc + 1, stack := st.heap.decodeSerializable idx serName :: rest })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeNullableSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/DeserializationStrategy;Ljava/lang/Object;)Ljava/lang/Object;",
        _prev :: .ext (.kSerializer serName) :: idxVal :: descVal :: .ext (.compositeDecoder _) :: rest =>
      match nsgExtractDescName? st.jvmHeap descVal, idxVal.asI32? with
      | some _, some idx =>
        .inl (some { st with pc := st.pc + 1, stack := st.heap.decodeNullableSerializable idx serName :: rest })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "endStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        descVal :: .ext (.compositeDecoder _) :: rest =>
      match nsgExtractDescName? st.jvmHeap descVal with
      | some descName =>
        let hp' := { st.heap with decoderEvents := ("end:" ++ descName) :: st.heap.decoderEvents }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "com/alexvanyo/composelife/navigation/NavigationState", "getEntryMap", "()Ljava/util/Map;",
        .ext (.navState stateId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.entryMap (st.heap.navStateMapId stateId)) :: rest })
    | "com/alexvanyo/composelife/navigation/NavigationState", "getCurrentEntryId", "()Lkotlin/uuid/Uuid;",
        .ext (.navState stateId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid (st.heap.navStateCurrentId stateId)) :: rest })
    | _, _, _, _ => .inr none

def nsgRunSub (subHooks : Jvm.JvmHooks NsgExt NsgHeap) (subFuel : Nat)
    (prog : List Jvm.JvmInstr)
    (args : List (Nat × NsgVal)) (st : NsgState) (rest : List NsgVal) (pushRet : Bool) :
    Option NsgState ⊕ Option NsgVal :=
  match Jvm.runJvmResFast subHooks subFuel prog 0 prog (nsgInitJvmState args st.heap st.jvmHeap) with
  | some (retVal, endSt) =>
    .inl (some {
      st with
      pc := st.pc + 1
      stack := if pushRet then retVal :: rest else rest
      heap := endSt.heap
      jvmHeap := endSt.jvmHeap
    })
  | none => .inr none

/-- Depth-indexed dispatch hooks for cross-method calls within `BackstackEntrySurrogate` classes. -/
def nsgMkBesHooksDepth (depth subFuel : Nat) : Jvm.JvmHooks NsgExt NsgHeap :=
  match depth with
  | 0 => nsgBaseHooks
  | d + 1 =>
    let subHooks := nsgMkBesHooksDepth d subFuel
    { nsgBaseHooks with
      stepInvokeSpecial := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate", "<init>",
            "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V",
            surr :: prevId :: idVal :: recv :: rest =>
          nsgRunSub subHooks subFuel BackstackEntrySurrogate_init_prog
            [(0, recv), (1, idVal), (2, prevId), (3, surr)] st rest false
        | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate", "<init>",
            "(ILkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V",
            marker :: surr :: prevId :: idVal :: seen :: recv :: rest =>
          nsgRunSub subHooks subFuel BackstackEntrySurrogate_init_1_prog
            [(0, recv), (1, seen), (2, idVal), (3, prevId), (4, surr), (5, marker)] st rest false
        | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$Companion", "<init>", "()V",
            recv :: rest =>
          nsgRunSub subHooks subFuel BackstackEntrySurrogate_Companion_init_prog
            [(0, recv)] st rest false
        | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$Companion", "<init>",
            "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
            marker :: recv :: rest =>
          nsgRunSub subHooks subFuel BackstackEntrySurrogate_Companion_init_1_prog
            [(0, recv), (1, marker)] st rest false
        | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$$serializer", "<init>", "()V",
            recv :: rest =>
          nsgRunSub subHooks subFuel BackstackEntrySurrogate__serializer_init_prog
            [(0, recv)] st rest false
        | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$$serializer", "<init>",
            "(Lkotlinx/serialization/KSerializer;)V",
            typeSer :: recv :: rest =>
          nsgRunSub subHooks subFuel BackstackEntrySurrogate__serializer_init_1_prog
            [(0, recv), (1, typeSer)] st rest false
        | _, _, _, _ => nsgBaseHooks.stepInvokeSpecial st cls method desc
      stepInvokeStatic := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate", "write$Self$ComposeLife_navigation",
            "(Lcom/alexvanyo/composelife/navigation/BackstackEntrySurrogate;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;Lkotlinx/serialization/KSerializer;)V",
            typeSer :: descVal :: output :: selfVal :: rest =>
          nsgRunSub subHooks subFuel BackstackEntrySurrogate_write_Self_ComposeLife_navigation_prog
            [(0, selfVal), (1, output), (2, descVal), (3, typeSer)] st rest false
        | _, _, _, _ => nsgBaseHooks.stepInvokeStatic st cls method desc
      stepInvokeVirtual := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate", "copy",
            "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)Lcom/alexvanyo/composelife/navigation/BackstackEntrySurrogate;",
            surr :: prevId :: idVal :: recv :: rest =>
          nsgRunSub subHooks subFuel BackstackEntrySurrogate_copy_prog
            [(0, recv), (1, idVal), (2, prevId), (3, surr)] st rest true
        | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$$serializer", "serialize",
            "(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/navigation/BackstackEntrySurrogate;)V",
            val :: enc :: recv :: rest =>
          nsgRunSub subHooks subFuel BackstackEntrySurrogate__serializer_serialize_prog
            [(0, recv), (1, enc), (2, val)] st rest false
        | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$$serializer", "deserialize",
            "(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/navigation/BackstackEntrySurrogate;",
            dec :: recv :: rest =>
          nsgRunSub subHooks subFuel BackstackEntrySurrogate__serializer_deserialize_prog
            [(0, recv), (1, dec)] st rest true
        | _, _, _, _ => nsgBaseHooks.stepInvokeVirtual st cls method desc }

/-- Depth-indexed dispatch hooks for cross-method calls within `ValueAsSurrogate` classes. -/
def nsgMkVasHooksDepth (depth subFuel : Nat) : Jvm.JvmHooks NsgExt NsgHeap :=
  match depth with
  | 0 => nsgBaseHooks
  | d + 1 =>
    let subHooks := nsgMkVasHooksDepth d subFuel
    { nsgBaseHooks with
      stepInvokeSpecial := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/navigation/ValueAsSurrogate", "<init>",
            "(Ljava/lang/Object;)V",
            val :: recv :: rest =>
          nsgRunSub subHooks subFuel ValueAsSurrogate_init_prog
            [(0, recv), (1, val)] st rest false
        | "com/alexvanyo/composelife/navigation/ValueAsSurrogate", "<init>",
            "(ILjava/lang/Object;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V",
            marker :: val :: seen :: recv :: rest =>
          nsgRunSub subHooks subFuel ValueAsSurrogate_init_1_prog
            [(0, recv), (1, seen), (2, val), (3, marker)] st rest false
        | "com/alexvanyo/composelife/navigation/ValueAsSurrogate$Companion", "<init>", "()V",
            recv :: rest =>
          nsgRunSub subHooks subFuel ValueAsSurrogate_Companion_init_prog
            [(0, recv)] st rest false
        | "com/alexvanyo/composelife/navigation/ValueAsSurrogate$Companion", "<init>",
            "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
            marker :: recv :: rest =>
          nsgRunSub subHooks subFuel ValueAsSurrogate_Companion_init_1_prog
            [(0, recv), (1, marker)] st rest false
        | "com/alexvanyo/composelife/navigation/ValueAsSurrogate$$serializer", "<init>", "()V",
            recv :: rest =>
          nsgRunSub subHooks subFuel ValueAsSurrogate__serializer_init_prog
            [(0, recv)] st rest false
        | "com/alexvanyo/composelife/navigation/ValueAsSurrogate$$serializer", "<init>",
            "(Lkotlinx/serialization/KSerializer;)V",
            typeSer :: recv :: rest =>
          nsgRunSub subHooks subFuel ValueAsSurrogate__serializer_init_1_prog
            [(0, recv), (1, typeSer)] st rest false
        | _, _, _, _ => nsgBaseHooks.stepInvokeSpecial st cls method desc
      stepInvokeStatic := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/navigation/ValueAsSurrogate", "write$Self$ComposeLife_navigation",
            "(Lcom/alexvanyo/composelife/navigation/ValueAsSurrogate;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;Lkotlinx/serialization/KSerializer;)V",
            typeSer :: descVal :: output :: selfVal :: rest =>
          nsgRunSub subHooks subFuel ValueAsSurrogate_write_Self_ComposeLife_navigation_prog
            [(0, selfVal), (1, output), (2, descVal), (3, typeSer)] st rest false
        | _, _, _, _ => nsgBaseHooks.stepInvokeStatic st cls method desc
      stepInvokeVirtual := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/navigation/ValueAsSurrogate", "copy",
            "(Ljava/lang/Object;)Lcom/alexvanyo/composelife/navigation/ValueAsSurrogate;",
            val :: recv :: rest =>
          nsgRunSub subHooks subFuel ValueAsSurrogate_copy_prog
            [(0, recv), (1, val)] st rest true
        | "com/alexvanyo/composelife/navigation/ValueAsSurrogate$$serializer", "serialize",
            "(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/navigation/ValueAsSurrogate;)V",
            val :: enc :: recv :: rest =>
          nsgRunSub subHooks subFuel ValueAsSurrogate__serializer_serialize_prog
            [(0, recv), (1, enc), (2, val)] st rest false
        | "com/alexvanyo/composelife/navigation/ValueAsSurrogate$$serializer", "deserialize",
            "(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/navigation/ValueAsSurrogate;",
            dec :: recv :: rest =>
          nsgRunSub subHooks subFuel ValueAsSurrogate__serializer_deserialize_prog
            [(0, recv), (1, dec)] st rest true
        | _, _, _, _ => nsgBaseHooks.stepInvokeVirtual st cls method desc }

def nsgBesHooks : Jvm.JvmHooks NsgExt NsgHeap :=
  nsgMkBesHooksDepth 1 40

def nsgBesHooks2 : Jvm.JvmHooks NsgExt NsgHeap :=
  nsgMkBesHooksDepth 2 85

def nsgVasHooks : Jvm.JvmHooks NsgExt NsgHeap :=
  nsgMkVasHooksDepth 1 30

def nsgVasHooks2 : Jvm.JvmHooks NsgExt NsgHeap :=
  nsgMkVasHooksDepth 2 55

/-- Heap containing a single initialized `BackstackEntrySurrogate` instance at address `0`. -/
def nsgMkBesHeap (idVal : String) (prevId : NsgVal) (surr : NsgVal) : Jvm.JvmHeap NsgExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate"
        [("surrogate", surr), ("previousId", prevId), ("id", .ext (.uuid idVal))]
    ] }

/-- Heap containing an initialized `BackstackEntrySurrogate$$serializer` instance at address `0`. -/
def nsgMkBesSerializerHeap (descName typeSerName : String) : Jvm.JvmHeap NsgExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$$serializer"
        [("typeSerial0", .ext (.kSerializer typeSerName)),
         ("descriptor", .ext (.serialDescriptor descName))]
    ] }

/-- Heap containing a single initialized `ValueAsSurrogate` instance at address `0`. -/
def nsgMkVasHeap (val : NsgVal) : Jvm.JvmHeap NsgExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate"
        [("value", val)]
    ] }

/-- Heap containing an initialized `ValueAsSurrogate$$serializer` instance at address `0`. -/
def nsgMkVasSerializerHeap (descName typeSerName : String) : Jvm.JvmHeap NsgExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate$$serializer"
        [("typeSerial0", .ext (.kSerializer typeSerName)),
         ("descriptor", .ext (.serialDescriptor descName))]
    ] }

/-! ### Helper Lemmas -/

private theorem nsgBeqExt_uuid_self (u : String) : nsgBeqExt (.uuid u) (.uuid u) = true :=
  beq_self_eq_true u

private theorem nsgTableswitchTarget_besDeserializer_unknown (badIdx : UInt32)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) (h1 : badIdx ≠ 1) (h2 : badIdx ≠ 2) :
    Jvm.tableswitchTarget badIdx (-1) [71, 74, 88, 102] 116 = 116 := by
  unfold Jvm.tableswitchTarget
  have hlow : ((-1 : Int32).toInt) = -1 := by decide
  have hlen : ([71, 74, 88, 102] : List Nat).length = 4 := rfl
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

private theorem nsgTableswitchTarget_vasDeserializer_unknown (badIdx : UInt32)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) :
    Jvm.tableswitchTarget badIdx (-1) [41, 44] 58 = 58 := by
  unfold Jvm.tableswitchTarget
  have hlow : ((-1 : Int32).toInt) = -1 := by decide
  have hlen : ([41, 44] : List Nat).length = 2 := rfl
  rw [hlow, hlen]
  dsimp only
  have hne : ¬ (0 ≤ badIdx.toBitVec.toInt - -1 ∧ badIdx.toBitVec.toInt - -1 < 2) := by
    intro ⟨hle, hlt⟩
    have hcases : badIdx.toBitVec.toInt = -1 ∨ badIdx.toBitVec.toInt = 0 := by omega
    have hnat : badIdx.toBitVec.toNat < 2 ^ 32 := badIdx.toBitVec.isLt
    have htoInt : badIdx.toBitVec.toInt =
        if 2 * badIdx.toBitVec.toNat < 2 ^ 32 then (badIdx.toBitVec.toNat : Int)
        else (badIdx.toBitVec.toNat : Int) - (2 ^ 32 : Nat) := rfl
    rcases hcases with h | h
    · apply hneg
      have : badIdx.toBitVec.toNat = 0xFFFFFFFF := by rw [htoInt] at h; split at h <;> omega
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)
    · apply h0
      have : badIdx.toBitVec.toNat = 0 := by rw [htoInt] at h; split at h <;> omega
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)
  exact ite_eq_right hne

private theorem nsgRunWithHandlersFast_tableswitch
    {hooks : Jvm.JvmHooks NsgExt NsgHeap} {handlers : List Jvm.JvmExceptionHandler}
    {throwHook : Jvm.JvmThrowHook NsgExt NsgHeap} {fuel pc : Nat}
    {prog restInstrs : List Jvm.JvmInstr} {low : Int32} {targets : List Nat} {defTgt tgt : Nat}
    {kv : UInt32} {stkRest : List NsgVal} {locs : Nat → NsgVal}
    {jh : Jvm.JvmHeap NsgExt} {hp : NsgHeap}
    (htgt : Jvm.tableswitchTarget kv low targets defTgt = tgt) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
      (.tableswitch low targets defTgt :: restInstrs) ⟨pc, .i32 kv :: stkRest, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog tgt (prog.drop tgt)
      ⟨tgt, stkRest, locs, jh, hp⟩ := by
  simp [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.dispatchBranch, htgt]

private theorem nsgRunJvmRes_step_inl {hooks : Jvm.JvmHooks NsgExt NsgHeap}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {st st' : NsgState} {instr : Jvm.JvmInstr}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr st = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog st instr hfetch hnobr, hstep]

private theorem nsgRunJvmRes_ifeq {hooks : Jvm.JvmHooks NsgExt NsgHeap}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {pc target : Nat} {v : NsgVal} {rest : List NsgVal}
    {locs : Nat → NsgVal} {jh : Jvm.JvmHeap NsgExt} {hp : NsgHeap} {b : Bool}
    (hfetch : prog[pc]? = some (.ifeq target))
    (hzero : hooks.isZero? v = some b) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, v :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨if b then target else pc + 1, rest, locs, jh, hp⟩ := by
  cases b <;> simp [Jvm.runJvmRes, hfetch, hzero]

private theorem nsgRunJvmRes_if_icmpeq {hooks : Jvm.JvmHooks NsgExt NsgHeap}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {pc target : Nat} {av bv : UInt32} {rest : List NsgVal}
    {locs : Nat → NsgVal} {jh : Jvm.JvmHeap NsgExt} {hp : NsgHeap}
    (hfetch : prog[pc]? = some (.if_icmpeq target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .i32 bv :: .i32 av :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨if av == bv then target else pc + 1, rest, locs, jh, hp⟩ := by
  by_cases h : av == bv <;> simp [Jvm.runJvmRes, hfetch, h]

/-! ### 1. `BackstackEntrySurrogate` (15 programs) -/

theorem backstackEntrySurrogate_init_equiv
    (idVal : String) (prevId surr : NsgVal) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate" []] }
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 25 BackstackEntrySurrogate_init_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.uuid idVal)), (2, prevId), (3, surr)] hp jh) =
        some (.unit, endSt) ∧
      nsgGetField? endSt.jvmHeap 0 "id" = some (.ext (.uuid idVal)) ∧
      nsgGetField? endSt.jvmHeap 0 "previousId" = some prevId ∧
      nsgGetField? endSt.jvmHeap 0 "surrogate" = some surr := by
  jvm_prove

theorem backstackEntrySurrogate_getId_equiv
    (idVal : String) (prevId surr : NsgVal) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 10 BackstackEntrySurrogate_getId_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkBesHeap idVal prevId surr)) =
    some (.ext (.uuid idVal)) := by
  jvm_prove

theorem backstackEntrySurrogate_getPreviousId_equiv
    (idVal : String) (prevId surr : NsgVal) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 10 BackstackEntrySurrogate_getPreviousId_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkBesHeap idVal prevId surr)) =
    some prevId := by
  jvm_prove

theorem backstackEntrySurrogate_getSurrogate_equiv
    (idVal : String) (prevId surr : NsgVal) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 10 BackstackEntrySurrogate_getSurrogate_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkBesHeap idVal prevId surr)) =
    some surr := by
  jvm_prove

theorem backstackEntrySurrogate_component1_equiv
    (idVal : String) (prevId surr : NsgVal) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 10 BackstackEntrySurrogate_component1_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkBesHeap idVal prevId surr)) =
    some (.ext (.uuid idVal)) := by
  jvm_prove

theorem backstackEntrySurrogate_component2_equiv
    (idVal : String) (prevId surr : NsgVal) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 10 BackstackEntrySurrogate_component2_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkBesHeap idVal prevId surr)) =
    some prevId := by
  jvm_prove

theorem backstackEntrySurrogate_component3_equiv
    (idVal : String) (prevId surr : NsgVal) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 10 BackstackEntrySurrogate_component3_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkBesHeap idVal prevId surr)) =
    some surr := by
  jvm_prove

theorem backstackEntrySurrogate_copy_equiv
    (origId newId : String) (origPrev newPrev origSurr newSurr : NsgVal) (hp : NsgHeap) :
    ∃ endSt,
      Jvm.runJvmRes nsgBesHooks 25 BackstackEntrySurrogate_copy_prog
        (nsgInitJvmState
          [(0, .heapRef 0), (1, .ext (.uuid newId)), (2, newPrev), (3, newSurr)]
          hp (nsgMkBesHeap origId origPrev origSurr)) =
        some (.heapRef 1, endSt) ∧
      nsgGetField? endSt.jvmHeap 1 "id" = some (.ext (.uuid newId)) ∧
      nsgGetField? endSt.jvmHeap 1 "previousId" = some newPrev ∧
      nsgGetField? endSt.jvmHeap 1 "surrogate" = some newSurr := by
  jvm_prove

theorem backstackEntrySurrogate_copy_default_equiv
    (origId newId : String) (origPrev newPrev origSurr newSurr : NsgVal) (mask : UInt32) (hp : NsgHeap) :
    let expId := if (mask &&& 1) == 0 then newId else origId
    let expPrev := if (mask &&& 2) == 0 then newPrev else origPrev
    let expSurr := if (mask &&& 4) == 0 then newSurr else origSurr
    ∃ endSt,
      Jvm.runJvmRes nsgBesHooks2 40 BackstackEntrySurrogate_copy_default_prog
        (nsgInitJvmState
          [(0, .heapRef 0), (1, .ext (.uuid newId)), (2, newPrev),
           (3, newSurr), (4, .i32 mask), (5, .null)]
          hp (nsgMkBesHeap origId origPrev origSurr)) =
        some (.heapRef 1, endSt) ∧
      nsgGetField? endSt.jvmHeap 1 "id" = some (.ext (.uuid expId)) ∧
      nsgGetField? endSt.jvmHeap 1 "previousId" = some expPrev ∧
      nsgGetField? endSt.jvmHeap 1 "surrogate" = some expSurr := by
  intro expId expPrev expSurr
  let jh0 := nsgMkBesHeap origId origPrev origSurr
  have hCopy : ∀ (f : Nat) (locs : Nat → NsgVal),
      locs 0 = .heapRef 0 → locs 1 = .ext (.uuid expId) → locs 2 = expPrev → locs 3 = expSurr →
      ∃ endSt,
        Jvm.runJvmRes nsgBesHooks2 (f + 6) BackstackEntrySurrogate_copy_default_prog ⟨21, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        nsgGetField? endSt.jvmHeap 1 "id" = some (.ext (.uuid expId)) ∧
        nsgGetField? endSt.jvmHeap 1 "previousId" = some expPrev ∧
        nsgGetField? endSt.jvmHeap 1 "surrogate" = some expSurr := by
    intro f locs h0 h1 h2 h3
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h1]
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h2]
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h3]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  have hAfter2 : ∀ (f : Nat) (locs : Nat → NsgVal),
      locs 0 = .heapRef 0 → locs 1 = .ext (.uuid expId) → locs 2 = expPrev →
      locs 3 = newSurr → locs 4 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes nsgBesHooks2 (f + 13) BackstackEntrySurrogate_copy_default_prog ⟨14, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        nsgGetField? endSt.jvmHeap 1 "id" = some (.ext (.uuid expId)) ∧
        nsgGetField? endSt.jvmHeap 1 "previousId" = some expPrev ∧
        nsgGetField? endSt.jvmHeap 1 "surrogate" = some expSurr := by
    intro f locs h0 h1 h2 h3 h4
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h4]
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]
    rw [nsgRunJvmRes_ifeq (b := ((mask &&& 4) == 0)) rfl rfl]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 4) == 0))) (fun hm4 => ?_) (fun hm4 => ?_)
    · rw [hm4]; dsimp only
      rw [nsgRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
      rw [nsgRunJvmRes_step_inl rfl rfl rfl]
      rw [nsgRunJvmRes_step_inl rfl rfl rfl]
      exact hCopy f _ (by simp [setLocal, h0]) (by simp [setLocal, h1])
        (by simp [setLocal, h2]) (by simp [setLocal, expSurr, hm4])
    · rw [hm4]; dsimp only
      exact hCopy (f + 3) locs h0 h1 h2 (by simp [h3, expSurr, hm4])
  have hAfter1 : ∀ (f : Nat) (locs : Nat → NsgVal),
      locs 0 = .heapRef 0 → locs 1 = .ext (.uuid expId) → locs 2 = newPrev →
      locs 3 = newSurr → locs 4 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes nsgBesHooks2 (f + 20) BackstackEntrySurrogate_copy_default_prog ⟨7, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        nsgGetField? endSt.jvmHeap 1 "id" = some (.ext (.uuid expId)) ∧
        nsgGetField? endSt.jvmHeap 1 "previousId" = some expPrev ∧
        nsgGetField? endSt.jvmHeap 1 "surrogate" = some expSurr := by
    intro f locs h0 h1 h2 h3 h4
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h4]
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]
    rw [nsgRunJvmRes_ifeq (b := ((mask &&& 2) == 0)) rfl rfl]
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 2) == 0))) (fun hm2 => ?_) (fun hm2 => ?_)
    · rw [hm2]; dsimp only
      rw [nsgRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
      rw [nsgRunJvmRes_step_inl rfl rfl rfl]
      rw [nsgRunJvmRes_step_inl rfl rfl rfl]
      exact hAfter2 f _ (by simp [setLocal, h0]) (by simp [setLocal, h1])
        (by simp [setLocal, expPrev, hm2]) (by simp [setLocal, h3]) (by simp [setLocal, h4])
    · rw [hm2]; dsimp only
      exact hAfter2 (f + 3) locs h0 h1 (by simp [h2, expPrev, hm2]) h3 h4
  let locs0 :=
    (nsgInitJvmState
      [(0, .heapRef 0), (1, .ext (.uuid newId)), (2, newPrev),
       (3, newSurr), (4, .i32 mask), (5, .null)] hp jh0).locals
  change ∃ endSt, Jvm.runJvmRes nsgBesHooks2 40 BackstackEntrySurrogate_copy_default_prog ⟨0, [], locs0, jh0, hp⟩ = _ ∧ _
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_ifeq (b := ((mask &&& 1) == 0)) rfl rfl]
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 1) == 0))) (fun hm1 => ?_) (fun hm1 => ?_)
  · rw [hm1]; dsimp only
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]
    exact hAfter1 13 _ (by rfl) (by simp [setLocal, expId, hm1]) (by rfl) (by rfl) (by rfl)
  · rw [hm1]; dsimp only
    exact hAfter1 16 locs0 (by rfl)
      (by simp [locs0, nsgInitJvmState, Jvm.initJvmState, List.foldl, setLocal, expId, hm1])
      (by rfl) (by rfl) (by rfl)

theorem backstackEntrySurrogate_toString_equiv
    (idVal : String) (optPrev : Option String) (optSurr : Option Nat) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 15 BackstackEntrySurrogate_toString_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp
        (nsgMkBesHeap idVal (nsgOptUuidToVal optPrev) (nsgOptObjToVal optSurr))) =
    some (.str ("BackstackEntrySurrogate(id=" ++ hp.uuidStr idVal ++ ", previousId=" ++
      (match optPrev with | none => "null" | some p => hp.uuidStr p) ++ ", surrogate=" ++
      (match optSurr with | none => "null" | some s => hp.objStr s) ++ ")")) := by
  have h :
      Jvm.runJvm nsgBaseHooks 15 BackstackEntrySurrogate_toString_prog
        (nsgInitJvmState [(0, .heapRef 0)] hp
          (nsgMkBesHeap idVal (nsgOptUuidToVal optPrev) (nsgOptObjToVal optSurr))) =
      some (.str ("BackstackEntrySurrogate(id=" ++ (hp.uuidStr idVal ++ (", previousId=" ++
        ((match optPrev with | none => "null" | some p => hp.uuidStr p) ++ (", surrogate=" ++
        ((match optSurr with | none => "null" | some s => hp.objStr s) ++ ")"))))))) := by
    cases optPrev with
    | none =>
      cases optSurr with
      | none => jvm_prove
      | some s => jvm_prove
    | some p =>
      cases optSurr with
      | none => jvm_prove
      | some s => jvm_prove
  rw [h]
  simp only [String.append_assoc]

theorem backstackEntrySurrogate_hashCode_equiv
    (idVal : String) (optPrev : Option String) (optSurr : Option Nat) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 40 BackstackEntrySurrogate_hashCode_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp
        (nsgMkBesHeap idVal (nsgOptUuidToVal optPrev) (nsgOptObjToVal optSurr))) =
    some (.i32 (((hp.uuidHash idVal * 31 +
      (match optPrev with | none => 0 | some p => hp.uuidHash p)) * 31) +
      (match optSurr with | none => 0 | some s => hp.objHash s))) := by
  cases optPrev with
  | none =>
    cases optSurr with
    | none => jvm_prove
    | some s => jvm_prove
  | some p =>
    cases optSurr with
    | none => jvm_prove
    | some s => jvm_prove

theorem backstackEntrySurrogate_equals_refl_equiv
    (idVal : String) (prevId surr : NsgVal) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 10 BackstackEntrySurrogate_equals_prog
      (nsgInitJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp (nsgMkBesHeap idVal prevId surr)) =
    some (.i32 1) := by
  jvm_prove

theorem backstackEntrySurrogate_equals_null_equiv
    (idVal : String) (prevId surr : NsgVal) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 15 BackstackEntrySurrogate_equals_prog
      (nsgInitJvmState [(0, .heapRef 0), (1, .null)] hp (nsgMkBesHeap idVal prevId surr)) =
    some (.i32 0) := by
  jvm_prove

theorem backstackEntrySurrogate_equals_otherClass_equiv
    (idVal : String) (prevId surr : NsgVal) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate"
            [("surrogate", surr), ("previousId", prevId), ("id", .ext (.uuid idVal))],
          .instance "java/lang/Object" []
        ] }
    Jvm.runJvm nsgBaseHooks 15 BackstackEntrySurrogate_equals_prog
      (nsgInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
    some (.i32 0) := by
  jvm_prove

theorem backstackEntrySurrogate_equals_fields_equiv
    (id1 id2 : String) (prev1 prev2 : Option String) (s1 s2 : Option String) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate"
            [("surrogate", nsgOptStrToVal s1), ("previousId", nsgOptUuidToVal prev1), ("id", .ext (.uuid id1))],
          .instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate"
            [("surrogate", nsgOptStrToVal s2), ("previousId", nsgOptUuidToVal prev2), ("id", .ext (.uuid id2))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 45 BackstackEntrySurrogate_equals_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 (if id1 == id2 && prev1 == prev2 && s1 == s2 then 1 else 0), endSt) := by
  intro jh
  refine Jvm.runJvmRes_exists_of_fast _ _ _ _ _ rfl ?_
  let locs2 := setLocal (nsgInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh).locals 2 (.heapRef 1)
  have h0to17 : ∀ k,
      Jvm.runJvmResFast nsgBaseHooks (k + 13) BackstackEntrySurrogate_equals_prog 0 BackstackEntrySurrogate_equals_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
      Jvm.runJvmResFast nsgBaseHooks k BackstackEntrySurrogate_equals_prog 17
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
          BackstackEntrySurrogate_equals_prog.drop 18)
        ⟨17, [.ext (.uuid id2), .ext (.uuid id1)], locs2, jh, hp⟩ := fun _ => by jvm_rfl
  rw [h0to17 32]
  rw [Jvm.runJvmResFast_step_of_stepInstr nsgBaseHooks rfl (by simp)
    (Jvm.stepInstr_areEqual nsgBaseHooks (a := .ext (.uuid id1)) (b := .ext (.uuid id2))
      (nsgBeqExt_uuid_self id1) (nsgBeqExt_uuid_self id2)) rfl]
  have hIdEq : Jvm.JvmVal.beqVal nsgBaseHooks.beqExt (.ext (.uuid id1)) (.ext (.uuid id2)) = (id1 == id2) := rfl
  rw [hIdEq]
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (id1 == id2))) (fun hId => ?_) (fun hId => ?_)
  · rw [hId]; simp only [Bool.false_and]
    jvm_rfl
  · rw [hId]; simp only [Bool.true_and]
    have h18to25 : ∀ k,
        Jvm.runJvmResFast nsgBaseHooks (k + 5) BackstackEntrySurrogate_equals_prog 18
          (BackstackEntrySurrogate_equals_prog.drop 18)
          ⟨18, [.bool true], locs2, jh, hp⟩ =
        Jvm.runJvmResFast nsgBaseHooks k BackstackEntrySurrogate_equals_prog 25
          (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
            BackstackEntrySurrogate_equals_prog.drop 26)
          ⟨25, [nsgOptUuidToVal prev2, nsgOptUuidToVal prev1], locs2, jh, hp⟩ := fun _ => by jvm_rfl
    rw [h18to25 26]
    have hAfterPrev : ∀ (k : Nat),
        Jvm.runJvmResFast nsgBaseHooks (k + 5) BackstackEntrySurrogate_equals_prog 26
          (BackstackEntrySurrogate_equals_prog.drop 26)
          ⟨26, [.bool true], locs2, jh, hp⟩ =
        Jvm.runJvmResFast nsgBaseHooks k BackstackEntrySurrogate_equals_prog 33
          (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
            BackstackEntrySurrogate_equals_prog.drop 34)
          ⟨33, [nsgOptStrToVal s2, nsgOptStrToVal s1], locs2, jh, hp⟩ := fun _ => by jvm_rfl
    have hFinishSurr :
        (Jvm.runJvmResFast nsgBaseHooks 20 BackstackEntrySurrogate_equals_prog 33
          (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
            BackstackEntrySurrogate_equals_prog.drop 34)
          ⟨33, [nsgOptStrToVal s2, nsgOptStrToVal s1], locs2, jh, hp⟩).map Prod.fst =
        some (.i32 (if (s1 == s2) then 1 else 0)) := by
      cases s1 with
      | none =>
        cases s2 with
        | none => jvm_rfl
        | some str2 => jvm_rfl
      | some str1 =>
        cases s2 with
        | none => jvm_rfl
        | some str2 =>
          rw [Jvm.runJvmResFast_step_of_stepInstr nsgBaseHooks rfl (by simp)
            (Jvm.stepInstr_areEqual nsgBaseHooks (a := .str str1) (b := .str str2) rfl rfl) rfl]
          have hStrEq : Jvm.JvmVal.beqVal nsgBaseHooks.beqExt (.str str1) (.str str2) = (str1 == str2) := rfl
          have hOptEq : ((some str1 : Option String) == some str2) = (str1 == str2) := rfl
          rw [hStrEq, hOptEq]
          refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (str1 == str2))) (fun hs => ?_) (fun hs => ?_)
          · rw [hs]; jvm_rfl
          · rw [hs]; jvm_rfl
    cases prev1 with
    | none =>
      cases prev2 with
      | none =>
        have h25to26 : ∀ k,
            Jvm.runJvmResFast nsgBaseHooks (k + 1) BackstackEntrySurrogate_equals_prog 25
              (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
                BackstackEntrySurrogate_equals_prog.drop 26)
              ⟨25, [.null, .null], locs2, jh, hp⟩ =
            Jvm.runJvmResFast nsgBaseHooks k BackstackEntrySurrogate_equals_prog 26
              (BackstackEntrySurrogate_equals_prog.drop 26)
              ⟨26, [.bool true], locs2, jh, hp⟩ := fun _ => by jvm_rfl
        dsimp only [nsgOptUuidToVal]
        rw [h25to26 25, hAfterPrev 20]
        simpa using hFinishSurr
      | some p2 =>
        dsimp only [nsgOptUuidToVal]
        rw [Jvm.runJvmResFast_step_of_stepInstr nsgBaseHooks rfl (by simp)
          (Jvm.stepInstr_areEqual nsgBaseHooks (a := .null) (b := .ext (.uuid p2))
            rfl (nsgBeqExt_uuid_self p2)) rfl]
        jvm_rfl
    | some p1 =>
      cases prev2 with
      | none =>
        dsimp only [nsgOptUuidToVal]
        rw [Jvm.runJvmResFast_step_of_stepInstr nsgBaseHooks rfl (by simp)
          (Jvm.stepInstr_areEqual nsgBaseHooks (a := .ext (.uuid p1)) (b := .null)
            (nsgBeqExt_uuid_self p1) rfl) rfl]
        jvm_rfl
      | some p2 =>
        dsimp only [nsgOptUuidToVal]
        rw [Jvm.runJvmResFast_step_of_stepInstr nsgBaseHooks rfl (by simp)
          (Jvm.stepInstr_areEqual nsgBaseHooks (a := .ext (.uuid p1)) (b := .ext (.uuid p2))
            (nsgBeqExt_uuid_self p1) (nsgBeqExt_uuid_self p2)) rfl]
        have hPrevEq : Jvm.JvmVal.beqVal nsgBaseHooks.beqExt (.ext (.uuid p1)) (.ext (.uuid p2)) = (p1 == p2) := rfl
        have hOptPrevEq : ((some p1 : Option String) == some p2) = (p1 == p2) := rfl
        rw [hPrevEq]
        refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (p1 == p2))) (fun hpEq => ?_) (fun hpEq => ?_)
        · rw [hpEq, hOptPrevEq, hpEq]; simp only [Bool.false_and]
          jvm_rfl
        · rw [hpEq, hOptPrevEq, hpEq]; simp only [Bool.true_and]
          rw [hAfterPrev 20]
          exact hFinishSurr

theorem backstackEntrySurrogate_writeSelf_equiv
    (idVal : String) (prevId surr : NsgVal) (encId : Nat) (descName typeSerName : String) (hp : NsgHeap) :
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 35 BackstackEntrySurrogate_write_Self_ComposeLife_navigation_prog
        (nsgInitJvmState
          [(0, .heapRef 0), (1, .ext (.compositeEncoder encId)),
           (2, .ext (.serialDescriptor descName)), (3, .ext (.kSerializer typeSerName))]
          hp (nsgMkBesHeap idVal prevId surr)) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .serializable encId descName 2 typeSerName surr ::
        .nullableSerializable encId descName 1 "kotlinx/serialization/internal/UuidSerializer" prevId ::
        .serializable encId descName 0 "kotlinx/serialization/internal/UuidSerializer" (.ext (.uuid idVal)) ::
        hp.encodedElems := by
  jvm_prove

theorem backstackEntrySurrogate_init_1_equiv
    (seen : UInt32) (hseen : (7 &&& seen) == 7) (idVal : String) (prevId surr : NsgVal) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate" []] }
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 25 BackstackEntrySurrogate_init_1_prog
        (nsgInitJvmState
          [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.uuid idVal)), (3, prevId), (4, surr), (5, .null)]
          hp jh) =
        some (.unit, endSt) ∧
      nsgGetField? endSt.jvmHeap 0 "id" = some (.ext (.uuid idVal)) ∧
      nsgGetField? endSt.jvmHeap 0 "previousId" = some prevId ∧
      nsgGetField? endSt.jvmHeap 0 "surrogate" = some surr := by
  intro jh
  have hEq : (7 == (7 &&& seen)) = true := by
    have h7 : (7 &&& seen) = 7 := beq_iff_eq.mp hseen
    rw [h7]; rfl
  let locs :=
    (nsgInitJvmState
      [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.uuid idVal)), (3, prevId), (4, surr), (5, .null)]
      hp jh).locals
  change ∃ endSt, Jvm.runJvmRes nsgBaseHooks 25 BackstackEntrySurrogate_init_1_prog ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_if_icmpeq rfl]
  rw [hEq]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem backstackEntrySurrogate_init_1_missingField_traps
    (seen : UInt32) (hbad : (7 == (7 &&& seen)) = false) (idVal : String) (prevId surr : NsgVal) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate" []],
        statics := [("com/alexvanyo/composelife/navigation/BackstackEntrySurrogate", "$cachedDescriptor",
          .ext (.serialDescriptor "com.alexvanyo.composelife.navigation.BackstackEntrySurrogate"))] }
    Jvm.runJvmRes nsgBaseHooks 25 BackstackEntrySurrogate_init_1_prog
      (nsgInitJvmState
        [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.uuid idVal)), (3, prevId), (4, surr), (5, .null)]
        hp jh) = none := by
  intro jh
  let locs :=
    (nsgInitJvmState
      [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.uuid idVal)), (3, prevId), (4, surr), (5, .null)]
      hp jh).locals
  change Jvm.runJvmRes nsgBaseHooks 25 BackstackEntrySurrogate_init_1_prog ⟨0, [], locs, jh, hp⟩ = none
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_if_icmpeq rfl]
  rw [hbad]
  rfl

theorem backstackEntrySurrogate_clinit_equiv (hp : NsgHeap) :
    ∃ endSt,
      Jvm.runJvmRes nsgBesHooks2 40 BackstackEntrySurrogate_clinit_prog (nsgInitJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate" "Companion" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$Companion" []) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate" "$cachedDescriptor" =
        some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:surrogate", .bool false), ("elem:previousId", .bool false), ("elem:id", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.navigation.BackstackEntrySurrogate"),
           ("generatedSerializer", .null), ("elementsCount", .i32 3)]) := by
  jvm_prove

/-! ### 2. `BackstackEntrySurrogate$Companion` (3 programs) -/

theorem backstackEntrySurrogateCompanion_init_equiv (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$Companion" []] }
    Jvm.runJvm nsgBaseHooks 10 BackstackEntrySurrogate_Companion_init_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp jh) =
    some .unit := by
  jvm_prove

theorem backstackEntrySurrogateCompanion_init_1_equiv (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$Companion" []] }
    Jvm.runJvm nsgBesHooks 10 BackstackEntrySurrogate_Companion_init_1_prog
      (nsgInitJvmState [(0, .heapRef 0), (1, .null)] hp jh) =
    some .unit := by
  jvm_prove

theorem backstackEntrySurrogateCompanion_serializer_equiv (typeSerName : String) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes nsgBesHooks2 30 BackstackEntrySurrogate_Companion_serializer_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.kSerializer typeSerName))] hp jh) =
        some (.heapRef 1, endSt) ∧
      nsgGetField? endSt.jvmHeap 1 "typeSerial0" = some (.ext (.kSerializer typeSerName)) ∧
      nsgGetField? endSt.jvmHeap 1 "descriptor" = some (.heapRef 2) ∧
      endSt.jvmHeap.get? 2 =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:surrogate", .bool false), ("elem:previousId", .bool false), ("elem:id", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.navigation.BackstackEntrySurrogate"),
           ("generatedSerializer", .heapRef 1), ("elementsCount", .i32 3)]) := by
  jvm_prove

/-! ### 3. `BackstackEntrySurrogate$$serializer` (11 programs) -/

theorem backstackEntrySurrogateSerializer_init_equiv (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$$serializer" []] }
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 40 BackstackEntrySurrogate__serializer_init_prog
        (nsgInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.unit, endSt) ∧
      nsgGetField? endSt.jvmHeap 0 "descriptor" = some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:surrogate", .bool false), ("elem:previousId", .bool false), ("elem:id", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.navigation.BackstackEntrySurrogate"),
           ("generatedSerializer", .heapRef 0), ("elementsCount", .i32 3)]) := by
  jvm_prove

theorem backstackEntrySurrogateSerializer_init_1_equiv (typeSerName : String) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$$serializer" []] }
    ∃ endSt,
      Jvm.runJvmRes nsgBesHooks 25 BackstackEntrySurrogate__serializer_init_1_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.kSerializer typeSerName))] hp jh) =
        some (.unit, endSt) ∧
      nsgGetField? endSt.jvmHeap 0 "typeSerial0" = some (.ext (.kSerializer typeSerName)) ∧
      nsgGetField? endSt.jvmHeap 0 "descriptor" = some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:surrogate", .bool false), ("elem:previousId", .bool false), ("elem:id", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.navigation.BackstackEntrySurrogate"),
           ("generatedSerializer", .heapRef 0), ("elementsCount", .i32 3)]) := by
  jvm_prove

theorem backstackEntrySurrogateSerializer_getDescriptor_equiv (descName typeSerName : String) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 10 BackstackEntrySurrogate__serializer_getDescriptor_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkBesSerializerHeap descName typeSerName)) =
    some (.ext (.serialDescriptor descName)) := by
  jvm_prove

theorem backstackEntrySurrogateSerializer_getTypeSerial0_equiv (descName typeSerName : String) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 10 BackstackEntrySurrogate__serializer_getTypeSerial0_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkBesSerializerHeap descName typeSerName)) =
    some (.ext (.kSerializer typeSerName)) := by
  jvm_prove

theorem backstackEntrySurrogateSerializer_childSerializers_equiv (descName typeSerName : String) (hp : NsgHeap) :
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 30 BackstackEntrySurrogate__serializer_childSerializers_prog
        (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkBesSerializerHeap descName typeSerName)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.kSerializer "kotlinx/serialization/internal/UuidSerializer"),
            .ext (.kSerializer "nullable:kotlinx/serialization/internal/UuidSerializer"),
            .ext (.kSerializer typeSerName)]) := by
  jvm_prove

theorem backstackEntrySurrogateSerializer_typeParametersSerializers_equiv
    (descName typeSerName : String) (hp : NsgHeap) :
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 20 BackstackEntrySurrogate__serializer_typeParametersSerializers_prog
        (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkBesSerializerHeap descName typeSerName)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.kSerializer typeSerName)]) := by
  jvm_prove

theorem backstackEntrySurrogateSerializer_serialize_equiv
    (idVal : String) (prevId surr : NsgVal) (encId : Nat) (descName typeSerName : String) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$$serializer"
            [("typeSerial0", .ext (.kSerializer typeSerName)),
             ("descriptor", .ext (.serialDescriptor descName))],
          .instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate"
            [("surrogate", surr), ("previousId", prevId), ("id", .ext (.uuid idVal))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes nsgBesHooks 35 BackstackEntrySurrogate__serializer_serialize_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 1)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId descName ::
        .serializable encId descName 2 typeSerName surr ::
        .nullableSerializable encId descName 1 "kotlinx/serialization/internal/UuidSerializer" prevId ::
        .serializable encId descName 0 "kotlinx/serialization/internal/UuidSerializer" (.ext (.uuid idVal)) ::
        .beginStructure encId descName ::
        hp.encodedElems := by
  jvm_prove

theorem backstackEntrySurrogateSerializer_serialize_1_equiv
    (idVal : String) (prevId surr : NsgVal) (encId : Nat) (descName typeSerName : String) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$$serializer"
            [("typeSerial0", .ext (.kSerializer typeSerName)),
             ("descriptor", .ext (.serialDescriptor descName))],
          .instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate"
            [("surrogate", surr), ("previousId", prevId), ("id", .ext (.uuid idVal))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes nsgBesHooks2 10 BackstackEntrySurrogate__serializer_serialize_1_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 1)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId descName ::
        .serializable encId descName 2 typeSerName surr ::
        .nullableSerializable encId descName 1 "kotlinx/serialization/internal/UuidSerializer" prevId ::
        .serializable encId descName 0 "kotlinx/serialization/internal/UuidSerializer" (.ext (.uuid idVal)) ::
        .beginStructure encId descName ::
        hp.encodedElems := by
  jvm_prove

theorem backstackEntrySurrogateSerializer_deserialize_seq_equiv
    (idVal : String) (optPrev : Option String) (surr : NsgVal)
    (decId : Nat) (descName typeSerName : String) (hp : NsgHeap) :
    let hp0 : NsgHeap :=
      { hp with
        decodeSeq := true
        decodeSerializable := fun idx _ =>
          match idx with
          | 0 => .ext (.uuid idVal)
          | _ => surr
        decodeNullableSerializable := fun _ _ => nsgOptUuidToVal optPrev }
    ∃ endSt,
      Jvm.runJvmRes nsgBesHooks 80 BackstackEntrySurrogate__serializer_deserialize_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (nsgMkBesSerializerHeap descName typeSerName)) =
        some (.heapRef 1, endSt) ∧
      nsgGetField? endSt.jvmHeap 1 "id" = some (.ext (.uuid idVal)) ∧
      nsgGetField? endSt.jvmHeap 1 "previousId" = some (nsgOptUuidToVal optPrev) ∧
      nsgGetField? endSt.jvmHeap 1 "surrogate" = some surr ∧
      endSt.heap.decoderEvents =
        ("end:" ++ descName) :: ("begin:" ++ descName) :: hp.decoderEvents := by
  cases optPrev with
  | none => jvm_prove
  | some p => jvm_prove

theorem backstackEntrySurrogateSerializer_deserialize_loop_equiv
    (idVal : String) (optPrev : Option String) (surr : NsgVal)
    (decId : Nat) (descName typeSerName : String) (hp : NsgHeap) :
    let hp0 : NsgHeap :=
      { hp with
        decodeSeq := false
        decodeIndices := [2, 0, 1, 0xFFFFFFFF]
        decodeSerializable := fun idx _ =>
          match idx with
          | 0 => .ext (.uuid idVal)
          | _ => surr
        decodeNullableSerializable := fun _ _ => nsgOptUuidToVal optPrev }
    ∃ endSt,
      Jvm.runJvmRes nsgBesHooks 120 BackstackEntrySurrogate__serializer_deserialize_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (nsgMkBesSerializerHeap descName typeSerName)) =
        some (.heapRef 1, endSt) ∧
      nsgGetField? endSt.jvmHeap 1 "id" = some (.ext (.uuid idVal)) ∧
      nsgGetField? endSt.jvmHeap 1 "previousId" = some (nsgOptUuidToVal optPrev) ∧
      nsgGetField? endSt.jvmHeap 1 "surrogate" = some surr ∧
      endSt.heap.decoderEvents =
        ("end:" ++ descName) :: ("begin:" ++ descName) :: hp.decoderEvents := by
  cases optPrev with
  | none => jvm_prove
  | some p => jvm_prove

theorem backstackEntrySurrogateSerializer_deserialize_unknownField_throws
    (decId : Nat) (descName typeSerName : String) (badIdx : UInt32) (tail : List UInt32) (hp : NsgHeap)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) (h1 : badIdx ≠ 1) (h2 : badIdx ≠ 2) :
    let hp0 : NsgHeap :=
      { hp with decodeSeq := false, decodeIndices := badIdx :: tail }
    ∃ endSt,
      Jvm.runJvmResWithHandlers nsgBaseHooks [] (fun _ _ => none) 60
        BackstackEntrySurrogate__serializer_deserialize_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (nsgMkBesSerializerHeap descName typeSerName)) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)]) := by
  intro hp0
  let jh0 := nsgMkBesSerializerHeap descName typeSerName
  let locs70 :=
    setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0 jh0).locals
      2 (.ext (.serialDescriptor descName)))
      3 (.i32 1)) 5 (.i32 0)) 6 .null) 7 .null) 8 .null)
      9 (.ext (.compositeDecoder decId))) 4 (.i32 badIdx)
  let hp70 : NsgHeap :=
    { hp0 with decodeIndices := tail, decoderEvents := ("begin:" ++ descName) :: hp.decoderEvents }
  refine Jvm.runJvmResWithHandlers_exists_of_proj nsgBaseHooks [] (fun _ _ => none) 60
    BackstackEntrySurrogate__serializer_deserialize_prog _ (.thrown (.heapRef 1))
    (fun st => st.jvmHeap.get? 1)
    (some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)])) rfl ?_
  have h0to70 : ∀ k,
      Jvm.runJvmResWithHandlersFast nsgBaseHooks [] (fun _ _ => none) (k + 30)
        BackstackEntrySurrogate__serializer_deserialize_prog 0 BackstackEntrySurrogate__serializer_deserialize_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0 jh0) =
      Jvm.runJvmResWithHandlersFast nsgBaseHooks [] (fun _ _ => none) k
        BackstackEntrySurrogate__serializer_deserialize_prog 70
        (BackstackEntrySurrogate__serializer_deserialize_prog.drop 70)
        ⟨70, [.i32 badIdx], locs70, jh0, hp70⟩ := fun _ => by jvm_rfl
  rw [h0to70 30]
  have hdrop70 : BackstackEntrySurrogate__serializer_deserialize_prog.drop 70 =
      .tableswitch (-1) [71, 74, 88, 102] 116 :: BackstackEntrySurrogate__serializer_deserialize_prog.drop 71 := rfl
  rw [hdrop70, nsgRunWithHandlersFast_tableswitch (nsgTableswitchTarget_besDeserializer_unknown badIdx hneg h0 h1 h2)]
  jvm_rfl

theorem backstackEntrySurrogateSerializer_deserialize_1_equiv
    (idVal : String) (optPrev : Option String) (surr : NsgVal)
    (decId : Nat) (descName typeSerName : String) (hp : NsgHeap) :
    let hp0 : NsgHeap :=
      { hp with
        decodeSeq := true
        decodeSerializable := fun idx _ =>
          match idx with
          | 0 => .ext (.uuid idVal)
          | _ => surr
        decodeNullableSerializable := fun _ _ => nsgOptUuidToVal optPrev }
    ∃ endSt,
      Jvm.runJvmRes nsgBesHooks2 10 BackstackEntrySurrogate__serializer_deserialize_1_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (nsgMkBesSerializerHeap descName typeSerName)) =
        some (.heapRef 1, endSt) ∧
      nsgGetField? endSt.jvmHeap 1 "id" = some (.ext (.uuid idVal)) ∧
      nsgGetField? endSt.jvmHeap 1 "previousId" = some (nsgOptUuidToVal optPrev) ∧
      nsgGetField? endSt.jvmHeap 1 "surrogate" = some surr := by
  cases optPrev with
  | none => jvm_prove
  | some p => jvm_prove

theorem backstackEntrySurrogateSerializer_clinit_equiv (hp : NsgHeap) (jh : Jvm.JvmHeap NsgExt) :
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 10 BackstackEntrySurrogate__serializer_clinit_prog
        (nsgInitJvmState [] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$$serializer" "$stable" =
        some (.i32 8) := by
  jvm_prove

/-- Composed round-trip theorem for `BackstackEntrySurrogate`: constructs serializer via `Companion.serializer`,
serializes an arbitrary `BackstackEntrySurrogate(id, previousId, surrogate)`, and deserializes it back. -/
theorem backstackEntrySurrogateSerializer_roundtrip_equiv
    (idVal : String) (optPrev : Option String) (surr : NsgVal)
    (encId decId : Nat) (typeSerName : String) (hp : NsgHeap) :
    let initJh : Jvm.JvmHeap NsgExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$Companion" [],
          .instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate"
            [("surrogate", surr), ("previousId", nsgOptUuidToVal optPrev), ("id", .ext (.uuid idVal))]
        ] }
    ∃ serSt serAddr encSt decSt newAddr,
      Jvm.runJvmRes nsgBesHooks2 30 BackstackEntrySurrogate_Companion_serializer_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.kSerializer typeSerName))] hp initJh) =
        some (.heapRef serAddr, serSt) ∧
      Jvm.runJvmRes nsgBesHooks 35 BackstackEntrySurrogate__serializer_serialize_prog
        (nsgInitJvmState [(0, .heapRef serAddr), (1, .ext (.encoder encId)), (2, .heapRef 1)]
          serSt.heap serSt.jvmHeap) =
        some (.unit, encSt) ∧
      encSt.heap.encodedElems =
        .endStructure encId "com.alexvanyo.composelife.navigation.BackstackEntrySurrogate" ::
        .serializable encId "com.alexvanyo.composelife.navigation.BackstackEntrySurrogate" 2 typeSerName surr ::
        .nullableSerializable encId "com.alexvanyo.composelife.navigation.BackstackEntrySurrogate" 1
          "kotlinx/serialization/internal/UuidSerializer" (nsgOptUuidToVal optPrev) ::
        .serializable encId "com.alexvanyo.composelife.navigation.BackstackEntrySurrogate" 0
          "kotlinx/serialization/internal/UuidSerializer" (.ext (.uuid idVal)) ::
        .beginStructure encId "com.alexvanyo.composelife.navigation.BackstackEntrySurrogate" ::
        hp.encodedElems ∧
      Jvm.runJvmRes nsgBesHooks 80 BackstackEntrySurrogate__serializer_deserialize_prog
        (nsgInitJvmState [(0, .heapRef serAddr), (1, .ext (.decoder decId))]
          { encSt.heap with
            decodeSeq := true
            decodeSerializable := fun idx _ =>
              match idx with
              | 0 => .ext (.uuid idVal)
              | _ => surr
            decodeNullableSerializable := fun _ _ => nsgOptUuidToVal optPrev }
          encSt.jvmHeap) =
        some (.heapRef newAddr, decSt) ∧
      nsgGetField? decSt.jvmHeap newAddr "id" = some (.ext (.uuid idVal)) ∧
      nsgGetField? decSt.jvmHeap newAddr "previousId" = some (nsgOptUuidToVal optPrev) ∧
      nsgGetField? decSt.jvmHeap newAddr "surrogate" = some surr := by
  intro initJh
  let serJh : Jvm.JvmHeap NsgExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$Companion" [],
        .instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate"
          [("surrogate", surr), ("previousId", nsgOptUuidToVal optPrev), ("id", .ext (.uuid idVal))],
        .instance "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$$serializer"
          [("typeSerial0", .ext (.kSerializer typeSerName)), ("descriptor", .heapRef 3)],
        .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:surrogate", .bool false), ("elem:previousId", .bool false), ("elem:id", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.navigation.BackstackEntrySurrogate"),
           ("generatedSerializer", .heapRef 2), ("elementsCount", .i32 3)]
      ] }
  let encElems : List NsgEncodedElem :=
    .endStructure encId "com.alexvanyo.composelife.navigation.BackstackEntrySurrogate" ::
    .serializable encId "com.alexvanyo.composelife.navigation.BackstackEntrySurrogate" 2 typeSerName surr ::
    .nullableSerializable encId "com.alexvanyo.composelife.navigation.BackstackEntrySurrogate" 1
      "kotlinx/serialization/internal/UuidSerializer" (nsgOptUuidToVal optPrev) ::
    .serializable encId "com.alexvanyo.composelife.navigation.BackstackEntrySurrogate" 0
      "kotlinx/serialization/internal/UuidSerializer" (.ext (.uuid idVal)) ::
    .beginStructure encId "com.alexvanyo.composelife.navigation.BackstackEntrySurrogate" ::
    hp.encodedElems
  have h1 : ∃ serSt,
      Jvm.runJvmRes nsgBesHooks2 30 BackstackEntrySurrogate_Companion_serializer_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.kSerializer typeSerName))] hp initJh) =
        some (.heapRef 2, serSt) ∧
      serSt.jvmHeap = serJh ∧ serSt.heap = hp := by jvm_prove
  obtain ⟨serSt, hSerRun, hSerJh, hSerHp⟩ := h1
  have h2 : ∃ encSt,
      Jvm.runJvmRes nsgBesHooks 35 BackstackEntrySurrogate__serializer_serialize_prog
        (nsgInitJvmState [(0, .heapRef 2), (1, .ext (.encoder encId)), (2, .heapRef 1)] hp serJh) =
        some (.unit, encSt) ∧
      encSt.jvmHeap = serJh ∧ encSt.heap = { hp with encodedElems := encElems } := by jvm_prove
  obtain ⟨encSt, hEncRun, hEncJh, hEncHp⟩ := h2
  have h3 : ∃ decSt,
      Jvm.runJvmRes nsgBesHooks 80 BackstackEntrySurrogate__serializer_deserialize_prog
        (nsgInitJvmState [(0, .heapRef 2), (1, .ext (.decoder decId))]
          { hp with
            encodedElems := encElems
            decodeSeq := true
            decodeSerializable := fun idx _ =>
              match idx with
              | 0 => .ext (.uuid idVal)
              | _ => surr
            decodeNullableSerializable := fun _ _ => nsgOptUuidToVal optPrev }
          serJh) =
        some (.heapRef 4, decSt) ∧
      nsgGetField? decSt.jvmHeap 4 "id" = some (.ext (.uuid idVal)) ∧
      nsgGetField? decSt.jvmHeap 4 "previousId" = some (nsgOptUuidToVal optPrev) ∧
      nsgGetField? decSt.jvmHeap 4 "surrogate" = some surr := by
    cases optPrev with
    | none => jvm_prove
    | some p => jvm_prove
  obtain ⟨decSt, hDecRun, hDecId, hDecPrev, hDecSurr⟩ := h3
  refine ⟨serSt, 2, encSt, decSt, 4, hSerRun, ?_, ?_, ?_, hDecId, hDecPrev, hDecSurr⟩
  · rw [hSerJh, hSerHp]; exact hEncRun
  · rw [hEncHp]
  · rw [hEncJh, hEncHp]; exact hDecRun

/-! ### 4. `ValueAsSurrogate` (12 programs) -/

theorem valueAsSurrogate_init_equiv (val : NsgVal) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate" []] }
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 15 ValueAsSurrogate_init_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, val)] hp jh) =
        some (.unit, endSt) ∧
      nsgGetField? endSt.jvmHeap 0 "value" = some val := by
  jvm_prove

theorem valueAsSurrogate_getValue_equiv (val : NsgVal) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 10 ValueAsSurrogate_getValue_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkVasHeap val)) =
    some val := by
  jvm_prove

theorem valueAsSurrogate_createFromSurrogate_equiv (val : NsgVal) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 10 ValueAsSurrogate_createFromSurrogate_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkVasHeap val)) =
    some val := by
  jvm_prove

theorem valueAsSurrogate_component1_equiv (val : NsgVal) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 10 ValueAsSurrogate_component1_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkVasHeap val)) =
    some val := by
  jvm_prove

theorem valueAsSurrogate_copy_equiv (origVal newVal : NsgVal) (hp : NsgHeap) :
    ∃ endSt,
      Jvm.runJvmRes nsgVasHooks 20 ValueAsSurrogate_copy_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, newVal)] hp (nsgMkVasHeap origVal)) =
        some (.heapRef 1, endSt) ∧
      nsgGetField? endSt.jvmHeap 1 "value" = some newVal := by
  jvm_prove

theorem valueAsSurrogate_copy_default_equiv (origVal newVal : NsgVal) (mask : UInt32) (hp : NsgHeap) :
    let expVal := if (mask &&& 1) == 0 then newVal else origVal
    ∃ endSt,
      Jvm.runJvmRes nsgVasHooks2 25 ValueAsSurrogate_copy_default_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, newVal), (2, .i32 mask), (3, .null)] hp (nsgMkVasHeap origVal)) =
        some (.heapRef 1, endSt) ∧
      nsgGetField? endSt.jvmHeap 1 "value" = some expVal := by
  intro expVal
  let jh0 := nsgMkVasHeap origVal
  have hCopy : ∀ (f : Nat) (locs : Nat → NsgVal),
      locs 0 = .heapRef 0 → locs 1 = expVal →
      ∃ endSt,
        Jvm.runJvmRes nsgVasHooks2 (f + 4) ValueAsSurrogate_copy_default_prog ⟨7, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        nsgGetField? endSt.jvmHeap 1 "value" = some expVal := by
    intro f locs h0 h1
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h0]
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]; dsimp only; rw [h1]
    exact ⟨_, rfl, rfl⟩
  let locs0 :=
    (nsgInitJvmState [(0, .heapRef 0), (1, newVal), (2, .i32 mask), (3, .null)] hp jh0).locals
  change ∃ endSt, Jvm.runJvmRes nsgVasHooks2 25 ValueAsSurrogate_copy_default_prog ⟨0, [], locs0, jh0, hp⟩ = _ ∧ _
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_ifeq (b := ((mask &&& 1) == 0)) rfl rfl]
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 1) == 0))) (fun hm1 => ?_) (fun hm1 => ?_)
  · rw [hm1]; dsimp only
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]
    rw [nsgRunJvmRes_step_inl rfl rfl rfl]
    exact hCopy 14 _ (by rfl) (by simp [setLocal, expVal, hm1])
  · rw [hm1]; dsimp only
    exact hCopy 17 locs0 (by rfl)
      (by simp [locs0, nsgInitJvmState, Jvm.initJvmState, List.foldl, setLocal, expVal, hm1])

theorem valueAsSurrogate_toString_equiv (optVal : Option Nat) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 15 ValueAsSurrogate_toString_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkVasHeap (nsgOptObjToVal optVal))) =
    some (.str ("ValueAsSurrogate(value=" ++
      (match optVal with | none => "null" | some v => hp.objStr v) ++ ")")) := by
  have h :
      Jvm.runJvm nsgBaseHooks 15 ValueAsSurrogate_toString_prog
        (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkVasHeap (nsgOptObjToVal optVal))) =
      some (.str ("ValueAsSurrogate(value=" ++
        ((match optVal with | none => "null" | some v => hp.objStr v) ++ ")"))) := by
    cases optVal with
    | none => jvm_prove
    | some v => jvm_prove
  rw [h]
  simp only [String.append_assoc]

theorem valueAsSurrogate_hashCode_equiv (optVal : Option Nat) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 20 ValueAsSurrogate_hashCode_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkVasHeap (nsgOptObjToVal optVal))) =
    some (.i32 (match optVal with | none => 0 | some v => hp.objHash v)) := by
  cases optVal with
  | none => jvm_prove
  | some v => jvm_prove

theorem valueAsSurrogate_equals_refl_equiv (val : NsgVal) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 10 ValueAsSurrogate_equals_prog
      (nsgInitJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp (nsgMkVasHeap val)) =
    some (.i32 1) := by
  jvm_prove

theorem valueAsSurrogate_equals_null_equiv (val : NsgVal) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 15 ValueAsSurrogate_equals_prog
      (nsgInitJvmState [(0, .heapRef 0), (1, .null)] hp (nsgMkVasHeap val)) =
    some (.i32 0) := by
  jvm_prove

theorem valueAsSurrogate_equals_otherClass_equiv (val : NsgVal) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate" [("value", val)],
          .instance "java/lang/Object" []
        ] }
    Jvm.runJvm nsgBaseHooks 15 ValueAsSurrogate_equals_prog
      (nsgInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
    some (.i32 0) := by
  jvm_prove

theorem valueAsSurrogate_equals_fields_equiv (v1 v2 : Option String) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate" [("value", nsgOptStrToVal v1)],
          .instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate" [("value", nsgOptStrToVal v2)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 30 ValueAsSurrogate_equals_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 (if v1 == v2 then 1 else 0), endSt) := by
  intro jh
  refine Jvm.runJvmRes_exists_of_fast _ _ _ _ _ rfl ?_
  let locs2 := setLocal (nsgInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh).locals 2 (.heapRef 1)
  have h0to17 : ∀ k,
      Jvm.runJvmResFast nsgBaseHooks (k + 13) ValueAsSurrogate_equals_prog 0 ValueAsSurrogate_equals_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
      Jvm.runJvmResFast nsgBaseHooks k ValueAsSurrogate_equals_prog 17
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
          ValueAsSurrogate_equals_prog.drop 18)
        ⟨17, [nsgOptStrToVal v2, nsgOptStrToVal v1], locs2, jh, hp⟩ := fun _ => by jvm_rfl
  rw [h0to17 17]
  cases v1 with
  | none =>
    cases v2 with
    | none => jvm_rfl
    | some s2 => jvm_rfl
  | some s1 =>
    cases v2 with
    | none => jvm_rfl
    | some s2 =>
      rw [Jvm.runJvmResFast_step_of_stepInstr nsgBaseHooks rfl (by simp)
        (Jvm.stepInstr_areEqual nsgBaseHooks (a := .str s1) (b := .str s2) rfl rfl) rfl]
      have hStrEq : Jvm.JvmVal.beqVal nsgBaseHooks.beqExt (.str s1) (.str s2) = (s1 == s2) := rfl
      have hOptEq : ((some s1 : Option String) == some s2) = (s1 == s2) := rfl
      rw [hStrEq, hOptEq]
      refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (s1 == s2))) (fun hs => ?_) (fun hs => ?_)
      · rw [hs]; jvm_rfl
      · rw [hs]; jvm_rfl

theorem valueAsSurrogate_writeSelf_equiv
    (val : NsgVal) (encId : Nat) (descName typeSerName : String) (hp : NsgHeap) :
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 20 ValueAsSurrogate_write_Self_ComposeLife_navigation_prog
        (nsgInitJvmState
          [(0, .heapRef 0), (1, .ext (.compositeEncoder encId)),
           (2, .ext (.serialDescriptor descName)), (3, .ext (.kSerializer typeSerName))]
          hp (nsgMkVasHeap val)) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .serializable encId descName 0 typeSerName val :: hp.encodedElems := by
  jvm_prove

theorem valueAsSurrogate_init_1_equiv
    (seen : UInt32) (hseen : (1 &&& seen) == 1) (val : NsgVal) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate" []] }
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 20 ValueAsSurrogate_init_1_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .i32 seen), (2, val), (3, .null)] hp jh) =
        some (.unit, endSt) ∧
      nsgGetField? endSt.jvmHeap 0 "value" = some val := by
  intro jh
  have hEq : (1 == (1 &&& seen)) = true := by
    have h1 : (1 &&& seen) = 1 := beq_iff_eq.mp hseen
    rw [h1]; rfl
  let locs := (nsgInitJvmState [(0, .heapRef 0), (1, .i32 seen), (2, val), (3, .null)] hp jh).locals
  change ∃ endSt, Jvm.runJvmRes nsgBaseHooks 20 ValueAsSurrogate_init_1_prog ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_if_icmpeq rfl]
  rw [hEq]
  exact ⟨_, rfl, rfl⟩

theorem valueAsSurrogate_init_1_missingField_traps
    (seen : UInt32) (hbad : (1 == (1 &&& seen)) = false) (val : NsgVal) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate" []],
        statics := [("com/alexvanyo/composelife/navigation/ValueAsSurrogate", "$cachedDescriptor",
          .ext (.serialDescriptor "com.alexvanyo.composelife.navigation.ValueAsSurrogate"))] }
    Jvm.runJvmRes nsgBaseHooks 20 ValueAsSurrogate_init_1_prog
      (nsgInitJvmState [(0, .heapRef 0), (1, .i32 seen), (2, val), (3, .null)] hp jh) = none := by
  intro jh
  let locs := (nsgInitJvmState [(0, .heapRef 0), (1, .i32 seen), (2, val), (3, .null)] hp jh).locals
  change Jvm.runJvmRes nsgBaseHooks 20 ValueAsSurrogate_init_1_prog ⟨0, [], locs, jh, hp⟩ = none
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_step_inl rfl rfl rfl]
  rw [nsgRunJvmRes_if_icmpeq rfl]
  rw [hbad]
  rfl

theorem valueAsSurrogate_clinit_equiv (hp : NsgHeap) :
    ∃ endSt,
      Jvm.runJvmRes nsgVasHooks2 35 ValueAsSurrogate_clinit_prog (nsgInitJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/navigation/ValueAsSurrogate" "Companion" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate$Companion" []) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/navigation/ValueAsSurrogate" "$cachedDescriptor" =
        some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:value", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.navigation.ValueAsSurrogate"),
           ("generatedSerializer", .null), ("elementsCount", .i32 1)]) := by
  jvm_prove

/-! ### 5. `ValueAsSurrogate$Companion` (3 programs) -/

theorem valueAsSurrogateCompanion_init_equiv (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate$Companion" []] }
    Jvm.runJvm nsgBaseHooks 10 ValueAsSurrogate_Companion_init_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp jh) =
    some .unit := by
  jvm_prove

theorem valueAsSurrogateCompanion_init_1_equiv (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate$Companion" []] }
    Jvm.runJvm nsgVasHooks 10 ValueAsSurrogate_Companion_init_1_prog
      (nsgInitJvmState [(0, .heapRef 0), (1, .null)] hp jh) =
    some .unit := by
  jvm_prove

theorem valueAsSurrogateCompanion_serializer_equiv (typeSerName : String) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes nsgVasHooks2 30 ValueAsSurrogate_Companion_serializer_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.kSerializer typeSerName))] hp jh) =
        some (.heapRef 1, endSt) ∧
      nsgGetField? endSt.jvmHeap 1 "typeSerial0" = some (.ext (.kSerializer typeSerName)) ∧
      nsgGetField? endSt.jvmHeap 1 "descriptor" = some (.heapRef 2) ∧
      endSt.jvmHeap.get? 2 =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:value", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.navigation.ValueAsSurrogate"),
           ("generatedSerializer", .heapRef 1), ("elementsCount", .i32 1)]) := by
  jvm_prove

/-! ### 6. `ValueAsSurrogate$$serializer` (11 programs) -/

theorem valueAsSurrogateSerializer_init_equiv (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate$$serializer" []] }
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 30 ValueAsSurrogate__serializer_init_prog
        (nsgInitJvmState [(0, .heapRef 0)] hp jh) =
        some (.unit, endSt) ∧
      nsgGetField? endSt.jvmHeap 0 "descriptor" = some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:value", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.navigation.ValueAsSurrogate"),
           ("generatedSerializer", .heapRef 0), ("elementsCount", .i32 1)]) := by
  jvm_prove

theorem valueAsSurrogateSerializer_init_1_equiv (typeSerName : String) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[.instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate$$serializer" []] }
    ∃ endSt,
      Jvm.runJvmRes nsgVasHooks 25 ValueAsSurrogate__serializer_init_1_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.kSerializer typeSerName))] hp jh) =
        some (.unit, endSt) ∧
      nsgGetField? endSt.jvmHeap 0 "typeSerial0" = some (.ext (.kSerializer typeSerName)) ∧
      nsgGetField? endSt.jvmHeap 0 "descriptor" = some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:value", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.navigation.ValueAsSurrogate"),
           ("generatedSerializer", .heapRef 0), ("elementsCount", .i32 1)]) := by
  jvm_prove

theorem valueAsSurrogateSerializer_getDescriptor_equiv (descName typeSerName : String) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 10 ValueAsSurrogate__serializer_getDescriptor_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkVasSerializerHeap descName typeSerName)) =
    some (.ext (.serialDescriptor descName)) := by
  jvm_prove

theorem valueAsSurrogateSerializer_getTypeSerial0_equiv (descName typeSerName : String) (hp : NsgHeap) :
    Jvm.runJvm nsgBaseHooks 10 ValueAsSurrogate__serializer_getTypeSerial0_prog
      (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkVasSerializerHeap descName typeSerName)) =
    some (.ext (.kSerializer typeSerName)) := by
  jvm_prove

theorem valueAsSurrogateSerializer_childSerializers_equiv (descName typeSerName : String) (hp : NsgHeap) :
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 20 ValueAsSurrogate__serializer_childSerializers_prog
        (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkVasSerializerHeap descName typeSerName)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.kSerializer typeSerName)]) := by
  jvm_prove

theorem valueAsSurrogateSerializer_typeParametersSerializers_equiv
    (descName typeSerName : String) (hp : NsgHeap) :
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 20 ValueAsSurrogate__serializer_typeParametersSerializers_prog
        (nsgInitJvmState [(0, .heapRef 0)] hp (nsgMkVasSerializerHeap descName typeSerName)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.kSerializer typeSerName)]) := by
  jvm_prove

theorem valueAsSurrogateSerializer_serialize_equiv
    (val : NsgVal) (encId : Nat) (descName typeSerName : String) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate$$serializer"
            [("typeSerial0", .ext (.kSerializer typeSerName)),
             ("descriptor", .ext (.serialDescriptor descName))],
          .instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate"
            [("value", val)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes nsgVasHooks 30 ValueAsSurrogate__serializer_serialize_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 1)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId descName ::
        .serializable encId descName 0 typeSerName val ::
        .beginStructure encId descName ::
        hp.encodedElems := by
  jvm_prove

theorem valueAsSurrogateSerializer_serialize_1_equiv
    (val : NsgVal) (encId : Nat) (descName typeSerName : String) (hp : NsgHeap) :
    let jh : Jvm.JvmHeap NsgExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate$$serializer"
            [("typeSerial0", .ext (.kSerializer typeSerName)),
             ("descriptor", .ext (.serialDescriptor descName))],
          .instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate"
            [("value", val)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes nsgVasHooks2 10 ValueAsSurrogate__serializer_serialize_1_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 1)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId descName ::
        .serializable encId descName 0 typeSerName val ::
        .beginStructure encId descName ::
        hp.encodedElems := by
  jvm_prove

theorem valueAsSurrogateSerializer_deserialize_seq_equiv
    (val : NsgVal) (decId : Nat) (descName typeSerName : String) (hp : NsgHeap) :
    let hp0 : NsgHeap :=
      { hp with
        decodeSeq := true
        decodeSerializable := fun _ _ => val }
    ∃ endSt,
      Jvm.runJvmRes nsgVasHooks 48 ValueAsSurrogate__serializer_deserialize_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (nsgMkVasSerializerHeap descName typeSerName)) =
        some (.heapRef 1, endSt) ∧
      nsgGetField? endSt.jvmHeap 1 "value" = some val ∧
      endSt.heap.decoderEvents =
        ("end:" ++ descName) :: ("begin:" ++ descName) :: hp.decoderEvents := by
  jvm_prove

theorem valueAsSurrogateSerializer_deserialize_loop_equiv
    (val : NsgVal) (decId : Nat) (descName typeSerName : String) (hp : NsgHeap) :
    let hp0 : NsgHeap :=
      { hp with
        decodeSeq := false
        decodeIndices := [0, 0xFFFFFFFF]
        decodeSerializable := fun _ _ => val }
    ∃ endSt,
      Jvm.runJvmRes nsgVasHooks 68 ValueAsSurrogate__serializer_deserialize_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (nsgMkVasSerializerHeap descName typeSerName)) =
        some (.heapRef 1, endSt) ∧
      nsgGetField? endSt.jvmHeap 1 "value" = some val ∧
      endSt.heap.decoderEvents =
        ("end:" ++ descName) :: ("begin:" ++ descName) :: hp.decoderEvents := by
  jvm_prove

theorem valueAsSurrogateSerializer_deserialize_unknownField_throws
    (decId : Nat) (descName typeSerName : String) (badIdx : UInt32) (tail : List UInt32) (hp : NsgHeap)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) :
    let hp0 : NsgHeap :=
      { hp with decodeSeq := false, decodeIndices := badIdx :: tail }
    ∃ endSt,
      Jvm.runJvmResWithHandlers nsgBaseHooks [] (fun _ _ => none) 50
        ValueAsSurrogate__serializer_deserialize_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (nsgMkVasSerializerHeap descName typeSerName)) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)]) := by
  intro hp0
  let jh0 := nsgMkVasSerializerHeap descName typeSerName
  let locs40 :=
    setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0 jh0).locals
      2 (.ext (.serialDescriptor descName)))
      3 (.i32 1)) 5 (.i32 0)) 6 .null)
      7 (.ext (.compositeDecoder decId))) 4 (.i32 badIdx)
  let hp40 : NsgHeap :=
    { hp0 with decodeIndices := tail, decoderEvents := ("begin:" ++ descName) :: hp.decoderEvents }
  refine Jvm.runJvmResWithHandlers_exists_of_proj nsgBaseHooks [] (fun _ _ => none) 50
    ValueAsSurrogate__serializer_deserialize_prog _ (.thrown (.heapRef 1))
    (fun st => st.jvmHeap.get? 1)
    (some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)])) rfl ?_
  have h0to40 : ∀ k,
      Jvm.runJvmResWithHandlersFast nsgBaseHooks [] (fun _ _ => none) (k + 26)
        ValueAsSurrogate__serializer_deserialize_prog 0 ValueAsSurrogate__serializer_deserialize_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0 jh0) =
      Jvm.runJvmResWithHandlersFast nsgBaseHooks [] (fun _ _ => none) k
        ValueAsSurrogate__serializer_deserialize_prog 40
        (ValueAsSurrogate__serializer_deserialize_prog.drop 40)
        ⟨40, [.i32 badIdx], locs40, jh0, hp40⟩ := fun _ => by jvm_rfl
  rw [h0to40 24]
  have hdrop40 : ValueAsSurrogate__serializer_deserialize_prog.drop 40 =
      .tableswitch (-1) [41, 44] 58 :: ValueAsSurrogate__serializer_deserialize_prog.drop 41 := rfl
  rw [hdrop40, nsgRunWithHandlersFast_tableswitch (nsgTableswitchTarget_vasDeserializer_unknown badIdx hneg h0)]
  jvm_rfl

theorem valueAsSurrogateSerializer_deserialize_1_equiv
    (val : NsgVal) (decId : Nat) (descName typeSerName : String) (hp : NsgHeap) :
    let hp0 : NsgHeap :=
      { hp with
        decodeSeq := true
        decodeSerializable := fun _ _ => val }
    ∃ endSt,
      Jvm.runJvmRes nsgVasHooks2 10 ValueAsSurrogate__serializer_deserialize_1_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (nsgMkVasSerializerHeap descName typeSerName)) =
        some (.heapRef 1, endSt) ∧
      nsgGetField? endSt.jvmHeap 1 "value" = some val := by
  jvm_prove

theorem valueAsSurrogateSerializer_clinit_equiv (hp : NsgHeap) (jh : Jvm.JvmHeap NsgExt) :
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 10 ValueAsSurrogate__serializer_clinit_prog
        (nsgInitJvmState [] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/navigation/ValueAsSurrogate$$serializer" "$stable" =
        some (.i32 8) := by
  jvm_prove

/-- Composed round-trip theorem for `ValueAsSurrogate`: constructs serializer via `Companion.serializer`,
serializes an arbitrary `ValueAsSurrogate(val)`, and deserializes it back. -/
theorem valueAsSurrogateSerializer_roundtrip_equiv
    (val : NsgVal) (encId decId : Nat) (typeSerName : String) (hp : NsgHeap) :
    let initJh : Jvm.JvmHeap NsgExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate$Companion" [],
          .instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate" [("value", val)]
        ] }
    ∃ serSt serAddr encSt decSt newAddr,
      Jvm.runJvmRes nsgVasHooks2 30 ValueAsSurrogate_Companion_serializer_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.kSerializer typeSerName))] hp initJh) =
        some (.heapRef serAddr, serSt) ∧
      Jvm.runJvmRes nsgVasHooks 30 ValueAsSurrogate__serializer_serialize_prog
        (nsgInitJvmState [(0, .heapRef serAddr), (1, .ext (.encoder encId)), (2, .heapRef 1)]
          serSt.heap serSt.jvmHeap) =
        some (.unit, encSt) ∧
      encSt.heap.encodedElems =
        .endStructure encId "com.alexvanyo.composelife.navigation.ValueAsSurrogate" ::
        .serializable encId "com.alexvanyo.composelife.navigation.ValueAsSurrogate" 0 typeSerName val ::
        .beginStructure encId "com.alexvanyo.composelife.navigation.ValueAsSurrogate" ::
        hp.encodedElems ∧
      Jvm.runJvmRes nsgVasHooks 48 ValueAsSurrogate__serializer_deserialize_prog
        (nsgInitJvmState [(0, .heapRef serAddr), (1, .ext (.decoder decId))]
          { encSt.heap with
            decodeSeq := true
            decodeSerializable := fun _ _ => val }
          encSt.jvmHeap) =
        some (.heapRef newAddr, decSt) ∧
      nsgGetField? decSt.jvmHeap newAddr "value" = some val := by
  intro initJh
  let serJh : Jvm.JvmHeap NsgExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate$Companion" [],
        .instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate" [("value", val)],
        .instance "com/alexvanyo/composelife/navigation/ValueAsSurrogate$$serializer"
          [("typeSerial0", .ext (.kSerializer typeSerName)), ("descriptor", .heapRef 3)],
        .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:value", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.navigation.ValueAsSurrogate"),
           ("generatedSerializer", .heapRef 2), ("elementsCount", .i32 1)]
      ] }
  let encElems : List NsgEncodedElem :=
    .endStructure encId "com.alexvanyo.composelife.navigation.ValueAsSurrogate" ::
    .serializable encId "com.alexvanyo.composelife.navigation.ValueAsSurrogate" 0 typeSerName val ::
    .beginStructure encId "com.alexvanyo.composelife.navigation.ValueAsSurrogate" ::
    hp.encodedElems
  have h1 : ∃ serSt,
      Jvm.runJvmRes nsgVasHooks2 30 ValueAsSurrogate_Companion_serializer_prog
        (nsgInitJvmState [(0, .heapRef 0), (1, .ext (.kSerializer typeSerName))] hp initJh) =
        some (.heapRef 2, serSt) ∧
      serSt.jvmHeap = serJh ∧ serSt.heap = hp := by jvm_prove
  obtain ⟨serSt, hSerRun, hSerJh, hSerHp⟩ := h1
  have h2 : ∃ encSt,
      Jvm.runJvmRes nsgVasHooks 30 ValueAsSurrogate__serializer_serialize_prog
        (nsgInitJvmState [(0, .heapRef 2), (1, .ext (.encoder encId)), (2, .heapRef 1)] hp serJh) =
        some (.unit, encSt) ∧
      encSt.jvmHeap = serJh ∧ encSt.heap = { hp with encodedElems := encElems } := by jvm_prove
  obtain ⟨encSt, hEncRun, hEncJh, hEncHp⟩ := h2
  have h3 : ∃ decSt,
      Jvm.runJvmRes nsgVasHooks 48 ValueAsSurrogate__serializer_deserialize_prog
        (nsgInitJvmState [(0, .heapRef 2), (1, .ext (.decoder decId))]
          { hp with
            encodedElems := encElems
            decodeSeq := true
            decodeSerializable := fun _ _ => val }
          serJh) =
        some (.heapRef 4, decSt) ∧
      nsgGetField? decSt.jvmHeap 4 "value" = some val := by jvm_prove
  obtain ⟨decSt, hDecRun, hDecVal⟩ := h3
  refine ⟨serSt, 2, encSt, decSt, 4, hSerRun, ?_, ?_, ?_, hDecVal⟩
  · rw [hSerJh, hSerHp]; exact hEncRun
  · rw [hEncHp]
  · rw [hEncJh, hEncHp]; exact hDecRun

/-! ### 7. `NavigationStateKt` (1 program) -/

theorem navigationStateKt_getCurrentEntry_equiv
    (stateId : Nat) (entryId : String) (payload : Nat) (hp : NsgHeap) (jh : Jvm.JvmHeap NsgExt)
    (hlookup : nsgMapLookup? (hp.entryMaps (hp.navStateMapId stateId)) (hp.navStateCurrentId stateId) =
      some (entryId, payload)) :
    ∃ endSt,
      Jvm.runJvmRes nsgBaseHooks 15 NavigationStateKt_getCurrentEntry_prog
        (nsgInitJvmState [(0, .ext (.navState stateId))] hp jh) =
        some (.ext (.navEntry entryId payload), endSt) ∧
      endSt.jvmHeap = jh ∧
      endSt.heap = hp := by
  let st0 := nsgInitJvmState [(0, .ext (.navState stateId))] hp jh
  have h0to7 : ∀ k,
      Jvm.runJvmRes nsgBaseHooks (k + 7) NavigationStateKt_getCurrentEntry_prog st0 =
      Jvm.runJvmRes nsgBaseHooks k NavigationStateKt_getCurrentEntry_prog
        { st0 with
          pc := 7
          stack := [.ext (.uuid (hp.navStateCurrentId stateId)), .ext (.entryMap (hp.navStateMapId stateId))] } :=
    fun _ => rfl
  change ∃ endSt, Jvm.runJvmRes nsgBaseHooks (8 + 7) NavigationStateKt_getCurrentEntry_prog st0 = _ ∧ _
  rw [h0to7 8]
  have hStep7 :
      Jvm.stepInstr nsgBaseHooks
        (.invokestatic "kotlin/collections/MapsKt" "getValue" "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;")
        { st0 with
          pc := 7
          stack := [.ext (.uuid (hp.navStateCurrentId stateId)), .ext (.entryMap (hp.navStateMapId stateId))] } =
      .inl (some { st0 with pc := 8, stack := [.ext (.navEntry entryId payload)] }) := by
    have hraw :
        Jvm.stepInstr nsgBaseHooks
          (.invokestatic "kotlin/collections/MapsKt" "getValue" "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;")
          { st0 with
            pc := 7
            stack := [.ext (.uuid (hp.navStateCurrentId stateId)), .ext (.entryMap (hp.navStateMapId stateId))] } =
        match nsgMapLookup? (hp.entryMaps (hp.navStateMapId stateId)) (hp.navStateCurrentId stateId) with
        | some (eid, p) => .inl (some { st0 with pc := 8, stack := [.ext (.navEntry eid p)] })
        | none => .inr none := rfl
    rw [hraw, hlookup]
  rw [nsgRunJvmRes_step_inl rfl rfl hStep7]
  exact ⟨_, rfl, rfl, rfl⟩

theorem navigationStateKt_getCurrentEntry_missingKey_traps
    (stateId : Nat) (hp : NsgHeap) (jh : Jvm.JvmHeap NsgExt)
    (hmiss : nsgMapLookup? (hp.entryMaps (hp.navStateMapId stateId)) (hp.navStateCurrentId stateId) = none) :
    Jvm.runJvmRes nsgBaseHooks 15 NavigationStateKt_getCurrentEntry_prog
      (nsgInitJvmState [(0, .ext (.navState stateId))] hp jh) = none := by
  let st0 := nsgInitJvmState [(0, .ext (.navState stateId))] hp jh
  have h0to7 : ∀ k,
      Jvm.runJvmRes nsgBaseHooks (k + 7) NavigationStateKt_getCurrentEntry_prog st0 =
      Jvm.runJvmRes nsgBaseHooks k NavigationStateKt_getCurrentEntry_prog
        { st0 with
          pc := 7
          stack := [.ext (.uuid (hp.navStateCurrentId stateId)), .ext (.entryMap (hp.navStateMapId stateId))] } :=
    fun _ => rfl
  change Jvm.runJvmRes nsgBaseHooks (8 + 7) NavigationStateKt_getCurrentEntry_prog st0 = none
  rw [h0to7 8]
  have hStep7 :
      Jvm.stepInstr nsgBaseHooks
        (.invokestatic "kotlin/collections/MapsKt" "getValue" "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;")
        { st0 with
          pc := 7
          stack := [.ext (.uuid (hp.navStateCurrentId stateId)), .ext (.entryMap (hp.navStateMapId stateId))] } =
      .inr none := by
    have hraw :
        Jvm.stepInstr nsgBaseHooks
          (.invokestatic "kotlin/collections/MapsKt" "getValue" "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;")
          { st0 with
            pc := 7
            stack := [.ext (.uuid (hp.navStateCurrentId stateId)), .ext (.entryMap (hp.navStateMapId stateId))] } =
        match nsgMapLookup? (hp.entryMaps (hp.navStateMapId stateId)) (hp.navStateCurrentId stateId) with
        | some (eid, p) => .inl (some { st0 with pc := 8, stack := [.ext (.navEntry eid p)] })
        | none => .inr none := rfl
    rw [hraw, hmiss]
  rw [Jvm.runJvmRes_nonbranch nsgBaseHooks 7 _ _ _ rfl rfl, hStep7]

end Navigation.KotlinJvmVerification

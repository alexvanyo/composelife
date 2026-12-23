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
import KotlinJvmSemantics
import KotlinJvmBytecode

namespace SessionValue.KotlinJvmVerification

open SessionValue.KotlinJvmSemantics
open SessionValue.KotlinJvmBytecode

set_option maxRecDepth 4000

/-! ### Local JVM Semantics & Hooks for `SessionValue`, `SessionValue$Companion`, and `SessionValue$$serializer` -/

/-- Domain extension values for `SessionValue` data-class and `kotlinx.serialization` bytecode proofs. -/
inductive SvDataExt where
  | uuid (u : Uuid)
  | obj (v : Nat)
  | fn1 (id : Nat)
  | kSerializer (name : String)
  | serialDescriptor (name : String)
  | encoder (id : Nat)
  | compositeEncoder (id : Nat)
  | decoder (id : Nat)
  | compositeDecoder (id : Nat)
  deriving Inhabited

abbrev SvDataVal := Jvm.JvmVal SvDataExt

/-- Recorded `kotlinx.serialization` encoder events during `serialize` / `write$Self`. -/
inductive SvEncodedElem where
  | beginStructure (encId : Nat) (descName : String)
  | endStructure (encId : Nat) (descName : String)
  | serializable (encId : Nat) (descName : String) (idx : UInt32) (serName : String) (val : SvDataVal)

/-- Heap/oracle state for `SessionValue` data-class and serializer proofs. -/
structure SvDataHeap where
  uuidHash : Uuid → UInt32 := fun _ => 0
  uuidStr : Uuid → String := fun _ => "<uuid>"
  objHash : Nat → UInt32 := fun _ => 0
  objStr : Nat → String := fun _ => "<obj>"
  fn1Eval : Nat → Nat → Nat := fun _ x => x
  encodedElems : List SvEncodedElem := []
  decodeSeq : Bool := true
  decodeIndices : List UInt32 := [0xFFFFFFFF]
  decodeSerializable : UInt32 → String → SvDataVal := fun _ _ => .null
  decoderEvents : List String := []

abbrev SvDataState := Jvm.JvmState SvDataExt SvDataHeap

def initSvDataJvmState (slots : List (Nat × SvDataVal))
    (hp : SvDataHeap := {}) (jh : Jvm.JvmHeap SvDataExt := {}) : SvDataState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def getSvField? (jh : Jvm.JvmHeap SvDataExt) (addr : Nat) (field : String) : Option SvDataVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

def optObjToSvVal : Option Nat → SvDataVal
  | none => .null
  | some v => .ext (.obj v)

def optStrToSvVal : Option String → SvDataVal
  | none => .null
  | some s => .str s

/-- Structural equality on `SvDataExt`: models `Uuid` equality; fails closed on opaque generic `.obj`. -/
def beqSvDataExt : SvDataExt → SvDataExt → Bool
  | .uuid a, .uuid b => decide (a = b)
  | _, _ => false

/-- Subtype relation for `SessionValue` and `kotlinx.serialization` runtime classes. -/
def svDataIsSubtypeOf (subCls supCls : String) : Bool :=
  subCls == supCls ||
  (subCls == "com/alexvanyo/composelife/sessionvalue/SessionValue$$serializer" &&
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
def extractSvDescName? (jh : Jvm.JvmHeap SvDataExt) : SvDataVal → Option String
  | .ext (.serialDescriptor name) => some name
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" fields) =>
      match fields.lookup "serialName" with
      | some (.str name) => some name
      | _ => none
    | _ => none
  | _ => none

/-- Non-recursive base hooks for `SessionValue` data-class and serializer operations. -/
def svDataBaseHooks : Jvm.JvmHooks SvDataExt SvDataHeap where
  beqExt := beqSvDataExt
  isSubtypeOf := svDataIsSubtypeOf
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
    | "kotlin/jvm/functions/Function1", .ext (.fn1 _) => true
    | "kotlinx/serialization/KSerializer", .ext (.kSerializer _) => true
    | "kotlinx/serialization/SerializationStrategy", .ext (.kSerializer _) => true
    | "kotlinx/serialization/DeserializationStrategy", .ext (.kSerializer _) => true
    | "kotlinx/serialization/descriptors/SerialDescriptor", .ext (.serialDescriptor _) => true
    | "kotlinx/serialization/encoding/Encoder", .ext (.encoder _) => true
    | "kotlinx/serialization/encoding/CompositeEncoder", .ext (.compositeEncoder _) => true
    | "kotlinx/serialization/encoding/Decoder", .ext (.decoder _) => true
    | "kotlinx/serialization/encoding/CompositeDecoder", .ext (.compositeDecoder _) => true
    | "java/lang/Object", .ext _ => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "kotlin/uuid/Uuid", .ext (.uuid _) => some v
    | "kotlin/jvm/functions/Function1", .ext (.fn1 _) => some v
    | "kotlinx/serialization/KSerializer", .ext (.kSerializer _) => some v
    | "kotlinx/serialization/SerializationStrategy", .ext (.kSerializer _) => some v
    | "kotlinx/serialization/DeserializationStrategy", .ext (.kSerializer _) => some v
    | "kotlinx/serialization/descriptors/SerialDescriptor", .ext (.serialDescriptor _) => some v
    | "kotlinx/serialization/encoding/Encoder", .ext (.encoder _) => some v
    | "kotlinx/serialization/encoding/CompositeEncoder", .ext (.compositeEncoder _) => some v
    | "kotlinx/serialization/encoding/Decoder", .ext (.decoder _) => some v
    | "kotlinx/serialization/encoding/CompositeDecoder", .ext (.compositeDecoder _) => some v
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
    | "com/alexvanyo/composelife/sessionvalue/SessionValueLeanKt",
        "f_SessionValue_SessionValue_map___redArg",
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;",
        .ext (.fn1 fid) :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/sessionvalue/SessionValue" fields) =>
        match fields.lookup "sessionId", fields.lookup "valueId", fields.lookup "value" with
        | some (.ext (.uuid sid)), some (.ext (.uuid vid)), some (.ext (.obj v)) =>
          let mapped := SessionValue.map ⟨sid, vid, v⟩ (st.heap.fn1Eval fid)
          let (newAddr, h') := st.jvmHeap.alloc
            (.instance "com/alexvanyo/composelife/sessionvalue/SessionValue"
              [("value", .ext (.obj mapped.value)),
               ("valueId", .ext (.uuid mapped.valueId)),
               ("sessionId", .ext (.uuid mapped.sessionId))])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | _ => .inr none
    | "kotlinx/serialization/internal/PluginExceptionsKt", "throwMissingFieldException",
        "(IILkotlinx/serialization/descriptors/SerialDescriptor;)V", _ :: _ :: _ :: _ =>
      .inr none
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
      match extractSvDescName? st.jvmHeap descVal with
      | some descName =>
        let hp' := { st.heap with encodedElems := .beginStructure encId descName :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.compositeEncoder encId) :: rest, heap := hp' })
      | none => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/SerializationStrategy;Ljava/lang/Object;)V",
        val :: .ext (.kSerializer serName) :: idxVal :: descVal :: .ext (.compositeEncoder encId) :: rest =>
      match extractSvDescName? st.jvmHeap descVal, idxVal.asI32? with
      | some descName, some idx =>
        let hp' := { st.heap with
          encodedElems := .serializable encId descName idx serName val :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "endStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        descVal :: .ext (.compositeEncoder encId) :: rest =>
      match extractSvDescName? st.jvmHeap descVal with
      | some descName =>
        let hp' := { st.heap with encodedElems := .endStructure encId descName :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "kotlinx/serialization/encoding/Decoder", "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeDecoder;",
        descVal :: .ext (.decoder decId) :: rest =>
      match extractSvDescName? st.jvmHeap descVal with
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
      match extractSvDescName? st.jvmHeap descVal with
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
      match extractSvDescName? st.jvmHeap descVal, idxVal.asI32? with
      | some _, some idx =>
        .inl (some { st with pc := st.pc + 1, stack := st.heap.decodeSerializable idx serName :: rest })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "endStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        descVal :: .ext (.compositeDecoder _) :: rest =>
      match extractSvDescName? st.jvmHeap descVal with
      | some descName =>
        let hp' := { st.heap with decoderEvents := ("end:" ++ descName) :: st.heap.decoderEvents }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | _, _, _, _ => .inr none

def runSvDataSub (subHooks : Jvm.JvmHooks SvDataExt SvDataHeap) (subFuel : Nat)
    (resolveProg : String → Option (List JvmInstr)) (key : String)
    (args : List (Nat × SvDataVal)) (st : SvDataState) (rest : List SvDataVal) (pushRet : Bool) :
    Option SvDataState ⊕ Option SvDataVal :=
  match resolveProg key with
  | some prog =>
    match Jvm.runJvmResFast subHooks subFuel prog 0 prog (initSvDataJvmState args st.heap st.jvmHeap) with
    | some (retVal, endSt) =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := if pushRet then retVal :: rest else rest
        heap := endSt.heap
        jvmHeap := endSt.jvmHeap
      })
    | none => .inr none
  | none => .inr none

/-- Program resolver for cross-method calls within `SessionValue`, `SessionValue$Companion`, and `SessionValue$$serializer`. -/
def svDataResolveProg : String → Option (List JvmInstr)
  | "com/alexvanyo/composelife/sessionvalue/SessionValue.<init>:(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V" =>
    some SessionValue_init_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValue.<init>:(ILkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V" =>
    some SessionValue_init_1_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValue.copy:(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;" =>
    some SessionValue_copy_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValue.write$Self$ComposeLife_session_value:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;Lkotlinx/serialization/KSerializer;)V" =>
    some SessionValue_write_Self_ComposeLife_session_value_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValue$Companion.<init>:()V" =>
    some SessionValue_Companion_init_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValue$Companion.<init>:(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
    some SessionValue_Companion_init_1_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValue$$serializer.<init>:()V" =>
    some SessionValue__serializer_init_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValue$$serializer.<init>:(Lkotlinx/serialization/KSerializer;)V" =>
    some SessionValue__serializer_init_1_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValue$$serializer.serialize:(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V" =>
    some SessionValue__serializer_serialize_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValue$$serializer.deserialize:(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;" =>
    some SessionValue__serializer_deserialize_prog
  | _ => none

/-- Depth-indexed dispatch hooks for cross-method calls within `SessionValue` and its serializer. -/
def mkSvDataHooksDepth (resolveProg : String → Option (List JvmInstr)) (depth subFuel : Nat) :
    Jvm.JvmHooks SvDataExt SvDataHeap :=
  match depth with
  | 0 => svDataBaseHooks
  | d + 1 =>
    { svDataBaseHooks with
      stepInvokeSpecial := fun st cls method desc =>
        let call? : Option (String × List (Nat × SvDataVal) × List SvDataVal × Bool) :=
          match cls, method, desc, st.stack with
          | "com/alexvanyo/composelife/sessionvalue/SessionValue", "<init>",
              "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V",
              val :: vid :: sid :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, sid), (2, vid), (3, val)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValue", "<init>",
              "(ILkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V",
              marker :: val :: vid :: sid :: seen :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc,
              [(0, recv), (1, seen), (2, sid), (3, vid), (4, val), (5, marker)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValue$Companion", "<init>", "()V",
              recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValue$Companion", "<init>",
              "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
              marker :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, marker)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValue$$serializer", "<init>", "()V",
              recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValue$$serializer", "<init>",
              "(Lkotlinx/serialization/KSerializer;)V",
              typeSer :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, typeSer)], rest, false)
          | _, _, _, _ => none
        match call? with
        | some (key, args, rest, pushRet) =>
          runSvDataSub (mkSvDataHooksDepth resolveProg d subFuel) subFuel resolveProg key args st rest pushRet
        | none => svDataBaseHooks.stepInvokeSpecial st cls method desc
      stepInvokeStatic := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/sessionvalue/SessionValue", "write$Self$ComposeLife_session_value",
            "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;Lkotlinx/serialization/KSerializer;)V",
            typeSer :: descVal :: output :: selfVal :: rest =>
          runSvDataSub (mkSvDataHooksDepth resolveProg d subFuel) subFuel resolveProg
            (cls ++ "." ++ method ++ ":" ++ desc)
            [(0, selfVal), (1, output), (2, descVal), (3, typeSer)] st rest false
        | _, _, _, _ => svDataBaseHooks.stepInvokeStatic st cls method desc
      stepInvokeVirtual := fun st cls method desc =>
        let call? : Option (String × List (Nat × SvDataVal) × List SvDataVal × Bool) :=
          match cls, method, desc, st.stack with
          | "com/alexvanyo/composelife/sessionvalue/SessionValue", "copy",
              "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;",
              val :: vid :: sid :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, sid), (2, vid), (3, val)], rest, true)
          | "com/alexvanyo/composelife/sessionvalue/SessionValue$$serializer", "serialize",
              "(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
              val :: enc :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, enc), (2, val)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValue$$serializer", "deserialize",
              "(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;",
              dec :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, dec)], rest, true)
          | _, _, _, _ => none
        match call? with
        | some (key, args, rest, pushRet) =>
          runSvDataSub (mkSvDataHooksDepth resolveProg d subFuel) subFuel resolveProg key args st rest pushRet
        | none => svDataBaseHooks.stepInvokeVirtual st cls method desc }

def svDataHooks : Jvm.JvmHooks SvDataExt SvDataHeap :=
  mkSvDataHooksDepth svDataResolveProg 1 60

def svDataHooks2 : Jvm.JvmHooks SvDataExt SvDataHeap :=
  mkSvDataHooksDepth svDataResolveProg 2 180

/-- Heap containing a single initialized `SessionValue` instance at address `0`. -/
def mkSvInstanceHeap (sid vid : Uuid) (val : SvDataVal) : Jvm.JvmHeap SvDataExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/sessionvalue/SessionValue"
        [("value", val), ("valueId", .ext (.uuid vid)), ("sessionId", .ext (.uuid sid))]
    ] }

/-- Heap containing an initialized `SessionValue$$serializer` instance at address `0`. -/
def mkSvSerializerHeap (descName typeSerName : String) : Jvm.JvmHeap SvDataExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/sessionvalue/SessionValue$$serializer"
        [("typeSerial0", .ext (.kSerializer typeSerName)),
         ("descriptor", .ext (.serialDescriptor descName))]
    ] }

/-! ### Helper Lemmas -/

private theorem beqSvDataExt_uuid_self (u : Uuid) : beqSvDataExt (.uuid u) (.uuid u) = true := by
  simp [beqSvDataExt]

private theorem tableswitchTarget_svDeserializer_unknown (badIdx : UInt32)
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

private theorem runWithHandlersFast_tableswitch
    {hooks : Jvm.JvmHooks SvDataExt SvDataHeap} {handlers : List Jvm.JvmExceptionHandler}
    {throwHook : Jvm.JvmThrowHook SvDataExt SvDataHeap} {fuel pc : Nat}
    {prog restInstrs : List JvmInstr} {low : Int32} {targets : List Nat} {defTgt tgt : Nat}
    {kv : UInt32} {stkRest : List SvDataVal} {locs : Nat → SvDataVal}
    {jh : Jvm.JvmHeap SvDataExt} {hp : SvDataHeap}
    (htgt : Jvm.tableswitchTarget kv low targets defTgt = tgt) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
      (.tableswitch low targets defTgt :: restInstrs) ⟨pc, .i32 kv :: stkRest, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog tgt (prog.drop tgt)
      ⟨tgt, stkRest, locs, jh, hp⟩ := by
  simp [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.dispatchBranch, htgt]

private theorem runJvmRes_step_inl_sv {hooks : Jvm.JvmHooks SvDataExt SvDataHeap}
    {fuel : Nat} {prog : List JvmInstr} {st st' : SvDataState} {instr : JvmInstr}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr st = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog st instr hfetch hnobr, hstep]

private theorem runJvmRes_ifeq_sv {hooks : Jvm.JvmHooks SvDataExt SvDataHeap}
    {fuel : Nat} {prog : List JvmInstr} {pc target : Nat} {v : SvDataVal} {rest : List SvDataVal}
    {locs : Nat → SvDataVal} {jh : Jvm.JvmHeap SvDataExt} {hp : SvDataHeap} {b : Bool}
    (hfetch : prog[pc]? = some (.ifeq target))
    (hzero : hooks.isZero? v = some b) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, v :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨if b then target else pc + 1, rest, locs, jh, hp⟩ := by
  cases b <;> simp [Jvm.runJvmRes, hfetch, hzero]

private theorem runJvmRes_if_icmpeq_sv {hooks : Jvm.JvmHooks SvDataExt SvDataHeap}
    {fuel : Nat} {prog : List JvmInstr} {pc target : Nat} {av bv : UInt32} {rest : List SvDataVal}
    {locs : Nat → SvDataVal} {jh : Jvm.JvmHeap SvDataExt} {hp : SvDataHeap}
    (hfetch : prog[pc]? = some (.if_icmpeq target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .i32 bv :: .i32 av :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨if av == bv then target else pc + 1, rest, locs, jh, hp⟩ := by
  by_cases h : av == bv <;> simp [Jvm.runJvmRes, hfetch, h]

/-! ### 1. `SessionValue` (16 methods) -/

theorem sessionValue_init_equiv (sid vid : Uuid) (val : SvDataVal) (hp : SvDataHeap) :
    let jh : Jvm.JvmHeap SvDataExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValue" []] }
    ∃ endSt,
      Jvm.runJvmRes svDataBaseHooks 25 SessionValue_init_prog
        (initSvDataJvmState [(0, .heapRef 0), (1, .ext (.uuid sid)), (2, .ext (.uuid vid)), (3, val)] hp jh) =
        some (.unit, endSt) ∧
      getSvField? endSt.jvmHeap 0 "sessionId" = some (.ext (.uuid sid)) ∧
      getSvField? endSt.jvmHeap 0 "valueId" = some (.ext (.uuid vid)) ∧
      getSvField? endSt.jvmHeap 0 "value" = some val := by
  jvm_prove

theorem sessionValue_getSessionId_equiv (sid vid : Uuid) (val : SvDataVal) (hp : SvDataHeap) :
    Jvm.runJvm svDataBaseHooks 10 SessionValue_getSessionId_prog
      (initSvDataJvmState [(0, .heapRef 0)] hp (mkSvInstanceHeap sid vid val)) =
    some (.ext (.uuid sid)) := by
  jvm_prove

theorem sessionValue_getValueId_equiv (sid vid : Uuid) (val : SvDataVal) (hp : SvDataHeap) :
    Jvm.runJvm svDataBaseHooks 10 SessionValue_getValueId_prog
      (initSvDataJvmState [(0, .heapRef 0)] hp (mkSvInstanceHeap sid vid val)) =
    some (.ext (.uuid vid)) := by
  jvm_prove

theorem sessionValue_getValue_equiv (sid vid : Uuid) (val : SvDataVal) (hp : SvDataHeap) :
    Jvm.runJvm svDataBaseHooks 10 SessionValue_getValue_prog
      (initSvDataJvmState [(0, .heapRef 0)] hp (mkSvInstanceHeap sid vid val)) =
    some val := by
  jvm_prove

theorem sessionValue_map_equiv (sid vid : Uuid) (v fid : Nat) (hp : SvDataHeap) :
    let mapped := SessionValue.map ⟨sid, vid, v⟩ (hp.fn1Eval fid)
    ∃ endSt,
      Jvm.runJvmRes svDataBaseHooks 25 SessionValue_map_prog
        (initSvDataJvmState [(0, .heapRef 0), (1, .ext (.fn1 fid))] hp (mkSvInstanceHeap sid vid (.ext (.obj v)))) =
        some (.heapRef 1, endSt) ∧
      getSvField? endSt.jvmHeap 1 "sessionId" = some (.ext (.uuid mapped.sessionId)) ∧
      getSvField? endSt.jvmHeap 1 "valueId" = some (.ext (.uuid mapped.valueId)) ∧
      getSvField? endSt.jvmHeap 1 "value" = some (.ext (.obj mapped.value)) := by
  jvm_prove

theorem sessionValue_component1_equiv (sid vid : Uuid) (val : SvDataVal) (hp : SvDataHeap) :
    Jvm.runJvm svDataBaseHooks 10 SessionValue_component1_prog
      (initSvDataJvmState [(0, .heapRef 0)] hp (mkSvInstanceHeap sid vid val)) =
    some (.ext (.uuid sid)) := by
  jvm_prove

theorem sessionValue_component2_equiv (sid vid : Uuid) (val : SvDataVal) (hp : SvDataHeap) :
    Jvm.runJvm svDataBaseHooks 10 SessionValue_component2_prog
      (initSvDataJvmState [(0, .heapRef 0)] hp (mkSvInstanceHeap sid vid val)) =
    some (.ext (.uuid vid)) := by
  jvm_prove

theorem sessionValue_component3_equiv (sid vid : Uuid) (val : SvDataVal) (hp : SvDataHeap) :
    Jvm.runJvm svDataBaseHooks 10 SessionValue_component3_prog
      (initSvDataJvmState [(0, .heapRef 0)] hp (mkSvInstanceHeap sid vid val)) =
    some val := by
  jvm_prove

theorem sessionValue_copy_equiv
    (origSid origVid newSid newVid : Uuid) (origVal newVal : SvDataVal) (hp : SvDataHeap) :
    ∃ endSt,
      Jvm.runJvmRes svDataHooks 25 SessionValue_copy_prog
        (initSvDataJvmState
          [(0, .heapRef 0), (1, .ext (.uuid newSid)), (2, .ext (.uuid newVid)), (3, newVal)]
          hp (mkSvInstanceHeap origSid origVid origVal)) =
        some (.heapRef 1, endSt) ∧
      getSvField? endSt.jvmHeap 1 "sessionId" = some (.ext (.uuid newSid)) ∧
      getSvField? endSt.jvmHeap 1 "valueId" = some (.ext (.uuid newVid)) ∧
      getSvField? endSt.jvmHeap 1 "value" = some newVal := by
  jvm_prove

theorem sessionValue_copy_default_equiv
    (origSid origVid newSid newVid : Uuid) (origVal newVal : SvDataVal) (mask : UInt32) (hp : SvDataHeap) :
    let expSid := if (mask &&& 1) == 0 then newSid else origSid
    let expVid := if (mask &&& 2) == 0 then newVid else origVid
    let expVal := if (mask &&& 4) == 0 then newVal else origVal
    ∃ endSt,
      Jvm.runJvmRes svDataHooks2 40 SessionValue_copy_default_prog
        (initSvDataJvmState
          [(0, .heapRef 0), (1, .ext (.uuid newSid)), (2, .ext (.uuid newVid)),
           (3, newVal), (4, .i32 mask), (5, .null)]
          hp (mkSvInstanceHeap origSid origVid origVal)) =
        some (.heapRef 1, endSt) ∧
      getSvField? endSt.jvmHeap 1 "sessionId" = some (.ext (.uuid expSid)) ∧
      getSvField? endSt.jvmHeap 1 "valueId" = some (.ext (.uuid expVid)) ∧
      getSvField? endSt.jvmHeap 1 "value" = some expVal := by
  intro expSid expVid expVal
  let jh0 := mkSvInstanceHeap origSid origVid origVal
  have hCopy : ∀ (f : Nat) (locs : Nat → SvDataVal),
      locs 0 = .heapRef 0 → locs 1 = .ext (.uuid expSid) → locs 2 = .ext (.uuid expVid) → locs 3 = expVal →
      ∃ endSt,
        Jvm.runJvmRes svDataHooks2 (f + 6) SessionValue_copy_default_prog ⟨21, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        getSvField? endSt.jvmHeap 1 "sessionId" = some (.ext (.uuid expSid)) ∧
        getSvField? endSt.jvmHeap 1 "valueId" = some (.ext (.uuid expVid)) ∧
        getSvField? endSt.jvmHeap 1 "value" = some expVal := by
    intro f locs h0 h1 h2 h3
    rw [runJvmRes_step_inl_sv rfl rfl rfl]; dsimp only; rw [h0]
    rw [runJvmRes_step_inl_sv rfl rfl rfl]; dsimp only; rw [h1]
    rw [runJvmRes_step_inl_sv rfl rfl rfl]; dsimp only; rw [h2]
    rw [runJvmRes_step_inl_sv rfl rfl rfl]; dsimp only; rw [h3]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  have hAfter2 : ∀ (f : Nat) (locs : Nat → SvDataVal),
      locs 0 = .heapRef 0 → locs 1 = .ext (.uuid expSid) → locs 2 = .ext (.uuid expVid) →
      locs 3 = newVal → locs 4 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes svDataHooks2 (f + 13) SessionValue_copy_default_prog ⟨14, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        getSvField? endSt.jvmHeap 1 "sessionId" = some (.ext (.uuid expSid)) ∧
        getSvField? endSt.jvmHeap 1 "valueId" = some (.ext (.uuid expVid)) ∧
        getSvField? endSt.jvmHeap 1 "value" = some expVal := by
    intro f locs h0 h1 h2 h3 h4
    rw [runJvmRes_step_inl_sv rfl rfl rfl]; dsimp only; rw [h4]
    rw [runJvmRes_step_inl_sv rfl rfl rfl]
    rw [runJvmRes_step_inl_sv rfl rfl rfl]
    rw [runJvmRes_ifeq_sv (b := ((mask &&& 4) == 0)) rfl rfl]
    cases hm4 : ((mask &&& 4) == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [runJvmRes_step_inl_sv rfl rfl rfl]; dsimp only; rw [h0]
      rw [runJvmRes_step_inl_sv rfl rfl rfl]
      rw [runJvmRes_step_inl_sv rfl rfl rfl]
      exact hCopy f _ (by simp [setLocal, h0]) (by simp [setLocal, h1])
        (by simp [setLocal, h2]) (by simp [setLocal, expVal, hm4])
    · simp only [↓reduceIte]
      exact hCopy (f + 3) locs h0 h1 h2 (by simp [h3, expVal, hm4])
  have hAfter1 : ∀ (f : Nat) (locs : Nat → SvDataVal),
      locs 0 = .heapRef 0 → locs 1 = .ext (.uuid expSid) → locs 2 = .ext (.uuid newVid) →
      locs 3 = newVal → locs 4 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes svDataHooks2 (f + 20) SessionValue_copy_default_prog ⟨7, [], locs, jh0, hp⟩ =
          some (.heapRef 1, endSt) ∧
        getSvField? endSt.jvmHeap 1 "sessionId" = some (.ext (.uuid expSid)) ∧
        getSvField? endSt.jvmHeap 1 "valueId" = some (.ext (.uuid expVid)) ∧
        getSvField? endSt.jvmHeap 1 "value" = some expVal := by
    intro f locs h0 h1 h2 h3 h4
    rw [runJvmRes_step_inl_sv rfl rfl rfl]; dsimp only; rw [h4]
    rw [runJvmRes_step_inl_sv rfl rfl rfl]
    rw [runJvmRes_step_inl_sv rfl rfl rfl]
    rw [runJvmRes_ifeq_sv (b := ((mask &&& 2) == 0)) rfl rfl]
    cases hm2 : ((mask &&& 2) == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [runJvmRes_step_inl_sv rfl rfl rfl]; dsimp only; rw [h0]
      rw [runJvmRes_step_inl_sv rfl rfl rfl]
      rw [runJvmRes_step_inl_sv rfl rfl rfl]
      exact hAfter2 f _ (by simp [setLocal, h0]) (by simp [setLocal, h1])
        (by simp [setLocal, expVid, hm2]) (by simp [setLocal, h3]) (by simp [setLocal, h4])
    · simp only [↓reduceIte]
      exact hAfter2 (f + 3) locs h0 h1 (by simp [h2, expVid, hm2]) h3 h4
  let locs0 :=
    (initSvDataJvmState
      [(0, .heapRef 0), (1, .ext (.uuid newSid)), (2, .ext (.uuid newVid)),
       (3, newVal), (4, .i32 mask), (5, .null)] hp jh0).locals
  change ∃ endSt, Jvm.runJvmRes svDataHooks2 40 SessionValue_copy_default_prog ⟨0, [], locs0, jh0, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl_sv rfl rfl rfl]
  rw [runJvmRes_step_inl_sv rfl rfl rfl]
  rw [runJvmRes_step_inl_sv rfl rfl rfl]
  rw [runJvmRes_ifeq_sv (b := ((mask &&& 1) == 0)) rfl rfl]
  cases hm1 : ((mask &&& 1) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runJvmRes_step_inl_sv rfl rfl rfl]
    rw [runJvmRes_step_inl_sv rfl rfl rfl]
    rw [runJvmRes_step_inl_sv rfl rfl rfl]
    exact hAfter1 13 _ (by rfl) (by simp [setLocal, expSid, hm1]) (by rfl) (by rfl) (by rfl)
  · simp only [↓reduceIte]
    exact hAfter1 16 locs0 (by rfl)
      (by simp [locs0, initSvDataJvmState, Jvm.initJvmState, setLocal, expSid, hm1])
      (by rfl) (by rfl) (by rfl)

theorem sessionValue_toString_equiv (sid vid : Uuid) (optVal : Option Nat) (hp : SvDataHeap) :
    Jvm.runJvm svDataBaseHooks 15 SessionValue_toString_prog
      (initSvDataJvmState [(0, .heapRef 0)] hp (mkSvInstanceHeap sid vid (optObjToSvVal optVal))) =
    some (.str ("SessionValue(sessionId=" ++ hp.uuidStr sid ++ ", valueId=" ++ hp.uuidStr vid ++
      ", value=" ++ (match optVal with | none => "null" | some v => hp.objStr v) ++ ")")) := by
  have h :
      Jvm.runJvm svDataBaseHooks 15 SessionValue_toString_prog
        (initSvDataJvmState [(0, .heapRef 0)] hp (mkSvInstanceHeap sid vid (optObjToSvVal optVal))) =
      some (.str ("SessionValue(sessionId=" ++ (hp.uuidStr sid ++ (", valueId=" ++ (hp.uuidStr vid ++
        (", value=" ++ ((match optVal with | none => "null" | some v => hp.objStr v) ++ ")"))))))) := by
    cases optVal with
    | none => jvm_prove
    | some v => jvm_prove
  rw [h]
  simp only [String.append_assoc]

theorem sessionValue_hashCode_equiv (sid vid : Uuid) (optVal : Option Nat) (hp : SvDataHeap) :
    Jvm.runJvm svDataBaseHooks 35 SessionValue_hashCode_prog
      (initSvDataJvmState [(0, .heapRef 0)] hp (mkSvInstanceHeap sid vid (optObjToSvVal optVal))) =
    some (.i32 (((hp.uuidHash sid * 31 + hp.uuidHash vid) * 31) +
      (match optVal with | none => 0 | some v => hp.objHash v))) := by
  cases optVal with
  | none => jvm_prove
  | some v => jvm_prove

theorem sessionValue_equals_refl_equiv (sid vid : Uuid) (val : SvDataVal) (hp : SvDataHeap) :
    Jvm.runJvm svDataBaseHooks 10 SessionValue_equals_prog
      (initSvDataJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp (mkSvInstanceHeap sid vid val)) =
    some (.i32 1) := by
  jvm_prove

theorem sessionValue_equals_null_equiv (sid vid : Uuid) (val : SvDataVal) (hp : SvDataHeap) :
    Jvm.runJvm svDataBaseHooks 15 SessionValue_equals_prog
      (initSvDataJvmState [(0, .heapRef 0), (1, .null)] hp (mkSvInstanceHeap sid vid val)) =
    some (.i32 0) := by
  jvm_prove

theorem sessionValue_equals_otherClass_equiv (sid vid : Uuid) (val : SvDataVal) (hp : SvDataHeap) :
    let jh : Jvm.JvmHeap SvDataExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/sessionvalue/SessionValue"
            [("value", val), ("valueId", .ext (.uuid vid)), ("sessionId", .ext (.uuid sid))],
          .instance "java/lang/Object" []
        ] }
    Jvm.runJvm svDataBaseHooks 15 SessionValue_equals_prog
      (initSvDataJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
    some (.i32 0) := by
  jvm_prove

theorem sessionValue_equals_fields_equiv
    (sid1 vid1 sid2 vid2 : Uuid) (v1 v2 : Option String) (hp : SvDataHeap) :
    let jh : Jvm.JvmHeap SvDataExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/sessionvalue/SessionValue"
            [("value", optStrToSvVal v1), ("valueId", .ext (.uuid vid1)), ("sessionId", .ext (.uuid sid1))],
          .instance "com/alexvanyo/composelife/sessionvalue/SessionValue"
            [("value", optStrToSvVal v2), ("valueId", .ext (.uuid vid2)), ("sessionId", .ext (.uuid sid2))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes svDataBaseHooks 45 SessionValue_equals_prog
        (initSvDataJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 (if sid1 == sid2 && vid1 == vid2 && v1 == v2 then 1 else 0), endSt) := by
  intro jh
  have hSidEq : Jvm.JvmVal.beqVal svDataBaseHooks.beqExt (.ext (.uuid sid1)) (.ext (.uuid sid2)) = (sid1 == sid2) := by
    change decide (sid1 = sid2) = (sid1 == sid2)
    cases h : (sid1 == sid2) <;> simp_all [beq_iff_eq]
  have hVidEq : Jvm.JvmVal.beqVal svDataBaseHooks.beqExt (.ext (.uuid vid1)) (.ext (.uuid vid2)) = (vid1 == vid2) := by
    change decide (vid1 = vid2) = (vid1 == vid2)
    cases h : (vid1 == vid2) <;> simp_all [beq_iff_eq]
  refine Jvm.runJvmRes_exists_of_fast _ _ _ _ _ rfl ?_
  let locs2 := setLocal (initSvDataJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh).locals 2 (.heapRef 1)
  have h0to17 : ∀ k,
      Jvm.runJvmResFast svDataBaseHooks (k + 13) SessionValue_equals_prog 0 SessionValue_equals_prog
        (initSvDataJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
      Jvm.runJvmResFast svDataBaseHooks k SessionValue_equals_prog 17
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
          SessionValue_equals_prog.drop 18)
        ⟨17, [.ext (.uuid sid2), .ext (.uuid sid1)], locs2, jh, hp⟩ := fun _ => by jvm_rfl
  rw [h0to17 32]
  rw [Jvm.runJvmResFast_step_of_stepInstr svDataBaseHooks rfl (by simp)
    (Jvm.stepInstr_areEqual svDataBaseHooks (a := .ext (.uuid sid1)) (b := .ext (.uuid sid2))
      (beqSvDataExt_uuid_self sid1) (beqSvDataExt_uuid_self sid2)) rfl]
  rw [hSidEq]
  cases hSid : (sid1 == sid2)
  · simp only [Bool.false_and]
    jvm_rfl
  · simp only [Bool.true_and]
    have h18to25 : ∀ k,
        Jvm.runJvmResFast svDataBaseHooks (k + 5) SessionValue_equals_prog 18 (SessionValue_equals_prog.drop 18)
          ⟨18, [.bool true], locs2, jh, hp⟩ =
        Jvm.runJvmResFast svDataBaseHooks k SessionValue_equals_prog 25
          (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
            SessionValue_equals_prog.drop 26)
          ⟨25, [.ext (.uuid vid2), .ext (.uuid vid1)], locs2, jh, hp⟩ := fun _ => by jvm_rfl
    rw [h18to25 26]
    rw [Jvm.runJvmResFast_step_of_stepInstr svDataBaseHooks rfl (by simp)
      (Jvm.stepInstr_areEqual svDataBaseHooks (a := .ext (.uuid vid1)) (b := .ext (.uuid vid2))
        (beqSvDataExt_uuid_self vid1) (beqSvDataExt_uuid_self vid2)) rfl]
    rw [hVidEq]
    cases hVid : (vid1 == vid2)
    · simp only [Bool.false_and]
      jvm_rfl
    · simp only [Bool.true_and]
      have h26to33 : ∀ k,
          Jvm.runJvmResFast svDataBaseHooks (k + 5) SessionValue_equals_prog 26 (SessionValue_equals_prog.drop 26)
            ⟨26, [.bool true], locs2, jh, hp⟩ =
          Jvm.runJvmResFast svDataBaseHooks k SessionValue_equals_prog 33
            (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
              SessionValue_equals_prog.drop 34)
            ⟨33, [optStrToSvVal v2, optStrToSvVal v1], locs2, jh, hp⟩ := fun _ => by jvm_rfl
      rw [h26to33 20]
      cases v1 with
      | none =>
        cases v2 with
        | none => jvm_rfl
        | some s2 => jvm_rfl
      | some s1 =>
        cases v2 with
        | none => jvm_rfl
        | some s2 =>
          rw [Jvm.runJvmResFast_step_of_stepInstr svDataBaseHooks rfl (by simp)
            (Jvm.stepInstr_areEqual svDataBaseHooks (a := .str s1) (b := .str s2) rfl rfl) rfl]
          have hStrEq : Jvm.JvmVal.beqVal svDataBaseHooks.beqExt (.str s1) (.str s2) = (s1 == s2) := rfl
          have hOptEq : ((some s1 : Option String) == some s2) = (s1 == s2) := rfl
          rw [hStrEq, hOptEq]
          cases hs : (s1 == s2) <;> jvm_rfl

theorem sessionValue_writeSelf_equiv
    (sid vid : Uuid) (val : SvDataVal) (encId : Nat) (descName typeSerName : String) (hp : SvDataHeap) :
    ∃ endSt,
      Jvm.runJvmRes svDataBaseHooks 35 SessionValue_write_Self_ComposeLife_session_value_prog
        (initSvDataJvmState
          [(0, .heapRef 0), (1, .ext (.compositeEncoder encId)),
           (2, .ext (.serialDescriptor descName)), (3, .ext (.kSerializer typeSerName))]
          hp (mkSvInstanceHeap sid vid val)) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .serializable encId descName 2 typeSerName val ::
        .serializable encId descName 1 "kotlinx/serialization/internal/UuidSerializer" (.ext (.uuid vid)) ::
        .serializable encId descName 0 "kotlinx/serialization/internal/UuidSerializer" (.ext (.uuid sid)) ::
        hp.encodedElems := by
  jvm_prove

theorem sessionValue_init_1_equiv
    (seen : UInt32) (hseen : (7 &&& seen) == 7) (sid vid : Uuid) (val : SvDataVal) (hp : SvDataHeap) :
    let jh : Jvm.JvmHeap SvDataExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValue" []] }
    ∃ endSt,
      Jvm.runJvmRes svDataBaseHooks 25 SessionValue_init_1_prog
        (initSvDataJvmState
          [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.uuid sid)), (3, .ext (.uuid vid)), (4, val), (5, .null)]
          hp jh) =
        some (.unit, endSt) ∧
      getSvField? endSt.jvmHeap 0 "sessionId" = some (.ext (.uuid sid)) ∧
      getSvField? endSt.jvmHeap 0 "valueId" = some (.ext (.uuid vid)) ∧
      getSvField? endSt.jvmHeap 0 "value" = some val := by
  intro jh
  have hEq : (7 == (7 &&& seen)) = true := by
    have h7 : (7 &&& seen) = 7 := beq_iff_eq.mp hseen
    rw [h7]; rfl
  let locs :=
    (initSvDataJvmState
      [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.uuid sid)), (3, .ext (.uuid vid)), (4, val), (5, .null)]
      hp jh).locals
  change ∃ endSt, Jvm.runJvmRes svDataBaseHooks 25 SessionValue_init_1_prog ⟨0, [], locs, jh, hp⟩ = _ ∧ _
  rw [runJvmRes_step_inl_sv rfl rfl rfl]
  rw [runJvmRes_step_inl_sv rfl rfl rfl]
  rw [runJvmRes_step_inl_sv rfl rfl rfl]
  rw [runJvmRes_step_inl_sv rfl rfl rfl]
  rw [runJvmRes_if_icmpeq_sv rfl]
  rw [hEq]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem sessionValue_init_1_missingField_traps
    (seen : UInt32) (hbad : (7 == (7 &&& seen)) = false) (sid vid : Uuid) (val : SvDataVal) (hp : SvDataHeap) :
    let jh : Jvm.JvmHeap SvDataExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValue" []],
        statics := [("com/alexvanyo/composelife/sessionvalue/SessionValue", "$cachedDescriptor",
          .ext (.serialDescriptor "com.alexvanyo.composelife.sessionvalue.SessionValue"))] }
    Jvm.runJvmRes svDataBaseHooks 25 SessionValue_init_1_prog
      (initSvDataJvmState
        [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.uuid sid)), (3, .ext (.uuid vid)), (4, val), (5, .null)]
        hp jh) = none := by
  intro jh
  let locs :=
    (initSvDataJvmState
      [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.uuid sid)), (3, .ext (.uuid vid)), (4, val), (5, .null)]
      hp jh).locals
  change Jvm.runJvmRes svDataBaseHooks 25 SessionValue_init_1_prog ⟨0, [], locs, jh, hp⟩ = none
  rw [runJvmRes_step_inl_sv rfl rfl rfl]
  rw [runJvmRes_step_inl_sv rfl rfl rfl]
  rw [runJvmRes_step_inl_sv rfl rfl rfl]
  rw [runJvmRes_step_inl_sv rfl rfl rfl]
  rw [runJvmRes_if_icmpeq_sv rfl]
  rw [hbad]
  rfl

theorem sessionValue_clinit_equiv (hp : SvDataHeap) :
    ∃ endSt,
      Jvm.runJvmRes svDataHooks2 40 SessionValue_clinit_prog (initSvDataJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/sessionvalue/SessionValue" "Companion" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "com/alexvanyo/composelife/sessionvalue/SessionValue$Companion" []) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/sessionvalue/SessionValue" "$stable" =
        some (.i32 8) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/sessionvalue/SessionValue" "$cachedDescriptor" =
        some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:value", .bool false), ("elem:valueId", .bool false), ("elem:sessionId", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.sessionvalue.SessionValue"),
           ("generatedSerializer", .null), ("elementsCount", .i32 3)]) := by
  jvm_prove

/-! ### 2. `SessionValue$Companion` (3 methods) -/

theorem sessionValueCompanion_init_equiv (hp : SvDataHeap) :
    let jh : Jvm.JvmHeap SvDataExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValue$Companion" []] }
    Jvm.runJvm svDataBaseHooks 10 SessionValue_Companion_init_prog
      (initSvDataJvmState [(0, .heapRef 0)] hp jh) =
    some .unit := by
  jvm_prove

theorem sessionValueCompanion_init_1_equiv (hp : SvDataHeap) :
    let jh : Jvm.JvmHeap SvDataExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValue$Companion" []] }
    Jvm.runJvm svDataHooks 10 SessionValue_Companion_init_1_prog
      (initSvDataJvmState [(0, .heapRef 0), (1, .null)] hp jh) =
    some .unit := by
  jvm_prove

theorem sessionValueCompanion_serializer_equiv (typeSerName : String) (hp : SvDataHeap) :
    let jh : Jvm.JvmHeap SvDataExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValue$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes svDataHooks2 30 SessionValue_Companion_serializer_prog
        (initSvDataJvmState [(0, .heapRef 0), (1, .ext (.kSerializer typeSerName))] hp jh) =
        some (.heapRef 1, endSt) ∧
      getSvField? endSt.jvmHeap 1 "typeSerial0" = some (.ext (.kSerializer typeSerName)) ∧
      getSvField? endSt.jvmHeap 1 "descriptor" = some (.heapRef 2) ∧
      endSt.jvmHeap.get? 2 =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:value", .bool false), ("elem:valueId", .bool false), ("elem:sessionId", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.sessionvalue.SessionValue"),
           ("generatedSerializer", .heapRef 1), ("elementsCount", .i32 3)]) := by
  jvm_prove

/-! ### 3. `SessionValue$$serializer` (11 methods) -/

theorem sessionValueSerializer_init_equiv (hp : SvDataHeap) :
    let jh : Jvm.JvmHeap SvDataExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValue$$serializer" []] }
    ∃ endSt,
      Jvm.runJvmRes svDataBaseHooks 40 SessionValue__serializer_init_prog
        (initSvDataJvmState [(0, .heapRef 0)] hp jh) =
        some (.unit, endSt) ∧
      getSvField? endSt.jvmHeap 0 "descriptor" = some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:value", .bool false), ("elem:valueId", .bool false), ("elem:sessionId", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.sessionvalue.SessionValue"),
           ("generatedSerializer", .heapRef 0), ("elementsCount", .i32 3)]) := by
  jvm_prove

theorem sessionValueSerializer_init_1_equiv (typeSerName : String) (hp : SvDataHeap) :
    let jh : Jvm.JvmHeap SvDataExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValue$$serializer" []] }
    ∃ endSt,
      Jvm.runJvmRes svDataHooks 25 SessionValue__serializer_init_1_prog
        (initSvDataJvmState [(0, .heapRef 0), (1, .ext (.kSerializer typeSerName))] hp jh) =
        some (.unit, endSt) ∧
      getSvField? endSt.jvmHeap 0 "typeSerial0" = some (.ext (.kSerializer typeSerName)) ∧
      getSvField? endSt.jvmHeap 0 "descriptor" = some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:value", .bool false), ("elem:valueId", .bool false), ("elem:sessionId", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.sessionvalue.SessionValue"),
           ("generatedSerializer", .heapRef 0), ("elementsCount", .i32 3)]) := by
  jvm_prove

theorem sessionValueSerializer_getDescriptor_equiv (descName typeSerName : String) (hp : SvDataHeap) :
    Jvm.runJvm svDataBaseHooks 10 SessionValue__serializer_getDescriptor_prog
      (initSvDataJvmState [(0, .heapRef 0)] hp (mkSvSerializerHeap descName typeSerName)) =
    some (.ext (.serialDescriptor descName)) := by
  jvm_prove

theorem sessionValueSerializer_getTypeSerial0_equiv (descName typeSerName : String) (hp : SvDataHeap) :
    Jvm.runJvm svDataBaseHooks 10 SessionValue__serializer_getTypeSerial0_prog
      (initSvDataJvmState [(0, .heapRef 0)] hp (mkSvSerializerHeap descName typeSerName)) =
    some (.ext (.kSerializer typeSerName)) := by
  jvm_prove

theorem sessionValueSerializer_childSerializers_equiv (descName typeSerName : String) (hp : SvDataHeap) :
    ∃ endSt,
      Jvm.runJvmRes svDataBaseHooks 30 SessionValue__serializer_childSerializers_prog
        (initSvDataJvmState [(0, .heapRef 0)] hp (mkSvSerializerHeap descName typeSerName)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.kSerializer "kotlinx/serialization/internal/UuidSerializer"),
            .ext (.kSerializer "kotlinx/serialization/internal/UuidSerializer"),
            .ext (.kSerializer typeSerName)]) := by
  jvm_prove

theorem sessionValueSerializer_typeParametersSerializers_equiv (descName typeSerName : String) (hp : SvDataHeap) :
    ∃ endSt,
      Jvm.runJvmRes svDataBaseHooks 20 SessionValue__serializer_typeParametersSerializers_prog
        (initSvDataJvmState [(0, .heapRef 0)] hp (mkSvSerializerHeap descName typeSerName)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.kSerializer typeSerName)]) := by
  jvm_prove

theorem sessionValueSerializer_serialize_equiv
    (sid vid : Uuid) (val : SvDataVal) (encId : Nat) (descName typeSerName : String) (hp : SvDataHeap) :
    let jh : Jvm.JvmHeap SvDataExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/sessionvalue/SessionValue$$serializer"
            [("typeSerial0", .ext (.kSerializer typeSerName)),
             ("descriptor", .ext (.serialDescriptor descName))],
          .instance "com/alexvanyo/composelife/sessionvalue/SessionValue"
            [("value", val), ("valueId", .ext (.uuid vid)), ("sessionId", .ext (.uuid sid))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes svDataHooks 35 SessionValue__serializer_serialize_prog
        (initSvDataJvmState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 1)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId descName ::
        .serializable encId descName 2 typeSerName val ::
        .serializable encId descName 1 "kotlinx/serialization/internal/UuidSerializer" (.ext (.uuid vid)) ::
        .serializable encId descName 0 "kotlinx/serialization/internal/UuidSerializer" (.ext (.uuid sid)) ::
        .beginStructure encId descName ::
        hp.encodedElems := by
  jvm_prove

theorem sessionValueSerializer_serialize_1_equiv
    (sid vid : Uuid) (val : SvDataVal) (encId : Nat) (descName typeSerName : String) (hp : SvDataHeap) :
    let jh : Jvm.JvmHeap SvDataExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/sessionvalue/SessionValue$$serializer"
            [("typeSerial0", .ext (.kSerializer typeSerName)),
             ("descriptor", .ext (.serialDescriptor descName))],
          .instance "com/alexvanyo/composelife/sessionvalue/SessionValue"
            [("value", val), ("valueId", .ext (.uuid vid)), ("sessionId", .ext (.uuid sid))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes svDataHooks2 20 SessionValue__serializer_serialize_1_prog
        (initSvDataJvmState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 1)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId descName ::
        .serializable encId descName 2 typeSerName val ::
        .serializable encId descName 1 "kotlinx/serialization/internal/UuidSerializer" (.ext (.uuid vid)) ::
        .serializable encId descName 0 "kotlinx/serialization/internal/UuidSerializer" (.ext (.uuid sid)) ::
        .beginStructure encId descName ::
        hp.encodedElems := by
  jvm_prove

theorem sessionValueSerializer_deserialize_seq_equiv
    (sid vid : Uuid) (val : SvDataVal) (decId : Nat) (descName typeSerName : String) (hp : SvDataHeap) :
    let hp0 : SvDataHeap :=
      { hp with
        decodeSeq := true
        decodeSerializable := fun idx _ =>
          match idx with
          | 0 => .ext (.uuid sid)
          | 1 => .ext (.uuid vid)
          | _ => val }
    ∃ endSt,
      Jvm.runJvmRes svDataHooks 90 SessionValue__serializer_deserialize_prog
        (initSvDataJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (mkSvSerializerHeap descName typeSerName)) =
        some (.heapRef 1, endSt) ∧
      getSvField? endSt.jvmHeap 1 "sessionId" = some (.ext (.uuid sid)) ∧
      getSvField? endSt.jvmHeap 1 "valueId" = some (.ext (.uuid vid)) ∧
      getSvField? endSt.jvmHeap 1 "value" = some val ∧
      endSt.heap.decoderEvents =
        ("end:" ++ descName) :: ("begin:" ++ descName) :: hp.decoderEvents := by
  jvm_prove

theorem sessionValueSerializer_deserialize_loop_equiv
    (sid vid : Uuid) (val : SvDataVal) (decId : Nat) (descName typeSerName : String) (hp : SvDataHeap) :
    let hp0 : SvDataHeap :=
      { hp with
        decodeSeq := false
        decodeIndices := [2, 0, 1, 0xFFFFFFFF]
        decodeSerializable := fun idx _ =>
          match idx with
          | 0 => .ext (.uuid sid)
          | 1 => .ext (.uuid vid)
          | _ => val }
    ∃ endSt,
      Jvm.runJvmRes svDataHooks 160 SessionValue__serializer_deserialize_prog
        (initSvDataJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (mkSvSerializerHeap descName typeSerName)) =
        some (.heapRef 1, endSt) ∧
      getSvField? endSt.jvmHeap 1 "sessionId" = some (.ext (.uuid sid)) ∧
      getSvField? endSt.jvmHeap 1 "valueId" = some (.ext (.uuid vid)) ∧
      getSvField? endSt.jvmHeap 1 "value" = some val ∧
      endSt.heap.decoderEvents =
        ("end:" ++ descName) :: ("begin:" ++ descName) :: hp.decoderEvents := by
  jvm_prove

theorem sessionValueSerializer_deserialize_unknownField_throws
    (decId : Nat) (descName typeSerName : String) (badIdx : UInt32) (tail : List UInt32) (hp : SvDataHeap)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) (h1 : badIdx ≠ 1) (h2 : badIdx ≠ 2) :
    let hp0 : SvDataHeap :=
      { hp with decodeSeq := false, decodeIndices := badIdx :: tail }
    ∃ endSt,
      Jvm.runJvmResWithHandlers svDataBaseHooks [] (fun _ _ => none) 60
        SessionValue__serializer_deserialize_prog
        (initSvDataJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (mkSvSerializerHeap descName typeSerName)) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)]) := by
  intro hp0
  let jh0 := mkSvSerializerHeap descName typeSerName
  let locs70 :=
    setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      (initSvDataJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0 jh0).locals
      2 (.ext (.serialDescriptor descName)))
      3 (.i32 1)) 5 (.i32 0)) 6 .null) 7 .null) 8 .null)
      9 (.ext (.compositeDecoder decId))) 4 (.i32 badIdx)
  let hp70 : SvDataHeap :=
    { hp0 with decodeIndices := tail, decoderEvents := ("begin:" ++ descName) :: hp.decoderEvents }
  refine Jvm.runJvmResWithHandlers_exists_of_proj svDataBaseHooks [] (fun _ _ => none) 60
    SessionValue__serializer_deserialize_prog _ (.thrown (.heapRef 1))
    (fun st => st.jvmHeap.get? 1)
    (some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)])) rfl ?_
  have h0to70 : ∀ k,
      Jvm.runJvmResWithHandlersFast svDataBaseHooks [] (fun _ _ => none) (k + 30)
        SessionValue__serializer_deserialize_prog 0 SessionValue__serializer_deserialize_prog
        (initSvDataJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0 jh0) =
      Jvm.runJvmResWithHandlersFast svDataBaseHooks [] (fun _ _ => none) k
        SessionValue__serializer_deserialize_prog 70 (SessionValue__serializer_deserialize_prog.drop 70)
        ⟨70, [.i32 badIdx], locs70, jh0, hp70⟩ := fun _ => by jvm_rfl
  rw [h0to70 30]
  have hdrop70 : SessionValue__serializer_deserialize_prog.drop 70 =
      .tableswitch (-1) [71, 74, 88, 102] 116 :: SessionValue__serializer_deserialize_prog.drop 71 := rfl
  rw [hdrop70, runWithHandlersFast_tableswitch (tableswitchTarget_svDeserializer_unknown badIdx hneg h0 h1 h2)]
  jvm_rfl

theorem sessionValueSerializer_deserialize_1_equiv
    (sid vid : Uuid) (val : SvDataVal) (decId : Nat) (descName typeSerName : String) (hp : SvDataHeap) :
    let hp0 : SvDataHeap :=
      { hp with
        decodeSeq := true
        decodeSerializable := fun idx _ =>
          match idx with
          | 0 => .ext (.uuid sid)
          | 1 => .ext (.uuid vid)
          | _ => val }
    ∃ endSt,
      Jvm.runJvmRes svDataHooks2 20 SessionValue__serializer_deserialize_1_prog
        (initSvDataJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp0
          (mkSvSerializerHeap descName typeSerName)) =
        some (.heapRef 1, endSt) ∧
      getSvField? endSt.jvmHeap 1 "sessionId" = some (.ext (.uuid sid)) ∧
      getSvField? endSt.jvmHeap 1 "valueId" = some (.ext (.uuid vid)) ∧
      getSvField? endSt.jvmHeap 1 "value" = some val := by
  jvm_prove

theorem sessionValueSerializer_clinit_equiv (hp : SvDataHeap) (jh : Jvm.JvmHeap SvDataExt) :
    ∃ endSt,
      Jvm.runJvmRes svDataBaseHooks 10 SessionValue__serializer_clinit_prog
        (initSvDataJvmState [] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/sessionvalue/SessionValue$$serializer" "$stable" =
        some (.i32 8) := by
  jvm_prove

/-! ### 4. Composed `SessionValue` Serialization Round-Trip -/

/-- Composed end-to-end round-trip theorem: constructs `SessionValue$$serializer` via
`SessionValue$Companion.serializer(typeSerial0)`, serializes an arbitrary `SessionValue(sid, vid, val)`
into `CompositeEncoder`, and deserializes the encoded fields back into a new `SessionValue` instance
whose `sessionId`, `valueId`, and `value` match the original. -/
theorem sessionValueSerializer_roundtrip_equiv
    (sid vid : Uuid) (val : SvDataVal) (encId decId : Nat) (typeSerName : String) (hp : SvDataHeap) :
    let initJh : Jvm.JvmHeap SvDataExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/sessionvalue/SessionValue$Companion" [],
          .instance "com/alexvanyo/composelife/sessionvalue/SessionValue"
            [("value", val), ("valueId", .ext (.uuid vid)), ("sessionId", .ext (.uuid sid))]
        ] }
    ∃ serSt serAddr encSt decSt newAddr,
      Jvm.runJvmRes svDataHooks2 30 SessionValue_Companion_serializer_prog
        (initSvDataJvmState [(0, .heapRef 0), (1, .ext (.kSerializer typeSerName))] hp initJh) =
        some (.heapRef serAddr, serSt) ∧
      Jvm.runJvmRes svDataHooks 35 SessionValue__serializer_serialize_prog
        (initSvDataJvmState [(0, .heapRef serAddr), (1, .ext (.encoder encId)), (2, .heapRef 1)]
          serSt.heap serSt.jvmHeap) =
        some (.unit, encSt) ∧
      encSt.heap.encodedElems =
        .endStructure encId "com.alexvanyo.composelife.sessionvalue.SessionValue" ::
        .serializable encId "com.alexvanyo.composelife.sessionvalue.SessionValue" 2 typeSerName val ::
        .serializable encId "com.alexvanyo.composelife.sessionvalue.SessionValue" 1
          "kotlinx/serialization/internal/UuidSerializer" (.ext (.uuid vid)) ::
        .serializable encId "com.alexvanyo.composelife.sessionvalue.SessionValue" 0
          "kotlinx/serialization/internal/UuidSerializer" (.ext (.uuid sid)) ::
        .beginStructure encId "com.alexvanyo.composelife.sessionvalue.SessionValue" ::
        hp.encodedElems ∧
      Jvm.runJvmRes svDataHooks 90 SessionValue__serializer_deserialize_prog
        (initSvDataJvmState [(0, .heapRef serAddr), (1, .ext (.decoder decId))]
          { encSt.heap with
            decodeSeq := true
            decodeSerializable := fun idx _ =>
              match idx with
              | 0 => .ext (.uuid sid)
              | 1 => .ext (.uuid vid)
              | _ => val }
          encSt.jvmHeap) =
        some (.heapRef newAddr, decSt) ∧
      getSvField? decSt.jvmHeap newAddr "sessionId" = some (.ext (.uuid sid)) ∧
      getSvField? decSt.jvmHeap newAddr "valueId" = some (.ext (.uuid vid)) ∧
      getSvField? decSt.jvmHeap newAddr "value" = some val := by
  intro initJh
  let serJh : Jvm.JvmHeap SvDataExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/sessionvalue/SessionValue$Companion" [],
        .instance "com/alexvanyo/composelife/sessionvalue/SessionValue"
          [("value", val), ("valueId", .ext (.uuid vid)), ("sessionId", .ext (.uuid sid))],
        .instance "com/alexvanyo/composelife/sessionvalue/SessionValue$$serializer"
          [("typeSerial0", .ext (.kSerializer typeSerName)), ("descriptor", .heapRef 3)],
        .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:value", .bool false), ("elem:valueId", .bool false), ("elem:sessionId", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.sessionvalue.SessionValue"),
           ("generatedSerializer", .heapRef 2), ("elementsCount", .i32 3)]
      ] }
  let encElems : List SvEncodedElem :=
    .endStructure encId "com.alexvanyo.composelife.sessionvalue.SessionValue" ::
    .serializable encId "com.alexvanyo.composelife.sessionvalue.SessionValue" 2 typeSerName val ::
    .serializable encId "com.alexvanyo.composelife.sessionvalue.SessionValue" 1
      "kotlinx/serialization/internal/UuidSerializer" (.ext (.uuid vid)) ::
    .serializable encId "com.alexvanyo.composelife.sessionvalue.SessionValue" 0
      "kotlinx/serialization/internal/UuidSerializer" (.ext (.uuid sid)) ::
    .beginStructure encId "com.alexvanyo.composelife.sessionvalue.SessionValue" ::
    hp.encodedElems
  have h1 : ∃ serSt,
      Jvm.runJvmRes svDataHooks2 30 SessionValue_Companion_serializer_prog
        (initSvDataJvmState [(0, .heapRef 0), (1, .ext (.kSerializer typeSerName))] hp initJh) =
        some (.heapRef 2, serSt) ∧
      serSt.jvmHeap = serJh ∧ serSt.heap = hp := by jvm_prove
  obtain ⟨serSt, hSerRun, hSerJh, hSerHp⟩ := h1
  have h2 : ∃ encSt,
      Jvm.runJvmRes svDataHooks 35 SessionValue__serializer_serialize_prog
        (initSvDataJvmState [(0, .heapRef 2), (1, .ext (.encoder encId)), (2, .heapRef 1)] hp serJh) =
        some (.unit, encSt) ∧
      encSt.jvmHeap = serJh ∧ encSt.heap = { hp with encodedElems := encElems } := by jvm_prove
  obtain ⟨encSt, hEncRun, hEncJh, hEncHp⟩ := h2
  have h3 : ∃ decSt,
      Jvm.runJvmRes svDataHooks 90 SessionValue__serializer_deserialize_prog
        (initSvDataJvmState [(0, .heapRef 2), (1, .ext (.decoder decId))]
          { hp with
            encodedElems := encElems
            decodeSeq := true
            decodeSerializable := fun idx _ =>
              match idx with
              | 0 => .ext (.uuid sid)
              | 1 => .ext (.uuid vid)
              | _ => val }
          serJh) =
        some (.heapRef 4, decSt) ∧
      getSvField? decSt.jvmHeap 4 "sessionId" = some (.ext (.uuid sid)) ∧
      getSvField? decSt.jvmHeap 4 "valueId" = some (.ext (.uuid vid)) ∧
      getSvField? decSt.jvmHeap 4 "value" = some val := by jvm_prove
  obtain ⟨decSt, hDecRun, hDecSid, hDecVid, hDecVal⟩ := h3
  refine ⟨serSt, 2, encSt, decSt, 4, hSerRun, ?_, ?_, ?_, hDecSid, hDecVid, hDecVal⟩
  · rw [hSerJh, hSerHp]; exact hEncRun
  · rw [hEncHp]
  · rw [hEncJh, hEncHp]; exact hDecRun

end SessionValue.KotlinJvmVerification

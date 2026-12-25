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

/-! ### Local Domain Model & Hooks for `SessionValueState`, `Surrogate`, `Surrogate$Companion`, and `Surrogate$$serializer` -/

/-- Descriptor metadata tracked for `kotlinx/serialization/internal/PluginGeneratedSerialDescriptor` heap objects. -/
structure SerialDescMeta where
  serialName : String
  elementsCount : UInt32
  elements : List (String × Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Structured `kotlinx/serialization/KSerializer` representation. -/
inductive KSerVal where
  | typeParam (id : Nat)
  | uuidSer
  | sessionValueSer (inner : KSerVal)
  | nullableSer (inner : KSerVal)
  deriving DecidableEq, Repr, Inhabited

/-- Record of a single field encoded through `CompositeEncoder`. -/
structure EncodedElem where
  descAddr : Nat
  index : UInt32
  strategy : KSerVal
  value : Option (Uuid ⊕ SessionValue Nat)
  isNullable : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Extension values for `SessionValueState` and `SessionValueHolderImpl$Surrogate` bytecode verification. -/
inductive SurrExt where
  | uuid (u : Uuid)
  | sv (v : SessionValue Nat)
  | info (i : LocalSessionInfo)
  | kSer (s : KSerVal)
  | companion (cls : String)
  | encoder (id : Nat)
  | compositeEncoder (id : Nat)
  | decoder (id : Nat)
  | compositeDecoder (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Heap and symbolic oracles for `SessionValueState` and `Surrogate` proofs. -/
structure SurrHeap where
  hashUuid : Uuid → UInt32 := fun _ => 0
  hashSv : SessionValue Nat → UInt32 := fun _ => 0
  fmtUuid : Uuid → String := fun _ => "Uuid"
  fmtSv : SessionValue Nat → String := fun _ => "SessionValue"
  eqSv : SessionValue Nat → SessionValue Nat → Bool := fun a b => decide (a = b)
  descriptors : List (Nat × SerialDescMeta) := []
  encBegunDesc : Option Nat := none
  encEndedDesc : Option Nat := none
  encodedElems : List EncodedElem := []
  decodeSeq : Bool := true
  decIndices : List UInt32 := []
  decField0 : Uuid := ⟨0, 0⟩
  decField1 : SessionValue Nat := ⟨⟨0, 0⟩, ⟨0, 0⟩, 0⟩
  decField2 : Uuid := ⟨0, 0⟩
  decField3 : Option (SessionValue Nat) := none
  decBegunDesc : Option Nat := none
  decEndedDesc : Option Nat := none

abbrev SVal := Jvm.JvmVal SurrExt
abbrev SState := Jvm.JvmState SurrExt SurrHeap

def initSurrJvmState (slots : List (Nat × SVal))
    (hp : SurrHeap := {}) (jh : Jvm.JvmHeap SurrExt := {}) : SState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def optSvToSurrVal : Option (SessionValue Nat) → SVal
  | none => .null
  | some s => .ext (.sv s)

def optFmtSv (fmtSv : SessionValue Nat → String) : Option (SessionValue Nat) → String
  | none => "null"
  | some s => fmtSv s

def optHashSv (hashSv : SessionValue Nat → UInt32) : Option (SessionValue Nat) → UInt32
  | none => 0
  | some s => hashSv s

def optEqSv (eqSv : SessionValue Nat → SessionValue Nat → Bool) :
    Option (SessionValue Nat) → Option (SessionValue Nat) → Bool
  | none, none => true
  | some a, some b => eqSv a b
  | _, _ => false

def surrField? (jh : Jvm.JvmHeap SurrExt) (addr : Nat) (field : String) : Option SVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

def lookupDescMeta (hp : SurrHeap) (addr : Nat) : Option SerialDescMeta :=
  hp.descriptors.lookup addr

private def updateDescMeta (hp : SurrHeap) (addr : Nat) (m : SerialDescMeta) : SurrHeap :=
  { hp with descriptors := (addr, m) :: hp.descriptors.filter (fun p => p.1 != addr) }

private def extractStateFromHeap (jh : Jvm.JvmHeap SurrExt) (addr : Nat) : Option (State Nat) :=
  match jh.get? addr with
  | some (.instance "com/alexvanyo/composelife/sessionvalue/SessionValueState" fields) =>
    match fields.lookup "upstreamSessionIdBeforeLocalSession",
          fields.lookup "upstreamSessionValue",
          fields.lookup "localSessionId",
          fields.lookup "localSessionValue" with
    | some (.ext (.uuid ub)), some (.ext (.sv uv)), some (.ext (.uuid lid)), some lvVal =>
      match lvVal with
      | .null => some ⟨ub, uv, lid, none⟩
      | .ext (.sv lv) => some ⟨ub, uv, lid, some lv⟩
      | _ => none
    | _, _, _, _ => none
  | _ => none

private def beqSurrExt : SurrExt → SurrExt → Bool
  | .uuid a, .uuid b => decide (a = b)
  | .info a, .info b => decide (a = b)
  | _, _ => false

private def surrIsSubtypeOf (a b : String) : Bool :=
  a == b ||
  match a, b with
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$$serializer",
      "kotlinx/serialization/internal/GeneratedSerializer" => true
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$$serializer",
      "kotlinx/serialization/KSerializer" => true
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$$serializer",
      "kotlinx/serialization/SerializationStrategy" => true
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$$serializer",
      "kotlinx/serialization/DeserializationStrategy" => true
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor",
      "kotlinx/serialization/descriptors/SerialDescriptor" => true
  | "kotlinx/serialization/UnknownFieldException",
      "kotlinx/serialization/SerializationException" => true
  | "kotlinx/serialization/UnknownFieldException",
      "java/lang/IllegalArgumentException" => true
  | "kotlinx/serialization/UnknownFieldException",
      "java/lang/RuntimeException" => true
  | "kotlinx/serialization/UnknownFieldException",
      "java/lang/Exception" => true
  | "kotlinx/serialization/UnknownFieldException",
      "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf a b

private def surrBaseHooks : Jvm.JvmHooks SurrExt SurrHeap where
  beqExt := beqSurrExt
  isSubtypeOf := surrIsSubtypeOf
  checkInstanceOf cls v :=
    match cls, v with
    | "kotlinx/serialization/KSerializer", .ext (.kSer _) => true
    | "kotlinx/serialization/SerializationStrategy", .ext (.kSer _) => true
    | "kotlinx/serialization/DeserializationStrategy", .ext (.kSer _) => true
    | "kotlin/uuid/Uuid", .ext (.uuid _) => true
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", .ext (.sv _) => true
    | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo", .ext (.info _) => true
    | "kotlinx/serialization/encoding/Encoder", .ext (.encoder _) => true
    | "kotlinx/serialization/encoding/CompositeEncoder", .ext (.compositeEncoder _) => true
    | "kotlinx/serialization/encoding/Decoder", .ext (.decoder _) => true
    | "kotlinx/serialization/encoding/CompositeDecoder", .ext (.compositeDecoder _) => true
    | "java/lang/Object", .ext _ => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "kotlinx/serialization/KSerializer", .ext (.kSer _) => some v
    | "kotlinx/serialization/SerializationStrategy", .ext (.kSer _) => some v
    | "kotlinx/serialization/DeserializationStrategy", .ext (.kSer _) => some v
    | "kotlin/uuid/Uuid", .ext (.uuid _) => some v
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", .ext (.sv _) => some v
    | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo", .ext (.info _) => some v
    | "java/lang/Object", .ext _ => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlinx/serialization/internal/UuidSerializer", "INSTANCE" =>
      some (.ext (.kSer .uuidSer))
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "Companion" =>
      some (.ext (.companion "com/alexvanyo/composelife/sessionvalue/SessionValue"))
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  formatConcatArgExt _jh hp v :=
    match v with
    | .ext (.uuid u) => some (hp.fmtUuid u)
    | .ext (.sv sv) => some (hp.fmtSv sv)
    | _ => none
  stepInvokeSpecial st cls method desc :=
    let isHeapInst (addr : Nat) (expected : String) : Bool :=
      match st.jvmHeap.get? addr with
      | some (.instance c _) => c == expected
      | _ => false
    let isHeapSubtype (addr : Nat) (expected : String) : Bool :=
      match st.jvmHeap.get? addr with
      | some (.instance c _) => surrIsSubtypeOf c expected
      | _ => false
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
      if isHeapSubtype addr "java/lang/Object" then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor", "<init>",
        "(Ljava/lang/String;Lkotlinx/serialization/internal/GeneratedSerializer;I)V",
        cntVal :: genSer :: .str name :: .heapRef addr :: rest =>
      match cntVal.asI32? with
      | some cnt =>
        let genOk : Bool :=
          match genSer with
          | .null => true
          | .heapRef gAddr => isHeapSubtype gAddr "kotlinx/serialization/internal/GeneratedSerializer"
          | _ => false
        if isHeapInst addr "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" && genOk then
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := updateDescMeta st.heap addr ⟨name, cnt, []⟩
          })
        else .inr none
      | none => .inr none
    | "kotlinx/serialization/UnknownFieldException", "<init>", "(I)V",
        idxVal :: .heapRef addr :: rest =>
      match idxVal.asI32? with
      | some _ =>
        if isHeapInst addr "kotlinx/serialization/UnknownFieldException" then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
        b :: a :: rest =>
      match a, b with
      | .ext (.sv x), .ext (.sv y) =>
        .inl (some { st with pc := st.pc + 1, stack := .bool (st.heap.eqSv x y) :: rest })
      | .null, .ext (.sv _) | .ext (.sv _), .null =>
        .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/sessionvalue/SessionValueStateLeanKt",
        "f_SessionValue_State_sessionValue___redArg",
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;",
        .heapRef addr :: rest =>
      match extractStateFromHeap st.jvmHeap addr with
      | some s => .inl (some { st with pc := st.pc + 1, stack := .ext (.sv s.sessionValue) :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/sessionvalue/SessionValueStateLeanKt",
        "f_SessionValue_State_info___redArg",
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;)Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;",
        .heapRef addr :: rest =>
      match extractStateFromHeap st.jvmHeap addr with
      | some s => .inl (some { st with pc := st.pc + 1, stack := .ext (.info s.info) :: rest })
      | none => .inr none
    | "kotlinx/serialization/builtins/BuiltinSerializersKt", "getNullable",
        "(Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;",
        .ext (.kSer s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kSer (.nullableSer s)) :: rest })
    | "kotlinx/serialization/internal/PluginExceptionsKt", "throwMissingFieldException",
        "(IILkotlinx/serialization/descriptors/SerialDescriptor;)V",
        _ :: _ :: _ :: _ =>
      .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/uuid/Uuid", "hashCode", "()I", .ext (.uuid u) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.hashUuid u) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "hashCode", "()I",
        .ext (.sv sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.hashSv sv) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue$Companion", "serializer",
        "(Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;",
        .ext (.kSer s) :: .ext (.companion "com/alexvanyo/composelife/sessionvalue/SessionValue") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kSer (.sessionValueSer s)) :: rest })
    | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor", "addElement",
        "(Ljava/lang/String;Z)V", isOptVal :: .str elemName :: .heapRef addr :: rest =>
      match isOptVal.asI32?, lookupDescMeta st.heap addr with
      | some b, some m =>
        let m' : SerialDescMeta := { m with elements := m.elements ++ [(elemName, b != 0)] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := updateDescMeta st.heap addr m' })
      | _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlinx/serialization/encoding/Encoder", "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeEncoder;",
        .heapRef descAddr :: .ext (.encoder eid) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext (.compositeEncoder eid) :: rest
        heap := { st.heap with encBegunDesc := some descAddr }
      })
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/SerializationStrategy;Ljava/lang/Object;)V",
        val :: .ext (.kSer strat) :: idxVal :: .heapRef descAddr :: .ext (.compositeEncoder _) :: rest =>
      match idxVal.asI32? with
      | some idx =>
        let payload? : Option (Option (Uuid ⊕ SessionValue Nat)) :=
          match val with
          | .ext (.uuid u) => some (some (.inl u))
          | .ext (.sv s) => some (some (.inr s))
          | _ => none
        match payload? with
        | some payload =>
          let elem : EncodedElem := ⟨descAddr, idx, strat, payload, false⟩
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with encodedElems := st.heap.encodedElems ++ [elem] }
          })
        | none => .inr none
      | none => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeNullableSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/SerializationStrategy;Ljava/lang/Object;)V",
        val :: .ext (.kSer strat) :: idxVal :: .heapRef descAddr :: .ext (.compositeEncoder _) :: rest =>
      match idxVal.asI32? with
      | some idx =>
        let payload? : Option (Option (Uuid ⊕ SessionValue Nat)) :=
          match val with
          | .null => some none
          | .ext (.uuid u) => some (some (.inl u))
          | .ext (.sv s) => some (some (.inr s))
          | _ => none
        match payload? with
        | some payload =>
          let elem : EncodedElem := ⟨descAddr, idx, strat, payload, true⟩
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with encodedElems := st.heap.encodedElems ++ [elem] }
          })
        | none => .inr none
      | none => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "endStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        .heapRef descAddr :: .ext (.compositeEncoder _) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with encEndedDesc := some descAddr }
      })
    | "kotlinx/serialization/encoding/Decoder", "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeDecoder;",
        .heapRef descAddr :: .ext (.decoder did) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext (.compositeDecoder did) :: rest
        heap := { st.heap with decBegunDesc := some descAddr }
      })
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeSequentially", "()Z",
        .ext (.compositeDecoder _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.decodeSeq :: rest })
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeElementIndex",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)I",
        .heapRef _ :: .ext (.compositeDecoder _) :: rest =>
      match st.heap.decIndices with
      | idx :: rem =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .i32 idx :: rest
          heap := { st.heap with decIndices := rem }
        })
      | [] => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/DeserializationStrategy;Ljava/lang/Object;)Ljava/lang/Object;",
        _prev :: .ext (.kSer _) :: idxVal :: .heapRef _ :: .ext (.compositeDecoder _) :: rest =>
      match idxVal.asI32? with
      | some 0 => .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid st.heap.decField0) :: rest })
      | some 1 => .inl (some { st with pc := st.pc + 1, stack := .ext (.sv st.heap.decField1) :: rest })
      | some 2 => .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid st.heap.decField2) :: rest })
      | _ => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeNullableSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/DeserializationStrategy;Ljava/lang/Object;)Ljava/lang/Object;",
        _prev :: .ext (.kSer _) :: idxVal :: .heapRef _ :: .ext (.compositeDecoder _) :: rest =>
      match idxVal.asI32? with
      | some 3 =>
        .inl (some { st with pc := st.pc + 1, stack := optSvToSurrVal st.heap.decField3 :: rest })
      | _ => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "endStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        .heapRef descAddr :: .ext (.compositeDecoder _) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with decEndedDesc := some descAddr }
      })
    | _, _, _, _ => .inr none

private def surrResolveProg : String → Option (List JvmInstr)
  | "com/alexvanyo/composelife/sessionvalue/SessionValueState.<init>:(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V" =>
    some SessionValueState_init_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueState.copy:(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;" =>
    some SessionValueState_copy_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate.<init>:(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V" =>
    some SessionValueHolderImpl_Surrogate_init_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate.<init>:(ILkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V" =>
    some SessionValueHolderImpl_Surrogate_init_1_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate.copy:(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;" =>
    some SessionValueHolderImpl_Surrogate_copy_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate.write$Self$ComposeLife_session_value:(Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;Lkotlinx/serialization/KSerializer;)V" =>
    some SessionValueHolderImpl_Surrogate_write_Self_ComposeLife_session_value_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$Companion.<init>:()V" =>
    some SessionValueHolderImpl_Surrogate_Companion_init_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$Companion.<init>:(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
    some SessionValueHolderImpl_Surrogate_Companion_init_1_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$$serializer.<init>:()V" =>
    some SessionValueHolderImpl_Surrogate__serializer_init_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$$serializer.<init>:(Lkotlinx/serialization/KSerializer;)V" =>
    some SessionValueHolderImpl_Surrogate__serializer_init_1_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$$serializer.serialize:(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;)V" =>
    some SessionValueHolderImpl_Surrogate__serializer_serialize_prog
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$$serializer.deserialize:(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;" =>
    some SessionValueHolderImpl_Surrogate__serializer_deserialize_prog
  | _ => none

private def runSurrSub (subHooks : Jvm.JvmHooks SurrExt SurrHeap) (subFuel : Nat)
    (key : String) (args : List (Nat × SVal)) (st : SState) (rest : List SVal) (pushRet : Bool) :
    Option SState ⊕ Option SVal :=
  match surrResolveProg key with
  | some prog =>
    match Jvm.runJvmRes subHooks subFuel prog (initSurrJvmState args st.heap st.jvmHeap) with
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

private def mkSurrHooksDepth (depth subFuel : Nat) : Jvm.JvmHooks SurrExt SurrHeap :=
  match depth with
  | 0 => surrBaseHooks
  | d + 1 =>
    { surrBaseHooks with
      stepInvokeSpecial := fun st cls method desc =>
        let call? : Option (String × List (Nat × SVal) × List SVal × Bool) :=
          match cls, method, desc, st.stack with
          | "com/alexvanyo/composelife/sessionvalue/SessionValueState", "<init>",
              "(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
              locVal :: locId :: upVal :: upBefore :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc,
              [(0, recv), (1, upBefore), (2, upVal), (3, locId), (4, locVal)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate", "<init>",
              "(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
              locVal :: locId :: upVal :: upBefore :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc,
              [(0, recv), (1, upBefore), (2, upVal), (3, locId), (4, locVal)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate", "<init>",
              "(ILkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V",
              marker :: locVal :: locId :: upVal :: upBefore :: seen :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc,
              [(0, recv), (1, seen), (2, upBefore), (3, upVal), (4, locId), (5, locVal), (6, marker)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$Companion", "<init>",
              "()V", recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$Companion", "<init>",
              "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, marker)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$$serializer", "<init>",
              "()V", recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$$serializer", "<init>",
              "(Lkotlinx/serialization/KSerializer;)V", ts0 :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, ts0)], rest, false)
          | _, _, _, _ => none
        match call? with
        | some (key, args, rest, pushRet) =>
          runSurrSub (mkSurrHooksDepth d subFuel) subFuel key args st rest pushRet
        | none => surrBaseHooks.stepInvokeSpecial st cls method desc
      stepInvokeStatic := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate",
            "write$Self$ComposeLife_session_value",
            "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;Lkotlinx/serialization/KSerializer;)V",
            ts0 :: sDesc :: out :: selfObj :: rest =>
          runSurrSub (mkSurrHooksDepth d subFuel) subFuel (cls ++ "." ++ method ++ ":" ++ desc)
            [(0, selfObj), (1, out), (2, sDesc), (3, ts0)] st rest false
        | _, _, _, _ => surrBaseHooks.stepInvokeStatic st cls method desc
      stepInvokeVirtual := fun st cls method desc =>
        let call? : Option (String × List (Nat × SVal) × List SVal × Bool) :=
          match cls, method, desc, st.stack with
          | "com/alexvanyo/composelife/sessionvalue/SessionValueState", "copy",
              "(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;",
              locVal :: locId :: upVal :: upBefore :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc,
              [(0, recv), (1, upBefore), (2, upVal), (3, locId), (4, locVal)], rest, true)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate", "copy",
              "(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;",
              locVal :: locId :: upVal :: upBefore :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc,
              [(0, recv), (1, upBefore), (2, upVal), (3, locId), (4, locVal)], rest, true)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$$serializer", "serialize",
              "(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;)V",
              valObj :: enc :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, enc), (2, valObj)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$$serializer", "deserialize",
              "(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;",
              dec :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, dec)], rest, true)
          | _, _, _, _ => none
        match call? with
        | some (key, args, rest, pushRet) =>
          runSurrSub (mkSurrHooksDepth d subFuel) subFuel key args st rest pushRet
        | none => surrBaseHooks.stepInvokeVirtual st cls method desc }

def surrHooks : Jvm.JvmHooks SurrExt SurrHeap := mkSurrHooksDepth 1 80
def surrHooks2 : Jvm.JvmHooks SurrExt SurrHeap := mkSurrHooksDepth 2 250

/-! ### Reusable Heap Constructors & Stepping Lemmas -/

def mkStateObj (ub : Uuid) (uv : SessionValue Nat) (lid : Uuid) (lv : Option (SessionValue Nat)) :
    Jvm.HeapObj SurrExt :=
  .instance "com/alexvanyo/composelife/sessionvalue/SessionValueState"
    [("upstreamSessionIdBeforeLocalSession", .ext (.uuid ub)),
     ("upstreamSessionValue", .ext (.sv uv)),
     ("localSessionId", .ext (.uuid lid)),
     ("localSessionValue", optSvToSurrVal lv)]

def mkSurrogateObj (ub : Uuid) (uv : SessionValue Nat) (lid : Uuid) (lv : Option (SessionValue Nat)) :
    Jvm.HeapObj SurrExt :=
  .instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate"
    [("upstreamSessionIdBeforeLocalSession", .ext (.uuid ub)),
     ("upstreamSessionValue", .ext (.sv uv)),
     ("localSessionId", .ext (.uuid lid)),
     ("localSessionValue", optSvToSurrVal lv)]

def mkSerializerObj (descAddr serId : Nat) : Jvm.HeapObj SurrExt :=
  .instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$$serializer"
    [("descriptor", .heapRef descAddr),
     ("typeSerial0", .ext (.kSer (.typeParam serId)))]

def mkPluginDescObj : Jvm.HeapObj SurrExt :=
  .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" []

private theorem runJvmRes_step_areEqual_uuid (fuel : Nat) (prog : List JvmInstr) (st : SState)
    (a b : Uuid) (rest : List SVal)
    (hinstr : prog[st.pc]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z"))
    (hstack : st.stack = .ext (.uuid b) :: .ext (.uuid a) :: rest) :
    Jvm.runJvmRes surrBaseHooks (fuel + 1) prog st =
    Jvm.runJvmRes surrBaseHooks fuel prog
      { st with pc := st.pc + 1, stack := .bool (decide (a = b)) :: rest } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack
  subst hstack
  have h1 : (Jvm.JvmVal.ext (.uuid a) : SVal).equalsModeled jh (fun e => surrBaseHooks.beqExt e e) = true :=
    decide_eq_true rfl
  have h2 : (Jvm.JvmVal.ext (.uuid b) : SVal).equalsModeled jh (fun e => surrBaseHooks.beqExt e e) = true :=
    decide_eq_true rfl
  have hStep := Jvm.stepInstr_areEqual surrBaseHooks (pc := pc) (a := .ext (.uuid a)) (b := .ext (.uuid b))
    (stkRest := rest) (locs := locs) (jh := jh) (hp := hp) h1 h2
  rw [Jvm.runJvmRes, hinstr]
  dsimp only
  rw [hStep]
  rfl

private theorem runJvmRes_step_areEqual_sv (fuel : Nat) (prog : List JvmInstr) (st : SState)
    (a b : SessionValue Nat) (rest : List SVal)
    (hinstr : prog[st.pc]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z"))
    (hstack : st.stack = .ext (.sv b) :: .ext (.sv a) :: rest) :
    Jvm.runJvmRes surrBaseHooks (fuel + 1) prog st =
    Jvm.runJvmRes surrBaseHooks fuel prog
      { st with pc := st.pc + 1, stack := .bool (st.heap.eqSv a b) :: rest } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack
  subst hstack
  rw [Jvm.runJvmRes, hinstr]
  rfl

private theorem runJvmRes_step_ifeq (hooks : Jvm.JvmHooks SurrExt SurrHeap) (fuel : Nat)
    (prog : List JvmInstr) (st : SState) (target : Nat) (x : UInt32) (rest : List SVal)
    (hinstr : prog[st.pc]? = some (.ifeq target))
    (hstack : st.stack = .i32 x :: rest)
    (hisz : hooks.isZero? (.i32 x) = some (x == 0) := by rfl) :
    Jvm.runJvmRes hooks (fuel + 1) prog st =
    Jvm.runJvmRes hooks fuel prog
      { st with pc := if (x == 0) then target else st.pc + 1, stack := rest } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack
  subst hstack
  rw [Jvm.runJvmRes, hinstr]
  dsimp only [Jvm.stepInstr]
  rw [hisz]
  cases (x == 0) <;> rfl

private theorem runJvmRes_step_if_icmpeq (hooks : Jvm.JvmHooks SurrExt SurrHeap) (fuel : Nat)
    (prog : List JvmInstr) (st : SState) (target : Nat) (a b : UInt32) (rest : List SVal)
    (hinstr : prog[st.pc]? = some (.if_icmpeq target))
    (hstack : st.stack = .i32 b :: .i32 a :: rest) :
    Jvm.runJvmRes hooks (fuel + 1) prog st =
    Jvm.runJvmRes hooks fuel prog
      { st with pc := if (a == b) then target else st.pc + 1, stack := rest } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack
  subst hstack
  rw [Jvm.runJvmRes, hinstr]
  dsimp only [Jvm.stepInstr, Jvm.JvmVal.asI32?]
  cases (a == b) <;> rfl

private theorem state_eq_of_locals (s1 s2 : SState)
    (hpc : s1.pc = s2.pc) (hstk : s1.stack = s2.stack)
    (hloc : ∀ i, s1.locals i = s2.locals i)
    (hjh : s1.jvmHeap = s2.jvmHeap) (hhp : s1.heap = s2.heap) : s1 = s2 := by
  cases s1; cases s2
  simp only at hpc hstk hjh hhp
  subst hpc; subst hstk; subst hjh; subst hhp
  congr 1; funext i; exact hloc i

private def foldStr (s tail : String) : String :=
  s.toList.foldr (fun c acc => String.singleton c ++ acc) tail

private theorem foldStr_eq (s tail : String) : foldStr s tail = s ++ tail := by
  have h : ∀ (cs : List Char),
      cs.foldr (fun c acc => String.singleton c ++ acc) tail = String.ofList cs ++ tail := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.foldr, ih, ← String.append_assoc]
      congr 1
      apply String.ext
      simp [String.toList_append]
  simpa [foldStr, String.ofList_toList] using h s.toList

/-! ### 1. `SessionValueState` (17 methods) -/

theorem sessionValueState_init_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValueState" []] }
    ∃ endSt,
      Jvm.runJvmRes surrBaseHooks 30 SessionValueState_init_prog
        (initSurrJvmState
          [(0, .heapRef 0), (1, .ext (.uuid ub)), (2, .ext (.sv uv)),
           (3, .ext (.uuid lid)), (4, optSvToSurrVal lv)] hp jh) =
        some (.unit, endSt) ∧
      surrField? endSt.jvmHeap 0 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid ub)) ∧
      surrField? endSt.jvmHeap 0 "upstreamSessionValue" = some (.ext (.sv uv)) ∧
      surrField? endSt.jvmHeap 0 "localSessionId" = some (.ext (.uuid lid)) ∧
      surrField? endSt.jvmHeap 0 "localSessionValue" = some (optSvToSurrVal lv) := by
  cases lv <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem sessionValueState_init_null_upBefore_traps
    (lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValueState" []] }
    Jvm.runJvmRes surrBaseHooks 30 SessionValueState_init_prog
      (initSurrJvmState
        [(0, .heapRef 0), (1, .null), (2, .ext (.sv uv)),
         (3, .ext (.uuid lid)), (4, optSvToSurrVal lv)] hp jh) = none := by
  rfl

theorem sessionValueState_getUpstreamSessionIdBeforeLocalSession_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 10 SessionValueState_getUpstreamSessionIdBeforeLocalSession_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkStateObj ub uv lid lv] }) =
    some (.ext (.uuid ub)) := by
  rfl

theorem sessionValueState_getUpstreamSessionValue_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 10 SessionValueState_getUpstreamSessionValue_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkStateObj ub uv lid lv] }) =
    some (.ext (.sv uv)) := by
  rfl

theorem sessionValueState_getLocalSessionId_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 10 SessionValueState_getLocalSessionId_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkStateObj ub uv lid lv] }) =
    some (.ext (.uuid lid)) := by
  rfl

theorem sessionValueState_getLocalSessionValue_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 10 SessionValueState_getLocalSessionValue_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkStateObj ub uv lid lv] }) =
    some (optSvToSurrVal lv) := by
  rfl

theorem sessionValueState_getSessionValue_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 15 SessionValueState_getSessionValue_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkStateObj ub uv lid lv] }) =
    some (.ext (.sv (⟨ub, uv, lid, lv⟩ : State Nat).sessionValue)) := by
  cases lv <;> rfl

theorem sessionValueState_getInfo_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 15 SessionValueState_getInfo_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkStateObj ub uv lid lv] }) =
    some (.ext (.info (⟨ub, uv, lid, lv⟩ : State Nat).info)) := by
  cases lv <;> rfl

theorem sessionValueState_component1_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 10 SessionValueState_component1_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkStateObj ub uv lid lv] }) =
    some (.ext (.uuid ub)) := by
  rfl

theorem sessionValueState_component2_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 10 SessionValueState_component2_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkStateObj ub uv lid lv] }) =
    some (.ext (.sv uv)) := by
  rfl

theorem sessionValueState_component3_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 10 SessionValueState_component3_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkStateObj ub uv lid lv] }) =
    some (.ext (.uuid lid)) := by
  rfl

theorem sessionValueState_component4_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 10 SessionValueState_component4_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkStateObj ub uv lid lv] }) =
    some (optSvToSurrVal lv) := by
  rfl

theorem sessionValueState_copy_equiv
    (ub lid ub' lid' : Uuid) (uv uv' : SessionValue Nat) (lv lv' : Option (SessionValue Nat))
    (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkStateObj ub uv lid lv] }
    ∃ endSt,
      Jvm.runJvmRes surrHooks 25 SessionValueState_copy_prog
        (initSurrJvmState
          [(0, .heapRef 0), (1, .ext (.uuid ub')), (2, .ext (.sv uv')),
           (3, .ext (.uuid lid')), (4, optSvToSurrVal lv')] hp jh) =
        some (.heapRef 1, endSt) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid ub')) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionValue" = some (.ext (.sv uv')) ∧
      surrField? endSt.jvmHeap 1 "localSessionId" = some (.ext (.uuid lid')) ∧
      surrField? endSt.jvmHeap 1 "localSessionValue" = some (optSvToSurrVal lv') := by
  cases lv' <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

private theorem sessionValueState_copy_default_tail
    (ub lid rUb rLid : Uuid) (uv rUv : SessionValue Nat) (lv rLv : Option (SessionValue Nat))
    (mask : UInt32) (hp : SurrHeap) (fuel : Nat) (hfuel : 8 ≤ fuel) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkStateObj ub uv lid lv] }
    let st28 : SState :=
      { initSurrJvmState
          [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv rUv)),
           (3, .ext (.uuid rLid)), (4, optSvToSurrVal rLv), (5, .i32 mask)] hp jh with pc := 28 }
    ∃ endSt,
      Jvm.runJvmRes surrHooks2 fuel SessionValueState_copy_default_prog st28 =
        some (.heapRef 1, endSt) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid rUb)) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionValue" = some (.ext (.sv rUv)) ∧
      surrField? endSt.jvmHeap 1 "localSessionId" = some (.ext (.uuid rLid)) ∧
      surrField? endSt.jvmHeap 1 "localSessionValue" = some (optSvToSurrVal rLv) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 8 := ⟨fuel - 8, by omega⟩
  cases rLv <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

private theorem sessionValueState_copy_default_bit4
    (ub lid rUb rLid : Uuid) (uv rUv : SessionValue Nat) (lv lv' : Option (SessionValue Nat))
    (mask : UInt32) (hp : SurrHeap) (fuel : Nat) (hfuel : 16 ≤ fuel) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkStateObj ub uv lid lv] }
    let rLv := if (mask &&& 8) != 0 then lv else lv'
    let st21 : SState :=
      { initSurrJvmState
          [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv rUv)),
           (3, .ext (.uuid rLid)), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh with pc := 21 }
    ∃ endSt,
      Jvm.runJvmRes surrHooks2 fuel SessionValueState_copy_default_prog st21 =
        some (.heapRef 1, endSt) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid rUb)) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionValue" = some (.ext (.sv rUv)) ∧
      surrField? endSt.jvmHeap 1 "localSessionId" = some (.ext (.uuid rLid)) ∧
      surrField? endSt.jvmHeap 1 "localSessionValue" = some (optSvToSurrVal rLv) := by
  dsimp only
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 7 := ⟨fuel - 7, by omega⟩
  let jh : Jvm.JvmHeap SurrExt := { objects := #[mkStateObj ub uv lid lv] }
  let st0 := initSurrJvmState
    [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv rUv)),
     (3, .ext (.uuid rLid)), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh
  have hpre :
      Jvm.runJvmRes surrHooks2 (f + 7) SessionValueState_copy_default_prog { st0 with pc := 21 } =
      Jvm.runJvmRes surrHooks2 (f + 4) SessionValueState_copy_default_prog
        { st0 with pc := 24, stack := [.i32 (mask &&& 8)] } := rfl
  rw [hpre, runJvmRes_step_ifeq surrHooks2 (f + 3) SessionValueState_copy_default_prog _ 28 (mask &&& 8) [] rfl rfl]
  cases h : ((mask &&& 8) == 0) with
  | true =>
    simp only [ite_true]
    simpa [bne, h, st0, initSurrJvmState, Jvm.initJvmState] using
      sessionValueState_copy_default_tail ub lid rUb rLid uv rUv lv lv' mask hp (f + 3) (by omega)
  | false =>
    simp only [Bool.false_eq_true, ite_false, Nat.reduceAdd]
    have h2 :
        Jvm.runJvmRes surrHooks2 (f + 3) SessionValueState_copy_default_prog
          { pc := 25, stack := [], locals := st0.locals, jvmHeap := st0.jvmHeap, heap := st0.heap } =
        Jvm.runJvmRes surrHooks2 f SessionValueState_copy_default_prog
          { initSurrJvmState
              [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv rUv)),
               (3, .ext (.uuid rLid)), (4, optSvToSurrVal lv), (5, .i32 mask)] hp jh with pc := 28 } := by
      change Jvm.runJvmRes surrHooks2 f SessionValueState_copy_default_prog
        { st0 with pc := 28, locals := setLocal st0.locals 4 (optSvToSurrVal lv) } = _
      congr 1
      refine state_eq_of_locals _ _ rfl rfl ?_ rfl rfl
      intro i
      unfold st0 initSurrJvmState Jvm.initJvmState setLocal
      by_cases hi5 : i = 5 <;> by_cases hi4 : i = 4 <;> simp [hi5, hi4]
    rw [h2]
    simpa [bne, h] using sessionValueState_copy_default_tail ub lid rUb rLid uv rUv lv lv mask hp f (by omega)

private theorem sessionValueState_copy_default_bit3
    (ub lid rUb lid' : Uuid) (uv rUv : SessionValue Nat) (lv lv' : Option (SessionValue Nat))
    (mask : UInt32) (hp : SurrHeap) (fuel : Nat) (hfuel : 24 ≤ fuel) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkStateObj ub uv lid lv] }
    let rLid := if (mask &&& 4) != 0 then lid else lid'
    let rLv := if (mask &&& 8) != 0 then lv else lv'
    let st14 : SState :=
      { initSurrJvmState
          [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv rUv)),
           (3, .ext (.uuid lid')), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh with pc := 14 }
    ∃ endSt,
      Jvm.runJvmRes surrHooks2 fuel SessionValueState_copy_default_prog st14 =
        some (.heapRef 1, endSt) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid rUb)) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionValue" = some (.ext (.sv rUv)) ∧
      surrField? endSt.jvmHeap 1 "localSessionId" = some (.ext (.uuid rLid)) ∧
      surrField? endSt.jvmHeap 1 "localSessionValue" = some (optSvToSurrVal rLv) := by
  dsimp only
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 7 := ⟨fuel - 7, by omega⟩
  let jh : Jvm.JvmHeap SurrExt := { objects := #[mkStateObj ub uv lid lv] }
  let st0 := initSurrJvmState
    [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv rUv)),
     (3, .ext (.uuid lid')), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh
  have hpre :
      Jvm.runJvmRes surrHooks2 (f + 7) SessionValueState_copy_default_prog { st0 with pc := 14 } =
      Jvm.runJvmRes surrHooks2 (f + 4) SessionValueState_copy_default_prog
        { st0 with pc := 17, stack := [.i32 (mask &&& 4)] } := rfl
  rw [hpre, runJvmRes_step_ifeq surrHooks2 (f + 3) SessionValueState_copy_default_prog _ 21 (mask &&& 4) [] rfl rfl]
  cases h : ((mask &&& 4) == 0) with
  | true =>
    simp only [ite_true]
    simpa [bne, h, st0, initSurrJvmState, Jvm.initJvmState] using
      sessionValueState_copy_default_bit4 ub lid rUb lid' uv rUv lv lv' mask hp (f + 3) (by omega)
  | false =>
    simp only [Bool.false_eq_true, ite_false, Nat.reduceAdd]
    have h2 :
        Jvm.runJvmRes surrHooks2 (f + 3) SessionValueState_copy_default_prog
          { pc := 18, stack := [], locals := st0.locals, jvmHeap := st0.jvmHeap, heap := st0.heap } =
        Jvm.runJvmRes surrHooks2 f SessionValueState_copy_default_prog
          { initSurrJvmState
              [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv rUv)),
               (3, .ext (.uuid lid)), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh with pc := 21 } := by
      change Jvm.runJvmRes surrHooks2 f SessionValueState_copy_default_prog
        { st0 with pc := 21, locals := setLocal st0.locals 3 (.ext (.uuid lid)) } = _
      congr 1
      refine state_eq_of_locals _ _ rfl rfl ?_ rfl rfl
      intro i
      unfold st0 initSurrJvmState Jvm.initJvmState setLocal
      by_cases hi5 : i = 5 <;> by_cases hi4 : i = 4 <;> by_cases hi3 : i = 3 <;> simp [hi5, hi4, hi3]
    rw [h2]
    simpa [bne, h] using sessionValueState_copy_default_bit4 ub lid rUb lid uv rUv lv lv' mask hp f (by omega)

private theorem sessionValueState_copy_default_bit2
    (ub lid rUb lid' : Uuid) (uv uv' : SessionValue Nat) (lv lv' : Option (SessionValue Nat))
    (mask : UInt32) (hp : SurrHeap) (fuel : Nat) (hfuel : 32 ≤ fuel) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkStateObj ub uv lid lv] }
    let rUv := if (mask &&& 2) != 0 then uv else uv'
    let rLid := if (mask &&& 4) != 0 then lid else lid'
    let rLv := if (mask &&& 8) != 0 then lv else lv'
    let st7 : SState :=
      { initSurrJvmState
          [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv uv')),
           (3, .ext (.uuid lid')), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh with pc := 7 }
    ∃ endSt,
      Jvm.runJvmRes surrHooks2 fuel SessionValueState_copy_default_prog st7 =
        some (.heapRef 1, endSt) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid rUb)) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionValue" = some (.ext (.sv rUv)) ∧
      surrField? endSt.jvmHeap 1 "localSessionId" = some (.ext (.uuid rLid)) ∧
      surrField? endSt.jvmHeap 1 "localSessionValue" = some (optSvToSurrVal rLv) := by
  dsimp only
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 7 := ⟨fuel - 7, by omega⟩
  let jh : Jvm.JvmHeap SurrExt := { objects := #[mkStateObj ub uv lid lv] }
  let st0 := initSurrJvmState
    [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv uv')),
     (3, .ext (.uuid lid')), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh
  have hpre :
      Jvm.runJvmRes surrHooks2 (f + 7) SessionValueState_copy_default_prog { st0 with pc := 7 } =
      Jvm.runJvmRes surrHooks2 (f + 4) SessionValueState_copy_default_prog
        { st0 with pc := 10, stack := [.i32 (mask &&& 2)] } := rfl
  rw [hpre, runJvmRes_step_ifeq surrHooks2 (f + 3) SessionValueState_copy_default_prog _ 14 (mask &&& 2) [] rfl rfl]
  cases h : ((mask &&& 2) == 0) with
  | true =>
    simp only [ite_true]
    simpa [bne, h, st0, initSurrJvmState, Jvm.initJvmState] using
      sessionValueState_copy_default_bit3 ub lid rUb lid' uv uv' lv lv' mask hp (f + 3) (by omega)
  | false =>
    simp only [Bool.false_eq_true, ite_false, Nat.reduceAdd]
    have h2 :
        Jvm.runJvmRes surrHooks2 (f + 3) SessionValueState_copy_default_prog
          { pc := 11, stack := [], locals := st0.locals, jvmHeap := st0.jvmHeap, heap := st0.heap } =
        Jvm.runJvmRes surrHooks2 f SessionValueState_copy_default_prog
          { initSurrJvmState
              [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv uv)),
               (3, .ext (.uuid lid')), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh with pc := 14 } := by
      change Jvm.runJvmRes surrHooks2 f SessionValueState_copy_default_prog
        { st0 with pc := 14, locals := setLocal st0.locals 2 (.ext (.sv uv)) } = _
      congr 1
      refine state_eq_of_locals _ _ rfl rfl ?_ rfl rfl
      intro i
      unfold st0 initSurrJvmState Jvm.initJvmState setLocal
      by_cases hi5 : i = 5 <;> by_cases hi4 : i = 4 <;> by_cases hi3 : i = 3 <;>
        by_cases hi2 : i = 2 <;> simp [hi5, hi4, hi3, hi2]
    rw [h2]
    simpa [bne, h] using sessionValueState_copy_default_bit3 ub lid rUb lid' uv uv lv lv' mask hp f (by omega)

theorem sessionValueState_copy_default_equiv
    (ub lid ub' lid' : Uuid) (uv uv' : SessionValue Nat) (lv lv' : Option (SessionValue Nat))
    (mask : UInt32) (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkStateObj ub uv lid lv] }
    let rUb := if (mask &&& 1) != 0 then ub else ub'
    let rUv := if (mask &&& 2) != 0 then uv else uv'
    let rLid := if (mask &&& 4) != 0 then lid else lid'
    let rLv := if (mask &&& 8) != 0 then lv else lv'
    ∃ endSt,
      Jvm.runJvmRes surrHooks2 50 SessionValueState_copy_default_prog
        (initSurrJvmState
          [(0, .heapRef 0), (1, .ext (.uuid ub')), (2, .ext (.sv uv')),
           (3, .ext (.uuid lid')), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh) =
        some (.heapRef 1, endSt) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid rUb)) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionValue" = some (.ext (.sv rUv)) ∧
      surrField? endSt.jvmHeap 1 "localSessionId" = some (.ext (.uuid rLid)) ∧
      surrField? endSt.jvmHeap 1 "localSessionValue" = some (optSvToSurrVal rLv) := by
  dsimp only
  let jh : Jvm.JvmHeap SurrExt := { objects := #[mkStateObj ub uv lid lv] }
  let st0 := initSurrJvmState
    [(0, .heapRef 0), (1, .ext (.uuid ub')), (2, .ext (.sv uv')),
     (3, .ext (.uuid lid')), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh
  have hpre :
      Jvm.runJvmRes surrHooks2 50 SessionValueState_copy_default_prog st0 =
      Jvm.runJvmRes surrHooks2 47 SessionValueState_copy_default_prog
        { st0 with pc := 3, stack := [.i32 (mask &&& 1)] } := rfl
  rw [hpre, runJvmRes_step_ifeq surrHooks2 46 SessionValueState_copy_default_prog _ 7 (mask &&& 1) [] rfl rfl]
  cases h : ((mask &&& 1) == 0) with
  | true =>
    simp only [ite_true]
    simpa [bne, h, st0, initSurrJvmState, Jvm.initJvmState] using
      sessionValueState_copy_default_bit2 ub lid ub' lid' uv uv' lv lv' mask hp 46 (by omega)
  | false =>
    simp only [Bool.false_eq_true, ite_false, Nat.reduceAdd]
    have h2 :
        Jvm.runJvmRes surrHooks2 46 SessionValueState_copy_default_prog
          { pc := 4, stack := [], locals := st0.locals, jvmHeap := st0.jvmHeap, heap := st0.heap } =
        Jvm.runJvmRes surrHooks2 43 SessionValueState_copy_default_prog
          { initSurrJvmState
              [(0, .heapRef 0), (1, .ext (.uuid ub)), (2, .ext (.sv uv')),
               (3, .ext (.uuid lid')), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh with pc := 7 } := by
      change Jvm.runJvmRes surrHooks2 43 SessionValueState_copy_default_prog
        { st0 with pc := 7, locals := setLocal st0.locals 1 (.ext (.uuid ub)) } = _
      congr 1
      refine state_eq_of_locals _ _ rfl rfl ?_ rfl rfl
      intro i
      unfold st0 initSurrJvmState Jvm.initJvmState setLocal
      by_cases hi5 : i = 5 <;> by_cases hi4 : i = 4 <;> by_cases hi3 : i = 3 <;>
        by_cases hi2 : i = 2 <;> by_cases hi1 : i = 1 <;> simp [hi5, hi4, hi3, hi2, hi1]
    rw [h2]
    simpa [bne, h] using sessionValueState_copy_default_bit2 ub lid ub lid' uv uv' lv lv' mask hp 43 (by omega)

theorem sessionValueState_toString_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 20 SessionValueState_toString_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkStateObj ub uv lid lv] }) =
    some (.str
      ("SessionValueState(upstreamSessionIdBeforeLocalSession=" ++ hp.fmtUuid ub ++
       ", upstreamSessionValue=" ++ hp.fmtSv uv ++
       ", localSessionId=" ++ hp.fmtUuid lid ++
       ", localSessionValue=" ++ optFmtSv hp.fmtSv lv ++ ")")) := by
  cases lv with
  | none =>
    change some (Jvm.JvmVal.str
      (foldStr "SessionValueState(upstreamSessionIdBeforeLocalSession="
        (hp.fmtUuid ub ++ foldStr ", upstreamSessionValue="
          (hp.fmtSv uv ++ foldStr ", localSessionId="
            (hp.fmtUuid lid ++ foldStr ", localSessionValue="
              ("null" ++ foldStr ")" "")))))) = _
    simp only [foldStr_eq, optFmtSv, String.append_assoc, String.append_empty]
  | some s =>
    change some (Jvm.JvmVal.str
      (foldStr "SessionValueState(upstreamSessionIdBeforeLocalSession="
        (hp.fmtUuid ub ++ foldStr ", upstreamSessionValue="
          (hp.fmtSv uv ++ foldStr ", localSessionId="
            (hp.fmtUuid lid ++ foldStr ", localSessionValue="
              (hp.fmtSv s ++ foldStr ")" "")))))) = _
    simp only [foldStr_eq, optFmtSv, String.append_assoc, String.append_empty]

theorem sessionValueState_hashCode_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 40 SessionValueState_hashCode_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkStateObj ub uv lid lv] }) =
    some (.i32
      ((((hp.hashUuid ub * 31 + hp.hashSv uv) * 31 + hp.hashUuid lid) * 31) +
        optHashSv hp.hashSv lv)) := by
  cases lv <;> rfl

theorem sessionValueState_equals_self_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 20 SessionValueState_equals_prog
      (initSurrJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp
        { objects := #[mkStateObj ub uv lid lv] }) =
    some (.i32 1) := by
  rfl

theorem sessionValueState_equals_null_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 20 SessionValueState_equals_prog
      (initSurrJvmState [(0, .heapRef 0), (1, .null)] hp
        { objects := #[mkStateObj ub uv lid lv] }) =
    some (.i32 0) := by
  rfl

theorem sessionValueState_equals_otherType_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 20 SessionValueState_equals_prog
      (initSurrJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp
        { objects := #[mkStateObj ub uv lid lv, .instance "java/lang/Object" []] }) =
    some (.i32 0) := by
  rfl

theorem sessionValueState_equals_instances_equiv
    (ub1 lid1 ub2 lid2 : Uuid) (uv1 uv2 : SessionValue Nat) (lv1 lv2 : Option (SessionValue Nat))
    (hp : SurrHeap) :
    ∃ endSt,
      Jvm.runJvmRes surrBaseHooks 60 SessionValueState_equals_prog
        (initSurrJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp
          { objects := #[mkStateObj ub1 uv1 lid1 lv1, mkStateObj ub2 uv2 lid2 lv2] }) =
      some (.i32 (if decide (ub1 = ub2) && hp.eqSv uv1 uv2 && decide (lid1 = lid2) &&
          optEqSv hp.eqSv lv1 lv2 then 1 else 0), endSt) := by
  let jh : Jvm.JvmHeap SurrExt := { objects := #[mkStateObj ub1 uv1 lid1 lv1, mkStateObj ub2 uv2 lid2 lv2] }
  let st0 := initSurrJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
  let locs2 := setLocal st0.locals 2 (.heapRef 1)
  have h0 : Jvm.runJvmRes surrBaseHooks 60 SessionValueState_equals_prog st0 =
      Jvm.runJvmRes surrBaseHooks 47 SessionValueState_equals_prog
        { st0 with pc := 17, locals := locs2, stack := [.ext (.uuid ub2), .ext (.uuid ub1)] } := rfl
  rw [h0, runJvmRes_step_areEqual_uuid 46 _ _ ub1 ub2 [] rfl rfl]
  dsimp only
  cases h1 : decide (ub1 = ub2) with
  | false => exact ⟨_, rfl⟩
  | true =>
    have h2 : Jvm.runJvmRes surrBaseHooks 46 SessionValueState_equals_prog
        { st0 with pc := 18, locals := locs2, stack := [.bool true] } =
        Jvm.runJvmRes surrBaseHooks 41 SessionValueState_equals_prog
          { st0 with pc := 25, locals := locs2, stack := [.ext (.sv uv2), .ext (.sv uv1)] } := rfl
    rw [h2, runJvmRes_step_areEqual_sv 40 _ _ uv1 uv2 [] rfl rfl]
    dsimp only
    change ∃ endSt, Jvm.runJvmRes surrBaseHooks 40 SessionValueState_equals_prog
      { pc := 26, stack := [.bool (hp.eqSv uv1 uv2)], locals := locs2, jvmHeap := st0.jvmHeap, heap := st0.heap } = _
    cases h3 : hp.eqSv uv1 uv2 with
    | false => exact ⟨_, rfl⟩
    | true =>
      have h4 : Jvm.runJvmRes surrBaseHooks 40 SessionValueState_equals_prog
          { st0 with pc := 26, locals := locs2, stack := [.bool true] } =
          Jvm.runJvmRes surrBaseHooks 35 SessionValueState_equals_prog
            { st0 with pc := 33, locals := locs2, stack := [.ext (.uuid lid2), .ext (.uuid lid1)] } := rfl
      rw [h4, runJvmRes_step_areEqual_uuid 34 _ _ lid1 lid2 [] rfl rfl]
      dsimp only
      cases h5 : decide (lid1 = lid2) with
      | false => exact ⟨_, rfl⟩
      | true =>
        have h6 : Jvm.runJvmRes surrBaseHooks 34 SessionValueState_equals_prog
            { st0 with pc := 34, locals := locs2, stack := [.bool true] } =
            Jvm.runJvmRes surrBaseHooks 29 SessionValueState_equals_prog
              { st0 with pc := 41, locals := locs2, stack := [optSvToSurrVal lv2, optSvToSurrVal lv1] } := rfl
        rw [h6]
        cases lv1 with
        | none =>
          cases lv2 <;> exact ⟨_, rfl⟩
        | some s1 =>
          cases lv2 with
          | none => exact ⟨_, rfl⟩
          | some s2 =>
            rw [runJvmRes_step_areEqual_sv 28 _ _ s1 s2 [] rfl rfl]
            dsimp only
            change ∃ endSt, Jvm.runJvmRes surrBaseHooks 28 SessionValueState_equals_prog
              { pc := 42, stack := [.bool (hp.eqSv s1 s2)], locals := locs2, jvmHeap := st0.jvmHeap, heap := st0.heap } = _
            rcases Bool.eq_false_or_eq_true (hp.eqSv s1 s2) with h7 | h7 <;>
              (simp only [optEqSv, h7]; exact ⟨_, rfl⟩)

theorem sessionValueState_clinit_equiv (hp : SurrHeap) :
    ∃ endSt,
      Jvm.runJvmRes surrBaseHooks 10 SessionValueState_clinit_prog (initSurrJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/sessionvalue/SessionValueState" "$stable" =
        some (.i32 8) := by
  exact ⟨_, rfl, rfl⟩

/-! ### 2. `SessionValueHolderImpl$Surrogate` (17 methods) -/

theorem surrogate_init_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate" []] }
    ∃ endSt,
      Jvm.runJvmRes surrBaseHooks 30 SessionValueHolderImpl_Surrogate_init_prog
        (initSurrJvmState
          [(0, .heapRef 0), (1, .ext (.uuid ub)), (2, .ext (.sv uv)),
           (3, .ext (.uuid lid)), (4, optSvToSurrVal lv)] hp jh) =
        some (.unit, endSt) ∧
      surrField? endSt.jvmHeap 0 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid ub)) ∧
      surrField? endSt.jvmHeap 0 "upstreamSessionValue" = some (.ext (.sv uv)) ∧
      surrField? endSt.jvmHeap 0 "localSessionId" = some (.ext (.uuid lid)) ∧
      surrField? endSt.jvmHeap 0 "localSessionValue" = some (optSvToSurrVal lv) := by
  cases lv <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem surrogate_getUpstreamSessionIdBeforeLocalSession_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 10
      SessionValueHolderImpl_Surrogate_getUpstreamSessionIdBeforeLocalSession_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkSurrogateObj ub uv lid lv] }) =
    some (.ext (.uuid ub)) := by
  rfl

theorem surrogate_getUpstreamSessionValue_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 10 SessionValueHolderImpl_Surrogate_getUpstreamSessionValue_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkSurrogateObj ub uv lid lv] }) =
    some (.ext (.sv uv)) := by
  rfl

theorem surrogate_getLocalSessionId_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 10 SessionValueHolderImpl_Surrogate_getLocalSessionId_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkSurrogateObj ub uv lid lv] }) =
    some (.ext (.uuid lid)) := by
  rfl

theorem surrogate_getLocalSessionValue_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 10 SessionValueHolderImpl_Surrogate_getLocalSessionValue_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkSurrogateObj ub uv lid lv] }) =
    some (optSvToSurrVal lv) := by
  rfl

theorem surrogate_component1_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 10 SessionValueHolderImpl_Surrogate_component1_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkSurrogateObj ub uv lid lv] }) =
    some (.ext (.uuid ub)) := by
  rfl

theorem surrogate_component2_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 10 SessionValueHolderImpl_Surrogate_component2_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkSurrogateObj ub uv lid lv] }) =
    some (.ext (.sv uv)) := by
  rfl

theorem surrogate_component3_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 10 SessionValueHolderImpl_Surrogate_component3_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkSurrogateObj ub uv lid lv] }) =
    some (.ext (.uuid lid)) := by
  rfl

theorem surrogate_component4_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 10 SessionValueHolderImpl_Surrogate_component4_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkSurrogateObj ub uv lid lv] }) =
    some (optSvToSurrVal lv) := by
  rfl

theorem surrogate_copy_equiv
    (ub lid ub' lid' : Uuid) (uv uv' : SessionValue Nat) (lv lv' : Option (SessionValue Nat))
    (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSurrogateObj ub uv lid lv] }
    ∃ endSt,
      Jvm.runJvmRes surrHooks 25 SessionValueHolderImpl_Surrogate_copy_prog
        (initSurrJvmState
          [(0, .heapRef 0), (1, .ext (.uuid ub')), (2, .ext (.sv uv')),
           (3, .ext (.uuid lid')), (4, optSvToSurrVal lv')] hp jh) =
        some (.heapRef 1, endSt) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid ub')) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionValue" = some (.ext (.sv uv')) ∧
      surrField? endSt.jvmHeap 1 "localSessionId" = some (.ext (.uuid lid')) ∧
      surrField? endSt.jvmHeap 1 "localSessionValue" = some (optSvToSurrVal lv') := by
  cases lv' <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

private theorem surrogate_copy_default_tail
    (ub lid rUb rLid : Uuid) (uv rUv : SessionValue Nat) (lv rLv : Option (SessionValue Nat))
    (mask : UInt32) (hp : SurrHeap) (fuel : Nat) (hfuel : 8 ≤ fuel) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSurrogateObj ub uv lid lv] }
    let st28 : SState :=
      { initSurrJvmState
          [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv rUv)),
           (3, .ext (.uuid rLid)), (4, optSvToSurrVal rLv), (5, .i32 mask)] hp jh with pc := 28 }
    ∃ endSt,
      Jvm.runJvmRes surrHooks2 fuel SessionValueHolderImpl_Surrogate_copy_default_prog st28 =
        some (.heapRef 1, endSt) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid rUb)) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionValue" = some (.ext (.sv rUv)) ∧
      surrField? endSt.jvmHeap 1 "localSessionId" = some (.ext (.uuid rLid)) ∧
      surrField? endSt.jvmHeap 1 "localSessionValue" = some (optSvToSurrVal rLv) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 8 := ⟨fuel - 8, by omega⟩
  cases rLv <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

private theorem surrogate_copy_default_bit4
    (ub lid rUb rLid : Uuid) (uv rUv : SessionValue Nat) (lv lv' : Option (SessionValue Nat))
    (mask : UInt32) (hp : SurrHeap) (fuel : Nat) (hfuel : 16 ≤ fuel) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSurrogateObj ub uv lid lv] }
    let rLv := if (mask &&& 8) != 0 then lv else lv'
    let st21 : SState :=
      { initSurrJvmState
          [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv rUv)),
           (3, .ext (.uuid rLid)), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh with pc := 21 }
    ∃ endSt,
      Jvm.runJvmRes surrHooks2 fuel SessionValueHolderImpl_Surrogate_copy_default_prog st21 =
        some (.heapRef 1, endSt) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid rUb)) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionValue" = some (.ext (.sv rUv)) ∧
      surrField? endSt.jvmHeap 1 "localSessionId" = some (.ext (.uuid rLid)) ∧
      surrField? endSt.jvmHeap 1 "localSessionValue" = some (optSvToSurrVal rLv) := by
  dsimp only
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 7 := ⟨fuel - 7, by omega⟩
  let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSurrogateObj ub uv lid lv] }
  let st0 := initSurrJvmState
    [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv rUv)),
     (3, .ext (.uuid rLid)), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh
  have hpre :
      Jvm.runJvmRes surrHooks2 (f + 7) SessionValueHolderImpl_Surrogate_copy_default_prog { st0 with pc := 21 } =
      Jvm.runJvmRes surrHooks2 (f + 4) SessionValueHolderImpl_Surrogate_copy_default_prog
        { st0 with pc := 24, stack := [.i32 (mask &&& 8)] } := rfl
  rw [hpre, runJvmRes_step_ifeq surrHooks2 (f + 3) SessionValueHolderImpl_Surrogate_copy_default_prog _ 28 (mask &&& 8) [] rfl rfl]
  cases h : ((mask &&& 8) == 0) with
  | true =>
    simp only [ite_true]
    simpa [bne, h, st0, initSurrJvmState, Jvm.initJvmState] using
      surrogate_copy_default_tail ub lid rUb rLid uv rUv lv lv' mask hp (f + 3) (by omega)
  | false =>
    simp only [Bool.false_eq_true, ite_false, Nat.reduceAdd]
    have h2 :
        Jvm.runJvmRes surrHooks2 (f + 3) SessionValueHolderImpl_Surrogate_copy_default_prog
          { pc := 25, stack := [], locals := st0.locals, jvmHeap := st0.jvmHeap, heap := st0.heap } =
        Jvm.runJvmRes surrHooks2 f SessionValueHolderImpl_Surrogate_copy_default_prog
          { initSurrJvmState
              [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv rUv)),
               (3, .ext (.uuid rLid)), (4, optSvToSurrVal lv), (5, .i32 mask)] hp jh with pc := 28 } := by
      change Jvm.runJvmRes surrHooks2 f SessionValueHolderImpl_Surrogate_copy_default_prog
        { st0 with pc := 28, locals := setLocal st0.locals 4 (optSvToSurrVal lv) } = _
      congr 1
      refine state_eq_of_locals _ _ rfl rfl ?_ rfl rfl
      intro i
      unfold st0 initSurrJvmState Jvm.initJvmState setLocal
      by_cases hi5 : i = 5 <;> by_cases hi4 : i = 4 <;> simp [hi5, hi4]
    rw [h2]
    simpa [bne, h] using surrogate_copy_default_tail ub lid rUb rLid uv rUv lv lv mask hp f (by omega)

private theorem surrogate_copy_default_bit3
    (ub lid rUb lid' : Uuid) (uv rUv : SessionValue Nat) (lv lv' : Option (SessionValue Nat))
    (mask : UInt32) (hp : SurrHeap) (fuel : Nat) (hfuel : 24 ≤ fuel) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSurrogateObj ub uv lid lv] }
    let rLid := if (mask &&& 4) != 0 then lid else lid'
    let rLv := if (mask &&& 8) != 0 then lv else lv'
    let st14 : SState :=
      { initSurrJvmState
          [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv rUv)),
           (3, .ext (.uuid lid')), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh with pc := 14 }
    ∃ endSt,
      Jvm.runJvmRes surrHooks2 fuel SessionValueHolderImpl_Surrogate_copy_default_prog st14 =
        some (.heapRef 1, endSt) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid rUb)) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionValue" = some (.ext (.sv rUv)) ∧
      surrField? endSt.jvmHeap 1 "localSessionId" = some (.ext (.uuid rLid)) ∧
      surrField? endSt.jvmHeap 1 "localSessionValue" = some (optSvToSurrVal rLv) := by
  dsimp only
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 7 := ⟨fuel - 7, by omega⟩
  let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSurrogateObj ub uv lid lv] }
  let st0 := initSurrJvmState
    [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv rUv)),
     (3, .ext (.uuid lid')), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh
  have hpre :
      Jvm.runJvmRes surrHooks2 (f + 7) SessionValueHolderImpl_Surrogate_copy_default_prog { st0 with pc := 14 } =
      Jvm.runJvmRes surrHooks2 (f + 4) SessionValueHolderImpl_Surrogate_copy_default_prog
        { st0 with pc := 17, stack := [.i32 (mask &&& 4)] } := rfl
  rw [hpre, runJvmRes_step_ifeq surrHooks2 (f + 3) SessionValueHolderImpl_Surrogate_copy_default_prog _ 21 (mask &&& 4) [] rfl rfl]
  cases h : ((mask &&& 4) == 0) with
  | true =>
    simp only [ite_true]
    simpa [bne, h, st0, initSurrJvmState, Jvm.initJvmState] using
      surrogate_copy_default_bit4 ub lid rUb lid' uv rUv lv lv' mask hp (f + 3) (by omega)
  | false =>
    simp only [Bool.false_eq_true, ite_false, Nat.reduceAdd]
    have h2 :
        Jvm.runJvmRes surrHooks2 (f + 3) SessionValueHolderImpl_Surrogate_copy_default_prog
          { pc := 18, stack := [], locals := st0.locals, jvmHeap := st0.jvmHeap, heap := st0.heap } =
        Jvm.runJvmRes surrHooks2 f SessionValueHolderImpl_Surrogate_copy_default_prog
          { initSurrJvmState
              [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv rUv)),
               (3, .ext (.uuid lid)), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh with pc := 21 } := by
      change Jvm.runJvmRes surrHooks2 f SessionValueHolderImpl_Surrogate_copy_default_prog
        { st0 with pc := 21, locals := setLocal st0.locals 3 (.ext (.uuid lid)) } = _
      congr 1
      refine state_eq_of_locals _ _ rfl rfl ?_ rfl rfl
      intro i
      unfold st0 initSurrJvmState Jvm.initJvmState setLocal
      by_cases hi5 : i = 5 <;> by_cases hi4 : i = 4 <;> by_cases hi3 : i = 3 <;> simp [hi5, hi4, hi3]
    rw [h2]
    simpa [bne, h] using surrogate_copy_default_bit4 ub lid rUb lid uv rUv lv lv' mask hp f (by omega)

private theorem surrogate_copy_default_bit2
    (ub lid rUb lid' : Uuid) (uv uv' : SessionValue Nat) (lv lv' : Option (SessionValue Nat))
    (mask : UInt32) (hp : SurrHeap) (fuel : Nat) (hfuel : 32 ≤ fuel) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSurrogateObj ub uv lid lv] }
    let rUv := if (mask &&& 2) != 0 then uv else uv'
    let rLid := if (mask &&& 4) != 0 then lid else lid'
    let rLv := if (mask &&& 8) != 0 then lv else lv'
    let st7 : SState :=
      { initSurrJvmState
          [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv uv')),
           (3, .ext (.uuid lid')), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh with pc := 7 }
    ∃ endSt,
      Jvm.runJvmRes surrHooks2 fuel SessionValueHolderImpl_Surrogate_copy_default_prog st7 =
        some (.heapRef 1, endSt) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid rUb)) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionValue" = some (.ext (.sv rUv)) ∧
      surrField? endSt.jvmHeap 1 "localSessionId" = some (.ext (.uuid rLid)) ∧
      surrField? endSt.jvmHeap 1 "localSessionValue" = some (optSvToSurrVal rLv) := by
  dsimp only
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 7 := ⟨fuel - 7, by omega⟩
  let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSurrogateObj ub uv lid lv] }
  let st0 := initSurrJvmState
    [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv uv')),
     (3, .ext (.uuid lid')), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh
  have hpre :
      Jvm.runJvmRes surrHooks2 (f + 7) SessionValueHolderImpl_Surrogate_copy_default_prog { st0 with pc := 7 } =
      Jvm.runJvmRes surrHooks2 (f + 4) SessionValueHolderImpl_Surrogate_copy_default_prog
        { st0 with pc := 10, stack := [.i32 (mask &&& 2)] } := rfl
  rw [hpre, runJvmRes_step_ifeq surrHooks2 (f + 3) SessionValueHolderImpl_Surrogate_copy_default_prog _ 14 (mask &&& 2) [] rfl rfl]
  cases h : ((mask &&& 2) == 0) with
  | true =>
    simp only [ite_true]
    simpa [bne, h, st0, initSurrJvmState, Jvm.initJvmState] using
      surrogate_copy_default_bit3 ub lid rUb lid' uv uv' lv lv' mask hp (f + 3) (by omega)
  | false =>
    simp only [Bool.false_eq_true, ite_false, Nat.reduceAdd]
    have h2 :
        Jvm.runJvmRes surrHooks2 (f + 3) SessionValueHolderImpl_Surrogate_copy_default_prog
          { pc := 11, stack := [], locals := st0.locals, jvmHeap := st0.jvmHeap, heap := st0.heap } =
        Jvm.runJvmRes surrHooks2 f SessionValueHolderImpl_Surrogate_copy_default_prog
          { initSurrJvmState
              [(0, .heapRef 0), (1, .ext (.uuid rUb)), (2, .ext (.sv uv)),
               (3, .ext (.uuid lid')), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh with pc := 14 } := by
      change Jvm.runJvmRes surrHooks2 f SessionValueHolderImpl_Surrogate_copy_default_prog
        { st0 with pc := 14, locals := setLocal st0.locals 2 (.ext (.sv uv)) } = _
      congr 1
      refine state_eq_of_locals _ _ rfl rfl ?_ rfl rfl
      intro i
      unfold st0 initSurrJvmState Jvm.initJvmState setLocal
      by_cases hi5 : i = 5 <;> by_cases hi4 : i = 4 <;> by_cases hi3 : i = 3 <;>
        by_cases hi2 : i = 2 <;> simp [hi5, hi4, hi3, hi2]
    rw [h2]
    simpa [bne, h] using surrogate_copy_default_bit3 ub lid rUb lid' uv uv lv lv' mask hp f (by omega)

theorem surrogate_copy_default_equiv
    (ub lid ub' lid' : Uuid) (uv uv' : SessionValue Nat) (lv lv' : Option (SessionValue Nat))
    (mask : UInt32) (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSurrogateObj ub uv lid lv] }
    let rUb := if (mask &&& 1) != 0 then ub else ub'
    let rUv := if (mask &&& 2) != 0 then uv else uv'
    let rLid := if (mask &&& 4) != 0 then lid else lid'
    let rLv := if (mask &&& 8) != 0 then lv else lv'
    ∃ endSt,
      Jvm.runJvmRes surrHooks2 50 SessionValueHolderImpl_Surrogate_copy_default_prog
        (initSurrJvmState
          [(0, .heapRef 0), (1, .ext (.uuid ub')), (2, .ext (.sv uv')),
           (3, .ext (.uuid lid')), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh) =
        some (.heapRef 1, endSt) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid rUb)) ∧
      surrField? endSt.jvmHeap 1 "upstreamSessionValue" = some (.ext (.sv rUv)) ∧
      surrField? endSt.jvmHeap 1 "localSessionId" = some (.ext (.uuid rLid)) ∧
      surrField? endSt.jvmHeap 1 "localSessionValue" = some (optSvToSurrVal rLv) := by
  dsimp only
  let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSurrogateObj ub uv lid lv] }
  let st0 := initSurrJvmState
    [(0, .heapRef 0), (1, .ext (.uuid ub')), (2, .ext (.sv uv')),
     (3, .ext (.uuid lid')), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh
  have hpre :
      Jvm.runJvmRes surrHooks2 50 SessionValueHolderImpl_Surrogate_copy_default_prog st0 =
      Jvm.runJvmRes surrHooks2 47 SessionValueHolderImpl_Surrogate_copy_default_prog
        { st0 with pc := 3, stack := [.i32 (mask &&& 1)] } := rfl
  rw [hpre, runJvmRes_step_ifeq surrHooks2 46 SessionValueHolderImpl_Surrogate_copy_default_prog _ 7 (mask &&& 1) [] rfl rfl]
  cases h : ((mask &&& 1) == 0) with
  | true =>
    simp only [ite_true]
    simpa [bne, h, st0, initSurrJvmState, Jvm.initJvmState] using
      surrogate_copy_default_bit2 ub lid ub' lid' uv uv' lv lv' mask hp 46 (by omega)
  | false =>
    simp only [Bool.false_eq_true, ite_false, Nat.reduceAdd]
    have h2 :
        Jvm.runJvmRes surrHooks2 46 SessionValueHolderImpl_Surrogate_copy_default_prog
          { pc := 4, stack := [], locals := st0.locals, jvmHeap := st0.jvmHeap, heap := st0.heap } =
        Jvm.runJvmRes surrHooks2 43 SessionValueHolderImpl_Surrogate_copy_default_prog
          { initSurrJvmState
              [(0, .heapRef 0), (1, .ext (.uuid ub)), (2, .ext (.sv uv')),
               (3, .ext (.uuid lid')), (4, optSvToSurrVal lv'), (5, .i32 mask)] hp jh with pc := 7 } := by
      change Jvm.runJvmRes surrHooks2 43 SessionValueHolderImpl_Surrogate_copy_default_prog
        { st0 with pc := 7, locals := setLocal st0.locals 1 (.ext (.uuid ub)) } = _
      congr 1
      refine state_eq_of_locals _ _ rfl rfl ?_ rfl rfl
      intro i
      unfold st0 initSurrJvmState Jvm.initJvmState setLocal
      by_cases hi5 : i = 5 <;> by_cases hi4 : i = 4 <;> by_cases hi3 : i = 3 <;>
        by_cases hi2 : i = 2 <;> by_cases hi1 : i = 1 <;> simp [hi5, hi4, hi3, hi2, hi1]
    rw [h2]
    simpa [bne, h] using surrogate_copy_default_bit2 ub lid ub lid' uv uv' lv lv' mask hp 43 (by omega)

theorem surrogate_toString_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 20 SessionValueHolderImpl_Surrogate_toString_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkSurrogateObj ub uv lid lv] }) =
    some (.str
      ("Surrogate(upstreamSessionIdBeforeLocalSession=" ++ hp.fmtUuid ub ++
       ", upstreamSessionValue=" ++ hp.fmtSv uv ++
       ", localSessionId=" ++ hp.fmtUuid lid ++
       ", localSessionValue=" ++ optFmtSv hp.fmtSv lv ++ ")")) := by
  cases lv with
  | none =>
    change some (Jvm.JvmVal.str
      (foldStr "Surrogate(upstreamSessionIdBeforeLocalSession="
        (hp.fmtUuid ub ++ foldStr ", upstreamSessionValue="
          (hp.fmtSv uv ++ foldStr ", localSessionId="
            (hp.fmtUuid lid ++ foldStr ", localSessionValue="
              ("null" ++ foldStr ")" "")))))) = _
    simp only [foldStr_eq, optFmtSv, String.append_assoc, String.append_empty]
  | some s =>
    change some (Jvm.JvmVal.str
      (foldStr "Surrogate(upstreamSessionIdBeforeLocalSession="
        (hp.fmtUuid ub ++ foldStr ", upstreamSessionValue="
          (hp.fmtSv uv ++ foldStr ", localSessionId="
            (hp.fmtUuid lid ++ foldStr ", localSessionValue="
              (hp.fmtSv s ++ foldStr ")" "")))))) = _
    simp only [foldStr_eq, optFmtSv, String.append_assoc, String.append_empty]

theorem surrogate_hashCode_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 40 SessionValueHolderImpl_Surrogate_hashCode_prog
      (initSurrJvmState [(0, .heapRef 0)] hp { objects := #[mkSurrogateObj ub uv lid lv] }) =
    some (.i32
      ((((hp.hashUuid ub * 31 + hp.hashSv uv) * 31 + hp.hashUuid lid) * 31) +
        optHashSv hp.hashSv lv)) := by
  cases lv <;> rfl

theorem surrogate_equals_self_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 20 SessionValueHolderImpl_Surrogate_equals_prog
      (initSurrJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp
        { objects := #[mkSurrogateObj ub uv lid lv] }) =
    some (.i32 1) := by
  rfl

theorem surrogate_equals_null_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 20 SessionValueHolderImpl_Surrogate_equals_prog
      (initSurrJvmState [(0, .heapRef 0), (1, .null)] hp
        { objects := #[mkSurrogateObj ub uv lid lv] }) =
    some (.i32 0) := by
  rfl

theorem surrogate_equals_otherType_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    Jvm.runJvm surrBaseHooks 20 SessionValueHolderImpl_Surrogate_equals_prog
      (initSurrJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp
        { objects := #[mkSurrogateObj ub uv lid lv, .instance "java/lang/Object" []] }) =
    some (.i32 0) := by
  rfl

theorem surrogate_equals_instances_equiv
    (ub1 lid1 ub2 lid2 : Uuid) (uv1 uv2 : SessionValue Nat) (lv1 lv2 : Option (SessionValue Nat))
    (hp : SurrHeap) :
    ∃ endSt,
      Jvm.runJvmRes surrBaseHooks 60 SessionValueHolderImpl_Surrogate_equals_prog
        (initSurrJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp
          { objects := #[mkSurrogateObj ub1 uv1 lid1 lv1, mkSurrogateObj ub2 uv2 lid2 lv2] }) =
      some (.i32 (if decide (ub1 = ub2) && hp.eqSv uv1 uv2 && decide (lid1 = lid2) &&
          optEqSv hp.eqSv lv1 lv2 then 1 else 0), endSt) := by
  let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSurrogateObj ub1 uv1 lid1 lv1, mkSurrogateObj ub2 uv2 lid2 lv2] }
  let st0 := initSurrJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
  let locs2 := setLocal st0.locals 2 (.heapRef 1)
  have h0 : Jvm.runJvmRes surrBaseHooks 60 SessionValueHolderImpl_Surrogate_equals_prog st0 =
      Jvm.runJvmRes surrBaseHooks 47 SessionValueHolderImpl_Surrogate_equals_prog
        { st0 with pc := 17, locals := locs2, stack := [.ext (.uuid ub2), .ext (.uuid ub1)] } := rfl
  rw [h0, runJvmRes_step_areEqual_uuid 46 _ _ ub1 ub2 [] rfl rfl]
  dsimp only
  cases h1 : decide (ub1 = ub2) with
  | false => exact ⟨_, rfl⟩
  | true =>
    have h2 : Jvm.runJvmRes surrBaseHooks 46 SessionValueHolderImpl_Surrogate_equals_prog
        { st0 with pc := 18, locals := locs2, stack := [.bool true] } =
        Jvm.runJvmRes surrBaseHooks 41 SessionValueHolderImpl_Surrogate_equals_prog
          { st0 with pc := 25, locals := locs2, stack := [.ext (.sv uv2), .ext (.sv uv1)] } := rfl
    rw [h2, runJvmRes_step_areEqual_sv 40 _ _ uv1 uv2 [] rfl rfl]
    dsimp only
    change ∃ endSt, Jvm.runJvmRes surrBaseHooks 40 SessionValueHolderImpl_Surrogate_equals_prog
      { pc := 26, stack := [.bool (hp.eqSv uv1 uv2)], locals := locs2, jvmHeap := st0.jvmHeap, heap := st0.heap } = _
    cases h3 : hp.eqSv uv1 uv2 with
    | false => exact ⟨_, rfl⟩
    | true =>
      have h4 : Jvm.runJvmRes surrBaseHooks 40 SessionValueHolderImpl_Surrogate_equals_prog
          { st0 with pc := 26, locals := locs2, stack := [.bool true] } =
          Jvm.runJvmRes surrBaseHooks 35 SessionValueHolderImpl_Surrogate_equals_prog
            { st0 with pc := 33, locals := locs2, stack := [.ext (.uuid lid2), .ext (.uuid lid1)] } := rfl
      rw [h4, runJvmRes_step_areEqual_uuid 34 _ _ lid1 lid2 [] rfl rfl]
      dsimp only
      cases h5 : decide (lid1 = lid2) with
      | false => exact ⟨_, rfl⟩
      | true =>
        have h6 : Jvm.runJvmRes surrBaseHooks 34 SessionValueHolderImpl_Surrogate_equals_prog
            { st0 with pc := 34, locals := locs2, stack := [.bool true] } =
            Jvm.runJvmRes surrBaseHooks 29 SessionValueHolderImpl_Surrogate_equals_prog
              { st0 with pc := 41, locals := locs2, stack := [optSvToSurrVal lv2, optSvToSurrVal lv1] } := rfl
        rw [h6]
        cases lv1 with
        | none =>
          cases lv2 <;> exact ⟨_, rfl⟩
        | some s1 =>
          cases lv2 with
          | none => exact ⟨_, rfl⟩
          | some s2 =>
            rw [runJvmRes_step_areEqual_sv 28 _ _ s1 s2 [] rfl rfl]
            dsimp only
            change ∃ endSt, Jvm.runJvmRes surrBaseHooks 28 SessionValueHolderImpl_Surrogate_equals_prog
              { pc := 42, stack := [.bool (hp.eqSv s1 s2)], locals := locs2, jvmHeap := st0.jvmHeap, heap := st0.heap } = _
            rcases Bool.eq_false_or_eq_true (hp.eqSv s1 s2) with h7 | h7 <;>
              (simp only [optEqSv, h7]; exact ⟨_, rfl⟩)

def expectedSurrogateEncodedElems (descAddr serId : Nat)
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) : List EncodedElem :=
  [⟨descAddr, 0, .uuidSer, some (.inl ub), false⟩,
   ⟨descAddr, 1, .sessionValueSer (.typeParam serId), some (.inr uv), false⟩,
   ⟨descAddr, 2, .uuidSer, some (.inl lid), false⟩,
   ⟨descAddr, 3, .sessionValueSer (.typeParam serId), lv.map Sum.inr, true⟩]

theorem surrogate_writeSelf_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat))
    (encId serId : Nat) (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSurrogateObj ub uv lid lv, mkPluginDescObj] }
    ∃ endSt,
      Jvm.runJvmRes surrBaseHooks 50
        SessionValueHolderImpl_Surrogate_write_Self_ComposeLife_session_value_prog
        (initSurrJvmState
          [(0, .heapRef 0), (1, .ext (.compositeEncoder encId)),
           (2, .heapRef 1), (3, .ext (.kSer (.typeParam serId)))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        hp.encodedElems ++ expectedSurrogateEncodedElems 1 serId ub lid uv lv := by
  cases lv <;> refine ⟨_, rfl, ?_⟩ <;> simp [expectedSurrogateEncodedElems, List.append_assoc] <;> rfl

theorem surrogate_init_1_valid_equiv
    (seen : UInt32) (hseen : (15 &&& seen) = 15)
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate" []] }
    ∃ endSt,
      Jvm.runJvmRes surrBaseHooks 30 SessionValueHolderImpl_Surrogate_init_1_prog
        (initSurrJvmState
          [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.uuid ub)), (3, .ext (.sv uv)),
           (4, .ext (.uuid lid)), (5, optSvToSurrVal lv), (6, .null)] hp jh) =
        some (.unit, endSt) ∧
      surrField? endSt.jvmHeap 0 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid ub)) ∧
      surrField? endSt.jvmHeap 0 "upstreamSessionValue" = some (.ext (.sv uv)) ∧
      surrField? endSt.jvmHeap 0 "localSessionId" = some (.ext (.uuid lid)) ∧
      surrField? endSt.jvmHeap 0 "localSessionValue" = some (optSvToSurrVal lv) := by
  dsimp only
  let jh : Jvm.JvmHeap SurrExt :=
    { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate" []] }
  let st0 := initSurrJvmState
    [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.uuid ub)), (3, .ext (.sv uv)),
     (4, .ext (.uuid lid)), (5, optSvToSurrVal lv), (6, .null)] hp jh
  have h0 : Jvm.runJvmRes surrBaseHooks 30 SessionValueHolderImpl_Surrogate_init_1_prog st0 =
      Jvm.runJvmRes surrBaseHooks 26 SessionValueHolderImpl_Surrogate_init_1_prog
        { st0 with pc := 4, stack := [.i32 (15 &&& seen), .i32 15] } := rfl
  rw [h0, runJvmRes_step_if_icmpeq surrBaseHooks 25 SessionValueHolderImpl_Surrogate_init_1_prog _ 9 15 (15 &&& seen) [] rfl rfl]
  rw [hseen]
  cases lv <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem surrogate_init_1_missing_traps
    (seen : UInt32) (hmissing : (15 &&& seen) ≠ 15)
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat)) (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate" [],
                     mkPluginDescObj],
        statics := [("com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate",
                     "$cachedDescriptor", .heapRef 1)] }
    Jvm.runJvmRes surrBaseHooks 30 SessionValueHolderImpl_Surrogate_init_1_prog
      (initSurrJvmState
        [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.uuid ub)), (3, .ext (.sv uv)),
         (4, .ext (.uuid lid)), (5, optSvToSurrVal lv), (6, .null)] hp jh) = none := by
  dsimp only
  let jh : Jvm.JvmHeap SurrExt :=
    { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate" [],
                   mkPluginDescObj],
      statics := [("com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate",
                   "$cachedDescriptor", .heapRef 1)] }
  let st0 := initSurrJvmState
    [(0, .heapRef 0), (1, .i32 seen), (2, .ext (.uuid ub)), (3, .ext (.sv uv)),
     (4, .ext (.uuid lid)), (5, optSvToSurrVal lv), (6, .null)] hp jh
  have h0 : Jvm.runJvmRes surrBaseHooks 30 SessionValueHolderImpl_Surrogate_init_1_prog st0 =
      Jvm.runJvmRes surrBaseHooks 26 SessionValueHolderImpl_Surrogate_init_1_prog
        { st0 with pc := 4, stack := [.i32 (15 &&& seen), .i32 15] } := rfl
  have hneq : ((15 : UInt32) == (15 &&& seen)) = false := by
    apply beq_false_of_ne
    intro h
    exact hmissing h.symm
  rw [h0, runJvmRes_step_if_icmpeq surrBaseHooks 25 SessionValueHolderImpl_Surrogate_init_1_prog _ 9 15 (15 &&& seen) [] rfl rfl]
  rw [hneq]
  rfl

def expectedSurrogateDescMeta : SerialDescMeta :=
  ⟨"SessionValueHolderImpl", 4,
    [("upstreamSessionIdBeforeLocalSession", false),
     ("upstreamSessionValue", false),
     ("localSessionId", false),
     ("localSessionValue", false)]⟩

theorem surrogate_clinit_equiv (hp : SurrHeap) :
    ∃ endSt,
      Jvm.runJvmRes surrHooks2 40 SessionValueHolderImpl_Surrogate_clinit_prog
        (initSurrJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic?
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate" "Companion" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic?
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate" "$cachedDescriptor" =
        some (.heapRef 1) ∧
      lookupDescMeta endSt.heap 1 = some expectedSurrogateDescMeta := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-! ### 3. `SessionValueHolderImpl$Surrogate$Companion` (3 methods) -/

theorem surrogateCompanion_init_equiv (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$Companion" []] }
    Jvm.runJvm surrBaseHooks 10 SessionValueHolderImpl_Surrogate_Companion_init_prog
      (initSurrJvmState [(0, .heapRef 0)] hp jh) =
    some .unit := by
  rfl

theorem surrogateCompanion_init_1_equiv (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$Companion" []] }
    Jvm.runJvm surrHooks 10 SessionValueHolderImpl_Surrogate_Companion_init_1_prog
      (initSurrJvmState [(0, .heapRef 0), (1, .null)] hp jh) =
    some .unit := by
  rfl

theorem surrogateCompanion_serializer_equiv (serId : Nat) (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes surrHooks2 20 SessionValueHolderImpl_Surrogate_Companion_serializer_prog
        (initSurrJvmState [(0, .heapRef 0), (1, .ext (.kSer (.typeParam serId)))] hp jh) =
        some (.heapRef 1, endSt) ∧
      surrField? endSt.jvmHeap 1 "typeSerial0" = some (.ext (.kSer (.typeParam serId))) ∧
      surrField? endSt.jvmHeap 1 "descriptor" = some (.heapRef 2) ∧
      lookupDescMeta endSt.heap 2 = some expectedSurrogateDescMeta := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-! ### 4. `SessionValueHolderImpl$Surrogate$$serializer` (11 methods) -/

theorem surrogateSerializer_init_equiv (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$$serializer" []] }
    ∃ endSt,
      Jvm.runJvmRes surrBaseHooks 40 SessionValueHolderImpl_Surrogate__serializer_init_prog
        (initSurrJvmState [(0, .heapRef 0)] hp jh) =
        some (.unit, endSt) ∧
      surrField? endSt.jvmHeap 0 "descriptor" = some (.heapRef 1) ∧
      lookupDescMeta endSt.heap 1 = some expectedSurrogateDescMeta := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem surrogateSerializer_init_1_equiv (serId : Nat) (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$$serializer" []] }
    ∃ endSt,
      Jvm.runJvmRes surrHooks 20 SessionValueHolderImpl_Surrogate__serializer_init_1_prog
        (initSurrJvmState [(0, .heapRef 0), (1, .ext (.kSer (.typeParam serId)))] hp jh) =
        some (.unit, endSt) ∧
      surrField? endSt.jvmHeap 0 "typeSerial0" = some (.ext (.kSer (.typeParam serId))) ∧
      surrField? endSt.jvmHeap 0 "descriptor" = some (.heapRef 1) ∧
      lookupDescMeta endSt.heap 1 = some expectedSurrogateDescMeta := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem surrogateSerializer_getDescriptor_equiv (descAddr serId : Nat) (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSerializerObj descAddr serId] }
    Jvm.runJvm surrBaseHooks 10 SessionValueHolderImpl_Surrogate__serializer_getDescriptor_prog
      (initSurrJvmState [(0, .heapRef 0)] hp jh) =
    some (.heapRef descAddr) := by
  rfl

theorem surrogateSerializer_getTypeSerial0_equiv (descAddr serId : Nat) (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSerializerObj descAddr serId] }
    Jvm.runJvm surrBaseHooks 10 SessionValueHolderImpl_Surrogate__serializer_getTypeSerial0_prog
      (initSurrJvmState [(0, .heapRef 0)] hp jh) =
    some (.ext (.kSer (.typeParam serId))) := by
  rfl

theorem surrogateSerializer_typeParametersSerializers_equiv (descAddr serId : Nat) (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSerializerObj descAddr serId] }
    ∃ endSt,
      Jvm.runJvmRes surrBaseHooks 20
        SessionValueHolderImpl_Surrogate__serializer_typeParametersSerializers_prog
        (initSurrJvmState [(0, .heapRef 0)] hp jh) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.kSer (.typeParam serId))]) := by
  exact ⟨_, rfl, rfl⟩

theorem surrogateSerializer_childSerializers_equiv (descAddr serId : Nat) (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSerializerObj descAddr serId] }
    ∃ endSt,
      Jvm.runJvmRes surrBaseHooks 40
        SessionValueHolderImpl_Surrogate__serializer_childSerializers_prog
        (initSurrJvmState [(0, .heapRef 0)] hp jh) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.kSer .uuidSer),
            .ext (.kSer (.sessionValueSer (.typeParam serId))),
            .ext (.kSer .uuidSer),
            .ext (.kSer (.nullableSer (.sessionValueSer (.typeParam serId))))]) := by
  exact ⟨_, rfl, rfl⟩

theorem surrogateSerializer_serialize_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat))
    (encId serId : Nat) (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt :=
      { objects := #[mkSerializerObj 1 serId, mkPluginDescObj, mkSurrogateObj ub uv lid lv] }
    ∃ endSt,
      Jvm.runJvmRes surrHooks 30 SessionValueHolderImpl_Surrogate__serializer_serialize_prog
        (initSurrJvmState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 2)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encBegunDesc = some 1 ∧
      endSt.heap.encEndedDesc = some 1 ∧
      endSt.heap.encodedElems =
        hp.encodedElems ++ expectedSurrogateEncodedElems 1 serId ub lid uv lv := by
  cases lv <;> refine ⟨_, rfl, rfl, rfl, ?_⟩ <;> simp [expectedSurrogateEncodedElems, List.append_assoc] <;> rfl

theorem surrogateSerializer_serialize_1_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat))
    (encId serId : Nat) (hp : SurrHeap) :
    let jh : Jvm.JvmHeap SurrExt :=
      { objects := #[mkSerializerObj 1 serId, mkPluginDescObj, mkSurrogateObj ub uv lid lv] }
    ∃ endSt,
      Jvm.runJvmRes surrHooks2 20 SessionValueHolderImpl_Surrogate__serializer_serialize_1_prog
        (initSurrJvmState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 2)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encBegunDesc = some 1 ∧
      endSt.heap.encEndedDesc = some 1 ∧
      endSt.heap.encodedElems =
        hp.encodedElems ++ expectedSurrogateEncodedElems 1 serId ub lid uv lv := by
  cases lv <;> refine ⟨_, rfl, rfl, rfl, ?_⟩ <;> simp [expectedSurrogateEncodedElems, List.append_assoc] <;> rfl

theorem surrogateSerializer_deserialize_sequential_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat))
    (decId serId : Nat) (hp : SurrHeap) :
    let hp' : SurrHeap :=
      { hp with decodeSeq := true, decField0 := ub, decField1 := uv, decField2 := lid, decField3 := lv }
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSerializerObj 1 serId, mkPluginDescObj] }
    ∃ endSt,
      Jvm.runJvmRes surrHooks 120 SessionValueHolderImpl_Surrogate__serializer_deserialize_prog
        (initSurrJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp' jh) =
        some (.heapRef 2, endSt) ∧
      endSt.heap.decBegunDesc = some 1 ∧
      endSt.heap.decEndedDesc = some 1 ∧
      surrField? endSt.jvmHeap 2 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid ub)) ∧
      surrField? endSt.jvmHeap 2 "upstreamSessionValue" = some (.ext (.sv uv)) ∧
      surrField? endSt.jvmHeap 2 "localSessionId" = some (.ext (.uuid lid)) ∧
      surrField? endSt.jvmHeap 2 "localSessionValue" = some (optSvToSurrVal lv) := by
  cases lv <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem surrogateSerializer_deserialize_indexed_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat))
    (decId serId : Nat) (hp : SurrHeap) :
    let hp' : SurrHeap :=
      { hp with
        decodeSeq := false
        decIndices := [0, 1, 2, 3, 4294967295]
        decField0 := ub, decField1 := uv, decField2 := lid, decField3 := lv }
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSerializerObj 1 serId, mkPluginDescObj] }
    ∃ endSt,
      Jvm.runJvmRes surrHooks 200 SessionValueHolderImpl_Surrogate__serializer_deserialize_prog
        (initSurrJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp' jh) =
        some (.heapRef 2, endSt) ∧
      endSt.heap.decBegunDesc = some 1 ∧
      endSt.heap.decEndedDesc = some 1 ∧
      surrField? endSt.jvmHeap 2 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid ub)) ∧
      surrField? endSt.jvmHeap 2 "upstreamSessionValue" = some (.ext (.sv uv)) ∧
      surrField? endSt.jvmHeap 2 "localSessionId" = some (.ext (.uuid lid)) ∧
      surrField? endSt.jvmHeap 2 "localSessionValue" = some (optSvToSurrVal lv) := by
  cases lv <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem surrogateSerializer_deserialize_unknownField_traps
    (decId serId : Nat) (hp : SurrHeap) :
    let hp' : SurrHeap := { hp with decodeSeq := false, decIndices := [4] }
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSerializerObj 1 serId, mkPluginDescObj] }
    Jvm.runJvmRes surrHooks 100 SessionValueHolderImpl_Surrogate__serializer_deserialize_prog
      (initSurrJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp' jh) = none := by
  rfl

theorem surrogateSerializer_deserialize_1_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat))
    (decId serId : Nat) (hp : SurrHeap) :
    let hp' : SurrHeap :=
      { hp with decodeSeq := true, decField0 := ub, decField1 := uv, decField2 := lid, decField3 := lv }
    let jh : Jvm.JvmHeap SurrExt := { objects := #[mkSerializerObj 1 serId, mkPluginDescObj] }
    ∃ endSt,
      Jvm.runJvmRes surrHooks2 20 SessionValueHolderImpl_Surrogate__serializer_deserialize_1_prog
        (initSurrJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp' jh) =
        some (.heapRef 2, endSt) ∧
      endSt.heap.decBegunDesc = some 1 ∧
      endSt.heap.decEndedDesc = some 1 ∧
      surrField? endSt.jvmHeap 2 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid ub)) ∧
      surrField? endSt.jvmHeap 2 "upstreamSessionValue" = some (.ext (.sv uv)) ∧
      surrField? endSt.jvmHeap 2 "localSessionId" = some (.ext (.uuid lid)) ∧
      surrField? endSt.jvmHeap 2 "localSessionValue" = some (optSvToSurrVal lv) := by
  cases lv <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- End-to-end round-trip theorem for `SessionValueHolderImpl$Surrogate$$serializer`:
serializing any `Surrogate(ub, uv, lid, lv)` via `serialize` emits the 4 encoded fields in index
order, and decoding those fields via `deserialize` reconstructs a `Surrogate` with identical fields. -/
theorem surrogateSerializer_roundtrip_equiv
    (ub lid : Uuid) (uv : SessionValue Nat) (lv : Option (SessionValue Nat))
    (encId decId serId : Nat) (hp : SurrHeap) :
    let hp0 : SurrHeap := { hp with encodedElems := [] }
    let jh : Jvm.JvmHeap SurrExt :=
      { objects := #[mkSerializerObj 1 serId, mkPluginDescObj, mkSurrogateObj ub uv lid lv] }
    ∃ midSt endSt,
      Jvm.runJvmRes surrHooks 30 SessionValueHolderImpl_Surrogate__serializer_serialize_prog
        (initSurrJvmState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 2)] hp0 jh) =
        some (.unit, midSt) ∧
      midSt.heap.encodedElems = expectedSurrogateEncodedElems 1 serId ub lid uv lv ∧
      let decHp : SurrHeap :=
        { midSt.heap with
          decodeSeq := false
          decIndices := [0, 1, 2, 3, 4294967295]
          decField0 := ub, decField1 := uv, decField2 := lid, decField3 := lv }
      Jvm.runJvmRes surrHooks 200 SessionValueHolderImpl_Surrogate__serializer_deserialize_prog
        (initSurrJvmState [(0, .heapRef 0), (1, .ext (.decoder decId))] decHp midSt.jvmHeap) =
        some (.heapRef 3, endSt) ∧
      surrField? endSt.jvmHeap 3 "upstreamSessionIdBeforeLocalSession" = some (.ext (.uuid ub)) ∧
      surrField? endSt.jvmHeap 3 "upstreamSessionValue" = some (.ext (.sv uv)) ∧
      surrField? endSt.jvmHeap 3 "localSessionId" = some (.ext (.uuid lid)) ∧
      surrField? endSt.jvmHeap 3 "localSessionValue" = some (optSvToSurrVal lv) := by
  cases lv <;> exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem surrogateSerializer_clinit_equiv (hp : SurrHeap) :
    ∃ endSt,
      Jvm.runJvmRes surrBaseHooks 10 SessionValueHolderImpl_Surrogate__serializer_clinit_prog
        (initSurrJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic?
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$$serializer" "$stable" =
        some (.i32 8) := by
  exact ⟨_, rfl, rfl⟩

end SessionValue.KotlinJvmVerification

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
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiCells.KotlinJvmVerification

open UiCells.KotlinJvmBytecode

set_option maxRecDepth 8000

/-! ### Shared packed-offset & bitvector helpers -/

def hhsPackIntOffset (x y : UInt32) : UInt64 :=
  (x.toUInt64 <<< 32) ||| y.toUInt64

def hhsIntOffsetX (packed : UInt64) : UInt32 :=
  (packed >>> 32).toUInt32

def hhsIntOffsetY (packed : UInt64) : UInt32 :=
  packed.toUInt32

def hhsPackOffset (x y : Float32) : UInt64 :=
  (x.toBits.toUInt64 <<< 32) ||| y.toBits.toUInt64

def hhsOffsetX (packed : UInt64) : Float32 :=
  Float32.ofBits (packed >>> 32).toUInt32

def hhsOffsetY (packed : UInt64) : Float32 :=
  Float32.ofBits packed.toUInt32

def hhsOffsetTimes (packed : UInt64) (s : Float32) : UInt64 :=
  hhsPackOffset (hhsOffsetX packed * s) (hhsOffsetY packed * s)

def hhsOffsetPlus (a b : UInt64) : UInt64 :=
  hhsPackOffset (hhsOffsetX a + hhsOffsetX b) (hhsOffsetY a + hhsOffsetY b)

def hhsMinI32 (a b : UInt32) : UInt32 :=
  if a.toBitVec.slt b.toBitVec then a else b

def hhsMaxI32 (a b : UInt32) : UInt32 :=
  if a.toBitVec.slt b.toBitVec then b else a

private theorem hhs_signExtend_u32_shl32 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64 =
      a.toUInt64 <<< 32 := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 : (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64).toBitVec =
      BitVec.signExtend 64 a.toBitVec <<< (32 : Nat) := by rfl
  have h2 : (a.toUInt64 <<< 32).toBitVec = BitVec.setWidth 64 a.toBitVec <<< (32 : Nat) := by rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp [BitVec.getElem_shiftLeft, hlt]
  · have hlt2 : i - 32 < 32 := by omega
    simp [BitVec.getElem_shiftLeft, BitVec.getElem_signExtend, BitVec.getElem_setWidth, hlt, hlt2]

private theorem hhs_signExtend_u32_and_low32 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) &&& 4294967295 = a.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 : (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) &&& 4294967295).toBitVec =
      BitVec.signExtend 64 a.toBitVec &&& BitVec.setWidth 64 (BitVec.allOnes 32) := by rfl
  have h2 : a.toUInt64.toBitVec = BitVec.setWidth 64 a.toBitVec := by rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp only [BitVec.getElem_and, BitVec.getElem_signExtend, BitVec.getElem_setWidth,
      BitVec.getLsbD_eq_getElem hlt, BitVec.getElem_allOnes, hlt, ↓reduceDIte, Bool.and_true]
  · have hge : 32 ≤ i := Nat.le_of_not_lt hlt
    simp only [BitVec.getElem_and, BitVec.getElem_signExtend, BitVec.getElem_setWidth,
      BitVec.getLsbD_allOnes, hlt, ↓reduceDIte, decide_false, Bool.and_false]
    exact (BitVec.getLsbD_of_ge a.toBitVec i hge).symm

private theorem hhs_u64_and_low32_toUInt32 (a : UInt64) :
    (a &&& 4294967295).toUInt32 = a.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  have h1 : (a &&& 4294967295).toUInt32.toBitVec =
      BitVec.setWidth 32 (a.toBitVec &&& BitVec.setWidth 64 (BitVec.allOnes 32)) := rfl
  have h2 : a.toUInt32.toBitVec = BitVec.setWidth 32 a.toBitVec := rfl
  rw [h1, h2]
  ext i hi
  have h64 : i < 64 := by omega
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, hi, h64, decide_true, Bool.and_true]

private theorem hhs_sshiftRight32_toUInt32 (x : UInt64) :
    (UInt64.ofBitVec (x.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 =
      (x >>> 32).toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  have h1 : (UInt64.ofBitVec (x.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32.toBitVec =
      BitVec.setWidth 32 (x.toBitVec.sshiftRight 32) := rfl
  have h2 : (x >>> 32).toUInt32.toBitVec = BitVec.setWidth 32 (x.toBitVec >>> (32 : Nat)) := rfl
  rw [h1, h2]
  ext i hi
  have hlt : 32 + i < 64 := by omega
  have h64 : ¬(64 ≤ i) := by omega
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight,
    hlt, h64, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]

private theorem hhs_add_one_sub_one (c : UInt32) :
    c + 1 + (4294967295 : UInt32) = c := by
  have h : (1 : UInt32) + (4294967295 : UInt32) = 0 := rfl
  rw [UInt32.add_assoc, h, UInt32.add_zero]

private def getFieldAt? {Ext : Type} (jh : Jvm.JvmHeap Ext) (addr : Nat) (field : String) :
    Option (Jvm.JvmVal Ext) :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

private def setFieldAt {Ext : Type} (jh : Jvm.JvmHeap Ext) (addr : Nat) (field : String)
    (v : Jvm.JvmVal Ext) : Jvm.JvmHeap Ext :=
  match jh.get? addr with
  | some (.instance cls fields) =>
    let fields' := (field, v) :: fields.filter (fun (k, _) => k != field)
    jh.set addr (.instance cls fields')
  | _ => jh

/-! ============================================================================
    PART A: `MutableSelectionStateHolderImpl` + `$Companion` + `$Serializer`
            + `$Serializer$special$$inlined$SurrogatingSerializer$default$1`
            + `$Surrogate` + `$Surrogate$$serializer` + `$Surrogate$Companion`
            (47 programs)
    ============================================================================ -/

inductive HolderExt where
  | sessionVal (id : Nat)
  | mutableState (slotId : Nat)
  | kSerializer (id : Nat)
  | serialDescriptor (name : String)
  | encoder (id : Nat)
  | compositeEncoder (id : Nat) (descName : String)
  | decoder (id : Nat)
  | compositeDecoder (id : Nat) (descName : String)
  | lazyThreadSafetyMode (name : String)
  | lazyPub (target : String) (serId : Nat)
  | fn0 (target : String)
  | fn1Ref (id : Nat)
  | companion (cls : String)
  | thrownEx (id : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev HolderVal := Jvm.JvmVal HolderExt

structure HolderHeap where
  mutableStates : List (Nat × HolderVal) := []
  nextMutableStateId : Nat := 0
  sessionValHash : Nat → UInt32 := fun id => UInt32.ofNat (id * 31 + 7)
  sessionValToString : Nat → String := fun id => "SessionValue#" ++ toString id
  serSerializeCalls : List (Nat × HolderVal × HolderVal) := []
  serDeserializeResult : HolderVal := .ext (.sessionVal 0)
  fn1Result : Nat → HolderVal → HolderVal := fun _ v => v
  fn1Calls : List (Nat × HolderVal) := []
  encodedElements : List (Nat × String × UInt32 × HolderVal × HolderVal) := []
  endedEncoders : List (Nat × String) := []
  decodeSequentially : Bool := true
  decodeIndices : List UInt32 := [0, 4294967295]
  decodedSessionValId : Nat := 0
  endedDecoders : List (Nat × String) := []
  lastUnknownFieldIdx : Option UInt32 := none
  descriptorElements : List (String × Bool) := []

abbrev HolderState := Jvm.JvmState HolderExt HolderHeap

def initHolderState (slots : List (Nat × HolderVal))
    (hp : HolderHeap := {}) (jh : Jvm.JvmHeap HolderExt := {}) : HolderState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def holderSetMutableState (hp : HolderHeap) (slotId : Nat) (v : HolderVal) : HolderHeap :=
  { hp with mutableStates := (slotId, v) :: hp.mutableStates.filter (fun (k, _) => k != slotId) }

def holderGetMutableState? (hp : HolderHeap) (slotId : Nat) : Option HolderVal :=
  hp.mutableStates.lookup slotId

def holderBeqExt : HolderExt → HolderExt → Bool
  | .sessionVal a, .sessionVal b => a == b
  | _, _ => false

def holderCheckExtType (cls : String) : HolderExt → Bool
  | .sessionVal _ => cls == "com/alexvanyo/composelife/sessionvalue/SessionValue"
  | .mutableState _ =>
    cls == "androidx/compose/runtime/State" || cls == "androidx/compose/runtime/MutableState"
  | .kSerializer _ =>
    cls == "kotlinx/serialization/KSerializer" ||
      cls == "kotlinx/serialization/SerializationStrategy" ||
      cls == "kotlinx/serialization/DeserializationStrategy"
  | .serialDescriptor _ => cls == "kotlinx/serialization/descriptors/SerialDescriptor"
  | .lazyPub _ _ => cls == "kotlin/Lazy"
  | .fn1Ref _ => cls == "kotlin/jvm/functions/Function1"
  | .fn0 _ => cls == "kotlin/jvm/functions/Function0"
  | _ => false

def holderHooks : Jvm.JvmHooks HolderExt HolderHeap where
  beqExt := holderBeqExt
  formatConcatArgExt _jh hp v :=
    match v with
    | .ext (.sessionVal svId) => some (hp.sessionValToString svId)
    | _ => none
  isSubtypeOf subCls supCls :=
    match subCls, supCls with
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer",
        "kotlinx/serialization/KSerializer" => true
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer$special$$inlined$SurrogatingSerializer$default$1",
        "kotlinx/serialization/KSerializer" => true
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate$$serializer",
        "kotlinx/serialization/internal/GeneratedSerializer" => true
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate$$serializer",
        "kotlinx/serialization/KSerializer" => true
    | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor",
        "kotlinx/serialization/descriptors/SerialDescriptor" => true
    | _, _ => Jvm.defaultIsSubtypeOf subCls supCls
  checkInstanceOf := Jvm.defaultCheckInstanceOf holderCheckExtType
  checkCast := Jvm.defaultCheckCast (fun cls e => if holderCheckExtType cls e then some (.ext e) else none)
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  resolveStatic _st cls field _desc :=
    match cls, field with
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "Companion" =>
      some (.ext (.companion "SessionValue"))
    | "com/alexvanyo/composelife/ui/cells/SelectionState", "Companion" =>
      some (.ext (.companion "SelectionState"))
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer$1", "INSTANCE" =>
      some (.ext (.fn1Ref 1))
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer$2", "INSTANCE" =>
      some (.ext (.fn1Ref 2))
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate", "Companion" =>
      some (.ext (.companion "Surrogate"))
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate$$serializer", "INSTANCE" =>
      some (.ext (.kSerializer 100))
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate$$serializer", "descriptor" =>
      some (.ext (.serialDescriptor "MutableSelectionStateHolderImpl"))
    | "kotlin/LazyThreadSafetyMode", "PUBLICATION" =>
      some (.ext (.lazyThreadSafetyMode "PUBLICATION"))
    | _, _ => none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "kotlinx/serialization/UnknownFieldException", "<init>", "(I)V",
        idxVal :: .heapRef _addr :: rest =>
      match idxVal.asI32? with
      | some idx =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastUnknownFieldIdx := some idx } })
      | none => .inr none
    | "kotlinx/serialization/internal/GeneratedSerializer", "typeParametersSerializers",
        "()[Lkotlinx/serialization/KSerializer;", recv :: rest =>
      if recv.isRef && !recv.isNull then
        let (arrAddr, h') := st.jvmHeap.alloc (.objArray "kotlinx/serialization/KSerializer" #[])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef arrAddr :: rest, jvmHeap := h' })
      else .inr none
    | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor", "<init>",
        "(Ljava/lang/String;Lkotlinx/serialization/internal/GeneratedSerializer;I)V",
        cntVal :: serVal :: .str name :: .heapRef addr :: rest =>
      match cntVal.asI32? with
      | some cnt =>
        let h1 := setFieldAt st.jvmHeap addr "serialName" (.str name)
        let h2 := setFieldAt h1 addr "generatedSerializer" serVal
        let h3 := setFieldAt h2 addr "elementsCount" (.i32 cnt)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl", "<init>",
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
        svVal :: .heapRef addr :: rest =>
      let slotId := st.heap.nextMutableStateId
      let hp' := { holderSetMutableState st.heap slotId svVal with nextMutableStateId := slotId + 1 }
      let h' := setFieldAt st.jvmHeap addr "selectionSessionState$delegate" (.ext (.mutableState slotId))
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h', heap := hp' })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl", "<init>",
        "(Lcom/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate;)V",
        .heapRef surAddr :: .heapRef addr :: rest =>
      match getFieldAt? st.jvmHeap surAddr "selectionSessionState" with
      | some svVal =>
        let slotId := st.heap.nextMutableStateId
        let hp' := { holderSetMutableState st.heap slotId svVal with nextMutableStateId := slotId + 1 }
        let h' := setFieldAt st.jvmHeap addr "selectionSessionState$delegate" (.ext (.mutableState slotId))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h', heap := hp' })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl", "getSurrogate",
        "()Lcom/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate;",
        .heapRef addr :: rest =>
      match getFieldAt? st.jvmHeap addr "selectionSessionState$delegate" with
      | some (.ext (.mutableState slotId)) =>
        match holderGetMutableState? st.heap slotId with
        | some svVal =>
          let (surAddr, h') := st.jvmHeap.alloc
            (.instance "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate"
              [("selectionSessionState", svVal)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef surAddr :: rest, jvmHeap := h' })
        | none => .inr none
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Companion", "<init>", "()V",
        .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        .null :: .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer", "<init>", "()V",
        .heapRef addr :: rest =>
      let h' := setFieldAt st.jvmHeap addr "$$delegate_0" (.ext (.kSerializer 101))
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer$special$$inlined$SurrogatingSerializer$default$1",
        "<init>",
        "(Ljava/lang/String;Lkotlinx/serialization/KSerializer;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)V",
        toSur :: fromSur :: surSer :: .str name :: .heapRef addr :: rest =>
      let h1 := setFieldAt st.jvmHeap addr "$surrogateSerializer" surSer
      let h2 := setFieldAt h1 addr "$convertFromSurrogate" fromSur
      let h3 := setFieldAt h2 addr "$convertToSurrogate" toSur
      let h4 := setFieldAt h3 addr "descriptor" (.ext (.serialDescriptor name))
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h4 })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate", "<init>",
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
        svVal :: .heapRef addr :: rest =>
      let h' := setFieldAt st.jvmHeap addr "selectionSessionState" svVal
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate", "<init>",
        "(ILcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V",
        .null :: svVal :: seenVal :: .heapRef addr :: rest =>
      match seenVal.asI32? with
      | some seen =>
        if (seen &&& 1) == 1 then
          let h' := setFieldAt st.jvmHeap addr "selectionSessionState" svVal
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | none => .inr none
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate$$serializer", "<init>", "()V",
        .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate$Companion", "<init>", "()V",
        .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        .null :: .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/SnapshotStateKt", "mutableStateOf$default",
        "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;",
        .null :: maskVal :: _policy :: initVal :: rest =>
      match maskVal.asI32? with
      | some _ =>
        let slotId := st.heap.nextMutableStateId
        let hp' := { holderSetMutableState st.heap slotId initVal with nextMutableStateId := slotId + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableState slotId) :: rest, heap := hp' })
      | none => .inr none
    | "kotlinx/serialization/descriptors/SerialDescriptorsKt", "SerialDescriptor",
        "(Ljava/lang/String;Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/descriptors/SerialDescriptor;",
        .ext (.serialDescriptor _orig) :: .str name :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.serialDescriptor name) :: rest })
    | "kotlinx/serialization/internal/PluginExceptionsKt", "throwMissingFieldException",
        "(IILkotlinx/serialization/descriptors/SerialDescriptor;)V",
        _desc :: _req :: _seen :: _rest =>
      .inr none
    | "kotlin/LazyKt", "lazy",
        "(Lkotlin/LazyThreadSafetyMode;Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
        .ext (.fn0 target) :: .ext (.lazyThreadSafetyMode "PUBLICATION") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lazyPub target 200) :: rest })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate",
        "access$get$childSerializers$cp", "()[Lkotlin/Lazy;", rest =>
      match st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate"
          "$childSerializers" with
      | some arrVal => .inl (some { st with pc := st.pc + 1, stack := arrVal :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate",
        "write$Self$ComposeLife_ui_cells",
        "(Lcom/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        .ext (.serialDescriptor descName) :: .ext (.compositeEncoder encId _) :: .heapRef surAddr :: rest =>
      match getFieldAt? st.jvmHeap surAddr "selectionSessionState" with
      | some svVal =>
        let hp' := { st.heap with
          encodedElements := (encId, descName, 0, .ext (.kSerializer 200), svVal) :: st.heap.encodedElements }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate",
        "getSelectionSessionState", "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;",
        .heapRef addr :: rest =>
      match getFieldAt? st.jvmHeap addr "selectionSessionState" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate",
        "copy",
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lcom/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate;",
        svVal :: .heapRef _addr :: rest =>
      let (newAddr, h') := st.jvmHeap.alloc
        (.instance "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate"
          [("selectionSessionState", svVal)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl",
        "getSelectionSessionState", "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;",
        .heapRef addr :: rest =>
      match getFieldAt? st.jvmHeap addr "selectionSessionState$delegate" with
      | some (.ext (.mutableState slotId)) =>
        match holderGetMutableState? st.heap slotId with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "hashCode", "()I",
        .ext (.sessionVal svId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.sessionValHash svId) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue$Companion", "serializer",
        "(Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;",
        .ext (.kSerializer innerId) :: .ext (.companion "SessionValue") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kSerializer (innerId + 1000)) :: rest })
    | "com/alexvanyo/composelife/ui/cells/SelectionState$Companion", "serializer",
        "()Lkotlinx/serialization/KSerializer;",
        .ext (.companion "SelectionState") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kSerializer 7) :: rest })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate$Companion",
        "serializer", "()Lkotlinx/serialization/KSerializer;",
        .ext (.companion "Surrogate") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kSerializer 100) :: rest })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate$$serializer",
        "getDescriptor", "()Lkotlinx/serialization/descriptors/SerialDescriptor;",
        .ext (.kSerializer 100) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.serialDescriptor "MutableSelectionStateHolderImpl") :: rest })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate$$serializer",
        "serialize",
        "(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate;)V",
        valObj :: encObj :: .heapRef _serAddr :: rest =>
      let hp' := { st.heap with serSerializeCalls := (100, encObj, valObj) :: st.heap.serSerializeCalls }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate$$serializer",
        "deserialize",
        "(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate;",
        _decObj :: .heapRef _serAddr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.serDeserializeResult :: rest })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer",
        "serialize",
        "(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl;)V",
        valObj :: encObj :: .heapRef _serAddr :: rest =>
      let hp' := { st.heap with serSerializeCalls := (101, encObj, valObj) :: st.heap.serSerializeCalls }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer",
        "deserialize",
        "(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl;",
        _decObj :: .heapRef _serAddr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.serDeserializeResult :: rest })
    | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor", "addElement",
        "(Ljava/lang/String;Z)V",
        optVal :: .str elemName :: .heapRef _addr :: rest =>
      match optVal.asI32? with
      | some opt =>
        let hp' := { st.heap with descriptorElements := st.heap.descriptorElements ++ [(elemName, opt != 0)] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/State", "getValue", "()Ljava/lang/Object;",
        .ext (.mutableState slotId) :: rest =>
      match holderGetMutableState? st.heap slotId with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "androidx/compose/runtime/MutableState", "setValue", "(Ljava/lang/Object;)V",
        v :: .ext (.mutableState slotId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := holderSetMutableState st.heap slotId v })
    | "kotlinx/serialization/KSerializer", "getDescriptor", "()Lkotlinx/serialization/descriptors/SerialDescriptor;",
        .ext (.kSerializer sid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.serialDescriptor ("Ser#" ++ toString sid)) :: rest })
    | "kotlinx/serialization/KSerializer", "getDescriptor", "()Lkotlinx/serialization/descriptors/SerialDescriptor;",
        .heapRef addr :: rest =>
      match getFieldAt? st.jvmHeap addr "descriptor" with
      | some d => .inl (some { st with pc := st.pc + 1, stack := d :: rest })
      | none => .inr none
    | "kotlinx/serialization/KSerializer", "serialize",
        "(Lkotlinx/serialization/encoding/Encoder;Ljava/lang/Object;)V",
        valObj :: encObj :: .ext (.kSerializer sid) :: rest =>
      let hp' := { st.heap with serSerializeCalls := (sid, encObj, valObj) :: st.heap.serSerializeCalls }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "kotlinx/serialization/KSerializer", "deserialize",
        "(Lkotlinx/serialization/encoding/Decoder;)Ljava/lang/Object;",
        _decObj :: .ext (.kSerializer _sid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.serDeserializeResult :: rest })
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        arg :: .ext (.fn1Ref fid) :: rest =>
      let hp' := { st.heap with fn1Calls := st.heap.fn1Calls ++ [(fid, arg)] }
      .inl (some { st with pc := st.pc + 1, stack := st.heap.fn1Result fid arg :: rest, heap := hp' })
    | "kotlin/Lazy", "getValue", "()Ljava/lang/Object;",
        .ext (.lazyPub _ serId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kSerializer serId) :: rest })
    | "kotlinx/serialization/encoding/Encoder", "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeEncoder;",
        .ext (.serialDescriptor descName) :: .ext (.encoder eid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.compositeEncoder eid descName) :: rest })
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/SerializationStrategy;Ljava/lang/Object;)V",
        valObj :: serObj :: idxVal :: .ext (.serialDescriptor descName) :: .ext (.compositeEncoder eid _) :: rest =>
      match idxVal.asI32? with
      | some idx =>
        let hp' := { st.heap with
          encodedElements := (eid, descName, idx, serObj, valObj) :: st.heap.encodedElements }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "endStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        .ext (.serialDescriptor descName) :: .ext (.compositeEncoder eid _) :: rest =>
      let hp' := { st.heap with endedEncoders := (eid, descName) :: st.heap.endedEncoders }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "kotlinx/serialization/encoding/Decoder", "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeDecoder;",
        .ext (.serialDescriptor descName) :: .ext (.decoder did) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.compositeDecoder did descName) :: rest })
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeSequentially", "()Z",
        .ext (.compositeDecoder _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.decodeSequentially :: rest })
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeElementIndex",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)I",
        .ext (.serialDescriptor _) :: .ext (.compositeDecoder _ _) :: rest =>
      match st.heap.decodeIndices with
      | idx :: more =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 idx :: rest, heap := { st.heap with decodeIndices := more } })
      | [] =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 4294967295 :: rest })
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/DeserializationStrategy;Ljava/lang/Object;)Ljava/lang/Object;",
        _prev :: _ser :: _idx :: .ext (.serialDescriptor _) :: .ext (.compositeDecoder _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.sessionVal st.heap.decodedSessionValId) :: rest })
    | "kotlinx/serialization/encoding/CompositeDecoder", "endStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        .ext (.serialDescriptor descName) :: .ext (.compositeDecoder did _) :: rest =>
      let hp' := { st.heap with endedDecoders := (did, descName) :: st.heap.endedDecoders }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _, _ => .inr none
  stepInvokeDynamic st bsm name desc :=
    match bsm, desc, st.stack with
    | "LambdaMetafactory", "()Lkotlin/jvm/functions/Function0;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 name) :: rest })
    | _, _, _ => .inr none

local instance : Jvm.HasDefaultIsZero holderHooks := ⟨rfl⟩

/-! ### 1. `MutableSelectionStateHolderImpl` & `$Companion` (11 programs) -/

theorem mutableSelectionStateHolderImpl_init_equiv (svId : Nat) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl" []] }
    ∃ endSt,
      Jvm.runJvmRes holderHooks 25 MutableSelectionStateHolderImpl_init_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.sessionVal svId))] {} jh) =
        some (.unit, endSt) ∧
      getFieldAt? endSt.jvmHeap 0 "selectionSessionState$delegate" = some (.ext (.mutableState 0)) ∧
      holderGetMutableState? endSt.heap 0 = some (.ext (.sessionVal svId)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem mutableSelectionStateHolderImpl_init_1_and_init_2_equiv (svId : Nat) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl" [],
          .instance "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate"
            [("selectionSessionState", .ext (.sessionVal svId))]] }
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_init_1_prog
        (initHolderState [(0, .heapRef 0), (1, .heapRef 1)] {} jh) =
        some (.unit, endSt) ∧
      getFieldAt? endSt.jvmHeap 0 "selectionSessionState$delegate" = some (.ext (.mutableState 0)) ∧
      holderGetMutableState? endSt.heap 0 = some (.ext (.sessionVal svId))) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_init_2_prog
        (initHolderState [(0, .heapRef 0), (1, .heapRef 1), (2, .null)] {} jh) =
        some (.unit, endSt) ∧
      getFieldAt? endSt.jvmHeap 0 "selectionSessionState$delegate" = some (.ext (.mutableState 0)) ∧
      holderGetMutableState? endSt.heap 0 = some (.ext (.sessionVal svId))) := by
  constructor
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩

theorem mutableSelectionStateHolderImpl_get_set_surrogate_equiv (sv0 sv1 : Nat) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl"
            [("selectionSessionState$delegate", .ext (.mutableState 0))]] }
    let hp : HolderHeap := { mutableStates := [(0, .ext (.sessionVal sv0))], nextMutableStateId := 1 }
    (∃ endSt,
      Jvm.runJvmRes holderHooks 25 MutableSelectionStateHolderImpl_getSelectionSessionState_prog
        (initHolderState [(0, .heapRef 0)] hp jh) =
        some (.ext (.sessionVal sv0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 30 MutableSelectionStateHolderImpl_setSelectionSessionState_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.sessionVal sv1))] hp jh) =
        some (.unit, endSt) ∧
      holderGetMutableState? endSt.heap 0 = some (.ext (.sessionVal sv1))) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 20 MutableSelectionStateHolderImpl_getSurrogate_prog
        (initHolderState [(0, .heapRef 0)] hp jh) =
        some (.heapRef 1, endSt) ∧
      getFieldAt? endSt.jvmHeap 1 "selectionSessionState" = some (.ext (.sessionVal sv0))) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_access_getSurrogate_prog
        (initHolderState [(0, .heapRef 0)] hp jh) =
        some (.heapRef 1, endSt) ∧
      getFieldAt? endSt.jvmHeap 1 "selectionSessionState" = some (.ext (.sessionVal sv0))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · rfl

theorem mutableSelectionStateHolderImpl_clinit_and_companion_equiv :
    let jhComp : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Companion" []] }
    let jhSer : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer" []],
        statics := [("com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer", "INSTANCE",
          .heapRef 0)] }
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_clinit_prog
        (initHolderState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl" "Companion" =
        some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 10 MutableSelectionStateHolderImpl_Companion_init_prog
        (initHolderState [(0, .heapRef 0)] {} jhComp) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 10 MutableSelectionStateHolderImpl_Companion_init_1_prog
        (initHolderState [(0, .heapRef 0), (1, .null)] {} jhComp) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 10 MutableSelectionStateHolderImpl_Companion_serializer_prog
        (initHolderState [(0, .heapRef 0)] {} jhSer) = some (.heapRef 0, endSt)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · rfl
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step

/-! ### 2. `MutableSelectionStateHolderImpl$Serializer` & inlined `SurrogatingSerializer` (11 programs) -/

theorem mutableSelectionStateHolderImpl_serializer_init_and_clinit_equiv :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer" []] }
    (∃ endSt,
      Jvm.runJvmRes holderHooks 40 MutableSelectionStateHolderImpl_Serializer_init_prog
        (initHolderState [(0, .heapRef 0)] {} jh) = some (.unit, endSt) ∧
      getFieldAt? endSt.jvmHeap 0 "$$delegate_0" = some (.heapRef 1) ∧
      getFieldAt? endSt.jvmHeap 1 "descriptor" =
        some (.ext (.serialDescriptor "com.alexvanyo.composelife.ui.cells.MutableSelectionStateHolderImpl")) ∧
      getFieldAt? endSt.jvmHeap 1 "$surrogateSerializer" = some (.ext (.kSerializer 100)) ∧
      getFieldAt? endSt.jvmHeap 1 "$convertFromSurrogate" = some (.ext (.fn1Ref 2)) ∧
      getFieldAt? endSt.jvmHeap 1 "$convertToSurrogate" = some (.ext (.fn1Ref 1))) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_Serializer_clinit_prog
        (initHolderState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer"
        "INSTANCE" = some (.heapRef 0)) := by
  constructor
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · rfl

theorem mutableSelectionStateHolderImpl_serializer_methods_equiv (encId decId : Nat) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer"
            [("$$delegate_0", .ext (.kSerializer 55))],
          .instance "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl" []] }
    let hp : HolderHeap := { serDeserializeResult := .heapRef 1 }
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_Serializer_getDescriptor_prog
        (initHolderState [(0, .heapRef 0)] hp jh) =
        some (.ext (.serialDescriptor "Ser#55"), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 20 MutableSelectionStateHolderImpl_Serializer_serialize_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 1)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.serSerializeCalls = [(55, .ext (.encoder encId), .heapRef 1)]) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 20 MutableSelectionStateHolderImpl_Serializer_deserialize_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_Serializer_serialize_1_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 1)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.serSerializeCalls = [(101, .ext (.encoder encId), .heapRef 1)]) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_Serializer_deserialize_1_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef 1, endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · rfl
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · rfl
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step

theorem mutableSelectionStateHolderImpl_inlinedSurrogatingSerializer_equiv
    (serialName : String) (surSerId fromId toId encId decId : Nat) :
    let cls :=
      "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer$special$$inlined$SurrogatingSerializer$default$1"
    let jhInit : Jvm.JvmHeap HolderExt := { objects := #[.instance cls []] }
    let jhReady : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance cls [
          ("$surrogateSerializer", .ext (.kSerializer surSerId)),
          ("$convertFromSurrogate", .ext (.fn1Ref fromId)),
          ("$convertToSurrogate", .ext (.fn1Ref toId)),
          ("descriptor", .ext (.serialDescriptor serialName))]] }
    let hp : HolderHeap :=
      { serDeserializeResult := .ext (.sessionVal 11),
        fn1Result := fun fid _ => if fid == fromId then .ext (.sessionVal 22) else .ext (.sessionVal 33) }
    (∃ endSt,
      Jvm.runJvmRes holderHooks 30
        MutableSelectionStateHolderImpl_Serializer_special__inlined_SurrogatingSerializer_default_1_init_prog
        (initHolderState [(0, .heapRef 0), (1, .str serialName), (2, .ext (.kSerializer surSerId)),
          (3, .ext (.fn1Ref fromId)), (4, .ext (.fn1Ref toId))] {} jhInit) =
        some (.unit, endSt) ∧
      getFieldAt? endSt.jvmHeap 0 "$surrogateSerializer" = some (.ext (.kSerializer surSerId)) ∧
      getFieldAt? endSt.jvmHeap 0 "$convertFromSurrogate" = some (.ext (.fn1Ref fromId)) ∧
      getFieldAt? endSt.jvmHeap 0 "$convertToSurrogate" = some (.ext (.fn1Ref toId)) ∧
      getFieldAt? endSt.jvmHeap 0 "descriptor" = some (.ext (.serialDescriptor serialName))) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 10
        MutableSelectionStateHolderImpl_Serializer_special__inlined_SurrogatingSerializer_default_1_getDescriptor_prog
        (initHolderState [(0, .heapRef 0)] hp jhReady) =
        some (.ext (.serialDescriptor serialName), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 20
        MutableSelectionStateHolderImpl_Serializer_special__inlined_SurrogatingSerializer_default_1_deserialize_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.decoder decId))] hp jhReady) =
        some (.ext (.sessionVal 22), endSt) ∧
      endSt.heap.fn1Calls = [(fromId, .ext (.sessionVal 11))]) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 20
        MutableSelectionStateHolderImpl_Serializer_special__inlined_SurrogatingSerializer_default_1_serialize_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .ext (.sessionVal 44))] hp jhReady) =
        some (.unit, endSt) ∧
      endSt.heap.serSerializeCalls =
        [(surSerId, .ext (.encoder encId), if toId == fromId then .ext (.sessionVal 22) else .ext (.sessionVal 33))]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      simp only [beq_self_eq_true, ↓reduceIte]
      rfl
    · rfl
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · rfl

/-! ### 3. `MutableSelectionStateHolderImpl$Surrogate`, `$$serializer`, & `$Companion` (25 programs) -/

theorem surrogate_init_getters_copy_equiv (sv0 sv1 : Nat) (keepOld : Bool) :
    let surCls := "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate"
    let jhEmpty : Jvm.JvmHeap HolderExt := { objects := #[.instance surCls []] }
    let jh0 : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance surCls [("selectionSessionState", .ext (.sessionVal sv0))]] }
    let mask : UInt32 := if keepOld then 1 else 0
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_Surrogate_init_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.sessionVal sv0))] {} jhEmpty) =
        some (.unit, endSt) ∧
      getFieldAt? endSt.jvmHeap 0 "selectionSessionState" = some (.ext (.sessionVal sv0))) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 10 MutableSelectionStateHolderImpl_Surrogate_getSelectionSessionState_prog
        (initHolderState [(0, .heapRef 0)] {} jh0) = some (.ext (.sessionVal sv0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 10 MutableSelectionStateHolderImpl_Surrogate_component1_prog
        (initHolderState [(0, .heapRef 0)] {} jh0) = some (.ext (.sessionVal sv0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_Surrogate_copy_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.sessionVal sv1))] {} jh0) =
        some (.heapRef 1, endSt) ∧
      getFieldAt? endSt.jvmHeap 1 "selectionSessionState" = some (.ext (.sessionVal sv1))) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 20 MutableSelectionStateHolderImpl_Surrogate_copy_default_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.sessionVal sv1)), (2, .i32 mask), (3, .null)] {} jh0) =
        some (.heapRef 1, endSt) ∧
      getFieldAt? endSt.jvmHeap 1 "selectionSessionState" =
        some (.ext (.sessionVal (if keepOld then sv0 else sv1)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · rfl
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · rfl
  · cases keepOld
    · jvm_to_fast
      · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
        jvm_auto_step
      · rfl
    · jvm_to_fast
      · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
        jvm_auto_step
      · rfl

theorem surrogate_toString_hashCode_equals_equiv (sv0 : Nat) (hp : HolderHeap) :
    let surCls := "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate"
    let jhSame : Jvm.JvmHeap HolderExt :=
      { objects := #[
          .instance surCls [("selectionSessionState", .ext (.sessionVal sv0))],
          .instance "java/lang/Object" []] }
    let jhDistinct : Jvm.JvmHeap HolderExt :=
      { objects := #[
          .instance surCls [("selectionSessionState", .ext (.sessionVal 42))],
          .instance surCls [("selectionSessionState", .ext (.sessionVal 42))],
          .instance surCls [("selectionSessionState", .ext (.sessionVal 99))]] }
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_Surrogate_toString_prog
        (initHolderState [(0, .heapRef 0)] hp jhSame) =
        some (.str ("Surrogate(selectionSessionState=" ++ hp.sessionValToString sv0 ++ ")"), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_Surrogate_hashCode_prog
        (initHolderState [(0, .heapRef 0)] hp jhSame) =
        some (.i32 (hp.sessionValHash sv0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_Surrogate_equals_prog
        (initHolderState [(0, .heapRef 0), (1, .heapRef 0)] hp jhSame) = some (.i32 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_Surrogate_equals_prog
        (initHolderState [(0, .heapRef 0), (1, .null)] hp jhSame) = some (.i32 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_Surrogate_equals_prog
        (initHolderState [(0, .heapRef 0), (1, .heapRef 1)] hp jhSame) = some (.i32 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 30 MutableSelectionStateHolderImpl_Surrogate_equals_prog
        (initHolderState [(0, .heapRef 0), (1, .heapRef 1)] hp jhDistinct) = some (.i32 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 30 MutableSelectionStateHolderImpl_Surrogate_equals_prog
        (initHolderState [(0, .heapRef 0), (1, .heapRef 2)] hp jhDistinct) = some (.i32 0, endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step

theorem surrogate_serialization_helpers_and_clinit_equiv (svId encId : Nat) :
    let surCls := "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate"
    let jhWrite : Jvm.JvmHeap HolderExt :=
      { objects := #[
          .instance surCls [("selectionSessionState", .ext (.sessionVal svId))],
          .objArray "kotlin/Lazy" #[.ext (.lazyPub "anon" 200)]],
        statics := [(surCls, "$childSerializers", .heapRef 1)] }
    let jhInit1 : Jvm.JvmHeap HolderExt := { objects := #[.instance surCls []] }
    let throwMissing : Jvm.JvmThrowHook HolderExt HolderHeap := fun st instr =>
      match instr with
      | .invokestatic "kotlinx/serialization/internal/PluginExceptionsKt" "throwMissingFieldException" _ =>
        some (.ext (.thrownEx 404), st.jvmHeap, st.heap)
      | _ => none
    (∃ endSt,
      Jvm.runJvmRes holderHooks 25 MutableSelectionStateHolderImpl_Surrogate_write_Self_ComposeLife_ui_cells_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.compositeEncoder encId "D")),
          (2, .ext (.serialDescriptor "D"))] {} jhWrite) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElements = [(encId, "D", 0, .ext (.kSerializer 200), .ext (.sessionVal svId))]) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 20 MutableSelectionStateHolderImpl_Surrogate_init_1_prog
        (initHolderState [(0, .heapRef 0), (1, .i32 1), (2, .ext (.sessionVal svId)), (3, .null)] {} jhInit1) =
        some (.unit, endSt) ∧
      getFieldAt? endSt.jvmHeap 0 "selectionSessionState" = some (.ext (.sessionVal svId))) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers holderHooks [] throwMissing 20 MutableSelectionStateHolderImpl_Surrogate_init_1_prog
        (initHolderState [(0, .heapRef 0), (1, .i32 0), (2, .null), (3, .null)] {} jhInit1) =
        some (.thrown (.ext (.thrownEx 404)), endSt) ∧
      getFieldAt? endSt.jvmHeap 0 "selectionSessionState" = none) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_Surrogate__childSerializers__anonymous__prog
        (initHolderState [] {} {}) = some (.ext (.kSerializer 1007), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 10 MutableSelectionStateHolderImpl_Surrogate_access_get_childSerializers_cp_prog
        (initHolderState [] {} jhWrite) = some (.heapRef 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 25 MutableSelectionStateHolderImpl_Surrogate_clinit_prog
        (initHolderState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? surCls "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? surCls "$childSerializers" = some (.heapRef 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      rfl
    · rfl
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩

theorem surrogate_serializer_all_methods_equiv (svId encId decId : Nat) :
    let serCls := "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate$$serializer"
    let surCls := "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate"
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[
          .instance serCls [],
          .instance surCls [("selectionSessionState", .ext (.sessionVal svId))],
          .objArray "kotlin/Lazy" #[.ext (.lazyPub "anon" 200)]],
        statics := [(surCls, "$childSerializers", .heapRef 2)] }
    let hpBridge : HolderHeap := { serDeserializeResult := .heapRef 1 }
    (∃ endSt,
      Jvm.runJvmRes holderHooks 10 MutableSelectionStateHolderImpl_Surrogate__serializer_init_prog
        (initHolderState [(0, .heapRef 0)] {} jh) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 25 MutableSelectionStateHolderImpl_Surrogate__serializer_serialize_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 1)] {} jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElements =
        [(encId, "MutableSelectionStateHolderImpl", 0, .ext (.kSerializer 200), .ext (.sessionVal svId))] ∧
      endSt.heap.endedEncoders = [(encId, "MutableSelectionStateHolderImpl")]) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 10 MutableSelectionStateHolderImpl_Surrogate__serializer_getDescriptor_prog
        (initHolderState [(0, .heapRef 0)] {} jh) =
        some (.ext (.serialDescriptor "MutableSelectionStateHolderImpl"), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 20 MutableSelectionStateHolderImpl_Surrogate__serializer_childSerializers_prog
        (initHolderState [(0, .heapRef 0)] {} jh) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (.objArray "kotlinx/serialization/KSerializer" #[.ext (.kSerializer 200)])) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 10 MutableSelectionStateHolderImpl_Surrogate__serializer_typeParametersSerializers_prog
        (initHolderState [(0, .heapRef 0)] {} jh) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (.objArray "kotlinx/serialization/KSerializer" #[])) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_Surrogate__serializer_serialize_1_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.encoder encId)), (2, .heapRef 1)] hpBridge jh) =
        some (.unit, endSt) ∧
      endSt.heap.serSerializeCalls = [(100, .ext (.encoder encId), .heapRef 1)]) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 15 MutableSelectionStateHolderImpl_Surrogate__serializer_deserialize_1_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.decoder decId))] hpBridge jh) =
        some (.heapRef 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 30 MutableSelectionStateHolderImpl_Surrogate__serializer_clinit_prog
        (initHolderState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? serCls "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? serCls "descriptor" = some (.heapRef 1) ∧
      endSt.heap.descriptorElements = [("selectionSessionState", false)]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · rfl
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl⟩

/-- `Surrogate$$serializer.deserialize` verified across all 3 control-flow paths:
    sequential decoding, indexed loop decoding (`0`, then `-1`), and unknown field throwing `UnknownFieldException`. -/
theorem surrogate_serializer_deserialize_all_paths_equiv (svId decId : Nat) :
    let serCls := "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate$$serializer"
    let surCls := "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate"
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[
          .instance serCls [],
          .objArray "kotlin/Lazy" #[.ext (.lazyPub "anon" 200)]],
        statics := [(surCls, "$childSerializers", .heapRef 1)] }
    let hpSeq : HolderHeap := { decodeSequentially := true, decodedSessionValId := svId }
    let hpIdx : HolderHeap :=
      { decodeSequentially := false, decodeIndices := [0, 4294967295], decodedSessionValId := svId }
    let hpBad : HolderHeap :=
      { decodeSequentially := false, decodeIndices := [7], decodedSessionValId := svId }
    (∃ endSt,
      Jvm.runJvmRes holderHooks 50 MutableSelectionStateHolderImpl_Surrogate__serializer_deserialize_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.decoder decId))] hpSeq jh) =
        some (.heapRef 2, endSt) ∧
      getFieldAt? endSt.jvmHeap 2 "selectionSessionState" = some (.ext (.sessionVal svId)) ∧
      endSt.heap.endedDecoders = [(decId, "MutableSelectionStateHolderImpl")]) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 70 MutableSelectionStateHolderImpl_Surrogate__serializer_deserialize_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.decoder decId))] hpIdx jh) =
        some (.heapRef 2, endSt) ∧
      getFieldAt? endSt.jvmHeap 2 "selectionSessionState" = some (.ext (.sessionVal svId)) ∧
      endSt.heap.endedDecoders = [(decId, "MutableSelectionStateHolderImpl")]) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers holderHooks [] (fun _ _ => none) 50
        MutableSelectionStateHolderImpl_Surrogate__serializer_deserialize_prog
        (initHolderState [(0, .heapRef 0), (1, .ext (.decoder decId))] hpBad jh) =
        some (.thrown (.heapRef 2), endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance "kotlinx/serialization/UnknownFieldException" []) ∧
      endSt.heap.lastUnknownFieldIdx = some 7) := by
  refine ⟨?_, ?_, ?_⟩
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      jvm_step_n 1
      jvm_auto_step
      jvm_step_n 1
      jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩

theorem surrogate_companion_equiv :
    let compCls := "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate$Companion"
    let serCls := "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate$$serializer"
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance compCls [], .instance serCls []],
        statics := [(serCls, "INSTANCE", .heapRef 1)] }
    (∃ endSt,
      Jvm.runJvmRes holderHooks 10 MutableSelectionStateHolderImpl_Surrogate_Companion_init_prog
        (initHolderState [(0, .heapRef 0)] {} jh) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 10 MutableSelectionStateHolderImpl_Surrogate_Companion_init_1_prog
        (initHolderState [(0, .heapRef 0), (1, .null)] {} jh) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes holderHooks 10 MutableSelectionStateHolderImpl_Surrogate_Companion_serializer_prog
        (initHolderState [(0, .heapRef 0)] {} jh) = some (.heapRef 1, endSt)) := by
  refine ⟨?_, ?_, ?_⟩
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [initHolderState, Jvm.initJvmState, List.foldl]
    jvm_auto_step

/-! ============================================================================
    PART B: `SelectionDraggableHandleState` + `$confirmValueChange$1$1`
            + `$confirmValueChange$1$2` (22 programs + 2 exception tables)
    ============================================================================ -/

inductive HandleExt where
  | unitObj
  | coroutineSuspended
  | boxedIntOffset (packed : UInt64)
  | boxedOffset (packed : UInt64)
  | handleState (id : Nat)
  | draggable2D (id : Nat)
  | animatable (offset : UInt64)
  | coroutineScope (id : Nat)
  | fn1Ref (id : Nat)
  | lambda1 (target : String) (cap : Nat)
  | lambda0 (target : String) (cap1 : Nat) (cap2 : Nat)
  | job (id : Nat)
  | continuation (id : Nat)
  | thrownEx (id : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev HandleVal := Jvm.JvmVal HandleExt

structure HandleHeap where
  reentrancy : Nat → UInt32 := fun _ => 0
  draggableId : Nat → Nat := fun i => i
  targetValue : Nat → UInt64 := fun _ => 0
  requireOffset : Nat → UInt64 := fun _ => 0
  isDragging : Nat → Bool := fun _ => false
  fn1Calls : List (Nat × HandleVal) := []
  lastFixedBox : Option (UInt64 × UInt32 × UInt32 × HandleVal) := none
  launchedCoroutines : List (Nat × HandleVal) := []
  snapToCalls : List (Nat × HandleVal) := []
  snapToSuspends : Bool := false
  lastIllegalStateMsg : Option String := none
  invokeSuspendResult : HandleVal := .ext .unitObj
  invokeResult : HandleVal := .ext .unitObj
  offsetTimes : UInt64 → Float32 → UInt64 := hhsOffsetTimes
  offsetPlus : UInt64 → UInt64 → UInt64 := hhsOffsetPlus

abbrev HandleState := Jvm.JvmState HandleExt HandleHeap

def initHandleState (slots : List (Nat × HandleVal))
    (hp : HandleHeap := {}) (jh : Jvm.JvmHeap HandleExt := {}) : HandleState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def handleRefEq? : HandleExt → HandleExt → Option Bool
  | .unitObj, .unitObj => some true
  | .coroutineSuspended, .coroutineSuspended => some true
  | .unitObj, .coroutineSuspended | .coroutineSuspended, .unitObj => some false
  | .thrownEx a, .thrownEx b => some (a == b)
  | _, _ => none

def handleCheckExtType (cls : String) : HandleExt → Bool
  | .boxedIntOffset _ => cls == "androidx/compose/ui/unit/IntOffset"
  | .boxedOffset _ => cls == "androidx/compose/ui/geometry/Offset"
  | .coroutineScope _ => cls == "kotlinx/coroutines/CoroutineScope"
  | .continuation _ => cls == "kotlin/coroutines/Continuation"
  | .fn1Ref _ | .lambda1 _ _ => cls == "kotlin/jvm/functions/Function1"
  | .lambda0 _ _ _ => cls == "kotlin/jvm/functions/Function0"
  | _ => false

def handleHooks : Jvm.JvmHooks HandleExt HandleHeap where
  beqRefExt := handleRefEq?
  isSubtypeOf subCls supCls :=
    match subCls, supCls with
    | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$1",
        "kotlin/coroutines/Continuation" => true
    | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$1",
        "kotlin/jvm/functions/Function2" => true
    | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$2",
        "kotlin/coroutines/Continuation" => true
    | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$2",
        "kotlin/jvm/functions/Function2" => true
    | _, _ => Jvm.defaultIsSubtypeOf subCls supCls
  checkInstanceOf := Jvm.defaultCheckInstanceOf handleCheckExtType
  checkCast := Jvm.defaultCheckCast (fun cls e => if handleCheckExtType cls e then some (.ext e) else none)
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  resolveStatic _st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | _, _ => none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>", "(ILkotlin/coroutines/Continuation;)V",
        _cont :: _arity :: .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with lastIllegalStateMsg := some msg } })
    | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox", "<init>",
        "(JIILcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        .null :: prevVal :: hVal :: wVal :: tlVal :: .heapRef addr :: rest =>
      match tlVal.asI64?, wVal.asI32?, hVal.asI32? with
      | some tl, some w, some h =>
        let h' := st.jvmHeap.set addr
          (.instance "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox"
            [("topLeft", .i64 tl), ("width", .i32 w), ("height", .i32 h),
              ("previousTransientSelectingBox", prevVal)])
        let hp' := { st.heap with lastFixedBox := some (tl, w, h, prevVal) }
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h', heap := hp' })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$1", "<init>",
        "(Lcom/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState;Landroidx/compose/ui/unit/IntOffset;Lkotlin/coroutines/Continuation;)V",
        _cont :: offVal :: thisVal :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.set addr
        (.instance "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$1"
          [("this$0", thisVal), ("$intOffset", offVal), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$2", "<init>",
        "(Lcom/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState;Landroidx/compose/ui/unit/IntOffset;Lkotlin/coroutines/Continuation;)V",
        _cont :: offVal :: thisVal :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.set addr
        (.instance "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$2"
          [("this$0", thisVal), ("$intOffset", offVal), ("label", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/unit/IntOffset", "getX-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i32 (hhsIntOffsetX p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "getY-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i32 (hhsIntOffsetY p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "constructor-impl", "(J)J", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "box-impl", "(J)Landroidx/compose/ui/unit/IntOffset;", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset p) :: rest })
      | none => .inr none
    | "java/lang/Math", "min", "(II)I", b :: a :: rest =>
      match a.asI32?, b.asI32? with
      | some va, some vb =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (hhsMinI32 va vb) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt", "isDraggingOrAnimating",
        "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;)Z",
        .ext (.draggable2D did) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool (st.heap.isDragging did) :: rest })
    | "androidx/compose/ui/geometry/Offset", "constructor-impl", "(J)J", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "box-impl", "(J)Landroidx/compose/ui/geometry/Offset;", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "times-tuRUvjQ", "(JF)J", sVal :: oVal :: rest =>
      match oVal.asI64?, sVal.asF32? with
      | some o, some s =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.offsetTimes o s) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/geometry/Offset", "plus-MK-Hz9U", "(JJ)J", bVal :: aVal :: rest =>
      match aVal.asI64?, bVal.asI64? with
      | some a, some b =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.offsetPlus a b) :: rest })
      | _, _ => .inr none
    | "kotlinx/coroutines/BuildersKt", "launch$default",
        "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/CoroutineContext;Lkotlinx/coroutines/CoroutineStart;Lkotlin/jvm/functions/Function2;ILjava/lang/Object;)Lkotlinx/coroutines/Job;",
        .null :: _mask :: blockVal :: _start :: _ctx :: .ext (.coroutineScope sid) :: rest =>
      let hp' := { st.heap with launchedCoroutines := st.heap.launchedCoroutines ++ [(sid, blockVal)] }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.job st.heap.launchedCoroutines.length) :: rest, heap := hp' })
    | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
    | "kotlin/ResultKt", "throwOnFailure", "(Ljava/lang/Object;)V", _res :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt", "snapTo",
        "(Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: targetVal :: .ext (.draggable2D did) :: rest =>
      let retVal : HandleVal := if st.heap.snapToSuspends then .ext .coroutineSuspended else .ext .unitObj
      let hp' := { st.heap with snapToCalls := st.heap.snapToCalls ++ [(did, targetVal)] }
      .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := hp' })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/unit/IntOffset", "unbox-impl", "()J",
        .ext (.boxedIntOffset p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
    | "com/alexvanyo/composelife/ui/cells/HandleState", "getState",
        "()Lcom/alexvanyo/composelife/ui/util/AnchoredDraggable2DState;",
        .ext (.handleState hid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.draggable2D (st.heap.draggableId hid)) :: rest })
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "getTargetValue", "()Ljava/lang/Object;",
        .ext (.draggable2D did) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset (st.heap.targetValue did)) :: rest })
    | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", "requireOffset-F1C5BW0", "()J",
        .ext (.draggable2D did) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.requireOffset did) :: rest })
    | "com/alexvanyo/composelife/ui/cells/HandleState", "getReentrancyCount", "()I",
        .ext (.handleState hid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.reentrancy hid) :: rest })
    | "com/alexvanyo/composelife/ui/cells/HandleState", "setReentrancyCount", "(I)V",
        cntVal :: .ext (.handleState hid) :: rest =>
      match cntVal.asI32? with
      | some cnt =>
        let hp' := { st.heap with reentrancy := fun i => if i == hid then cnt else st.heap.reentrancy i }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "unbox-impl", "()J",
        .ext (.boxedOffset p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
    | "androidx/compose/animation/core/Animatable", "getValue", "()Ljava/lang/Object;",
        .ext (.animatable off) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset off) :: rest })
    | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState", "getHorizontalPairState",
        "()Lcom/alexvanyo/composelife/ui/cells/HandleState;",
        .heapRef addr :: rest =>
      match getFieldAt? st.jvmHeap addr "horizontalPairState" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState", "getVerticalPairState",
        "()Lcom/alexvanyo/composelife/ui/cells/HandleState;",
        .heapRef addr :: rest =>
      match getFieldAt? st.jvmHeap addr "verticalPairState" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$1", "create",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        _cont :: _val :: .heapRef addr :: rest =>
      match getFieldAt? st.jvmHeap addr "this$0", getFieldAt? st.jvmHeap addr "$intOffset" with
      | some t, some o =>
        let (newAddr, h') := st.jvmHeap.alloc
          (.instance "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$1"
            [("this$0", t), ("$intOffset", o), ("label", .i32 0)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$1", "invokeSuspend",
        "(Ljava/lang/Object;)Ljava/lang/Object;",
        _res :: .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.invokeSuspendResult :: rest })
    | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$1", "invoke",
        "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _scope :: .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.invokeResult :: rest })
    | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$2", "create",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        _cont :: _val :: .heapRef addr :: rest =>
      match getFieldAt? st.jvmHeap addr "this$0", getFieldAt? st.jvmHeap addr "$intOffset" with
      | some t, some o =>
        let (newAddr, h') := st.jvmHeap.alloc
          (.instance "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$2"
            [("this$0", t), ("$intOffset", o), ("label", .i32 0)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$2", "invokeSuspend",
        "(Ljava/lang/Object;)Ljava/lang/Object;",
        _res :: .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.invokeSuspendResult :: rest })
    | "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$2", "invoke",
        "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _scope :: .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.invokeResult :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        arg :: .ext (.fn1Ref fid) :: rest =>
      let hp' := { st.heap with fn1Calls := st.heap.fn1Calls ++ [(fid, arg)] }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | _, _, _, _ => .inr none
  stepInvokeDynamic st bsm name desc :=
    match bsm, desc, st.stack with
    | "LambdaMetafactory",
        "(Lcom/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState;)Lkotlin/jvm/functions/Function1;",
        .heapRef addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda1 name addr) :: rest })
    | "LambdaMetafactory",
        "(Lcom/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState;Landroidx/compose/animation/core/Animatable;)Lkotlin/jvm/functions/Function0;",
        .ext (.animatable off) :: .heapRef addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda0 name addr off.toNat) :: rest })
    | _, _, _ => .inr none

local instance : Jvm.HasDefaultIsZero handleHooks := ⟨rfl⟩

/-! ### 4. `SelectionDraggableHandleState` (12 programs) -/

theorem selectionDraggableHandleState_init_equiv
    (stId hId vId oppId setFnId scopeId : Nat) (animOff : UInt64) (scale : Float32) :
    let cls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"
    let jh : Jvm.JvmHeap HandleExt := { objects := #[.instance cls []] }
    ∃ endSt,
      Jvm.runJvmRes handleHooks 60 SelectionDraggableHandleState_init_prog
        (initHandleState [
          (0, .heapRef 0), (1, .ext (.handleState stId)), (2, .ext (.animatable animOff)),
          (3, .ext (.handleState hId)), (4, .ext (.handleState vId)),
          (5, .ext (.handleState oppId)), (6, .ext (.fn1Ref setFnId)),
          (7, .ext (.coroutineScope scopeId)), (8, .f32 scale)] {} jh) =
        some (.unit, endSt) ∧
      getFieldAt? endSt.jvmHeap 0 "state" = some (.ext (.handleState stId)) ∧
      getFieldAt? endSt.jvmHeap 0 "horizontalPairState" = some (.ext (.handleState hId)) ∧
      getFieldAt? endSt.jvmHeap 0 "verticalPairState" = some (.ext (.handleState vId)) ∧
      getFieldAt? endSt.jvmHeap 0 "oppositeCornerState" = some (.ext (.handleState oppId)) ∧
      getFieldAt? endSt.jvmHeap 0 "setSelectionState" = some (.ext (.fn1Ref setFnId)) ∧
      getFieldAt? endSt.jvmHeap 0 "coroutineScope" = some (.ext (.coroutineScope scopeId)) ∧
      getFieldAt? endSt.jvmHeap 0 "scaledCellPixelSize" = some (.f32 scale) ∧
      (getFieldAt? endSt.jvmHeap 0 "confirmValueChange").isSome = true ∧
      (getFieldAt? endSt.jvmHeap 0 "offsetCalculator").isSome = true := by
  dsimp only
  jvm_to_fast
  · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem selectionDraggableHandleState_getters_equiv
    (stId hId vId oppId setFnId scopeId : Nat) (scale : Float32)
    (confirmVal calcVal : HandleVal) :
    let cls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"
    let jh : Jvm.JvmHeap HandleExt :=
      { objects := #[.instance cls [
          ("state", .ext (.handleState stId)),
          ("horizontalPairState", .ext (.handleState hId)),
          ("verticalPairState", .ext (.handleState vId)),
          ("oppositeCornerState", .ext (.handleState oppId)),
          ("setSelectionState", .ext (.fn1Ref setFnId)),
          ("coroutineScope", .ext (.coroutineScope scopeId)),
          ("scaledCellPixelSize", .f32 scale),
          ("confirmValueChange", confirmVal),
          ("offsetCalculator", calcVal)]] }
    (∃ endSt, Jvm.runJvmRes handleHooks 10 SelectionDraggableHandleState_getState_prog
      (initHandleState [(0, .heapRef 0)] {} jh) = some (.ext (.handleState stId), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes handleHooks 10 SelectionDraggableHandleState_getHorizontalPairState_prog
      (initHandleState [(0, .heapRef 0)] {} jh) = some (.ext (.handleState hId), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes handleHooks 10 SelectionDraggableHandleState_getVerticalPairState_prog
      (initHandleState [(0, .heapRef 0)] {} jh) = some (.ext (.handleState vId), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes handleHooks 10 SelectionDraggableHandleState_getOppositeCornerState_prog
      (initHandleState [(0, .heapRef 0)] {} jh) = some (.ext (.handleState oppId), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes handleHooks 10 SelectionDraggableHandleState_getSetSelectionState_prog
      (initHandleState [(0, .heapRef 0)] {} jh) = some (.ext (.fn1Ref setFnId), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes handleHooks 10 SelectionDraggableHandleState_getCoroutineScope_prog
      (initHandleState [(0, .heapRef 0)] {} jh) = some (.ext (.coroutineScope scopeId), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes handleHooks 10 SelectionDraggableHandleState_getScaledCellPixelSize_prog
      (initHandleState [(0, .heapRef 0)] {} jh) = some (.f32 scale, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes handleHooks 10 SelectionDraggableHandleState_getConfirmValueChange_prog
      (initHandleState [(0, .heapRef 0)] {} jh) = some (confirmVal, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes handleHooks 10 SelectionDraggableHandleState_getOffsetCalculator_prog
      (initHandleState [(0, .heapRef 0)] {} jh) = some (calcVal, endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    jvm_to_fast
    dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
    jvm_auto_step

/-- `SelectionDraggableHandleState.confirmValueChange$lambda$0` when `reentrancyCount != 0`:
    short-circuits and returns `true` (`1`) with zero side effects. -/
theorem selectionDraggableHandleState_confirmValueChange_reentrant_guard_equiv (off : UInt64) :
    let cls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"
    let jh : Jvm.JvmHeap HandleExt :=
      { objects := #[.instance cls [
          ("state", .ext (.handleState 0)),
          ("oppositeCornerState", .ext (.handleState 1)),
          ("setSelectionState", .ext (.fn1Ref 9)),
          ("coroutineScope", .ext (.coroutineScope 4))]] }
    let hp : HandleHeap := { reentrancy := fun _ => 1 }
    ∃ endSt,
      Jvm.runJvmRes handleHooks 20 SelectionDraggableHandleState_confirmValueChange_lambda_0_prog
        (initHandleState [(0, .heapRef 0), (1, .ext (.boxedIntOffset off))] hp jh) =
        some (.i32 1, endSt) ∧
      endSt.heap.fn1Calls = [] ∧
      endSt.heap.launchedCoroutines = [] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · exact ⟨rfl, rfl⟩

set_option maxHeartbeats 400000 in
/-- `SelectionDraggableHandleState.confirmValueChange$lambda$0` when `reentrancyCount == 0`:
    computes `(minX, maxX, minY, maxY)`, updates `FixedSelectingBox`, launches both pair-sync
    coroutines, and returns `true` (`1`). -/
theorem selectionDraggableHandleState_confirmValueChange_active_equiv
    (off oppOff : UInt64) :
    let cls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"
    let jh : Jvm.JvmHeap HandleExt :=
      { objects := #[.instance cls [
          ("state", .ext (.handleState 0)),
          ("oppositeCornerState", .ext (.handleState 1)),
          ("setSelectionState", .ext (.fn1Ref 9)),
          ("coroutineScope", .ext (.coroutineScope 4))]] }
    let hp : HandleHeap := { reentrancy := fun _ => 0, targetValue := fun _ => oppOff }
    let minX := hhsMinI32 (hhsIntOffsetX off) (hhsIntOffsetX oppOff)
    let maxX := hhsMaxI32 (hhsIntOffsetX off) (hhsIntOffsetX oppOff)
    let minY := hhsMinI32 (hhsIntOffsetY off) (hhsIntOffsetY oppOff)
    let maxY := hhsMaxI32 (hhsIntOffsetY off) (hhsIntOffsetY oppOff)
    ∃ endSt,
      Jvm.runJvmRes handleHooks 140 SelectionDraggableHandleState_confirmValueChange_lambda_0_prog
        (initHandleState [(0, .heapRef 0), (1, .ext (.boxedIntOffset off))] hp jh) =
        some (.i32 1, endSt) ∧
      endSt.heap.lastFixedBox = some (hhsPackIntOffset minX minY, maxX - minX, maxY - minY, .null) ∧
      endSt.heap.fn1Calls = [(9, .heapRef 1)] ∧
      endSt.heap.launchedCoroutines = [(4, .heapRef 2), (4, .heapRef 3)] := by
  dsimp only
  have hpack :
      (UInt64.ofBitVec (BitVec.signExtend 64
          (hhsMinI32 (hhsIntOffsetX off) (hhsIntOffsetX oppOff)).toBitVec) <<<
        ((32 : UInt32) &&& 63).toUInt64) |||
        (hhsMinI32 (hhsIntOffsetY off) (hhsIntOffsetY oppOff)).toUInt64 =
      hhsPackIntOffset (hhsMinI32 (hhsIntOffsetX off) (hhsIntOffsetX oppOff))
        (hhsMinI32 (hhsIntOffsetY off) (hhsIntOffsetY oppOff)) := by
    rw [hhs_signExtend_u32_shl32]; rfl
  rw [← hpack]
  jvm_to_fast
  · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
    jvm_step_n 118
    jvm_auto_step
  · exact ⟨rfl, rfl, rfl⟩

private theorem offsetCalculator_norm_pack (x y : UInt64) :
    ((UInt64.ofBitVec
        (BitVec.signExtend 64
          (Float32.ofBits (UInt64.ofBitVec (x.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32).toBits.toBitVec) <<<
        ((32 : UInt32) &&& 63).toUInt64) |||
      (UInt64.ofBitVec
        (BitVec.signExtend 64 (Float32.ofBits (y &&& 4294967295).toUInt32).toBits.toBitVec) &&&
        4294967295)) =
    hhsPackOffset (hhsOffsetX x) (hhsOffsetY y) := by
  rw [hhs_signExtend_u32_shl32, hhs_signExtend_u32_and_low32, hhs_u64_and_low32_toUInt32,
    hhs_sshiftRight32_toUInt32]
  rfl

private theorem offsetCalculator_stateDragging_aux
    (offsetTimes : UInt64 → Float32 → UInt64) (offsetPlus : UInt64 → UInt64 → UInt64)
    (vDrag hDrag : Bool) (oState oVert oHoriz oAnim : UInt64) (scale : Float32) :
    let cls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"
    let jh : Jvm.JvmHeap HandleExt :=
      { objects := #[.instance cls [
          ("state", .ext (.handleState 0)),
          ("verticalPairState", .ext (.handleState 1)),
          ("horizontalPairState", .ext (.handleState 2)),
          ("scaledCellPixelSize", .f32 scale)]] }
    let hp : HandleHeap :=
      { requireOffset := fun | 0 => oState | 1 => oVert | _ => oHoriz,
        isDragging := fun | 0 => true | 1 => vDrag | _ => hDrag,
        offsetTimes := offsetTimes,
        offsetPlus := offsetPlus }
    ∃ endSt,
      Jvm.runJvmRes handleHooks 140 SelectionDraggableHandleState_offsetCalculator_lambda_0_prog
        (initHandleState [(0, .heapRef 0), (1, .ext (.animatable oAnim))] hp jh) =
        some (.ext (.boxedOffset (offsetPlus (hhsPackOffset (hhsOffsetX oState) (hhsOffsetY oState))
          (offsetTimes oAnim scale))), endSt) := by
  dsimp only
  rw [← offsetCalculator_norm_pack]
  jvm_to_fast
  dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
  jvm_auto_step

private theorem offsetCalculator_idle_aux
    (offsetTimes : UInt64 → Float32 → UInt64) (offsetPlus : UInt64 → UInt64 → UInt64)
    (oState oVert oHoriz oAnim : UInt64) (scale : Float32) :
    let cls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"
    let jh : Jvm.JvmHeap HandleExt :=
      { objects := #[.instance cls [
          ("state", .ext (.handleState 0)),
          ("verticalPairState", .ext (.handleState 1)),
          ("horizontalPairState", .ext (.handleState 2)),
          ("scaledCellPixelSize", .f32 scale)]] }
    let hp : HandleHeap :=
      { requireOffset := fun | 0 => oState | 1 => oVert | _ => oHoriz,
        isDragging := fun | 0 => false | 1 => false | _ => false,
        offsetTimes := offsetTimes,
        offsetPlus := offsetPlus }
    ∃ endSt,
      Jvm.runJvmRes handleHooks 140 SelectionDraggableHandleState_offsetCalculator_lambda_0_prog
        (initHandleState [(0, .heapRef 0), (1, .ext (.animatable oAnim))] hp jh) =
        some (.ext (.boxedOffset (offsetPlus (hhsPackOffset (hhsOffsetX oState) (hhsOffsetY oState))
          (offsetTimes oAnim scale))), endSt) := by
  dsimp only
  rw [← offsetCalculator_norm_pack]
  jvm_to_fast
  dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
  jvm_auto_step

private theorem offsetCalculator_horizDragging_aux
    (offsetTimes : UInt64 → Float32 → UInt64) (offsetPlus : UInt64 → UInt64 → UInt64)
    (oState oVert oHoriz oAnim : UInt64) (scale : Float32) :
    let cls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"
    let jh : Jvm.JvmHeap HandleExt :=
      { objects := #[.instance cls [
          ("state", .ext (.handleState 0)),
          ("verticalPairState", .ext (.handleState 1)),
          ("horizontalPairState", .ext (.handleState 2)),
          ("scaledCellPixelSize", .f32 scale)]] }
    let hp : HandleHeap :=
      { requireOffset := fun | 0 => oState | 1 => oVert | _ => oHoriz,
        isDragging := fun | 0 => false | 1 => false | _ => true,
        offsetTimes := offsetTimes,
        offsetPlus := offsetPlus }
    ∃ endSt,
      Jvm.runJvmRes handleHooks 140 SelectionDraggableHandleState_offsetCalculator_lambda_0_prog
        (initHandleState [(0, .heapRef 0), (1, .ext (.animatable oAnim))] hp jh) =
        some (.ext (.boxedOffset (offsetPlus (hhsPackOffset (hhsOffsetX oState) (hhsOffsetY oHoriz))
          (offsetTimes oAnim scale))), endSt) := by
  dsimp only
  rw [← offsetCalculator_norm_pack]
  jvm_to_fast
  dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
  jvm_auto_step

private theorem offsetCalculator_vertDragging_aux
    (offsetTimes : UInt64 → Float32 → UInt64) (offsetPlus : UInt64 → UInt64 → UInt64)
    (oState oVert oHoriz oAnim : UInt64) (scale : Float32) :
    let cls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"
    let jh : Jvm.JvmHeap HandleExt :=
      { objects := #[.instance cls [
          ("state", .ext (.handleState 0)),
          ("verticalPairState", .ext (.handleState 1)),
          ("horizontalPairState", .ext (.handleState 2)),
          ("scaledCellPixelSize", .f32 scale)]] }
    let hp : HandleHeap :=
      { requireOffset := fun | 0 => oState | 1 => oVert | _ => oHoriz,
        isDragging := fun | 0 => false | 1 => true | _ => false,
        offsetTimes := offsetTimes,
        offsetPlus := offsetPlus }
    ∃ endSt,
      Jvm.runJvmRes handleHooks 140 SelectionDraggableHandleState_offsetCalculator_lambda_0_prog
        (initHandleState [(0, .heapRef 0), (1, .ext (.animatable oAnim))] hp jh) =
        some (.ext (.boxedOffset (offsetPlus (hhsPackOffset (hhsOffsetX oVert) (hhsOffsetY oState))
          (offsetTimes oAnim scale))), endSt) := by
  dsimp only
  rw [← offsetCalculator_norm_pack]
  jvm_to_fast
  dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
  jvm_auto_step

private theorem offsetCalculator_bothPairsDragging_aux
    (offsetTimes : UInt64 → Float32 → UInt64) (offsetPlus : UInt64 → UInt64 → UInt64)
    (oState oVert oHoriz oAnim : UInt64) (scale : Float32) :
    let cls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"
    let jh : Jvm.JvmHeap HandleExt :=
      { objects := #[.instance cls [
          ("state", .ext (.handleState 0)),
          ("verticalPairState", .ext (.handleState 1)),
          ("horizontalPairState", .ext (.handleState 2)),
          ("scaledCellPixelSize", .f32 scale)]] }
    let hp : HandleHeap :=
      { requireOffset := fun | 0 => oState | 1 => oVert | _ => oHoriz,
        isDragging := fun | 0 => false | 1 => true | _ => true,
        offsetTimes := offsetTimes,
        offsetPlus := offsetPlus }
    ∃ endSt,
      Jvm.runJvmRes handleHooks 140 SelectionDraggableHandleState_offsetCalculator_lambda_0_prog
        (initHandleState [(0, .heapRef 0), (1, .ext (.animatable oAnim))] hp jh) =
        some (.ext (.boxedOffset (offsetPlus (hhsPackOffset (hhsOffsetX oVert) (hhsOffsetY oHoriz))
          (offsetTimes oAnim scale))), endSt) := by
  dsimp only
  rw [← offsetCalculator_norm_pack]
  jvm_to_fast
  dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
  jvm_auto_step

/-- `SelectionDraggableHandleState.offsetCalculator$lambda$0` across all 8 dragging states
    `(sDrag, vDrag, hDrag)` and arbitrary offsets / scale. -/
theorem selectionDraggableHandleState_offsetCalculator_equiv
    (offsetTimes : UInt64 → Float32 → UInt64)
    (offsetPlus : UInt64 → UInt64 → UInt64)
    (sDrag vDrag hDrag : Bool) (oState oVert oHoriz oAnim : UInt64) (scale : Float32) :
    let cls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"
    let jh : Jvm.JvmHeap HandleExt :=
      { objects := #[.instance cls [
          ("state", .ext (.handleState 0)),
          ("verticalPairState", .ext (.handleState 1)),
          ("horizontalPairState", .ext (.handleState 2)),
          ("scaledCellPixelSize", .f32 scale)]] }
    let hp : HandleHeap :=
      { requireOffset := fun
          | 0 => oState
          | 1 => oVert
          | _ => oHoriz,
        isDragging := fun
          | 0 => sDrag
          | 1 => vDrag
          | _ => hDrag,
        offsetTimes := offsetTimes,
        offsetPlus := offsetPlus }
    let xSrc := if sDrag then oState else if vDrag then oVert else oState
    let ySrc := if sDrag then oState else if hDrag then oHoriz else oState
    let expected := offsetPlus (hhsPackOffset (hhsOffsetX xSrc) (hhsOffsetY ySrc))
      (offsetTimes oAnim scale)
    ∃ endSt,
      Jvm.runJvmRes handleHooks 140 SelectionDraggableHandleState_offsetCalculator_lambda_0_prog
        (initHandleState [(0, .heapRef 0), (1, .ext (.animatable oAnim))] hp jh) =
        some (.ext (.boxedOffset expected), endSt) := by
  cases sDrag
  · cases vDrag <;> cases hDrag
    · exact offsetCalculator_idle_aux offsetTimes offsetPlus oState oVert oHoriz oAnim scale
    · exact offsetCalculator_horizDragging_aux offsetTimes offsetPlus oState oVert oHoriz oAnim scale
    · exact offsetCalculator_vertDragging_aux offsetTimes offsetPlus oState oVert oHoriz oAnim scale
    · exact offsetCalculator_bothPairsDragging_aux offsetTimes offsetPlus oState oVert oHoriz oAnim scale
  · exact offsetCalculator_stateDragging_aux offsetTimes offsetPlus vDrag hDrag oState oVert oHoriz oAnim scale

/-! ### 5. `SelectionDraggableHandleState$confirmValueChange$1$1` (5 programs + 1 exception table) -/

theorem confirmValueChange_1_1_init_create_invoke_equiv
    (off : UInt64) (scopeId contId : Nat) :
    let lamCls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$1"
    let hdlCls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"
    let jhInit : Jvm.JvmHeap HandleExt :=
      { objects := #[.instance lamCls [], .instance hdlCls []] }
    let jhReady : Jvm.JvmHeap HandleExt :=
      { objects := #[
          .instance lamCls [("this$0", .heapRef 1), ("$intOffset", .ext (.boxedIntOffset off)), ("label", .i32 0)],
          .instance hdlCls []] }
    (∃ endSt,
      Jvm.runJvmRes handleHooks 15 SelectionDraggableHandleState_confirmValueChange_1_1_init_prog
        (initHandleState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.boxedIntOffset off)),
          (3, .ext (.continuation contId))] {} jhInit) =
        some (.unit, endSt) ∧
      getFieldAt? endSt.jvmHeap 0 "this$0" = some (.heapRef 1) ∧
      getFieldAt? endSt.jvmHeap 0 "$intOffset" = some (.ext (.boxedIntOffset off))) ∧
    (∃ endSt,
      Jvm.runJvmRes handleHooks 20 SelectionDraggableHandleState_confirmValueChange_1_1_create_prog
        (initHandleState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] {} jhReady) =
        some (.heapRef 2, endSt) ∧
      getFieldAt? endSt.jvmHeap 2 "this$0" = some (.heapRef 1) ∧
      getFieldAt? endSt.jvmHeap 2 "$intOffset" = some (.ext (.boxedIntOffset off))) ∧
    (∃ endSt,
      Jvm.runJvmRes handleHooks 20 SelectionDraggableHandleState_confirmValueChange_1_1_invoke_prog
        (initHandleState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] {} jhReady) =
        some (.ext .unitObj, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes handleHooks 15 SelectionDraggableHandleState_confirmValueChange_1_1_invoke_1_prog
        (initHandleState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] {} jhReady) =
        some (.ext .unitObj, endSt)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · jvm_to_fast
    · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
    jvm_auto_step

/-- `SelectionDraggableHandleState$confirmValueChange$1$1.invokeSuspend` with its exact exception table
    (`SelectionDraggableHandleState_confirmValueChange_1_1_invokeSuspend_handlers`):
    verifies normal completion, suspension, normal resume, `snapTo` exception caught by `finally`
    (`reentrancyCount` restored and exception rethrown), `throwOnFailure` exception on resume caught
    by `finally`, and invalid label throwing `IllegalStateException`. -/
theorem confirmValueChange_1_1_invokeSuspend_withHandlers_equiv
    (c : UInt32) (off horizTarget : UInt64) (exId : Nat) :
    let lamCls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$1"
    let hdlCls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"
    let mkJh (lbl : UInt32) : Jvm.JvmHeap HandleExt :=
      { objects := #[
          .instance lamCls [("this$0", .heapRef 1), ("$intOffset", .ext (.boxedIntOffset off)), ("label", .i32 lbl)],
          .instance hdlCls [("horizontalPairState", .ext (.handleState 0))]] }
    let mkHp (cnt : UInt32) (susp : Bool) : HandleHeap :=
      { reentrancy := fun _ => cnt,
        draggableId := fun _ => 10,
        targetValue := fun _ => horizTarget,
        snapToSuspends := susp }
    let expectedSnap := hhsPackIntOffset (hhsIntOffsetX horizTarget) (hhsIntOffsetY off)
    let throwOnSnapTo : Jvm.JvmThrowHook HandleExt HandleHeap := fun st instr =>
      match instr with
      | .invokestatic "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt" "snapTo" _ =>
        some (.ext (.thrownEx exId), st.jvmHeap, st.heap)
      | _ => none
    let throwOnResumeFailure : Jvm.JvmThrowHook HandleExt HandleHeap := fun st instr =>
      match instr with
      | .invokestatic "kotlin/ResultKt" "throwOnFailure" _ =>
        some (.ext (.thrownEx exId), st.jvmHeap, st.heap)
      | _ => none
    -- 1. Label 0 normal completion (non-suspending snapTo): increments & decrements reentrancyCount.
    (∃ endSt,
      Jvm.runJvmResWithHandlers handleHooks SelectionDraggableHandleState_confirmValueChange_1_1_invokeSuspend_handlers
        (fun _ _ => none) 120 SelectionDraggableHandleState_confirmValueChange_1_1_invokeSuspend_prog
        (initHandleState [(0, .heapRef 0), (1, .ext .unitObj)] (mkHp c false) (mkJh 0)) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.reentrancy 0 = c ∧
      endSt.heap.snapToCalls = [(10, .ext (.boxedIntOffset expectedSnap))] ∧
      getFieldAt? endSt.jvmHeap 0 "label" = some (.i32 1)) ∧
    -- 2. Label 0 suspension: leaves reentrancyCount incremented (`c + 1`) and returns COROUTINE_SUSPENDED.
    (∃ endSt,
      Jvm.runJvmResWithHandlers handleHooks SelectionDraggableHandleState_confirmValueChange_1_1_invokeSuspend_handlers
        (fun _ _ => none) 100 SelectionDraggableHandleState_confirmValueChange_1_1_invokeSuspend_prog
        (initHandleState [(0, .heapRef 0), (1, .ext .unitObj)] (mkHp c true) (mkJh 0)) =
        some (.returned (.ext .coroutineSuspended), endSt) ∧
      endSt.heap.reentrancy 0 = c + 1 ∧
      getFieldAt? endSt.jvmHeap 0 "label" = some (.i32 1)) ∧
    -- 3. Label 1 normal resume: decrements reentrancyCount back to `c` and returns Unit.
    (∃ endSt,
      Jvm.runJvmResWithHandlers handleHooks SelectionDraggableHandleState_confirmValueChange_1_1_invokeSuspend_handlers
        (fun _ _ => none) 60 SelectionDraggableHandleState_confirmValueChange_1_1_invokeSuspend_prog
        (initHandleState [(0, .heapRef 0), (1, .ext .unitObj)] (mkHp (c + 1) false) (mkJh 1)) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.reentrancy 0 = c) ∧
    -- 4. Label 0 exception inside `snapTo`: caught by handler `[7, 64) -> 87`, restores reentrancyCount, rethrows.
    (∃ endSt,
      Jvm.runJvmResWithHandlers handleHooks SelectionDraggableHandleState_confirmValueChange_1_1_invokeSuspend_handlers
        throwOnSnapTo 120 SelectionDraggableHandleState_confirmValueChange_1_1_invokeSuspend_prog
        (initHandleState [(0, .heapRef 0), (1, .ext .unitObj)] (mkHp c false) (mkJh 0)) =
        some (.thrown (.ext (.thrownEx exId)), endSt) ∧
      endSt.heap.reentrancy 0 = c) ∧
    -- 5. Label 1 exception inside `ResultKt.throwOnFailure`: caught by handler `[69, 74) -> 87`, restores reentrancyCount, rethrows.
    (∃ endSt,
      Jvm.runJvmResWithHandlers handleHooks SelectionDraggableHandleState_confirmValueChange_1_1_invokeSuspend_handlers
        throwOnResumeFailure 60 SelectionDraggableHandleState_confirmValueChange_1_1_invokeSuspend_prog
        (initHandleState [(0, .heapRef 0), (1, .ext .unitObj)] (mkHp (c + 1) false) (mkJh 1)) =
        some (.thrown (.ext (.thrownEx exId)), endSt) ∧
      endSt.heap.reentrancy 0 = c) ∧
    -- 6. Invalid label (2): throws IllegalStateException uncaught.
    (∃ endSt,
      Jvm.runJvmResWithHandlers handleHooks SelectionDraggableHandleState_confirmValueChange_1_1_invokeSuspend_handlers
        (fun _ _ => none) 30 SelectionDraggableHandleState_confirmValueChange_1_1_invokeSuspend_prog
        (initHandleState [(0, .heapRef 0), (1, .ext .unitObj)] (mkHp c false) (mkJh 2)) =
        some (.thrown (.heapRef 2), endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance "java/lang/IllegalStateException" []) ∧
      endSt.heap.lastIllegalStateMsg = some "call to 'resume' before 'invoke' with coroutine") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast
    · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · refine ⟨?_, ?_, rfl⟩
      · exact hhs_add_one_sub_one c
      · simp only [List.nil_append, hhs_signExtend_u32_shl32, hhs_signExtend_u32_and_low32,
          hhsPackIntOffset, hhsIntOffsetX, hhsIntOffsetY]
  · jvm_to_fast
    · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact hhs_add_one_sub_one c
  · jvm_to_fast
    · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact hhs_add_one_sub_one c
  · jvm_to_fast
    · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact hhs_add_one_sub_one c
  · jvm_to_fast
    · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩

/-! ### 6. `SelectionDraggableHandleState$confirmValueChange$1$2` (5 programs + 1 exception table) -/

theorem confirmValueChange_1_2_init_create_invoke_equiv
    (off : UInt64) (scopeId contId : Nat) :
    let lamCls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$2"
    let hdlCls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"
    let jhInit : Jvm.JvmHeap HandleExt :=
      { objects := #[.instance lamCls [], .instance hdlCls []] }
    let jhReady : Jvm.JvmHeap HandleExt :=
      { objects := #[
          .instance lamCls [("this$0", .heapRef 1), ("$intOffset", .ext (.boxedIntOffset off)), ("label", .i32 0)],
          .instance hdlCls []] }
    (∃ endSt,
      Jvm.runJvmRes handleHooks 15 SelectionDraggableHandleState_confirmValueChange_1_2_init_prog
        (initHandleState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.boxedIntOffset off)),
          (3, .ext (.continuation contId))] {} jhInit) =
        some (.unit, endSt) ∧
      getFieldAt? endSt.jvmHeap 0 "this$0" = some (.heapRef 1) ∧
      getFieldAt? endSt.jvmHeap 0 "$intOffset" = some (.ext (.boxedIntOffset off))) ∧
    (∃ endSt,
      Jvm.runJvmRes handleHooks 20 SelectionDraggableHandleState_confirmValueChange_1_2_create_prog
        (initHandleState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] {} jhReady) =
        some (.heapRef 2, endSt) ∧
      getFieldAt? endSt.jvmHeap 2 "this$0" = some (.heapRef 1) ∧
      getFieldAt? endSt.jvmHeap 2 "$intOffset" = some (.ext (.boxedIntOffset off))) ∧
    (∃ endSt,
      Jvm.runJvmRes handleHooks 20 SelectionDraggableHandleState_confirmValueChange_1_2_invoke_prog
        (initHandleState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] {} jhReady) =
        some (.ext .unitObj, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes handleHooks 15 SelectionDraggableHandleState_confirmValueChange_1_2_invoke_1_prog
        (initHandleState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] {} jhReady) =
        some (.ext .unitObj, endSt)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · jvm_to_fast
    · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
    jvm_auto_step

/-- `SelectionDraggableHandleState$confirmValueChange$1$2.invokeSuspend` with its exact exception table
    (`SelectionDraggableHandleState_confirmValueChange_1_2_invokeSuspend_handlers`):
    verifies normal completion, suspension, normal resume, `snapTo` exception caught by `finally`
    (`reentrancyCount` restored and exception rethrown), `throwOnFailure` exception on resume caught
    by `finally`, and invalid label throwing `IllegalStateException`. -/
theorem confirmValueChange_1_2_invokeSuspend_withHandlers_equiv
    (c : UInt32) (off vertTarget : UInt64) (exId : Nat) :
    let lamCls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState$confirmValueChange$1$2"
    let hdlCls := "com/alexvanyo/composelife/ui/cells/SelectionDraggableHandleState"
    let mkJh (lbl : UInt32) : Jvm.JvmHeap HandleExt :=
      { objects := #[
          .instance lamCls [("this$0", .heapRef 1), ("$intOffset", .ext (.boxedIntOffset off)), ("label", .i32 lbl)],
          .instance hdlCls [("verticalPairState", .ext (.handleState 0))]] }
    let mkHp (cnt : UInt32) (susp : Bool) : HandleHeap :=
      { reentrancy := fun _ => cnt,
        draggableId := fun _ => 20,
        targetValue := fun _ => vertTarget,
        snapToSuspends := susp }
    let expectedSnap := hhsPackIntOffset (hhsIntOffsetX off) (hhsIntOffsetY vertTarget)
    let throwOnSnapTo : Jvm.JvmThrowHook HandleExt HandleHeap := fun st instr =>
      match instr with
      | .invokestatic "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DKt" "snapTo" _ =>
        some (.ext (.thrownEx exId), st.jvmHeap, st.heap)
      | _ => none
    let throwOnResumeFailure : Jvm.JvmThrowHook HandleExt HandleHeap := fun st instr =>
      match instr with
      | .invokestatic "kotlin/ResultKt" "throwOnFailure" _ =>
        some (.ext (.thrownEx exId), st.jvmHeap, st.heap)
      | _ => none
    -- 1. Label 0 normal completion (non-suspending snapTo): increments & decrements reentrancyCount.
    (∃ endSt,
      Jvm.runJvmResWithHandlers handleHooks SelectionDraggableHandleState_confirmValueChange_1_2_invokeSuspend_handlers
        (fun _ _ => none) 120 SelectionDraggableHandleState_confirmValueChange_1_2_invokeSuspend_prog
        (initHandleState [(0, .heapRef 0), (1, .ext .unitObj)] (mkHp c false) (mkJh 0)) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.reentrancy 0 = c ∧
      endSt.heap.snapToCalls = [(20, .ext (.boxedIntOffset expectedSnap))] ∧
      getFieldAt? endSt.jvmHeap 0 "label" = some (.i32 1)) ∧
    -- 2. Label 0 suspension: leaves reentrancyCount incremented (`c + 1`) and returns COROUTINE_SUSPENDED.
    (∃ endSt,
      Jvm.runJvmResWithHandlers handleHooks SelectionDraggableHandleState_confirmValueChange_1_2_invokeSuspend_handlers
        (fun _ _ => none) 100 SelectionDraggableHandleState_confirmValueChange_1_2_invokeSuspend_prog
        (initHandleState [(0, .heapRef 0), (1, .ext .unitObj)] (mkHp c true) (mkJh 0)) =
        some (.returned (.ext .coroutineSuspended), endSt) ∧
      endSt.heap.reentrancy 0 = c + 1 ∧
      getFieldAt? endSt.jvmHeap 0 "label" = some (.i32 1)) ∧
    -- 3. Label 1 normal resume: decrements reentrancyCount back to `c` and returns Unit.
    (∃ endSt,
      Jvm.runJvmResWithHandlers handleHooks SelectionDraggableHandleState_confirmValueChange_1_2_invokeSuspend_handlers
        (fun _ _ => none) 60 SelectionDraggableHandleState_confirmValueChange_1_2_invokeSuspend_prog
        (initHandleState [(0, .heapRef 0), (1, .ext .unitObj)] (mkHp (c + 1) false) (mkJh 1)) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.reentrancy 0 = c) ∧
    -- 4. Label 0 exception inside `snapTo`: caught by handler `[7, 64) -> 87`, restores reentrancyCount, rethrows.
    (∃ endSt,
      Jvm.runJvmResWithHandlers handleHooks SelectionDraggableHandleState_confirmValueChange_1_2_invokeSuspend_handlers
        throwOnSnapTo 120 SelectionDraggableHandleState_confirmValueChange_1_2_invokeSuspend_prog
        (initHandleState [(0, .heapRef 0), (1, .ext .unitObj)] (mkHp c false) (mkJh 0)) =
        some (.thrown (.ext (.thrownEx exId)), endSt) ∧
      endSt.heap.reentrancy 0 = c) ∧
    -- 5. Label 1 exception inside `ResultKt.throwOnFailure`: caught by handler `[69, 74) -> 87`, restores reentrancyCount, rethrows.
    (∃ endSt,
      Jvm.runJvmResWithHandlers handleHooks SelectionDraggableHandleState_confirmValueChange_1_2_invokeSuspend_handlers
        throwOnResumeFailure 60 SelectionDraggableHandleState_confirmValueChange_1_2_invokeSuspend_prog
        (initHandleState [(0, .heapRef 0), (1, .ext .unitObj)] (mkHp (c + 1) false) (mkJh 1)) =
        some (.thrown (.ext (.thrownEx exId)), endSt) ∧
      endSt.heap.reentrancy 0 = c) ∧
    -- 6. Invalid label (2): throws IllegalStateException uncaught.
    (∃ endSt,
      Jvm.runJvmResWithHandlers handleHooks SelectionDraggableHandleState_confirmValueChange_1_2_invokeSuspend_handlers
        (fun _ _ => none) 30 SelectionDraggableHandleState_confirmValueChange_1_2_invokeSuspend_prog
        (initHandleState [(0, .heapRef 0), (1, .ext .unitObj)] (mkHp c false) (mkJh 2)) =
        some (.thrown (.heapRef 2), endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance "java/lang/IllegalStateException" []) ∧
      endSt.heap.lastIllegalStateMsg = some "call to 'resume' before 'invoke' with coroutine") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast
    · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · refine ⟨?_, ?_, rfl⟩
      · exact hhs_add_one_sub_one c
      · simp only [List.nil_append, hhs_signExtend_u32_shl32, hhs_signExtend_u32_and_low32,
          hhsPackIntOffset, hhsIntOffsetX, hhsIntOffsetY]
  · jvm_to_fast
    · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact hhs_add_one_sub_one c
  · jvm_to_fast
    · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact hhs_add_one_sub_one c
  · jvm_to_fast
    · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact hhs_add_one_sub_one c
  · jvm_to_fast
    · dsimp only [initHandleState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
    · exact ⟨rfl, rfl⟩

end UiCells.KotlinJvmVerification

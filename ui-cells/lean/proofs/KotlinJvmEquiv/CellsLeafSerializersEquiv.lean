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
set_option maxHeartbeats 800000

/-!
# Formal JVM Bytecode Verification of `:ui-cells` Remaining Serializer & Companion Leaf Classes

Covers all 30 lifted JVM programs across 8 leaf classes:
1. `MutableCellWindowViewportStateImpl$Serializer` (7 methods)
2. `MutableCellWindowViewportStateImpl$Serializer$1` (3 methods)
3. `MutableCellWindowViewportStateImpl$Serializer$2` (4 methods)
4. `MutableCellWindowViewportStateImpl$Serializer$special$$inlined$SurrogatingSerializer$default$1` (4 methods)
5. `MutableSelectionStateHolderImpl$Serializer$1` (3 methods)
6. `MutableSelectionStateHolderImpl$Serializer$2` (4 methods)
7. `SelectionState$SelectingBox$Companion` (3 methods)
8. `TrackingCellWindowViewportState$Companion` (2 methods)
-/

private abbrev lserClsVpState : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl"
private abbrev lserClsVpSer : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Serializer"
private abbrev lserClsVpSer1 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Serializer$1"
private abbrev lserClsVpSer2 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Serializer$2"
private abbrev lserClsVpSurrSer : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Serializer$special$$inlined$SurrogatingSerializer$default$1"
private abbrev lserClsVpSurr : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate"
private abbrev lserClsVpSurrComp : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate$Companion"
private abbrev lserClsSelHolder : String :=
  "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl"
private abbrev lserClsSelSer1 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer$1"
private abbrev lserClsSelSer2 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer$2"
private abbrev lserClsSelSurr : String :=
  "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate"
private abbrev lserClsSelBoxComp : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$Companion"
private abbrev lserClsTrackComp : String :=
  "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState$Companion"

inductive LserExt where
  | vpSurrCompanion
  | kSerializer (tag : String)
  | serialDescriptor (name : String)
  | encoder (id : Nat)
  | decoder (id : Nat)
  | kClass (cls : String)
  | fnRef (tag : String)
  | vpState (id : Nat)
  | vpSurrogate (id : Nat)
  | selHolder (id : Nat)
  | selSurrogate (id : Nat)
  deriving Repr, Inhabited

abbrev LserVal := Jvm.JvmVal LserExt

structure LserHeap where
  encoded : List (String × LserVal) := []
  decodedVal : LserVal := .ext (.vpSurrogate 0)
  deriving Inhabited

abbrev LserState := Jvm.JvmState LserExt LserHeap

def initLserState (slots : List (Nat × LserVal))
    (hp : LserHeap := {}) (jh : Jvm.JvmHeap LserExt := {}) : LserState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def lserIsSubtypeOf (subCls supCls : String) : Bool :=
  match supCls with
  | "kotlinx/serialization/KSerializer" =>
    subCls == lserClsVpSurrSer || subCls == "kotlinx/serialization/SealedClassSerializer"
  | "kotlin/jvm/functions/Function1" =>
    subCls == lserClsVpSer1 || subCls == lserClsVpSer2 ||
    subCls == lserClsSelSer1 || subCls == lserClsSelSer2
  | _ => Jvm.defaultIsSubtypeOf subCls supCls

private def lserCheckCast (cls : String) (v : LserVal) : Option LserVal :=
  match cls, v with
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", .ext (.vpState _) => some v
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", .heapRef _ => some v
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate", .ext (.vpSurrogate _) => some v
  | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl", .ext (.selHolder _) => some v
  | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl", .heapRef _ => some v
  | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Surrogate", .ext (.selSurrogate _) => some v
  | "kotlin/jvm/functions/Function1", .ext (.fnRef _) => some v
  | "kotlinx/serialization/KSerializer", .ext (.kSerializer _) => some v
  | "kotlinx/serialization/KSerializer", .heapRef _ => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def lserMkHooks
    (runInvokeSpecial : LserState → String → String → String →
      Option (Option LserState ⊕ Option LserVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : LserState → String → String → String →
      Option (Option LserState ⊕ Option LserVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks LserExt LserHeap where
  isSubtypeOf := lserIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf fun cls e =>
    match cls, e with
    | "kotlin/reflect/KClass", .kClass _ => true
    | "kotlinx/serialization/KSerializer", .kSerializer _ => true
    | _, _ => false
  checkCast := lserCheckCast
  resolveStatic st cls field _desc :=
    match cls with
    | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate" =>
      match field with | "Companion" => some (.ext .vpSurrCompanion) | _ => none
    | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Serializer$1" =>
      match field with | "INSTANCE" => some (.ext (.fnRef "vpToSurr")) | _ => none
    | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Serializer$2" =>
      match field with | "INSTANCE" => some (.ext (.fnRef "vpFromSurr")) | _ => none
    | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox$$serializer" =>
      match field with | "INSTANCE" => some (.ext (.kSerializer "FixedSelectingBox")) | _ => none
    | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox$$serializer" =>
      match field with | "INSTANCE" => some (.ext (.kSerializer "TransientSelectingBox")) | _ => none
    | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeStatic st cls method _desc :=
    match method with
    | "checkNotNullParameter" =>
      match st.stack with
      | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _ =>
      match cls with
      | "kotlinx/serialization/descriptors/SerialDescriptorsKt" =>
        match method, st.stack with
        | "SerialDescriptor", .ext (.serialDescriptor orig) :: .str name :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.serialDescriptor (name ++ ":" ++ orig)) :: rest })
        | _, _ => .inr none
      | "kotlin/jvm/internal/Reflection" =>
        match method, st.stack with
        | "getOrCreateKotlinClass", .classRef c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.kClass c) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl" =>
        match method, st.stack with
        | "access$getSurrogate", .ext (.vpState id) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.vpSurrogate id) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl" =>
        match method, st.stack with
        | "access$getSurrogate", .ext (.selHolder id) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.selSurrogate id) :: rest })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Object" =>
        match method, st.stack with
        | "<init>", _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | "kotlin/jvm/internal/PropertyReference1Impl" =>
        match method, st.stack with
        | "<init>", _flags :: .str sig :: .str name :: .classRef owner :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "owner" (.str owner)
          let h2 := h1.writeField addr "name" (.str name)
          let h3 := h2.writeField addr "signature" (.str sig)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
        | _, _ => .inr none
      | "kotlin/jvm/internal/FunctionReferenceImpl" =>
        match method, st.stack with
        | "<init>", _flags :: .str sig :: .str name :: .classRef owner :: .i32 arity :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "arity" (.i32 arity)
          let h2 := h1.writeField addr "owner" (.str owner)
          let h3 := h2.writeField addr "name" (.str name)
          let h4 := h3.writeField addr "signature" (.str sig)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h4 })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl" =>
        match method, st.stack with
        | "<init>", _marker :: surr :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "fromSurrogate" surr
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl" =>
        match method, st.stack with
        | "<init>", _marker :: surr :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "fromSurrogate" surr
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
        | _, _ => .inr none
      | "kotlinx/serialization/SealedClassSerializer" =>
        match method, st.stack with
        | "<init>", annos :: subSers :: subCls :: baseCls :: .str serialName :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "serialName" (.str serialName)
          let h2 := h1.writeField addr "baseClass" baseCls
          let h3 := h2.writeField addr "subclasses" subCls
          let h4 := h3.writeField addr "subclassSerializers" subSers
          let h5 := h4.writeField addr "annotations" annos
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h5 })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate$Companion" =>
        match method, st.stack with
        | "serializer", .ext .vpSurrCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.kSerializer "vpSurrogate") :: rest })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "kotlinx/serialization/KSerializer" =>
      match method, st.stack with
      | "getDescriptor", .ext (.kSerializer tag) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.serialDescriptor tag) :: rest })
      | "serialize", v :: .ext (.encoder _) :: .ext (.kSerializer tag) :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := rest,
          heap := { st.heap with encoded := (tag, v) :: st.heap.encoded } })
      | "deserialize", .ext (.decoder _) :: .ext (.kSerializer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := st.heap.decodedVal :: rest })
      | _, _ => .inr none
    | "kotlin/jvm/functions/Function1" =>
      match method, st.stack with
      | "invoke", .ext (.vpState id) :: .ext (.fnRef "vpToSurr") :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.vpSurrogate id) :: rest })
      | "invoke", .ext (.vpSurrogate id) :: .ext (.fnRef "vpFromSurr") :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.vpState id) :: rest })
      | _, _ => .inr none
    | _ => .inr none

private def lserBaseHooks : Jvm.JvmHooks LserExt LserHeap := lserMkHooks

private def lserL1Hooks : Jvm.JvmHooks LserExt LserHeap :=
  lserMkHooks
    (runInvokeSpecial := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Serializer$special$$inlined$SurrogatingSerializer$default$1",
        "<init>", fTo :: fFrom :: sSer :: name :: self :: rest =>
        match Jvm.runJvmRes lserBaseHooks 30
            MutableCellWindowViewportStateImpl_Serializer_special__inlined_SurrogatingSerializer_default_1_init_prog
            (initLserState [(0, self), (1, name), (2, sSer), (3, fFrom), (4, fTo)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Serializer$1",
        "<init>", self :: rest =>
        match Jvm.runJvmRes lserBaseHooks 15 MutableCellWindowViewportStateImpl_Serializer_1_init_prog
            (initLserState [(0, self)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Serializer$2",
        "<init>", self :: rest =>
        match Jvm.runJvmRes lserBaseHooks 15 MutableCellWindowViewportStateImpl_Serializer_2_init_prog
            (initLserState [(0, self)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer$1",
        "<init>", self :: rest =>
        match Jvm.runJvmRes lserBaseHooks 15 MutableSelectionStateHolderImpl_Serializer_1_init_prog
            (initLserState [(0, self)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer$2",
        "<init>", self :: rest =>
        match Jvm.runJvmRes lserBaseHooks 15 MutableSelectionStateHolderImpl_Serializer_2_init_prog
            (initLserState [(0, self)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$Companion",
        "<init>", self :: rest =>
        match Jvm.runJvmRes lserBaseHooks 10 SelectionState_SelectingBox_Companion_init_prog
            (initLserState [(0, self)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState$Companion",
        "<init>", self :: rest =>
        match Jvm.runJvmRes lserBaseHooks 10 TrackingCellWindowViewportState_Companion_init_prog
            (initLserState [(0, self)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)
    (runInvokeVirtual := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Serializer",
        "serialize", v :: enc :: self :: rest =>
        match Jvm.runJvmRes lserBaseHooks 20 MutableCellWindowViewportStateImpl_Serializer_serialize_prog
            (initLserState [(0, self), (1, enc), (2, v)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Serializer",
        "deserialize", dec :: self :: rest =>
        match Jvm.runJvmRes lserBaseHooks 20 MutableCellWindowViewportStateImpl_Serializer_deserialize_prog
            (initLserState [(0, self), (1, dec)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Serializer$2",
        "invoke", surr :: self :: rest =>
        match Jvm.runJvmRes lserBaseHooks 20 MutableCellWindowViewportStateImpl_Serializer_2_invoke_prog
            (initLserState [(0, self), (1, surr)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Serializer$2",
        "invoke", surr :: self :: rest =>
        match Jvm.runJvmRes lserBaseHooks 20 MutableSelectionStateHolderImpl_Serializer_2_invoke_prog
            (initLserState [(0, self), (1, surr)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

private def lserL2Hooks : Jvm.JvmHooks LserExt LserHeap :=
  lserMkHooks
    (runInvokeSpecial := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Serializer",
        "<init>", self :: rest =>
        match Jvm.runJvmRes lserL1Hooks 40 MutableCellWindowViewportStateImpl_Serializer_init_prog
            (initLserState [(0, self)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

/-- Formal JVM bytecode equivalence for `MutableCellWindowViewportStateImpl$Serializer`,
    its `$1`/`$2` function references, and its inlined `SurrogatingSerializer` (18 methods). -/
theorem mutableCellWindowViewportStateImpl_serializer_equiv (id : Nat) :
    let jhDel : Jvm.JvmHeap LserExt :=
      { objects := #[.instance lserClsVpSer [("$$delegate_0", .ext (.kSerializer "vpDelegate"))]] }
    let jhSurr : Jvm.JvmHeap LserExt :=
      { objects := #[.instance lserClsVpSurrSer
          [("$surrogateSerializer", .ext (.kSerializer "vpSurrogate")),
           ("$convertFromSurrogate", .ext (.fnRef "vpFromSurr")),
           ("$convertToSurrogate", .ext (.fnRef "vpToSurr")),
           ("descriptor", .ext (.serialDescriptor "vp:vpSurrogate"))]] }
    -- Serializer.<clinit> -> <init> -> SurrogatingSerializer.<init>
    (∃ s, Jvm.runJvmRes lserL2Hooks 30 MutableCellWindowViewportStateImpl_Serializer_clinit_prog
      (initLserState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? lserClsVpSer "INSTANCE" = some (.heapRef 0) ∧
      s.jvmHeap.readField? (.heapRef 0) "$$delegate_0" = some (.heapRef 1) ∧
      s.jvmHeap.readField? (.heapRef 1) "descriptor" =
        some (.ext (.serialDescriptor "com.alexvanyo.composelife.ui.cells.MutableCellWindowViewportStateImpl:vpSurrogate"))) ∧
    -- Serializer.getDescriptor / serialize / deserialize / bridge methods
    (∃ s, Jvm.runJvmRes lserBaseHooks 15 MutableCellWindowViewportStateImpl_Serializer_getDescriptor_prog
      (initLserState [(0, .heapRef 0)] {} jhDel) = some (.ext (.serialDescriptor "vpDelegate"), s)) ∧
    (∃ s, Jvm.runJvmRes lserBaseHooks 20 MutableCellWindowViewportStateImpl_Serializer_serialize_prog
      (initLserState [(0, .heapRef 0), (1, .ext (.encoder 0)), (2, .ext (.vpState id))] {} jhDel) =
      some (.unit, s) ∧
      s.heap.encoded = [("vpDelegate", .ext (.vpState id))]) ∧
    (∃ s, Jvm.runJvmRes lserBaseHooks 20 MutableCellWindowViewportStateImpl_Serializer_deserialize_prog
      (initLserState [(0, .heapRef 0), (1, .ext (.decoder 0))] { decodedVal := .ext (.vpState id) } jhDel) =
      some (.ext (.vpState id), s)) ∧
    (∃ s, Jvm.runJvmRes lserL1Hooks 20 MutableCellWindowViewportStateImpl_Serializer_serialize_1_prog
      (initLserState [(0, .heapRef 0), (1, .ext (.encoder 0)), (2, .ext (.vpState id))] {} jhDel) =
      some (.unit, s) ∧
      s.heap.encoded = [("vpDelegate", .ext (.vpState id))]) ∧
    (∃ s, Jvm.runJvmRes lserL1Hooks 20 MutableCellWindowViewportStateImpl_Serializer_deserialize_1_prog
      (initLserState [(0, .heapRef 0), (1, .ext (.decoder 0))] { decodedVal := .ext (.vpState id) } jhDel) =
      some (.ext (.vpState id), s)) ∧
    -- SurrogatingSerializer$default$1 getDescriptor / serialize / deserialize
    (∃ s, Jvm.runJvmRes lserBaseHooks 15
      MutableCellWindowViewportStateImpl_Serializer_special__inlined_SurrogatingSerializer_default_1_getDescriptor_prog
      (initLserState [(0, .heapRef 0)] {} jhSurr) = some (.ext (.serialDescriptor "vp:vpSurrogate"), s)) ∧
    (∃ s, Jvm.runJvmRes lserBaseHooks 25
      MutableCellWindowViewportStateImpl_Serializer_special__inlined_SurrogatingSerializer_default_1_serialize_prog
      (initLserState [(0, .heapRef 0), (1, .ext (.encoder 0)), (2, .ext (.vpState id))] {} jhSurr) =
      some (.unit, s) ∧
      s.heap.encoded = [("vpSurrogate", .ext (.vpSurrogate id))]) ∧
    (∃ s, Jvm.runJvmRes lserBaseHooks 25
      MutableCellWindowViewportStateImpl_Serializer_special__inlined_SurrogatingSerializer_default_1_deserialize_prog
      (initLserState [(0, .heapRef 0), (1, .ext (.decoder 0))] { decodedVal := .ext (.vpSurrogate id) } jhSurr) =
      some (.ext (.vpState id), s)) ∧
    -- Serializer$1 <clinit> & get
    (∃ s, Jvm.runJvmRes lserL1Hooks 20 MutableCellWindowViewportStateImpl_Serializer_1_clinit_prog
      (initLserState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? lserClsVpSer1 "INSTANCE" = some (.heapRef 0) ∧
      s.jvmHeap.readField? (.heapRef 0) "name" = some (.str "surrogate")) ∧
    (∃ s, Jvm.runJvmRes lserBaseHooks 15 MutableCellWindowViewportStateImpl_Serializer_1_get_prog
      (initLserState [(0, .heapRef 0), (1, .ext (.vpState id))] {} {}) = some (.ext (.vpSurrogate id), s)) ∧
    -- Serializer$2 <clinit>, invoke, bridge invoke_1
    (∃ s, Jvm.runJvmRes lserL1Hooks 20 MutableCellWindowViewportStateImpl_Serializer_2_clinit_prog
      (initLserState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? lserClsVpSer2 "INSTANCE" = some (.heapRef 0) ∧
      s.jvmHeap.readField? (.heapRef 0) "name" = some (.str "<init>")) ∧
    (∃ s, Jvm.runJvmRes lserL1Hooks 25 MutableCellWindowViewportStateImpl_Serializer_2_invoke_1_prog
      (initLserState [(0, .heapRef 0), (1, .ext (.vpSurrogate id))] {} {}) = some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "fromSurrogate" = some (.ext (.vpSurrogate id))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Formal JVM bytecode equivalence for `MutableSelectionStateHolderImpl$Serializer$1`/`$2`,
    `SelectionState$SelectingBox$Companion`, and `TrackingCellWindowViewportState$Companion` (12 methods). -/
theorem cells_leaf_serializers_and_companions_equiv (id : Nat) :
    -- MutableSelectionStateHolderImpl$Serializer$1
    (∃ s, Jvm.runJvmRes lserL1Hooks 20 MutableSelectionStateHolderImpl_Serializer_1_clinit_prog
      (initLserState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? lserClsSelSer1 "INSTANCE" = some (.heapRef 0) ∧
      s.jvmHeap.readField? (.heapRef 0) "name" = some (.str "surrogate")) ∧
    (∃ s, Jvm.runJvmRes lserBaseHooks 15 MutableSelectionStateHolderImpl_Serializer_1_get_prog
      (initLserState [(0, .heapRef 0), (1, .ext (.selHolder id))] {} {}) = some (.ext (.selSurrogate id), s)) ∧
    -- MutableSelectionStateHolderImpl$Serializer$2
    (∃ s, Jvm.runJvmRes lserL1Hooks 20 MutableSelectionStateHolderImpl_Serializer_2_clinit_prog
      (initLserState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? lserClsSelSer2 "INSTANCE" = some (.heapRef 0) ∧
      s.jvmHeap.readField? (.heapRef 0) "name" = some (.str "<init>")) ∧
    (∃ s, Jvm.runJvmRes lserL1Hooks 25 MutableSelectionStateHolderImpl_Serializer_2_invoke_1_prog
      (initLserState [(0, .heapRef 0), (1, .ext (.selSurrogate id))] {} {}) = some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "fromSurrogate" = some (.ext (.selSurrogate id))) ∧
    -- SelectionState$SelectingBox$Companion
    (∃ s, Jvm.runJvmRes lserL1Hooks 20 SelectionState_SelectingBox_Companion_clinit_prog
      (initLserState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? lserClsSelBoxComp "$$INSTANCE" = some (.heapRef 0)) ∧
    (∃ s, Jvm.runJvmRes lserBaseHooks 50 SelectionState_SelectingBox_Companion_serializer_prog
      (initLserState [(0, .heapRef 0)] {} {}) = some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "serialName" =
        some (.str "com.alexvanyo.composelife.ui.cells.SelectionState.SelectingBox") ∧
      s.jvmHeap.readField? (.heapRef 0) "baseClass" =
        some (.ext (.kClass "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox"))) ∧
    -- TrackingCellWindowViewportState$Companion
    (∃ s, Jvm.runJvmRes lserL1Hooks 20 TrackingCellWindowViewportState_Companion_clinit_prog
      (initLserState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? lserClsTrackComp "$$INSTANCE" = some (.heapRef 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Direct JVM bytecode equivalence for the 10 serializer/companion constructors and typed `invoke`
    methods in `:ui-cells` leaf serializer classes. -/
theorem cellsLeafSerializers_direct_inits_and_invokes_equiv (id : Nat) :
    let jhBlank (cls : String) : Jvm.JvmHeap LserExt := { objects := #[.instance cls []] }
    (∃ s, Jvm.runJvmRes lserL1Hooks 40 MutableCellWindowViewportStateImpl_Serializer_init_prog
      (initLserState [(0, .heapRef 0)] {} (jhBlank lserClsVpSer)) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "$$delegate_0" = some (.heapRef 1)) ∧
    (∃ s, Jvm.runJvmRes lserBaseHooks 30
      MutableCellWindowViewportStateImpl_Serializer_special__inlined_SurrogatingSerializer_default_1_init_prog
      (initLserState [(0, .heapRef 0), (1, .str "vp"), (2, .ext (.kSerializer "vpSurrogate")),
                      (3, .ext (.fnRef "vpFromSurr")), (4, .ext (.fnRef "vpToSurr"))]
        {} (jhBlank lserClsVpSurrSer)) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "descriptor" = some (.ext (.serialDescriptor "vp:vpSurrogate"))) ∧
    (∃ s, Jvm.runJvmRes lserBaseHooks 15 MutableCellWindowViewportStateImpl_Serializer_1_init_prog
      (initLserState [(0, .heapRef 0)] {} (jhBlank lserClsVpSer1)) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "name" = some (.str "surrogate")) ∧
    (∃ s, Jvm.runJvmRes lserBaseHooks 15 MutableCellWindowViewportStateImpl_Serializer_2_init_prog
      (initLserState [(0, .heapRef 0)] {} (jhBlank lserClsVpSer2)) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "name" = some (.str "<init>")) ∧
    (∃ s, Jvm.runJvmRes lserBaseHooks 20 MutableCellWindowViewportStateImpl_Serializer_2_invoke_prog
      (initLserState [(0, .heapRef 0), (1, .ext (.vpSurrogate id))] {} {}) = some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "fromSurrogate" = some (.ext (.vpSurrogate id))) ∧
    (∃ s, Jvm.runJvmRes lserBaseHooks 15 MutableSelectionStateHolderImpl_Serializer_1_init_prog
      (initLserState [(0, .heapRef 0)] {} (jhBlank lserClsSelSer1)) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "name" = some (.str "surrogate")) ∧
    (∃ s, Jvm.runJvmRes lserBaseHooks 15 MutableSelectionStateHolderImpl_Serializer_2_init_prog
      (initLserState [(0, .heapRef 0)] {} (jhBlank lserClsSelSer2)) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "name" = some (.str "<init>")) ∧
    (∃ s, Jvm.runJvmRes lserBaseHooks 20 MutableSelectionStateHolderImpl_Serializer_2_invoke_prog
      (initLserState [(0, .heapRef 0), (1, .ext (.selSurrogate id))] {} {}) = some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "fromSurrogate" = some (.ext (.selSurrogate id))) ∧
    (∃ s, Jvm.runJvmRes lserBaseHooks 10 SelectionState_SelectingBox_Companion_init_prog
      (initLserState [(0, .heapRef 0)] {} (jhBlank lserClsSelBoxComp)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes lserBaseHooks 10 TrackingCellWindowViewportState_Companion_init_prog
      (initLserState [(0, .heapRef 0)] {} (jhBlank lserClsTrackComp)) = some (.unit, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

end UiCells.KotlinJvmVerification

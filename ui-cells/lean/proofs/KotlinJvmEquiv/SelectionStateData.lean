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
import JvmSemantics
import ComposeLife.UiCells.Contract
import KotlinJvmBytecode

namespace UiCells.KotlinJvmVerification

open UiCells.JvmVerification
open UiCells.KotlinJvmBytecode

set_option maxRecDepth 8000

/-! ### Class Name Constants -/

private abbrev clsSelState : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState"
private abbrev clsSelStateComp : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$Companion"
private abbrev clsNoSel : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$NoSelection"
private abbrev clsSelectingBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox"
private abbrev clsSelectingBoxComp : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$Companion"
private abbrev clsFixedBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox"
private abbrev clsFixedBoxComp : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox$Companion"
private abbrev clsFixedBoxSer : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox$$serializer"
private abbrev clsTransientBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox"
private abbrev clsTransientBoxComp : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox$Companion"
private abbrev clsTransientBoxSer : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox$$serializer"
private abbrev clsSelection : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$Selection"
private abbrev clsSelectionComp : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$Selection$Companion"
private abbrev clsSelectionSer : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$Selection$$serializer"
private abbrev clsSelHolder1 : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionStateKt$SelectionStateHolder$1"
private abbrev clsIntOffsetSer : String :=
  "com/alexvanyo/composelife/serialization/IntOffsetSerializer"
private abbrev clsRectSer : String :=
  "com/alexvanyo/composelife/serialization/RectSerializer"
private abbrev clsJsonCellStateSer : String :=
  "com/alexvanyo/composelife/model/JsonCellStateSerialization"
private abbrev clsIntSer : String :=
  "kotlinx/serialization/internal/IntSerializer"
private abbrev clsKSer : String :=
  "kotlinx/serialization/KSerializer"
private abbrev clsPluginDesc : String :=
  "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
private abbrev clsObjSer : String :=
  "kotlinx/serialization/internal/ObjectSerializer"
private abbrev clsUnknownFieldEx : String :=
  "kotlinx/serialization/UnknownFieldException"

/-! ### Self-Contained Extension Values, Heap, Subtyping, and Hooks -/

inductive SelDataExt where
  | rect (id : Nat)
  | cellState (id : Nat)
  | boxedIntOffset (packed : UInt64)
  | sessionValue (id : Nat)
  | lazyModePublication
  deriving DecidableEq, Repr, Inhabited

abbrev SelVal := Jvm.JvmVal SelDataExt

structure SelDataHeap where
  intOffsetHash : UInt64 → UInt32 := fun v => (v ^^^ (v >>> 32)).toUInt32
  intOffsetToString : UInt64 → String := fun v => "IntOffset(" ++ toString v ++ ")"
  rectHash : Nat → UInt32 := fun _ => 0
  rectToString : Nat → String := fun id => "Rect#" ++ toString id
  cellStateHash : Nat → UInt32 := fun _ => 0
  cellStateToString : Nat → String := fun id => "CellState#" ++ toString id

abbrev SelState := Jvm.JvmState SelDataExt SelDataHeap

def initSelDataState (slots : List (Nat × SelVal))
    (hp : SelDataHeap := {}) (jh : Jvm.JvmHeap SelDataExt := {}) : SelState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def selGetField? (jh : Jvm.JvmHeap SelDataExt) (addr : Nat) (field : String) : Option SelVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

private def updateInstInList (f : String → List (String × SelVal) → Option (Jvm.HeapObj SelDataExt)) :
    List (Jvm.HeapObj SelDataExt) → Nat → Option (List (Jvm.HeapObj SelDataExt))
  | [], _ => none
  | obj :: objs, 0 =>
    match obj with
    | .instance c fs => (f c fs).map (· :: objs)
    | _ => none
  | obj :: objs, n + 1 => (updateInstInList f objs n).map (obj :: ·)

private def selHeapUpdateInst (h : Jvm.JvmHeap SelDataExt) (addr : Nat)
    (f : String → List (String × SelVal) → Option (Jvm.HeapObj SelDataExt)) :
    Option (Jvm.JvmHeap SelDataExt) :=
  match h with
  | ⟨⟨objs⟩, statics⟩ => (updateInstInList f objs addr).map fun objs' => ⟨⟨objs'⟩, statics⟩

private def selDataBeqExt : SelDataExt → SelDataExt → Bool
  | .rect a, .rect b => a == b
  | .cellState a, .cellState b => a == b
  | .boxedIntOffset a, .boxedIntOffset b => a == b
  | .sessionValue a, .sessionValue b => a == b
  | .lazyModePublication, .lazyModePublication => true
  | _, _ => false

private def selDataRefEq? : SelDataExt → SelDataExt → Option Bool
  | .lazyModePublication, .lazyModePublication => some true
  | .lazyModePublication, _ | _, .lazyModePublication => some false
  | _, _ => none

private def selDataFormatConcatArg (jh : Jvm.JvmHeap SelDataExt) (hp : SelDataHeap) :
    SelVal → Option String
  | .ext (.rect id) => some (hp.rectToString id)
  | .ext (.cellState id) => some (hp.cellStateToString id)
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox" fs) =>
      match fs.lookup "rect" with
      | some (.ext (.rect id)) =>
        some ("TransientSelectingBox(rect=" ++ hp.rectToString id ++ ")")
      | _ => none
    | _ => none
  | _ => none

private def selDataCheckCast (cls : String) (v : SelVal) : Option SelVal :=
  match cls, v with
  | "androidx/compose/ui/geometry/Rect", .ext (.rect _) => some v
  | "androidx/compose/ui/unit/IntOffset", .ext (.boxedIntOffset _) => some v
  | "com/alexvanyo/composelife/model/CellState", .ext (.cellState _) => some v
  | "com/alexvanyo/composelife/sessionvalue/SessionValue", .ext (.sessionValue _) => some v
  | "kotlin/LazyThreadSafetyMode", .ext .lazyModePublication => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def selDataResolveStatic (st : SelState) (cls field _desc : String) : Option SelVal :=
  match cls, field with
  | "kotlin/LazyThreadSafetyMode", "PUBLICATION" => some (.ext .lazyModePublication)
  | _, _ => st.jvmHeap.getStatic? cls field

private def selDataStepNewClass (st : SelState) (cls : String) :
    Option SelState ⊕ Option SelVal :=
  let (addr, h') := st.jvmHeap.alloc (.instance cls [])
  .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })

private def idxFieldKey : Nat → String
  | 0 => "idx:0"
  | 1 => "idx:1"
  | 2 => "idx:2"
  | 3 => "idx:3"
  | 4 => "idx:4"
  | n => "idx:" ++ toString n

private def serFieldKey : Nat → String
  | 0 => "s:0"
  | 1 => "s:1"
  | 2 => "s:2"
  | 3 => "s:3"
  | n => "s:" ++ toString n

private def intFieldKey : Nat → String
  | 0 => "i:0"
  | 1 => "i:1"
  | 2 => "i:2"
  | 3 => "i:3"
  | n => "i:" ++ toString n

private def nserFieldKey : Nat → String
  | 0 => "ns:0"
  | 1 => "ns:1"
  | 2 => "ns:2"
  | 3 => "ns:3"
  | n => "ns:" ++ toString n

private def selDataStepInvokeInterface (st : SelState) (cls method desc : String) :
    Option SelState ⊕ Option SelVal :=
  match cls with
  | "kotlinx/serialization/encoding/CompositeDecoder" =>
    match method, desc, st.stack with
    | "decodeElementIndex", "(Lkotlinx/serialization/descriptors/SerialDescriptor;)I",
        _descVal :: .heapRef addr :: rest =>
      match st.jvmHeap with
      | ⟨⟨objs⟩, statics⟩ =>
        match objs[addr]? with
        | some (.instance _ fs) =>
          match fs.lookup "idxPos" with
          | some (.i32 pos) =>
            match fs.lookup (idxFieldKey pos.toNat) with
            | some (.i32 nextIdx) =>
              match updateInstInList (fun c' fs' => some (.instance c' (("idxPos", .i32 (pos + 1)) :: fs'))) objs addr with
              | some objs' =>
                .inl (some { st with pc := st.pc + 1, stack := .i32 nextIdx :: rest, jvmHeap := ⟨⟨objs'⟩, statics⟩ })
              | none => .inr none
            | _ => .inr none
          | _ => .inr none
        | _ => .inr none
    | "decodeSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/DeserializationStrategy;Ljava/lang/Object;)Ljava/lang/Object;",
        _prev :: _deser :: idxVal :: _descVal :: .heapRef addr :: rest =>
      match idxVal.asI32? with
      | some idx =>
        match selGetField? st.jvmHeap addr (serFieldKey idx.toNat) with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | none => .inr none
    | "decodeIntElement", "(Lkotlinx/serialization/descriptors/SerialDescriptor;I)I",
        idxVal :: _descVal :: .heapRef addr :: rest =>
      match idxVal.asI32? with
      | some idx =>
        match selGetField? st.jvmHeap addr (intFieldKey idx.toNat) with
        | some (.i32 n) => .inl (some { st with pc := st.pc + 1, stack := .i32 n :: rest })
        | _ => .inr none
      | none => .inr none
    | "decodeNullableSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/DeserializationStrategy;Ljava/lang/Object;)Ljava/lang/Object;",
        _prev :: _deser :: idxVal :: _descVal :: .heapRef addr :: rest =>
      match idxVal.asI32? with
      | some idx =>
        match selGetField? st.jvmHeap addr (nserFieldKey idx.toNat) with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | none => .inr none
    | "decodeSequentially", "()Z", .heapRef addr :: rest =>
      match selGetField? st.jvmHeap addr "decodeSeq" with
      | some (.bool b) => .inl (some { st with pc := st.pc + 1, stack := .bool b :: rest })
      | _ => .inr none
    | "endStructure", "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        descVal :: .heapRef addr :: rest =>
      match selHeapUpdateInst st.jvmHeap addr (fun c fs => some (.instance c (("end", descVal) :: fs))) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/encoding/CompositeEncoder" =>
    match method, desc, st.stack with
    | "encodeSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/SerializationStrategy;Ljava/lang/Object;)V",
        v :: _ser :: idxVal :: _descVal :: .heapRef addr :: rest =>
      match idxVal.asI32? with
      | some idx =>
        match selHeapUpdateInst st.jvmHeap addr (fun c fs =>
            some (.instance c ((serFieldKey idx.toNat, v) :: fs))) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | "encodeIntElement", "(Lkotlinx/serialization/descriptors/SerialDescriptor;II)V",
        intVal :: idxVal :: _descVal :: .heapRef addr :: rest =>
      match idxVal.asI32?, intVal.asI32? with
      | some idx, some n =>
        match selHeapUpdateInst st.jvmHeap addr (fun c fs =>
            some (.instance c ((intFieldKey idx.toNat, .i32 n) :: fs))) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | _, _ => .inr none
    | "encodeNullableSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/SerializationStrategy;Ljava/lang/Object;)V",
        v :: _ser :: idxVal :: _descVal :: .heapRef addr :: rest =>
      match idxVal.asI32? with
      | some idx =>
        match selHeapUpdateInst st.jvmHeap addr (fun c fs =>
            some (.instance c ((nserFieldKey idx.toNat, v) :: fs))) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | "endStructure", "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        descVal :: .heapRef addr :: rest =>
      match selHeapUpdateInst st.jvmHeap addr (fun c fs => some (.instance c (("end", descVal) :: fs))) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/encoding/Decoder" =>
    match method, desc, st.stack with
    | "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeDecoder;",
        descVal :: .heapRef addr :: rest =>
      match selHeapUpdateInst st.jvmHeap addr (fun c fs => some (.instance c (("begin", descVal) :: fs))) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/encoding/Encoder" =>
    match method, desc, st.stack with
    | "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeEncoder;",
        descVal :: .heapRef addr :: rest =>
      match selHeapUpdateInst st.jvmHeap addr (fun c fs => some (.instance c (("begin", descVal) :: fs))) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlin/Lazy" =>
    match method, desc, st.stack with
    | "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match selGetField? st.jvmHeap addr "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

private def selDataStepInvokeDynamic (st : SelState) (bsm name desc : String) :
    Option SelState ⊕ Option SelVal :=
  match bsm, desc, st.stack with
  | "LambdaMetafactory", "()Lkotlin/jvm/functions/Function0;", rest =>
    let (addr, h') := st.jvmHeap.alloc
      (.instance "kotlin/jvm/functions/Function0" [("target", .str name)])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
  | _, _, _ => .inr none

/-! #### Group 1 & 5 Hooks (`SelectionState`, `NoSelection`, `SelectingBox`, `SelectionStateHolder$1`) -/

private def noSelIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "kotlinx/serialization/internal/ObjectSerializer",
      "kotlinx/serialization/KSerializer" => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$NoSelection",
      "com/alexvanyo/composelife/ui/cells/SelectionState" => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox",
      "com/alexvanyo/composelife/ui/cells/SelectionState" => true
  | "com/alexvanyo/composelife/ui/cells/SelectionStateKt$SelectionStateHolder$1",
      "com/alexvanyo/composelife/ui/cells/SelectionStateHolder" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def noSelStepInvokeSpecial (st : SelState) (cls method desc : String) :
    Option SelState ⊕ Option SelVal :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/ObjectSerializer" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ljava/lang/String;Ljava/lang/Object;[Ljava/lang/annotation/Annotation;)V",
        annVal :: objInst :: .str serialName :: .heapRef addr :: rest =>
      match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
          some (.instance c
            [("serialName", .str serialName), ("objectInstance", objInst), ("classAnnotations", annVal)])) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$NoSelection" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "get$cachedSerializer", "()Lkotlinx/serialization/KSerializer;", _self :: rest =>
      match st.jvmHeap.getStatic? clsNoSel "$cachedSerializer$delegate" with
      | some (.heapRef lazyAddr) =>
        match selGetField? st.jvmHeap lazyAddr "value" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

private def noSelStepInvokeStatic (st : SelState) (cls method desc : String) :
    Option SelState ⊕ Option SelVal :=
  match cls with
  | "kotlin/LazyKt" =>
    match method, desc, st.stack with
    | "lazy", "(Lkotlin/LazyThreadSafetyMode;Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
        fnVal :: modeVal :: rest =>
      let (addr, h') := st.jvmHeap.alloc
        (.instance "kotlin/Lazy" [("mode", modeVal), ("initializer", fnVal)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Compositional JVM hooks for `SelectionState`, `NoSelection`, `SelectingBox`, and `SelectionStateHolder$1`. -/
def noSelHooks : Jvm.JvmHooks SelDataExt SelDataHeap where
  beqExt := selDataBeqExt
  beqRefExt := selDataRefEq?
  formatConcatArgExt := selDataFormatConcatArg
  checkCast := selDataCheckCast
  isSubtypeOf := noSelIsSubtypeOf
  resolveStatic := selDataResolveStatic
  stepNewClass := selDataStepNewClass
  stepInvokeSpecial := noSelStepInvokeSpecial
  stepInvokeStatic := noSelStepInvokeStatic
  stepInvokeInterface := selDataStepInvokeInterface
  stepInvokeDynamic := selDataStepInvokeDynamic

/-! #### Group 2 Hooks (`SelectionState$SelectingBox$TransientSelectingBox` + `$$serializer` + `$Companion`) -/

private def tbIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/serialization/RectSerializer",
      "kotlinx/serialization/SerializationStrategy" => true
  | "com/alexvanyo/composelife/serialization/RectSerializer",
      "kotlinx/serialization/DeserializationStrategy" => true
  | "com/alexvanyo/composelife/serialization/RectSerializer",
      "kotlinx/serialization/KSerializer" => true
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor",
      "kotlinx/serialization/descriptors/SerialDescriptor" => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox$$serializer",
      "kotlinx/serialization/internal/GeneratedSerializer" => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox$$serializer",
      "kotlinx/serialization/KSerializer" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def tbStepInvokeSpecial (st : SelState) (cls method desc : String) :
    Option SelState ⊕ Option SelVal :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ljava/lang/String;Lkotlinx/serialization/internal/GeneratedSerializer;I)V",
        cntVal :: serVal :: .str serialName :: .heapRef addr :: rest =>
      match cntVal.asI32? with
      | some cnt =>
        match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
            some (.instance c
              [("serialName", .str serialName), ("generatedSerializer", serVal), ("elementsCount", .i32 cnt)])) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/GeneratedSerializer" =>
    match method, desc, st.stack with
    | "typeParametersSerializers", "()[Lkotlinx/serialization/KSerializer;", _self :: rest =>
      let (arrAddr, h') := st.jvmHeap.alloc (.objArray clsKSer #[])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef arrAddr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "kotlinx/serialization/UnknownFieldException" =>
    match method, desc, st.stack with
    | "<init>", "(I)V", idxVal :: .heapRef addr :: rest =>
      match idxVal.asI32? with
      | some idx =>
        match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
            some (.instance c [("index", .i32 idx)])) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox" =>
    match method, desc, st.stack with
    | "<init>", "(Landroidx/compose/ui/geometry/Rect;)V", rect :: .heapRef addr :: rest =>
      match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
          some (.instance c [("rect", rect)])) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "<init>",
        "(ILandroidx/compose/ui/geometry/Rect;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V",
        _marker :: rect :: seenVal :: .heapRef addr :: rest =>
      match seenVal.asI32? with
      | some seen =>
        if (seen &&& 1) == 1 then
          match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
              some (.instance c [("rect", rect)])) with
          | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | none => .inr none
        else .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox$$serializer" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | _ => .inr none

private def tbStepInvokeStatic (st : SelState) (cls method desc : String) :
    Option SelState ⊕ Option SelVal :=
  match cls with
  | "kotlinx/serialization/internal/PluginExceptionsKt" =>
    match method, desc, st.stack with
    | "throwMissingFieldException", "(IILkotlinx/serialization/descriptors/SerialDescriptor;)V",
        _ :: _ :: _ :: _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox" =>
    match method, desc, st.stack with
    | "write$Self$ComposeLife_ui_cells",
        "(Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        _descVal :: .heapRef encAddr :: .heapRef selfAddr :: rest =>
      match selGetField? st.jvmHeap selfAddr "rect" with
      | some r =>
        match selHeapUpdateInst st.jvmHeap encAddr (fun ec efs =>
            some (.instance ec (("s:0", r) :: efs))) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

private def tbStepInvokeVirtual (st : SelState) (cls method desc : String) :
    Option SelState ⊕ Option SelVal :=
  match cls with
  | "androidx/compose/ui/geometry/Rect" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .ext (.rect id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.rectHash id) :: rest })
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" =>
    match method, desc, st.stack with
    | "addElement", "(Ljava/lang/String;Z)V", optVal :: .str elemName :: .heapRef addr :: rest =>
      match optVal.asI32? with
      | some ob =>
        match selHeapUpdateInst st.jvmHeap addr (fun c fs =>
            some (.instance c (("elem:" ++ elemName, .bool (ob != 0)) :: fs))) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox" =>
    match method, desc, st.stack with
    | "copy",
        "(Landroidx/compose/ui/geometry/Rect;)Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;",
        rect :: _self :: rest =>
      let (addr, h') := st.jvmHeap.alloc (.instance clsTransientBox [("rect", rect)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox$$serializer" =>
    match method, desc, st.stack with
    | "getDescriptor", "()Lkotlinx/serialization/descriptors/SerialDescriptor;", _self :: rest =>
      match st.jvmHeap.getStatic? clsTransientBoxSer "descriptor" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "serialize",
        "(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;)V",
        valArg :: .heapRef encAddr :: selfVal :: rest =>
      match selHeapUpdateInst st.jvmHeap encAddr (fun c fs =>
          some (.instance c (("delegatedSelf", selfVal) :: ("delegatedVal", valArg) :: fs))) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "deserialize",
        "(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;",
        .heapRef decAddr :: selfVal :: rest =>
      let (resAddr, h') := st.jvmHeap.alloc
        (.instance clsTransientBox [("delegatedSelf", selfVal), ("delegatedDec", .heapRef decAddr)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef resAddr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Compositional JVM hooks for `TransientSelectingBox`, its `Companion`, and its `$$serializer`. -/
def tbHooks : Jvm.JvmHooks SelDataExt SelDataHeap where
  beqExt := selDataBeqExt
  beqRefExt := selDataRefEq?
  formatConcatArgExt := selDataFormatConcatArg
  checkCast := selDataCheckCast
  isSubtypeOf := tbIsSubtypeOf
  resolveStatic := selDataResolveStatic
  stepNewClass := selDataStepNewClass
  stepInvokeSpecial := tbStepInvokeSpecial
  stepInvokeStatic := tbStepInvokeStatic
  stepInvokeVirtual := tbStepInvokeVirtual
  stepInvokeInterface := selDataStepInvokeInterface
  stepInvokeDynamic := selDataStepInvokeDynamic

/-! #### Group 3 Hooks (`SelectionState$SelectingBox$FixedSelectingBox` + `$$serializer` + `$Companion`) -/

private def fbIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/serialization/IntOffsetSerializer",
      "kotlinx/serialization/SerializationStrategy" => true
  | "com/alexvanyo/composelife/serialization/IntOffsetSerializer",
      "kotlinx/serialization/DeserializationStrategy" => true
  | "com/alexvanyo/composelife/serialization/IntOffsetSerializer",
      "kotlinx/serialization/KSerializer" => true
  | "kotlinx/serialization/internal/IntSerializer",
      "kotlinx/serialization/KSerializer" => true
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor",
      "kotlinx/serialization/descriptors/SerialDescriptor" => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox$$serializer",
      "kotlinx/serialization/SerializationStrategy" => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox$$serializer",
      "kotlinx/serialization/DeserializationStrategy" => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox$$serializer",
      "kotlinx/serialization/KSerializer" => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox$$serializer",
      "kotlinx/serialization/internal/GeneratedSerializer" => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox$$serializer",
      "kotlinx/serialization/KSerializer" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def fbStepInvokeSpecial (st : SelState) (cls method desc : String) :
    Option SelState ⊕ Option SelVal :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ljava/lang/String;Lkotlinx/serialization/internal/GeneratedSerializer;I)V",
        cntVal :: serVal :: .str serialName :: .heapRef addr :: rest =>
      match cntVal.asI32? with
      | some cnt =>
        match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
            some (.instance c
              [("serialName", .str serialName), ("generatedSerializer", serVal), ("elementsCount", .i32 cnt)])) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/GeneratedSerializer" =>
    match method, desc, st.stack with
    | "typeParametersSerializers", "()[Lkotlinx/serialization/KSerializer;", _self :: rest =>
      let (arrAddr, h') := st.jvmHeap.alloc (.objArray clsKSer #[])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef arrAddr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "kotlinx/serialization/UnknownFieldException" =>
    match method, desc, st.stack with
    | "<init>", "(I)V", idxVal :: .heapRef addr :: rest =>
      match idxVal.asI32? with
      | some idx =>
        match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
            some (.instance c [("index", .i32 idx)])) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox" =>
    match method, desc, st.stack with
    | "<init>",
        "(JIILcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;)V",
        prev :: h :: w :: tl :: .heapRef addr :: rest =>
      match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
          some (.instance c
            [("topLeft", tl), ("width", w), ("height", h), ("previousTransientSelectingBox", prev)])) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "<init>",
        "(JIILcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: prev :: h :: w :: tl :: .heapRef addr :: rest =>
      match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
          some (.instance c
            [("topLeft", tl), ("width", w), ("height", h), ("previousTransientSelectingBox", prev)])) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "<init>",
        "(ILandroidx/compose/ui/unit/IntOffset;IILcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V",
        _marker :: prev :: h :: w :: .ext (.boxedIntOffset tl) :: seenVal :: .heapRef addr :: rest =>
      match seenVal.asI32? with
      | some seen =>
        if (seen &&& 15) == 15 then
          match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
              some (.instance c
                [("topLeft", .i64 tl), ("width", w), ("height", h), ("previousTransientSelectingBox", prev)])) with
          | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | none => .inr none
        else .inr none
      | none => .inr none
    | "<init>",
        "(ILandroidx/compose/ui/unit/IntOffset;IILcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;Lkotlinx/serialization/internal/SerializationConstructorMarker;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _defMarker :: _serMarker :: prev :: h :: w :: .ext (.boxedIntOffset tl) :: seenVal :: .heapRef addr :: rest =>
      match seenVal.asI32? with
      | some seen =>
        if (seen &&& 15) == 15 then
          match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
              some (.instance c
                [("topLeft", .i64 tl), ("width", w), ("height", h), ("previousTransientSelectingBox", prev)])) with
          | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | none => .inr none
        else .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox$$serializer" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | _ => .inr none

private def fbStepInvokeStatic (st : SelState) (cls method desc : String) :
    Option SelState ⊕ Option SelVal :=
  match cls with
  | "androidx/compose/ui/unit/IntOffset" =>
    match method, desc, st.stack with
    | "box-impl", "(J)Landroidx/compose/ui/unit/IntOffset;", v :: rest =>
      match v.asI64? with
      | some packed => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset packed) :: rest })
      | none => .inr none
    | "equals-impl0", "(JJ)Z", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .bool (va == vb) :: rest })
      | _, _ => .inr none
    | "hashCode-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some packed => .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.intOffsetHash packed) :: rest })
      | none => .inr none
    | "toString-impl", "(J)Ljava/lang/String;", v :: rest =>
      match v.asI64? with
      | some packed => .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.intOffsetToString packed) :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "java/lang/Integer" =>
    match method, desc, st.stack with
    | "hashCode", "(I)I", v :: rest =>
      match v.asI32? with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .i32 x :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/builtins/BuiltinSerializersKt" =>
    match method, desc, st.stack with
    | "getNullable", "(Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;",
        serVal :: rest =>
      let (addr, h') := st.jvmHeap.alloc (.instance clsKSer [("nullableOf", serVal)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/PluginExceptionsKt" =>
    match method, desc, st.stack with
    | "throwMissingFieldException", "(IILkotlinx/serialization/descriptors/SerialDescriptor;)V",
        _ :: _ :: _ :: _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/jvm/internal/Intrinsics" =>
    match method, desc, st.stack with
    | "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z", b :: a :: rest =>
      match a, b with
      | .null, .heapRef addr | .heapRef addr, .null =>
        match st.jvmHeap.get? addr with
        | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
        | _ => .inr none
      | .heapRef addrA, .heapRef addrB =>
        if addrA == addrB then
          .inl (some { st with pc := st.pc + 1, stack := .bool true :: rest })
        else
          match st.jvmHeap.get? addrA, st.jvmHeap.get? addrB with
          | some (.instance _ fsA), some (.instance _ fsB) =>
            match fsA.lookup "rect", fsB.lookup "rect" with
            | some ra, some rb =>
              .inl (some { st with
                pc := st.pc + 1
                stack := .bool (Jvm.JvmVal.beqVal selDataBeqExt ra rb) :: rest })
            | _, _ => .inr none
          | _, _ => .inr none
      | _, _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox" =>
    match method, desc, st.stack with
    | "write$Self$ComposeLife_ui_cells",
        "(Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        _descVal :: .heapRef encAddr :: .heapRef selfAddr :: rest =>
      match st.jvmHeap.get? selfAddr with
      | some (.instance _ sfs) =>
        match sfs.lookup "topLeft", sfs.lookup "width", sfs.lookup "height",
            sfs.lookup "previousTransientSelectingBox" with
        | some (.i64 tl), some w, some h, some prev =>
          match selHeapUpdateInst st.jvmHeap encAddr (fun ec efs =>
              some (.instance ec (("ns:3", prev) :: ("i:2", h) :: ("i:1", w) ::
                ("s:0", .ext (.boxedIntOffset tl)) :: efs))) with
          | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | none => .inr none
        | _, _, _, _ => .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

private def fbStepInvokeVirtual (st : SelState) (cls method desc : String) :
    Option SelState ⊕ Option SelVal :=
  match cls with
  | "androidx/compose/ui/unit/IntOffset" =>
    match method, desc, st.stack with
    | "unbox-impl", "()J", .ext (.boxedIntOffset packed) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 packed :: rest })
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" =>
    match method, desc, st.stack with
    | "addElement", "(Ljava/lang/String;Z)V", optVal :: .str elemName :: .heapRef addr :: rest =>
      match optVal.asI32? with
      | some ob =>
        match selHeapUpdateInst st.jvmHeap addr (fun c fs =>
            some (.instance c (("elem:" ++ elemName, .bool (ob != 0)) :: fs))) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .heapRef addr :: rest =>
      match selGetField? st.jvmHeap addr "rect" with
      | some (.ext (.rect id)) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.rectHash id) :: rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox" =>
    match method, desc, st.stack with
    | "copy-MLgxB_4",
        "(JIILcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;)Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox;",
        prev :: h :: w :: tl :: _self :: rest =>
      let (addr, h') := st.jvmHeap.alloc (.instance clsFixedBox
        [("topLeft", tl), ("width", w), ("height", h), ("previousTransientSelectingBox", prev)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox$$serializer" =>
    match method, desc, st.stack with
    | "getDescriptor", "()Lkotlinx/serialization/descriptors/SerialDescriptor;", _self :: rest =>
      match st.jvmHeap.getStatic? clsFixedBoxSer "descriptor" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "serialize",
        "(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox;)V",
        valArg :: .heapRef encAddr :: selfVal :: rest =>
      match selHeapUpdateInst st.jvmHeap encAddr (fun c fs =>
          some (.instance c (("delegatedSelf", selfVal) :: ("delegatedVal", valArg) :: fs))) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "deserialize",
        "(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox;",
        .heapRef decAddr :: selfVal :: rest =>
      let (resAddr, h') := st.jvmHeap.alloc
        (.instance clsFixedBox [("delegatedSelf", selfVal), ("delegatedDec", .heapRef decAddr)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef resAddr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Compositional JVM hooks for `FixedSelectingBox`, its `Companion`, and its `$$serializer`. -/
def fbHooks : Jvm.JvmHooks SelDataExt SelDataHeap where
  beqExt := selDataBeqExt
  beqRefExt := selDataRefEq?
  formatConcatArgExt := selDataFormatConcatArg
  checkCast := selDataCheckCast
  isSubtypeOf := fbIsSubtypeOf
  resolveStatic := selDataResolveStatic
  stepNewClass := selDataStepNewClass
  stepInvokeSpecial := fbStepInvokeSpecial
  stepInvokeStatic := fbStepInvokeStatic
  stepInvokeVirtual := fbStepInvokeVirtual
  stepInvokeInterface := selDataStepInvokeInterface
  stepInvokeDynamic := selDataStepInvokeDynamic

/-! #### Group 4 Hooks (`SelectionState$Selection` + `$$serializer` + `$Companion`) -/

private def selIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/model/JsonCellStateSerialization",
      "kotlinx/serialization/SerializationStrategy" => true
  | "com/alexvanyo/composelife/model/JsonCellStateSerialization",
      "kotlinx/serialization/DeserializationStrategy" => true
  | "com/alexvanyo/composelife/model/JsonCellStateSerialization",
      "kotlinx/serialization/KSerializer" => true
  | "com/alexvanyo/composelife/serialization/IntOffsetSerializer",
      "kotlinx/serialization/SerializationStrategy" => true
  | "com/alexvanyo/composelife/serialization/IntOffsetSerializer",
      "kotlinx/serialization/DeserializationStrategy" => true
  | "com/alexvanyo/composelife/serialization/IntOffsetSerializer",
      "kotlinx/serialization/KSerializer" => true
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor",
      "kotlinx/serialization/descriptors/SerialDescriptor" => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection$$serializer",
      "kotlinx/serialization/internal/GeneratedSerializer" => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection$$serializer",
      "kotlinx/serialization/KSerializer" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def selStepInvokeSpecial (st : SelState) (cls method desc : String) :
    Option SelState ⊕ Option SelVal :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ljava/lang/String;Lkotlinx/serialization/internal/GeneratedSerializer;I)V",
        cntVal :: serVal :: .str serialName :: .heapRef addr :: rest =>
      match cntVal.asI32? with
      | some cnt =>
        match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
            some (.instance c
              [("serialName", .str serialName), ("generatedSerializer", serVal), ("elementsCount", .i32 cnt)])) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/GeneratedSerializer" =>
    match method, desc, st.stack with
    | "typeParametersSerializers", "()[Lkotlinx/serialization/KSerializer;", _self :: rest =>
      let (arrAddr, h') := st.jvmHeap.alloc (.objArray clsKSer #[])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef arrAddr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "kotlinx/serialization/UnknownFieldException" =>
    match method, desc, st.stack with
    | "<init>", "(I)V", idxVal :: .heapRef addr :: rest =>
      match idxVal.asI32? with
      | some idx =>
        match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
            some (.instance c [("index", .i32 idx)])) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/model/CellState;J)V", off :: cs :: .heapRef addr :: rest =>
      match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
          some (.instance c [("cellState", cs), ("offset", off)])) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "<init>", "(Lcom/alexvanyo/composelife/model/CellState;JLkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: off :: cs :: .heapRef addr :: rest =>
      match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
          some (.instance c [("cellState", cs), ("offset", off)])) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "<init>",
        "(ILcom/alexvanyo/composelife/model/CellState;Landroidx/compose/ui/unit/IntOffset;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V",
        _marker :: .ext (.boxedIntOffset off) :: cs :: seenVal :: .heapRef addr :: rest =>
      match seenVal.asI32? with
      | some seen =>
        if (seen &&& 3) == 3 then
          match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
              some (.instance c [("cellState", cs), ("offset", .i64 off)])) with
          | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | none => .inr none
        else .inr none
      | none => .inr none
    | "<init>",
        "(ILcom/alexvanyo/composelife/model/CellState;Landroidx/compose/ui/unit/IntOffset;Lkotlinx/serialization/internal/SerializationConstructorMarker;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _defMarker :: _serMarker :: .ext (.boxedIntOffset off) :: cs :: seenVal :: .heapRef addr :: rest =>
      match seenVal.asI32? with
      | some seen =>
        if (seen &&& 3) == 3 then
          match selHeapUpdateInst st.jvmHeap addr (fun c _ =>
              some (.instance c [("cellState", cs), ("offset", .i64 off)])) with
          | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | none => .inr none
        else .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection$$serializer" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | _ => .inr none

private def selStepInvokeStatic (st : SelState) (cls method desc : String) :
    Option SelState ⊕ Option SelVal :=
  match cls with
  | "androidx/compose/ui/unit/IntOffset" =>
    match method, desc, st.stack with
    | "box-impl", "(J)Landroidx/compose/ui/unit/IntOffset;", v :: rest =>
      match v.asI64? with
      | some packed => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset packed) :: rest })
      | none => .inr none
    | "equals-impl0", "(JJ)Z", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .bool (va == vb) :: rest })
      | _, _ => .inr none
    | "hashCode-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some packed => .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.intOffsetHash packed) :: rest })
      | none => .inr none
    | "toString-impl", "(J)Ljava/lang/String;", v :: rest =>
      match v.asI64? with
      | some packed => .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.intOffsetToString packed) :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/PluginExceptionsKt" =>
    match method, desc, st.stack with
    | "throwMissingFieldException", "(IILkotlinx/serialization/descriptors/SerialDescriptor;)V",
        _ :: _ :: _ :: _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection" =>
    match method, desc, st.stack with
    | "write$Self$ComposeLife_ui_cells",
        "(Lcom/alexvanyo/composelife/ui/cells/SelectionState$Selection;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        _descVal :: .heapRef encAddr :: .heapRef selfAddr :: rest =>
      match st.jvmHeap.get? selfAddr with
      | some (.instance _ sfs) =>
        match sfs.lookup "cellState", sfs.lookup "offset" with
        | some cs, some (.i64 off) =>
          match selHeapUpdateInst st.jvmHeap encAddr (fun ec efs =>
              some (.instance ec (("s:1", .ext (.boxedIntOffset off)) :: ("s:0", cs) :: efs))) with
          | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | none => .inr none
        | _, _ => .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

private def selStepInvokeVirtual (st : SelState) (cls method desc : String) :
    Option SelState ⊕ Option SelVal :=
  match cls with
  | "androidx/compose/ui/unit/IntOffset" =>
    match method, desc, st.stack with
    | "unbox-impl", "()J", .ext (.boxedIntOffset packed) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 packed :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/CellState" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .ext (.cellState id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.cellStateHash id) :: rest })
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" =>
    match method, desc, st.stack with
    | "addElement", "(Ljava/lang/String;Z)V", optVal :: .str elemName :: .heapRef addr :: rest =>
      match optVal.asI32? with
      | some ob =>
        match selHeapUpdateInst st.jvmHeap addr (fun c fs =>
            some (.instance c (("elem:" ++ elemName, .bool (ob != 0)) :: fs))) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection" =>
    match method, desc, st.stack with
    | "copy-I_oMVgE",
        "(Lcom/alexvanyo/composelife/model/CellState;J)Lcom/alexvanyo/composelife/ui/cells/SelectionState$Selection;",
        off :: cs :: _self :: rest =>
      let (addr, h') := st.jvmHeap.alloc (.instance clsSelection [("cellState", cs), ("offset", off)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection$$serializer" =>
    match method, desc, st.stack with
    | "getDescriptor", "()Lkotlinx/serialization/descriptors/SerialDescriptor;", _self :: rest =>
      match st.jvmHeap.getStatic? clsSelectionSer "descriptor" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "serialize",
        "(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/ui/cells/SelectionState$Selection;)V",
        valArg :: .heapRef encAddr :: selfVal :: rest =>
      match selHeapUpdateInst st.jvmHeap encAddr (fun c fs =>
          some (.instance c (("delegatedSelf", selfVal) :: ("delegatedVal", valArg) :: fs))) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "deserialize",
        "(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/ui/cells/SelectionState$Selection;",
        .heapRef decAddr :: selfVal :: rest =>
      let (resAddr, h') := st.jvmHeap.alloc
        (.instance clsSelection [("delegatedSelf", selfVal), ("delegatedDec", .heapRef decAddr)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef resAddr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Compositional JVM hooks for `Selection`, its `Companion`, and its `$$serializer`. -/
def selHooks : Jvm.JvmHooks SelDataExt SelDataHeap where
  beqExt := selDataBeqExt
  beqRefExt := selDataRefEq?
  formatConcatArgExt := selDataFormatConcatArg
  checkCast := selDataCheckCast
  isSubtypeOf := selIsSubtypeOf
  resolveStatic := selDataResolveStatic
  stepNewClass := selDataStepNewClass
  stepInvokeSpecial := selStepInvokeSpecial
  stepInvokeStatic := selStepInvokeStatic
  stepInvokeVirtual := selStepInvokeVirtual
  stepInvokeInterface := selDataStepInvokeInterface
  stepInvokeDynamic := selDataStepInvokeDynamic

local instance : Jvm.HasDefaultIsZero noSelHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero tbHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero fbHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero selHooks := ⟨rfl⟩

private theorem step_areEqual_rect {pc : Nat} {r0 r1 : Nat} {rest : List SelVal}
    {locs : Nat → SelVal} {jh : Jvm.JvmHeap SelDataExt} {hp : SelDataHeap} :
    Jvm.stepInstr tbHooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨pc, .ext (.rect r1) :: .ext (.rect r0) :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .bool (r0 == r1) :: rest, locs, jh, hp⟩) :=
  Jvm.stepInstr_areEqual tbHooks (beq_self_eq_true r0) (beq_self_eq_true r1)

private theorem step_areEqual_cellState {pc : Nat} {cs0 cs1 : Nat} {rest : List SelVal}
    {locs : Nat → SelVal} {jh : Jvm.JvmHeap SelDataExt} {hp : SelDataHeap} :
    Jvm.stepInstr selHooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨pc, .ext (.cellState cs1) :: .ext (.cellState cs0) :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .bool (cs0 == cs1) :: rest, locs, jh, hp⟩) :=
  Jvm.stepInstr_areEqual selHooks (beq_self_eq_true cs0) (beq_self_eq_true cs1)

private theorem runJvmResFast_if_icmpeq
    {f1 pc target : Nat} {prog rest : List JvmInstr} {a b : UInt32} {stk : List SelVal}
    {locs : Nat → SelVal} {jh : Jvm.JvmHeap SelDataExt} {hp : SelDataHeap} {pc0 : Nat} :
    Jvm.runJvmResFast fbHooks (f1 + 1) prog pc (.if_icmpeq target :: rest)
        ⟨pc0, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
      if a == b then
        Jvm.runJvmResFast fbHooks f1 prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast fbHooks f1 prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  cases h : (a == b) <;> simp [Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private def foldCharsAppend : List Char → String → String
  | [], tail => tail
  | c :: cs, tail => String.singleton c ++ foldCharsAppend cs tail

private theorem foldCharsAppend_eq (cs : List Char) (tail : String) :
    foldCharsAppend cs tail = String.ofList cs ++ tail := by
  induction cs with
  | nil => simp [foldCharsAppend]
  | cons c cs ih =>
    simp only [foldCharsAppend, ih]
    rw [← String.append_assoc]
    congr 1
    apply String.toList_inj.mp
    simp [String.toList_append]

/-! ### Group 1: `SelectionState`, `SelectionState$NoSelection`, `SelectionState$SelectingBox` (10 programs) -/

theorem selectionState_and_selectingBox_clinit_equiv (hp : SelDataHeap) :
    let jh1 : Jvm.JvmHeap SelDataExt :=
      { objects := #[.instance clsSelStateComp []]
        statics := [(clsSelStateComp, "$$INSTANCE", .heapRef 0)] }
    let jh2 : Jvm.JvmHeap SelDataExt :=
      { objects := #[.instance clsSelectingBoxComp []]
        statics := [(clsSelectingBoxComp, "$$INSTANCE", .heapRef 0)] }
    (∃ endSt,
      Jvm.runJvmRes noSelHooks 10 SelectionState_clinit_prog
        (initSelDataState [] hp jh1) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsSelState "Companion" = some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes noSelHooks 10 SelectionState_SelectingBox_clinit_prog
        (initSelDataState [] hp jh2) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsSelectingBox "Companion" = some (.heapRef 0)) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

theorem noSelection_init_toString_hashCode_equals_equiv (hp : SelDataHeap) :
    let jh : Jvm.JvmHeap SelDataExt :=
      { objects := #[.instance clsNoSel [], .instance clsNoSel [], .instance "java/lang/Object" []] }
    (∃ endSt,
      Jvm.runJvmRes noSelHooks 10 SelectionState_NoSelection_init_prog
        (initSelDataState [(0, .heapRef 0)] hp jh) = some (.unit, endSt)) ∧
    Jvm.runJvm noSelHooks 10 SelectionState_NoSelection_toString_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.str "NoSelection") ∧
    Jvm.runJvm noSelHooks 10 SelectionState_NoSelection_hashCode_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.i32 1009289529) ∧
    Jvm.runJvm noSelHooks 20 SelectionState_NoSelection_equals_prog
      (initSelDataState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) = some (.i32 1) ∧
    Jvm.runJvm noSelHooks 20 SelectionState_NoSelection_equals_prog
      (initSelDataState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) = some (.i32 1) ∧
    Jvm.runJvm noSelHooks 20 SelectionState_NoSelection_equals_prog
      (initSelDataState [(0, .heapRef 0), (1, .null)] hp jh) = some (.i32 0) ∧
    Jvm.runJvm noSelHooks 20 SelectionState_NoSelection_equals_prog
      (initSelDataState [(0, .heapRef 0), (1, .heapRef 2)] hp jh) = some (.i32 0) :=
  ⟨⟨_, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem noSelection_serializer_and_clinit_equiv (hp : SelDataHeap) :
    let jhCached : Jvm.JvmHeap SelDataExt :=
      { objects := #[
          .instance clsNoSel [],
          .instance clsObjSer [("serialName", .str "com.alexvanyo.composelife.ui.cells.SelectionState.NoSelection")],
          .instance "kotlin/Lazy" [("value", .heapRef 1)]]
        statics := [(clsNoSel, "$cachedSerializer$delegate", .heapRef 2)] }
    let jhAnon : Jvm.JvmHeap SelDataExt :=
      { objects := #[.instance clsNoSel []]
        statics := [(clsNoSel, "INSTANCE", .heapRef 0)] }
    (∃ endSt,
      Jvm.runJvmRes noSelHooks 15 SelectionState_NoSelection_get_cachedSerializer_prog
        (initSelDataState [(0, .heapRef 0)] hp jhCached) = some (.heapRef 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes noSelHooks 15 SelectionState_NoSelection_serializer_prog
        (initSelDataState [(0, .heapRef 0)] hp jhCached) = some (.heapRef 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes noSelHooks 20 SelectionState_NoSelection__init___anonymous__prog
        (initSelDataState [] hp jhAnon) = some (.heapRef 1, endSt) ∧
      selGetField? endSt.jvmHeap 1 "serialName" =
        some (.str "com.alexvanyo.composelife.ui.cells.SelectionState.NoSelection") ∧
      selGetField? endSt.jvmHeap 1 "objectInstance" = some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes noSelHooks 20 SelectionState_NoSelection_clinit_prog
        (initSelDataState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsNoSel "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsNoSel "$cachedSerializer$delegate" = some (.heapRef 2) ∧
      selGetField? endSt.jvmHeap 2 "mode" = some (.ext .lazyModePublication) ∧
      selGetField? endSt.jvmHeap 2 "initializer" = some (.heapRef 1)) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ### Group 2: `SelectionState$SelectingBox$TransientSelectingBox` + `$$serializer` + `$Companion` (24 programs) -/

private def mkTransientBoxHeap (r : Nat) : Jvm.JvmHeap SelDataExt :=
  { objects := #[.instance clsTransientBox [("rect", .ext (.rect r))]] }

theorem transientSelectingBox_init_getters_annotations_equiv (r : Nat) (hp : SelDataHeap) :
    let jhEmpty : Jvm.JvmHeap SelDataExt := { objects := #[.instance clsTransientBox []] }
    let jh := mkTransientBoxHeap r
    (∃ endSt,
      Jvm.runJvmRes tbHooks 15 SelectionState_SelectingBox_TransientSelectingBox_init_prog
        (initSelDataState [(0, .heapRef 0), (1, .ext (.rect r))] hp jhEmpty) = some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 0 "rect" = some (.ext (.rect r))) ∧
    Jvm.runJvm tbHooks 10 SelectionState_SelectingBox_TransientSelectingBox_getRect_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.ext (.rect r)) ∧
    Jvm.runJvm tbHooks 5 SelectionState_SelectingBox_TransientSelectingBox_getRect_annotations_prog
      (initSelDataState [] hp jh) = some .unit ∧
    Jvm.runJvm tbHooks 10 SelectionState_SelectingBox_TransientSelectingBox_component1_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.ext (.rect r)) :=
  ⟨⟨_, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem transientSelectingBox_copy_and_default_equiv (r0 r1 : Nat) (keepRect : Bool) (hp : SelDataHeap) :
    let mask : UInt32 := if keepRect then 1 else 0
    (∃ endSt,
      Jvm.runJvmRes tbHooks 20 SelectionState_SelectingBox_TransientSelectingBox_copy_prog
        (initSelDataState [(0, .heapRef 0), (1, .ext (.rect r1))] hp (mkTransientBoxHeap r0)) =
        some (.heapRef 1, endSt) ∧
      selGetField? endSt.jvmHeap 1 "rect" = some (.ext (.rect r1))) ∧
    (∃ endSt,
      Jvm.runJvmRes tbHooks 25 SelectionState_SelectingBox_TransientSelectingBox_copy_default_prog
        (initSelDataState [(0, .heapRef 0), (1, .ext (.rect r1)), (2, .i32 mask)] hp (mkTransientBoxHeap r0)) =
        some (.heapRef 1, endSt) ∧
      selGetField? endSt.jvmHeap 1 "rect" = some (.ext (.rect (if keepRect then r0 else r1)))) := by
  cases keepRect <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

theorem transientSelectingBox_toString_hashCode_equals_equiv (r0 r1 : Nat) (hp : SelDataHeap) :
    let jh : Jvm.JvmHeap SelDataExt :=
      { objects := #[
          .instance clsTransientBox [("rect", .ext (.rect r0))],
          .instance clsTransientBox [("rect", .ext (.rect r1))],
          .instance "java/lang/Object" []] }
    Jvm.runJvm tbHooks 15 SelectionState_SelectingBox_TransientSelectingBox_toString_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) =
      some (.str ("TransientSelectingBox(rect=" ++ hp.rectToString r0 ++ ")")) ∧
    Jvm.runJvm tbHooks 15 SelectionState_SelectingBox_TransientSelectingBox_hashCode_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.i32 (hp.rectHash r0)) ∧
    Jvm.runJvm tbHooks 20 SelectionState_SelectingBox_TransientSelectingBox_equals_prog
      (initSelDataState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) = some (.i32 1) ∧
    Jvm.runJvm tbHooks 20 SelectionState_SelectingBox_TransientSelectingBox_equals_prog
      (initSelDataState [(0, .heapRef 0), (1, .null)] hp jh) = some (.i32 0) ∧
    Jvm.runJvm tbHooks 20 SelectionState_SelectingBox_TransientSelectingBox_equals_prog
      (initSelDataState [(0, .heapRef 0), (1, .heapRef 2)] hp jh) = some (.i32 0) ∧
    (∃ endSt,
      Jvm.runJvmRes tbHooks 25 SelectionState_SelectingBox_TransientSelectingBox_equals_prog
        (initSelDataState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 (if r0 == r1 then 1 else 0), endSt)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases h : (r0 == r1) <;> (
    jvm_to_fast
    dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
    rw [Jvm.runJvmResFast_step_of_stepInstr tbHooks rfl (fun h => by cases h.1) step_areEqual_rect rfl]
    simp only [h]
    jvm_auto_step
  )

theorem transientSelectingBox_init1_and_clinit_equiv (r : Nat) (hp : SelDataHeap) :
    let jhEmpty : Jvm.JvmHeap SelDataExt :=
      { objects := #[.instance clsTransientBox [], .instance clsTransientBoxSer [], .instance clsPluginDesc []]
        statics := [(clsTransientBoxSer, "INSTANCE", .heapRef 1), (clsTransientBoxSer, "descriptor", .heapRef 2)] }
    (∃ endSt,
      Jvm.runJvmRes tbHooks 25 SelectionState_SelectingBox_TransientSelectingBox_init_1_prog
        (initSelDataState [(0, .heapRef 0), (1, .i32 1), (2, .ext (.rect r)), (3, .null)] hp jhEmpty) =
        some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 0 "rect" = some (.ext (.rect r))) ∧
    Jvm.runJvmRes tbHooks 25 SelectionState_SelectingBox_TransientSelectingBox_init_1_prog
      (initSelDataState [(0, .heapRef 0), (1, .i32 0), (2, .null), (3, .null)] hp jhEmpty) = none ∧
    (∃ endSt,
      Jvm.runJvmRes tbHooks 15 SelectionState_SelectingBox_TransientSelectingBox_clinit_prog
        (initSelDataState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsTransientBox "Companion" = some (.heapRef 0)) :=
  ⟨⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩

theorem transientSelectingBox_companion_and_serializer_meta_equiv (hp : SelDataHeap) :
    let jhComp : Jvm.JvmHeap SelDataExt :=
      { objects := #[.instance clsTransientBoxComp [], .instance clsTransientBoxSer [],
          .instance clsPluginDesc [], .instance clsRectSer []]
        statics := [
          (clsTransientBoxSer, "INSTANCE", .heapRef 1),
          (clsTransientBoxSer, "descriptor", .heapRef 2),
          (clsRectSer, "INSTANCE", .heapRef 3)] }
    (∃ endSt,
      Jvm.runJvmRes tbHooks 10 SelectionState_SelectingBox_TransientSelectingBox_Companion_init_prog
        (initSelDataState [(0, .heapRef 0)] hp jhComp) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes tbHooks 10 SelectionState_SelectingBox_TransientSelectingBox_Companion_init_1_prog
        (initSelDataState [(0, .heapRef 0), (1, .null)] hp jhComp) = some (.unit, endSt)) ∧
    Jvm.runJvm tbHooks 10 SelectionState_SelectingBox_TransientSelectingBox_Companion_serializer_prog
      (initSelDataState [(0, .heapRef 0)] hp jhComp) = some (.heapRef 1) ∧
    (∃ endSt,
      Jvm.runJvmRes tbHooks 10 SelectionState_SelectingBox_TransientSelectingBox__serializer_init_prog
        (initSelDataState [(0, .heapRef 1)] hp jhComp) = some (.unit, endSt)) ∧
    Jvm.runJvm tbHooks 10 SelectionState_SelectingBox_TransientSelectingBox__serializer_getDescriptor_prog
      (initSelDataState [(0, .heapRef 1)] hp jhComp) = some (.heapRef 2) ∧
    (∃ endSt,
      Jvm.runJvmRes tbHooks 20 SelectionState_SelectingBox_TransientSelectingBox__serializer_childSerializers_prog
        (initSelDataState [(0, .heapRef 1)] hp jhComp) = some (.heapRef 4, endSt) ∧
      endSt.jvmHeap.get? 4 = some (.objArray clsKSer #[.heapRef 3])) ∧
    (∃ endSt,
      Jvm.runJvmRes tbHooks 10 SelectionState_SelectingBox_TransientSelectingBox__serializer_typeParametersSerializers_prog
        (initSelDataState [(0, .heapRef 1)] hp jhComp) = some (.heapRef 4, endSt) ∧
      endSt.jvmHeap.get? 4 = some (.objArray clsKSer #[])) ∧
    (∃ endSt,
      Jvm.runJvmRes tbHooks 30 SelectionState_SelectingBox_TransientSelectingBox__serializer_clinit_prog
        (initSelDataState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsTransientBoxSer "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsTransientBoxSer "descriptor" = some (.heapRef 1) ∧
      selGetField? endSt.jvmHeap 1 "serialName" =
        some (.str "com.alexvanyo.composelife.ui.cells.SelectionState.SelectingBox.TransientSelectingBox") ∧
      selGetField? endSt.jvmHeap 1 "elem:rect" = some (.bool false)) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl⟩⟩

private def mkTransientSerHeap (r : Nat) : Jvm.JvmHeap SelDataExt :=
  { objects := #[
      .instance clsTransientBoxSer [],
      .instance "kotlinx/serialization/encoding/Encoder" [],
      .instance clsTransientBox [("rect", .ext (.rect r))],
      .instance clsPluginDesc [],
      .instance clsRectSer []]
    statics := [
      (clsRectSer, "INSTANCE", .heapRef 4),
      (clsTransientBoxSer, "descriptor", .heapRef 3)] }

theorem transientSelectingBox_serializer_serialize_and_writeSelf_equiv (r : Nat) (hp : SelDataHeap) :
    let jh := mkTransientSerHeap r
    (∃ endSt,
      Jvm.runJvmRes tbHooks 20
        SelectionState_SelectingBox_TransientSelectingBox_write_Self_ComposeLife_ui_cells_prog
        (initSelDataState [(0, .heapRef 2), (1, .heapRef 1), (2, .heapRef 3)] hp jh) =
        some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 1 "s:0" = some (.ext (.rect r))) ∧
    (∃ endSt,
      Jvm.runJvmRes tbHooks 25
        SelectionState_SelectingBox_TransientSelectingBox__serializer_serialize_prog
        (initSelDataState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] hp jh) =
        some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 1 "begin" = some (.heapRef 3) ∧
      selGetField? endSt.jvmHeap 1 "s:0" = some (.ext (.rect r)) ∧
      selGetField? endSt.jvmHeap 1 "end" = some (.heapRef 3)) ∧
    (∃ endSt,
      Jvm.runJvmRes tbHooks 15
        SelectionState_SelectingBox_TransientSelectingBox__serializer_serialize_1_prog
        (initSelDataState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] hp jh) =
        some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 1 "delegatedSelf" = some (.heapRef 0) ∧
      selGetField? endSt.jvmHeap 1 "delegatedVal" = some (.heapRef 2)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · jvm_to_fast; · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
    · exact rfl
  · jvm_to_fast; · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl, rfl⟩
  · jvm_to_fast; · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl⟩

private def mkTransientDecHeap (r : Nat) (seq : Bool) (idx0 idx1 : UInt32) : Jvm.JvmHeap SelDataExt :=
  { objects := #[
      .instance clsTransientBoxSer [],
      .instance "kotlinx/serialization/encoding/Decoder"
        [("decodeSeq", .bool seq), ("s:0", .ext (.rect r)),
         ("idxPos", .i32 0), ("idx:0", .i32 idx0), ("idx:1", .i32 idx1)],
      .instance clsPluginDesc [],
      .instance clsRectSer []]
    statics := [
      (clsRectSer, "INSTANCE", .heapRef 3),
      (clsTransientBoxSer, "descriptor", .heapRef 2)] }

theorem transientSelectingBox_serializer_deserialize_equiv (r : Nat) (hp : SelDataHeap) :
    let mkDecHeap := mkTransientDecHeap r
    (∃ endSt,
      Jvm.runJvmRes tbHooks 80
        SelectionState_SelectingBox_TransientSelectingBox__serializer_deserialize_prog
        (initSelDataState [(0, .heapRef 0), (1, .heapRef 1)] hp (mkDecHeap false 0 0xFFFFFFFF)) =
        some (.heapRef 4, endSt) ∧
      selGetField? endSt.jvmHeap 4 "rect" = some (.ext (.rect r)) ∧
      selGetField? endSt.jvmHeap 1 "end" = some (.heapRef 2)) ∧
    Jvm.runJvmRes tbHooks 80
      SelectionState_SelectingBox_TransientSelectingBox__serializer_deserialize_prog
      (initSelDataState [(0, .heapRef 0), (1, .heapRef 1)] hp (mkDecHeap false 1 0xFFFFFFFF)) = none ∧
    (∃ endSt,
      Jvm.runJvmRes tbHooks 15
        SelectionState_SelectingBox_TransientSelectingBox__serializer_deserialize_1_prog
        (initSelDataState [(0, .heapRef 0), (1, .heapRef 1)] hp (mkDecHeap true 0 0)) =
        some (.heapRef 4, endSt) ∧
      selGetField? endSt.jvmHeap 4 "delegatedSelf" = some (.heapRef 0) ∧
      selGetField? endSt.jvmHeap 4 "delegatedDec" = some (.heapRef 1)) := by
  dsimp only
  refine ⟨?_, rfl, ?_⟩
  · jvm_to_fast
    · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl⟩

/-! ### Group 3: `SelectionState$SelectingBox$FixedSelectingBox` + `$$serializer` + `$Companion` (32 programs) -/

private def mkFixedBoxHeap (tl : UInt64) (w h : UInt32) (prev : SelVal)
    (extraObjs : Array (Jvm.HeapObj SelDataExt) := #[]) : Jvm.JvmHeap SelDataExt :=
  { objects := #[.instance clsFixedBox
      [("topLeft", .i64 tl), ("width", .i32 w), ("height", .i32 h),
       ("previousTransientSelectingBox", prev)]] ++ extraObjs }

theorem fixedSelectingBox_init_and_bridges_equiv (tl : UInt64) (w h : UInt32) (r : Nat) (hp : SelDataHeap) :
    let jhEmpty : Jvm.JvmHeap SelDataExt :=
      { objects := #[
          .instance clsFixedBox [],
          .instance clsTransientBox [("rect", .ext (.rect r))],
          .instance clsFixedBoxSer [],
          .instance clsPluginDesc []]
        statics := [(clsFixedBoxSer, "INSTANCE", .heapRef 2), (clsFixedBoxSer, "descriptor", .heapRef 3)] }
    (∃ endSt,
      Jvm.runJvmRes fbHooks 20 SelectionState_SelectingBox_FixedSelectingBox_init_prog
        (initSelDataState [(0, .heapRef 0), (1, .i64 tl), (3, .i32 w), (4, .i32 h), (5, .heapRef 1)]
          hp jhEmpty) = some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 0 "topLeft" = some (.i64 tl) ∧
      selGetField? endSt.jvmHeap 0 "width" = some (.i32 w) ∧
      selGetField? endSt.jvmHeap 0 "height" = some (.i32 h) ∧
      selGetField? endSt.jvmHeap 0 "previousTransientSelectingBox" = some (.heapRef 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes fbHooks 20 SelectionState_SelectingBox_FixedSelectingBox_init_2_prog
        (initSelDataState [(0, .heapRef 0), (1, .i64 tl), (3, .i32 w), (4, .i32 h), (5, .heapRef 1), (6, .null)]
          hp jhEmpty) = some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 0 "topLeft" = some (.i64 tl) ∧
      selGetField? endSt.jvmHeap 0 "width" = some (.i32 w) ∧
      selGetField? endSt.jvmHeap 0 "height" = some (.i32 h) ∧
      selGetField? endSt.jvmHeap 0 "previousTransientSelectingBox" = some (.heapRef 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes fbHooks 30 SelectionState_SelectingBox_FixedSelectingBox_init_1_prog
        (initSelDataState [(0, .heapRef 0), (1, .i32 15), (2, .ext (.boxedIntOffset tl)),
          (3, .i32 w), (4, .i32 h), (5, .heapRef 1), (6, .null)] hp jhEmpty) = some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 0 "topLeft" = some (.i64 tl) ∧
      selGetField? endSt.jvmHeap 0 "width" = some (.i32 w) ∧
      selGetField? endSt.jvmHeap 0 "height" = some (.i32 h) ∧
      selGetField? endSt.jvmHeap 0 "previousTransientSelectingBox" = some (.heapRef 1)) ∧
    Jvm.runJvmRes fbHooks 30 SelectionState_SelectingBox_FixedSelectingBox_init_1_prog
      (initSelDataState [(0, .heapRef 0), (1, .i32 7), (2, .ext (.boxedIntOffset tl)),
        (3, .i32 w), (4, .i32 h), (5, .null), (6, .null)] hp jhEmpty) = none ∧
    (∃ endSt,
      Jvm.runJvmRes fbHooks 20 SelectionState_SelectingBox_FixedSelectingBox_init_3_prog
        (initSelDataState [(0, .heapRef 0), (1, .i32 15), (2, .ext (.boxedIntOffset tl)),
          (3, .i32 w), (4, .i32 h), (5, .heapRef 1), (6, .null), (7, .null)] hp jhEmpty) = some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 0 "topLeft" = some (.i64 tl) ∧
      selGetField? endSt.jvmHeap 0 "width" = some (.i32 w) ∧
      selGetField? endSt.jvmHeap 0 "height" = some (.i32 h) ∧
      selGetField? endSt.jvmHeap 0 "previousTransientSelectingBox" = some (.heapRef 1)) :=
  ⟨⟨_, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl⟩,
   rfl, ⟨_, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem fixedSelectingBox_getters_components_annotations_clinit_equiv
    (tl : UInt64) (w h : UInt32) (r : Nat) (hp : SelDataHeap) :
    let jh := mkFixedBoxHeap tl w h (.heapRef 1) #[.instance clsTransientBox [("rect", .ext (.rect r))]]
    Jvm.runJvm fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox_getTopLeft_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.i64 tl) ∧
    Jvm.runJvm fbHooks 5 SelectionState_SelectingBox_FixedSelectingBox_getTopLeft_nOcc_ac_annotations_prog
      (initSelDataState [] hp jh) = some .unit ∧
    Jvm.runJvm fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox_getWidth_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.i32 w) ∧
    Jvm.runJvm fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox_getHeight_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.i32 h) ∧
    Jvm.runJvm fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox_getPreviousTransientSelectingBox_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.heapRef 1) ∧
    Jvm.runJvm fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox_component1_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.i64 tl) ∧
    Jvm.runJvm fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox_component2_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.i32 w) ∧
    Jvm.runJvm fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox_component3_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.i32 h) ∧
    Jvm.runJvm fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox_component4_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.heapRef 1) ∧
    (∃ endSt,
      Jvm.runJvmRes fbHooks 15 SelectionState_SelectingBox_FixedSelectingBox_clinit_prog
        (initSelDataState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsFixedBox "Companion" = some (.heapRef 0)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, rfl⟩⟩

theorem fixedSelectingBox_copy_equiv
    (tl0 tl1 : UInt64) (w0 w1 h0 h1 : UInt32) (r0 r1 : Nat) (hp : SelDataHeap) :
    let jh := mkFixedBoxHeap tl0 w0 h0 (.heapRef 1)
      #[.instance clsTransientBox [("rect", .ext (.rect r0))],
        .instance clsTransientBox [("rect", .ext (.rect r1))]]
    ∃ endSt,
      Jvm.runJvmRes fbHooks 25 SelectionState_SelectingBox_FixedSelectingBox_copy_prog
        (initSelDataState [(0, .heapRef 0), (1, .i64 tl1), (3, .i32 w1), (4, .i32 h1), (5, .heapRef 2)]
          hp jh) = some (.heapRef 3, endSt) ∧
      selGetField? endSt.jvmHeap 3 "topLeft" = some (.i64 tl1) ∧
      selGetField? endSt.jvmHeap 3 "width" = some (.i32 w1) ∧
      selGetField? endSt.jvmHeap 3 "height" = some (.i32 h1) ∧
      selGetField? endSt.jvmHeap 3 "previousTransientSelectingBox" = some (.heapRef 2) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- `FixedSelectingBox.copy$default` across covering bitmasks (`0`, `15`, `5`, `10`), exercising both
    taken and fallthrough branches of all 4 parameter-override guards. -/
theorem fixedSelectingBox_copy_default_equiv
    (tl0 tl1 : UInt64) (w0 w1 h0 h1 : UInt32) (r0 r1 : Nat) (keepAll : Bool) (hp : SelDataHeap) :
    let mask : UInt32 := if keepAll then 15 else 0
    let jh := mkFixedBoxHeap tl0 w0 h0 (.heapRef 1)
      #[.instance clsTransientBox [("rect", .ext (.rect r0))],
        .instance clsTransientBox [("rect", .ext (.rect r1))]]
    ∃ endSt,
      Jvm.runJvmRes fbHooks 50 SelectionState_SelectingBox_FixedSelectingBox_copy_MLgxB_4_default_prog
        (initSelDataState [(0, .heapRef 0), (1, .i64 tl1), (3, .i32 w1), (4, .i32 h1),
          (5, .heapRef 2), (6, .i32 mask)] hp jh) = some (.heapRef 3, endSt) ∧
      selGetField? endSt.jvmHeap 3 "topLeft" = some (.i64 (if keepAll then tl0 else tl1)) ∧
      selGetField? endSt.jvmHeap 3 "width" = some (.i32 (if keepAll then w0 else w1)) ∧
      selGetField? endSt.jvmHeap 3 "height" = some (.i32 (if keepAll then h0 else h1)) ∧
      selGetField? endSt.jvmHeap 3 "previousTransientSelectingBox" =
        some (.heapRef (if keepAll then 1 else 2)) := by
  dsimp only
  cases keepAll <;> (
    jvm_to_fast
    · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl, rfl, rfl⟩
  )

theorem fixedSelectingBox_toString_and_hashCode_equiv
    (tl : UInt64) (w h : UInt32) (r : Nat) (hp : SelDataHeap) :
    let jhNull := mkFixedBoxHeap tl w h .null
    let jhPrev := mkFixedBoxHeap tl w h (.heapRef 1) #[.instance clsTransientBox [("rect", .ext (.rect r))]]
    let baseHash : UInt32 := ((hp.intOffsetHash tl * 31 + w) * 31 + h) * 31
    (∃ endSt,
      Jvm.runJvmRes fbHooks 20 SelectionState_SelectingBox_FixedSelectingBox_toString_prog
        (initSelDataState [(0, .heapRef 0)] hp jhNull) =
        some (.str ("FixedSelectingBox(topLeft=" ++ hp.intOffsetToString tl ++
          ", width=" ++ Jvm.i32ToDecimalString w ++
          ", height=" ++ Jvm.i32ToDecimalString h ++
          ", previousTransientSelectingBox=null)"), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes fbHooks 20 SelectionState_SelectingBox_FixedSelectingBox_toString_prog
        (initSelDataState [(0, .heapRef 0)] hp jhPrev) =
        some (.str ("FixedSelectingBox(topLeft=" ++ hp.intOffsetToString tl ++
          ", width=" ++ Jvm.i32ToDecimalString w ++
          ", height=" ++ Jvm.i32ToDecimalString h ++
          ", previousTransientSelectingBox=TransientSelectingBox(rect=" ++ hp.rectToString r ++ "))"), endSt)) ∧
    Jvm.runJvm fbHooks 45 SelectionState_SelectingBox_FixedSelectingBox_hashCode_prog
      (initSelDataState [(0, .heapRef 0)] hp jhNull) = some (.i32 (baseHash + 0)) ∧
    Jvm.runJvm fbHooks 45 SelectionState_SelectingBox_FixedSelectingBox_hashCode_prog
      (initSelDataState [(0, .heapRef 0)] hp jhPrev) = some (.i32 (baseHash + hp.rectHash r)) := by
  dsimp only
  refine ⟨?_, ?_, rfl, rfl⟩
  · let jhNull := mkFixedBoxHeap tl w h .null
    let locs := (initSelDataState [(0, .heapRef 0)] hp jhNull).locals
    let stk : List SelVal := [.null, .i32 h, .i32 w, .str (hp.intOffsetToString tl)]
    let outStr := "FixedSelectingBox(topLeft=" ++ hp.intOffsetToString tl ++
      ", width=" ++ Jvm.i32ToDecimalString w ++
      ", height=" ++ Jvm.i32ToDecimalString h ++
      ", previousTransientSelectingBox=null)"
    have hcat :
        Jvm.stepInstr fbHooks
          (.invokedynamic "makeConcatWithConstants"
            "FixedSelectingBox(topLeft=\x01, width=\x01, height=\x01, previousTransientSelectingBox=\x01)"
            "(Ljava/lang/String;IILcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;)Ljava/lang/String;")
          ⟨9, stk, locs, jhNull, hp⟩ =
          .inl (some ⟨10, [.str outStr], locs, jhNull, hp⟩) := by
      have hraw :
          Jvm.evalMakeConcatWithConstants
            "FixedSelectingBox(topLeft=\x01, width=\x01, height=\x01, previousTransientSelectingBox=\x01)"
            "(Ljava/lang/String;IILcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;)Ljava/lang/String;"
            stk (fbHooks.formatConcatArgExt jhNull hp) =
            some (foldCharsAppend "FixedSelectingBox(topLeft=".toList
              (hp.intOffsetToString tl ++
                foldCharsAppend ", width=".toList
                  (Jvm.i32ToDecimalString w ++
                    foldCharsAppend ", height=".toList
                      (Jvm.i32ToDecimalString h ++
                        foldCharsAppend ", previousTransientSelectingBox=".toList
                          ("null" ++ foldCharsAppend ")".toList "")))), []) := rfl
      have hev :
          Jvm.evalMakeConcatWithConstants
            "FixedSelectingBox(topLeft=\x01, width=\x01, height=\x01, previousTransientSelectingBox=\x01)"
            "(Ljava/lang/String;IILcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;)Ljava/lang/String;"
            stk (fbHooks.formatConcatArgExt jhNull hp) = some (outStr, []) := by
        rw [hraw]
        simp only [foldCharsAppend_eq, String.ofList_toList, String.append_empty, String.append_assoc, outStr]
        rfl
      unfold Jvm.stepInstr
      simp only [beq_self_eq_true, ↓reduceIte, hev]
    jvm_to_fast
    dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 9; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr fbHooks rfl (fun h => by cases h.1) hcat rfl]
    jvm_auto_step
  · let jhPrev := mkFixedBoxHeap tl w h (.heapRef 1) #[.instance clsTransientBox [("rect", .ext (.rect r))]]
    let locs := (initSelDataState [(0, .heapRef 0)] hp jhPrev).locals
    let stk : List SelVal := [.heapRef 1, .i32 h, .i32 w, .str (hp.intOffsetToString tl)]
    let outStr := "FixedSelectingBox(topLeft=" ++ hp.intOffsetToString tl ++
      ", width=" ++ Jvm.i32ToDecimalString w ++
      ", height=" ++ Jvm.i32ToDecimalString h ++
      ", previousTransientSelectingBox=TransientSelectingBox(rect=" ++ hp.rectToString r ++ "))"
    have hcat :
        Jvm.stepInstr fbHooks
          (.invokedynamic "makeConcatWithConstants"
            "FixedSelectingBox(topLeft=\x01, width=\x01, height=\x01, previousTransientSelectingBox=\x01)"
            "(Ljava/lang/String;IILcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;)Ljava/lang/String;")
          ⟨9, stk, locs, jhPrev, hp⟩ =
          .inl (some ⟨10, [.str outStr], locs, jhPrev, hp⟩) := by
      have hraw :
          Jvm.evalMakeConcatWithConstants
            "FixedSelectingBox(topLeft=\x01, width=\x01, height=\x01, previousTransientSelectingBox=\x01)"
            "(Ljava/lang/String;IILcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;)Ljava/lang/String;"
            stk (fbHooks.formatConcatArgExt jhPrev hp) =
            some (foldCharsAppend "FixedSelectingBox(topLeft=".toList
              (hp.intOffsetToString tl ++
                foldCharsAppend ", width=".toList
                  (Jvm.i32ToDecimalString w ++
                    foldCharsAppend ", height=".toList
                      (Jvm.i32ToDecimalString h ++
                        foldCharsAppend ", previousTransientSelectingBox=".toList
                          (("TransientSelectingBox(rect=" ++ hp.rectToString r ++ ")") ++
                            foldCharsAppend ")".toList "")))), []) := rfl
      have hev :
          Jvm.evalMakeConcatWithConstants
            "FixedSelectingBox(topLeft=\x01, width=\x01, height=\x01, previousTransientSelectingBox=\x01)"
            "(Ljava/lang/String;IILcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;)Ljava/lang/String;"
            stk (fbHooks.formatConcatArgExt jhPrev hp) = some (outStr, []) := by
        rw [hraw]
        simp only [foldCharsAppend_eq, String.ofList_toList, String.append_empty, String.append_assoc, outStr]
        rfl
      unfold Jvm.stepInstr
      simp only [beq_self_eq_true, ↓reduceIte, hev]
    jvm_to_fast
    dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 9; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr fbHooks rfl (fun h => by cases h.1) hcat rfl]
    jvm_auto_step

theorem fixedSelectingBox_equals_equiv
    (tl0 tl1 : UInt64) (w0 w1 h0 h1 : UInt32) (r0 r1 : Nat) (hp : SelDataHeap) :
    let jh : Jvm.JvmHeap SelDataExt :=
      { objects := #[
          .instance clsFixedBox
            [("topLeft", .i64 tl0), ("width", .i32 w0), ("height", .i32 h0),
             ("previousTransientSelectingBox", .heapRef 2)],
          .instance clsFixedBox
            [("topLeft", .i64 tl1), ("width", .i32 w1), ("height", .i32 h1),
             ("previousTransientSelectingBox", .heapRef 3)],
          .instance clsTransientBox [("rect", .ext (.rect r0))],
          .instance clsTransientBox [("rect", .ext (.rect r1))],
          .instance "java/lang/Object" []] }
    Jvm.runJvm fbHooks 15 SelectionState_SelectingBox_FixedSelectingBox_equals_prog
      (initSelDataState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) = some (.i32 1) ∧
    Jvm.runJvm fbHooks 15 SelectionState_SelectingBox_FixedSelectingBox_equals_prog
      (initSelDataState [(0, .heapRef 0), (1, .null)] hp jh) = some (.i32 0) ∧
    Jvm.runJvm fbHooks 15 SelectionState_SelectingBox_FixedSelectingBox_equals_prog
      (initSelDataState [(0, .heapRef 0), (1, .heapRef 4)] hp jh) = some (.i32 0) ∧
    (∃ endSt,
      Jvm.runJvmRes fbHooks 55 SelectionState_SelectingBox_FixedSelectingBox_equals_prog
        (initSelDataState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 (if (tl0 == tl1) && (w0 == w1) && (h0 == h1) && (r0 == r1) then 1 else 0), endSt)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  cases htl : (tl0 == tl1)
  · jvm_to_fast; dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp only [htl]; jvm_auto_step
  · cases hw : (w0 == w1)
    · jvm_to_fast; dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]
      jvm_auto_step; simp only [htl]; jvm_auto_step
      rw [runJvmResFast_if_icmpeq]; simp only [hw, Bool.false_eq_true, ↓reduceIte]; jvm_auto_step
    · cases hh : (h0 == h1)
      · jvm_to_fast; dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]
        jvm_auto_step; simp only [htl]; jvm_auto_step
        rw [runJvmResFast_if_icmpeq]; simp only [hw, ↓reduceIte]; jvm_auto_step
        rw [runJvmResFast_if_icmpeq]; simp only [hh, Bool.false_eq_true, ↓reduceIte]; jvm_auto_step
      · cases hr : (r0 == r1) <;> (
          jvm_to_fast; dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]
          jvm_auto_step; simp only [htl]; jvm_auto_step
          rw [runJvmResFast_if_icmpeq]; simp only [hw, ↓reduceIte]; jvm_auto_step
          rw [runJvmResFast_if_icmpeq]; simp only [hh, ↓reduceIte]; jvm_auto_step
          simp only [Jvm.JvmVal.beqVal, selDataBeqExt, hr]; jvm_auto_step
        )

theorem fixedSelectingBox_companion_and_serializer_meta_equiv (hp : SelDataHeap) :
    let jh : Jvm.JvmHeap SelDataExt :=
      { objects := #[
          .instance clsFixedBoxComp [],
          .instance clsFixedBoxSer [],
          .instance clsPluginDesc [],
          .instance clsIntOffsetSer [],
          .instance clsIntSer [],
          .instance clsTransientBoxSer []]
        statics := [
          (clsFixedBoxSer, "INSTANCE", .heapRef 1),
          (clsFixedBoxSer, "descriptor", .heapRef 2),
          (clsIntOffsetSer, "INSTANCE", .heapRef 3),
          (clsIntSer, "INSTANCE", .heapRef 4),
          (clsTransientBoxSer, "INSTANCE", .heapRef 5)] }
    (∃ endSt,
      Jvm.runJvmRes fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox_Companion_init_prog
        (initSelDataState [(0, .heapRef 0)] hp jh) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox_Companion_init_1_prog
        (initSelDataState [(0, .heapRef 0), (1, .null)] hp jh) = some (.unit, endSt)) ∧
    Jvm.runJvm fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox_Companion_serializer_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.heapRef 1) ∧
    (∃ endSt,
      Jvm.runJvmRes fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox__serializer_init_prog
        (initSelDataState [(0, .heapRef 1)] hp jh) = some (.unit, endSt)) ∧
    Jvm.runJvm fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox__serializer_getDescriptor_prog
      (initSelDataState [(0, .heapRef 1)] hp jh) = some (.heapRef 2) ∧
    (∃ endSt,
      Jvm.runJvmRes fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox__serializer_typeParametersSerializers_prog
        (initSelDataState [(0, .heapRef 1)] hp jh) = some (.heapRef 6, endSt) ∧
      endSt.jvmHeap.get? 6 = some (.objArray clsKSer #[])) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩

theorem fixedSelectingBox_serializer_childSerializers_equiv (hp : SelDataHeap) :
    let jh : Jvm.JvmHeap SelDataExt :=
      { objects := #[
          .instance clsFixedBoxSer [],
          .instance clsIntOffsetSer [],
          .instance clsIntSer [],
          .instance clsTransientBoxSer []]
        statics := [
          (clsIntOffsetSer, "INSTANCE", .heapRef 1),
          (clsIntSer, "INSTANCE", .heapRef 2),
          (clsTransientBoxSer, "INSTANCE", .heapRef 3)] }
    ∃ endSt,
      Jvm.runJvmRes fbHooks 35 SelectionState_SelectingBox_FixedSelectingBox__serializer_childSerializers_prog
        (initSelDataState [(0, .heapRef 0)] hp jh) = some (.heapRef 4, endSt) ∧
      endSt.jvmHeap.get? 4 = some (.objArray clsKSer #[.heapRef 1, .heapRef 2, .heapRef 2, .heapRef 5]) ∧
      selGetField? endSt.jvmHeap 5 "nullableOf" = some (.heapRef 3) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
  · exact ⟨rfl, rfl⟩

theorem fixedSelectingBox_serializer_clinit_equiv (hp : SelDataHeap) :
    ∃ endSt,
      Jvm.runJvmRes fbHooks 40 SelectionState_SelectingBox_FixedSelectingBox__serializer_clinit_prog
        (initSelDataState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsFixedBoxSer "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsFixedBoxSer "descriptor" = some (.heapRef 1) ∧
      selGetField? endSt.jvmHeap 1 "serialName" =
        some (.str "com.alexvanyo.composelife.ui.cells.SelectionState.SelectingBox.FixedSelectingBox") ∧
      selGetField? endSt.jvmHeap 1 "elem:topLeft" = some (.bool false) ∧
      selGetField? endSt.jvmHeap 1 "elem:width" = some (.bool false) ∧
      selGetField? endSt.jvmHeap 1 "elem:height" = some (.bool false) ∧
      selGetField? endSt.jvmHeap 1 "elem:previousTransientSelectingBox" = some (.bool false) := by
  jvm_to_fast
  · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def mkFixedSerHeap (tl : UInt64) (w h : UInt32) (r : Nat) : Jvm.JvmHeap SelDataExt :=
  { objects := #[
      .instance clsFixedBoxSer [],
      .instance "kotlinx/serialization/encoding/Encoder" [],
      .instance clsFixedBox
        [("topLeft", .i64 tl), ("width", .i32 w), ("height", .i32 h),
         ("previousTransientSelectingBox", .heapRef 3)],
      .instance clsTransientBox [("rect", .ext (.rect r))],
      .instance clsPluginDesc [],
      .instance clsIntOffsetSer [],
      .instance clsTransientBoxSer []]
    statics := [
      (clsIntOffsetSer, "INSTANCE", .heapRef 5),
      (clsTransientBoxSer, "INSTANCE", .heapRef 6),
      (clsFixedBoxSer, "descriptor", .heapRef 4)] }

theorem fixedSelectingBox_writeSelf_equiv (tl : UInt64) (w h : UInt32) (r : Nat) (hp : SelDataHeap) :
    let jh := mkFixedSerHeap tl w h r
    ∃ endSt,
      Jvm.runJvmRes fbHooks 40
        SelectionState_SelectingBox_FixedSelectingBox_write_Self_ComposeLife_ui_cells_prog
        (initSelDataState [(0, .heapRef 2), (1, .heapRef 1), (2, .heapRef 4)] hp jh) =
        some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 1 "s:0" = some (.ext (.boxedIntOffset tl)) ∧
      selGetField? endSt.jvmHeap 1 "i:1" = some (.i32 w) ∧
      selGetField? endSt.jvmHeap 1 "i:2" = some (.i32 h) ∧
      selGetField? endSt.jvmHeap 1 "ns:3" = some (.heapRef 3) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem fixedSelectingBox_serializer_serialize_equiv (tl : UInt64) (w h : UInt32) (r : Nat) (hp : SelDataHeap) :
    let jh := mkFixedSerHeap tl w h r
    ∃ endSt,
      Jvm.runJvmRes fbHooks 40
        SelectionState_SelectingBox_FixedSelectingBox__serializer_serialize_prog
        (initSelDataState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] hp jh) =
        some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 1 "begin" = some (.heapRef 4) ∧
      selGetField? endSt.jvmHeap 1 "s:0" = some (.ext (.boxedIntOffset tl)) ∧
      selGetField? endSt.jvmHeap 1 "i:1" = some (.i32 w) ∧
      selGetField? endSt.jvmHeap 1 "i:2" = some (.i32 h) ∧
      selGetField? endSt.jvmHeap 1 "ns:3" = some (.heapRef 3) ∧
      selGetField? endSt.jvmHeap 1 "end" = some (.heapRef 4) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fixedSelectingBox_serializer_serialize_bridge_equiv
    (tl : UInt64) (w h : UInt32) (r : Nat) (hp : SelDataHeap) :
    let jh := mkFixedSerHeap tl w h r
    ∃ endSt,
      Jvm.runJvmRes fbHooks 15
        SelectionState_SelectingBox_FixedSelectingBox__serializer_serialize_1_prog
        (initSelDataState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] hp jh) =
        some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 1 "delegatedSelf" = some (.heapRef 0) ∧
      selGetField? endSt.jvmHeap 1 "delegatedVal" = some (.heapRef 2) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
  · exact ⟨rfl, rfl⟩

private def mkFixedDecHeap (tl : UInt64) (w h : UInt32) (r : Nat)
    (seq : Bool) (i0 i1 i2 i3 i4 : UInt32) : Jvm.JvmHeap SelDataExt :=
  { objects := #[
      .instance clsFixedBoxSer [],
      .instance "kotlinx/serialization/encoding/Decoder"
        [("decodeSeq", .bool seq),
         ("s:0", .ext (.boxedIntOffset tl)), ("i:1", .i32 w), ("i:2", .i32 h), ("ns:3", .heapRef 2),
         ("idxPos", .i32 0), ("idx:0", .i32 i0), ("idx:1", .i32 i1),
         ("idx:2", .i32 i2), ("idx:3", .i32 i3), ("idx:4", .i32 i4)],
      .instance clsTransientBox [("rect", .ext (.rect r))],
      .instance clsPluginDesc [],
      .instance clsIntOffsetSer [],
      .instance clsTransientBoxSer []]
    statics := [
      (clsIntOffsetSer, "INSTANCE", .heapRef 4),
      (clsTransientBoxSer, "INSTANCE", .heapRef 5),
      (clsFixedBoxSer, "descriptor", .heapRef 3)] }

theorem fixedSelectingBox_serializer_deserialize_loop_and_unknown_equiv
    (tl : UInt64) (w h : UInt32) (r : Nat) (hp : SelDataHeap) :
    let jhLoop := mkFixedDecHeap tl w h r false 0 1 2 3 0xFFFFFFFF
    let jhUnknown := mkFixedDecHeap tl w h r false 4 0 0 0 0
    (∃ endSt,
      Jvm.runJvmRes fbHooks 140
        SelectionState_SelectingBox_FixedSelectingBox__serializer_deserialize_prog
        (initSelDataState [(0, .heapRef 0), (1, .heapRef 1)] hp jhLoop) =
        some (.heapRef 6, endSt) ∧
      selGetField? endSt.jvmHeap 6 "topLeft" = some (.i64 tl) ∧
      selGetField? endSt.jvmHeap 6 "width" = some (.i32 w) ∧
      selGetField? endSt.jvmHeap 6 "height" = some (.i32 h) ∧
      selGetField? endSt.jvmHeap 6 "previousTransientSelectingBox" = some (.heapRef 2) ∧
      selGetField? endSt.jvmHeap 1 "end" = some (.heapRef 3)) ∧
    Jvm.runJvmRes fbHooks 80
      SelectionState_SelectingBox_FixedSelectingBox__serializer_deserialize_prog
      (initSelDataState [(0, .heapRef 0), (1, .heapRef 1)] hp jhUnknown) = none := by
  dsimp only
  refine ⟨?_, rfl⟩
  jvm_to_fast
  · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem fixedSelectingBox_serializer_deserialize_bridge_equiv
    (tl : UInt64) (w h : UInt32) (r : Nat) (hp : SelDataHeap) :
    let jh := mkFixedDecHeap tl w h r true 0 0 0 0 0
    ∃ endSt,
      Jvm.runJvmRes fbHooks 15
        SelectionState_SelectingBox_FixedSelectingBox__serializer_deserialize_1_prog
        (initSelDataState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.heapRef 6, endSt) ∧
      selGetField? endSt.jvmHeap 6 "delegatedSelf" = some (.heapRef 0) ∧
      selGetField? endSt.jvmHeap 6 "delegatedDec" = some (.heapRef 1) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
  · exact ⟨rfl, rfl⟩

/-! ### Group 4: `SelectionState$Selection` + `$$serializer` + `$Companion` (29 programs) -/

private def mkSelectionHeap (cs : Nat) (off : UInt64) : Jvm.JvmHeap SelDataExt :=
  { objects := #[.instance clsSelection [("cellState", .ext (.cellState cs)), ("offset", .i64 off)]] }

theorem selection_init_and_bridges_equiv (cs : Nat) (off : UInt64) (hp : SelDataHeap) :
    let jhEmpty : Jvm.JvmHeap SelDataExt :=
      { objects := #[.instance clsSelection [], .instance clsSelectionSer [], .instance clsPluginDesc []]
        statics := [(clsSelectionSer, "INSTANCE", .heapRef 1), (clsSelectionSer, "descriptor", .heapRef 2)] }
    (∃ endSt,
      Jvm.runJvmRes selHooks 20 SelectionState_Selection_init_prog
        (initSelDataState [(0, .heapRef 0), (1, .ext (.cellState cs)), (2, .i64 off)] hp jhEmpty) =
        some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 0 "cellState" = some (.ext (.cellState cs)) ∧
      selGetField? endSt.jvmHeap 0 "offset" = some (.i64 off)) ∧
    (∃ endSt,
      Jvm.runJvmRes selHooks 20 SelectionState_Selection_init_2_prog
        (initSelDataState [(0, .heapRef 0), (1, .ext (.cellState cs)), (2, .i64 off), (4, .null)] hp jhEmpty) =
        some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 0 "cellState" = some (.ext (.cellState cs)) ∧
      selGetField? endSt.jvmHeap 0 "offset" = some (.i64 off)) ∧
    (∃ endSt,
      Jvm.runJvmRes selHooks 30 SelectionState_Selection_init_1_prog
        (initSelDataState [(0, .heapRef 0), (1, .i32 3), (2, .ext (.cellState cs)),
          (3, .ext (.boxedIntOffset off)), (4, .null)] hp jhEmpty) = some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 0 "cellState" = some (.ext (.cellState cs)) ∧
      selGetField? endSt.jvmHeap 0 "offset" = some (.i64 off)) ∧
    Jvm.runJvmRes selHooks 30 SelectionState_Selection_init_1_prog
      (initSelDataState [(0, .heapRef 0), (1, .i32 1), (2, .ext (.cellState cs)),
        (3, .null), (4, .null)] hp jhEmpty) = none ∧
    (∃ endSt,
      Jvm.runJvmRes selHooks 20 SelectionState_Selection_init_3_prog
        (initSelDataState [(0, .heapRef 0), (1, .i32 3), (2, .ext (.cellState cs)),
          (3, .ext (.boxedIntOffset off)), (4, .null), (5, .null)] hp jhEmpty) = some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 0 "cellState" = some (.ext (.cellState cs)) ∧
      selGetField? endSt.jvmHeap 0 "offset" = some (.i64 off)) :=
  ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, rfl, ⟨_, rfl, rfl, rfl⟩⟩

theorem selection_getters_components_annotations_clinit_equiv (cs : Nat) (off : UInt64) (hp : SelDataHeap) :
    let jh := mkSelectionHeap cs off
    Jvm.runJvm selHooks 10 SelectionState_Selection_getCellState_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.ext (.cellState cs)) ∧
    Jvm.runJvm selHooks 5 SelectionState_Selection_getCellState_annotations_prog
      (initSelDataState [] hp jh) = some .unit ∧
    Jvm.runJvm selHooks 10 SelectionState_Selection_getOffset_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.i64 off) ∧
    Jvm.runJvm selHooks 5 SelectionState_Selection_getOffset_nOcc_ac_annotations_prog
      (initSelDataState [] hp jh) = some .unit ∧
    Jvm.runJvm selHooks 10 SelectionState_Selection_component1_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.ext (.cellState cs)) ∧
    Jvm.runJvm selHooks 10 SelectionState_Selection_component2_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.i64 off) ∧
    (∃ endSt,
      Jvm.runJvmRes selHooks 15 SelectionState_Selection_clinit_prog
        (initSelDataState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsSelection "Companion" = some (.heapRef 0)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, rfl⟩⟩

theorem selection_copy_and_default_equiv
    (cs0 cs1 : Nat) (off0 off1 : UInt64) (keepAll : Bool) (hp : SelDataHeap) :
    let mask : UInt32 := if keepAll then 3 else 0
    let jh := mkSelectionHeap cs0 off0
    (∃ endSt,
      Jvm.runJvmRes selHooks 25 SelectionState_Selection_copy_prog
        (initSelDataState [(0, .heapRef 0), (1, .ext (.cellState cs1)), (2, .i64 off1)] hp jh) =
        some (.heapRef 1, endSt) ∧
      selGetField? endSt.jvmHeap 1 "cellState" = some (.ext (.cellState cs1)) ∧
      selGetField? endSt.jvmHeap 1 "offset" = some (.i64 off1)) ∧
    (∃ endSt,
      Jvm.runJvmRes selHooks 35 SelectionState_Selection_copy_I_oMVgE_default_prog
        (initSelDataState [(0, .heapRef 0), (1, .ext (.cellState cs1)), (2, .i64 off1), (4, .i32 mask)]
          hp jh) = some (.heapRef 1, endSt) ∧
      selGetField? endSt.jvmHeap 1 "cellState" = some (.ext (.cellState (if keepAll then cs0 else cs1))) ∧
      selGetField? endSt.jvmHeap 1 "offset" = some (.i64 (if keepAll then off0 else off1))) := by
  refine ⟨?_, ?_⟩
  · jvm_to_fast
    · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl⟩
  · cases keepAll <;> (
      jvm_to_fast
      · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
      · exact ⟨rfl, rfl⟩
    )

theorem selection_toString_hashCode_equals_equiv
    (cs0 cs1 : Nat) (off0 off1 : UInt64) (hp : SelDataHeap) :
    let jh : Jvm.JvmHeap SelDataExt :=
      { objects := #[
          .instance clsSelection [("cellState", .ext (.cellState cs0)), ("offset", .i64 off0)],
          .instance clsSelection [("cellState", .ext (.cellState cs1)), ("offset", .i64 off1)],
          .instance "java/lang/Object" []] }
    (∃ endSt,
      Jvm.runJvmRes selHooks 20 SelectionState_Selection_toString_prog
        (initSelDataState [(0, .heapRef 0)] hp jh) =
        some (.str ("Selection(cellState=" ++ hp.cellStateToString cs0 ++
          ", offset=" ++ hp.intOffsetToString off0 ++ ")"), endSt)) ∧
    Jvm.runJvm selHooks 25 SelectionState_Selection_hashCode_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) =
      some (.i32 (hp.cellStateHash cs0 * 31 + hp.intOffsetHash off0)) ∧
    Jvm.runJvm selHooks 15 SelectionState_Selection_equals_prog
      (initSelDataState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) = some (.i32 1) ∧
    Jvm.runJvm selHooks 15 SelectionState_Selection_equals_prog
      (initSelDataState [(0, .heapRef 0), (1, .null)] hp jh) = some (.i32 0) ∧
    Jvm.runJvm selHooks 15 SelectionState_Selection_equals_prog
      (initSelDataState [(0, .heapRef 0), (1, .heapRef 2)] hp jh) = some (.i32 0) ∧
    (∃ endSt,
      Jvm.runJvmRes selHooks 35 SelectionState_Selection_equals_prog
        (initSelDataState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 (if (cs0 == cs1) && (off0 == off1) then 1 else 0), endSt)) := by
  dsimp only
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
  · let jh : Jvm.JvmHeap SelDataExt :=
      { objects := #[
          .instance clsSelection [("cellState", .ext (.cellState cs0)), ("offset", .i64 off0)],
          .instance clsSelection [("cellState", .ext (.cellState cs1)), ("offset", .i64 off1)],
          .instance "java/lang/Object" []] }
    let locs := (initSelDataState [(0, .heapRef 0)] hp jh).locals
    let stk : List SelVal := [.str (hp.intOffsetToString off0), .ext (.cellState cs0)]
    let outStr :=
      "Selection(cellState=" ++ hp.cellStateToString cs0 ++
        ", offset=" ++ hp.intOffsetToString off0 ++ ")"
    have hcat :
        Jvm.stepInstr selHooks
          (.invokedynamic "makeConcatWithConstants" "Selection(cellState=\x01, offset=\x01)"
            "(Lcom/alexvanyo/composelife/model/CellState;Ljava/lang/String;)Ljava/lang/String;")
          ⟨5, stk, locs, jh, hp⟩ =
        .inl (some ⟨6, [.str outStr], locs, jh, hp⟩) := by
      have hraw :
          Jvm.evalMakeConcatWithConstants
            "Selection(cellState=\x01, offset=\x01)"
            "(Lcom/alexvanyo/composelife/model/CellState;Ljava/lang/String;)Ljava/lang/String;"
            stk (selHooks.formatConcatArgExt jh hp) =
          some (
            foldCharsAppend "Selection(cellState=".toList (hp.cellStateToString cs0 ++
            foldCharsAppend ", offset=".toList (hp.intOffsetToString off0 ++
            foldCharsAppend ")".toList "")), []) := rfl
      have hev :
          Jvm.evalMakeConcatWithConstants
            "Selection(cellState=\x01, offset=\x01)"
            "(Lcom/alexvanyo/composelife/model/CellState;Ljava/lang/String;)Ljava/lang/String;"
            stk (selHooks.formatConcatArgExt jh hp) = some (outStr, []) := by
        rw [hraw]
        simp only [foldCharsAppend_eq, String.ofList_toList, String.append_empty, String.append_assoc, outStr]
      unfold Jvm.stepInstr
      simp only [beq_self_eq_true, ↓reduceIte, hev]
    jvm_to_fast
    dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 5; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr selHooks rfl (fun h => by cases h.1) hcat rfl]
    jvm_auto_step
  · cases hcs : (cs0 == cs1)
    · jvm_to_fast; dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; jvm_auto_step
      rw [Jvm.runJvmResFast_step_of_stepInstr selHooks rfl (fun h => by cases h.1) step_areEqual_cellState rfl]
      simp only [hcs]; jvm_auto_step
    · cases hoff : (off0 == off1) <;> (
        jvm_to_fast; dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; jvm_auto_step
        rw [Jvm.runJvmResFast_step_of_stepInstr selHooks rfl (fun h => by cases h.1) step_areEqual_cellState rfl]
        simp only [hcs]; jvm_auto_step; simp only [hoff]; jvm_auto_step
      )

theorem selection_companion_and_serializer_meta_equiv (hp : SelDataHeap) :
    let jh : Jvm.JvmHeap SelDataExt :=
      { objects := #[
          .instance clsSelectionComp [],
          .instance clsSelectionSer [],
          .instance clsPluginDesc [],
          .instance clsJsonCellStateSer [],
          .instance clsIntOffsetSer []]
        statics := [
          (clsSelectionSer, "INSTANCE", .heapRef 1),
          (clsSelectionSer, "descriptor", .heapRef 2),
          (clsJsonCellStateSer, "INSTANCE", .heapRef 3),
          (clsIntOffsetSer, "INSTANCE", .heapRef 4)] }
    (∃ endSt,
      Jvm.runJvmRes selHooks 10 SelectionState_Selection_Companion_init_prog
        (initSelDataState [(0, .heapRef 0)] hp jh) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes selHooks 10 SelectionState_Selection_Companion_init_1_prog
        (initSelDataState [(0, .heapRef 0), (1, .null)] hp jh) = some (.unit, endSt)) ∧
    Jvm.runJvm selHooks 10 SelectionState_Selection_Companion_serializer_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.heapRef 1) ∧
    (∃ endSt,
      Jvm.runJvmRes selHooks 10 SelectionState_Selection__serializer_init_prog
        (initSelDataState [(0, .heapRef 1)] hp jh) = some (.unit, endSt)) ∧
    Jvm.runJvm selHooks 10 SelectionState_Selection__serializer_getDescriptor_prog
      (initSelDataState [(0, .heapRef 1)] hp jh) = some (.heapRef 2) ∧
    (∃ endSt,
      Jvm.runJvmRes selHooks 25 SelectionState_Selection__serializer_childSerializers_prog
        (initSelDataState [(0, .heapRef 1)] hp jh) = some (.heapRef 5, endSt) ∧
      endSt.jvmHeap.get? 5 = some (.objArray clsKSer #[.heapRef 3, .heapRef 4])) ∧
    (∃ endSt,
      Jvm.runJvmRes selHooks 10 SelectionState_Selection__serializer_typeParametersSerializers_prog
        (initSelDataState [(0, .heapRef 1)] hp jh) = some (.heapRef 5, endSt) ∧
      endSt.jvmHeap.get? 5 = some (.objArray clsKSer #[])) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

theorem selection_serializer_clinit_equiv (hp : SelDataHeap) :
    ∃ endSt,
      Jvm.runJvmRes selHooks 35 SelectionState_Selection__serializer_clinit_prog
        (initSelDataState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsSelectionSer "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsSelectionSer "descriptor" = some (.heapRef 1) ∧
      selGetField? endSt.jvmHeap 1 "serialName" =
        some (.str "com.alexvanyo.composelife.ui.cells.SelectionState.Selection") ∧
      selGetField? endSt.jvmHeap 1 "elem:cellState" = some (.bool false) ∧
      selGetField? endSt.jvmHeap 1 "elem:offset" = some (.bool false) := by
  jvm_to_fast
  · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def mkSelectionSerHeap (cs : Nat) (off : UInt64) : Jvm.JvmHeap SelDataExt :=
  { objects := #[
      .instance clsSelectionSer [],
      .instance "kotlinx/serialization/encoding/Encoder" [],
      .instance clsSelection [("cellState", .ext (.cellState cs)), ("offset", .i64 off)],
      .instance clsPluginDesc [],
      .instance clsJsonCellStateSer [],
      .instance clsIntOffsetSer []]
    statics := [
      (clsJsonCellStateSer, "INSTANCE", .heapRef 4),
      (clsIntOffsetSer, "INSTANCE", .heapRef 5),
      (clsSelectionSer, "descriptor", .heapRef 3)] }

theorem selection_writeSelf_and_serialize_equiv (cs : Nat) (off : UInt64) (hp : SelDataHeap) :
    let jh := mkSelectionSerHeap cs off
    (∃ endSt,
      Jvm.runJvmRes selHooks 30 SelectionState_Selection_write_Self_ComposeLife_ui_cells_prog
        (initSelDataState [(0, .heapRef 2), (1, .heapRef 1), (2, .heapRef 3)] hp jh) =
        some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 1 "s:0" = some (.ext (.cellState cs)) ∧
      selGetField? endSt.jvmHeap 1 "s:1" = some (.ext (.boxedIntOffset off))) ∧
    (∃ endSt,
      Jvm.runJvmRes selHooks 35 SelectionState_Selection__serializer_serialize_prog
        (initSelDataState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] hp jh) =
        some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 1 "begin" = some (.heapRef 3) ∧
      selGetField? endSt.jvmHeap 1 "s:0" = some (.ext (.cellState cs)) ∧
      selGetField? endSt.jvmHeap 1 "s:1" = some (.ext (.boxedIntOffset off)) ∧
      selGetField? endSt.jvmHeap 1 "end" = some (.heapRef 3)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · jvm_to_fast; · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast; · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl, rfl, rfl⟩

theorem selection_serializer_serialize_bridge_equiv (cs : Nat) (off : UInt64) (hp : SelDataHeap) :
    let jh := mkSelectionSerHeap cs off
    ∃ endSt,
      Jvm.runJvmRes selHooks 15 SelectionState_Selection__serializer_serialize_1_prog
        (initSelDataState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] hp jh) =
        some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 1 "delegatedSelf" = some (.heapRef 0) ∧
      selGetField? endSt.jvmHeap 1 "delegatedVal" = some (.heapRef 2) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
  · exact ⟨rfl, rfl⟩

private def mkSelectionDecHeap (cs : Nat) (off : UInt64)
    (seq : Bool) (i0 i1 i2 : UInt32) : Jvm.JvmHeap SelDataExt :=
  { objects := #[
      .instance clsSelectionSer [],
      .instance "kotlinx/serialization/encoding/Decoder"
        [("decodeSeq", .bool seq),
         ("s:0", .ext (.cellState cs)), ("s:1", .ext (.boxedIntOffset off)),
         ("idxPos", .i32 0), ("idx:0", .i32 i0), ("idx:1", .i32 i1), ("idx:2", .i32 i2)],
      .instance clsPluginDesc [],
      .instance clsJsonCellStateSer [],
      .instance clsIntOffsetSer []]
    statics := [
      (clsJsonCellStateSer, "INSTANCE", .heapRef 3),
      (clsIntOffsetSer, "INSTANCE", .heapRef 4),
      (clsSelectionSer, "descriptor", .heapRef 2)] }

theorem selection_serializer_deserialize_loop_and_unknown_equiv (cs : Nat) (off : UInt64) (hp : SelDataHeap) :
    let jhLoop := mkSelectionDecHeap cs off false 0 1 0xFFFFFFFF
    let jhUnknown := mkSelectionDecHeap cs off false 2 0 0
    (∃ endSt,
      Jvm.runJvmRes selHooks 100 SelectionState_Selection__serializer_deserialize_prog
        (initSelDataState [(0, .heapRef 0), (1, .heapRef 1)] hp jhLoop) =
        some (.heapRef 5, endSt) ∧
      selGetField? endSt.jvmHeap 5 "cellState" = some (.ext (.cellState cs)) ∧
      selGetField? endSt.jvmHeap 5 "offset" = some (.i64 off) ∧
      selGetField? endSt.jvmHeap 1 "end" = some (.heapRef 2)) ∧
    Jvm.runJvmRes selHooks 70 SelectionState_Selection__serializer_deserialize_prog
      (initSelDataState [(0, .heapRef 0), (1, .heapRef 1)] hp jhUnknown) = none := by
  dsimp only
  refine ⟨?_, rfl⟩
  jvm_to_fast
  · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
  · exact ⟨rfl, rfl, rfl⟩

theorem selection_serializer_deserialize_bridge_equiv (cs : Nat) (off : UInt64) (hp : SelDataHeap) :
    let jh := mkSelectionDecHeap cs off true 0 0 0
    ∃ endSt,
      Jvm.runJvmRes selHooks 15 SelectionState_Selection__serializer_deserialize_1_prog
        (initSelDataState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.heapRef 5, endSt) ∧
      selGetField? endSt.jvmHeap 5 "delegatedSelf" = some (.heapRef 0) ∧
      selGetField? endSt.jvmHeap 5 "delegatedDec" = some (.heapRef 1) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initSelDataState, Jvm.initJvmState, List.foldl]; rfl
  · exact ⟨rfl, rfl⟩

/-! ### Group 5: `SelectionStateKt$SelectionStateHolder$1` (2 programs) -/

theorem selectionStateHolder1_init_and_get_equiv (svId : Nat) (hp : SelDataHeap) :
    let jhEmpty : Jvm.JvmHeap SelDataExt := { objects := #[.instance clsSelHolder1 []] }
    let jh : Jvm.JvmHeap SelDataExt :=
      { objects := #[.instance clsSelHolder1 [("selectionSessionState", .ext (.sessionValue svId))]] }
    (∃ endSt,
      Jvm.runJvmRes noSelHooks 15 SelectionStateKt_SelectionStateHolder_1_init_prog
        (initSelDataState [(0, .heapRef 0), (1, .ext (.sessionValue svId))] hp jhEmpty) =
        some (.unit, endSt) ∧
      selGetField? endSt.jvmHeap 0 "selectionSessionState" = some (.ext (.sessionValue svId))) ∧
    Jvm.runJvm noSelHooks 10 SelectionStateKt_SelectionStateHolder_1_getSelectionSessionState_prog
      (initSelDataState [(0, .heapRef 0)] hp jh) = some (.ext (.sessionValue svId)) :=
  ⟨⟨_, rfl, rfl⟩, rfl⟩

/-! ### Cross-Module Contract Discharge (`SelectionStateCalleeContract`) -/

def selContractNoSelectionToString (hp : SelDataHeap) : Option SelVal :=
  let jh : Jvm.JvmHeap SelDataExt :=
    { objects := #[.instance clsNoSel [], .instance clsNoSel [], .instance "java/lang/Object" []] }
  Jvm.runJvm noSelHooks 10 SelectionState_NoSelection_toString_prog
    (initSelDataState [(0, .heapRef 0)] hp jh)

def selContractTransientBoxInit (hp : SelDataHeap) (r : Nat) : Option (Jvm.JvmHeap SelDataExt) :=
  let jhEmpty : Jvm.JvmHeap SelDataExt := { objects := #[.instance clsTransientBox []] }
  (Jvm.runJvmRes tbHooks 15 SelectionState_SelectingBox_TransientSelectingBox_init_prog
    (initSelDataState [(0, .heapRef 0), (1, .ext (.rect r))] hp jhEmpty)).map fun (_, st) => st.jvmHeap

def selContractTransientBoxGetRect (hp : SelDataHeap) (r : Nat) : Option SelVal :=
  Jvm.runJvm tbHooks 10 SelectionState_SelectingBox_TransientSelectingBox_getRect_prog
    (initSelDataState [(0, .heapRef 0)] hp (mkTransientBoxHeap r))

def selContractFixedBoxInit (hp : SelDataHeap) (tl : UInt64) (w h : UInt32) (r : Nat) :
    Option (Jvm.JvmHeap SelDataExt) :=
  let jhEmpty : Jvm.JvmHeap SelDataExt :=
    { objects := #[
        .instance clsFixedBox [],
        .instance clsTransientBox [("rect", .ext (.rect r))],
        .instance clsFixedBoxSer [],
        .instance clsPluginDesc []]
      statics := [(clsFixedBoxSer, "INSTANCE", .heapRef 2), (clsFixedBoxSer, "descriptor", .heapRef 3)] }
  (Jvm.runJvmRes fbHooks 20 SelectionState_SelectingBox_FixedSelectingBox_init_prog
    (initSelDataState [(0, .heapRef 0), (1, .i64 tl), (3, .i32 w), (4, .i32 h), (5, .heapRef 1)]
      hp jhEmpty)).map fun (_, st) => st.jvmHeap

def selContractFixedBoxGetTopLeft (hp : SelDataHeap) (tl : UInt64) (w h : UInt32) (r : Nat) : Option SelVal :=
  let jh := mkFixedBoxHeap tl w h (.heapRef 1) #[.instance clsTransientBox [("rect", .ext (.rect r))]]
  Jvm.runJvm fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox_getTopLeft_prog
    (initSelDataState [(0, .heapRef 0)] hp jh)

def selContractFixedBoxGetWidth (hp : SelDataHeap) (tl : UInt64) (w h : UInt32) (r : Nat) : Option SelVal :=
  let jh := mkFixedBoxHeap tl w h (.heapRef 1) #[.instance clsTransientBox [("rect", .ext (.rect r))]]
  Jvm.runJvm fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox_getWidth_prog
    (initSelDataState [(0, .heapRef 0)] hp jh)

def selContractFixedBoxGetHeight (hp : SelDataHeap) (tl : UInt64) (w h : UInt32) (r : Nat) : Option SelVal :=
  let jh := mkFixedBoxHeap tl w h (.heapRef 1) #[.instance clsTransientBox [("rect", .ext (.rect r))]]
  Jvm.runJvm fbHooks 10 SelectionState_SelectingBox_FixedSelectingBox_getHeight_prog
    (initSelDataState [(0, .heapRef 0)] hp jh)

def selContractSelectionInit (hp : SelDataHeap) (cs : Nat) (off : UInt64) : Option (Jvm.JvmHeap SelDataExt) :=
  let jhEmpty : Jvm.JvmHeap SelDataExt :=
    { objects := #[.instance clsSelection [], .instance clsSelectionSer [], .instance clsPluginDesc []]
      statics := [(clsSelectionSer, "INSTANCE", .heapRef 1), (clsSelectionSer, "descriptor", .heapRef 2)] }
  (Jvm.runJvmRes selHooks 20 SelectionState_Selection_init_prog
    (initSelDataState [(0, .heapRef 0), (1, .ext (.cellState cs)), (2, .i64 off)] hp jhEmpty)).map
    fun (_, st) => st.jvmHeap

def selContractSelectionGetCellState (hp : SelDataHeap) (cs : Nat) (off : UInt64) : Option SelVal :=
  Jvm.runJvm selHooks 10 SelectionState_Selection_getCellState_prog
    (initSelDataState [(0, .heapRef 0)] hp (mkSelectionHeap cs off))

def selContractSelectionGetOffset (hp : SelDataHeap) (cs : Nat) (off : UInt64) : Option SelVal :=
  Jvm.runJvm selHooks 10 SelectionState_Selection_getOffset_prog
    (initSelDataState [(0, .heapRef 0)] hp (mkSelectionHeap cs off))

def selContractHolderGetSessionState (hp : SelDataHeap) (svId : Nat) : Option SelVal :=
  let jh : Jvm.JvmHeap SelDataExt :=
    { objects := #[.instance clsSelHolder1 [("selectionSessionState", .ext (.sessionValue svId))]] }
  Jvm.runJvm noSelHooks 10 SelectionStateKt_SelectionStateHolder_1_getSelectionSessionState_prog
    (initSelDataState [(0, .heapRef 0)] hp jh)

/-- Discharges `SelectionStateCalleeContract` against compiled `SelectionState` bytecode. -/
theorem selectionState_satisfies_contract (hp : SelDataHeap) :
    ComposeLife.UiCells.Contract.SelectionStateCalleeContract
      (fun (v : SelVal) => match v with | .ext (.rect r) => some r | _ => none)
      (fun (v : SelVal) => match v with | .ext (.cellState cs) => some cs | _ => none)
      (fun (v : SelVal) => match v with | .ext (.sessionValue sv) => some sv | _ => none)
      selGetField?
      (selContractNoSelectionToString hp)
      (selContractTransientBoxInit hp)
      (selContractTransientBoxGetRect hp)
      (selContractFixedBoxInit hp)
      (selContractFixedBoxGetTopLeft hp)
      (selContractFixedBoxGetWidth hp)
      (selContractFixedBoxGetHeight hp)
      (selContractSelectionInit hp)
      (selContractSelectionGetCellState hp)
      (selContractSelectionGetOffset hp)
      (selContractHolderGetSessionState hp) := by
  refine
    { noSelectionToString := (noSelection_init_toString_hashCode_equals_equiv hp).2.1
      transientBoxInit := ?_
      transientBoxGetRect := ?_
      fixedBoxInit := ?_
      fixedBoxGetters := ?_
      selectionInit := ?_
      selectionGetters := ?_
      holderGetSessionState := ?_ }
  · intro r
    rcases (transientSelectingBox_init_getters_annotations_equiv r hp).1 with ⟨endSt, hrun, hrect⟩
    exact ⟨endSt.jvmHeap, by simp [selContractTransientBoxInit, hrun], by simp [hrect]⟩
  · intro r
    exact ⟨.ext (.rect r), (transientSelectingBox_init_getters_annotations_equiv r hp).2.1, rfl⟩
  · intro tl w h r
    rcases (fixedSelectingBox_init_and_bridges_equiv tl w h r hp).1 with ⟨endSt, hrun, htl, hw, hh, _⟩
    exact ⟨endSt.jvmHeap, by simp [selContractFixedBoxInit, hrun], htl, hw, hh⟩
  · intro tl w h r
    have hg := fixedSelectingBox_getters_components_annotations_clinit_equiv tl w h r hp
    exact ⟨hg.1, hg.2.2.1, hg.2.2.2.1⟩
  · intro cs off
    rcases (selection_init_and_bridges_equiv cs off hp).1 with ⟨endSt, hrun, hcs, hoff⟩
    exact ⟨endSt.jvmHeap, by simp [selContractSelectionInit, hrun], by simp [hcs], hoff⟩
  · intro cs off
    have hg := selection_getters_components_annotations_clinit_equiv cs off hp
    exact ⟨⟨.ext (.cellState cs), hg.1, rfl⟩, hg.2.2.1⟩
  · intro svId
    exact ⟨.ext (.sessionValue svId), (selectionStateHolder1_init_and_get_equiv svId hp).2, rfl⟩

end UiCells.KotlinJvmVerification

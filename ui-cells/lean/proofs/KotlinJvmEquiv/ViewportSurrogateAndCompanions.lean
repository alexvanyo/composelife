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
import KotlinJvmBytecode

namespace UiCells.KotlinJvmVerification

open UiCells.JvmVerification
open UiCells.KotlinJvmBytecode

set_option maxRecDepth 8000

/-! ### Class Name Constants -/

private abbrev vscClsHandleState : String :=
  "com/alexvanyo/composelife/ui/cells/HandleState"
private abbrev vscClsMutableState : String :=
  "androidx/compose/runtime/MutableState"
private abbrev vscClsVpComp : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Companion"
private abbrev vscClsVpSer : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Serializer"
private abbrev vscClsSurrogate : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate"
private abbrev vscClsSurrogateComp : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate$Companion"
private abbrev vscClsSurrogateSer : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate$$serializer"
private abbrev vscClsOffsetSer : String :=
  "com/alexvanyo/composelife/serialization/OffsetSerializer"
private abbrev vscClsClosedFloatRangeSer : String :=
  "com/alexvanyo/composelife/serialization/ClosedFloatRangeSerializer"
private abbrev vscClsFloatSer : String :=
  "kotlinx/serialization/internal/FloatSerializer"
private abbrev vscClsKSer : String :=
  "kotlinx/serialization/KSerializer"
private abbrev vscClsPluginDesc : String :=
  "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
private abbrev vscClsUnknownFieldEx : String :=
  "kotlinx/serialization/UnknownFieldException"
private abbrev vscClsSealedSer : String :=
  "kotlinx/serialization/SealedClassSerializer"
private abbrev vscClsObjSer : String :=
  "kotlinx/serialization/internal/ObjectSerializer"
private abbrev vscClsKClass : String :=
  "kotlin/reflect/KClass"
private abbrev vscClsAnnotation : String :=
  "java/lang/annotation/Annotation"
private abbrev vscClsSelState : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState"
private abbrev vscClsSelStateComp : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$Companion"
private abbrev vscClsNoSel : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$NoSelection"
private abbrev vscClsFixedBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox"
private abbrev vscClsFixedBoxSer : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox$$serializer"
private abbrev vscClsTransientBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox"
private abbrev vscClsTransientBoxSer : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox$$serializer"
private abbrev vscClsSelection : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$Selection"
private abbrev vscClsSelectionSer : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$Selection$$serializer"

/-! ### Self-Contained Extension Values, Heap, Subtyping, and Hooks -/

/-- Extension values for `HandleState`, `MutableCellWindowViewportStateImpl` companions/surrogate,
    and `SelectionState$Companion`. -/
inductive VscExt where
  | draggableState (id : Nat)
  | scaleRange (id : Nat)
  | boxedOffset (packed : UInt64)
  deriving Repr, Inhabited

abbrev VscVal := Jvm.JvmVal VscExt

/-- Parametric oracle heap for `Offset`, `Float`, and `ClosedRange` methods. -/
structure VscHeap where
  offsetHash : UInt64 → UInt32 := fun v => (v ^^^ (v >>> 32)).toUInt32
  offsetToString : UInt64 → String := fun v => "Offset(" ++ toString v ++ ")"
  floatHash : Float32 → UInt32 := fun f => if f.isNaN then 0x7fc00000 else f.toBits
  floatCmp : Float32 → Float32 → UInt32 := fun a b =>
    if a.isNaN then (if b.isNaN then 0 else 1)
    else if b.isNaN then 0xffffffff
    else if a.toBits == b.toBits then 0
    else if a.toBits == 0x80000000 && b.toBits == 0x00000000 then 0xffffffff
    else if a.toBits == 0x00000000 && b.toBits == 0x80000000 then 1
    else if a < b then 0xffffffff else 1
  floatToString : Float32 → String := fun f => "Float#" ++ toString f.toBits
  scaleRangeHash : Nat → UInt32 := fun id => UInt32.ofNat id
  scaleRangeToString : Nat → String := fun id => "ClosedRange#" ++ toString id

abbrev VscState := Jvm.JvmState VscExt VscHeap

def initVscState (slots : List (Nat × VscVal))
    (hp : VscHeap := {}) (jh : Jvm.JvmHeap VscExt := {}) : VscState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def vscGetField? (jh : Jvm.JvmHeap VscExt) (addr : Nat) (field : String) : Option VscVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

private def vscUpdateInstInList (f : String → List (String × VscVal) → Option (Jvm.HeapObj VscExt)) :
    List (Jvm.HeapObj VscExt) → Nat → Option (List (Jvm.HeapObj VscExt))
  | [], _ => none
  | obj :: objs, 0 =>
    match obj with
    | .instance c fs => (f c fs).map (· :: objs)
    | _ => none
  | obj :: objs, n + 1 => (vscUpdateInstInList f objs n).map (obj :: ·)

private def vscHeapUpdateInst (h : Jvm.JvmHeap VscExt) (addr : Nat)
    (f : String → List (String × VscVal) → Option (Jvm.HeapObj VscExt)) :
    Option (Jvm.JvmHeap VscExt) :=
  match h with
  | ⟨⟨objs⟩, statics⟩ => (vscUpdateInstInList f objs addr).map fun objs' => ⟨⟨objs'⟩, statics⟩

private def vscBeqExt : VscExt → VscExt → Bool
  | .draggableState a, .draggableState b => a == b
  | .scaleRange a, .scaleRange b => a == b
  | .boxedOffset a, .boxedOffset b => a == b
  | _, _ => false

private def vscFormatConcatArg (_jh : Jvm.JvmHeap VscExt) (hp : VscHeap) :
    VscVal → Option String
  | .f32 f => some (hp.floatToString f)
  | .ext (.scaleRange id) => some (hp.scaleRangeToString id)
  | _ => none

private def vscCheckCast (cls : String) (v : VscVal) : Option VscVal :=
  match cls, v with
  | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => some v
  | "kotlin/ranges/ClosedRange", .ext (.scaleRange _) => some v
  | "com/alexvanyo/composelife/ui/util/AnchoredDraggable2DState", .ext (.draggableState _) => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def vscIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "androidx/compose/runtime/MutableState",
      "androidx/compose/runtime/State" => true
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Serializer",
      "kotlinx/serialization/KSerializer" => true
  | "com/alexvanyo/composelife/serialization/OffsetSerializer",
      "kotlinx/serialization/SerializationStrategy" => true
  | "com/alexvanyo/composelife/serialization/OffsetSerializer",
      "kotlinx/serialization/DeserializationStrategy" => true
  | "com/alexvanyo/composelife/serialization/OffsetSerializer",
      "kotlinx/serialization/KSerializer" => true
  | "com/alexvanyo/composelife/serialization/ClosedFloatRangeSerializer",
      "kotlinx/serialization/SerializationStrategy" => true
  | "com/alexvanyo/composelife/serialization/ClosedFloatRangeSerializer",
      "kotlinx/serialization/DeserializationStrategy" => true
  | "com/alexvanyo/composelife/serialization/ClosedFloatRangeSerializer",
      "kotlinx/serialization/KSerializer" => true
  | "kotlinx/serialization/internal/FloatSerializer",
      "kotlinx/serialization/KSerializer" => true
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor",
      "kotlinx/serialization/descriptors/SerialDescriptor" => true
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate$$serializer",
      "kotlinx/serialization/internal/GeneratedSerializer" => true
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate$$serializer",
      "kotlinx/serialization/KSerializer" => true
  | "kotlinx/serialization/internal/ObjectSerializer",
      "kotlinx/serialization/KSerializer" => true
  | "kotlinx/serialization/SealedClassSerializer",
      "kotlinx/serialization/KSerializer" => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox$$serializer",
      "kotlinx/serialization/KSerializer" => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox$$serializer",
      "kotlinx/serialization/KSerializer" => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection$$serializer",
      "kotlinx/serialization/KSerializer" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def vscIdxFieldKey : Nat → String
  | 0 => "idx:0"
  | 1 => "idx:1"
  | 2 => "idx:2"
  | 3 => "idx:3"
  | n => "idx:" ++ toString n

private def vscSerFieldKey : Nat → String
  | 0 => "s:0"
  | 1 => "s:1"
  | 2 => "s:2"
  | n => "s:" ++ toString n

private def vscFloatFieldKey : Nat → String
  | 0 => "f:0"
  | 1 => "f:1"
  | 2 => "f:2"
  | n => "f:" ++ toString n

private def vscStepNewClass (st : VscState) (cls : String) :
    Option VscState ⊕ Option VscVal :=
  let (addr, h') := st.jvmHeap.alloc (.instance cls [])
  .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })

private def vscStepInvokeSpecial (st : VscState) (cls method desc : String) :
    Option VscState ⊕ Option VscVal :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate" =>
    match method, desc, st.stack with
    | "<init>", "(JFLkotlin/ranges/ClosedRange;)V",
        sr :: .f32 sc :: .i64 off :: .heapRef addr :: rest =>
      match vscHeapUpdateInst st.jvmHeap addr (fun c _ =>
          some (.instance c [("offset", .i64 off), ("scale", .f32 sc), ("scaleRange", sr)])) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "<init>", "(JFLkotlin/ranges/ClosedRange;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: sr :: .f32 sc :: .i64 off :: .heapRef addr :: rest =>
      match vscHeapUpdateInst st.jvmHeap addr (fun c _ =>
          some (.instance c [("offset", .i64 off), ("scale", .f32 sc), ("scaleRange", sr)])) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "<init>",
        "(ILandroidx/compose/ui/geometry/Offset;FLkotlin/ranges/ClosedRange;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V",
        _serMarker :: sr :: .f32 sc :: .ext (.boxedOffset off) :: seenVal :: .heapRef addr :: rest =>
      match seenVal.asI32? with
      | some seen =>
        if (seen &&& 7) == 7 then
          match vscHeapUpdateInst st.jvmHeap addr (fun c _ =>
              some (.instance c [("offset", .i64 off), ("scale", .f32 sc), ("scaleRange", sr)])) with
          | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | none => .inr none
        else .inr none
      | none => .inr none
    | "<init>",
        "(ILandroidx/compose/ui/geometry/Offset;FLkotlin/ranges/ClosedRange;Lkotlinx/serialization/internal/SerializationConstructorMarker;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _defMarker :: _serMarker :: sr :: .f32 sc :: .ext (.boxedOffset off) :: seenVal :: .heapRef addr :: rest =>
      match seenVal.asI32? with
      | some seen =>
        if (seen &&& 7) == 7 then
          match vscHeapUpdateInst st.jvmHeap addr (fun c _ =>
              some (.instance c [("offset", .i64 off), ("scale", .f32 sc), ("scaleRange", sr)])) with
          | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | none => .inr none
        else .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate$$serializer" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;Lkotlinx/serialization/internal/GeneratedSerializer;I)V",
        cntVal :: serVal :: .str serialName :: .heapRef addr :: rest =>
      match cntVal.asI32? with
      | some cnt =>
        match vscHeapUpdateInst st.jvmHeap addr (fun c _ =>
            some (.instance c
              [("serialName", .str serialName), ("generatedSerializer", serVal), ("elementsCount", .i32 cnt)])) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/GeneratedSerializer" =>
    match method, desc, st.stack with
    | "typeParametersSerializers", "()[Lkotlinx/serialization/KSerializer;", _self :: rest =>
      let (arrAddr, h') := st.jvmHeap.alloc (.objArray vscClsKSer #[])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef arrAddr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "kotlinx/serialization/UnknownFieldException" =>
    match method, desc, st.stack with
    | "<init>", "(I)V", idxVal :: .heapRef addr :: rest =>
      match idxVal.asI32? with
      | some idx =>
        match vscHeapUpdateInst st.jvmHeap addr (fun c _ =>
            some (.instance c [("index", .i32 idx)])) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/ObjectSerializer" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;Ljava/lang/Object;[Ljava/lang/annotation/Annotation;)V",
        annVal :: objInst :: .str serialName :: .heapRef addr :: rest =>
      match vscHeapUpdateInst st.jvmHeap addr (fun c _ =>
          some (.instance c
            [("serialName", .str serialName), ("objectInstance", objInst), ("classAnnotations", annVal)])) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/SealedClassSerializer" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ljava/lang/String;Lkotlin/reflect/KClass;[Lkotlin/reflect/KClass;[Lkotlinx/serialization/KSerializer;[Ljava/lang/annotation/Annotation;)V",
        annVal :: subSers :: subClss :: baseCls :: .str serialName :: .heapRef addr :: rest =>
      match vscHeapUpdateInst st.jvmHeap addr (fun c _ =>
          some (.instance c
            [("serialName", .str serialName), ("baseClass", baseCls),
             ("subclasses", subClss), ("subclassSerializers", subSers),
             ("classAnnotations", annVal)])) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

private def vscStepInvokeStatic (st : VscState) (cls method desc : String) :
    Option VscState ⊕ Option VscVal :=
  match cls with
  | "androidx/compose/runtime/SnapshotStateKt" =>
    match method, desc, st.stack with
    | "mutableStateOf$default",
        "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;",
        _obj :: _mask :: _policy :: initVal :: rest =>
      let (addr, h') := st.jvmHeap.alloc (.instance vscClsMutableState [("value", initVal)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "androidx/compose/ui/geometry/Offset" =>
    match method, desc, st.stack with
    | "box-impl", "(J)Landroidx/compose/ui/geometry/Offset;", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset v) :: rest })
    | "equals-impl0", "(JJ)Z", .i64 b :: .i64 a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if a == b then 1 else 0) :: rest })
    | "hashCode-impl", "(J)I", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.offsetHash v) :: rest })
    | "toString-impl", "(J)Ljava/lang/String;", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.offsetToString v) :: rest })
    | _, _, _ => .inr none
  | "java/lang/Float" =>
    match method, desc, st.stack with
    | "hashCode", "(F)I", .f32 f :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.floatHash f) :: rest })
    | "compare", "(FF)I", .f32 b :: .f32 a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.floatCmp a b) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate" =>
    match method, desc, st.stack with
    | "write$Self$ComposeLife_ui_cells",
        "(Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        _descVal :: .heapRef encAddr :: .heapRef selfAddr :: rest =>
      match vscGetField? st.jvmHeap selfAddr "offset",
            vscGetField? st.jvmHeap selfAddr "scale",
            vscGetField? st.jvmHeap selfAddr "scaleRange" with
      | some (.i64 off), some (.f32 sc), some sr =>
        match vscHeapUpdateInst st.jvmHeap encAddr (fun ec efs =>
            some (.instance ec
              (("s:2", sr) :: ("f:1", .f32 sc) :: ("s:0", .ext (.boxedOffset off)) :: efs))) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | _, _, _ => .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/PluginExceptionsKt" =>
    match method, desc, st.stack with
    | "throwMissingFieldException", "(IILkotlinx/serialization/descriptors/SerialDescriptor;)V",
        _ :: _ :: _ :: _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/jvm/internal/Reflection" =>
    match method, desc, st.stack with
    | "getOrCreateKotlinClass", "(Ljava/lang/Class;)Lkotlin/reflect/KClass;", .classRef c :: rest =>
      let (addr, h') := st.jvmHeap.alloc (.instance vscClsKClass [("className", .str c)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | _ => .inr none

private def vscStepInvokeVirtual (st : VscState) (cls method desc : String) :
    Option VscState ⊕ Option VscVal :=
  match cls with
  | "androidx/compose/ui/geometry/Offset" =>
    match method, desc, st.stack with
    | "unbox-impl", "()J", .ext (.boxedOffset v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _, _ => .inr none
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .ext (.scaleRange id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.scaleRangeHash id) :: rest })
    | _, _, _ => .inr none
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" =>
    match method, desc, st.stack with
    | "addElement", "(Ljava/lang/String;Z)V", optVal :: .str elemName :: .heapRef addr :: rest =>
      match optVal.asI32? with
      | some ob =>
        match vscHeapUpdateInst st.jvmHeap addr (fun c fs =>
            some (.instance c (("elem:" ++ elemName, .bool (ob != 0)) :: fs))) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate" =>
    match method, desc, st.stack with
    | "copy-9KIMszo",
        "(JFLkotlin/ranges/ClosedRange;)Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate;",
        sr :: .f32 sc :: .i64 off :: _self :: rest =>
      let (addr, h') := st.jvmHeap.alloc
        (.instance vscClsSurrogate [("offset", .i64 off), ("scale", .f32 sc), ("scaleRange", sr)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate$$serializer" =>
    match method, desc, st.stack with
    | "getDescriptor", "()Lkotlinx/serialization/descriptors/SerialDescriptor;", _self :: rest =>
      match st.jvmHeap.getStatic? vscClsSurrogateSer "descriptor" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "serialize",
        "(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate;)V",
        valArg :: .heapRef encAddr :: selfVal :: rest =>
      match vscHeapUpdateInst st.jvmHeap encAddr (fun c fs =>
          some (.instance c (("delegatedSelf", selfVal) :: ("delegatedVal", valArg) :: fs))) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "deserialize",
        "(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate;",
        .heapRef decAddr :: selfVal :: rest =>
      let (resAddr, h') := st.jvmHeap.alloc
        (.instance vscClsSurrogate [("delegatedSelf", selfVal), ("delegatedDec", .heapRef decAddr)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef resAddr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | _ => .inr none

private def vscStepInvokeInterface (st : VscState) (cls method desc : String) :
    Option VscState ⊕ Option VscVal :=
  match cls with
  | "androidx/compose/runtime/State" =>
    match method, desc, st.stack with
    | "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match vscGetField? st.jvmHeap addr "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "androidx/compose/runtime/MutableState" =>
    match method, desc, st.stack with
    | "setValue", "(Ljava/lang/Object;)V", newVal :: .heapRef addr :: rest =>
      match vscHeapUpdateInst st.jvmHeap addr (fun c fs =>
          some (.instance c (("value", newVal) :: fs.filter (fun (f, _) => f != "value")))) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/encoding/Encoder" =>
    match method, desc, st.stack with
    | "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeEncoder;",
        descVal :: .heapRef addr :: rest =>
      match vscHeapUpdateInst st.jvmHeap addr (fun c fs => some (.instance c (("begin", descVal) :: fs))) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/encoding/CompositeEncoder" =>
    match method, desc, st.stack with
    | "encodeSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/SerializationStrategy;Ljava/lang/Object;)V",
        v :: _ser :: idxVal :: _descVal :: .heapRef addr :: rest =>
      match idxVal.asI32? with
      | some idx =>
        match vscHeapUpdateInst st.jvmHeap addr (fun c fs =>
            some (.instance c ((vscSerFieldKey idx.toNat, v) :: fs))) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | "encodeFloatElement", "(Lkotlinx/serialization/descriptors/SerialDescriptor;IF)V",
        .f32 f :: idxVal :: _descVal :: .heapRef addr :: rest =>
      match idxVal.asI32? with
      | some idx =>
        match vscHeapUpdateInst st.jvmHeap addr (fun c fs =>
            some (.instance c ((vscFloatFieldKey idx.toNat, .f32 f) :: fs))) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | "endStructure", "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        descVal :: .heapRef addr :: rest =>
      match vscHeapUpdateInst st.jvmHeap addr (fun c fs => some (.instance c (("end", descVal) :: fs))) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/encoding/Decoder" =>
    match method, desc, st.stack with
    | "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeDecoder;",
        descVal :: .heapRef addr :: rest =>
      match vscHeapUpdateInst st.jvmHeap addr (fun c fs => some (.instance c (("begin", descVal) :: fs))) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlinx/serialization/encoding/CompositeDecoder" =>
    match method, desc, st.stack with
    | "decodeSequentially", "()Z", .heapRef addr :: rest =>
      match vscGetField? st.jvmHeap addr "decodeSeq" with
      | some (.bool b) => .inl (some { st with pc := st.pc + 1, stack := .bool b :: rest })
      | _ => .inr none
    | "decodeElementIndex", "(Lkotlinx/serialization/descriptors/SerialDescriptor;)I",
        _descVal :: .heapRef addr :: rest =>
      match st.jvmHeap with
      | ⟨⟨objs⟩, statics⟩ =>
        match objs[addr]? with
        | some (.instance _ fs) =>
          match fs.lookup "idxPos" with
          | some (.i32 pos) =>
            match fs.lookup (vscIdxFieldKey pos.toNat) with
            | some (.i32 nextIdx) =>
              match vscUpdateInstInList (fun c' fs' => some (.instance c' (("idxPos", .i32 (pos + 1)) :: fs'))) objs addr with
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
        match vscGetField? st.jvmHeap addr (vscSerFieldKey idx.toNat) with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | none => .inr none
    | "decodeFloatElement", "(Lkotlinx/serialization/descriptors/SerialDescriptor;I)F",
        idxVal :: _descVal :: .heapRef addr :: rest =>
      match idxVal.asI32? with
      | some idx =>
        match vscGetField? st.jvmHeap addr (vscFloatFieldKey idx.toNat) with
        | some (.f32 f) => .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
        | _ => .inr none
      | none => .inr none
    | "endStructure", "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        descVal :: .heapRef addr :: rest =>
      match vscHeapUpdateInst st.jvmHeap addr (fun c fs => some (.instance c (("end", descVal) :: fs))) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- Compositional JVM hooks for `HandleState`, `MutableCellWindowViewportStateImpl` companions/surrogate,
    and `SelectionState$Companion`. -/
def vscHooks : Jvm.JvmHooks VscExt VscHeap where
  beqExt := vscBeqExt
  formatConcatArgExt := vscFormatConcatArg
  checkCast := vscCheckCast
  isSubtypeOf := vscIsSubtypeOf
  resolveStatic st cls field _desc := st.jvmHeap.getStatic? cls field
  stepNewClass := vscStepNewClass
  stepInvokeSpecial := vscStepInvokeSpecial
  stepInvokeStatic := vscStepInvokeStatic
  stepInvokeVirtual := vscStepInvokeVirtual
  stepInvokeInterface := vscStepInvokeInterface

local instance : Jvm.HasDefaultIsZero vscHooks := ⟨rfl⟩

private def vscFoldCharsAppend : List Char → String → String
  | [], tail => tail
  | c :: cs, tail => String.singleton c ++ vscFoldCharsAppend cs tail

private theorem vscFoldCharsAppend_eq (cs : List Char) (tail : String) :
    vscFoldCharsAppend cs tail = String.ofList cs ++ tail := by
  induction cs with
  | nil => simp [vscFoldCharsAppend]
  | cons c cs ih =>
    simp only [vscFoldCharsAppend, ih]
    rw [← String.append_assoc]
    congr 1
    apply String.toList_inj.mp
    simp [String.toList_append]

private theorem vscStep_areEqual_scaleRange {pc : Nat} {sr0 sr1 : Nat} {rest : List VscVal}
    {locs : Nat → VscVal} {jh : Jvm.JvmHeap VscExt} {hp : VscHeap} :
    Jvm.stepInstr vscHooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨pc, .ext (.scaleRange sr1) :: .ext (.scaleRange sr0) :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .bool (sr0 == sr1) :: rest, locs, jh, hp⟩) :=
  Jvm.stepInstr_areEqual vscHooks (beq_self_eq_true sr0) (beq_self_eq_true sr1)

private theorem vscRunJvmResFast_ifeq_i32
    {f1 pc target : Nat} {prog rest : List JvmInstr} {a : UInt32} {stk : List VscVal}
    {locs : Nat → VscVal} {jh : Jvm.JvmHeap VscExt} {hp : VscHeap} {pc0 : Nat} :
    Jvm.runJvmResFast vscHooks (f1 + 1) prog pc (.ifeq target :: rest)
        ⟨pc0, .i32 a :: stk, locs, jh, hp⟩ =
      if a == 0 then
        Jvm.runJvmResFast vscHooks f1 prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast vscHooks f1 prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  cases h : (a == 0) <;> simp [Jvm.isBranchInstr, Jvm.dispatchBranch, vscHooks, h]

/-! ### Group 1: `HandleState` (4 programs) -/

theorem handleState_init_and_accessors_equiv (ds : Nat) (cnt newCnt : UInt32) (hp : VscHeap) :
    let jhEmpty : Jvm.JvmHeap VscExt := { objects := #[.instance vscClsHandleState []] }
    let jhInit : Jvm.JvmHeap VscExt :=
      { objects := #[
          .instance vscClsHandleState
            [("state", .ext (.draggableState ds)), ("reentrancyCount$delegate", .heapRef 1)],
          .instance vscClsMutableState [("value", .boxedInt cnt)]] }
    (∃ endSt,
      Jvm.runJvmRes vscHooks 25 HandleState_init_prog
        (initVscState [(0, .heapRef 0), (1, .ext (.draggableState ds))] hp jhEmpty) =
        some (.unit, endSt) ∧
      vscGetField? endSt.jvmHeap 0 "state" = some (.ext (.draggableState ds)) ∧
      vscGetField? endSt.jvmHeap 0 "reentrancyCount$delegate" = some (.heapRef 1) ∧
      vscGetField? endSt.jvmHeap 1 "value" = some (.boxedInt 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 HandleState_getState_prog
        (initVscState [(0, .heapRef 0)] hp jhInit) =
        some (.ext (.draggableState ds), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 25 HandleState_getReentrancyCount_prog
        (initVscState [(0, .heapRef 0)] hp jhInit) =
        some (.i32 cnt, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 25 HandleState_setReentrancyCount_prog
        (initVscState [(0, .heapRef 0), (1, .i32 newCnt)] hp jhInit) =
        some (.unit, endSt) ∧
      vscGetField? endSt.jvmHeap 1 "value" = some (.boxedInt newCnt)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · jvm_to_fast
    · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl, rfl⟩
  · jvm_to_fast
    dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
  · jvm_to_fast
    dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
  · jvm_to_fast
    · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
    · exact rfl

/-! ### Group 2: `MutableCellWindowViewportStateImpl$Companion` (3 programs) -/

theorem viewportStateImpl_companion_equiv (hp : VscHeap) :
    let jh : Jvm.JvmHeap VscExt :=
      { objects := #[.instance vscClsVpComp [], .instance vscClsVpSer []]
        statics := [(vscClsVpSer, "INSTANCE", .heapRef 1)] }
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 MutableCellWindowViewportStateImpl_Companion_init_prog
        (initVscState [(0, .heapRef 0)] hp jh) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 MutableCellWindowViewportStateImpl_Companion_serializer_prog
        (initVscState [(0, .heapRef 0)] hp jh) = some (.heapRef 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 MutableCellWindowViewportStateImpl_Companion_init_1_prog
        (initVscState [(0, .heapRef 0), (1, .null)] hp jh) = some (.unit, endSt)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
  · jvm_to_fast; dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
  · jvm_to_fast; dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl

/-! ### Group 3: `MutableCellWindowViewportStateImpl$Surrogate` (19 programs) -/

private def vscMkSurrogateHeap (off : UInt64) (sc : Float32) (sr : Nat)
    (extraObjs : Array (Jvm.HeapObj VscExt) := #[]) : Jvm.JvmHeap VscExt :=
  { objects := #[.instance vscClsSurrogate
      [("offset", .i64 off), ("scale", .f32 sc), ("scaleRange", .ext (.scaleRange sr))]] ++ extraObjs }

/-- Standalone model of `MutableCellWindowViewportStateImpl$Surrogate.toString()`. -/
def vscSurrogateToStr (hp : VscHeap) (off : UInt64) (sc : Float32) (sr : Nat) : String :=
  "Surrogate(offset=" ++ hp.offsetToString off ++
    ", scale=" ++ hp.floatToString sc ++
    ", scaleRange=" ++ hp.scaleRangeToString sr ++ ")"

/-- Standalone model of `MutableCellWindowViewportStateImpl$Surrogate.hashCode()`. -/
def vscSurrogateHash (hp : VscHeap) (off : UInt64) (sc : Float32) (sr : Nat) : UInt32 :=
  (hp.offsetHash off * 31 + Jvm.floatToIntBits sc) * 31 + hp.scaleRangeHash sr

theorem viewportSurrogate_inits_and_clinit_equiv
    (off : UInt64) (sc : Float32) (sr : Nat) (hp : VscHeap) :
    let jhEmpty : Jvm.JvmHeap VscExt :=
      { objects := #[.instance vscClsSurrogate [], .instance vscClsSurrogateSer [], .instance vscClsPluginDesc []]
        statics := [(vscClsSurrogateSer, "INSTANCE", .heapRef 1), (vscClsSurrogateSer, "descriptor", .heapRef 2)] }
    (∃ endSt,
      Jvm.runJvmRes vscHooks 25 MutableCellWindowViewportStateImpl_Surrogate_init_prog
        (initVscState [(0, .heapRef 0), (1, .i64 off), (3, .f32 sc), (4, .ext (.scaleRange sr))] hp jhEmpty) =
        some (.unit, endSt) ∧
      vscGetField? endSt.jvmHeap 0 "offset" = some (.i64 off) ∧
      vscGetField? endSt.jvmHeap 0 "scale" = some (.f32 sc) ∧
      vscGetField? endSt.jvmHeap 0 "scaleRange" = some (.ext (.scaleRange sr))) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 30 MutableCellWindowViewportStateImpl_Surrogate_init_1_prog
        (initVscState [(0, .heapRef 0), (1, .i32 7), (2, .ext (.boxedOffset off)),
          (3, .f32 sc), (4, .ext (.scaleRange sr)), (5, .null)] hp jhEmpty) =
        some (.unit, endSt) ∧
      vscGetField? endSt.jvmHeap 0 "offset" = some (.i64 off) ∧
      vscGetField? endSt.jvmHeap 0 "scale" = some (.f32 sc) ∧
      vscGetField? endSt.jvmHeap 0 "scaleRange" = some (.ext (.scaleRange sr))) ∧
    Jvm.runJvmRes vscHooks 30 MutableCellWindowViewportStateImpl_Surrogate_init_1_prog
      (initVscState [(0, .heapRef 0), (1, .i32 3), (2, .ext (.boxedOffset off)),
        (3, .f32 sc), (4, .null), (5, .null)] hp jhEmpty) = none ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 20 MutableCellWindowViewportStateImpl_Surrogate_init_2_prog
        (initVscState [(0, .heapRef 0), (1, .i64 off), (3, .f32 sc),
          (4, .ext (.scaleRange sr)), (5, .null)] hp jhEmpty) =
        some (.unit, endSt) ∧
      vscGetField? endSt.jvmHeap 0 "offset" = some (.i64 off) ∧
      vscGetField? endSt.jvmHeap 0 "scale" = some (.f32 sc) ∧
      vscGetField? endSt.jvmHeap 0 "scaleRange" = some (.ext (.scaleRange sr))) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 20 MutableCellWindowViewportStateImpl_Surrogate_init_3_prog
        (initVscState [(0, .heapRef 0), (1, .i32 7), (2, .ext (.boxedOffset off)),
          (3, .f32 sc), (4, .ext (.scaleRange sr)), (5, .null), (6, .null)] hp jhEmpty) =
        some (.unit, endSt) ∧
      vscGetField? endSt.jvmHeap 0 "offset" = some (.i64 off) ∧
      vscGetField? endSt.jvmHeap 0 "scale" = some (.f32 sc) ∧
      vscGetField? endSt.jvmHeap 0 "scaleRange" = some (.ext (.scaleRange sr))) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 15 MutableCellWindowViewportStateImpl_Surrogate_clinit_prog
        (initVscState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? vscClsSurrogate "Companion" = some (.heapRef 0)) := by
  dsimp only
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
  · jvm_to_fast
    · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
    · exact rfl

theorem viewportSurrogate_getters_components_annotations_equiv
    (off : UInt64) (sc : Float32) (sr : Nat) (hp : VscHeap) :
    let jh := vscMkSurrogateHeap off sc sr
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 MutableCellWindowViewportStateImpl_Surrogate_getOffset_prog
        (initVscState [(0, .heapRef 0)] hp jh) = some (.i64 off, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 5 MutableCellWindowViewportStateImpl_Surrogate_getOffset_F1C5BW0_annotations_prog
        (initVscState [] hp jh) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 MutableCellWindowViewportStateImpl_Surrogate_getScale_prog
        (initVscState [(0, .heapRef 0)] hp jh) = some (.f32 sc, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 MutableCellWindowViewportStateImpl_Surrogate_getScaleRange_prog
        (initVscState [(0, .heapRef 0)] hp jh) = some (.ext (.scaleRange sr), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 5 MutableCellWindowViewportStateImpl_Surrogate_getScaleRange_annotations_prog
        (initVscState [] hp jh) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 MutableCellWindowViewportStateImpl_Surrogate_component1_prog
        (initVscState [(0, .heapRef 0)] hp jh) = some (.i64 off, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 MutableCellWindowViewportStateImpl_Surrogate_component2_prog
        (initVscState [(0, .heapRef 0)] hp jh) = some (.f32 sc, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 MutableCellWindowViewportStateImpl_Surrogate_component3_prog
        (initVscState [(0, .heapRef 0)] hp jh) = some (.ext (.scaleRange sr), endSt)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    jvm_to_fast
    dsimp only [initVscState, Jvm.initJvmState, List.foldl]
    rfl
  )

theorem viewportSurrogate_copy_and_default_equiv
    (off0 off1 : UInt64) (sc0 sc1 : Float32) (sr0 sr1 : Nat)
    (keepOff keepSc keepSr : Bool) (hp : VscHeap) :
    let mask : UInt32 :=
      (if keepOff then 1 else 0) + (if keepSc then 2 else 0) + (if keepSr then 4 else 0)
    let jh := vscMkSurrogateHeap off0 sc0 sr0
    (∃ endSt,
      Jvm.runJvmRes vscHooks 25 MutableCellWindowViewportStateImpl_Surrogate_copy_prog
        (initVscState [(0, .heapRef 0), (1, .i64 off1), (3, .f32 sc1), (4, .ext (.scaleRange sr1))] hp jh) =
        some (.heapRef 1, endSt) ∧
      vscGetField? endSt.jvmHeap 1 "offset" = some (.i64 off1) ∧
      vscGetField? endSt.jvmHeap 1 "scale" = some (.f32 sc1) ∧
      vscGetField? endSt.jvmHeap 1 "scaleRange" = some (.ext (.scaleRange sr1))) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 45 MutableCellWindowViewportStateImpl_Surrogate_copy_9KIMszo_default_prog
        (initVscState [(0, .heapRef 0), (1, .i64 off1), (3, .f32 sc1),
          (4, .ext (.scaleRange sr1)), (5, .i32 mask), (6, .null)] hp jh) =
        some (.heapRef 1, endSt) ∧
      vscGetField? endSt.jvmHeap 1 "offset" = some (.i64 (if keepOff then off0 else off1)) ∧
      vscGetField? endSt.jvmHeap 1 "scale" = some (.f32 (if keepSc then sc0 else sc1)) ∧
      vscGetField? endSt.jvmHeap 1 "scaleRange" =
        some (.ext (.scaleRange (if keepSr then sr0 else sr1)))) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · jvm_to_fast
    · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl, rfl⟩
  · cases keepOff <;> cases keepSc <;> cases keepSr <;> (
      jvm_to_fast
      · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
      · exact ⟨rfl, rfl, rfl⟩
    )

theorem viewportSurrogate_toString_and_hashCode_equiv
    (off : UInt64) (sc : Float32) (sr : Nat) (hp : VscHeap) :
    let jh := vscMkSurrogateHeap off sc sr
    (∃ endSt,
      Jvm.runJvmRes vscHooks 20 MutableCellWindowViewportStateImpl_Surrogate_toString_prog
        (initVscState [(0, .heapRef 0)] hp jh) =
        some (.str (vscSurrogateToStr hp off sc sr), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 30 MutableCellWindowViewportStateImpl_Surrogate_hashCode_prog
        (initVscState [(0, .heapRef 0)] hp jh) =
        some (.i32 (vscSurrogateHash hp off sc sr), endSt)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · let jh := vscMkSurrogateHeap off sc sr
    let locs := (initVscState [(0, .heapRef 0)] hp jh).locals
    let stk : List VscVal := [.ext (.scaleRange sr), .f32 sc, .str (hp.offsetToString off)]
    have hcat :
        Jvm.stepInstr vscHooks
          (.invokedynamic "makeConcatWithConstants" "Surrogate(offset=\x01, scale=\x01, scaleRange=\x01)"
            "(Ljava/lang/String;FLkotlin/ranges/ClosedRange;)Ljava/lang/String;")
          ⟨7, stk, locs, jh, hp⟩ =
        .inl (some ⟨8, [.str (vscSurrogateToStr hp off sc sr)], locs, jh, hp⟩) := by
      have hraw :
          Jvm.evalMakeConcatWithConstants
            "Surrogate(offset=\x01, scale=\x01, scaleRange=\x01)"
            "(Ljava/lang/String;FLkotlin/ranges/ClosedRange;)Ljava/lang/String;"
            stk (vscHooks.formatConcatArgExt jh hp) =
          some (
            vscFoldCharsAppend "Surrogate(offset=".toList (hp.offsetToString off ++
            vscFoldCharsAppend ", scale=".toList (hp.floatToString sc ++
            vscFoldCharsAppend ", scaleRange=".toList (hp.scaleRangeToString sr ++
            vscFoldCharsAppend ")".toList ""))), []) := rfl
      have hev :
          Jvm.evalMakeConcatWithConstants
            "Surrogate(offset=\x01, scale=\x01, scaleRange=\x01)"
            "(Ljava/lang/String;FLkotlin/ranges/ClosedRange;)Ljava/lang/String;"
            stk (vscHooks.formatConcatArgExt jh hp) = some (vscSurrogateToStr hp off sc sr, []) := by
        rw [hraw]
        simp only [vscFoldCharsAppend_eq, String.ofList_toList, String.append_empty,
          String.append_assoc, vscSurrogateToStr]
      unfold Jvm.stepInstr
      simp only [beq_self_eq_true, ↓reduceIte, hev]
    jvm_to_fast
    dsimp only [initVscState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 7; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr vscHooks rfl (fun h => by cases h.1) hcat rfl]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [initVscState, Jvm.initJvmState, List.foldl, vscSurrogateHash]
    rfl

theorem viewportSurrogate_equals_equiv
    (off0 off1 : UInt64) (sc0 sc1 : Float32) (sr0 sr1 : Nat) (hp : VscHeap) :
    let jh : Jvm.JvmHeap VscExt :=
      { objects := #[
          .instance vscClsSurrogate [("offset", .i64 off0), ("scale", .f32 sc0), ("scaleRange", .ext (.scaleRange sr0))],
          .instance vscClsSurrogate [("offset", .i64 off1), ("scale", .f32 sc1), ("scaleRange", .ext (.scaleRange sr1))],
          .instance "java/lang/Object" []] }
    (∃ endSt,
      Jvm.runJvmRes vscHooks 15 MutableCellWindowViewportStateImpl_Surrogate_equals_prog
        (initVscState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) = some (.i32 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 15 MutableCellWindowViewportStateImpl_Surrogate_equals_prog
        (initVscState [(0, .heapRef 0), (1, .null)] hp jh) = some (.i32 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 15 MutableCellWindowViewportStateImpl_Surrogate_equals_prog
        (initVscState [(0, .heapRef 0), (1, .heapRef 2)] hp jh) = some (.i32 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 50 MutableCellWindowViewportStateImpl_Surrogate_equals_prog
        (initVscState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
        some (.i32 (if (off0 == off1) && (Jvm.floatCompare sc0 sc1 == 0) && (sr0 == sr1) then 1 else 0), endSt)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
  · jvm_to_fast; dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
  · jvm_to_fast; dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
  · cases hoff : (off0 == off1)
    · jvm_to_fast
      dsimp only [initVscState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      simp only [hoff]
      jvm_auto_step
    · cases hcmp : (Jvm.floatCompare sc0 sc1 == 0)
      · jvm_to_fast
        dsimp only [initVscState, Jvm.initJvmState, List.foldl]
        jvm_auto_step
        simp only [hoff]
        jvm_auto_step
        rw [vscRunJvmResFast_ifeq_i32]
        simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
        jvm_auto_step
      · cases hsr : (sr0 == sr1) <;> (
          jvm_to_fast
          dsimp only [initVscState, Jvm.initJvmState, List.foldl]
          jvm_auto_step
          simp only [hoff]
          jvm_auto_step
          rw [vscRunJvmResFast_ifeq_i32]
          simp only [hcmp, ↓reduceIte]
          jvm_auto_step
          rw [Jvm.runJvmResFast_step_of_stepInstr vscHooks rfl (fun h => by cases h.1) vscStep_areEqual_scaleRange rfl]
          simp only [hsr]
          jvm_auto_step
        )

/-! ### Group 4 & 5: `MutableCellWindowViewportStateImpl$Surrogate$$serializer` (9) & `$Companion` (3) -/

theorem viewportSurrogate_companion_and_serializer_meta_equiv (hp : VscHeap) :
    let jh : Jvm.JvmHeap VscExt :=
      { objects := #[
          .instance vscClsSurrogateComp [],
          .instance vscClsSurrogateSer [],
          .instance vscClsPluginDesc [],
          .instance vscClsOffsetSer [],
          .instance vscClsFloatSer [],
          .instance vscClsClosedFloatRangeSer []]
        statics := [
          (vscClsSurrogateSer, "INSTANCE", .heapRef 1),
          (vscClsSurrogateSer, "descriptor", .heapRef 2),
          (vscClsOffsetSer, "INSTANCE", .heapRef 3),
          (vscClsFloatSer, "INSTANCE", .heapRef 4),
          (vscClsClosedFloatRangeSer, "INSTANCE", .heapRef 5)] }
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 MutableCellWindowViewportStateImpl_Surrogate_Companion_init_prog
        (initVscState [(0, .heapRef 0)] hp jh) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 MutableCellWindowViewportStateImpl_Surrogate_Companion_init_1_prog
        (initVscState [(0, .heapRef 0), (1, .null)] hp jh) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 MutableCellWindowViewportStateImpl_Surrogate_Companion_serializer_prog
        (initVscState [(0, .heapRef 0)] hp jh) = some (.heapRef 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 MutableCellWindowViewportStateImpl_Surrogate__serializer_init_prog
        (initVscState [(0, .heapRef 1)] hp jh) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 MutableCellWindowViewportStateImpl_Surrogate__serializer_getDescriptor_prog
        (initVscState [(0, .heapRef 1)] hp jh) = some (.heapRef 2, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 30 MutableCellWindowViewportStateImpl_Surrogate__serializer_childSerializers_prog
        (initVscState [(0, .heapRef 1)] hp jh) = some (.heapRef 6, endSt) ∧
      endSt.jvmHeap.get? 6 = some (.objArray vscClsKSer #[.heapRef 3, .heapRef 4, .heapRef 5])) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 MutableCellWindowViewportStateImpl_Surrogate__serializer_typeParametersSerializers_prog
        (initVscState [(0, .heapRef 1)] hp jh) = some (.heapRef 6, endSt) ∧
      endSt.jvmHeap.get? 6 = some (.objArray vscClsKSer #[])) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
  · jvm_to_fast; dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
  · jvm_to_fast; dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
  · jvm_to_fast; dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
  · jvm_to_fast; dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
  · jvm_to_fast
    · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
    · exact rfl
  · jvm_to_fast
    · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
    · exact rfl

theorem viewportSurrogate_serializer_clinit_equiv (hp : VscHeap) :
    ∃ endSt,
      Jvm.runJvmRes vscHooks 40 MutableCellWindowViewportStateImpl_Surrogate__serializer_clinit_prog
        (initVscState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? vscClsSurrogateSer "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? vscClsSurrogateSer "descriptor" = some (.heapRef 1) ∧
      vscGetField? endSt.jvmHeap 1 "serialName" = some (.str "MutableCellWindowViewportStateImpl") ∧
      vscGetField? endSt.jvmHeap 1 "elem:offset" = some (.bool false) ∧
      vscGetField? endSt.jvmHeap 1 "elem:scale" = some (.bool false) ∧
      vscGetField? endSt.jvmHeap 1 "elem:scaleRange" = some (.bool false) := by
  jvm_to_fast
  · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def vscMkSurrogateSerHeap (off : UInt64) (sc : Float32) (sr : Nat) : Jvm.JvmHeap VscExt :=
  { objects := #[
      .instance vscClsSurrogateSer [],
      .instance "kotlinx/serialization/encoding/Encoder" [],
      .instance vscClsSurrogate [("offset", .i64 off), ("scale", .f32 sc), ("scaleRange", .ext (.scaleRange sr))],
      .instance vscClsPluginDesc [],
      .instance vscClsOffsetSer [],
      .instance vscClsClosedFloatRangeSer []]
    statics := [
      (vscClsOffsetSer, "INSTANCE", .heapRef 4),
      (vscClsClosedFloatRangeSer, "INSTANCE", .heapRef 5),
      (vscClsSurrogateSer, "descriptor", .heapRef 3)] }

theorem viewportSurrogate_writeSelf_and_serialize_equiv
    (off : UInt64) (sc : Float32) (sr : Nat) (hp : VscHeap) :
    let jh := vscMkSurrogateSerHeap off sc sr
    (∃ endSt,
      Jvm.runJvmRes vscHooks 40 MutableCellWindowViewportStateImpl_Surrogate_write_Self_ComposeLife_ui_cells_prog
        (initVscState [(0, .heapRef 2), (1, .heapRef 1), (2, .heapRef 3)] hp jh) =
        some (.unit, endSt) ∧
      vscGetField? endSt.jvmHeap 1 "s:0" = some (.ext (.boxedOffset off)) ∧
      vscGetField? endSt.jvmHeap 1 "f:1" = some (.f32 sc) ∧
      vscGetField? endSt.jvmHeap 1 "s:2" = some (.ext (.scaleRange sr))) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 35 MutableCellWindowViewportStateImpl_Surrogate__serializer_serialize_prog
        (initVscState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] hp jh) =
        some (.unit, endSt) ∧
      vscGetField? endSt.jvmHeap 1 "begin" = some (.heapRef 3) ∧
      vscGetField? endSt.jvmHeap 1 "s:0" = some (.ext (.boxedOffset off)) ∧
      vscGetField? endSt.jvmHeap 1 "f:1" = some (.f32 sc) ∧
      vscGetField? endSt.jvmHeap 1 "s:2" = some (.ext (.scaleRange sr)) ∧
      vscGetField? endSt.jvmHeap 1 "end" = some (.heapRef 3)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 15 MutableCellWindowViewportStateImpl_Surrogate__serializer_serialize_1_prog
        (initVscState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] hp jh) =
        some (.unit, endSt) ∧
      vscGetField? endSt.jvmHeap 1 "delegatedSelf" = some (.heapRef 0) ∧
      vscGetField? endSt.jvmHeap 1 "delegatedVal" = some (.heapRef 2)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · jvm_to_fast
    · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl⟩

private def vscMkSurrogateDecHeap (off : UInt64) (sc : Float32) (sr : Nat)
    (seq : Bool) (i0 i1 i2 i3 : UInt32) : Jvm.JvmHeap VscExt :=
  { objects := #[
      .instance vscClsSurrogateSer [],
      .instance "kotlinx/serialization/encoding/Decoder"
        [("decodeSeq", .bool seq),
         ("s:0", .ext (.boxedOffset off)), ("f:1", .f32 sc), ("s:2", .ext (.scaleRange sr)),
         ("idxPos", .i32 0), ("idx:0", .i32 i0), ("idx:1", .i32 i1),
         ("idx:2", .i32 i2), ("idx:3", .i32 i3)],
      .instance vscClsPluginDesc [],
      .instance vscClsOffsetSer [],
      .instance vscClsClosedFloatRangeSer []]
    statics := [
      (vscClsOffsetSer, "INSTANCE", .heapRef 3),
      (vscClsClosedFloatRangeSer, "INSTANCE", .heapRef 4),
      (vscClsSurrogateSer, "descriptor", .heapRef 2)] }

theorem viewportSurrogate_serializer_deserialize_equiv
    (off : UInt64) (sc : Float32) (sr : Nat) (hp : VscHeap) :
    let jhSeq := vscMkSurrogateDecHeap off sc sr true 0 0 0 0
    let jhLoop := vscMkSurrogateDecHeap off sc sr false 0 1 2 0xFFFFFFFF
    let jhUnknown := vscMkSurrogateDecHeap off sc sr false 3 0 0 0
    (∃ endSt,
      Jvm.runJvmRes vscHooks 90 MutableCellWindowViewportStateImpl_Surrogate__serializer_deserialize_prog
        (initVscState [(0, .heapRef 0), (1, .heapRef 1)] hp jhSeq) =
        some (.heapRef 5, endSt) ∧
      vscGetField? endSt.jvmHeap 5 "offset" = some (.i64 off) ∧
      vscGetField? endSt.jvmHeap 5 "scale" = some (.f32 sc) ∧
      vscGetField? endSt.jvmHeap 5 "scaleRange" = some (.ext (.scaleRange sr)) ∧
      vscGetField? endSt.jvmHeap 1 "end" = some (.heapRef 2)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 140 MutableCellWindowViewportStateImpl_Surrogate__serializer_deserialize_prog
        (initVscState [(0, .heapRef 0), (1, .heapRef 1)] hp jhLoop) =
        some (.heapRef 5, endSt) ∧
      vscGetField? endSt.jvmHeap 5 "offset" = some (.i64 off) ∧
      vscGetField? endSt.jvmHeap 5 "scale" = some (.f32 sc) ∧
      vscGetField? endSt.jvmHeap 5 "scaleRange" = some (.ext (.scaleRange sr)) ∧
      vscGetField? endSt.jvmHeap 1 "end" = some (.heapRef 2)) ∧
    Jvm.runJvmRes vscHooks 70 MutableCellWindowViewportStateImpl_Surrogate__serializer_deserialize_prog
      (initVscState [(0, .heapRef 0), (1, .heapRef 1)] hp jhUnknown) = none ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 15 MutableCellWindowViewportStateImpl_Surrogate__serializer_deserialize_1_prog
        (initVscState [(0, .heapRef 0), (1, .heapRef 1)] hp jhSeq) =
        some (.heapRef 5, endSt) ∧
      vscGetField? endSt.jvmHeap 5 "delegatedSelf" = some (.heapRef 0) ∧
      vscGetField? endSt.jvmHeap 5 "delegatedDec" = some (.heapRef 1)) := by
  dsimp only
  refine ⟨?_, ?_, rfl, ?_⟩
  · jvm_to_fast
    · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initVscState, Jvm.initJvmState, List.foldl]; rfl
    · exact ⟨rfl, rfl⟩

/-! ### Group 6: `SelectionState$Companion` (3 programs) -/

theorem selectionState_companion_equiv (hp : VscHeap) :
    let jh : Jvm.JvmHeap VscExt :=
      { objects := #[
          .instance vscClsSelStateComp [],
          .instance vscClsNoSel [],
          .instance vscClsFixedBoxSer [],
          .instance vscClsTransientBoxSer [],
          .instance vscClsSelectionSer []]
        statics := [
          (vscClsNoSel, "INSTANCE", .heapRef 1),
          (vscClsFixedBoxSer, "INSTANCE", .heapRef 2),
          (vscClsTransientBoxSer, "INSTANCE", .heapRef 3),
          (vscClsSelectionSer, "INSTANCE", .heapRef 4)] }
    (∃ endSt,
      Jvm.runJvmRes vscHooks 10 SelectionState_Companion_init_prog
        (initVscState [(0, .heapRef 0)] hp jh) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 90 SelectionState_Companion_serializer_prog
        (initVscState [(0, .heapRef 0)] hp jh) = some (.heapRef 5, endSt) ∧
      vscGetField? endSt.jvmHeap 5 "serialName" =
        some (.str "com.alexvanyo.composelife.ui.cells.SelectionState") ∧
      vscGetField? endSt.jvmHeap 6 "className" = some (.str vscClsSelState) ∧
      endSt.jvmHeap.get? 7 =
        some (.objArray vscClsKClass #[.heapRef 8, .heapRef 9, .heapRef 10, .heapRef 11]) ∧
      vscGetField? endSt.jvmHeap 8 "className" = some (.str vscClsNoSel) ∧
      vscGetField? endSt.jvmHeap 9 "className" = some (.str vscClsFixedBox) ∧
      vscGetField? endSt.jvmHeap 10 "className" = some (.str vscClsTransientBox) ∧
      vscGetField? endSt.jvmHeap 11 "className" = some (.str vscClsSelection) ∧
      endSt.jvmHeap.get? 12 =
        some (.objArray vscClsKSer #[.heapRef 13, .heapRef 2, .heapRef 3, .heapRef 4]) ∧
      vscGetField? endSt.jvmHeap 13 "serialName" =
        some (.str "com.alexvanyo.composelife.ui.cells.SelectionState.NoSelection") ∧
      vscGetField? endSt.jvmHeap 13 "objectInstance" = some (.heapRef 1) ∧
      endSt.jvmHeap.get? 15 = some (.objArray vscClsAnnotation #[])) ∧
    (∃ endSt,
      Jvm.runJvmRes vscHooks 15 SelectionState_Companion_clinit_prog
        (initVscState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? vscClsSelStateComp "$$INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove

end UiCells.KotlinJvmVerification

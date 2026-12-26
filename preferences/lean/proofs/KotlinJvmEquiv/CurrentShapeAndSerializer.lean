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
import models.PreferencesModel

namespace Preferences.KotlinJvmVerification

open Preferences.JvmVerification
open Preferences.KotlinJvmBytecode
open Preferences.Model

set_option maxRecDepth 8000

/-! ### Class Name Constants and Float Helpers -/

private abbrev clsCurrentShape : String :=
  "com/alexvanyo/composelife/preferences/CurrentShape"
private abbrev clsCurrentShapeCompanion : String :=
  "com/alexvanyo/composelife/preferences/CurrentShape$Companion"
private abbrev clsRoundRect : String :=
  "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle"
private abbrev clsRoundRectCompanion : String :=
  "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle$Companion"
private abbrev clsRoundRectSerializer : String :=
  "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle$$serializer"
private abbrev clsCurrentShapeType : String :=
  "com/alexvanyo/composelife/preferences/CurrentShapeType"
private abbrev clsCurrentShapeTypeCompanion : String :=
  "com/alexvanyo/composelife/preferences/CurrentShapeType$Companion"
private abbrev clsShapeTypeRoundRect : String :=
  "com/alexvanyo/composelife/preferences/CurrentShapeType$RoundRectangle"
private abbrev clsPluginDesc : String :=
  "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
private abbrev clsObjectSerializer : String :=
  "kotlinx/serialization/internal/ObjectSerializer"
private abbrev clsUnknownFieldException : String :=
  "kotlinx/serialization/UnknownFieldException"

/-- `java.lang.Float.hashCode(f)` (`Float.floatToIntBits(f)`). -/
abbrev shapeFloatHashCode (f : Float32) : UInt32 :=
  Jvm.floatToIntBits f

/-- `java.lang.Float.compare(a, b)` semantics (canonicalizes NaN and distinguishes `-0.0f` from `+0.0f`). -/
abbrev shapeFloatCompare (a b : Float32) : UInt32 :=
  Jvm.floatCompare a b

private theorem float32_eq_of_toBits_eq {a b : Float32} (h : a.toBits = b.toBits) : a = b := by
  cases a with
  | ofModel m1 =>
    cases b with
    | ofModel m2 =>
      cases m1
      cases m2
      simp only [Float32.toBits] at h
      subst h
      rfl

private theorem float32_toBits_ne_of_isNaN_ne {a b : Float32}
    (h : a.isNaN ≠ b.isNaN) : a.toBits ≠ b.toBits :=
  fun hbits => h (congrArg Float32.isNaN (float32_eq_of_toBits_eq hbits))

private theorem float32_lt_iff_compare {a b : Float32} (h : a < b) :
    a.toModel.unpack.compare b.toModel.unpack = some .lt := by
  have h1 : a.toModel.lt b.toModel = true := of_decide_eq_true h
  exact beq_iff_eq.mp h1

private theorem float32_not_lt_self (a : Float32) : ¬ (a < a) := by
  intro h
  have hlt := float32_lt_iff_compare h
  cases hu : a.toModel.unpack with
  | notANumber => simp [hu, Float.Model.UnpackedFloat.compare] at hlt
  | infinity s => cases s <;> simp [hu, Float.Model.UnpackedFloat.compare] at hlt
  | zero s => cases s <;> simp [hu, Float.Model.UnpackedFloat.compare] at hlt
  | finite s m e _ =>
    cases s <;> simp [hu, Float.Model.UnpackedFloat.compare, compare, compareOfLessAndEq] at hlt

private theorem float32_not_lt_of_isNaN_left {a b : Float32} (ha : a.isNaN = true) : ¬ (a < b) := by
  intro h
  have hlt := float32_lt_iff_compare h
  have hu : a.toModel.unpack = .notANumber := by
    change (match a.toModel.unpack with | .notANumber => true | _ => false) = true at ha
    cases h1 : a.toModel.unpack with
    | notANumber => rfl
    | infinity _ => rw [h1] at ha; cases ha
    | zero _ => rw [h1] at ha; cases ha
    | finite _ _ _ _ => rw [h1] at ha; cases ha
  simp [hu, Float.Model.UnpackedFloat.compare] at hlt

private theorem float32_not_lt_of_isNaN_right {a b : Float32} (hb : b.isNaN = true) : ¬ (a < b) := by
  intro h
  have hlt := float32_lt_iff_compare h
  have hu : b.toModel.unpack = .notANumber := by
    change (match b.toModel.unpack with | .notANumber => true | _ => false) = true at hb
    cases h1 : b.toModel.unpack with
    | notANumber => rfl
    | infinity _ => rw [h1] at hb; cases hb
    | zero _ => rw [h1] at hb; cases hb
    | finite _ _ _ _ => rw [h1] at hb; cases hb
  rw [hu] at hlt
  cases h2 : a.toModel.unpack <;> simp [h2, Float.Model.UnpackedFloat.compare] at hlt

private theorem shapeFloatCompare_eq_zero_iff (a b : Float32) :
    (shapeFloatCompare a b == 0) = float32JavaEq a b := by
  unfold shapeFloatCompare Jvm.floatCompare Jvm.floatToIntBits float32JavaEq
  by_cases ha : a.isNaN <;> by_cases hb : b.isNaN
  · have h1 := float32_not_lt_of_isNaN_left (b := b) ha
    have h2 := float32_not_lt_of_isNaN_right (a := b) ha
    simp [ha, hb, h1, h2]
  · have h1 := float32_not_lt_of_isNaN_left (b := b) ha
    have h2 := float32_not_lt_of_isNaN_right (a := b) ha
    have hnanBits : (0x7FC00000 : UInt32) ≠ b.toBits := by
      intro heq
      have hbNaN : b.isNaN = true := by
        have hEqF : Float32.ofBits 0x7FC00000 = b := float32_eq_of_toBits_eq heq
        rw [← hEqF]; decide
      exact hb hbNaN
    have hne : a.toBits ≠ b.toBits :=
      float32_toBits_ne_of_isNaN_ne (by rw [ha, Bool.eq_false_iff.mpr hb]; decide)
    simp only [ha, hb, h1, h2, ↓reduceIte, Bool.false_eq_true, Bool.and_false, Bool.false_or,
      beq_false_of_ne hnanBits, beq_false_of_ne hne]
    split <;> decide
  · have h1 := float32_not_lt_of_isNaN_right (a := a) hb
    have h2 := float32_not_lt_of_isNaN_left (b := a) hb
    have hnanBits : a.toBits ≠ (0x7FC00000 : UInt32) := by
      intro heq
      have haNaN : a.isNaN = true := by
        have hEqF : a = Float32.ofBits 0x7FC00000 := float32_eq_of_toBits_eq heq
        rw [hEqF]; decide
      exact ha haNaN
    have hne : a.toBits ≠ b.toBits :=
      float32_toBits_ne_of_isNaN_ne (by rw [Bool.eq_false_iff.mpr ha, hb]; decide)
    simp only [ha, hb, h1, h2, ↓reduceIte, Bool.false_eq_true, Bool.false_and, Bool.false_or,
      beq_false_of_ne hnanBits, beq_false_of_ne hne]
    split <;> decide
  · by_cases hbits : a.toBits == b.toBits
    · have hab : a = b := float32_eq_of_toBits_eq (beq_iff_eq.mp hbits)
      subst hab
      simp [ha, float32_not_lt_self]
    · simp only [ha, hb, hbits, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]
      split
      · decide
      · split
        · decide
        · split <;> decide

/-! ### Local Subtype Relation and Hooks for `CurrentShape` / `CurrentShapeType` & Serializers -/

private def shapeIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle",
      "com/alexvanyo/composelife/preferences/CurrentShape" => true
  | "com/alexvanyo/composelife/preferences/CurrentShapeType$RoundRectangle",
      "com/alexvanyo/composelife/preferences/CurrentShapeType" => true
  | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle$$serializer",
      "kotlinx/serialization/internal/GeneratedSerializer" => true
  | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle$$serializer",
      "kotlinx/serialization/KSerializer" => true
  | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle$$serializer",
      "kotlinx/serialization/SerializationStrategy" => true
  | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle$$serializer",
      "kotlinx/serialization/DeserializationStrategy" => true
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor",
      "kotlinx/serialization/descriptors/SerialDescriptor" => true
  | "kotlinx/serialization/internal/FloatSerializer",
      "kotlinx/serialization/KSerializer" => true
  | "kotlinx/serialization/internal/FloatSerializer",
      "kotlinx/serialization/SerializationStrategy" => true
  | "kotlinx/serialization/internal/FloatSerializer",
      "kotlinx/serialization/DeserializationStrategy" => true
  | "kotlinx/serialization/internal/ObjectSerializer",
      "kotlinx/serialization/KSerializer" => true
  | "kotlinx/serialization/internal/ObjectSerializer",
      "kotlinx/serialization/SerializationStrategy" => true
  | "kotlinx/serialization/internal/ObjectSerializer",
      "kotlinx/serialization/DeserializationStrategy" => true
  | "kotlinx/serialization/KSerializer",
      "kotlinx/serialization/SerializationStrategy" => true
  | "kotlinx/serialization/KSerializer",
      "kotlinx/serialization/DeserializationStrategy" => true
  | _, _ => prefIsSubtypeOf subCls supCls

private def shapeHooks (fmtFloat : Float32 → String := fun _ => "") : Jvm.JvmHooks PrefExt Unit :=
  { prefBaseHooks with
    isSubtypeOf := shapeIsSubtypeOf
    formatConcatArgExt := fun _ _ v =>
      match v with
      | .f32 f => some (fmtFloat f)
      | _ => none
    stepInvokeSpecial := fun st cls method desc =>
      let isHeapInst (addr : Nat) (expected : String) : Bool :=
        match st.jvmHeap.get? addr with
        | some (.instance c _) => c == expected
        | _ => false
      match cls with
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle$Companion" =>
        match method, desc, st.stack with
        | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", .null :: .heapRef addr :: rest =>
          if isHeapInst addr clsRoundRectCompanion then
            .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | "<init>", "()V", .heapRef addr :: rest =>
          if isHeapInst addr clsRoundRectCompanion then
            .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle$$serializer" =>
        match method, desc, st.stack with
        | "<init>", "()V", .heapRef addr :: rest =>
          if isHeapInst addr clsRoundRectSerializer then
            .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/preferences/CurrentShapeType$RoundRectangle" =>
        match method, desc, st.stack with
        | "<init>", "()V", .heapRef addr :: rest =>
          if isHeapInst addr clsShapeTypeRoundRect then
            .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" =>
        match method, desc, st.stack with
        | "<init>",
            "(IFFLcom/alexvanyo/composelife/preferences/CurrentShapeType;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V",
            .null :: typeVal :: cfVal :: sfVal :: seenVal :: .heapRef addr :: rest =>
          if isHeapInst addr clsRoundRect then
            match seenVal.asI32?, sfVal.asF32?, cfVal.asF32? with
            | some seen, some sf, some cf =>
              if (3 &&& seen) == 3 then
                let tVal := if (seen &&& 4) == 0 then .ext (.shapeType .roundRectangle) else typeVal
                let h' := st.jvmHeap.set addr
                  (.instance clsRoundRect
                    [("type", tVal), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)])
                .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
              else .inr none
            | _, _, _ => .inr none
          else .inr none
        | _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
      | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/String;Lkotlinx/serialization/internal/GeneratedSerializer;I)V",
            cntVal :: serVal :: .str serialName :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr, cntVal.asI32? with
          | some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" _), some c =>
            let h' := st.jvmHeap.set addr
              (.instance clsPluginDesc
                [("serialName", .str serialName), ("generatedSerializer", serVal), ("elementsCount", .i32 c)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _, _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
      | "kotlinx/serialization/internal/GeneratedSerializer" =>
        match method, desc, st.stack with
        | "typeParametersSerializers", "()[Lkotlinx/serialization/KSerializer;", _self :: rest =>
          let (arrAddr, h') := st.jvmHeap.alloc (.objArray "kotlinx/serialization/KSerializer" #[])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef arrAddr :: rest, jvmHeap := h' })
        | _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
      | "kotlinx/serialization/UnknownFieldException" =>
        match method, desc, st.stack with
        | "<init>", "(I)V", idxVal :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr, idxVal.asI32? with
          | some (.instance "kotlinx/serialization/UnknownFieldException" _), some idx =>
            let h' := st.jvmHeap.set addr
              (.instance clsUnknownFieldException [("index", .i32 idx)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _, _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
      | "kotlinx/serialization/internal/ObjectSerializer" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/String;Ljava/lang/Object;[Ljava/lang/annotation/Annotation;)V",
            annVal :: objInst :: .str serialName :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance "kotlinx/serialization/internal/ObjectSerializer" _) =>
            let h' := st.jvmHeap.set addr
              (.instance clsObjectSerializer
                [("serialName", .str serialName), ("objectInstance", objInst), ("classAnnotations", annVal)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
      | _ => prefBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "java/lang/Float" =>
        match method, desc, st.stack with
        | "hashCode", "(F)I", v :: rest =>
          match v.asF32? with
          | some f => .inl (some { st with pc := st.pc + 1, stack := .i32 (shapeFloatHashCode f) :: rest })
          | none => .inr none
        | "compare", "(FF)I", b :: a :: rest =>
          match a.asF32?, b.asF32? with
          | some fa, some fb =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (shapeFloatCompare fa fb) :: rest })
          | _, _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeStatic st cls method desc
      | "kotlin/LazyKt" =>
        match method, desc, st.stack with
        | "lazy", "(Lkotlin/LazyThreadSafetyMode;Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
            fnVal :: modeVal :: rest =>
          let (addr, h') := st.jvmHeap.alloc
            (.instance "kotlin/Lazy" [("mode", modeVal), ("initializer", fnVal)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        | _, _, _ => prefBaseHooks.stepInvokeStatic st cls method desc
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" =>
        match method, desc, st.stack with
        | "access$get$childSerializers$cp", "()[Lkotlin/Lazy;", rest =>
          match st.jvmHeap.getStatic? clsRoundRect "$childSerializers" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeStatic st cls method desc
      | _ => prefBaseHooks.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" =>
        match method, desc, st.stack with
        | "getType", "()Lcom/alexvanyo/composelife/preferences/CurrentShapeType;", .heapRef addr :: rest =>
          match getField? st.jvmHeap addr "type" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle$$serializer" =>
        match method, desc, st.stack with
        | "getDescriptor", "()Lkotlinx/serialization/descriptors/SerialDescriptor;", _self :: rest =>
          match st.jvmHeap.getStatic? clsRoundRectSerializer "descriptor" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/preferences/CurrentShapeType$Companion" =>
        match method, desc, st.stack with
        | "serializer", "()Lkotlinx/serialization/KSerializer;", .heapRef addr :: rest =>
          match getField? st.jvmHeap addr "serializer" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeVirtual st cls method desc
      | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" =>
        match method, desc, st.stack with
        | "addElement", "(Ljava/lang/String;Z)V", optVal :: .str elemName :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr, optVal.asI32? with
          | some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" fs), some ob =>
            let h' := st.jvmHeap.set addr
              (.instance clsPluginDesc (("elem:" ++ elemName, .bool (ob != 0)) :: fs))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _, _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeVirtual st cls method desc
      | _ => prefBaseHooks.stepInvokeVirtual st cls method desc
    stepInvokeInterface := fun st cls method desc =>
      match cls with
      | "kotlin/Lazy" =>
        match method, desc, st.stack with
        | "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
          match getField? st.jvmHeap addr "value" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeInterface st cls method desc
      | "kotlinx/serialization/encoding/Encoder" =>
        match method, desc, st.stack with
        | "beginStructure",
            "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeEncoder;",
            descVal :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance c fs) =>
            let h' := st.jvmHeap.set addr (.instance c (("begin", descVal) :: fs))
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
          | _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeInterface st cls method desc
      | "kotlinx/serialization/encoding/CompositeEncoder" =>
        match method, desc, st.stack with
        | "encodeFloatElement", "(Lkotlinx/serialization/descriptors/SerialDescriptor;IF)V",
            fVal :: idxVal :: _descVal :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr, idxVal.asI32?, fVal.asF32? with
          | some (.instance c fs), some idx, some f =>
            let h' := st.jvmHeap.set addr
              (.instance c (("f:" ++ toString idx.toNat, .f32 f) :: fs))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _, _, _ => .inr none
        | "shouldEncodeElementDefault", "(Lkotlinx/serialization/descriptors/SerialDescriptor;I)Z",
            _idxVal :: _descVal :: .heapRef addr :: rest =>
          match getField? st.jvmHeap addr "shouldEncodeDefault" with
          | some (.bool b) => .inl (some { st with pc := st.pc + 1, stack := .bool b :: rest })
          | _ => .inr none
        | "encodeSerializableElement",
            "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/SerializationStrategy;Ljava/lang/Object;)V",
            v :: _ser :: idxVal :: _descVal :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr, idxVal.asI32? with
          | some (.instance c fs), some idx =>
            let h' := st.jvmHeap.set addr
              (.instance c (("s:" ++ toString idx.toNat, v) :: fs))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _, _ => .inr none
        | "endStructure", "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
            descVal :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance c fs) =>
            let h' := st.jvmHeap.set addr (.instance c (("end", descVal) :: fs))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeInterface st cls method desc
      | "kotlinx/serialization/encoding/Decoder" =>
        match method, desc, st.stack with
        | "beginStructure",
            "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeDecoder;",
            descVal :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance c fs) =>
            let h' := st.jvmHeap.set addr (.instance c (("begin", descVal) :: fs))
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
          | _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeInterface st cls method desc
      | "kotlinx/serialization/encoding/CompositeDecoder" =>
        match method, desc, st.stack with
        | "decodeSequentially", "()Z", .heapRef addr :: rest =>
          match getField? st.jvmHeap addr "decodeSeq" with
          | some (.bool b) => .inl (some { st with pc := st.pc + 1, stack := .bool b :: rest })
          | _ => .inr none
        | "decodeFloatElement", "(Lkotlinx/serialization/descriptors/SerialDescriptor;I)F",
            idxVal :: _descVal :: .heapRef addr :: rest =>
          match idxVal.asI32? with
          | some idx =>
            match getField? st.jvmHeap addr ("f:" ++ toString idx.toNat) with
            | some (.f32 f) => .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
            | _ => .inr none
          | none => .inr none
        | "decodeSerializableElement",
            "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/DeserializationStrategy;Ljava/lang/Object;)Ljava/lang/Object;",
            _prev :: _deser :: idxVal :: _descVal :: .heapRef addr :: rest =>
          match idxVal.asI32? with
          | some idx =>
            match getField? st.jvmHeap addr ("s:" ++ toString idx.toNat) with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | none => .inr none
        | "decodeElementIndex", "(Lkotlinx/serialization/descriptors/SerialDescriptor;)I",
            _descVal :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance c fs) =>
            match fs.lookup "idxPos" with
            | some (.i32 pos) =>
              match fs.lookup ("idx:" ++ toString pos.toNat) with
              | some (.i32 nextIdx) =>
                let h' := st.jvmHeap.set addr (.instance c (("idxPos", .i32 (pos + 1)) :: fs))
                .inl (some { st with pc := st.pc + 1, stack := .i32 nextIdx :: rest, jvmHeap := h' })
              | _ => .inr none
            | _ => .inr none
          | _ => .inr none
        | "endStructure", "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
            descVal :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance c fs) =>
            let h' := st.jvmHeap.set addr (.instance c (("end", descVal) :: fs))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeInterface st cls method desc
      | _ => prefBaseHooks.stepInvokeInterface st cls method desc
    stepInvokeDynamic := fun st bsm name desc =>
      match bsm, desc, st.stack with
      | "LambdaMetafactory", "()Lkotlin/jvm/functions/Function0;", rest =>
        let (addr, h') := st.jvmHeap.alloc (.instance "kotlin/jvm/functions/Function0" [("target", .str name)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _, _ => .inr none }

/-- 1-level dispatch hooks running lifted bytecode for `copy`, `write$Self`, `deserialize`,
and `get$cachedSerializer`. -/
private def shapeDispatchHooks (subFuel : Nat) : Jvm.JvmHooks PrefExt Unit :=
  let base := shapeHooks
  { base with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "copy",
          "(FF)Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle;",
          cfVal :: sfVal :: self :: rest =>
        match Jvm.runJvmRes base subFuel CurrentShape_RoundRectangle_copy_prog
            (initPrefJvmState [(0, self), (1, sfVal), (2, cfVal)] st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle$$serializer", "deserialize",
          "(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle;",
          decVal :: self :: rest =>
        match Jvm.runJvmRes base subFuel CurrentShape_RoundRectangle__serializer_deserialize_prog
            (initPrefJvmState [(0, self), (1, decVal)] st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _, _ => base.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle",
          "write$Self$ComposeLife_preferences",
          "(Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
          descVal :: encVal :: selfVal :: rest =>
        match Jvm.runJvmRes base subFuel CurrentShape_RoundRectangle_write_Self_ComposeLife_preferences_prog
            (initPrefJvmState [(0, selfVal), (1, encVal), (2, descVal)] st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _, _ => base.stepInvokeStatic st cls method desc
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/preferences/CurrentShapeType$RoundRectangle",
          "get$cachedSerializer", "()Lkotlinx/serialization/KSerializer;", selfVal :: rest =>
        match Jvm.runJvmRes base subFuel CurrentShapeType_RoundRectangle_get_cachedSerializer_prog
            (initPrefJvmState [(0, selfVal)] st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _, _ => base.stepInvokeSpecial st cls method desc }

/-- 2-level dispatch hooks for `$$serializer.serialize(Encoder, Object)` bridge calling
`$$serializer.serialize(Encoder, RoundRectangle)` which in turn calls `write$Self`. -/
private def shapeDispatchHooks2 (subFuel : Nat) : Jvm.JvmHooks PrefExt Unit :=
  let h1 := shapeDispatchHooks subFuel
  { h1 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle$$serializer", "serialize",
          "(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle;)V",
          valArg :: encArg :: selfArg :: rest =>
        match Jvm.runJvmRes h1 subFuel CurrentShape_RoundRectangle__serializer_serialize_prog
            (initPrefJvmState [(0, selfArg), (1, encArg), (2, valArg)] st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _, _ => h1.stepInvokeVirtual st cls method desc }

local instance (fmt : Float32 → String) : Jvm.HasDefaultIsZero (shapeHooks fmt) := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero shapeHooks := ⟨rfl⟩
local instance (f : Nat) : Jvm.HasDefaultIsZero (shapeDispatchHooks f) := ⟨rfl⟩
local instance (f : Nat) : Jvm.HasDefaultIsZero (shapeDispatchHooks2 f) := ⟨rfl⟩

/-! ### Reusable Step & Heap Lemmas -/

private theorem jvmHeap_getStatic_setStatic_same {Ext : Type} (jh : Jvm.JvmHeap Ext)
    (cls field : String) (v : Jvm.JvmVal Ext) :
    (jh.setStatic cls field v).getStatic? cls field = some v := by
  simp [Jvm.JvmHeap.setStatic, Jvm.JvmHeap.getStatic?]

private theorem jvmHeap_getStatic_setStatic_ne {Ext : Type} (jh : Jvm.JvmHeap Ext)
    (cls1 field1 cls2 field2 : String) (v : Jvm.JvmVal Ext)
    (hne : (cls1 == cls2 && field1 == field2) = false) :
    (jh.setStatic cls2 field2 v).getStatic? cls1 field1 = jh.getStatic? cls1 field1 := by
  unfold Jvm.JvmHeap.setStatic Jvm.JvmHeap.getStatic?
  simp only [List.find?_cons]
  have hneq : (cls2 == cls1 && field2 == field1) = false := by
    by_cases hc : cls1 = cls2
    · subst hc
      simp only [beq_self_eq_true, Bool.true_and] at hne ⊢
      by_cases hf : field1 = field2
      · subst hf; simp at hne
      · exact beq_false_of_ne (Ne.symm hf)
    · simp [beq_false_of_ne (Ne.symm hc)]
  simp only [hneq]
  induction jh.statics with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, f, val⟩
    dsimp only [List.filter]
    by_cases hkill : (!(c == cls2 && f == field2)) = true
    · simp only [hkill, List.find?_cons]
      split
      · rfl
      · exact ih
    · simp only [hkill, List.find?_cons]
      have hmatch : (c == cls2 && f == field2) = true := by
        cases hb : (c == cls2 && f == field2) <;> simp_all
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨rfl, rfl⟩
      simp only [hneq]
      exact ih

private theorem jvmHeap_getStatic_set {Ext : Type} (jh : Jvm.JvmHeap Ext)
    (a : Nat) (obj : Jvm.HeapObj Ext) (cls field : String) :
    (jh.set a obj).getStatic? cls field = jh.getStatic? cls field := by
  simp only [Jvm.JvmHeap.set, Jvm.JvmHeap.getStatic?]
  split <;> rfl

private theorem jvmHeap_getStatic_alloc {Ext : Type} (jh : Jvm.JvmHeap Ext)
    (obj : Jvm.HeapObj Ext) (cls field : String) :
    (jh.alloc obj).2.getStatic? cls field = jh.getStatic? cls field := by
  simp [Jvm.JvmHeap.alloc, Jvm.JvmHeap.getStatic?]

private theorem jvmHeap_set_size {Ext : Type} (jh : Jvm.JvmHeap Ext)
    (a : Nat) (obj : Jvm.HeapObj Ext) :
    (jh.set a obj).objects.size = jh.objects.size := by
  simp only [Jvm.JvmHeap.set]
  split <;> simp

private theorem jvmHeap_alloc_size {Ext : Type} (jh : Jvm.JvmHeap Ext)
    (obj : Jvm.HeapObj Ext) :
    (jh.alloc obj).2.objects.size = jh.objects.size + 1 := by
  simp [Jvm.JvmHeap.alloc]

private theorem jvmHeap_setStatic_size {Ext : Type} (jh : Jvm.JvmHeap Ext)
    (c f : String) (v : Jvm.JvmVal Ext) :
    (jh.setStatic c f v).objects.size = jh.objects.size := rfl

private theorem isArrayElemCompat_shape_floatSer {jh : Jvm.JvmHeap PrefExt} {addr : Nat}
    (hget : jh.get? addr = some (.instance "kotlinx/serialization/internal/FloatSerializer" [])) :
    Jvm.isArrayElemCompat shapeHooks jh "kotlinx/serialization/KSerializer" (.heapRef addr) = true := by
  unfold Jvm.isArrayElemCompat Jvm.JvmHeap.checkInstanceOf
  dsimp only; rw [hget]; rfl

private theorem nf_I (v : PVal) : Jvm.narrowForFieldDesc "I" v = v := rfl
private theorem nf_lazyArr (v : PVal) : Jvm.narrowForFieldDesc "[Lkotlin/Lazy;" v = v := rfl
private theorem nf_rrComp (v : PVal) :
    Jvm.narrowForFieldDesc "Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle$Companion;" v = v := rfl
private theorem nf_rrSer (v : PVal) :
    Jvm.narrowForFieldDesc "Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle$$serializer;" v = v := rfl
private theorem nf_serDesc (v : PVal) :
    Jvm.narrowForFieldDesc "Lkotlinx/serialization/descriptors/SerialDescriptor;" v = v := rfl
private theorem nf_stRR (v : PVal) :
    Jvm.narrowForFieldDesc "Lcom/alexvanyo/composelife/preferences/CurrentShapeType$RoundRectangle;" v = v := rfl
private theorem nf_lazy (v : PVal) : Jvm.narrowForFieldDesc "Lkotlin/Lazy;" v = v := rfl

private theorem runJvmResFast_if_acmpne_branch (hooks : Jvm.JvmHooks PrefExt Unit)
    {f1 pc target : Nat} {prog rest : List JvmInstr} {a b : PVal} {stk : List PVal}
    {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt} {pc0 : Nat}
    (heq : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap = some false) :
    Jvm.runJvmResFast hooks (f1 + 1) prog pc (.if_acmpne target :: rest)
        ⟨pc0, b :: a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast hooks f1 prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  simp [Jvm.isBranchInstr, Jvm.dispatchBranch, heq]

private theorem runJvmResFast_if_acmpne_fallthrough (hooks : Jvm.JvmHooks PrefExt Unit)
    {f1 pc target : Nat} {prog rest : List JvmInstr} {a b : PVal} {stk : List PVal}
    {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt} {pc0 : Nat}
    (heq : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap = some true) :
    Jvm.runJvmResFast hooks (f1 + 1) prog pc (.if_acmpne target :: rest)
        ⟨pc0, b :: a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  simp [Jvm.isBranchInstr, Jvm.dispatchBranch, heq]

private theorem runJvmResFast_goto (hooks : Jvm.JvmHooks PrefExt Unit)
    {f1 pc target : Nat} {prog rest : List JvmInstr} {stk : List PVal}
    {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt} {pc0 : Nat} :
    Jvm.runJvmResFast hooks (f1 + 1) prog pc (.goto target :: rest) ⟨pc0, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast hooks f1 prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold Jvm.runJvmResFast
  simp [Jvm.isBranchInstr, Jvm.dispatchBranch]

private theorem step_getstatic_hit (hooks : Jvm.JvmHooks PrefExt Unit)
    {pc : Nat} {cls field desc : String} {v : PVal}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hstat : jh.getStatic? cls field = some v) :
    Jvm.stepInstr hooks (.getstatic cls field desc) ⟨pc, rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  unfold Jvm.stepInstr
  dsimp only
  rw [hstat]

private theorem step_getstatic_shapeTypeRR_shape
    {pc : Nat} {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hnone : jh.getStatic? clsShapeTypeRoundRect "INSTANCE" = none) :
    Jvm.stepInstr shapeHooks (.getstatic clsShapeTypeRoundRect "INSTANCE"
        "Lcom/alexvanyo/composelife/preferences/CurrentShapeType$RoundRectangle;")
        ⟨pc, rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .ext (.shapeType .roundRectangle) :: rest, locs, jh, ()⟩) := by
  unfold Jvm.stepInstr
  dsimp only
  rw [hnone]
  rfl

private theorem step_object_init (hooks : Jvm.JvmHooks PrefExt Unit)
    (_hsp : ∀ st, hooks.stepInvokeSpecial st "java/lang/Object" "<init>" "()V" =
      prefBaseHooks.stepInvokeSpecial st "java/lang/Object" "<init>" "()V")
    {pc addr : Nat} {cls : String} {fields : List (String × PVal)}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInstr hooks (.invokespecial "java/lang/Object" "<init>" "()V")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs, jh, ()⟩) := by
  conv => lhs; whnf
  rw [hget]

private theorem step_getfield_exact (hooks : Jvm.JvmHooks PrefExt Unit)
    {pc addr : Nat} {cls field desc : String} {fields : List (String × PVal)} {v : PVal}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance cls fields))
    (hfind : (fields.find? (fun (f, _) => f == field)).map Prod.snd = some v) :
    Jvm.stepInstr hooks (.getfield cls field desc) ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  unfold Jvm.stepInstr
  dsimp only
  rw [hget]
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hfind]

private theorem step_checkcast_instance (hooks : Jvm.JvmHooks PrefExt Unit)
    {pc addr : Nat} {objCls cls : String} {fields : List (String × PVal)}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (cls == objCls || cls == "java/lang/Object" || hooks.isSubtypeOf objCls cls) = true) :
    Jvm.stepInstr hooks (.checkcast cls) ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .heapRef addr :: rest, locs, jh, ()⟩) := by
  unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
  dsimp only
  rw [hget]
  dsimp only [Jvm.HeapObj.matchesType]
  simp only [hsub, ↓reduceIte]

private theorem step_instanceof_instance (hooks : Jvm.JvmHooks PrefExt Unit)
    {pc addr : Nat} {objCls cls : String} {fields : List (String × PVal)}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt} {b : Bool}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (cls == objCls || cls == "java/lang/Object" || hooks.isSubtypeOf objCls cls) = b) :
    Jvm.stepInstr hooks (.instanceof cls) ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 (if b then 1 else 0) :: rest, locs, jh, ()⟩) := by
  unfold Jvm.stepInstr Jvm.evalInstanceOf?
  dsimp only
  rw [hget]
  dsimp only [Option.map, Jvm.HeapObj.matchesType]
  rw [hsub]

private theorem step_rr_init_ext {pc addr : Nat} {sf cf : Float32} {fields : List (String × PVal)}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance clsRoundRect fields)) :
    Jvm.stepInstr shapeHooks (.invokespecial clsRoundRect "<init>" "(FF)V")
      ⟨pc, .f32 cf :: .f32 sf :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1,
        rest.map (fun x => match x with
          | .heapRef a => if a == addr then .ext (.rr ⟨sf, cf⟩) else x
          | _ => x),
        locs, jh, ()⟩) := by
  change (if (match jh.get? addr with | some (.instance c _) => c == clsRoundRect | _ => false) then
    Sum.inl (some (⟨pc + 1,
      rest.map (fun x => match x with
        | .heapRef a => if a == addr then .ext (.rr ⟨sf, cf⟩) else x
        | _ => x),
      locs, jh, ()⟩ : PState))
    else Sum.inr none) = _
  rw [hget]; rfl

private theorem step_rr_serInit {pc addr : Nat} {seen : UInt32} {sf cf : Float32} {typeVal : PVal}
    {fields : List (String × PVal)} {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance clsRoundRect fields))
    (hseen : (3 &&& seen) = 3) :
    Jvm.stepInstr shapeHooks
      (.invokespecial clsRoundRect "<init>"
        "(IFFLcom/alexvanyo/composelife/preferences/CurrentShapeType;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V")
      ⟨pc, .null :: typeVal :: .f32 cf :: .f32 sf :: .i32 seen :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance clsRoundRect
          [("type", if (seen &&& 4) == 0 then .ext (.shapeType .roundRectangle) else typeVal),
           ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]), ()⟩) := by
  change (if (match jh.get? addr with | some (.instance c _) => c == clsRoundRect | _ => false) then
    if (3 &&& seen) == 3 then
      Sum.inl (some (⟨pc + 1, rest, locs,
        jh.set addr (.instance clsRoundRect
          [("type", if (seen &&& 4) == 0 then .ext (.shapeType .roundRectangle) else typeVal),
           ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]), ()⟩ : PState))
    else Sum.inr none
    else Sum.inr none) = _
  rw [hget, hseen]; rfl

private theorem step_getType_inst {pc addr : Nat} {fields : List (String × PVal)} {tVal : PVal}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance clsRoundRect fields))
    (hfield : fields.lookup "type" = some tVal) :
    Jvm.stepInstr shapeHooks
      (.invokevirtual clsRoundRect "getType" "()Lcom/alexvanyo/composelife/preferences/CurrentShapeType;")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, tVal :: rest, locs, jh, ()⟩) := by
  change (match getField? jh addr "type" with
    | some v => Sum.inl (some (⟨pc + 1, v :: rest, locs, jh, ()⟩ : PState))
    | none => Sum.inr none) = _
  simp only [getField?, hget, hfield]

private theorem step_lazy_getValue {pc addr : Nat} {cls : String} {fields : List (String × PVal)} {v : PVal}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance cls fields))
    (hfield : fields.lookup "value" = some v) :
    Jvm.stepInstr shapeHooks (.invokeinterface "kotlin/Lazy" "getValue" "()Ljava/lang/Object;")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  change (match getField? jh addr "value" with
    | some val => Sum.inl (some (⟨pc + 1, val :: rest, locs, jh, ()⟩ : PState))
    | none => Sum.inr none) = _
  simp only [getField?, hget, hfield]

private theorem step_access_childSerializers {pc : Nat} {v : PVal}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hstat : jh.getStatic? clsRoundRect "$childSerializers" = some v) :
    Jvm.stepInstr shapeHooks
      (.invokestatic clsRoundRect "access$get$childSerializers$cp" "()[Lkotlin/Lazy;")
      ⟨pc, rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  change (match jh.getStatic? clsRoundRect "$childSerializers" with
    | some val => Sum.inl (some (⟨pc + 1, val :: rest, locs, jh, ()⟩ : PState))
    | none => Sum.inr none) = _
  rw [hstat]

private theorem step_enc_begin (hooks : Jvm.JvmHooks PrefExt Unit)
    (hif : ∀ st, hooks.stepInvokeInterface st "kotlinx/serialization/encoding/Encoder" "beginStructure"
      "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeEncoder;" =
      shapeHooks.stepInvokeInterface st "kotlinx/serialization/encoding/Encoder" "beginStructure"
      "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeEncoder;")
    {pc addr : Nat} {c : String} {fs : List (String × PVal)} {descVal : PVal}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance c fs)) :
    Jvm.stepInstr hooks
      (.invokeinterface "kotlinx/serialization/encoding/Encoder" "beginStructure"
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeEncoder;")
      ⟨pc, descVal :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .heapRef addr :: rest, locs,
        jh.set addr (.instance c (("begin", descVal) :: fs)), ()⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeInterfaceGeneric
  dsimp only
  rw [hif]
  change (match jh.get? addr with
    | some (.instance cls flds) =>
      Sum.inl (some (⟨pc + 1, .heapRef addr :: rest, locs,
        jh.set addr (.instance cls (("begin", descVal) :: flds)), ()⟩ : PState))
    | _ => Sum.inr none) = _
  rw [hget]

private theorem step_enc_float {pc addr : Nat} {c : String} {fs : List (String × PVal)}
    {descVal : PVal} {idx : UInt32} {f : Float32}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance c fs)) :
    Jvm.stepInstr shapeHooks
      (.invokeinterface "kotlinx/serialization/encoding/CompositeEncoder" "encodeFloatElement"
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;IF)V")
      ⟨pc, .f32 f :: .i32 idx :: descVal :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance c (("f:" ++ toString idx.toNat, .f32 f) :: fs)), ()⟩) := by
  change (match jh.get? addr, some idx, some f with
    | some (.instance cls flds), some i, some fv =>
      Sum.inl (some (⟨pc + 1, rest, locs,
        jh.set addr (.instance cls (("f:" ++ toString i.toNat, .f32 fv) :: flds)), ()⟩ : PState))
    | _, _, _ => Sum.inr none) = _
  rw [hget]

private theorem step_enc_shouldDefault {pc addr : Nat} {c : String} {fs : List (String × PVal)}
    {descVal : PVal} {idx : UInt32} {b : Bool}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance c fs))
    (hfield : fs.lookup "shouldEncodeDefault" = some (.bool b)) :
    Jvm.stepInstr shapeHooks
      (.invokeinterface "kotlinx/serialization/encoding/CompositeEncoder" "shouldEncodeElementDefault"
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;I)Z")
      ⟨pc, .i32 idx :: descVal :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .bool b :: rest, locs, jh, ()⟩) := by
  change (match getField? jh addr "shouldEncodeDefault" with
    | some (.bool bv) => Sum.inl (some (⟨pc + 1, .bool bv :: rest, locs, jh, ()⟩ : PState))
    | _ => Sum.inr none) = _
  simp only [getField?, hget, hfield]

private theorem step_enc_serializable {pc addr : Nat} {c : String} {fs : List (String × PVal)}
    {descVal serVal v : PVal} {idx : UInt32}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance c fs)) :
    Jvm.stepInstr shapeHooks
      (.invokeinterface "kotlinx/serialization/encoding/CompositeEncoder" "encodeSerializableElement"
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/SerializationStrategy;Ljava/lang/Object;)V")
      ⟨pc, v :: serVal :: .i32 idx :: descVal :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance c (("s:" ++ toString idx.toNat, v) :: fs)), ()⟩) := by
  change (match jh.get? addr, some idx with
    | some (.instance cls flds), some i =>
      Sum.inl (some (⟨pc + 1, rest, locs,
        jh.set addr (.instance cls (("s:" ++ toString i.toNat, v) :: flds)), ()⟩ : PState))
    | _, _ => Sum.inr none) = _
  rw [hget]

private theorem step_enc_end (hooks : Jvm.JvmHooks PrefExt Unit)
    (hif : ∀ st, hooks.stepInvokeInterface st "kotlinx/serialization/encoding/CompositeEncoder" "endStructure"
      "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V" =
      shapeHooks.stepInvokeInterface st "kotlinx/serialization/encoding/CompositeEncoder" "endStructure"
      "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V")
    {pc addr : Nat} {c : String} {fs : List (String × PVal)} {descVal : PVal}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance c fs)) :
    Jvm.stepInstr hooks
      (.invokeinterface "kotlinx/serialization/encoding/CompositeEncoder" "endStructure"
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V")
      ⟨pc, descVal :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance c (("end", descVal) :: fs)), ()⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeInterfaceGeneric
  dsimp only
  rw [hif]
  change (match jh.get? addr with
    | some (.instance cls flds) =>
      Sum.inl (some (⟨pc + 1, rest, locs,
        jh.set addr (.instance cls (("end", descVal) :: flds)), ()⟩ : PState))
    | _ => Sum.inr none) = _
  rw [hget]

private theorem step_dec_begin {pc addr : Nat} {c : String} {fs : List (String × PVal)} {descVal : PVal}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance c fs)) :
    Jvm.stepInstr shapeHooks
      (.invokeinterface "kotlinx/serialization/encoding/Decoder" "beginStructure"
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeDecoder;")
      ⟨pc, descVal :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .heapRef addr :: rest, locs,
        jh.set addr (.instance c (("begin", descVal) :: fs)), ()⟩) := by
  change (match jh.get? addr with
    | some (.instance cls flds) =>
      Sum.inl (some (⟨pc + 1, .heapRef addr :: rest, locs,
        jh.set addr (.instance cls (("begin", descVal) :: flds)), ()⟩ : PState))
    | _ => Sum.inr none) = _
  rw [hget]

private theorem step_dec_seq {pc addr : Nat} {c : String} {fs : List (String × PVal)} {b : Bool}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance c fs))
    (hfield : fs.lookup "decodeSeq" = some (.bool b)) :
    Jvm.stepInstr shapeHooks
      (.invokeinterface "kotlinx/serialization/encoding/CompositeDecoder" "decodeSequentially" "()Z")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .bool b :: rest, locs, jh, ()⟩) := by
  change (match getField? jh addr "decodeSeq" with
    | some (.bool bv) => Sum.inl (some (⟨pc + 1, .bool bv :: rest, locs, jh, ()⟩ : PState))
    | _ => Sum.inr none) = _
  simp only [getField?, hget, hfield]

private theorem step_dec_float {pc addr : Nat} {c : String} {fs : List (String × PVal)}
    {descVal : PVal} {idx : UInt32} {f : Float32}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance c fs))
    (hfield : fs.lookup ("f:" ++ toString idx.toNat) = some (.f32 f)) :
    Jvm.stepInstr shapeHooks
      (.invokeinterface "kotlinx/serialization/encoding/CompositeDecoder" "decodeFloatElement"
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;I)F")
      ⟨pc, .i32 idx :: descVal :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .f32 f :: rest, locs, jh, ()⟩) := by
  change (match getField? jh addr ("f:" ++ toString idx.toNat) with
    | some (.f32 fv) => Sum.inl (some (⟨pc + 1, .f32 fv :: rest, locs, jh, ()⟩ : PState))
    | _ => Sum.inr none) = _
  simp only [getField?, hget, hfield]

private theorem step_dec_serializable {pc addr : Nat} {c : String} {fs : List (String × PVal)}
    {descVal deserVal prevVal v : PVal} {idx : UInt32}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance c fs))
    (hfield : fs.lookup ("s:" ++ toString idx.toNat) = some v) :
    Jvm.stepInstr shapeHooks
      (.invokeinterface "kotlinx/serialization/encoding/CompositeDecoder" "decodeSerializableElement"
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/DeserializationStrategy;Ljava/lang/Object;)Ljava/lang/Object;")
      ⟨pc, prevVal :: deserVal :: .i32 idx :: descVal :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  change (match getField? jh addr ("s:" ++ toString idx.toNat) with
    | some val => Sum.inl (some (⟨pc + 1, val :: rest, locs, jh, ()⟩ : PState))
    | none => Sum.inr none) = _
  simp only [getField?, hget, hfield]

private theorem step_dec_elemIdx {pc addr : Nat} {c : String} {fs : List (String × PVal)}
    {descVal : PVal} {pos nextIdx : UInt32}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance c fs))
    (hpos : fs.lookup "idxPos" = some (.i32 pos))
    (hnext : fs.lookup ("idx:" ++ toString pos.toNat) = some (.i32 nextIdx)) :
    Jvm.stepInstr shapeHooks
      (.invokeinterface "kotlinx/serialization/encoding/CompositeDecoder" "decodeElementIndex"
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)I")
      ⟨pc, descVal :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 nextIdx :: rest, locs,
        jh.set addr (.instance c (("idxPos", .i32 (pos + 1)) :: fs)), ()⟩) := by
  change (match jh.get? addr with
    | some (.instance cls flds) =>
      match flds.lookup "idxPos" with
      | some (.i32 p) =>
        match flds.lookup ("idx:" ++ toString p.toNat) with
        | some (.i32 ni) =>
          Sum.inl (some (⟨pc + 1, .i32 ni :: rest, locs,
            jh.set addr (.instance cls (("idxPos", .i32 (p + 1)) :: flds)), ()⟩ : PState))
        | _ => Sum.inr none
      | _ => Sum.inr none
    | _ => Sum.inr none) = _
  rw [hget]; dsimp only; rw [hpos]; dsimp only; rw [hnext]

private theorem step_dec_end {pc addr : Nat} {c : String} {fs : List (String × PVal)} {descVal : PVal}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance c fs)) :
    Jvm.stepInstr shapeHooks
      (.invokeinterface "kotlinx/serialization/encoding/CompositeDecoder" "endStructure"
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V")
      ⟨pc, descVal :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance c (("end", descVal) :: fs)), ()⟩) := by
  change (match jh.get? addr with
    | some (.instance cls flds) =>
      Sum.inl (some (⟨pc + 1, rest, locs,
        jh.set addr (.instance cls (("end", descVal) :: flds)), ()⟩ : PState))
    | _ => Sum.inr none) = _
  rw [hget]

private theorem step_pluginDesc_init {pc addr : Nat} {serialName : String} {serVal : PVal} {cnt : UInt32}
    {fields : List (String × PVal)} {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance clsPluginDesc fields)) :
    Jvm.stepInstr shapeHooks
      (.invokespecial clsPluginDesc "<init>"
        "(Ljava/lang/String;Lkotlinx/serialization/internal/GeneratedSerializer;I)V")
      ⟨pc, .i32 cnt :: serVal :: .str serialName :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance clsPluginDesc
          [("serialName", .str serialName), ("generatedSerializer", serVal), ("elementsCount", .i32 cnt)]),
        ()⟩) := by
  change (match jh.get? addr, some cnt with
    | some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" _), some c =>
      Sum.inl (some (⟨pc + 1, rest, locs,
        jh.set addr (.instance clsPluginDesc
          [("serialName", .str serialName), ("generatedSerializer", serVal), ("elementsCount", .i32 c)]),
        ()⟩ : PState))
    | _, _ => Sum.inr none) = _
  rw [hget]; rfl

private theorem step_pluginDesc_addElement {pc addr : Nat} {name : String} {ob : UInt32}
    {fs : List (String × PVal)} {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance clsPluginDesc fs)) :
    Jvm.stepInstr shapeHooks
      (.invokevirtual clsPluginDesc "addElement" "(Ljava/lang/String;Z)V")
      ⟨pc, .i32 ob :: .str name :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance clsPluginDesc (("elem:" ++ name, .bool (ob != 0)) :: fs)), ()⟩) := by
  change (match jh.get? addr, some ob with
    | some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" flds), some b =>
      Sum.inl (some (⟨pc + 1, rest, locs,
        jh.set addr (.instance clsPluginDesc (("elem:" ++ name, .bool (b != 0)) :: flds)), ()⟩ : PState))
    | _, _ => Sum.inr none) = _
  rw [hget]; rfl

private theorem step_unknownFieldException_init {pc addr : Nat} {idx : UInt32}
    {fs : List (String × PVal)} {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance clsUnknownFieldException fs)) :
    Jvm.stepInstr shapeHooks (.invokespecial clsUnknownFieldException "<init>" "(I)V")
      ⟨pc, .i32 idx :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance clsUnknownFieldException [("index", .i32 idx)]), ()⟩) := by
  change (match jh.get? addr, some idx with
    | some (.instance "kotlinx/serialization/UnknownFieldException" _), some i =>
      Sum.inl (some (⟨pc + 1, rest, locs,
        jh.set addr (.instance clsUnknownFieldException [("index", .i32 i)]), ()⟩ : PState))
    | _, _ => Sum.inr none) = _
  rw [hget]; rfl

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

private theorem runWithHandlersFast_step {hooks : Jvm.JvmHooks PrefExt Unit}
    {f pc : Nat} {instr : JvmInstr} {prog rest : List JvmInstr} {st st' : PState}
    (hnb : Jvm.isBranchInstr instr = false)
    (hs : Jvm.stepInstr hooks instr { st with pc := pc } = .inl (some st'))
    (hpc : st'.pc = pc + 1)
    (hna : (match instr with | .athrow => false | _ => true) = true := by rfl) :
    Jvm.runJvmResWithHandlersFast hooks [] (fun _ _ => none) (f + 1) prog pc (instr :: rest) st =
      Jvm.runJvmResWithHandlersFast hooks [] (fun _ _ => none) f prog (pc + 1) rest st' := by
  cases instr <;> simp_all [Jvm.runJvmResWithHandlersFast]

private theorem runWithHandlersFast_tableswitch {hooks : Jvm.JvmHooks PrefExt Unit}
    {f pc dflt tgt : Nat} {low : Int32} {targets : List Nat}
    {prog rest : List JvmInstr} {key : UInt32} {stk : List PVal}
    {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt} {pc0 : Nat}
    (htgt : Jvm.tableswitchTarget key low targets dflt = tgt) :
    Jvm.runJvmResWithHandlersFast hooks [] (fun _ _ => none) (f + 1) prog pc
        (.tableswitch low targets dflt :: rest) ⟨pc0, .i32 key :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResWithHandlersFast hooks [] (fun _ _ => none) f prog tgt (prog.drop tgt)
        ⟨tgt, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold Jvm.runJvmResWithHandlersFast
  simp [Jvm.isBranchInstr, Jvm.dispatchBranch, htgt]

private theorem runWithHandlersFast_athrow_uncaught {hooks : Jvm.JvmHooks PrefExt Unit}
    {f pc pc0 exAddr : Nat} {prog rest : List JvmInstr} {stk : List PVal}
    {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt} {obj : Jvm.HeapObj PrefExt}
    (hget : jh.get? exAddr = some obj) :
    Jvm.runJvmResWithHandlersFast hooks [] (fun _ _ => none) (f + 1) prog pc (.athrow :: rest)
        ⟨pc0, .heapRef exAddr :: stk, locs, jh, ()⟩ =
      some (.thrown (.heapRef exAddr), ⟨pc, .heapRef exAddr :: stk, locs, jh, ()⟩) := by
  conv => lhs; unfold Jvm.runJvmResWithHandlersFast
  simp [Jvm.dispatchException, Jvm.dispatchException.go, Jvm.isValidThrowableRef, hget]

private theorem tableswitchTarget_rr_unknown (badIdx : UInt32)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) (h1 : badIdx ≠ 1) (h2 : badIdx ≠ 2) :
    Jvm.tableswitchTarget badIdx (-1) [67, 70, 80, 90] 107 = 107 := by
  unfold Jvm.tableswitchTarget
  have hlow : ((-1 : Int32).toInt) = -1 := by decide
  rw [hlow]
  have hne : ¬ (0 ≤ badIdx.toBitVec.toInt - (-1) ∧
      badIdx.toBitVec.toInt - (-1) < ([67, 70, 80, 90] : List Nat).length) := by
    intro ⟨hlo, hhi⟩
    simp only [List.length_cons, List.length_nil] at hhi
    have hcases : badIdx.toBitVec.toInt = -1 ∨ badIdx.toBitVec.toInt = 0 ∨
        badIdx.toBitVec.toInt = 1 ∨ badIdx.toBitVec.toInt = 2 := by omega
    rcases hcases with hc | hc | hc | hc
    · apply hneg; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toInt_eq; exact hc
    · apply h0; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toInt_eq; exact hc
    · apply h1; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toInt_eq; exact hc
    · apply h2; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toInt_eq; exact hc
  dsimp only
  exact ite_eq_right (fun h => absurd h hne)

/-! ### 1. `CurrentShape` (1 method) -/

theorem currentShape_clinit_equiv (compVal : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hinst : jh.getStatic? clsCurrentShapeCompanion "$$INSTANCE" = some compVal) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShape_clinit_prog (initPrefJvmState [] jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsCurrentShape "Companion" = some compVal := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl, CurrentShape_clinit_prog]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getstatic_hit shapeHooks hinst) rfl]
    jvm_auto_step
  · exact jvmHeap_getStatic_setStatic_same jh clsCurrentShape "Companion" compVal

/-! ### 2. `CurrentShape$RoundRectangle` (16 methods) -/

theorem currentShape_roundRectangle_init_equiv
    (sf cf : Float32) (jh : Jvm.JvmHeap PrefExt)
    (hnone : jh.getStatic? clsShapeTypeRoundRect "INSTANCE" = none) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsRoundRect [])).2
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 25 CurrentShape_RoundRectangle_init_prog
        (initPrefJvmState [(0, .heapRef selfAddr), (1, .f32 sf), (2, .f32 cf)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance clsRoundRect
          [("type", .ext (.shapeType .roundRectangle)),
           ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance clsRoundRect [])).2
  have hget0 : jh0.get? selfAddr = some (.instance clsRoundRect []) :=
    Jvm.jvmHeap_get?_alloc_self jh (.instance clsRoundRect [])
  let jh1 := jh0.set selfAddr (.instance clsRoundRect [("sizeFraction", .f32 sf)])
  have hget1 : jh1.get? selfAddr = some (.instance clsRoundRect [("sizeFraction", .f32 sf)]) :=
    Jvm.jvmHeap_get?_set_self hget0
  let jh2 := jh1.set selfAddr (.instance clsRoundRect [("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)])
  have hget2 : jh2.get? selfAddr =
      some (.instance clsRoundRect [("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]) :=
    Jvm.jvmHeap_get?_set_self hget1
  have hnone2 : jh2.getStatic? clsShapeTypeRoundRect "INSTANCE" = none := by
    simp only [jh2, jh1, jh0, jvmHeap_getStatic_set, jvmHeap_getStatic_alloc, hnone]
  let locs := (initPrefJvmState [(0, .heapRef selfAddr), (1, .f32 sf), (2, .f32 cf)] jh0).locals
  have hput1 : Jvm.stepInstr shapeHooks (.putfield clsRoundRect "sizeFraction" "F")
      ⟨4, [.f32 sf, .heapRef selfAddr], locs, jh0, ()⟩ = .inl (some ⟨5, [], locs, jh1, ()⟩) :=
    Jvm.stepInstr_putfield_instance shapeHooks hget0 (by decide)
  have hput2 : Jvm.stepInstr shapeHooks (.putfield clsRoundRect "cornerFraction" "F")
      ⟨7, [.f32 cf, .heapRef selfAddr], locs, jh1, ()⟩ = .inl (some ⟨8, [], locs, jh2, ()⟩) :=
    Jvm.stepInstr_putfield_instance shapeHooks hget1 (by decide)
  have hput3 : Jvm.stepInstr shapeHooks
      (.putfield clsRoundRect "type" "Lcom/alexvanyo/composelife/preferences/CurrentShapeType;")
      ⟨11, [.ext (.shapeType .roundRectangle), .heapRef selfAddr], locs, jh2, ()⟩ =
      .inl (some ⟨12, [], locs,
        jh2.set selfAddr (.instance clsRoundRect
          [("type", .ext (.shapeType .roundRectangle)),
           ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]), ()⟩) :=
    Jvm.stepInstr_putfield_instance shapeHooks hget2 (by decide)
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_object_init shapeHooks (fun _ => rfl) hget0) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp) hput1 rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp) hput2 rfl]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getstatic_shapeTypeRR_shape hnone2) rfl]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp) hput3 rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hget2

theorem currentShape_roundRectangle_getSizeFraction_equiv
    (selfAddr : Nat) (sf cf : Float32) (tVal : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr =
      some (.instance clsRoundRect [("type", tVal), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)])) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShape_RoundRectangle_getSizeFraction_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) = some (.f32 sf, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_getfield_exact shapeHooks hget rfl) rfl]
  jvm_auto_step

theorem currentShape_roundRectangle_getCornerFraction_equiv
    (selfAddr : Nat) (sf cf : Float32) (tVal : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr =
      some (.instance clsRoundRect [("type", tVal), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)])) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShape_RoundRectangle_getCornerFraction_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) = some (.f32 cf, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_getfield_exact shapeHooks hget rfl) rfl]
  jvm_auto_step

theorem currentShape_roundRectangle_getType_equiv
    (selfAddr : Nat) (sf cf : Float32) (tVal : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr =
      some (.instance clsRoundRect [("type", tVal), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)])) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShape_RoundRectangle_getType_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) = some (tVal, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_getfield_exact shapeHooks hget rfl) rfl]
  jvm_auto_step

theorem currentShape_roundRectangle_component1_equiv
    (selfAddr : Nat) (sf cf : Float32) (tVal : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr =
      some (.instance clsRoundRect [("type", tVal), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)])) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShape_RoundRectangle_component1_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) = some (.f32 sf, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_getfield_exact shapeHooks hget rfl) rfl]
  jvm_auto_step

theorem currentShape_roundRectangle_component2_equiv
    (selfAddr : Nat) (sf cf : Float32) (tVal : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr =
      some (.instance clsRoundRect [("type", tVal), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)])) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShape_RoundRectangle_component2_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) = some (.f32 cf, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_getfield_exact shapeHooks hget rfl) rfl]
  jvm_auto_step

theorem currentShape_roundRectangle_copy_equiv
    (selfVal : PVal) (sf cf : Float32) (jh : Jvm.JvmHeap PrefExt) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 15 CurrentShape_RoundRectangle_copy_prog
        (initPrefJvmState [(0, selfVal), (1, .f32 sf), (2, .f32 cf)] jh) =
        some (.ext (.rr { sizeFraction := sf, cornerFraction := cf }), endSt) := by
  have hget0 := Jvm.jvmHeap_get?_alloc_self jh (.instance clsRoundRect [])
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 4; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp) (step_rr_init_ext hget0) rfl]
  simp only [List.map_cons, List.map_nil, beq_self_eq_true, ↓reduceIte]
  jvm_auto_step

theorem currentShape_roundRectangle_copy_default_equiv
    (selfAddr : Nat) (origSf origCf argSf argCf : Float32) (mask : UInt32) (tVal : PVal)
    (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr =
      some (.instance clsRoundRect [("type", tVal), ("cornerFraction", .f32 origCf), ("sizeFraction", .f32 origSf)])) :
    let expSf := if (mask &&& 1) == 0 then argSf else origSf
    let expCf := if (mask &&& 2) == 0 then argCf else origCf
    ∃ endSt,
      Jvm.runJvmRes (shapeDispatchHooks 15) 30 CurrentShape_RoundRectangle_copy_default_prog
        (initPrefJvmState
          [(0, .heapRef selfAddr), (1, .f32 argSf), (2, .f32 argCf), (3, .i32 mask), (4, .null)] jh) =
        some (.ext (.rr { sizeFraction := expSf, cornerFraction := expCf }), endSt) := by
  dsimp only
  have hcopy (sf cf : Float32) {pc : Nat} {rest : List PVal} {locs : Nat → PVal} :
      ∃ endSt : PState,
        Jvm.stepInstr (shapeDispatchHooks 15)
          (.invokevirtual clsRoundRect "copy"
            "(FF)Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle;")
          ⟨pc, .f32 cf :: .f32 sf :: .heapRef selfAddr :: rest, locs, jh, ()⟩ =
          .inl (some ⟨pc + 1, .ext (.rr ⟨sf, cf⟩) :: rest, locs, endSt.jvmHeap, ()⟩) := by
    obtain ⟨cEnd, hcRun⟩ := currentShape_roundRectangle_copy_equiv (.heapRef selfAddr) sf cf jh
    refine ⟨cEnd, ?_⟩
    change (match Jvm.runJvmRes shapeHooks 15 CurrentShape_RoundRectangle_copy_prog
        (initPrefJvmState [(0, .heapRef selfAddr), (1, .f32 sf), (2, .f32 cf)] jh) with
      | some (retVal, endSt) =>
        Sum.inl (some (⟨pc + 1, retVal :: rest, locs, endSt.jvmHeap, ()⟩ : PState))
      | none => Sum.inr none) = _
    rw [hcRun]
  by_cases hm1 : (mask &&& 1) == 0 <;> by_cases hm2 : (mask &&& 2) == 0
  · simp only [hm1, hm2, ↓reduceIte]
    have hm1' : mask &&& 1 = 0 := beq_iff_eq.mp hm1
    have hm2' : mask &&& 2 = 0 := beq_iff_eq.mp hm2
    obtain ⟨cEnd, hcStep⟩ := hcopy argSf argCf (pc := 17) (rest := [])
      (locs := (initPrefJvmState [(0, .heapRef selfAddr), (1, .f32 argSf), (2, .f32 argCf), (3, .i32 mask), (4, .null)] jh).locals)
    jvm_to_fast
    dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_ifeq_branch (shapeDispatchHooks 15) hm1']
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_ifeq_branch (shapeDispatchHooks 15) hm2']
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr (shapeDispatchHooks 15) rfl (by simp) hcStep rfl]
    jvm_auto_step
  · simp only [hm1, hm2, ↓reduceIte, Bool.false_eq_true]
    have hm1' : mask &&& 1 = 0 := beq_iff_eq.mp hm1
    have hm2' : (mask &&& 2 == 0) = false := Bool.eq_false_iff.mpr hm2
    let locs0 := (initPrefJvmState [(0, .heapRef selfAddr), (1, .f32 argSf), (2, .f32 argCf), (3, .i32 mask), (4, .null)] jh).locals
    let locs1 := setLocal locs0 2 (.f32 origCf)
    obtain ⟨cEnd, hcStep⟩ := hcopy argSf origCf (pc := 17) (rest := []) (locs := locs1)
    jvm_to_fast
    dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_ifeq_branch (shapeDispatchHooks 15) hm1']
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_ifeq_fallthrough (shapeDispatchHooks 15) hm2']
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr (shapeDispatchHooks 15) rfl (by simp)
      (step_getfield_exact (shapeDispatchHooks 15) hget rfl) rfl]
    jvm_auto_step 4; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr (shapeDispatchHooks 15) rfl (by simp) hcStep rfl]
    jvm_auto_step
  · simp only [hm1, hm2, ↓reduceIte, Bool.false_eq_true]
    have hm1' : (mask &&& 1 == 0) = false := Bool.eq_false_iff.mpr hm1
    have hm2' : mask &&& 2 = 0 := beq_iff_eq.mp hm2
    let locs0 := (initPrefJvmState [(0, .heapRef selfAddr), (1, .f32 argSf), (2, .f32 argCf), (3, .i32 mask), (4, .null)] jh).locals
    let locs1 := setLocal locs0 1 (.f32 origSf)
    obtain ⟨cEnd, hcStep⟩ := hcopy origSf argCf (pc := 17) (rest := []) (locs := locs1)
    jvm_to_fast
    dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_ifeq_fallthrough (shapeDispatchHooks 15) hm1']
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr (shapeDispatchHooks 15) rfl (by simp)
      (step_getfield_exact (shapeDispatchHooks 15) hget rfl) rfl]
    jvm_auto_step 4; dsimp only [setLocal]
    rw [Jvm.runJvmResFast_ifeq_branch (shapeDispatchHooks 15) hm2']
    jvm_auto_step 3; dsimp only [setLocal]
    rw [Jvm.runJvmResFast_step_of_stepInstr (shapeDispatchHooks 15) rfl (by simp) hcStep rfl]
    jvm_auto_step
  · simp only [hm1, hm2, ↓reduceIte, Bool.false_eq_true]
    have hm1' : (mask &&& 1 == 0) = false := Bool.eq_false_iff.mpr hm1
    have hm2' : (mask &&& 2 == 0) = false := Bool.eq_false_iff.mpr hm2
    let locs0 := (initPrefJvmState [(0, .heapRef selfAddr), (1, .f32 argSf), (2, .f32 argCf), (3, .i32 mask), (4, .null)] jh).locals
    let locs1 := setLocal (setLocal locs0 1 (.f32 origSf)) 2 (.f32 origCf)
    obtain ⟨cEnd, hcStep⟩ := hcopy origSf origCf (pc := 17) (rest := []) (locs := locs1)
    jvm_to_fast
    dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_ifeq_fallthrough (shapeDispatchHooks 15) hm1']
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr (shapeDispatchHooks 15) rfl (by simp)
      (step_getfield_exact (shapeDispatchHooks 15) hget rfl) rfl]
    jvm_auto_step 4; dsimp only [setLocal]
    rw [Jvm.runJvmResFast_ifeq_fallthrough (shapeDispatchHooks 15) hm2']
    jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr (shapeDispatchHooks 15) rfl (by simp)
      (step_getfield_exact (shapeDispatchHooks 15) hget rfl) rfl]
    jvm_auto_step 4; dsimp only [setLocal]
    rw [Jvm.runJvmResFast_step_of_stepInstr (shapeDispatchHooks 15) rfl (by simp) hcStep rfl]
    jvm_auto_step

theorem currentShape_roundRectangle_toString_equiv
    (fmt : Float32 → String) (selfAddr : Nat) (sf cf : Float32) (tVal : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr =
      some (.instance clsRoundRect [("type", tVal), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)])) :
    ∃ endSt,
      Jvm.runJvmRes (shapeHooks fmt) 15 CurrentShape_RoundRectangle_toString_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
        some (.str ("RoundRectangle(sizeFraction=" ++ fmt sf ++ ", cornerFraction=" ++ fmt cf ++ ")"), endSt) := by
  let locs := (initPrefJvmState [(0, .heapRef selfAddr)] jh).locals
  have hcat : Jvm.stepInstr (shapeHooks fmt)
      (.invokedynamic "makeConcatWithConstants" "RoundRectangle(sizeFraction=\x01, cornerFraction=\x01)" "(FF)Ljava/lang/String;")
      ⟨4, [.f32 cf, .f32 sf], locs, jh, ()⟩ =
      .inl (some ⟨5, [.str ("RoundRectangle(sizeFraction=" ++ fmt sf ++ ", cornerFraction=" ++ fmt cf ++ ")")],
        locs, jh, ()⟩) := by
    have hev : Jvm.evalMakeConcatWithConstants
        "RoundRectangle(sizeFraction=\x01, cornerFraction=\x01)" "(FF)Ljava/lang/String;"
        [.f32 cf, .f32 sf] ((shapeHooks fmt).formatConcatArgExt jh ()) =
        some ("RoundRectangle(sizeFraction=" ++ fmt sf ++ ", cornerFraction=" ++ fmt cf ++ ")", []) := by
      have hraw : Jvm.evalMakeConcatWithConstants
          "RoundRectangle(sizeFraction=\x01, cornerFraction=\x01)" "(FF)Ljava/lang/String;"
          [.f32 cf, .f32 sf] ((shapeHooks fmt).formatConcatArgExt jh ()) =
          some (foldCharsAppend "RoundRectangle(sizeFraction=".toList
            (fmt sf ++ foldCharsAppend ", cornerFraction=".toList
              (fmt cf ++ foldCharsAppend ")".toList "")), []) := rfl
      rw [hraw, foldCharsAppend_eq, foldCharsAppend_eq, foldCharsAppend_eq]
      simp only [String.ofList_toList, String.append_empty, String.append_assoc]
    unfold Jvm.stepInstr
    simp only [beq_self_eq_true, ↓reduceIte, hev]
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr (shapeHooks fmt) rfl (by simp)
    (step_getfield_exact (shapeHooks fmt) hget rfl) rfl]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr (shapeHooks fmt) rfl (by simp)
    (step_getfield_exact (shapeHooks fmt) hget rfl) rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (shapeHooks fmt) rfl (by simp) hcat rfl]
  jvm_auto_step

theorem currentShape_roundRectangle_hashCode_equiv
    (selfAddr : Nat) (sf cf : Float32) (tVal : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr =
      some (.instance clsRoundRect [("type", tVal), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)])) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 20 CurrentShape_RoundRectangle_hashCode_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
        some (.i32 (shapeFloatHashCode sf * 31 + shapeFloatHashCode cf), endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_getfield_exact shapeHooks hget rfl) rfl]
  jvm_auto_step 6; dsimp only [setLocal]; simp only [↓reduceIte]
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_getfield_exact shapeHooks hget rfl) rfl]
  jvm_auto_step

theorem currentShape_roundRectangle_equals_refl
    (selfAddr : Nat) (jh : Jvm.JvmHeap PrefExt) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 15 CurrentShape_RoundRectangle_equals_prog
        (initPrefJvmState [(0, .heapRef selfAddr), (1, .heapRef selfAddr)] jh) =
        some (.i32 1, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 2; dsimp only [setLocal]; simp only [↓reduceIte]
  rw [runJvmResFast_if_acmpne_fallthrough shapeHooks (by simp [Jvm.JvmVal.refEq?])]
  jvm_auto_step

theorem currentShape_roundRectangle_equals_null
    (selfAddr : Nat) (jh : Jvm.JvmHeap PrefExt) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 15 CurrentShape_RoundRectangle_equals_prog
        (initPrefJvmState [(0, .heapRef selfAddr), (1, .null)] jh) =
        some (.i32 0, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step

theorem currentShape_roundRectangle_equals_equiv
    (aAddr bAddr : Nat) (a b : RoundRectangleModel) (t1 t2 : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hne : aAddr ≠ bAddr)
    (ha : jh.get? aAddr =
      some (.instance clsRoundRect [("type", t1), ("cornerFraction", .f32 a.cornerFraction), ("sizeFraction", .f32 a.sizeFraction)]))
    (hb : jh.get? bAddr =
      some (.instance clsRoundRect [("type", t2), ("cornerFraction", .f32 b.cornerFraction), ("sizeFraction", .f32 b.sizeFraction)])) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 40 CurrentShape_RoundRectangle_equals_prog
        (initPrefJvmState [(0, .heapRef aAddr), (1, .heapRef bAddr)] jh) =
        some (.i32 (if rrJavaEq a b then 1 else 0), endSt) := by
  have hneBeq : (aAddr == bAddr) = false := beq_false_of_ne hne
  unfold rrJavaEq
  cases hsf : float32JavaEq a.sizeFraction b.sizeFraction
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hcmp : (shapeFloatCompare a.sizeFraction b.sizeFraction == 0) = false := by
      rw [shapeFloatCompare_eq_zero_iff, hsf]
    jvm_to_fast
    dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 2; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [runJvmResFast_if_acmpne_branch shapeHooks (by simp [Jvm.JvmVal.refEq?, hneBeq])]
    jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_instanceof_instance shapeHooks (b := true) hb (by decide)) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_checkcast_instance shapeHooks hb (by decide)) rfl]
    jvm_auto_step 2; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getfield_exact shapeHooks ha rfl) rfl]
    jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getfield_exact shapeHooks hb rfl) rfl]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_ifeq_fallthrough shapeHooks hcmp]
    jvm_auto_step
  · have hcmp : shapeFloatCompare a.sizeFraction b.sizeFraction = 0 :=
      beq_iff_eq.mp (by rw [shapeFloatCompare_eq_zero_iff, hsf])
    cases hcf : float32JavaEq a.cornerFraction b.cornerFraction
    · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      have hcmp2 : (shapeFloatCompare a.cornerFraction b.cornerFraction == 0) = false := by
        rw [shapeFloatCompare_eq_zero_iff, hcf]
      jvm_to_fast
      dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
      jvm_auto_step 2; dsimp only [setLocal]; simp only [↓reduceIte]
      rw [runJvmResFast_if_acmpne_branch shapeHooks (by simp [Jvm.JvmVal.refEq?, hneBeq])]
      jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
      rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
        (step_instanceof_instance shapeHooks (b := true) hb (by decide)) rfl]
      jvm_auto_step 2; dsimp only
      rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
        (step_checkcast_instance shapeHooks hb (by decide)) rfl]
      jvm_auto_step 2; dsimp only [setLocal]; simp only [↓reduceIte]
      rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
        (step_getfield_exact shapeHooks ha rfl) rfl]
      jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
      rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
        (step_getfield_exact shapeHooks hb rfl) rfl]
      jvm_auto_step 1; dsimp only
      rw [Jvm.runJvmResFast_ifeq_branch shapeHooks hcmp]
      jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
      rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
        (step_getfield_exact shapeHooks ha rfl) rfl]
      jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
      rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
        (step_getfield_exact shapeHooks hb rfl) rfl]
      jvm_auto_step 1; dsimp only
      rw [Jvm.runJvmResFast_ifeq_fallthrough shapeHooks hcmp2]
      jvm_auto_step
    · simp only [Bool.true_and, ↓reduceIte]
      have hcmp2 : shapeFloatCompare a.cornerFraction b.cornerFraction = 0 :=
        beq_iff_eq.mp (by rw [shapeFloatCompare_eq_zero_iff, hcf])
      jvm_to_fast
      dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
      jvm_auto_step 2; dsimp only [setLocal]; simp only [↓reduceIte]
      rw [runJvmResFast_if_acmpne_branch shapeHooks (by simp [Jvm.JvmVal.refEq?, hneBeq])]
      jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
      rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
        (step_instanceof_instance shapeHooks (b := true) hb (by decide)) rfl]
      jvm_auto_step 2; dsimp only
      rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
        (step_checkcast_instance shapeHooks hb (by decide)) rfl]
      jvm_auto_step 2; dsimp only [setLocal]; simp only [↓reduceIte]
      rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
        (step_getfield_exact shapeHooks ha rfl) rfl]
      jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
      rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
        (step_getfield_exact shapeHooks hb rfl) rfl]
      jvm_auto_step 1; dsimp only
      rw [Jvm.runJvmResFast_ifeq_branch shapeHooks hcmp]
      jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
      rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
        (step_getfield_exact shapeHooks ha rfl) rfl]
      jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
      rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
        (step_getfield_exact shapeHooks hb rfl) rfl]
      jvm_auto_step 1; dsimp only
      rw [Jvm.runJvmResFast_ifeq_branch shapeHooks hcmp2]
      jvm_auto_step

theorem currentShape_roundRectangle_writeSelf_skipDefault_equiv
    (selfAddr encAddr : Nat) (sf cf : Float32) (descVal childSerVal : PVal)
    (encCls : String) (encFields : List (String × PVal)) (jh : Jvm.JvmHeap PrefExt)
    (hne : selfAddr ≠ encAddr)
    (hcs : jh.getStatic? clsRoundRect "$childSerializers" = some childSerVal)
    (hnone : jh.getStatic? clsShapeTypeRoundRect "INSTANCE" = none)
    (hself : jh.get? selfAddr =
      some (.instance clsRoundRect
        [("type", .ext (.shapeType .roundRectangle)), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]))
    (henc : jh.get? encAddr = some (.instance encCls encFields))
    (hdef : encFields.lookup "shouldEncodeDefault" = some (.bool false)) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 60 CurrentShape_RoundRectangle_write_Self_ComposeLife_preferences_prog
        (initPrefJvmState [(0, .heapRef selfAddr), (1, .heapRef encAddr), (2, descVal)] jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? encAddr =
        some (.instance encCls (("f:1", .f32 cf) :: ("f:0", .f32 sf) :: encFields)) := by
  let jh1 := jh.set encAddr (.instance encCls (("f:0", .f32 sf) :: encFields))
  have hself1 : jh1.get? selfAddr =
      some (.instance clsRoundRect
        [("type", .ext (.shapeType .roundRectangle)), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]) := by
    rw [Jvm.jvmHeap_get?_set_ne jh _ hne]; exact hself
  have henc1 : jh1.get? encAddr = some (.instance encCls (("f:0", .f32 sf) :: encFields)) :=
    Jvm.jvmHeap_get?_set_self henc
  let jh2 := jh1.set encAddr (.instance encCls (("f:1", .f32 cf) :: ("f:0", .f32 sf) :: encFields))
  have hself2 : jh2.get? selfAddr =
      some (.instance clsRoundRect
        [("type", .ext (.shapeType .roundRectangle)), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]) := by
    rw [Jvm.jvmHeap_get?_set_ne jh1 _ hne]; exact hself1
  have henc2 : jh2.get? encAddr =
      some (.instance encCls (("f:1", .f32 cf) :: ("f:0", .f32 sf) :: encFields)) :=
    Jvm.jvmHeap_get?_set_self henc1
  have hdef2 : (("f:1", .f32 cf) :: ("f:0", .f32 sf) :: encFields).lookup "shouldEncodeDefault" =
      some (.bool false) := by
    simpa [List.lookup] using hdef
  have hnone2 : jh2.getStatic? clsShapeTypeRoundRect "INSTANCE" = none := by
    simp only [jh2, jh1, jvmHeap_getStatic_set, hnone]
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl,
      CurrentShape_RoundRectangle_write_Self_ComposeLife_preferences_prog]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getstatic_hit shapeHooks hcs) rfl]
    jvm_auto_step 5; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getfield_exact shapeHooks hself rfl) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_enc_float henc) rfl]
    jvm_auto_step 4; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getfield_exact shapeHooks hself1 rfl) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_enc_float henc1) rfl]
    jvm_auto_step 3; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_enc_shouldDefault henc2 hdef2) rfl]
    jvm_auto_step 2; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getType_inst hself2 rfl) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getstatic_shapeTypeRR_shape hnone2) rfl]
    jvm_auto_step
  · exact henc2

theorem currentShape_roundRectangle_writeSelf_encodeDefault_equiv
    (selfAddr encAddr arrAddr lazyAddr serAddr : Nat) (sf cf : Float32)
    (descVal tVal : PVal) (encCls : String) (encFields : List (String × PVal))
    (jh : Jvm.JvmHeap PrefExt)
    (hneSE : selfAddr ≠ encAddr) (hneAE : arrAddr ≠ encAddr)
    (hneLE : lazyAddr ≠ encAddr) (hneSerE : serAddr ≠ encAddr)
    (hcs : jh.getStatic? clsRoundRect "$childSerializers" = some (.heapRef arrAddr))
    (hself : jh.get? selfAddr =
      some (.instance clsRoundRect [("type", tVal), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]))
    (harr : jh.get? arrAddr = some (.objArray "kotlin/Lazy" #[.null, .null, .heapRef lazyAddr]))
    (hlazy : jh.get? lazyAddr = some (.instance "kotlin/Lazy" [("value", .heapRef serAddr)]))
    (hser : jh.get? serAddr = some (.instance "kotlinx/serialization/KSerializer" []))
    (henc : jh.get? encAddr = some (.instance encCls encFields))
    (hdef : encFields.lookup "shouldEncodeDefault" = some (.bool true)) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 60 CurrentShape_RoundRectangle_write_Self_ComposeLife_preferences_prog
        (initPrefJvmState [(0, .heapRef selfAddr), (1, .heapRef encAddr), (2, descVal)] jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? encAddr =
        some (.instance encCls (("s:2", tVal) :: ("f:1", .f32 cf) :: ("f:0", .f32 sf) :: encFields)) := by
  let jh1 := jh.set encAddr (.instance encCls (("f:0", .f32 sf) :: encFields))
  have hself1 : jh1.get? selfAddr =
      some (.instance clsRoundRect [("type", tVal), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]) := by
    rw [Jvm.jvmHeap_get?_set_ne jh _ hneSE]; exact hself
  have henc1 : jh1.get? encAddr = some (.instance encCls (("f:0", .f32 sf) :: encFields)) :=
    Jvm.jvmHeap_get?_set_self henc
  let jh2 := jh1.set encAddr (.instance encCls (("f:1", .f32 cf) :: ("f:0", .f32 sf) :: encFields))
  have hself2 : jh2.get? selfAddr =
      some (.instance clsRoundRect [("type", tVal), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]) := by
    rw [Jvm.jvmHeap_get?_set_ne jh1 _ hneSE]; exact hself1
  have harr2 : jh2.get? arrAddr = some (.objArray "kotlin/Lazy" #[.null, .null, .heapRef lazyAddr]) := by
    rw [Jvm.jvmHeap_get?_set_ne jh1 _ hneAE, Jvm.jvmHeap_get?_set_ne jh _ hneAE]; exact harr
  have hlazy2 : jh2.get? lazyAddr = some (.instance "kotlin/Lazy" [("value", .heapRef serAddr)]) := by
    rw [Jvm.jvmHeap_get?_set_ne jh1 _ hneLE, Jvm.jvmHeap_get?_set_ne jh _ hneLE]; exact hlazy
  have hser2 : jh2.get? serAddr = some (.instance "kotlinx/serialization/KSerializer" []) := by
    rw [Jvm.jvmHeap_get?_set_ne jh1 _ hneSerE, Jvm.jvmHeap_get?_set_ne jh _ hneSerE]; exact hser
  have henc2 : jh2.get? encAddr =
      some (.instance encCls (("f:1", .f32 cf) :: ("f:0", .f32 sf) :: encFields)) :=
    Jvm.jvmHeap_get?_set_self henc1
  have hdef2 : (("f:1", .f32 cf) :: ("f:0", .f32 sf) :: encFields).lookup "shouldEncodeDefault" =
      some (.bool true) := by
    simpa [List.lookup] using hdef
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl,
      CurrentShape_RoundRectangle_write_Self_ComposeLife_preferences_prog]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getstatic_hit shapeHooks hcs) rfl]
    jvm_auto_step 5; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getfield_exact shapeHooks hself rfl) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_enc_float henc) rfl]
    jvm_auto_step 4; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getfield_exact shapeHooks hself1 rfl) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_enc_float henc1) rfl]
    jvm_auto_step 3; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_enc_shouldDefault henc2 hdef2) rfl]
    jvm_auto_step 9; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (Jvm.stepInstr_aaload shapeHooks harr2 (by decide) (by simp)) rfl]
    dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_lazy_getValue hlazy2 rfl) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_checkcast_instance shapeHooks hser2 (by decide)) rfl]
    jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getType_inst hself2 rfl) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_enc_serializable henc2) rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self henc2

theorem currentShape_roundRectangle_init_1_defaultType_equiv
    (sf cf : Float32) (tArg : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hnone : jh.getStatic? clsShapeTypeRoundRect "INSTANCE" = none) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsRoundRect [])).2
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 35 CurrentShape_RoundRectangle_init_1_prog
        (initPrefJvmState [(0, .heapRef selfAddr), (1, .i32 3), (2, .f32 sf), (3, .f32 cf), (4, tArg), (5, .null)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance clsRoundRect
          [("type", .ext (.shapeType .roundRectangle)),
           ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance clsRoundRect [])).2
  have hget0 : jh0.get? selfAddr = some (.instance clsRoundRect []) :=
    Jvm.jvmHeap_get?_alloc_self jh (.instance clsRoundRect [])
  let jh1 := jh0.set selfAddr (.instance clsRoundRect [("sizeFraction", .f32 sf)])
  have hget1 : jh1.get? selfAddr = some (.instance clsRoundRect [("sizeFraction", .f32 sf)]) :=
    Jvm.jvmHeap_get?_set_self hget0
  let jh2 := jh1.set selfAddr (.instance clsRoundRect [("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)])
  have hget2 : jh2.get? selfAddr =
      some (.instance clsRoundRect [("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]) :=
    Jvm.jvmHeap_get?_set_self hget1
  have hnone2 : jh2.getStatic? clsShapeTypeRoundRect "INSTANCE" = none := by
    simp only [jh2, jh1, jh0, jvmHeap_getStatic_set, jvmHeap_getStatic_alloc, hnone]
  let locs := (initPrefJvmState [(0, .heapRef selfAddr), (1, .i32 3), (2, .f32 sf), (3, .f32 cf), (4, tArg), (5, .null)] jh0).locals
  have hput1 : Jvm.stepInstr shapeHooks (.putfield clsRoundRect "sizeFraction" "F")
      ⟨14, [.f32 sf, .heapRef selfAddr], locs, jh0, ()⟩ = .inl (some ⟨15, [], locs, jh1, ()⟩) :=
    Jvm.stepInstr_putfield_instance shapeHooks hget0 (by decide)
  have hput2 : Jvm.stepInstr shapeHooks (.putfield clsRoundRect "cornerFraction" "F")
      ⟨17, [.f32 cf, .heapRef selfAddr], locs, jh1, ()⟩ = .inl (some ⟨18, [], locs, jh2, ()⟩) :=
    Jvm.stepInstr_putfield_instance shapeHooks hget1 (by decide)
  have hput3 : Jvm.stepInstr shapeHooks
      (.putfield clsRoundRect "type" "Lcom/alexvanyo/composelife/preferences/CurrentShapeType;")
      ⟨25, [.ext (.shapeType .roundRectangle), .heapRef selfAddr], locs, jh2, ()⟩ =
      .inl (some ⟨26, [], locs,
        jh2.set selfAddr (.instance clsRoundRect
          [("type", .ext (.shapeType .roundRectangle)),
           ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]), ()⟩) :=
    Jvm.stepInstr_putfield_instance shapeHooks hget2 (by decide)
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_object_init shapeHooks (fun _ => rfl) hget0) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp) hput1 rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp) hput2 rfl]
    jvm_auto_step 5; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getstatic_shapeTypeRR_shape hnone2) rfl]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp) hput3 rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hget2

theorem currentShape_roundRectangle_init_1_explicitType_equiv
    (sf cf : Float32) (tArg : PVal) (jh : Jvm.JvmHeap PrefExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsRoundRect [])).2
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 35 CurrentShape_RoundRectangle_init_1_prog
        (initPrefJvmState [(0, .heapRef selfAddr), (1, .i32 7), (2, .f32 sf), (3, .f32 cf), (4, tArg), (5, .null)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance clsRoundRect
          [("type", tArg), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance clsRoundRect [])).2
  have hget0 : jh0.get? selfAddr = some (.instance clsRoundRect []) :=
    Jvm.jvmHeap_get?_alloc_self jh (.instance clsRoundRect [])
  let jh1 := jh0.set selfAddr (.instance clsRoundRect [("sizeFraction", .f32 sf)])
  have hget1 : jh1.get? selfAddr = some (.instance clsRoundRect [("sizeFraction", .f32 sf)]) :=
    Jvm.jvmHeap_get?_set_self hget0
  let jh2 := jh1.set selfAddr (.instance clsRoundRect [("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)])
  have hget2 : jh2.get? selfAddr =
      some (.instance clsRoundRect [("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]) :=
    Jvm.jvmHeap_get?_set_self hget1
  let locs := (initPrefJvmState [(0, .heapRef selfAddr), (1, .i32 7), (2, .f32 sf), (3, .f32 cf), (4, tArg), (5, .null)] jh0).locals
  have hput1 : Jvm.stepInstr shapeHooks (.putfield clsRoundRect "sizeFraction" "F")
      ⟨14, [.f32 sf, .heapRef selfAddr], locs, jh0, ()⟩ = .inl (some ⟨15, [], locs, jh1, ()⟩) :=
    Jvm.stepInstr_putfield_instance shapeHooks hget0 (by decide)
  have hput2 : Jvm.stepInstr shapeHooks (.putfield clsRoundRect "cornerFraction" "F")
      ⟨17, [.f32 cf, .heapRef selfAddr], locs, jh1, ()⟩ = .inl (some ⟨18, [], locs, jh2, ()⟩) :=
    Jvm.stepInstr_putfield_instance shapeHooks hget1 (by decide)
  have hput3 : Jvm.stepInstr shapeHooks
      (.putfield clsRoundRect "type" "Lcom/alexvanyo/composelife/preferences/CurrentShapeType;")
      ⟨29, [tArg, .heapRef selfAddr], locs, jh2, ()⟩ =
      .inl (some ⟨30, [], locs,
        jh2.set selfAddr (.instance clsRoundRect
          [("type", tArg), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]), ()⟩) :=
    Jvm.stepInstr_putfield_instance shapeHooks hget2 (by decide)
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_object_init shapeHooks (fun _ => rfl) hget0) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp) hput1 rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp) hput2 rfl]
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp) hput3 rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hget2

theorem currentShape_roundRectangle_init_1_missingField_traps
    (seen : UInt32) (sf cf : Float32) (tArg serInst descVal : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hmiss : (3 &&& seen) ≠ 3)
    (hinst : jh.getStatic? clsRoundRectSerializer "INSTANCE" = some serInst)
    (hdesc : jh.getStatic? clsRoundRectSerializer "descriptor" = some descVal) :
    Jvm.runJvmRes shapeHooks 20 CurrentShape_RoundRectangle_init_1_prog
      (initPrefJvmState [(0, .null), (1, .i32 seen), (2, .f32 sf), (3, .f32 cf), (4, tArg), (5, .null)] jh) =
      none := by
  have hne : ((3 : UInt32) == (3 &&& seen)) = false :=
    beq_false_of_ne (fun h => hmiss h.symm)
  let st0 := initPrefJvmState [(0, .null), (1, .i32 seen), (2, .f32 sf), (3, .f32 cf), (4, tArg), (5, .null)] jh
  let locs := st0.locals
  have h0 : Jvm.runJvmRes shapeHooks 20 CurrentShape_RoundRectangle_init_1_prog st0 =
      Jvm.runJvmRes shapeHooks 16 CurrentShape_RoundRectangle_init_1_prog
        ⟨4, [.i32 (3 &&& seen), .i32 3], locs, jh, ()⟩ := rfl
  rw [h0]
  have h4 : Jvm.runJvmRes shapeHooks 16 CurrentShape_RoundRectangle_init_1_prog
      ⟨4, [.i32 (3 &&& seen), .i32 3], locs, jh, ()⟩ =
      Jvm.runJvmRes shapeHooks 15 CurrentShape_RoundRectangle_init_1_prog
        ⟨5, [], locs, jh, ()⟩ := by
    rw [Jvm.runJvmRes]; dsimp only
    change (if ((3 : UInt32) == (3 &&& seen)) = true then _ else _) = _
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [h4]
  have h5 : Jvm.runJvmRes shapeHooks 15 CurrentShape_RoundRectangle_init_1_prog
      ⟨5, [], locs, jh, ()⟩ =
      Jvm.runJvmRes shapeHooks 13 CurrentShape_RoundRectangle_init_1_prog
        ⟨7, [.i32 3, .i32 seen], locs, jh, ()⟩ := rfl
  rw [h5]
  rw [Jvm.runJvmRes_nonbranch shapeHooks 12 CurrentShape_RoundRectangle_init_1_prog
    ⟨7, [.i32 3, .i32 seen], locs, jh, ()⟩ _ rfl rfl]
  rw [step_getstatic_hit shapeHooks hinst]; dsimp only
  rw [Jvm.runJvmRes_nonbranch shapeHooks 11 CurrentShape_RoundRectangle_init_1_prog
    ⟨8, [serInst, .i32 3, .i32 seen], locs, jh, ()⟩ _ rfl rfl]
  have hgetDesc : Jvm.stepInstr shapeHooks
      (.invokevirtual clsRoundRectSerializer "getDescriptor" "()Lkotlinx/serialization/descriptors/SerialDescriptor;")
      ⟨8, [serInst, .i32 3, .i32 seen], locs, jh, ()⟩ =
      .inl (some ⟨9, [descVal, .i32 3, .i32 seen], locs, jh, ()⟩) := by
    change (match jh.getStatic? clsRoundRectSerializer "descriptor" with
      | some v => Sum.inl (some (⟨9, [v, .i32 3, .i32 seen], locs, jh, ()⟩ : PState))
      | none => Sum.inr none) = _
    rw [hdesc]
  rw [hgetDesc]; dsimp only
  rfl

theorem currentShape_roundRectangle_childSerializers_anonymous_equiv
    (compAddr : Nat) (serVal : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hcomp : jh.getStatic? clsCurrentShapeType "Companion" = some (.heapRef compAddr))
    (hget : jh.get? compAddr = some (.instance clsCurrentShapeTypeCompanion [("serializer", serVal)])) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShape_RoundRectangle__childSerializers__anonymous__prog
        (initPrefJvmState [] jh) = some (serVal, endSt) := by
  have hser : ∀ pc rest locs,
      Jvm.stepInstr shapeHooks
        (.invokevirtual clsCurrentShapeTypeCompanion "serializer" "()Lkotlinx/serialization/KSerializer;")
        ⟨pc, .heapRef compAddr :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, serVal :: rest, locs, jh, ()⟩) := by
    intro pc rest locs
    change (match getField? jh compAddr "serializer" with
      | some v => Sum.inl (some (⟨pc + 1, v :: rest, locs, jh, ()⟩ : PState))
      | none => Sum.inr none) = _
    simp only [getField?, hget]; rfl
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl,
    CurrentShape_RoundRectangle__childSerializers__anonymous__prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_getstatic_hit shapeHooks hcomp) rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp) (hser _ _ _) rfl]
  jvm_auto_step

theorem currentShape_roundRectangle_access_get_childSerializers_cp_equiv
    (arrVal : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.getStatic? clsRoundRect "$childSerializers" = some arrVal) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShape_RoundRectangle_access_get_childSerializers_cp_prog
        (initPrefJvmState [] jh) = some (arrVal, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl,
    CurrentShape_RoundRectangle_access_get_childSerializers_cp_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_getstatic_hit shapeHooks hstat) rfl]
  jvm_auto_step

theorem currentShape_roundRectangle_clinit_equiv
    (pubModeVal : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hpub : jh.getStatic? "kotlin/LazyThreadSafetyMode" "PUBLICATION" = some pubModeVal) :
    let compAddr := jh.objects.size
    let arrAddr := jh.objects.size + 1
    let fnAddr := jh.objects.size + 2
    let lazyAddr := jh.objects.size + 3
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 40 CurrentShape_RoundRectangle_clinit_prog
        (initPrefJvmState [] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsRoundRect "Companion" = some (.heapRef compAddr) ∧
      endSt.jvmHeap.getStatic? clsRoundRect "$stable" = some (.i32 8) ∧
      endSt.jvmHeap.getStatic? clsRoundRect "$childSerializers" = some (.heapRef arrAddr) ∧
      endSt.jvmHeap.get? arrAddr = some (.objArray "kotlin/Lazy" #[.null, .null, .heapRef lazyAddr]) ∧
      endSt.jvmHeap.get? lazyAddr =
        some (.instance "kotlin/Lazy" [("mode", pubModeVal), ("initializer", .heapRef fnAddr)]) := by
  dsimp only
  let compAddr := jh.objects.size
  let arrAddr := jh.objects.size + 1
  let fnAddr := jh.objects.size + 2
  let lazyAddr := jh.objects.size + 3
  obtain ⟨jh1, hjh1⟩ : ∃ jh1,
      (⟨jh.objects.push (.instance clsRoundRectCompanion []), jh.statics⟩ : Jvm.JvmHeap PrefExt) = jh1 := ⟨_, rfl⟩
  have hgetComp : jh1.get? compAddr = some (.instance clsRoundRectCompanion []) := by
    rw [← hjh1]; exact Jvm.jvmHeap_get?_alloc_self jh _
  have hsz1 : jh1.objects.size = arrAddr := by rw [← hjh1]; simp [arrAddr]
  have hcompInit : ∀ pc rest locs,
      Jvm.stepInstr shapeHooks
        (.invokespecial clsRoundRectCompanion "<init>" "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V")
        ⟨pc, .null :: .heapRef compAddr :: rest, locs, jh1, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs, jh1, ()⟩) := by
    intro pc rest locs
    change (if (match jh1.get? compAddr with | some (.instance c _) => c == clsRoundRectCompanion | _ => false) then
      Sum.inl (some (⟨pc + 1, rest, locs, jh1, ()⟩ : PState)) else Sum.inr none) = _
    rw [hgetComp]; rfl
  obtain ⟨jh2, hjh2⟩ : ∃ jh2,
      (jh1.setStatic clsRoundRect "Companion" (.heapRef compAddr)).setStatic clsRoundRect "$stable" (.i32 8) = jh2 := ⟨_, rfl⟩
  have hsz2 : jh2.objects.size = arrAddr := by rw [← hjh2, jvmHeap_setStatic_size, jvmHeap_setStatic_size, hsz1]
  obtain ⟨jh3, hjh3⟩ : ∃ jh3,
      (⟨jh2.objects.push (.objArray "kotlin/Lazy" (Array.replicate (UInt32.toNat 3) .null)), jh2.statics⟩ : Jvm.JvmHeap PrefExt) = jh3 := ⟨_, rfl⟩
  have hgetArr0 : jh3.get? arrAddr = some (.objArray "kotlin/Lazy" #[.null, .null, .null]) := by
    rw [← hjh3, ← hsz2]; exact Jvm.jvmHeap_get?_alloc_self jh2 _
  have hsz3 : jh3.objects.size = fnAddr := by rw [← hjh3]; simp [hsz2, fnAddr, arrAddr]
  obtain ⟨jh4, hjh4⟩ : ∃ jh4,
      jh3.set arrAddr (.objArray "kotlin/Lazy" #[.null, .null, .null]) = jh4 := ⟨_, rfl⟩
  have hgetArr1 : jh4.get? arrAddr = some (.objArray "kotlin/Lazy" #[.null, .null, .null]) := by
    rw [← hjh4]; exact Jvm.jvmHeap_get?_set_self hgetArr0
  have hsz4 : jh4.objects.size = fnAddr := by rw [← hjh4, jvmHeap_set_size, hsz3]
  obtain ⟨jh5, hjh5⟩ : ∃ jh5,
      jh4.set arrAddr (.objArray "kotlin/Lazy" #[.null, .null, .null]) = jh5 := ⟨_, rfl⟩
  have hgetArr2 : jh5.get? arrAddr = some (.objArray "kotlin/Lazy" #[.null, .null, .null]) := by
    rw [← hjh5]; exact Jvm.jvmHeap_get?_set_self hgetArr1
  have hsz5 : jh5.objects.size = fnAddr := by rw [← hjh5, jvmHeap_set_size, hsz4]
  have hpub5 : jh5.getStatic? "kotlin/LazyThreadSafetyMode" "PUBLICATION" = some pubModeVal := by
    rw [← hjh5, jvmHeap_getStatic_set, ← hjh4, jvmHeap_getStatic_set, ← hjh3]
    change jh2.getStatic? _ _ = _
    rw [← hjh2, jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide),
      jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide), ← hjh1]
    exact hpub
  let fnObj : Jvm.HeapObj PrefExt := .instance "kotlin/jvm/functions/Function0"
    [("target", .str "REF_invokeStatic com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle._childSerializers$_anonymous_:()Lkotlinx/serialization/KSerializer;")]
  obtain ⟨jh6, hjh6⟩ : ∃ jh6,
      (⟨jh5.objects.push fnObj, jh5.statics⟩ : Jvm.JvmHeap PrefExt) = jh6 := ⟨_, rfl⟩
  have hsz6 : jh6.objects.size = lazyAddr := by rw [← hjh6]; simp [hsz5, lazyAddr, fnAddr]
  let lazyObj : Jvm.HeapObj PrefExt := .instance "kotlin/Lazy" [("mode", pubModeVal), ("initializer", .heapRef fnAddr)]
  obtain ⟨jh7, hjh7⟩ : ∃ jh7,
      (⟨jh6.objects.push lazyObj, jh6.statics⟩ : Jvm.JvmHeap PrefExt) = jh7 := ⟨_, rfl⟩
  have hgetLazy7 : jh7.get? lazyAddr = some lazyObj := by
    rw [← hjh7, ← hsz6]; exact Jvm.jvmHeap_get?_alloc_self jh6 lazyObj
  have hcompat7 : Jvm.isArrayElemCompat shapeHooks jh7 "kotlin/Lazy" (.heapRef lazyAddr) = true := by
    unfold Jvm.isArrayElemCompat Jvm.JvmHeap.checkInstanceOf; dsimp only; rw [hgetLazy7]; rfl
  have hgetArr7 : jh7.get? arrAddr = some (.objArray "kotlin/Lazy" #[.null, .null, .null]) := by
    have hlt5 : arrAddr < jh5.objects.size := by omega
    have hlt6 : arrAddr < jh6.objects.size := by omega
    rw [← hjh7]
    change (jh6.alloc lazyObj).2.get? arrAddr = _
    rw [Jvm.jvmHeap_get?_alloc_old jh6 _ hlt6, ← hjh6]
    change (jh5.alloc fnObj).2.get? arrAddr = _
    rw [Jvm.jvmHeap_get?_alloc_old jh5 _ hlt5]
    exact hgetArr2
  obtain ⟨jh8, hjh8⟩ : ∃ jh8,
      jh7.set arrAddr (.objArray "kotlin/Lazy" #[.null, .null, .heapRef lazyAddr]) = jh8 := ⟨_, rfl⟩
  have hstatComp8 : jh8.getStatic? clsRoundRect "Companion" = some (.heapRef compAddr) := by
    rw [← hjh8, jvmHeap_getStatic_set, ← hjh7]
    change jh6.getStatic? _ _ = _
    rw [← hjh6]
    change jh5.getStatic? _ _ = _
    rw [← hjh5, jvmHeap_getStatic_set, ← hjh4, jvmHeap_getStatic_set, ← hjh3]
    change jh2.getStatic? _ _ = _
    rw [← hjh2, jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide)]
    exact jvmHeap_getStatic_setStatic_same _ _ _ _
  have hstatStab8 : jh8.getStatic? clsRoundRect "$stable" = some (.i32 8) := by
    rw [← hjh8, jvmHeap_getStatic_set, ← hjh7]
    change jh6.getStatic? _ _ = _
    rw [← hjh6]
    change jh5.getStatic? _ _ = _
    rw [← hjh5, jvmHeap_getStatic_set, ← hjh4, jvmHeap_getStatic_set, ← hjh3]
    change jh2.getStatic? _ _ = _
    rw [← hjh2]
    exact jvmHeap_getStatic_setStatic_same _ _ _ _
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 3; dsimp only; rw [hjh1]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp) (hcompInit _ _ _) rfl]
    jvm_auto_step 6; simp only [nf_rrComp, nf_I]; rw [hjh2, hsz2, hjh3]
    jvm_auto_step 3; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (Jvm.stepInstr_aastore shapeHooks (v := .null) (idx := 0) (jh := jh3) rfl hgetArr0 (by decide) (by decide)) rfl]
    rw [show jh3.set arrAddr (.objArray "kotlin/Lazy"
      (#[.null, .null, .null].set (UInt32.toNat 0) .null (by decide))) = jh4 from hjh4]
    jvm_auto_step 3; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (Jvm.stepInstr_aastore shapeHooks (v := .null) (idx := 1) (jh := jh4) rfl hgetArr1 (by decide) (by decide)) rfl]
    rw [show jh4.set arrAddr (.objArray "kotlin/Lazy"
      (#[.null, .null, .null].set (UInt32.toNat 1) .null (by decide))) = jh5 from hjh5]
    jvm_auto_step 2; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getstatic_hit shapeHooks hpub5) rfl]
    jvm_auto_step 1; dsimp only; rw [hsz5, hjh6]
    jvm_auto_step 1; dsimp only; rw [hsz6, hjh7]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (Jvm.stepInstr_aastore shapeHooks (v := .heapRef lazyAddr) (idx := 2) (jh := jh7) hcompat7 hgetArr7 (by decide) (by decide)) rfl]
    rw [show jh7.set arrAddr (.objArray "kotlin/Lazy"
      (#[.null, .null, .null].set (UInt32.toNat 2) (.heapRef lazyAddr) (by decide))) = jh8 from hjh8]
    jvm_auto_step
  · simp only [nf_lazyArr]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide)]; exact hstatComp8
    · rw [jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide)]; exact hstatStab8
    · exact jvmHeap_getStatic_setStatic_same _ _ _ _
    · rw [← hjh8]; exact Jvm.jvmHeap_get?_set_self hgetArr7
    · have hneLA : lazyAddr ≠ arrAddr := by omega
      change jh8.get? lazyAddr = some lazyObj
      rw [← hjh8, Jvm.jvmHeap_get?_set_ne jh7 _ hneLA]; exact hgetLazy7

/-! ### 3. `CurrentShape$RoundRectangle$$serializer` (9 methods) -/

theorem currentShape_roundRectangle_serializer_init_equiv
    (selfAddr : Nat) (fields : List (String × PVal)) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsRoundRectSerializer fields)) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShape_RoundRectangle__serializer_init_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) = some (.unit, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_object_init shapeHooks (fun _ => rfl) hget) rfl]
  jvm_auto_step

theorem currentShape_roundRectangle_serializer_getDescriptor_equiv
    (selfVal descVal : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hdesc : jh.getStatic? clsRoundRectSerializer "descriptor" = some descVal) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShape_RoundRectangle__serializer_getDescriptor_prog
        (initPrefJvmState [(0, selfVal)] jh) = some (descVal, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl,
    CurrentShape_RoundRectangle__serializer_getDescriptor_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_getstatic_hit shapeHooks hdesc) rfl]
  jvm_auto_step

theorem currentShape_roundRectangle_serializer_typeParametersSerializers_equiv
    (selfVal : PVal) (jh : Jvm.JvmHeap PrefExt) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShape_RoundRectangle__serializer_typeParametersSerializers_prog
        (initPrefJvmState [(0, selfVal)] jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.objArray "kotlinx/serialization/KSerializer" #[]) := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_alloc_self jh _

theorem currentShape_roundRectangle_serializer_childSerializers_equiv
    (selfVal : PVal) (childArrAddr lazyAddr floatSerAddr typeSerAddr : Nat)
    (jh : Jvm.JvmHeap PrefExt)
    (hcs : jh.getStatic? clsRoundRect "$childSerializers" = some (.heapRef childArrAddr))
    (hfser : jh.getStatic? "kotlinx/serialization/internal/FloatSerializer" "INSTANCE" = some (.heapRef floatSerAddr))
    (harr : jh.get? childArrAddr = some (.objArray "kotlin/Lazy" #[.null, .null, .heapRef lazyAddr]))
    (hlazy : jh.get? lazyAddr = some (.instance "kotlin/Lazy" [("value", .heapRef typeSerAddr)]))
    (hfobj : jh.get? floatSerAddr = some (.instance "kotlinx/serialization/internal/FloatSerializer" []))
    (htobj : jh.get? typeSerAddr = some (.instance "kotlinx/serialization/KSerializer" [])) :
    let outAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 30 CurrentShape_RoundRectangle__serializer_childSerializers_prog
        (initPrefJvmState [(0, selfVal)] jh) = some (.heapRef outAddr, endSt) ∧
      endSt.jvmHeap.get? outAddr =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.heapRef floatSerAddr, .heapRef floatSerAddr, .heapRef typeSerAddr]) := by
  dsimp only
  let outAddr := jh.objects.size
  let jh1 := (jh.alloc (.objArray "kotlinx/serialization/KSerializer" (Array.replicate 3 .null))).2
  have hgetOut0 : jh1.get? outAddr = some (.objArray "kotlinx/serialization/KSerializer" #[.null, .null, .null]) :=
    Jvm.jvmHeap_get?_alloc_self jh _
  have hltF : floatSerAddr < jh.objects.size := Jvm.jvmHeap_get?_some_lt hfobj
  have hltC : childArrAddr < jh.objects.size := Jvm.jvmHeap_get?_some_lt harr
  have hltL : lazyAddr < jh.objects.size := Jvm.jvmHeap_get?_some_lt hlazy
  have hltT : typeSerAddr < jh.objects.size := Jvm.jvmHeap_get?_some_lt htobj
  have hfobj1 : jh1.get? floatSerAddr = some (.instance "kotlinx/serialization/internal/FloatSerializer" []) := by
    rw [Jvm.jvmHeap_get?_alloc_old jh _ hltF]; exact hfobj
  have hcompatF1 : Jvm.isArrayElemCompat shapeHooks jh1 "kotlinx/serialization/KSerializer" (.heapRef floatSerAddr) = true :=
    isArrayElemCompat_shape_floatSer hfobj1
  have hfser1 : jh1.getStatic? "kotlinx/serialization/internal/FloatSerializer" "INSTANCE" = some (.heapRef floatSerAddr) := by
    rw [jvmHeap_getStatic_alloc]; exact hfser
  let jh2 := jh1.set outAddr (.objArray "kotlinx/serialization/KSerializer" #[.heapRef floatSerAddr, .null, .null])
  have hgetOut1 : jh2.get? outAddr = some (.objArray "kotlinx/serialization/KSerializer" #[.heapRef floatSerAddr, .null, .null]) :=
    Jvm.jvmHeap_get?_set_self hgetOut0
  have hfobj2 : jh2.get? floatSerAddr = some (.instance "kotlinx/serialization/internal/FloatSerializer" []) := by
    rw [Jvm.jvmHeap_get?_set_ne jh1 _ (Nat.ne_of_lt hltF)]; exact hfobj1
  have hcompatF2 : Jvm.isArrayElemCompat shapeHooks jh2 "kotlinx/serialization/KSerializer" (.heapRef floatSerAddr) = true :=
    isArrayElemCompat_shape_floatSer hfobj2
  have hfser2 : jh2.getStatic? "kotlinx/serialization/internal/FloatSerializer" "INSTANCE" = some (.heapRef floatSerAddr) := by
    rw [jvmHeap_getStatic_set]; exact hfser1
  let jh3 := jh2.set outAddr (.objArray "kotlinx/serialization/KSerializer" #[.heapRef floatSerAddr, .heapRef floatSerAddr, .null])
  have hgetOut2 : jh3.get? outAddr =
      some (.objArray "kotlinx/serialization/KSerializer" #[.heapRef floatSerAddr, .heapRef floatSerAddr, .null]) :=
    Jvm.jvmHeap_get?_set_self hgetOut1
  have harr3 : jh3.get? childArrAddr = some (.objArray "kotlin/Lazy" #[.null, .null, .heapRef lazyAddr]) := by
    rw [Jvm.jvmHeap_get?_set_ne jh2 _ (Nat.ne_of_lt hltC),
        Jvm.jvmHeap_get?_set_ne jh1 _ (Nat.ne_of_lt hltC),
        Jvm.jvmHeap_get?_alloc_old jh _ hltC]
    exact harr
  have hlazy3 : jh3.get? lazyAddr = some (.instance "kotlin/Lazy" [("value", .heapRef typeSerAddr)]) := by
    rw [Jvm.jvmHeap_get?_set_ne jh2 _ (Nat.ne_of_lt hltL),
        Jvm.jvmHeap_get?_set_ne jh1 _ (Nat.ne_of_lt hltL),
        Jvm.jvmHeap_get?_alloc_old jh _ hltL]
    exact hlazy
  have htobj3 : jh3.get? typeSerAddr = some (.instance "kotlinx/serialization/KSerializer" []) := by
    rw [Jvm.jvmHeap_get?_set_ne jh2 _ (Nat.ne_of_lt hltT),
        Jvm.jvmHeap_get?_set_ne jh1 _ (Nat.ne_of_lt hltT),
        Jvm.jvmHeap_get?_alloc_old jh _ hltT]
    exact htobj
  have hcompatT3 : Jvm.isArrayElemCompat shapeHooks jh3 "kotlinx/serialization/KSerializer" (.heapRef typeSerAddr) = true := by
    simp [Jvm.isArrayElemCompat, Jvm.JvmHeap.checkInstanceOf, htobj3, Jvm.HeapObj.matchesType]
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl,
      CurrentShape_RoundRectangle__serializer_childSerializers_prog]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_access_childSerializers hcs) rfl]
    jvm_auto_step 6; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getstatic_hit shapeHooks hfser1) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (Jvm.stepInstr_aastore shapeHooks hcompatF1 hgetOut0 (by decide) (by decide)) rfl]
    jvm_auto_step 2; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getstatic_hit shapeHooks hfser2) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (Jvm.stepInstr_aastore shapeHooks hcompatF2 hgetOut1 (by decide) (by simp)) rfl]
    jvm_auto_step 4; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (Jvm.stepInstr_aaload shapeHooks harr3 (by decide) (by simp)) rfl]
    dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_lazy_getValue hlazy3 rfl) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (Jvm.stepInstr_aastore shapeHooks hcompatT3 hgetOut2 (by decide) (by simp)) rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hgetOut2

theorem currentShape_roundRectangle_serializer_serialize_equiv
    (selfVal descVal childSerVal : PVal) (encAddr valAddr : Nat)
    (sf cf : Float32) (encCls : String) (encFields : List (String × PVal))
    (jh : Jvm.JvmHeap PrefExt)
    (hne : valAddr ≠ encAddr)
    (hdesc : jh.getStatic? clsRoundRectSerializer "descriptor" = some descVal)
    (hcs : jh.getStatic? clsRoundRect "$childSerializers" = some childSerVal)
    (hnone : jh.getStatic? clsShapeTypeRoundRect "INSTANCE" = none)
    (hval : jh.get? valAddr =
      some (.instance clsRoundRect
        [("type", .ext (.shapeType .roundRectangle)), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]))
    (henc : jh.get? encAddr = some (.instance encCls encFields))
    (hdef : encFields.lookup "shouldEncodeDefault" = some (.bool false)) :
    ∃ endSt,
      Jvm.runJvmRes (shapeDispatchHooks 60) 60 CurrentShape_RoundRectangle__serializer_serialize_prog
        (initPrefJvmState [(0, selfVal), (1, .heapRef encAddr), (2, .heapRef valAddr)] jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? encAddr =
        some (.instance encCls
          (("end", descVal) :: ("f:1", .f32 cf) :: ("f:0", .f32 sf) :: ("begin", descVal) :: encFields)) := by
  let jh1 := jh.set encAddr (.instance encCls (("begin", descVal) :: encFields))
  have hcs1 : jh1.getStatic? clsRoundRect "$childSerializers" = some childSerVal := by
    rw [jvmHeap_getStatic_set]; exact hcs
  have hnone1 : jh1.getStatic? clsShapeTypeRoundRect "INSTANCE" = none := by
    rw [jvmHeap_getStatic_set]; exact hnone
  have hval1 : jh1.get? valAddr =
      some (.instance clsRoundRect
        [("type", .ext (.shapeType .roundRectangle)), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]) := by
    rw [Jvm.jvmHeap_get?_set_ne jh _ hne]; exact hval
  have henc1 : jh1.get? encAddr = some (.instance encCls (("begin", descVal) :: encFields)) :=
    Jvm.jvmHeap_get?_set_self henc
  have hdef1 : (("begin", descVal) :: encFields).lookup "shouldEncodeDefault" = some (.bool false) := by
    simpa [List.lookup] using hdef
  obtain ⟨wEnd, hwRun, hwEnc⟩ :=
    currentShape_roundRectangle_writeSelf_skipDefault_equiv valAddr encAddr sf cf descVal childSerVal
      encCls (("begin", descVal) :: encFields) jh1 hne hcs1 hnone1 hval1 henc1 hdef1
  have hwriteStep : ∀ pc rest locs,
      Jvm.stepInstr (shapeDispatchHooks 60)
        (.invokestatic clsRoundRect "write$Self$ComposeLife_preferences"
          "(Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;)V")
        ⟨pc, descVal :: .heapRef encAddr :: .heapRef valAddr :: rest, locs, jh1, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs, wEnd.jvmHeap, ()⟩) := by
    intro pc rest locs
    change (match Jvm.runJvmRes shapeHooks 60 CurrentShape_RoundRectangle_write_Self_ComposeLife_preferences_prog
        (initPrefJvmState [(0, .heapRef valAddr), (1, .heapRef encAddr), (2, descVal)] jh1) with
      | some (_, endSt) =>
        Sum.inl (some (⟨pc + 1, rest, locs, endSt.jvmHeap, ()⟩ : PState))
      | none => Sum.inr none) = _
    rw [hwRun]
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr (shapeDispatchHooks 60) rfl (by simp)
      (step_getstatic_hit (shapeDispatchHooks 60) hdesc) rfl]
    jvm_auto_step 3; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr (shapeDispatchHooks 60) rfl (by simp)
      (step_enc_begin (shapeDispatchHooks 60) (fun _ => rfl) henc) rfl]
    jvm_auto_step 4; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr (shapeDispatchHooks 60) rfl (by simp)
      (hwriteStep _ _ _) rfl]
    jvm_auto_step 2; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr (shapeDispatchHooks 60) rfl (by simp)
      (step_enc_end (shapeDispatchHooks 60) (fun _ => rfl) hwEnc) rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hwEnc

theorem currentShape_roundRectangle_serializer_serialize_1_equiv
    (selfVal descVal childSerVal : PVal) (encAddr valAddr : Nat)
    (sf cf : Float32) (encCls : String) (encFields : List (String × PVal))
    (jh : Jvm.JvmHeap PrefExt)
    (hne : valAddr ≠ encAddr)
    (hdesc : jh.getStatic? clsRoundRectSerializer "descriptor" = some descVal)
    (hcs : jh.getStatic? clsRoundRect "$childSerializers" = some childSerVal)
    (hnone : jh.getStatic? clsShapeTypeRoundRect "INSTANCE" = none)
    (hval : jh.get? valAddr =
      some (.instance clsRoundRect
        [("type", .ext (.shapeType .roundRectangle)), ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]))
    (henc : jh.get? encAddr = some (.instance encCls encFields))
    (hdef : encFields.lookup "shouldEncodeDefault" = some (.bool false)) :
    ∃ endSt,
      Jvm.runJvmRes (shapeDispatchHooks2 60) 15 CurrentShape_RoundRectangle__serializer_serialize_1_prog
        (initPrefJvmState [(0, selfVal), (1, .heapRef encAddr), (2, .heapRef valAddr)] jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? encAddr =
        some (.instance encCls
          (("end", descVal) :: ("f:1", .f32 cf) :: ("f:0", .f32 sf) :: ("begin", descVal) :: encFields)) := by
  obtain ⟨sEnd, hsRun, hsEnc⟩ :=
    currentShape_roundRectangle_serializer_serialize_equiv selfVal descVal childSerVal encAddr valAddr
      sf cf encCls encFields jh hne hdesc hcs hnone hval henc hdef
  have hbridge : ∀ pc rest locs,
      Jvm.stepInstr (shapeDispatchHooks2 60)
        (.invokevirtual clsRoundRectSerializer "serialize"
          "(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle;)V")
        ⟨pc, .heapRef valAddr :: .heapRef encAddr :: selfVal :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs, sEnd.jvmHeap, ()⟩) := by
    intro pc rest locs
    change (match Jvm.runJvmRes (shapeDispatchHooks 60) 60 CurrentShape_RoundRectangle__serializer_serialize_prog
        (initPrefJvmState [(0, selfVal), (1, .heapRef encAddr), (2, .heapRef valAddr)] jh) with
      | some (_, endSt) =>
        Sum.inl (some (⟨pc + 1, rest, locs, endSt.jvmHeap, ()⟩ : PState))
      | none => Sum.inr none) = _
    rw [hsRun]
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr (shapeDispatchHooks2 60) rfl (by simp)
      (step_checkcast_instance (shapeDispatchHooks2 60) hval (by decide)) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr (shapeDispatchHooks2 60) rfl (by simp)
      (hbridge _ _ _) rfl]
    jvm_auto_step
  · exact hsEnc

theorem currentShape_roundRectangle_serializer_deserialize_seq_equiv
    (selfVal descVal : PVal) (decAddr arrAddr lazyAddr serAddr : Nat)
    (sf cf : Float32) (decCls : String) (decFields : List (String × PVal))
    (jh : Jvm.JvmHeap PrefExt)
    (hneAD : arrAddr ≠ decAddr) (hneLD : lazyAddr ≠ decAddr) (hneSD : serAddr ≠ decAddr)
    (hdesc : jh.getStatic? clsRoundRectSerializer "descriptor" = some descVal)
    (hcs : jh.getStatic? clsRoundRect "$childSerializers" = some (.heapRef arrAddr))
    (harr : jh.get? arrAddr = some (.objArray "kotlin/Lazy" #[.null, .null, .heapRef lazyAddr]))
    (hlazy : jh.get? lazyAddr = some (.instance "kotlin/Lazy" [("value", .heapRef serAddr)]))
    (hser : jh.get? serAddr = some (.instance "kotlinx/serialization/KSerializer" []))
    (hdec : jh.get? decAddr = some (.instance decCls decFields))
    (hseq : decFields.lookup "decodeSeq" = some (.bool true))
    (hf0 : decFields.lookup "f:0" = some (.f32 sf))
    (hf1 : decFields.lookup "f:1" = some (.f32 cf))
    (hs2 : decFields.lookup "s:2" = some (.ext (.shapeType .roundRectangle))) :
    let outAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 80 CurrentShape_RoundRectangle__serializer_deserialize_prog
        (initPrefJvmState [(0, selfVal), (1, .heapRef decAddr)] jh) =
        some (.heapRef outAddr, endSt) ∧
      endSt.jvmHeap.get? outAddr =
        some (.instance clsRoundRect
          [("type", .ext (.shapeType .roundRectangle)),
           ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]) := by
  dsimp only
  let outAddr := jh.objects.size
  obtain ⟨jh1, hjh1⟩ : ∃ jh1,
      jh.set decAddr (.instance decCls (("begin", descVal) :: decFields)) = jh1 := ⟨_, rfl⟩
  have hcs1 : jh1.getStatic? clsRoundRect "$childSerializers" = some (.heapRef arrAddr) := by
    rw [← hjh1, jvmHeap_getStatic_set]; exact hcs
  have hdec1 : jh1.get? decAddr = some (.instance decCls (("begin", descVal) :: decFields)) := by
    rw [← hjh1]; exact Jvm.jvmHeap_get?_set_self hdec
  have harr1 : jh1.get? arrAddr = some (.objArray "kotlin/Lazy" #[.null, .null, .heapRef lazyAddr]) := by
    rw [← hjh1, Jvm.jvmHeap_get?_set_ne jh _ hneAD]; exact harr
  have hlazy1 : jh1.get? lazyAddr = some (.instance "kotlin/Lazy" [("value", .heapRef serAddr)]) := by
    rw [← hjh1, Jvm.jvmHeap_get?_set_ne jh _ hneLD]; exact hlazy
  have hser1 : jh1.get? serAddr = some (.instance "kotlinx/serialization/KSerializer" []) := by
    rw [← hjh1, Jvm.jvmHeap_get?_set_ne jh _ hneSD]; exact hser
  have hsz1 : jh1.objects.size = outAddr := by rw [← hjh1, jvmHeap_set_size]
  have hseq1 : (("begin", descVal) :: decFields).lookup "decodeSeq" = some (.bool true) := by
    simpa [List.lookup] using hseq
  have hf0_1 : (("begin", descVal) :: decFields).lookup "f:0" = some (.f32 sf) := by
    simpa [List.lookup] using hf0
  have hf1_1 : (("begin", descVal) :: decFields).lookup "f:1" = some (.f32 cf) := by
    simpa [List.lookup] using hf1
  have hs2_1 : (("begin", descVal) :: decFields).lookup "s:2" = some (.ext (.shapeType .roundRectangle)) := by
    simpa [List.lookup] using hs2
  obtain ⟨jh2, hjh2⟩ : ∃ jh2,
      jh1.set decAddr (.instance decCls (("end", descVal) :: ("begin", descVal) :: decFields)) = jh2 := ⟨_, rfl⟩
  have hsz2 : jh2.objects.size = outAddr := by rw [← hjh2, jvmHeap_set_size, hsz1]
  obtain ⟨jh3, hjh3⟩ : ∃ jh3,
      (⟨jh2.objects.push (.instance clsRoundRect []), jh2.statics⟩ : Jvm.JvmHeap PrefExt) = jh3 := ⟨_, rfl⟩
  have hgetOut : jh3.get? outAddr = some (.instance clsRoundRect []) := by
    rw [← hjh3, ← hsz2]; exact Jvm.jvmHeap_get?_alloc_self jh2 (.instance clsRoundRect [])
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getstatic_hit shapeHooks hdesc) rfl]
    jvm_auto_step 13; simp +decide only [setLocal, ↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_dec_begin hdec) rfl]
    rw [hjh1]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_access_childSerializers hcs1) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_dec_seq hdec1 hseq1) rfl]
    jvm_auto_step 4; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_dec_float (idx := 0) hdec1 hf0_1) rfl]
    jvm_auto_step 8; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_dec_float (idx := 1) hdec1 hf1_1) rfl]
    jvm_auto_step 10; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (Jvm.stepInstr_aaload shapeHooks harr1 (by decide) (by simp)) rfl]
    dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_lazy_getValue hlazy1 rfl) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_checkcast_instance shapeHooks hser1 (by decide)) rfl]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_dec_serializable (idx := 2) hdec1 hs2_1) rfl]
    jvm_auto_step 9; simp +decide only [setLocal, ↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_dec_end hdec1) rfl]
    rw [hjh2]
    jvm_auto_step 7; dsimp only; rw [hsz2, hjh3]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_rr_serInit (seen := 7) hgetOut (by decide)) rfl]
    jvm_auto_step
  · rw [Jvm.jvmHeap_get?_set_self hgetOut]
    simp +decide only [setLocal, ↓reduceIte]

theorem currentShape_roundRectangle_serializer_deserialize_loop_equiv
    (selfVal descVal childSerVal : PVal) (decAddr : Nat)
    (sf cf : Float32) (decCls : String) (decFields : List (String × PVal))
    (jh : Jvm.JvmHeap PrefExt)
    (hdesc : jh.getStatic? clsRoundRectSerializer "descriptor" = some descVal)
    (hcs : jh.getStatic? clsRoundRect "$childSerializers" = some childSerVal)
    (hdec : jh.get? decAddr = some (.instance decCls decFields))
    (hseq : decFields.lookup "decodeSeq" = some (.bool false))
    (hpos0 : decFields.lookup "idxPos" = some (.i32 0))
    (hidx0 : decFields.lookup "idx:0" = some (.i32 0))
    (hidx1 : decFields.lookup "idx:1" = some (.i32 1))
    (hidx2 : decFields.lookup "idx:2" = some (.i32 0xFFFFFFFF))
    (hf0 : decFields.lookup "f:0" = some (.f32 sf))
    (hf1 : decFields.lookup "f:1" = some (.f32 cf)) :
    let outAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 100 CurrentShape_RoundRectangle__serializer_deserialize_prog
        (initPrefJvmState [(0, selfVal), (1, .heapRef decAddr)] jh) =
        some (.heapRef outAddr, endSt) ∧
      endSt.jvmHeap.get? outAddr =
        some (.instance clsRoundRect
          [("type", .ext (.shapeType .roundRectangle)),
           ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]) := by
  dsimp only
  let outAddr := jh.objects.size
  let fs1 := ("begin", descVal) :: decFields
  obtain ⟨jh1, hjh1⟩ : ∃ jh1, jh.set decAddr (.instance decCls fs1) = jh1 := ⟨_, rfl⟩
  have hcs1 : jh1.getStatic? clsRoundRect "$childSerializers" = some childSerVal := by
    rw [← hjh1, jvmHeap_getStatic_set]; exact hcs
  have hdec1 : jh1.get? decAddr = some (.instance decCls fs1) := by
    rw [← hjh1]; exact Jvm.jvmHeap_get?_set_self hdec
  have hsz1 : jh1.objects.size = outAddr := by rw [← hjh1, jvmHeap_set_size]
  have hseq1 : fs1.lookup "decodeSeq" = some (.bool false) := by simpa [fs1, List.lookup] using hseq
  have hpos1 : fs1.lookup "idxPos" = some (.i32 0) := by simpa [fs1, List.lookup] using hpos0
  have hidx0_1 : fs1.lookup "idx:0" = some (.i32 0) := by simpa [fs1, List.lookup] using hidx0
  let fs2 := ("idxPos", .i32 1) :: fs1
  obtain ⟨jh2, hjh2⟩ : ∃ jh2, jh1.set decAddr (.instance decCls fs2) = jh2 := ⟨_, rfl⟩
  have hdec2 : jh2.get? decAddr = some (.instance decCls fs2) := by
    rw [← hjh2]; exact Jvm.jvmHeap_get?_set_self hdec1
  have hsz2 : jh2.objects.size = outAddr := by rw [← hjh2, jvmHeap_set_size, hsz1]
  have hf0_2 : fs2.lookup "f:0" = some (.f32 sf) := by simpa [fs2, fs1, List.lookup] using hf0
  have hidx1_2 : fs2.lookup "idx:1" = some (.i32 1) := by simpa [fs2, fs1, List.lookup] using hidx1
  let fs3 := ("idxPos", .i32 2) :: fs2
  obtain ⟨jh3, hjh3⟩ : ∃ jh3, jh2.set decAddr (.instance decCls fs3) = jh3 := ⟨_, rfl⟩
  have hdec3 : jh3.get? decAddr = some (.instance decCls fs3) := by
    rw [← hjh3]; exact Jvm.jvmHeap_get?_set_self hdec2
  have hsz3 : jh3.objects.size = outAddr := by rw [← hjh3, jvmHeap_set_size, hsz2]
  have hf1_3 : fs3.lookup "f:1" = some (.f32 cf) := by simpa [fs3, fs2, fs1, List.lookup] using hf1
  have hidx2_3 : fs3.lookup "idx:2" = some (.i32 0xFFFFFFFF) := by
    simpa [fs3, fs2, fs1, List.lookup] using hidx2
  let fs4 := ("idxPos", .i32 3) :: fs3
  obtain ⟨jh4, hjh4⟩ : ∃ jh4, jh3.set decAddr (.instance decCls fs4) = jh4 := ⟨_, rfl⟩
  have hdec4 : jh4.get? decAddr = some (.instance decCls fs4) := by
    rw [← hjh4]; exact Jvm.jvmHeap_get?_set_self hdec3
  have hsz4 : jh4.objects.size = outAddr := by rw [← hjh4, jvmHeap_set_size, hsz3]
  obtain ⟨jh5, hjh5⟩ : ∃ jh5, jh4.set decAddr (.instance decCls (("end", descVal) :: fs4)) = jh5 := ⟨_, rfl⟩
  have hsz5 : jh5.objects.size = outAddr := by rw [← hjh5, jvmHeap_set_size, hsz4]
  obtain ⟨jh6, hjh6⟩ : ∃ jh6,
      (⟨jh5.objects.push (.instance clsRoundRect []), jh5.statics⟩ : Jvm.JvmHeap PrefExt) = jh6 := ⟨_, rfl⟩
  have hgetOut : jh6.get? outAddr = some (.instance clsRoundRect []) := by
    rw [← hjh6, ← hsz5]; exact Jvm.jvmHeap_get?_alloc_self jh5 (.instance clsRoundRect [])
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getstatic_hit shapeHooks hdesc) rfl]
    jvm_auto_step 13; simp +decide only [setLocal, ↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_dec_begin hdec) rfl]
    rw [hjh1]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_access_childSerializers hcs1) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_dec_seq hdec1 hseq1) rfl]
    jvm_auto_step 5; dsimp only
    -- Iteration 1: index 0 (sizeFraction)
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_dec_elemIdx hdec1 hpos1 hidx0_1) rfl]
    rw [show (0 : UInt32) + 1 = 1 from rfl, hjh2]
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_dec_float (idx := 0) hdec2 hf0_2) rfl]
    jvm_auto_step 5; dsimp only
    rw [runJvmResFast_goto shapeHooks]
    jvm_auto_step 4; dsimp only
    -- Iteration 2: index 1 (cornerFraction)
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_dec_elemIdx hdec2 rfl hidx1_2) rfl]
    rw [show (1 : UInt32) + 1 = 2 from rfl, hjh3]
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_dec_float (idx := 1) hdec3 hf1_3) rfl]
    jvm_auto_step 5; dsimp only
    rw [runJvmResFast_goto shapeHooks]
    jvm_auto_step 4; dsimp only
    -- Iteration 3: index -1 (DECODE_DONE)
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_dec_elemIdx hdec3 rfl hidx2_3) rfl]
    rw [show (2 : UInt32) + 1 = 3 from rfl, hjh4]
    jvm_auto_step 5; dsimp only
    rw [runJvmResFast_goto shapeHooks]
    jvm_auto_step 4; simp +decide only [setLocal, ↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_dec_end hdec4) rfl]
    rw [hjh5]
    jvm_auto_step 7; dsimp only; rw [hsz5, hjh6]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_rr_serInit (seen := 3) hgetOut (by decide)) rfl]
    jvm_auto_step
  · rw [Jvm.jvmHeap_get?_set_self hgetOut]
    simp only [show ((3 : UInt32) &&& 4 == 0) = true from rfl, ↓reduceIte]

theorem currentShape_roundRectangle_serializer_deserialize_unknownField_throws
    (selfVal descVal childSerVal : PVal) (decAddr : Nat) (badIdx : UInt32)
    (decCls : String) (decFields : List (String × PVal))
    (jh : Jvm.JvmHeap PrefExt)
    (hdesc : jh.getStatic? clsRoundRectSerializer "descriptor" = some descVal)
    (hcs : jh.getStatic? clsRoundRect "$childSerializers" = some childSerVal)
    (hdec : jh.get? decAddr = some (.instance decCls decFields))
    (hseq : decFields.lookup "decodeSeq" = some (.bool false))
    (hpos0 : decFields.lookup "idxPos" = some (.i32 0))
    (hidx0 : decFields.lookup "idx:0" = some (.i32 badIdx))
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) (h1 : badIdx ≠ 1) (h2 : badIdx ≠ 2) :
    let exAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmResWithHandlers shapeHooks [] (fun _ _ => none) 60
        CurrentShape_RoundRectangle__serializer_deserialize_prog
        (initPrefJvmState [(0, selfVal), (1, .heapRef decAddr)] jh) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr =
        some (.instance clsUnknownFieldException [("index", .i32 badIdx)]) := by
  dsimp only
  let exAddr := jh.objects.size
  let fs1 := ("begin", descVal) :: decFields
  obtain ⟨jh1, hjh1⟩ : ∃ jh1, jh.set decAddr (.instance decCls fs1) = jh1 := ⟨_, rfl⟩
  have hcs1 : jh1.getStatic? clsRoundRect "$childSerializers" = some childSerVal := by
    rw [← hjh1, jvmHeap_getStatic_set]; exact hcs
  have hdec1 : jh1.get? decAddr = some (.instance decCls fs1) := by
    rw [← hjh1]; exact Jvm.jvmHeap_get?_set_self hdec
  have hsz1 : jh1.objects.size = exAddr := by rw [← hjh1, jvmHeap_set_size]
  have hseq1 : fs1.lookup "decodeSeq" = some (.bool false) := by simpa [fs1, List.lookup] using hseq
  have hpos1 : fs1.lookup "idxPos" = some (.i32 0) := by simpa [fs1, List.lookup] using hpos0
  have hidx0_1 : fs1.lookup "idx:0" = some (.i32 badIdx) := by simpa [fs1, List.lookup] using hidx0
  obtain ⟨jh2, hjh2⟩ : ∃ jh2, jh1.set decAddr (.instance decCls (("idxPos", .i32 1) :: fs1)) = jh2 := ⟨_, rfl⟩
  have hsz2 : jh2.objects.size = exAddr := by rw [← hjh2, jvmHeap_set_size, hsz1]
  obtain ⟨jh3, hjh3⟩ : ∃ jh3,
      (⟨jh2.objects.push (.instance clsUnknownFieldException []), jh2.statics⟩ : Jvm.JvmHeap PrefExt) = jh3 := ⟨_, rfl⟩
  have hgetEx : jh3.get? exAddr = some (.instance clsUnknownFieldException []) := by
    rw [← hjh3, ← hsz2]; exact Jvm.jvmHeap_get?_alloc_self jh2 (.instance clsUnknownFieldException [])
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 3; dsimp only
    rw [runWithHandlersFast_step rfl (step_getstatic_hit shapeHooks hdesc) rfl]
    jvm_auto_step 13; simp +decide only [setLocal, ↓reduceIte]
    rw [runWithHandlersFast_step rfl (step_dec_begin hdec) rfl]
    rw [hjh1]
    jvm_auto_step 1; dsimp only
    rw [runWithHandlersFast_step rfl (step_access_childSerializers hcs1) rfl]
    jvm_auto_step 2; dsimp only
    rw [runWithHandlersFast_step rfl (step_dec_seq hdec1 hseq1) rfl]
    jvm_auto_step 5; dsimp only
    rw [runWithHandlersFast_step rfl (step_dec_elemIdx hdec1 hpos1 hidx0_1) rfl]
    rw [show (0 : UInt32) + 1 = 1 from rfl, hjh2]
    jvm_auto_step 2; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [runWithHandlersFast_tableswitch (tableswitchTarget_rr_unknown badIdx hneg h0 h1 h2)]
    jvm_auto_step 3; dsimp only; rw [hsz2, hjh3]
    rw [runWithHandlersFast_step rfl (step_unknownFieldException_init hgetEx) rfl]
    rw [runWithHandlersFast_athrow_uncaught (Jvm.jvmHeap_get?_set_self hgetEx)]
  · exact Jvm.jvmHeap_get?_set_self hgetEx

theorem currentShape_roundRectangle_serializer_deserialize_1_equiv
    (selfVal descVal : PVal) (decAddr arrAddr lazyAddr serAddr : Nat)
    (sf cf : Float32) (decCls : String) (decFields : List (String × PVal))
    (jh : Jvm.JvmHeap PrefExt)
    (hneAD : arrAddr ≠ decAddr) (hneLD : lazyAddr ≠ decAddr) (hneSD : serAddr ≠ decAddr)
    (hdesc : jh.getStatic? clsRoundRectSerializer "descriptor" = some descVal)
    (hcs : jh.getStatic? clsRoundRect "$childSerializers" = some (.heapRef arrAddr))
    (harr : jh.get? arrAddr = some (.objArray "kotlin/Lazy" #[.null, .null, .heapRef lazyAddr]))
    (hlazy : jh.get? lazyAddr = some (.instance "kotlin/Lazy" [("value", .heapRef serAddr)]))
    (hser : jh.get? serAddr = some (.instance "kotlinx/serialization/KSerializer" []))
    (hdec : jh.get? decAddr = some (.instance decCls decFields))
    (hseq : decFields.lookup "decodeSeq" = some (.bool true))
    (hf0 : decFields.lookup "f:0" = some (.f32 sf))
    (hf1 : decFields.lookup "f:1" = some (.f32 cf))
    (hs2 : decFields.lookup "s:2" = some (.ext (.shapeType .roundRectangle))) :
    let outAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes (shapeDispatchHooks 80) 15 CurrentShape_RoundRectangle__serializer_deserialize_1_prog
        (initPrefJvmState [(0, selfVal), (1, .heapRef decAddr)] jh) =
        some (.heapRef outAddr, endSt) ∧
      endSt.jvmHeap.get? outAddr =
        some (.instance clsRoundRect
          [("type", .ext (.shapeType .roundRectangle)),
           ("cornerFraction", .f32 cf), ("sizeFraction", .f32 sf)]) := by
  dsimp only
  obtain ⟨dEnd, hdRun, hdObj⟩ :=
    currentShape_roundRectangle_serializer_deserialize_seq_equiv selfVal descVal decAddr arrAddr
      lazyAddr serAddr sf cf decCls decFields jh hneAD hneLD hneSD hdesc hcs harr hlazy hser hdec
      hseq hf0 hf1 hs2
  have hbridge : ∀ pc rest locs,
      Jvm.stepInstr (shapeDispatchHooks 80)
        (.invokevirtual clsRoundRectSerializer "deserialize"
          "(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle;")
        ⟨pc, .heapRef decAddr :: selfVal :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, .heapRef jh.objects.size :: rest, locs, dEnd.jvmHeap, ()⟩) := by
    intro pc rest locs
    change (match Jvm.runJvmRes shapeHooks 80 CurrentShape_RoundRectangle__serializer_deserialize_prog
        (initPrefJvmState [(0, selfVal), (1, .heapRef decAddr)] jh) with
      | some (retVal, endSt) =>
        Sum.inl (some (⟨pc + 1, retVal :: rest, locs, endSt.jvmHeap, ()⟩ : PState))
      | none => Sum.inr none) = _
    rw [hdRun]
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr (shapeDispatchHooks 80) rfl (by simp)
      (hbridge _ _ _) rfl]
    jvm_auto_step
  · exact hdObj

theorem currentShape_roundRectangle_serializer_clinit_equiv (jh : Jvm.JvmHeap PrefExt) :
    let serAddr := jh.objects.size
    let descAddr := jh.objects.size + 1
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 45 CurrentShape_RoundRectangle__serializer_clinit_prog
        (initPrefJvmState [] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsRoundRectSerializer "INSTANCE" = some (.heapRef serAddr) ∧
      endSt.jvmHeap.getStatic? clsRoundRectSerializer "descriptor" = some (.heapRef descAddr) ∧
      endSt.jvmHeap.get? descAddr =
        some (.instance clsPluginDesc
          [("elem:type", .bool true),
           ("elem:cornerFraction", .bool false),
           ("elem:sizeFraction", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.preferences.CurrentShape.RoundRectangle"),
           ("generatedSerializer", .heapRef serAddr),
           ("elementsCount", .i32 3)]) := by
  dsimp only
  let serAddr := jh.objects.size
  let descAddr := jh.objects.size + 1
  obtain ⟨jh1, hjh1⟩ : ∃ jh1,
      (⟨jh.objects.push (.instance clsRoundRectSerializer []), jh.statics⟩ : Jvm.JvmHeap PrefExt) = jh1 := ⟨_, rfl⟩
  have hgetSer1 : jh1.get? serAddr = some (.instance clsRoundRectSerializer []) := by
    rw [← hjh1]; exact Jvm.jvmHeap_get?_alloc_self jh _
  have hsz1 : jh1.objects.size = descAddr := by rw [← hjh1]; simp [descAddr]
  have hserInit : ∀ pc rest locs,
      Jvm.stepInstr shapeHooks (.invokespecial clsRoundRectSerializer "<init>" "()V")
        ⟨pc, .heapRef serAddr :: rest, locs, jh1, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs, jh1, ()⟩) := by
    intro pc rest locs
    change (if (match jh1.get? serAddr with | some (.instance c _) => c == clsRoundRectSerializer | _ => false) then
      Sum.inl (some (⟨pc + 1, rest, locs, jh1, ()⟩ : PState)) else Sum.inr none) = _
    rw [hgetSer1]; rfl
  obtain ⟨jh2, hjh2⟩ : ∃ jh2,
      jh1.setStatic clsRoundRectSerializer "INSTANCE" (.heapRef serAddr) = jh2 := ⟨_, rfl⟩
  have hsz2 : jh2.objects.size = descAddr := by rw [← hjh2, jvmHeap_setStatic_size, hsz1]
  obtain ⟨jh3, hjh3⟩ : ∃ jh3,
      (⟨jh2.objects.push (.instance clsPluginDesc []), jh2.statics⟩ : Jvm.JvmHeap PrefExt) = jh3 := ⟨_, rfl⟩
  have hgetSer3 : jh3.get? serAddr = some (.instance clsRoundRectSerializer []) := by
    have hlt : serAddr < jh2.objects.size := by omega
    rw [← hjh3]
    change (jh2.alloc (.instance clsPluginDesc [])).2.get? serAddr = _
    rw [Jvm.jvmHeap_get?_alloc_old jh2 _ hlt, ← hjh2]
    exact hgetSer1
  have hgetDesc0 : jh3.get? descAddr = some (.instance clsPluginDesc []) := by
    rw [← hjh3, ← hsz2]; exact Jvm.jvmHeap_get?_alloc_self jh2 (.instance clsPluginDesc [])
  have hinst3 : jh3.getStatic? clsRoundRectSerializer "INSTANCE" = some (.heapRef serAddr) := by
    rw [← hjh3]
    change jh2.getStatic? _ _ = _
    rw [← hjh2]; exact jvmHeap_getStatic_setStatic_same _ _ _ _
  let fs0 : List (String × PVal) :=
    [("serialName", .str "com.alexvanyo.composelife.preferences.CurrentShape.RoundRectangle"),
     ("generatedSerializer", .heapRef serAddr), ("elementsCount", .i32 3)]
  obtain ⟨jh4, hjh4⟩ : ∃ jh4, jh3.set descAddr (.instance clsPluginDesc fs0) = jh4 := ⟨_, rfl⟩
  have hgetDesc1 : jh4.get? descAddr = some (.instance clsPluginDesc fs0) := by
    rw [← hjh4]; exact Jvm.jvmHeap_get?_set_self hgetDesc0
  let fs1 := ("elem:sizeFraction", .bool false) :: fs0
  obtain ⟨jh5, hjh5⟩ : ∃ jh5, jh4.set descAddr (.instance clsPluginDesc fs1) = jh5 := ⟨_, rfl⟩
  have hgetDesc2 : jh5.get? descAddr = some (.instance clsPluginDesc fs1) := by
    rw [← hjh5]; exact Jvm.jvmHeap_get?_set_self hgetDesc1
  let fs2 := ("elem:cornerFraction", .bool false) :: fs1
  obtain ⟨jh6, hjh6⟩ : ∃ jh6, jh5.set descAddr (.instance clsPluginDesc fs2) = jh6 := ⟨_, rfl⟩
  have hgetDesc3 : jh6.get? descAddr = some (.instance clsPluginDesc fs2) := by
    rw [← hjh6]; exact Jvm.jvmHeap_get?_set_self hgetDesc2
  let fs3 := ("elem:type", .bool true) :: fs2
  obtain ⟨jh7, hjh7⟩ : ∃ jh7, jh6.set descAddr (.instance clsPluginDesc fs3) = jh7 := ⟨_, rfl⟩
  have hgetDesc4 : jh7.get? descAddr = some (.instance clsPluginDesc fs3) := by
    rw [← hjh7]; exact Jvm.jvmHeap_get?_set_self hgetDesc3
  have hinst7 : jh7.getStatic? clsRoundRectSerializer "INSTANCE" = some (.heapRef serAddr) := by
    rw [← hjh7, jvmHeap_getStatic_set, ← hjh6, jvmHeap_getStatic_set, ← hjh5, jvmHeap_getStatic_set,
      ← hjh4, jvmHeap_getStatic_set]
    exact hinst3
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 2; dsimp only; rw [hjh1]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp) (hserInit _ _ _) rfl]
    jvm_auto_step 4; simp only [nf_rrSer]; rw [hjh2, hsz2, hjh3]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getstatic_hit shapeHooks hinst3) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_checkcast_instance shapeHooks hgetSer3 (by decide)) rfl]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_pluginDesc_init hgetDesc0) rfl]
    rw [hjh4]
    jvm_auto_step 4; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_pluginDesc_addElement hgetDesc1) rfl]
    rw [show ("elem:" ++ "sizeFraction", (Jvm.JvmVal.bool ((0 : UInt32) != 0) : PVal)) :: fs0 = fs1 from rfl, hjh5]
    jvm_auto_step 3; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_pluginDesc_addElement hgetDesc2) rfl]
    rw [show ("elem:" ++ "cornerFraction", (Jvm.JvmVal.bool ((0 : UInt32) != 0) : PVal)) :: fs1 = fs2 from rfl, hjh6]
    jvm_auto_step 3; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_pluginDesc_addElement hgetDesc3) rfl]
    rw [show ("elem:" ++ "type", (Jvm.JvmVal.bool ((1 : UInt32) != 0) : PVal)) :: fs2 = fs3 from rfl, hjh7]
    jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_checkcast_instance shapeHooks hgetDesc4 (by decide)) rfl]
    jvm_auto_step
  · simp only [nf_serDesc]
    refine ⟨?_, ?_, ?_⟩
    · rw [jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide)]; exact hinst7
    · exact jvmHeap_getStatic_setStatic_same _ _ _ _
    · exact hgetDesc4

/-! ### 4. `CurrentShape$RoundRectangle$Companion` (3 methods) -/

theorem currentShape_roundRectangle_companion_init_equiv
    (selfAddr : Nat) (fields : List (String × PVal)) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsRoundRectCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShape_RoundRectangle_Companion_init_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) = some (.unit, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_object_init shapeHooks (fun _ => rfl) hget) rfl]
  jvm_auto_step

theorem currentShape_roundRectangle_companion_serializer_equiv
    (selfVal : PVal) (serAddr : Nat) (jh : Jvm.JvmHeap PrefExt)
    (hinst : jh.getStatic? clsRoundRectSerializer "INSTANCE" = some (.heapRef serAddr))
    (hser : jh.get? serAddr = some (.instance clsRoundRectSerializer [])) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShape_RoundRectangle_Companion_serializer_prog
        (initPrefJvmState [(0, selfVal)] jh) = some (.heapRef serAddr, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl,
    CurrentShape_RoundRectangle_Companion_serializer_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_getstatic_hit shapeHooks hinst) rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_checkcast_instance shapeHooks hser (by decide)) rfl]
  jvm_auto_step

theorem currentShape_roundRectangle_companion_init_1_equiv
    (selfAddr : Nat) (fields : List (String × PVal)) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsRoundRectCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShape_RoundRectangle_Companion_init_1_prog
        (initPrefJvmState [(0, .heapRef selfAddr), (1, .null)] jh) = some (.unit, endSt) := by
  have hinit0 : ∀ pc rest locs,
      Jvm.stepInstr shapeHooks (.invokespecial clsRoundRectCompanion "<init>" "()V")
        ⟨pc, .heapRef selfAddr :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs, jh, ()⟩) := by
    intro pc rest locs
    change (if (match jh.get? selfAddr with | some (.instance c _) => c == clsRoundRectCompanion | _ => false) then
      Sum.inl (some (⟨pc + 1, rest, locs, jh, ()⟩ : PState)) else Sum.inr none) = _
    rw [hget]; rfl
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp) (hinit0 _ _ _) rfl]
  jvm_auto_step

/-! ### 5. `CurrentShapeType` (1 method) -/

theorem currentShapeType_clinit_equiv (compVal : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hinst : jh.getStatic? clsCurrentShapeTypeCompanion "$$INSTANCE" = some compVal) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShapeType_clinit_prog (initPrefJvmState [] jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsCurrentShapeType "Companion" = some compVal := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl, CurrentShapeType_clinit_prog]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getstatic_hit shapeHooks hinst) rfl]
    jvm_auto_step
  · exact jvmHeap_getStatic_setStatic_same jh clsCurrentShapeType "Companion" compVal

/-! ### 6. `CurrentShapeType$RoundRectangle` (8 methods) -/

theorem currentShapeType_roundRectangle_init_equiv
    (selfAddr : Nat) (fields : List (String × PVal)) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsShapeTypeRoundRect fields)) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShapeType_RoundRectangle_init_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) = some (.unit, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_object_init shapeHooks (fun _ => rfl) hget) rfl]
  jvm_auto_step

theorem currentShapeType_roundRectangle_toString_equiv
    (selfVal : PVal) (jh : Jvm.JvmHeap PrefExt) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShapeType_RoundRectangle_toString_prog
        (initPrefJvmState [(0, selfVal)] jh) = some (.str "RoundRectangle", endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step

theorem currentShapeType_roundRectangle_hashCode_equiv
    (selfVal : PVal) (jh : Jvm.JvmHeap PrefExt) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 10 CurrentShapeType_RoundRectangle_hashCode_prog
        (initPrefJvmState [(0, selfVal)] jh) = some (.i32 102505623, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step

theorem currentShapeType_roundRectangle_equals_refl
    (selfAddr : Nat) (jh : Jvm.JvmHeap PrefExt) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 15 CurrentShapeType_RoundRectangle_equals_prog
        (initPrefJvmState [(0, .heapRef selfAddr), (1, .heapRef selfAddr)] jh) =
        some (.i32 1, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 2; dsimp only [setLocal]; simp only [↓reduceIte]
  rw [runJvmResFast_if_acmpne_fallthrough shapeHooks (by simp [Jvm.JvmVal.refEq?])]
  jvm_auto_step

theorem currentShapeType_roundRectangle_equals_otherInstance
    (aAddr bAddr : Nat) (fields : List (String × PVal)) (jh : Jvm.JvmHeap PrefExt)
    (hne : aAddr ≠ bAddr)
    (hb : jh.get? bAddr = some (.instance clsShapeTypeRoundRect fields)) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 20 CurrentShapeType_RoundRectangle_equals_prog
        (initPrefJvmState [(0, .heapRef aAddr), (1, .heapRef bAddr)] jh) =
        some (.i32 1, endSt) := by
  have hneBeq : (aAddr == bAddr) = false := beq_false_of_ne hne
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 2; dsimp only [setLocal]; simp only [↓reduceIte]
  rw [runJvmResFast_if_acmpne_branch shapeHooks (by simp [Jvm.JvmVal.refEq?, hneBeq])]
  jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_instanceof_instance shapeHooks (b := true) hb (by decide)) rfl]
  jvm_auto_step 2; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_checkcast_instance shapeHooks hb (by decide)) rfl]
  jvm_auto_step

theorem currentShapeType_roundRectangle_equals_null
    (selfAddr : Nat) (jh : Jvm.JvmHeap PrefExt) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 15 CurrentShapeType_RoundRectangle_equals_prog
        (initPrefJvmState [(0, .heapRef selfAddr), (1, .null)] jh) =
        some (.i32 0, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step

theorem currentShapeType_roundRectangle_get_cachedSerializer_equiv
    (selfVal : PVal) (lazyAddr serAddr : Nat) (jh : Jvm.JvmHeap PrefExt)
    (hdel : jh.getStatic? clsShapeTypeRoundRect "$cachedSerializer$delegate" = some (.heapRef lazyAddr))
    (hlazy : jh.get? lazyAddr = some (.instance "kotlin/Lazy" [("value", .heapRef serAddr)]))
    (hser : jh.get? serAddr = some (.instance clsObjectSerializer [])) :
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 15 CurrentShapeType_RoundRectangle_get_cachedSerializer_prog
        (initPrefJvmState [(0, selfVal)] jh) = some (.heapRef serAddr, endSt) := by
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl,
    CurrentShapeType_RoundRectangle_get_cachedSerializer_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_getstatic_hit shapeHooks hdel) rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_lazy_getValue hlazy rfl) rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
    (step_checkcast_instance shapeHooks hser (by decide)) rfl]
  jvm_auto_step

theorem currentShapeType_roundRectangle_serializer_equiv
    (selfVal : PVal) (lazyAddr serAddr : Nat) (jh : Jvm.JvmHeap PrefExt)
    (hdel : jh.getStatic? clsShapeTypeRoundRect "$cachedSerializer$delegate" = some (.heapRef lazyAddr))
    (hlazy : jh.get? lazyAddr = some (.instance "kotlin/Lazy" [("value", .heapRef serAddr)]))
    (hser : jh.get? serAddr = some (.instance clsObjectSerializer [])) :
    ∃ endSt,
      Jvm.runJvmRes (shapeDispatchHooks 15) 15 CurrentShapeType_RoundRectangle_serializer_prog
        (initPrefJvmState [(0, selfVal)] jh) = some (.heapRef serAddr, endSt) := by
  obtain ⟨cEnd, hcRun⟩ :=
    currentShapeType_roundRectangle_get_cachedSerializer_equiv selfVal lazyAddr serAddr jh hdel hlazy hser
  have hcall : ∀ pc rest locs,
      Jvm.stepInstr (shapeDispatchHooks 15)
        (.invokespecial clsShapeTypeRoundRect "get$cachedSerializer" "()Lkotlinx/serialization/KSerializer;")
        ⟨pc, selfVal :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, .heapRef serAddr :: rest, locs, cEnd.jvmHeap, ()⟩) := by
    intro pc rest locs
    change (match Jvm.runJvmRes shapeHooks 15 CurrentShapeType_RoundRectangle_get_cachedSerializer_prog
        (initPrefJvmState [(0, selfVal)] jh) with
      | some (retVal, endSt) =>
        Sum.inl (some (⟨pc + 1, retVal :: rest, locs, endSt.jvmHeap, ()⟩ : PState))
      | none => Sum.inr none) = _
    rw [hcRun]
  jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr (shapeDispatchHooks 15) rfl (by simp) (hcall _ _ _) rfl]
  jvm_auto_step

theorem currentShapeType_roundRectangle_init_anonymous_equiv
    (jh : Jvm.JvmHeap PrefExt)
    (hnone : jh.getStatic? clsShapeTypeRoundRect "INSTANCE" = none) :
    let serAddr := jh.objects.size
    let annAddr := jh.objects.size + 1
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 20 CurrentShapeType_RoundRectangle__init___anonymous__prog
        (initPrefJvmState [] jh) = some (.heapRef serAddr, endSt) ∧
      endSt.jvmHeap.get? serAddr =
        some (.instance clsObjectSerializer
          [("serialName", .str "com.alexvanyo.composelife.preferences.CurrentShapeType.RoundRectangle"),
           ("objectInstance", .ext (.shapeType .roundRectangle)),
           ("classAnnotations", .heapRef annAddr)]) := by
  dsimp only
  let serAddr := jh.objects.size
  let annAddr := jh.objects.size + 1
  let jh1 := (jh.alloc (.instance clsObjectSerializer [])).2
  have hnone1 : jh1.getStatic? clsShapeTypeRoundRect "INSTANCE" = none := by
    rw [jvmHeap_getStatic_alloc]; exact hnone
  have hsz1 : jh1.objects.size = annAddr := by simp [jh1, annAddr, Jvm.JvmHeap.alloc]
  let jh2 := (jh1.alloc (.objArray "java/lang/annotation/Annotation" (Array.replicate 0 .null))).2
  have hgetSer2 : jh2.get? serAddr = some (.instance clsObjectSerializer []) := by
    have hlt : serAddr < jh1.objects.size := by omega
    rw [Jvm.jvmHeap_get?_alloc_old jh1 _ hlt]
    exact Jvm.jvmHeap_get?_alloc_self jh _
  let jh3 := jh2.set serAddr
    (.instance clsObjectSerializer
      [("serialName", .str "com.alexvanyo.composelife.preferences.CurrentShapeType.RoundRectangle"),
       ("objectInstance", .ext (.shapeType .roundRectangle)),
       ("classAnnotations", .heapRef annAddr)])
  have hgetSer3 : jh3.get? serAddr =
      some (.instance clsObjectSerializer
        [("serialName", .str "com.alexvanyo.composelife.preferences.CurrentShapeType.RoundRectangle"),
         ("objectInstance", .ext (.shapeType .roundRectangle)),
         ("classAnnotations", .heapRef annAddr)]) :=
    Jvm.jvmHeap_get?_set_self hgetSer2
  have hobjInit : ∀ pc rest locs,
      Jvm.stepInstr shapeHooks
        (.invokespecial clsObjectSerializer "<init>"
          "(Ljava/lang/String;Ljava/lang/Object;[Ljava/lang/annotation/Annotation;)V")
        ⟨pc, .heapRef annAddr :: .ext (.shapeType .roundRectangle) ::
          .str "com.alexvanyo.composelife.preferences.CurrentShapeType.RoundRectangle" ::
          .heapRef serAddr :: rest, locs, jh2, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs, jh3, ()⟩) := by
    intro pc rest locs
    change (match jh2.get? serAddr with
      | some (.instance "kotlinx/serialization/internal/ObjectSerializer" _) =>
        Sum.inl (some (⟨pc + 1, rest, locs, jh3, ()⟩ : PState))
      | _ => Sum.inr none) = _
    rw [hgetSer2]; rfl
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getstatic_shapeTypeRR_shape hnone1) rfl]
    jvm_auto_step 2; simp only [Array.size_push]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp) (hobjInit _ _ _) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_checkcast_instance shapeHooks hgetSer3 (by decide)) rfl]
    jvm_auto_step
  · exact hgetSer3

theorem currentShapeType_roundRectangle_clinit_equiv
    (pubModeVal : PVal) (jh : Jvm.JvmHeap PrefExt)
    (hpub : jh.getStatic? "kotlin/LazyThreadSafetyMode" "PUBLICATION" = some pubModeVal) :
    let instAddr := jh.objects.size
    let fnAddr := jh.objects.size + 1
    let lazyAddr := jh.objects.size + 2
    ∃ endSt,
      Jvm.runJvmRes shapeHooks 20 CurrentShapeType_RoundRectangle_clinit_prog
        (initPrefJvmState [] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsShapeTypeRoundRect "INSTANCE" = some (.heapRef instAddr) ∧
      endSt.jvmHeap.getStatic? clsShapeTypeRoundRect "$cachedSerializer$delegate" = some (.heapRef lazyAddr) ∧
      endSt.jvmHeap.get? lazyAddr =
        some (.instance "kotlin/Lazy" [("mode", pubModeVal), ("initializer", .heapRef fnAddr)]) := by
  dsimp only
  let instAddr := jh.objects.size
  let fnAddr := jh.objects.size + 1
  let lazyAddr := jh.objects.size + 2
  let jh1 := (jh.alloc (.instance clsShapeTypeRoundRect [])).2
  have hgetInst1 : jh1.get? instAddr = some (.instance clsShapeTypeRoundRect []) :=
    Jvm.jvmHeap_get?_alloc_self jh _
  have hinstInit : ∀ pc rest locs,
      Jvm.stepInstr shapeHooks (.invokespecial clsShapeTypeRoundRect "<init>" "()V")
        ⟨pc, .heapRef instAddr :: rest, locs, jh1, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs, jh1, ()⟩) := by
    intro pc rest locs
    change (if (match jh1.get? instAddr with | some (.instance c _) => c == clsShapeTypeRoundRect | _ => false) then
      Sum.inl (some (⟨pc + 1, rest, locs, jh1, ()⟩ : PState)) else Sum.inr none) = _
    rw [hgetInst1]; rfl
  let jh2 := jh1.setStatic clsShapeTypeRoundRect "INSTANCE" (.heapRef instAddr)
  have hpub2 : jh2.getStatic? "kotlin/LazyThreadSafetyMode" "PUBLICATION" = some pubModeVal := by
    simp only [jh2, jh1]
    rw [jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide), jvmHeap_getStatic_alloc]
    exact hpub
  have hsz2 : jh2.objects.size = fnAddr := by
    simp [jh2, jh1, fnAddr, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic]
  let fnObj : Jvm.HeapObj PrefExt := .instance "kotlin/jvm/functions/Function0"
    [("target", .str "REF_invokeStatic com/alexvanyo/composelife/preferences/CurrentShapeType$RoundRectangle._init_$_anonymous_:()Lkotlinx/serialization/KSerializer;")]
  let jh3 := (jh2.alloc fnObj).2
  have hsz3 : jh3.objects.size = lazyAddr := by
    simp [jh3, hsz2, lazyAddr, fnAddr, Jvm.JvmHeap.alloc]
  let lazyObj : Jvm.HeapObj PrefExt := .instance "kotlin/Lazy" [("mode", pubModeVal), ("initializer", .heapRef fnAddr)]
  let jh4 := (jh3.alloc lazyObj).2
  have hgetLazy4 : jh4.get? lazyAddr = some lazyObj := by
    simpa [hsz3] using Jvm.jvmHeap_get?_alloc_self jh3 lazyObj
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp) (hinstInit _ _ _) rfl]
    jvm_auto_step 1; simp only [nf_stRR]
    rw [Jvm.runJvmResFast_step_of_stepInstr shapeHooks rfl (by simp)
      (step_getstatic_hit shapeHooks hpub2) rfl]
    jvm_auto_step
  · have hsz1 : jh1.objects.size = fnAddr := by simp [jh1, fnAddr, Jvm.JvmHeap.alloc]
    simp only [nf_lazy, jvmHeap_setStatic_size, Array.size_push, hsz1]
    refine ⟨?_, ?_, ?_⟩
    · rw [jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide)]
      exact jvmHeap_getStatic_setStatic_same _ _ _ _
    · exact jvmHeap_getStatic_setStatic_same _ _ _ _
    · simpa [jh4, jh3, jh2, jh1, fnAddr, lazyAddr, lazyObj, Jvm.JvmHeap.setStatic, Jvm.JvmHeap.alloc,
        Jvm.JvmHeap.get?, Array.size_push] using hgetLazy4

end Preferences.KotlinJvmVerification

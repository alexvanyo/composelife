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

import Jvm
import models.ParameterizedStringModel

namespace ParameterizedString.JvmVerification

export Jvm (JvmInstr setLocal)

/-- Canonical JVM internal class names for `:parameterized-string`. -/
abbrev clsParameterizedString : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedString"

abbrev clsParameterizedStringCompanion : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedString$Companion"

abbrev clsBasicString : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedString$BasicString"

abbrev clsBasicStringCompanion : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedString$BasicString$Companion"

abbrev clsBasicStringSerializer : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedString$BasicString$$serializer"

abbrev clsParameterizedStringArg : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument"

abbrev clsParamStrArg : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$ParameterizedStringArg"

abbrev clsParamStrArgCompanion : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$ParameterizedStringArg$Companion"

abbrev clsParamStrArgSerializer : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$ParameterizedStringArg$$serializer"

abbrev clsStringArg : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$StringArg"

abbrev clsStringArgCompanion : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$StringArg$Companion"

abbrev clsStringArgSerializer : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$StringArg$$serializer"

abbrev clsIntArg : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$IntArg"

abbrev clsIntArgCompanion : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$IntArg$Companion"

abbrev clsIntArgSerializer : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$IntArg$$serializer"

abbrev clsFloatArg : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$FloatArg"

abbrev clsFloatArgCompanion : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$FloatArg$Companion"

abbrev clsFloatArgSerializer : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$FloatArg$$serializer"

abbrev clsDoubleArg : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$DoubleArg"

abbrev clsDoubleArgCompanion : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$DoubleArg$Companion"

abbrev clsDoubleArgSerializer : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$DoubleArg$$serializer"

abbrev clsCharArg : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$CharArg"

abbrev clsCharArgCompanion : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$CharArg$Companion"

abbrev clsCharArgSerializer : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$CharArg$$serializer"

/-- Domain-specific JVM extension values for `:parameterized-string`. -/
inductive PsExt where
  | boxedFloat (v : Float32)
  | boxedDouble (v : Float)
  | boxedChar (v : UInt16)
  | composeLocale (tag : String)
  | javaLocale (tag : String)
  | composer (id : Nat)
  | composerCompanion
  | composerEmpty
  | localLocale
  | resolverLambda (localeTag : String)
  | lazyLambda (target : String)
  | lazyMode (name : String)
  | lazyObj (mode : String) (target : String)
  | encoder (id : Nat)
  | compositeEncoder (id : Nat)
  | decoder (id : Nat)
  | compositeDecoder (id : Nat)
  | serialDescriptor (name : String)
  | serializerObj (name : String)
  | serializerSingleton (cls : String)
  | companionObj (cls : String)
  deriving Repr, Inhabited

/-- Structural equality on `PsExt` (using `float32DataEq`/`float64DataEq` for floating-point values). -/
def PsExt.beq : PsExt → PsExt → Bool
  | .boxedFloat a, .boxedFloat b => Model.float32DataEq a b
  | .boxedDouble a, .boxedDouble b => Model.float64DataEq a b
  | .boxedChar a, .boxedChar b => a == b
  | .composeLocale a, .composeLocale b => a == b
  | .javaLocale a, .javaLocale b => a == b
  | .composer a, .composer b => a == b
  | .composerCompanion, .composerCompanion => true
  | .composerEmpty, .composerEmpty => true
  | .localLocale, .localLocale => true
  | .resolverLambda a, .resolverLambda b => a == b
  | .lazyLambda a, .lazyLambda b => a == b
  | .lazyMode a, .lazyMode b => a == b
  | .lazyObj m1 t1, .lazyObj m2 t2 => m1 == m2 && t1 == t2
  | .encoder a, .encoder b => a == b
  | .compositeEncoder a, .compositeEncoder b => a == b
  | .decoder a, .decoder b => a == b
  | .compositeDecoder a, .compositeDecoder b => a == b
  | .serialDescriptor a, .serialDescriptor b => a == b
  | .serializerObj a, .serializerObj b => a == b
  | .serializerSingleton a, .serializerSingleton b => a == b
  | .companionObj a, .companionObj b => a == b
  | _, _ => false

/-- Recorded `kotlinx.serialization` `CompositeEncoder` calls during `write$Self`. -/
inductive EncodedElem where
  | superWriteSelf
  | beginStructure (encId : Nat) (descName : String)
  | endStructure (encId : Nat) (descName : String)
  | writeSelf (cls : String) (valAddr : Nat) (descName : String)
  | str (idx : UInt32) (v : String)
  | int (idx : UInt32) (v : UInt32)
  | float (idx : UInt32) (v : Float32)
  | double (idx : UInt32) (v : Float)
  | char (idx : UInt32) (v : UInt16)
  | serializable (idx : UInt32) (serName : String) (valAddr : Nat)
  deriving Repr, Inhabited

/-- Module heap tracking formatting, Compose slot-table state, serialization events, and oracles. -/
structure PsHeap where
  formatFn : Model.FormatFn := fun _ s _ => s
  currentLocaleTag : String := "en-US"
  traceInProgress : Bool := false
  localeChanged : Bool := true
  rememberedVal : Jvm.JvmVal PsExt := .ext .composerEmpty
  updatedRememberedVal : Option (Jvm.JvmVal PsExt) := none
  encodedElems : List EncodedElem := []
  lazyVal : String → String := fun target => target
  strHashCode : String → UInt32 := fun _ => 0
  objHashCode : Nat → UInt32 := fun _ => 0
  fmtFloat : Float32 → String := fun f => toString f
  fmtDouble : Float → String := fun d => toString d
  fmtHeapRef : Nat → String := fun a => s!"@{a}"
  refAreEqual : Nat → Nat → Bool := fun a b => a == b
  decodeSeq : Bool := true
  decodeIndices : List UInt32 := [0xFFFFFFFF]
  decodeStr : UInt32 → String := fun _ => ""
  decodeInt : UInt32 → UInt32 := fun _ => 0
  decodeFloat : UInt32 → Float32 := fun _ => 0.0
  decodeDouble : UInt32 → Float := fun _ => 0.0
  decodeChar : UInt32 → UInt16 := fun _ => 0
  decodeSerializable : UInt32 → String → Jvm.JvmVal PsExt := fun _ _ => .null
  decoderEvents : List String := []

abbrev PsVal := Jvm.JvmVal PsExt
abbrev PsState := Jvm.JvmState PsExt PsHeap

def initPsJvmState (slots : List (Nat × PsVal))
    (hp : PsHeap := {}) (jh : Jvm.JvmHeap PsExt := {}) : PsState :=
  Jvm.initJvmState slots (.i32 0) hp jh

/-- Whether `cls` is one of the 7 Companion classes created in `<clinit>`. -/
def isPsCompanionCls (cls : String) : Bool :=
  cls == clsBasicStringCompanion || cls == clsParamStrArgCompanion ||
  cls == clsStringArgCompanion || cls == clsIntArgCompanion ||
  cls == clsFloatArgCompanion || cls == clsDoubleArgCompanion ||
  cls == clsCharArgCompanion

/-- Whether `cls` is one of the 7 `$$serializer` singletons referenced in `init_1`. -/
def isPsSerializerCls (cls : String) : Bool :=
  cls == clsBasicStringSerializer || cls == clsParamStrArgSerializer ||
  cls == clsStringArgSerializer || cls == clsIntArgSerializer ||
  cls == clsFloatArgSerializer || cls == clsDoubleArgSerializer ||
  cls == clsCharArgSerializer

/-- Whether `cls` is one of the 7 `@Serializable` data classes. -/
def isPsDataCls (cls : String) : Bool :=
  cls == clsBasicString || cls == clsParamStrArg || cls == clsStringArg ||
  cls == clsIntArg || cls == clsFloatArg || cls == clsDoubleArg || cls == clsCharArg

/-- Class hierarchy subtyping for `:parameterized-string` plus standard JVM defaults. -/
def psIsSubtypeOf (subCls supCls : String) : Bool :=
  if subCls == clsBasicString && supCls == clsParameterizedString then true
  else if (subCls == clsParamStrArg || subCls == clsStringArg || subCls == clsIntArg ||
      subCls == clsFloatArg || subCls == clsDoubleArg || subCls == clsCharArg) &&
      supCls == clsParameterizedStringArg then true
  else if isPsSerializerCls subCls &&
      (supCls == "kotlinx/serialization/internal/GeneratedSerializer" ||
       supCls == "kotlinx/serialization/KSerializer" ||
       supCls == "kotlinx/serialization/SerializationStrategy" ||
       supCls == "kotlinx/serialization/DeserializationStrategy") then true
  else if subCls == "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" &&
      supCls == "kotlinx/serialization/descriptors/SerialDescriptor" then true
  else if subCls == "kotlinx/serialization/UnknownFieldException" &&
      (supCls == "kotlinx/serialization/SerializationException" ||
       supCls == "java/lang/IllegalArgumentException" ||
       supCls == "java/lang/RuntimeException" ||
       supCls == "java/lang/Exception" ||
       supCls == "java/lang/Throwable") then true
  else if subCls == "kotlinx/serialization/internal/ArrayListSerializer" &&
      (supCls == "kotlinx/serialization/KSerializer" ||
       supCls == "kotlinx/serialization/SerializationStrategy" ||
       supCls == "kotlinx/serialization/DeserializationStrategy") then true
  else if subCls == "kotlinx/serialization/KSerializer" &&
      (supCls == "kotlinx/serialization/SerializationStrategy" ||
       supCls == "kotlinx/serialization/DeserializationStrategy") then true
  else Jvm.defaultIsSubtypeOf subCls supCls

/-- Decodes a boxed/string JVM value in `resolvedArgs` into a `Model.ResolvedArg`. -/
def jvmValToResolvedArg? : PsVal → Option Model.ResolvedArg
  | .str s => some (.str s)
  | .boxedInt i => some (.int i.toInt32)
  | .ext (.boxedFloat f) => some (.float f)
  | .ext (.boxedDouble d) => some (.double d)
  | .ext (.boxedChar c) => some (.char c)
  | _ => none

/-- Decodes a list of JVM values into `List Model.ResolvedArg`, failing closed on unknown values. -/
def decodeResolvedArgs? : List PsVal → Option (List Model.ResolvedArg)
  | [] => some []
  | v :: rest =>
    match jvmValToResolvedArg? v, decodeResolvedArgs? rest with
    | some r, some rs => some (r :: rs)
    | _, _ => none

/-- Helper: `java.lang.Float.hashCode(f)` (`Float.floatToIntBits(f)`). -/
def jvmFloatHashCode (f : Float32) : UInt32 :=
  if f.isNaN then 0x7FC00000 else f.toBits

/-- Helper: `java.lang.Double.hashCode(d)` (`Long.hashCode(Double.doubleToLongBits(d))`). -/
def jvmDoubleHashCode (d : Float) : UInt32 :=
  let bits : UInt64 := if d.isNaN then 0x7FF8000000000000 else d.toBits
  (bits ^^^ (bits >>> 32)).toUInt32

/-- Non-recursive base hooks for `:parameterized-string` leaf operations. -/
def psBaseHooks : Jvm.JvmHooks PsExt PsHeap where
  beqExt := PsExt.beq
  beqRefExt a b := some (PsExt.beq a b)
  extDisjointFromHeap _ := true
  isSubtypeOf := psIsSubtypeOf
  formatConcatArgExt jh hp v :=
    match v with
    | .f32 f => some (hp.fmtFloat f)
    | .f64 d => some (hp.fmtDouble d)
    | .heapRef addr => if (jh.get? addr).isSome then some (hp.fmtHeapRef addr) else none
    | _ => none
  checkInstanceOf cls v :=
    match cls, v with
    | "androidx/compose/ui/text/intl/Locale", .ext (.composeLocale _) => true
    | "java/util/Locale", .ext (.javaLocale _) => true
    | "kotlin/jvm/functions/Function1", .ext (.resolverLambda _) => true
    | "kotlin/jvm/functions/Function0", .ext (.lazyLambda _) => true
    | "kotlin/Lazy", .ext (.lazyObj _ _) => true
    | "kotlinx/serialization/KSerializer", .ext (.serializerObj _) => true
    | "kotlinx/serialization/SerializationStrategy", .ext (.serializerObj _) => true
    | "kotlinx/serialization/DeserializationStrategy", .ext (.serializerObj _) => true
    | "kotlinx/serialization/KSerializer", .ext (.serializerSingleton _) => true
    | "kotlinx/serialization/SerializationStrategy", .ext (.serializerSingleton _) => true
    | "kotlinx/serialization/DeserializationStrategy", .ext (.serializerSingleton _) => true
    | "kotlinx/serialization/internal/GeneratedSerializer", .ext (.serializerSingleton _) => true
    | "kotlinx/serialization/descriptors/SerialDescriptor", .ext (.serialDescriptor _) => true
    | "java/lang/Float", .ext (.boxedFloat _) => true
    | "java/lang/Number", .ext (.boxedFloat _) => true
    | "java/lang/Double", .ext (.boxedDouble _) => true
    | "java/lang/Number", .ext (.boxedDouble _) => true
    | "java/lang/Character", .ext (.boxedChar _) => true
    | "java/lang/Object", .ext _ => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "androidx/compose/ui/text/intl/Locale", .ext (.composeLocale _) => some v
    | "java/util/Locale", .ext (.javaLocale _) => some v
    | "kotlin/jvm/functions/Function1", .ext (.resolverLambda _) => some v
    | "kotlin/jvm/functions/Function0", .ext (.lazyLambda _) => some v
    | "kotlin/Lazy", .ext (.lazyObj _ _) => some v
    | "kotlinx/serialization/KSerializer", .ext (.serializerObj _) => some v
    | "kotlinx/serialization/SerializationStrategy", .ext (.serializerObj _) => some v
    | "kotlinx/serialization/DeserializationStrategy", .ext (.serializerObj _) => some v
    | "kotlinx/serialization/KSerializer", .ext (.serializerSingleton _) => some v
    | "kotlinx/serialization/SerializationStrategy", .ext (.serializerSingleton _) => some v
    | "kotlinx/serialization/DeserializationStrategy", .ext (.serializerSingleton _) => some v
    | "kotlinx/serialization/internal/GeneratedSerializer", .ext (.serializerSingleton _) => some v
    | "kotlinx/serialization/descriptors/SerialDescriptor", .ext (.serialDescriptor _) => some v
    | "java/lang/Float", .ext (.boxedFloat _) => some v
    | "java/lang/Number", .ext (.boxedFloat _) => some v
    | "java/lang/Double", .ext (.boxedDouble _) => some v
    | "java/lang/Number", .ext (.boxedDouble _) => some v
    | "java/lang/Character", .ext (.boxedChar _) => some v
    | "java/lang/Object", .ext _ => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/LazyThreadSafetyMode", "PUBLICATION" => some (.ext (.lazyMode "PUBLICATION"))
    | "androidx/compose/runtime/Composer", "Companion" => some (.ext .composerCompanion)
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "Companion" =>
      some (.ext (.companionObj clsParameterizedString))
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "$stable" =>
      some (.i32 8)
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument", "Companion" =>
      some (.ext (.companionObj clsParameterizedStringArg))
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$Companion", "$$INSTANCE" =>
      some (.ext (.companionObj clsParameterizedStringArg))
    | "kotlinx/serialization/internal/StringSerializer", "INSTANCE" =>
      some (.ext (.serializerObj "kotlinx/serialization/internal/StringSerializer"))
    | "kotlinx/serialization/internal/IntSerializer", "INSTANCE" =>
      some (.ext (.serializerObj "kotlinx/serialization/internal/IntSerializer"))
    | "kotlinx/serialization/internal/FloatSerializer", "INSTANCE" =>
      some (.ext (.serializerObj "kotlinx/serialization/internal/FloatSerializer"))
    | "kotlinx/serialization/internal/DoubleSerializer", "INSTANCE" =>
      some (.ext (.serializerObj "kotlinx/serialization/internal/DoubleSerializer"))
    | "kotlinx/serialization/internal/CharSerializer", "INSTANCE" =>
      some (.ext (.serializerObj "kotlinx/serialization/internal/CharSerializer"))
    | _, "INSTANCE" =>
      if isPsSerializerCls cls then some (.ext (.serializerSingleton cls))
      else st.jvmHeap.getStatic? cls field
    | _, "descriptor" =>
      if isPsSerializerCls cls then some (.ext (.serialDescriptor cls))
      else st.jvmHeap.getStatic? cls field
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    if cls == "java/util/ArrayList" || cls == "kotlin/NoWhenBranchMatchedException" then
      .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
    else
      let (addr, h') := st.jvmHeap.alloc (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      if cls == "java/lang/Object" then
        match st.jvmHeap.get? addr with
        | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      else if isPsSerializerCls cls || cls == clsParameterizedStringCompanion || isPsCompanionCls cls then
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == cls then .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | _ => .inr none
      else .inr none
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", .null :: .heapRef addr :: rest =>
      if cls == clsParameterizedString || isPsCompanionCls cls then
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == cls || psIsSubtypeOf objCls cls then
            .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | _ => .inr none
      else .inr none
    | "<init>", "(ILkotlinx/serialization/internal/SerializationConstructorMarker;)V",
        _marker :: _seen :: .heapRef addr :: rest =>
      if cls == clsParameterizedString then
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == cls || psIsSubtypeOf objCls cls then
            .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | _ => .inr none
      else .inr none
    | "<init>", "(Lkotlinx/serialization/KSerializer;)V",
        .ext (.serializerObj inner) :: .heapRef addr :: rest =>
      if cls == "kotlinx/serialization/internal/ArrayListSerializer" then
        match st.jvmHeap.get? addr with
        | some (.instance "kotlinx/serialization/internal/ArrayListSerializer" _) =>
          let h' := st.jvmHeap.set addr
            (.instance "kotlinx/serialization/internal/ArrayListSerializer"
              [("elementSerializer", .ext (.serializerObj inner))])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _ => .inr none
      else .inr none
    | "<init>", "(Ljava/lang/String;Ljava/util/List;)V",
        argsVal :: .str valStr :: .heapRef addr :: rest =>
      if cls == clsBasicString && !argsVal.isNull then
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == clsBasicString then
            let h' := st.jvmHeap.set addr (.instance clsBasicString [("args", argsVal), ("value", .str valStr)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _ => .inr none
      else .inr none
    | "<init>", "(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;)V",
        psVal :: .heapRef addr :: rest =>
      if cls == clsParamStrArg && !psVal.isNull then
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == clsParamStrArg then
            let h' := st.jvmHeap.set addr (.instance clsParamStrArg [("value", psVal)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _ => .inr none
      else .inr none
    | "<init>", "(Ljava/lang/String;)V", .str s :: .heapRef addr :: rest =>
      if cls == clsStringArg then
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == clsStringArg then
            let h' := st.jvmHeap.set addr (.instance clsStringArg [("value", .str s)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _ => .inr none
      else .inr none
    | "<init>", "(I)V", v :: .heapRef addr :: rest =>
      if cls == clsIntArg then
        match st.jvmHeap.get? addr, v.asI32? with
        | some (.instance objCls _), some iv =>
          if objCls == clsIntArg then
            let h' := st.jvmHeap.set addr (.instance clsIntArg [("value", .i32 iv)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _ => .inr none
      else if cls == "kotlinx/serialization/UnknownFieldException" then
        match st.jvmHeap.get? addr, v.asI32? with
        | some (.instance "kotlinx/serialization/UnknownFieldException" _), some idx =>
          let h' := st.jvmHeap.set addr
            (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 idx)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _ => .inr none
      else .inr none
    | "<init>", "(F)V", v :: .heapRef addr :: rest =>
      if cls == clsFloatArg then
        match st.jvmHeap.get? addr, v.asF32? with
        | some (.instance objCls _), some fv =>
          if objCls == clsFloatArg then
            let h' := st.jvmHeap.set addr (.instance clsFloatArg [("value", .f32 fv)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _ => .inr none
      else .inr none
    | "<init>", "(D)V", v :: .heapRef addr :: rest =>
      if cls == clsDoubleArg then
        match st.jvmHeap.get? addr, v.asF64? with
        | some (.instance objCls _), some dv =>
          if objCls == clsDoubleArg then
            let h' := st.jvmHeap.set addr (.instance clsDoubleArg [("value", .f64 dv)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _ => .inr none
      else .inr none
    | "<init>", "(C)V", v :: .heapRef addr :: rest =>
      if cls == clsCharArg then
        match st.jvmHeap.get? addr, v.asI32? with
        | some (.instance objCls _), some cv =>
          if objCls == clsCharArg then
            let h' := st.jvmHeap.set addr (.instance clsCharArg [("value", .i32 (cv &&& 0xFFFF))])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _ => .inr none
      else .inr none
    | "<init>", "(Ljava/lang/String;Lkotlinx/serialization/internal/GeneratedSerializer;I)V",
        cntVal :: serVal :: .str serialName :: .heapRef addr :: rest =>
      if cls == "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" then
        match st.jvmHeap.get? addr, cntVal.asI32? with
        | some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" _), some cnt =>
          let h' := st.jvmHeap.set addr
            (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
              [("serialName", .str serialName), ("generatedSerializer", serVal), ("elementsCount", .i32 cnt)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _ => .inr none
      else .inr none
    | "typeParametersSerializers", "()[Lkotlinx/serialization/KSerializer;", _recv :: rest =>
      if cls == "kotlinx/serialization/internal/GeneratedSerializer" then
        let (arrAddr, h') := st.jvmHeap.alloc (.objArray "kotlinx/serialization/KSerializer" #[])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef arrAddr :: rest, jvmHeap := h' })
      else .inr none
    | "<init>", "(ILjava/lang/String;Ljava/util/List;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V",
        _marker :: argsVal :: .str valStr :: seenVal :: .heapRef addr :: rest =>
      if cls == clsBasicString && !argsVal.isNull then
        match st.jvmHeap.get? addr, seenVal.asI32? with
        | some (.instance objCls _), some seen =>
          if objCls == clsBasicString && (3 &&& seen) == 3 then
            let h' := st.jvmHeap.set addr (.instance clsBasicString [("args", argsVal), ("value", .str valStr)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _ => .inr none
      else .inr none
    | "<init>", "(ILcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V",
        _marker :: psVal :: seenVal :: .heapRef addr :: rest =>
      if cls == clsParamStrArg && !psVal.isNull then
        match st.jvmHeap.get? addr, seenVal.asI32? with
        | some (.instance objCls _), some seen =>
          if objCls == clsParamStrArg && (1 &&& seen) == 1 then
            let h' := st.jvmHeap.set addr (.instance clsParamStrArg [("value", psVal)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _ => .inr none
      else .inr none
    | "<init>", "(ILjava/lang/String;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V",
        _marker :: .str s :: seenVal :: .heapRef addr :: rest =>
      if cls == clsStringArg then
        match st.jvmHeap.get? addr, seenVal.asI32? with
        | some (.instance objCls _), some seen =>
          if objCls == clsStringArg && (1 &&& seen) == 1 then
            let h' := st.jvmHeap.set addr (.instance clsStringArg [("value", .str s)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _ => .inr none
      else .inr none
    | "<init>", "(IILkotlinx/serialization/internal/SerializationConstructorMarker;)V",
        _marker :: v :: seenVal :: .heapRef addr :: rest =>
      if cls == clsIntArg then
        match st.jvmHeap.get? addr, seenVal.asI32?, v.asI32? with
        | some (.instance objCls _), some seen, some iv =>
          if objCls == clsIntArg && (1 &&& seen) == 1 then
            let h' := st.jvmHeap.set addr (.instance clsIntArg [("value", .i32 iv)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _, _ => .inr none
      else .inr none
    | "<init>", "(IFLkotlinx/serialization/internal/SerializationConstructorMarker;)V",
        _marker :: v :: seenVal :: .heapRef addr :: rest =>
      if cls == clsFloatArg then
        match st.jvmHeap.get? addr, seenVal.asI32?, v.asF32? with
        | some (.instance objCls _), some seen, some fv =>
          if objCls == clsFloatArg && (1 &&& seen) == 1 then
            let h' := st.jvmHeap.set addr (.instance clsFloatArg [("value", .f32 fv)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _, _ => .inr none
      else .inr none
    | "<init>", "(IDLkotlinx/serialization/internal/SerializationConstructorMarker;)V",
        _marker :: v :: seenVal :: .heapRef addr :: rest =>
      if cls == clsDoubleArg then
        match st.jvmHeap.get? addr, seenVal.asI32?, v.asF64? with
        | some (.instance objCls _), some seen, some dv =>
          if objCls == clsDoubleArg && (1 &&& seen) == 1 then
            let h' := st.jvmHeap.set addr (.instance clsDoubleArg [("value", .f64 dv)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _, _ => .inr none
      else .inr none
    | "<init>", "(ICLkotlinx/serialization/internal/SerializationConstructorMarker;)V",
        _marker :: v :: seenVal :: .heapRef addr :: rest =>
      if cls == clsCharArg then
        match st.jvmHeap.get? addr, seenVal.asI32?, v.asI32? with
        | some (.instance objCls _), some seen, some cv =>
          if objCls == clsCharArg && (1 &&& seen) == 1 then
            let h' := st.jvmHeap.set addr (.instance clsCharArg [("value", .i32 (cv &&& 0xFFFF))])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _, _ => .inr none
      else .inr none
    | _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
        .heapRef b :: .heapRef a :: rest =>
      if (st.jvmHeap.get? a).isSome && (st.jvmHeap.get? b).isSome then
        .inl (some { st with pc := st.pc + 1, stack := .bool (st.heap.refAreEqual a b) :: rest })
      else .inr none
    | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
        .null :: .heapRef a :: rest =>
      if (st.jvmHeap.get? a).isSome then
        .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
      else .inr none
    | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
        .heapRef b :: .null :: rest =>
      if (st.jvmHeap.get? b).isSome then
        .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
      else .inr none
    | "java/lang/Integer", "hashCode", "(I)I", v :: rest =>
      match v.asI32? with
      | some iv => .inl (some { st with pc := st.pc + 1, stack := .i32 iv :: rest })
      | none => .inr none
    | "java/lang/Character", "hashCode", "(C)I", v :: rest =>
      match v.asI32? with
      | some cv => .inl (some { st with pc := st.pc + 1, stack := .i32 (cv &&& 0xFFFF) :: rest })
      | none => .inr none
    | "java/lang/Float", "hashCode", "(F)I", v :: rest =>
      match v.asF32? with
      | some fv => .inl (some { st with pc := st.pc + 1, stack := .i32 (jvmFloatHashCode fv) :: rest })
      | none => .inr none
    | "java/lang/Double", "hashCode", "(D)I", v :: rest =>
      match v.asF64? with
      | some dv => .inl (some { st with pc := st.pc + 1, stack := .i32 (jvmDoubleHashCode dv) :: rest })
      | none => .inr none
    | "java/lang/Float", "compare", "(FF)I", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some fa, some fb =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (Model.jvmFloatCompare fa fb) :: rest })
      | _, _ => .inr none
    | "java/lang/Double", "compare", "(DD)I", b :: a :: rest =>
      match a.asF64?, b.asF64? with
      | some da, some db =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (Model.jvmDoubleCompare da db) :: rest })
      | _, _ => .inr none
    | "java/lang/Float", "valueOf", "(F)Ljava/lang/Float;", v :: rest =>
      match v.asF32? with
      | some fv => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat fv) :: rest })
      | none => .inr none
    | "java/lang/Double", "valueOf", "(D)Ljava/lang/Double;", v :: rest =>
      match v.asF64? with
      | some dv => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedDouble dv) :: rest })
      | none => .inr none
    | "java/lang/Character", "valueOf", "(C)Ljava/lang/Character;", v :: rest =>
      match v.asI32? with
      | some cv =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedChar (cv &&& 0xFFFF).toUInt16) :: rest })
      | none => .inr none
    | "kotlin/collections/ArraysKt", "toList", "([Ljava/lang/Object;)Ljava/util/List;",
        .heapRef arrAddr :: rest =>
      match st.jvmHeap.get? arrAddr with
      | some (.objArray _ _) =>
        let (listAddr, h') := st.jvmHeap.alloc (.instance "java/util/List" [("arr", .heapRef arrAddr)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef listAddr :: rest, jvmHeap := h' })
      | _ => .inr none
    | "java/util/Locale", "forLanguageTag", "(Ljava/lang/String;)Ljava/util/Locale;",
        .str tag :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.javaLocale tag) :: rest })
    | "java/lang/String", "format",
        "(Ljava/util/Locale;Ljava/lang/String;[Ljava/lang/Object;)Ljava/lang/String;",
        .heapRef arrAddr :: .str pattern :: .ext (.javaLocale tag) :: rest =>
      match st.jvmHeap.get? arrAddr with
      | some (.objArray _ elems) =>
        match decodeResolvedArgs? elems.toList with
        | some resolved =>
          .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.formatFn tag pattern resolved) :: rest })
        | none => .inr none
      | _ => .inr none
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart",
        "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V",
        .str _ :: _key :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd",
        "(Landroidx/compose/runtime/Composer;)V",
        .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.traceInProgress :: rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventStart", "(IIILjava/lang/String;)V",
        .str _ :: _d2 :: _d1 :: _key :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventEnd", "()V", rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/ui/platform/CompositionLocalsKt", "getLocalLocale",
        "()Landroidx/compose/runtime/CompositionLocal;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .localLocale :: rest })
    | "kotlin/LazyKt", "lazy",
        "(Lkotlin/LazyThreadSafetyMode;Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
        .ext (.lazyLambda target) :: .ext (.lazyMode mode) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lazyObj mode target) :: rest })
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "write$Self",
        "(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Lkotlinx/serialization/encoding/CompositeEncoder;Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        .ext (.serialDescriptor _) :: .ext (.compositeEncoder _) :: .heapRef psAddr :: rest =>
      match st.jvmHeap.get? psAddr with
      | some (.instance objCls _) =>
        if objCls == clsParameterizedString || psIsSubtypeOf objCls clsParameterizedString then
          let hp' := { st.heap with encodedElems := .superWriteSelf :: st.heap.encodedElems }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        else .inr none
      | _ => .inr none
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString",
        "access$get$cachedSerializer$delegate$cp", "()Lkotlin/Lazy;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lazyObj "PUBLICATION" clsParameterizedString) :: rest })
    | _, "access$get$childSerializers$cp", "()[Lkotlin/Lazy;", rest =>
      if cls == clsBasicString || cls == clsParamStrArg then
        match st.jvmHeap.getStatic? cls "$childSerializers" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      else .inr none
    | _, "write$Self$ComposeLife_parameterized_string", _,
        .ext (.serialDescriptor descName) :: .ext (.compositeEncoder _) :: .heapRef valAddr :: rest =>
      if isPsDataCls cls then
        match st.jvmHeap.get? valAddr with
        | some (.instance objCls _) =>
          if objCls == cls then
            let hp' := { st.heap with encodedElems := .writeSelf cls valAddr descName :: st.heap.encodedElems }
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
          else .inr none
        | _ => .inr none
      else .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/String", "hashCode", "()I", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.strHashCode s) :: rest })
    | "java/lang/Object", "hashCode", "()I", .heapRef addr :: rest =>
      if (st.jvmHeap.get? addr).isSome then
        .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.objHashCode addr) :: rest })
      else .inr none
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "hashCode", "()I",
        .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if objCls == clsParameterizedString || psIsSubtypeOf objCls clsParameterizedString then
          .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.objHashCode addr) :: rest })
        else .inr none
      | _ => .inr none
    | "androidx/compose/ui/text/intl/Locale", "toLanguageTag", "()Ljava/lang/String;",
        .ext (.composeLocale tag) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str tag :: rest })
    | "androidx/compose/runtime/Composer$Companion", "getEmpty", "()Ljava/lang/Object;",
        .ext .composerCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString$Companion",
        "serializer", "()Lkotlinx/serialization/KSerializer;",
        .ext (.companionObj _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.serializerObj clsParameterizedString) :: rest })
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$Companion",
        "serializer", "()Lkotlinx/serialization/KSerializer;",
        .ext (.companionObj _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.serializerObj clsParameterizedStringArg) :: rest })
    | _, "getDescriptor", "()Lkotlinx/serialization/descriptors/SerialDescriptor;",
        .ext (.serializerSingleton serCls) :: rest =>
      if serCls == cls && isPsSerializerCls cls then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.serialDescriptor cls) :: rest })
      else .inr none
    | _, "getArgs$ComposeLife_parameterized_string", "()Ljava/util/List;", .heapRef addr :: rest =>
      if cls == clsParameterizedString || cls == clsBasicString then
        match st.jvmHeap.get? addr with
        | some (.instance objCls fields) =>
          if objCls == clsBasicString then
            match (fields.find? (fun (f, _) => f == "args")).map Prod.snd with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          else .inr none
        | _ => .inr none
      else .inr none
    | _, "getValue", _, .heapRef addr :: rest =>
      if cls == clsBasicString || cls == clsParamStrArg || cls == clsStringArg ||
          cls == clsIntArg || cls == clsFloatArg || cls == clsDoubleArg || cls == clsCharArg then
        match st.jvmHeap.get? addr with
        | some (.instance objCls fields) =>
          if objCls == cls then
            match (fields.find? (fun (f, _) => f == "value")).map Prod.snd with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          else .inr none
        | _ => .inr none
      else .inr none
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
    | "java/util/Collection", "toArray", "([Ljava/lang/Object;)[Ljava/lang/Object;",
        .heapRef tmplAddr :: .heapRef colAddr :: rest =>
      match Jvm.extractListArray? st.jvmHeap colAddr, st.jvmHeap.get? tmplAddr with
      | some elems, some (.objArray elemCls _) =>
        let (newAddr, h') := st.jvmHeap.alloc (.objArray elemCls elems)
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "androidx/compose/runtime/Composer", "consume",
        "(Landroidx/compose/runtime/CompositionLocal;)Ljava/lang/Object;",
        .ext .localLocale :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.composeLocale st.heap.currentLocaleTag) :: rest })
    | "androidx/compose/runtime/Composer", "changed", "(Ljava/lang/Object;)Z",
        .ext (.composeLocale _) :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.localeChanged :: rest })
    | "androidx/compose/runtime/Composer", "rememberedValue", "()Ljava/lang/Object;",
        .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.rememberedVal :: rest })
    | "androidx/compose/runtime/Composer", "updateRememberedValue", "(Ljava/lang/Object;)V",
        v :: .ext (.composer _) :: rest =>
      let hp' := { st.heap with updatedRememberedVal := some v }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "kotlin/Lazy", "getValue", "()Ljava/lang/Object;",
        .ext (.lazyObj _ target) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.serializerObj (st.heap.lazyVal target)) :: rest })
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeStringElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILjava/lang/String;)V",
        .str s :: idx :: .ext (.serialDescriptor _) :: .ext (.compositeEncoder _) :: rest =>
      match idx.asI32? with
      | some i =>
        let hp' := { st.heap with encodedElems := .str i s :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeIntElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;II)V",
        v :: idx :: .ext (.serialDescriptor _) :: .ext (.compositeEncoder _) :: rest =>
      match idx.asI32?, v.asI32? with
      | some i, some iv =>
        let hp' := { st.heap with encodedElems := .int i iv :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeFloatElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;IF)V",
        v :: idx :: .ext (.serialDescriptor _) :: .ext (.compositeEncoder _) :: rest =>
      match idx.asI32?, v.asF32? with
      | some i, some fv =>
        let hp' := { st.heap with encodedElems := .float i fv :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeDoubleElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ID)V",
        v :: idx :: .ext (.serialDescriptor _) :: .ext (.compositeEncoder _) :: rest =>
      match idx.asI32?, v.asF64? with
      | some i, some dv =>
        let hp' := { st.heap with encodedElems := .double i dv :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeCharElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;IC)V",
        v :: idx :: .ext (.serialDescriptor _) :: .ext (.compositeEncoder _) :: rest =>
      match idx.asI32?, v.asI32? with
      | some i, some cv =>
        let hp' := { st.heap with encodedElems := .char i (cv &&& 0xFFFF).toUInt16 :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder", "encodeSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/SerializationStrategy;Ljava/lang/Object;)V",
        .heapRef valAddr :: .ext (.serializerObj serName) :: idx :: .ext (.serialDescriptor _) ::
          .ext (.compositeEncoder _) :: rest =>
      match idx.asI32? with
      | some i =>
        let hp' := { st.heap with encodedElems := .serializable i serName valAddr :: st.heap.encodedElems }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "kotlinx/serialization/encoding/Encoder", "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeEncoder;",
        .ext (.serialDescriptor descName) :: .ext (.encoder encId) :: rest =>
      let hp' := { st.heap with encodedElems := .beginStructure encId descName :: st.heap.encodedElems }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.compositeEncoder encId) :: rest, heap := hp' })
    | "kotlinx/serialization/encoding/CompositeEncoder", "endStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        .ext (.serialDescriptor descName) :: .ext (.compositeEncoder encId) :: rest =>
      let hp' := { st.heap with encodedElems := .endStructure encId descName :: st.heap.encodedElems }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "kotlinx/serialization/encoding/Decoder", "beginStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/encoding/CompositeDecoder;",
        .ext (.serialDescriptor descName) :: .ext (.decoder decId) :: rest =>
      let hp' := { st.heap with decoderEvents := ("begin:" ++ descName) :: st.heap.decoderEvents }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.compositeDecoder decId) :: rest, heap := hp' })
    | "kotlinx/serialization/encoding/CompositeDecoder", "endStructure",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)V",
        .ext (.serialDescriptor descName) :: .ext (.compositeDecoder _) :: rest =>
      let hp' := { st.heap with decoderEvents := ("end:" ++ descName) :: st.heap.decoderEvents }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeSequentially", "()Z",
        .ext (.compositeDecoder _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.decodeSeq :: rest })
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeElementIndex",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;)I",
        .ext (.serialDescriptor _) :: .ext (.compositeDecoder _) :: rest =>
      match st.heap.decodeIndices with
      | idx :: tail =>
        let hp' := { st.heap with decodeIndices := tail }
        .inl (some { st with pc := st.pc + 1, stack := .i32 idx :: rest, heap := hp' })
      | [] =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0xFFFFFFFF :: rest })
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeStringElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;I)Ljava/lang/String;",
        idxVal :: .ext (.serialDescriptor _) :: .ext (.compositeDecoder _) :: rest =>
      match idxVal.asI32? with
      | some idx =>
        .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.decodeStr idx) :: rest })
      | none => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeIntElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;I)I",
        idxVal :: .ext (.serialDescriptor _) :: .ext (.compositeDecoder _) :: rest =>
      match idxVal.asI32? with
      | some idx =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.decodeInt idx) :: rest })
      | none => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeFloatElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;I)F",
        idxVal :: .ext (.serialDescriptor _) :: .ext (.compositeDecoder _) :: rest =>
      match idxVal.asI32? with
      | some idx =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (st.heap.decodeFloat idx) :: rest })
      | none => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeDoubleElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;I)D",
        idxVal :: .ext (.serialDescriptor _) :: .ext (.compositeDecoder _) :: rest =>
      match idxVal.asI32? with
      | some idx =>
        .inl (some { st with pc := st.pc + 1, stack := .f64 (st.heap.decodeDouble idx) :: rest })
      | none => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeCharElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;I)C",
        idxVal :: .ext (.serialDescriptor _) :: .ext (.compositeDecoder _) :: rest =>
      match idxVal.asI32? with
      | some idx =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.decodeChar idx).toUInt32 :: rest })
      | none => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder", "decodeSerializableElement",
        "(Lkotlinx/serialization/descriptors/SerialDescriptor;ILkotlinx/serialization/DeserializationStrategy;Ljava/lang/Object;)Ljava/lang/Object;",
        _prev :: .ext (.serializerObj serName) :: idxVal :: .ext (.serialDescriptor _) ::
          .ext (.compositeDecoder _) :: rest =>
      match idxVal.asI32? with
      | some idx =>
        .inl (some { st with pc := st.pc + 1, stack := st.heap.decodeSerializable idx serName :: rest })
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeDynamic st bsm name desc :=
    match bsm, desc, st.stack with
    | "LambdaMetafactory", "(Landroidx/compose/ui/text/intl/Locale;)Lkotlin/jvm/functions/Function1;",
        .ext (.composeLocale tag) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.resolverLambda tag) :: rest })
    | "LambdaMetafactory", "()Lkotlin/jvm/functions/Function0;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lazyLambda name) :: rest })
    | _, _, _ => .inr none

/-- Non-recursive base dispatch extending `psBaseHooks` with lifted `copy` dispatch for `copy$default`. -/
def mkPsCopyHooks (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Jvm.JvmHooks PsExt PsHeap :=
  { psBaseHooks with
    stepInvokeVirtual := fun st cls method desc =>
      match method, st.stack with
      | "copy", arg2 :: arg1 :: .heapRef recvAddr :: rest =>
        if cls == clsBasicString then
          match st.jvmHeap.get? recvAddr, resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
          | some (.instance objCls _), some prog =>
            if objCls == clsBasicString then
              match Jvm.runJvmRes psBaseHooks subFuel prog
                  (initPsJvmState [(0, .heapRef recvAddr), (1, arg1), (2, arg2)] st.heap st.jvmHeap) with
              | some (retVal, endSt) =>
                .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
              | none => .inr none
            else .inr none
          | _, _ => .inr none
        else psBaseHooks.stepInvokeVirtual st cls method desc
      | "copy", arg1 :: .heapRef recvAddr :: rest =>
        if cls == clsParamStrArg || cls == clsStringArg || cls == clsIntArg ||
            cls == clsFloatArg || cls == clsDoubleArg || cls == clsCharArg then
          match st.jvmHeap.get? recvAddr, resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
          | some (.instance objCls _), some prog =>
            if objCls == cls then
              match Jvm.runJvmRes psBaseHooks subFuel prog
                  (initPsJvmState [(0, .heapRef recvAddr), (1, arg1)] st.heap st.jvmHeap) with
              | some (retVal, endSt) =>
                .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
              | none => .inr none
            else .inr none
          | _, _ => .inr none
        else psBaseHooks.stepInvokeVirtual st cls method desc
      | _, _ => psBaseHooks.stepInvokeVirtual st cls method desc }

/--
Depth-indexed hooks extending `mkPsCopyHooks` with lifted-program dispatch for
recursive `ParameterizedString_desktopKt.getParameterizedString` (decrements `depth`).
-/
def mkPsHooks (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Nat → Jvm.JvmHooks PsExt PsHeap
  | 0 => mkPsCopyHooks resolveProg subFuel
  | d + 1 =>
    let childHooks := mkPsHooks resolveProg subFuel d
    let base0 := mkPsCopyHooks resolveProg subFuel
    { base0 with
      stepInvokeStatic := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
          "getParameterizedString",
          "(Landroidx/compose/ui/text/intl/Locale;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;)Ljava/lang/String;",
          psVal :: locVal :: rest =>
          match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
          | some prog =>
            match Jvm.runJvmRes childHooks subFuel prog
                (initPsJvmState [(0, locVal), (1, psVal)] st.heap st.jvmHeap) with
            | some (retVal, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | none => .inr none
        | _, _, _, _ => base0.stepInvokeStatic st cls method desc }

/-- Hooks extending `psBaseHooks` with lifted-program dispatch for `$$serializer` bridge methods
(`serialize_1 → serialize`, `deserialize_1 → deserialize`) and `ParameterizedString$Companion.serializer → get$cachedSerializer`. -/
def mkPsSerializerHooks (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Jvm.JvmHooks PsExt PsHeap :=
  { psBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString$Companion",
        "get$cachedSerializer", "()Lkotlinx/serialization/KSerializer;", recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes psBaseHooks subFuel prog
              (initPsJvmState [(0, recv)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => psBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match method, st.stack with
      | "serialize", valRef :: encVal :: recv :: rest =>
        if isPsSerializerCls cls then
          match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
          | some prog =>
            match Jvm.runJvmRes psBaseHooks subFuel prog
                (initPsJvmState [(0, recv), (1, encVal), (2, valRef)] st.heap st.jvmHeap) with
            | some (_, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | none => .inr none
        else psBaseHooks.stepInvokeVirtual st cls method desc
      | "deserialize", decVal :: recv :: rest =>
        if isPsSerializerCls cls then
          match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
          | some prog =>
            match Jvm.runJvmRes psBaseHooks subFuel prog
                (initPsJvmState [(0, recv), (1, decVal)] st.heap st.jvmHeap) with
            | some (retVal, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | none => .inr none
        else psBaseHooks.stepInvokeVirtual st cls method desc
      | _, _ => psBaseHooks.stepInvokeVirtual st cls method desc }

end ParameterizedString.JvmVerification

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
import Jvm.Semantics
import Jvm.Tactics
import KotlinJvmBytecode

namespace PreferencesProto.KotlinJvmVerification
open PreferencesProto.KotlinJvmBytecode
open Jvm

/-! ### Local JVM Extension Types, Canonical Enum Heaps, and Compositional Hooks -/

/-- Minimal extension values for Wire proto enum JVM bytecode proofs. -/
inductive PeExt where
  | kclass (cls : String)
  | enumEntries (arrAddr : Nat)
  | syntaxProto3
  deriving DecidableEq, Repr, Inhabited

abbrev PeVal := JvmVal PeExt
abbrev PeState := JvmState PeExt Unit

/-- Initial JVM execution state for Wire proto enum proofs. -/
def peInitState (slots : List (Nat × PeVal)) (jh : JvmHeap PeExt := {}) : PeState :=
  initJvmState slots (.i32 0) () jh

/-- Expected return value of `fromValue(v)` for a contiguous 0-based proto enum with `n` constants
    stored at heap addresses `0 .. n - 1`. -/
def peFromValueRes (n : Nat) (v : UInt32) : PeVal :=
  if v.toNat < n then .heapRef v.toNat else .null

/-- Builds the list of initialized enum constant heap instances starting at ordinal `idx`. -/
def peEnumInstancesAux (cls : String) (idx : Nat) : List String → List (HeapObj PeExt)
  | [] => []
  | nm :: rest =>
    .instance cls
      [("value", .i32 (UInt32.ofNat idx)), ("ordinal", .i32 (UInt32.ofNat idx)), ("name", .str nm)] ::
      peEnumInstancesAux cls (idx + 1) rest

/-- Builds the list of enum constant heap instances with symbolic `value` fields. -/
def peEnumSymInstancesAux (cls : String) (idx : Nat) : List (String × UInt32) → List (HeapObj PeExt)
  | [] => []
  | (nm, v) :: rest =>
    .instance cls [("value", .i32 v), ("ordinal", .i32 (UInt32.ofNat idx)), ("name", .str nm)] ::
      peEnumSymInstancesAux cls (idx + 1) rest

/-- Builds the static field bindings for enum constants in `<clinit>` insertion order. -/
def peEnumStaticsAux (cls : String) (idx : Nat) (acc : List (String × String × PeVal)) :
    List String → List (String × String × PeVal)
  | [] => acc
  | nm :: rest =>
    peEnumStaticsAux cls (idx + 1) ((cls, nm, .heapRef idx) :: acc) rest

/-- Builds `[.heapRef idx, .heapRef (idx + 1), ..., .heapRef (idx + n - 1)]`. -/
def peEnumRefsAux (idx : Nat) : Nat → List PeVal
  | 0 => []
  | n + 1 => .heapRef idx :: peEnumRefsAux (idx + 1) n

/-- Heap containing `entries.length` enum constant instances with symbolic `value` fields at
    addresses `0 .. n - 1` and matching static constant fields (pre-state for `$values()`). -/
def peEnumConstantsHeap (cls : String) (entries : List (String × UInt32)) : JvmHeap PeExt :=
  { objects := Array.mk (peEnumSymInstancesAux cls 0 entries)
    statics := peEnumStaticsAux cls 0 [] (entries.map Prod.fst) }

/-- Canonical post-`<clinit>` heap for a Wire proto enum with constants `names`. -/
def peEnumInitHeap (cls : String) (names : List String) : JvmHeap PeExt :=
  let n := names.length
  let constObjs := peEnumInstancesAux cls 0 names
  let valsArr := HeapObj.objArray cls (Array.mk (peEnumRefsAux 0 n))
  let compObj := HeapObj.instance (cls ++ "$Companion") []
  let adapterObj := HeapObj.instance (cls ++ "$Companion$ADAPTER$1")
    [("defaultValue", .heapRef 0), ("syntax", .ext .syntaxProto3), ("type", .ext (.kclass cls))]
  let constStatics := peEnumStaticsAux cls 0 [] names
  { objects := Array.mk (constObjs ++ [valsArr, compObj, adapterObj])
    statics :=
      (cls, "ADAPTER", .heapRef (n + 2)) ::
      (cls, "Companion", .heapRef (n + 1)) ::
      (cls, "$ENTRIES", .ext (.enumEntries n)) ::
      (cls, "$VALUES", .heapRef n) ::
      constStatics }

def peAlgorithmNames : List String :=
  ["ALGORITHM_UNKNOWN", "DEFAULT", "NAIVE", "HASHLIFE", "LEAN_HASHLIFE", "FLAT_LEAN_HASHLIFE"]

def peCurrentShapeTypeNames : List String :=
  ["CURRENT_SHAPE_TYPE_UNKNOWN", "ROUND_RECTANGLE"]

def peDarkThemeConfigNames : List String :=
  ["DARK_THEME_UNKNOWN", "SYSTEM", "LIGHT", "DARK"]

def peQuickAccessSettingNames : List String :=
  [ "SETTINGS_UNKNOWN",
    "ALGORITHM_IMPLEMENTATION",
    "DARK_THEME_CONFIG",
    "CELL_SHAPE_CONFIG",
    "DISABLE_AGSL",
    "DISABLE_OPENGL",
    "DO_NOT_KEEP_PROCESS",
    "ENABLE_CLIPBOARD_WATCHING",
    "CLIPBOARD_WATCHING_ONBOARDING_COMPLETED",
    "SYNCHRONIZE_PATTERN_COLLECTION_ON_METERED_NETWORK",
    "PATTERN_COLLECTIONS_SYNCHRONIZATION_PERIOD",
    "ENABLE_WINDOW_SHAPE_CLIPPING",
    "CELL_STATE_PRUNING_PERIOD" ]

def peToolConfigNames : List String :=
  ["TOOL_CONFIG_UNKNOWN", "PAN", "DRAW", "ERASE", "SELECT", "NONE"]

private def peIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto", "java/lang/Enum" => true
  | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto", "com/squareup/wire/WireEnum" => true
  | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto", "java/lang/Enum" => true
  | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto", "com/squareup/wire/WireEnum" => true
  | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto", "java/lang/Enum" => true
  | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto", "com/squareup/wire/WireEnum" => true
  | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "java/lang/Enum" => true
  | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "com/squareup/wire/WireEnum" => true
  | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto", "java/lang/Enum" => true
  | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto", "com/squareup/wire/WireEnum" => true
  | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto$Companion$ADAPTER$1",
      "com/squareup/wire/EnumAdapter" => true
  | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto$Companion$ADAPTER$1",
      "com/squareup/wire/ProtoAdapter" => true
  | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto$Companion$ADAPTER$1",
      "com/squareup/wire/EnumAdapter" => true
  | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto$Companion$ADAPTER$1",
      "com/squareup/wire/ProtoAdapter" => true
  | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto$Companion$ADAPTER$1",
      "com/squareup/wire/EnumAdapter" => true
  | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto$Companion$ADAPTER$1",
      "com/squareup/wire/ProtoAdapter" => true
  | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto$Companion$ADAPTER$1",
      "com/squareup/wire/EnumAdapter" => true
  | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto$Companion$ADAPTER$1",
      "com/squareup/wire/ProtoAdapter" => true
  | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto$Companion$ADAPTER$1",
      "com/squareup/wire/EnumAdapter" => true
  | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto$Companion$ADAPTER$1",
      "com/squareup/wire/ProtoAdapter" => true
  | _, _ => defaultIsSubtypeOf subCls supCls

private def peResolveStatic (_st : PeState) (cls field _desc : String) : Option PeVal :=
  match cls, field with
  | "com/squareup/wire/Syntax", "PROTO_3" => some (.ext .syntaxProto3)
  | _, _ => none

private def peStepNewClass (st : PeState) (cls : String) : Option PeState ⊕ Option PeVal :=
  let (addr, h') := st.jvmHeap.alloc (.instance cls [])
  .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })

private def peStepInvokeSpecialBase (st : PeState) (cls method desc : String) :
    Option PeState ⊕ Option PeVal :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/lang/Enum" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;I)V",
        ordVal :: .str name :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls fields) =>
        if peIsSubtypeOf objCls "java/lang/Enum" then
          let h' := st.jvmHeap.setFast addr
            (.instance objCls (("ordinal", ordVal) :: ("name", .str name) :: fields))
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/squareup/wire/EnumAdapter" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lkotlin/reflect/KClass;Lcom/squareup/wire/Syntax;Lcom/squareup/wire/WireEnum;)V",
        defVal :: synVal :: kcVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls fields) =>
        if peIsSubtypeOf objCls "com/squareup/wire/EnumAdapter" then
          let h' := st.jvmHeap.setFast addr
            (.instance objCls (("defaultValue", defVal) :: ("syntax", synVal) :: ("type", kcVal) :: fields))
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

private def peStepInvokeStaticBase (st : PeState) (cls method desc : String) :
    Option PeState ⊕ Option PeVal :=
  match cls with
  | "java/lang/Enum" =>
    match method, desc, st.stack with
    | "valueOf", "(Ljava/lang/Class;Ljava/lang/String;)Ljava/lang/Enum;",
        .str name :: .classRef enumCls :: rest =>
      match st.jvmHeap.getStatic? enumCls name with
      | some (.heapRef addr) =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == enumCls then
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest })
          else .inr none
        | _ => .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/enums/EnumEntriesKt" =>
    match method, desc, st.stack with
    | "enumEntries", "([Ljava/lang/Enum;)Lkotlin/enums/EnumEntries;",
        .heapRef arrAddr :: rest =>
      match st.jvmHeap.get? arrAddr with
      | some (.objArray elemCls _) =>
        if peIsSubtypeOf elemCls "java/lang/Enum" then
          .inl (some { st with pc := st.pc + 1, stack := .ext (.enumEntries arrAddr) :: rest })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/jvm/internal/Reflection" =>
    match method, desc, st.stack with
    | "getOrCreateKotlinClass", "(Ljava/lang/Class;)Lkotlin/reflect/KClass;",
        .classRef c :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kclass c) :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

private def peStepInvokeVirtualBase (st : PeState) (cls method desc : String) :
    Option PeState ⊕ Option PeVal :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "clone", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.objArray elemCls elems) =>
        let (newAddr, h') := st.jvmHeap.alloc (.objArray elemCls elems)
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- Level-0 JVM hooks with only external JDK / Kotlin stdlib / Wire runtime primitives. -/
def peBaseHooks : JvmHooks PeExt Unit :=
  { isSubtypeOf := peIsSubtypeOf
    resolveStatic := peResolveStatic
    stepNewClass := peStepNewClass
    stepInvokeSpecial := peStepInvokeSpecialBase
    stepInvokeStatic := peStepInvokeStaticBase
    stepInvokeVirtual := peStepInvokeVirtualBase }

local instance : HasDefaultIsZero peBaseHooks := ⟨rfl⟩

private def peStepEnumInit (st : PeState) (cls : String) (valV ordV nameV : PeVal)
    (addr : Nat) (rest : List PeVal) : Option PeState ⊕ Option PeVal :=
  match nameV, st.jvmHeap.get? addr with
  | .str name, some (.instance objCls fields) =>
    if objCls == cls then
      let fields' := ("ordinal", ordV) :: ("name", .str name) :: fields
      let h' := st.jvmHeap.setFast addr
        (.instance objCls (("value", valV) :: fields'.filter (fun (f, _) => f != "value")))
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    else .inr none
  | _, _ => .inr none

private def peStepCompanionInit (st : PeState) (cls : String) (addr : Nat) (rest : List PeVal) :
    Option PeState ⊕ Option PeVal :=
  match st.jvmHeap.get? addr with
  | some (.instance objCls _) =>
    if objCls == cls then .inl (some { st with pc := st.pc + 1, stack := rest })
    else .inr none
  | _ => .inr none

private def peStepAdapterInit (st : PeState) (cls : String) (defV synV kcV : PeVal)
    (addr : Nat) (rest : List PeVal) : Option PeState ⊕ Option PeVal :=
  match evalCheckCast peBaseHooks st.jvmHeap "com/squareup/wire/WireEnum" defV, st.jvmHeap.get? addr with
  | some defCast, some (.instance objCls fields) =>
    if objCls == cls then
      let h' := st.jvmHeap.setFast addr
        (.instance objCls (("defaultValue", defCast) :: ("syntax", synV) :: ("type", kcV) :: fields))
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    else .inr none
  | _, _ => .inr none

private def peCollectStatics (jh : JvmHeap PeExt) (cls : String) : List String → Option (List PeVal)
  | [] => some []
  | nm :: rest =>
    match jh.getStatic? cls nm, peCollectStatics jh cls rest with
    | some v, some vs => some (v :: vs)
    | _, _ => none

private def peAllocValuesArray (st : PeState) (cls : String) (names : List String)
    (rest : List PeVal) : Option PeState ⊕ Option PeVal :=
  match peCollectStatics st.jvmHeap cls names with
  | some vals =>
    let (arrAddr, h') := st.jvmHeap.alloc (.objArray cls (Array.mk vals))
    .inl (some { st with pc := st.pc + 1, stack := .heapRef arrAddr :: rest, jvmHeap := h' })
  | none => .inr none

private def peStepInvokeSpecial1 (st : PeState) (cls method desc : String) :
    Option PeState ⊕ Option PeVal :=
  match cls with
  | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;II)V", valV :: ordV :: nameV :: .heapRef addr :: rest =>
      peStepEnumInit st cls valV ordV nameV addr rest
    | _, _, _ => peStepInvokeSpecialBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;II)V", valV :: ordV :: nameV :: .heapRef addr :: rest =>
      peStepEnumInit st cls valV ordV nameV addr rest
    | _, _, _ => peStepInvokeSpecialBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;II)V", valV :: ordV :: nameV :: .heapRef addr :: rest =>
      peStepEnumInit st cls valV ordV nameV addr rest
    | _, _, _ => peStepInvokeSpecialBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;II)V", valV :: ordV :: nameV :: .heapRef addr :: rest =>
      peStepEnumInit st cls valV ordV nameV addr rest
    | _, _, _ => peStepInvokeSpecialBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;II)V", valV :: ordV :: nameV :: .heapRef addr :: rest =>
      peStepEnumInit st cls valV ordV nameV addr rest
    | _, _, _ => peStepInvokeSpecialBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest => peStepCompanionInit st cls addr rest
    | _, _, _ => peStepInvokeSpecialBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest => peStepCompanionInit st cls addr rest
    | _, _, _ => peStepInvokeSpecialBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest => peStepCompanionInit st cls addr rest
    | _, _, _ => peStepInvokeSpecialBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest => peStepCompanionInit st cls addr rest
    | _, _, _ => peStepInvokeSpecialBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest => peStepCompanionInit st cls addr rest
    | _, _, _ => peStepInvokeSpecialBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto$Companion$ADAPTER$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lkotlin/reflect/KClass;Lcom/squareup/wire/Syntax;Lcom/alexvanyo/composelife/preferences/proto/AlgorithmProto;)V",
        defV :: synV :: kcV :: .heapRef addr :: rest =>
      peStepAdapterInit st cls defV synV kcV addr rest
    | _, _, _ => peStepInvokeSpecialBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto$Companion$ADAPTER$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lkotlin/reflect/KClass;Lcom/squareup/wire/Syntax;Lcom/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto;)V",
        defV :: synV :: kcV :: .heapRef addr :: rest =>
      peStepAdapterInit st cls defV synV kcV addr rest
    | _, _, _ => peStepInvokeSpecialBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto$Companion$ADAPTER$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lkotlin/reflect/KClass;Lcom/squareup/wire/Syntax;Lcom/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto;)V",
        defV :: synV :: kcV :: .heapRef addr :: rest =>
      peStepAdapterInit st cls defV synV kcV addr rest
    | _, _, _ => peStepInvokeSpecialBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto$Companion$ADAPTER$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lkotlin/reflect/KClass;Lcom/squareup/wire/Syntax;Lcom/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto;)V",
        defV :: synV :: kcV :: .heapRef addr :: rest =>
      peStepAdapterInit st cls defV synV kcV addr rest
    | _, _, _ => peStepInvokeSpecialBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto$Companion$ADAPTER$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lkotlin/reflect/KClass;Lcom/squareup/wire/Syntax;Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;)V",
        defV :: synV :: kcV :: .heapRef addr :: rest =>
      peStepAdapterInit st cls defV synV kcV addr rest
    | _, _, _ => peStepInvokeSpecialBase st cls method desc
  | _ => peStepInvokeSpecialBase st cls method desc

private def peStepInvokeStatic1 (st : PeState) (cls method desc : String) :
    Option PeState ⊕ Option PeVal :=
  match cls with
  | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto" =>
    match method, desc, st.stack with
    | "$values", "()[Lcom/alexvanyo/composelife/preferences/proto/AlgorithmProto;", rest =>
      peAllocValuesArray st cls peAlgorithmNames rest
    | _, _, _ => peStepInvokeStaticBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto" =>
    match method, desc, st.stack with
    | "$values", "()[Lcom/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto;", rest =>
      peAllocValuesArray st cls peCurrentShapeTypeNames rest
    | _, _, _ => peStepInvokeStaticBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto" =>
    match method, desc, st.stack with
    | "$values", "()[Lcom/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto;", rest =>
      peAllocValuesArray st cls peDarkThemeConfigNames rest
    | _, _, _ => peStepInvokeStaticBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" =>
    match method, desc, st.stack with
    | "$values", "()[Lcom/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto;", rest =>
      peAllocValuesArray st cls peQuickAccessSettingNames rest
    | _, _, _ => peStepInvokeStaticBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto" =>
    match method, desc, st.stack with
    | "$values", "()[Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;", rest =>
      peAllocValuesArray st cls peToolConfigNames rest
    | _, _, _ => peStepInvokeStaticBase st cls method desc
  | _ => peStepInvokeStaticBase st cls method desc

private def peStepInvokeVirtual1 (st : PeState) (cls method desc : String) :
    Option PeState ⊕ Option PeVal :=
  match cls with
  | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto$Companion" =>
    match method, desc, st.stack with
    | "fromValue", "(I)Lcom/alexvanyo/composelife/preferences/proto/AlgorithmProto;",
        vVal :: .heapRef compAddr :: rest =>
      match st.jvmHeap.get? compAddr with
      | some (.instance c _) =>
        if c == cls then
          match runJvmRes peBaseHooks 20 AlgorithmProto_Companion_fromValue_prog
            (peInitState [(0, .heapRef compAddr), (1, vVal)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else .inr none
      | _ => .inr none
    | _, _, _ => peStepInvokeVirtualBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto$Companion" =>
    match method, desc, st.stack with
    | "fromValue", "(I)Lcom/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto;",
        vVal :: .heapRef compAddr :: rest =>
      match st.jvmHeap.get? compAddr with
      | some (.instance c _) =>
        if c == cls then
          match runJvmRes peBaseHooks 20 CurrentShapeTypeProto_Companion_fromValue_prog
            (peInitState [(0, .heapRef compAddr), (1, vVal)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else .inr none
      | _ => .inr none
    | _, _, _ => peStepInvokeVirtualBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto$Companion" =>
    match method, desc, st.stack with
    | "fromValue", "(I)Lcom/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto;",
        vVal :: .heapRef compAddr :: rest =>
      match st.jvmHeap.get? compAddr with
      | some (.instance c _) =>
        if c == cls then
          match runJvmRes peBaseHooks 20 DarkThemeConfigProto_Companion_fromValue_prog
            (peInitState [(0, .heapRef compAddr), (1, vVal)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else .inr none
      | _ => .inr none
    | _, _, _ => peStepInvokeVirtualBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto$Companion" =>
    match method, desc, st.stack with
    | "fromValue", "(I)Lcom/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto;",
        vVal :: .heapRef compAddr :: rest =>
      match st.jvmHeap.get? compAddr with
      | some (.instance c _) =>
        if c == cls then
          match runJvmRes peBaseHooks 20 QuickAccessSettingProto_Companion_fromValue_prog
            (peInitState [(0, .heapRef compAddr), (1, vVal)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else .inr none
      | _ => .inr none
    | _, _, _ => peStepInvokeVirtualBase st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto$Companion" =>
    match method, desc, st.stack with
    | "fromValue", "(I)Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;",
        vVal :: .heapRef compAddr :: rest =>
      match st.jvmHeap.get? compAddr with
      | some (.instance c _) =>
        if c == cls then
          match runJvmRes peBaseHooks 20 ToolConfigProto_Companion_fromValue_prog
            (peInitState [(0, .heapRef compAddr), (1, vVal)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else .inr none
      | _ => .inr none
    | _, _, _ => peStepInvokeVirtualBase st cls method desc
  | _ => peStepInvokeVirtualBase st cls method desc

/-- Level-1 JVM hooks dispatching 1-hop calls into lifted proto enum bytecode under `peBaseHooks`. -/
def peHooks1 : JvmHooks PeExt Unit :=
  { peBaseHooks with
    stepInvokeSpecial := peStepInvokeSpecial1
    stepInvokeStatic := peStepInvokeStatic1
    stepInvokeVirtual := peStepInvokeVirtual1 }

local instance : HasDefaultIsZero peHooks1 := ⟨rfl⟩

private def peStepInvokeSpecial2 (st : PeState) (cls method desc : String) :
    Option PeState ⊕ Option PeVal :=
  match cls with
  | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _markerV :: .heapRef addr :: rest =>
      peStepCompanionInit st cls addr rest
    | _, _, _ => peStepInvokeSpecial1 st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _markerV :: .heapRef addr :: rest =>
      peStepCompanionInit st cls addr rest
    | _, _, _ => peStepInvokeSpecial1 st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _markerV :: .heapRef addr :: rest =>
      peStepCompanionInit st cls addr rest
    | _, _, _ => peStepInvokeSpecial1 st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _markerV :: .heapRef addr :: rest =>
      peStepCompanionInit st cls addr rest
    | _, _, _ => peStepInvokeSpecial1 st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _markerV :: .heapRef addr :: rest =>
      peStepCompanionInit st cls addr rest
    | _, _, _ => peStepInvokeSpecial1 st cls method desc
  | _ => peStepInvokeSpecial1 st cls method desc

private def peStepInvokeVirtual2 (st : PeState) (cls method desc : String) :
    Option PeState ⊕ Option PeVal :=
  match cls with
  | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto$Companion$ADAPTER$1" =>
    match method, desc, st.stack with
    | "fromValue", "(I)Lcom/alexvanyo/composelife/preferences/proto/AlgorithmProto;",
        vVal :: .heapRef adapterAddr :: rest =>
      match st.jvmHeap.get? adapterAddr with
      | some (.instance c _) =>
        if c == cls then
          match runJvmRes peHooks1 20 AlgorithmProto_Companion_ADAPTER_1_fromValue_prog
            (peInitState [(0, .heapRef adapterAddr), (1, vVal)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else .inr none
      | _ => .inr none
    | _, _, _ => peStepInvokeVirtual1 st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto$Companion$ADAPTER$1" =>
    match method, desc, st.stack with
    | "fromValue", "(I)Lcom/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto;",
        vVal :: .heapRef adapterAddr :: rest =>
      match st.jvmHeap.get? adapterAddr with
      | some (.instance c _) =>
        if c == cls then
          match runJvmRes peHooks1 20 CurrentShapeTypeProto_Companion_ADAPTER_1_fromValue_prog
            (peInitState [(0, .heapRef adapterAddr), (1, vVal)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else .inr none
      | _ => .inr none
    | _, _, _ => peStepInvokeVirtual1 st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto$Companion$ADAPTER$1" =>
    match method, desc, st.stack with
    | "fromValue", "(I)Lcom/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto;",
        vVal :: .heapRef adapterAddr :: rest =>
      match st.jvmHeap.get? adapterAddr with
      | some (.instance c _) =>
        if c == cls then
          match runJvmRes peHooks1 20 DarkThemeConfigProto_Companion_ADAPTER_1_fromValue_prog
            (peInitState [(0, .heapRef adapterAddr), (1, vVal)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else .inr none
      | _ => .inr none
    | _, _, _ => peStepInvokeVirtual1 st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto$Companion$ADAPTER$1" =>
    match method, desc, st.stack with
    | "fromValue", "(I)Lcom/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto;",
        vVal :: .heapRef adapterAddr :: rest =>
      match st.jvmHeap.get? adapterAddr with
      | some (.instance c _) =>
        if c == cls then
          match runJvmRes peHooks1 20 QuickAccessSettingProto_Companion_ADAPTER_1_fromValue_prog
            (peInitState [(0, .heapRef adapterAddr), (1, vVal)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else .inr none
      | _ => .inr none
    | _, _, _ => peStepInvokeVirtual1 st cls method desc
  | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto$Companion$ADAPTER$1" =>
    match method, desc, st.stack with
    | "fromValue", "(I)Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;",
        vVal :: .heapRef adapterAddr :: rest =>
      match st.jvmHeap.get? adapterAddr with
      | some (.instance c _) =>
        if c == cls then
          match runJvmRes peHooks1 20 ToolConfigProto_Companion_ADAPTER_1_fromValue_prog
            (peInitState [(0, .heapRef adapterAddr), (1, vVal)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else .inr none
      | _ => .inr none
    | _, _, _ => peStepInvokeVirtual1 st cls method desc
  | _ => peStepInvokeVirtual1 st cls method desc

/-- Level-2 JVM hooks dispatching 2-hop calls (e.g. `<clinit>` and `ADAPTER$1.fromValue(I)WireEnum`). -/
def peHooks : JvmHooks PeExt Unit :=
  { peHooks1 with
    stepInvokeSpecial := peStepInvokeSpecial2
    stepInvokeVirtual := peStepInvokeVirtual2 }

local instance : HasDefaultIsZero peHooks := ⟨rfl⟩

/-! ### Shared Symbolic Proof Lemmas -/

private theorem peTableswitchTarget_zero_default (v : UInt32) (targets : List Nat) (defT : Nat)
    (hv : targets.length ≤ v.toNat) :
    tableswitchTarget v 0 targets defT = defT := by
  unfold tableswitchTarget
  have h0 : (0 : Int32).toInt = 0 := rfl
  rw [h0, Int.sub_zero]
  have hneg : ¬ (0 ≤ v.toBitVec.toInt ∧ v.toBitVec.toInt < ↑targets.length) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hbv : v.toBitVec.toNat = v.toNat := rfl
    rw [hbv]
    split <;> omega
  simp [hneg]

private theorem peUInt32_eq_of_toNat {v : UInt32} {n : Nat} (h : v.toNat = n) :
    v = UInt32.ofNat n := by
  rw [← h, UInt32.ofNat_toNat]

private theorem peEnumInstancesAux_length (cls : String) (base : Nat) :
    ∀ names : List String, (peEnumInstancesAux cls base names).length = names.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (peEnumInstancesAux_length cls (base + 1) rest)

private theorem peEnumInstancesAux_getElem? (cls : String) (base : Nat) :
    ∀ (names : List String) (k : Nat), k < names.length →
      ∃ nm, (peEnumInstancesAux cls base names)[k]? =
        some (.instance cls [("value", .i32 (UInt32.ofNat (base + k))),
          ("ordinal", .i32 (UInt32.ofNat (base + k))), ("name", .str nm)])
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | nm :: _, 0, _ => ⟨nm, by simp [peEnumInstancesAux]⟩
  | _ :: rest, k + 1, hk => by
    have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
    obtain ⟨nm', h⟩ := peEnumInstancesAux_getElem? cls (base + 1) rest k hk'
    refine ⟨nm', ?_⟩
    simpa [peEnumInstancesAux, Nat.add_assoc, Nat.add_comm 1 k] using h

private theorem peEvalCheckCast_fromValueRes_wireEnum (cls : String) (names : List String)
    (hSub : peIsSubtypeOf cls "com/squareup/wire/WireEnum" = true) (v : UInt32) :
    evalCheckCast peHooks (peEnumInitHeap cls names) "com/squareup/wire/WireEnum"
      (peFromValueRes names.length v) = some (peFromValueRes names.length v) := by
  unfold peFromValueRes
  split
  · rename_i hlt
    obtain ⟨nm, hget⟩ := peEnumInstancesAux_getElem? cls 0 names v.toNat hlt
    have hlen : v.toNat < (peEnumInstancesAux cls 0 names).length := by
      rw [peEnumInstancesAux_length]; exact hlt
    have hobj : (peEnumInitHeap cls names).get? v.toNat =
        some (.instance cls [("value", .i32 (UInt32.ofNat v.toNat)),
          ("ordinal", .i32 (UInt32.ofNat v.toNat)), ("name", .str nm)]) := by
      simp only [peEnumInitHeap, JvmHeap.get?]
      have hArr : (Array.mk (peEnumInstancesAux cls 0 names ++
          [HeapObj.objArray cls (Array.mk (peEnumRefsAux 0 names.length)),
           HeapObj.instance (cls ++ "$Companion") [],
           HeapObj.instance (cls ++ "$Companion$ADAPTER$1")
             [("defaultValue", .heapRef 0), ("syntax", .ext .syntaxProto3),
              ("type", .ext (.kclass cls))]]))[v.toNat]? =
          (peEnumInstancesAux cls 0 names ++
          [HeapObj.objArray cls (Array.mk (peEnumRefsAux 0 names.length)),
           HeapObj.instance (cls ++ "$Companion") [],
           HeapObj.instance (cls ++ "$Companion$ADAPTER$1")
             [("defaultValue", .heapRef 0), ("syntax", .ext .syntaxProto3),
              ("type", .ext (.kclass cls))]])[v.toNat]? := by
        simp
      rw [hArr, List.getElem?_append_left hlen]
      simpa using hget
    simp [evalCheckCast, JvmHeap.checkCast, JvmHeap.checkInstanceOf, hobj,
      HeapObj.matchesType, peHooks, peHooks1, peBaseHooks, hSub]
  · rfl

private theorem pe_runJvmRes_tableswitch (hooks : JvmHooks PeExt Unit)
    (fuel : Nat) (prog : List JvmInstr) (st : PeState)
    (low : Int32) (targets : List Nat) (defT : Nat) (v : UInt32) (rest : List PeVal)
    (hget : prog[st.pc]? = some (.tableswitch low targets defT))
    (hstk : st.stack = .i32 v :: rest) :
    runJvmRes hooks (fuel + 1) prog st =
      runJvmRes hooks fuel prog { st with pc := tableswitchTarget v low targets defT, stack := rest } := by
  simp [runJvmRes, hget, hstk]

private theorem pe_runJvmRes_goto (hooks : JvmHooks PeExt Unit)
    (fuel : Nat) (prog : List JvmInstr) (st : PeState) (target : Nat)
    (hget : prog[st.pc]? = some (.goto target)) :
    runJvmRes hooks (fuel + 1) prog st =
      runJvmRes hooks fuel prog { st with pc := target } := by
  conv => lhs; unfold runJvmRes
  rw [hget]
  rfl

private theorem pe_tableswitch_hit (prog : List JvmInstr) (targets : List Nat) (defT t retPc : Nat)
    (cls fieldName desc : String) (comp : PeVal) (k : Nat) (jh : JvmHeap PeExt) (res : PeVal)
    (h0 : prog[0]? = some (.iload 1))
    (h1 : prog[1]? = some (.tableswitch 0 targets defT))
    (hts : tableswitchTarget (UInt32.ofNat k) 0 targets defT = t)
    (ht : prog[t]? = some (.getstatic cls fieldName desc))
    (hg : prog[t + 1]? = some (.goto retPc))
    (hr : prog[retPc]? = some .areturn)
    (hStat : jh.getStatic? cls fieldName = some res) :
    ∃ endSt,
      runJvmRes peBaseHooks 20 prog (peInitState [(0, comp), (1, .i32 (UInt32.ofNat k))] jh) =
        some (res, endSt) ∧
      endSt.jvmHeap = jh := by
  rw [runJvmRes_nonbranch peBaseHooks 19 prog _ (.iload 1) h0 rfl]
  dsimp only [peInitState, initJvmState, List.foldl, setLocal, stepInstr]
  simp only [↓reduceIte]
  rw [pe_runJvmRes_tableswitch peBaseHooks 18 prog _ 0 targets defT (UInt32.ofNat k) [] h1 rfl]
  rw [hts]
  rw [runJvmRes_nonbranch peBaseHooks 17 prog _ (.getstatic cls fieldName desc) ht rfl]
  dsimp only [stepInstr]; rw [hStat]; dsimp only
  rw [pe_runJvmRes_goto peBaseHooks 16 prog _ retPc hg]
  rw [runJvmRes_nonbranch peBaseHooks 15 prog _ .areturn hr rfl]
  exact ⟨_, rfl, rfl⟩

private theorem pe_tableswitch_default (prog : List JvmInstr) (targets : List Nat) (defT : Nat)
    (comp : PeVal) (v : UInt32) (jh : JvmHeap PeExt)
    (h0 : prog[0]? = some (.iload 1))
    (h1 : prog[1]? = some (.tableswitch 0 targets defT))
    (hd : prog[defT]? = some .aconstNull)
    (hr : prog[defT + 1]? = some .areturn)
    (hge : targets.length ≤ v.toNat) :
    ∃ endSt,
      runJvmRes peBaseHooks 20 prog (peInitState [(0, comp), (1, .i32 v)] jh) =
        some (.null, endSt) ∧
      endSt.jvmHeap = jh := by
  have hts : tableswitchTarget v 0 targets defT = defT :=
    peTableswitchTarget_zero_default v targets defT hge
  rw [runJvmRes_nonbranch peBaseHooks 19 prog _ (.iload 1) h0 rfl]
  dsimp only [peInitState, initJvmState, List.foldl, setLocal, stepInstr]
  simp only [↓reduceIte]
  rw [pe_runJvmRes_tableswitch peBaseHooks 18 prog _ 0 targets defT v [] h1 rfl]
  rw [hts]
  rw [runJvmRes_nonbranch peBaseHooks 17 prog _ .aconstNull hd rfl]
  dsimp only [stepInstr]
  rw [runJvmRes_nonbranch peBaseHooks 16 prog _ .areturn hr rfl]
  exact ⟨_, rfl, rfl⟩

private theorem pe_valueOf_general (prog : List JvmInstr) (cls name : String) (ord v : UInt32)
    (hprog : prog = [.ldcClass cls, .aload 0,
      .invokestatic "java/lang/Enum" "valueOf" "(Ljava/lang/Class;Ljava/lang/String;)Ljava/lang/Enum;",
      .checkcast cls, .areturn]) :
    let jhHit : JvmHeap PeExt :=
      ⟨#[.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)]],
       [(cls, name, .heapRef 0)]⟩
    (∃ endSt,
      runJvmRes peBaseHooks 15 prog (peInitState [(0, .str name)] jhHit) = some (.heapRef 0, endSt)) ∧
    runJvmRes peBaseHooks 15 prog (peInitState [(0, .str name)] {}) = none := by
  subst hprog
  intro jhHit
  have hStat : jhHit.getStatic? cls name = some (.heapRef 0) := by
    simp [jhHit, JvmHeap.getStatic?]
  have hObj : jhHit.get? 0 =
      some (.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)]) := rfl
  have hMiss : ({} : JvmHeap PeExt).getStatic? cls name = none := rfl
  refine ⟨?_, ?_⟩
  · rw [runJvmRes_nonbranch peBaseHooks 14 _ _ (.ldcClass cls) rfl rfl]
    dsimp only [peInitState, initJvmState, List.foldl, stepInstr]
    rw [runJvmRes_nonbranch peBaseHooks 13 _ _ (.aload 0) rfl rfl]
    dsimp only [setLocal, stepInstr]; simp only [↓reduceIte]
    rw [runJvmRes_nonbranch peBaseHooks 12 _ _
      (.invokestatic "java/lang/Enum" "valueOf" "(Ljava/lang/Class;Ljava/lang/String;)Ljava/lang/Enum;") rfl rfl]
    dsimp only [stepInstr]
    have hInv : stepInvokeStaticGeneric peBaseHooks
        ⟨2, [.str name, .classRef cls], setLocal (fun _ => .i32 0) 0 (.str name), jhHit, ()⟩
        "java/lang/Enum" "valueOf" "(Ljava/lang/Class;Ljava/lang/String;)Ljava/lang/Enum;" =
        .inl (some ⟨3, [.heapRef 0], setLocal (fun _ => .i32 0) 0 (.str name), jhHit, ()⟩) := by
      change (match jhHit.getStatic? cls name with
        | some (.heapRef addr) =>
          match jhHit.get? addr with
          | some (.instance objCls _) =>
            if objCls == cls then
              Sum.inl (some (JvmState.mk 3 [.heapRef addr] (setLocal (fun _ => .i32 0) 0 (.str name)) jhHit ()))
            else Sum.inr none
          | _ => Sum.inr none
        | _ => Sum.inr none) = _
      rw [hStat]; dsimp only; rw [hObj]; simp
    rw [hInv]; dsimp only
    rw [runJvmRes_nonbranch peBaseHooks 11 _ _ (.checkcast cls) rfl rfl]
    dsimp only [stepInstr]
    have hCast : evalCheckCast peBaseHooks jhHit cls (.heapRef 0) = some (.heapRef 0) := by
      simp [evalCheckCast, JvmHeap.checkCast, JvmHeap.checkInstanceOf, hObj, HeapObj.matchesType]
    rw [hCast]; dsimp only
    rw [runJvmRes_nonbranch peBaseHooks 10 _ _ .areturn rfl rfl]
    exact ⟨_, rfl⟩
  · rw [runJvmRes_nonbranch peBaseHooks 14 _ _ (.ldcClass cls) rfl rfl]
    dsimp only [peInitState, initJvmState, List.foldl, stepInstr]
    rw [runJvmRes_nonbranch peBaseHooks 13 _ _ (.aload 0) rfl rfl]
    dsimp only [setLocal, stepInstr]; simp only [↓reduceIte]
    rw [runJvmRes_nonbranch peBaseHooks 12 _ _
      (.invokestatic "java/lang/Enum" "valueOf" "(Ljava/lang/Class;Ljava/lang/String;)Ljava/lang/Enum;") rfl rfl]
    dsimp only [stepInstr]
    have hMissInv : stepInvokeStaticGeneric peBaseHooks
        ⟨2, [.str name, .classRef cls], setLocal (fun _ => .i32 0) 0 (.str name), {}, ()⟩
        "java/lang/Enum" "valueOf" "(Ljava/lang/Class;Ljava/lang/String;)Ljava/lang/Enum;" =
        .inr none := by
      change (match ({} : JvmHeap PeExt).getStatic? cls name with
        | some (.heapRef addr) =>
          match ({} : JvmHeap PeExt).get? addr with
          | some (.instance objCls _) =>
            if objCls == cls then
              Sum.inl (some (JvmState.mk 3 [.heapRef addr] (setLocal (fun _ => .i32 0) 0 (.str name)) {} ()))
            else Sum.inr none
          | _ => Sum.inr none
        | _ => Sum.inr none) = _
      rw [hMiss]
    rw [hMissInv]

private theorem pe_fromValue_delegate (prog : List JvmInstr) (cls compCls compDesc fvDesc : String)
    (idx : Nat) (slots : List (Nat × PeVal)) (compAddr : Nat) (v : UInt32)
    (jh : JvmHeap PeExt) (retVal : PeVal)
    (hprog : prog = [.getstatic cls "Companion" compDesc, .iload idx,
      .invokevirtual compCls "fromValue" fvDesc, .areturn])
    (hLoc : (peInitState slots jh).locals idx = .i32 v)
    (hStat : jh.getStatic? cls "Companion" = some (.heapRef compAddr))
    (hStep : ∀ locs,
      stepInvokeVirtualGeneric peHooks1
        { pc := 2, stack := [.i32 v, .heapRef compAddr], locals := locs, jvmHeap := jh, heap := () }
        compCls "fromValue" fvDesc =
      .inl (some { pc := 3, stack := [retVal], locals := locs, jvmHeap := jh, heap := () })) :
    ∃ endSt,
      runJvmRes peHooks1 20 prog (peInitState slots jh) = some (retVal, endSt) ∧
      endSt.jvmHeap = jh := by
  subst hprog
  rw [runJvmRes_nonbranch peHooks1 19 _ _ (.getstatic cls "Companion" compDesc) rfl rfl]
  dsimp only [stepInstr]; rw [show (peInitState slots jh).jvmHeap = jh from rfl, hStat]
  dsimp only [peInitState, initJvmState]
  rw [runJvmRes_nonbranch peHooks1 18 _ _ (.iload idx) rfl rfl]
  dsimp only [stepInstr]
  have hLoc' : slots.foldl (fun loc (p : Nat × PeVal) => setLocal loc p.1 p.2)
      (fun _ => .i32 0) idx = .i32 v := hLoc
  rw [hLoc']
  rw [runJvmRes_nonbranch peHooks1 17 _ _ (.invokevirtual compCls "fromValue" fvDesc) rfl rfl]
  dsimp only [stepInstr]; rw [hStep]; dsimp only
  rw [runJvmRes_nonbranch peHooks1 16 _ _ .areturn rfl rfl]
  exact ⟨_, rfl, rfl⟩

private theorem pe_adapter_wireEnum_delegate (prog : List JvmInstr) (adapterCls fvDesc : String)
    (adapterAddr : Nat) (v : UInt32) (jh : JvmHeap PeExt) (retVal : PeVal)
    (hprog : prog = [.aload 0, .iload 1, .invokevirtual adapterCls "fromValue" fvDesc,
      .checkcast "com/squareup/wire/WireEnum", .areturn])
    (hStep : ∀ locs,
      stepInvokeVirtualGeneric peHooks
        { pc := 2, stack := [.i32 v, .heapRef adapterAddr], locals := locs, jvmHeap := jh, heap := () }
        adapterCls "fromValue" fvDesc =
      .inl (some { pc := 3, stack := [retVal], locals := locs, jvmHeap := jh, heap := () }))
    (hCast : evalCheckCast peHooks jh "com/squareup/wire/WireEnum" retVal = some retVal) :
    ∃ endSt,
      runJvmRes peHooks 25 prog (peInitState [(0, .heapRef adapterAddr), (1, .i32 v)] jh) =
        some (retVal, endSt) ∧
      endSt.jvmHeap = jh := by
  subst hprog
  rw [runJvmRes_nonbranch peHooks 24 _ _ (.aload 0) rfl rfl]
  dsimp only [peInitState, initJvmState, List.foldl, setLocal, stepInstr]
  simp only [Nat.zero_ne_one, ↓reduceIte]
  rw [runJvmRes_nonbranch peHooks 23 _ _ (.iload 1) rfl rfl]
  dsimp only [setLocal, stepInstr]; simp only [↓reduceIte]
  rw [runJvmRes_nonbranch peHooks 22 _ _ (.invokevirtual adapterCls "fromValue" fvDesc) rfl rfl]
  dsimp only [stepInstr]; rw [hStep]; dsimp only
  rw [runJvmRes_nonbranch peHooks 21 _ _ (.checkcast "com/squareup/wire/WireEnum") rfl rfl]
  dsimp only [stepInstr]; rw [hCast]; dsimp only
  rw [runJvmRes_nonbranch peHooks 20 _ _ .areturn rfl rfl]
  exact ⟨_, rfl, rfl⟩

/-! ### `AlgorithmProto` (14 programs) -/

theorem algorithmProto_init_equiv (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/AlgorithmProto"
    let jh0 := (({} : JvmHeap PeExt).alloc (.instance cls [])).2
    ∃ endSt,
      runJvmRes peBaseHooks 20 AlgorithmProto_init_prog
        (peInitState [(0, .heapRef 0), (1, .str name), (2, .i32 ord), (3, .i32 v)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "value" = some (.i32 v) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "ordinal" = some (.i32 ord) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str name) := by
  dsimp only; jvm_prove

theorem algorithmProto_getValue_equiv (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/AlgorithmProto"
    let jh0 := (({} : JvmHeap PeExt).alloc
      (.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)])).2
    ∃ endSt,
      runJvmRes peBaseHooks 10 AlgorithmProto_getValue_prog
        (peInitState [(0, .heapRef 0)] jh0) = some (.i32 v, endSt) := by
  dsimp only; jvm_prove

theorem algorithmProto_values_equiv (elems : Array PeVal) :
    let cls := "com/alexvanyo/composelife/preferences/proto/AlgorithmProto"
    let jh0 := ((({} : JvmHeap PeExt).alloc (.objArray cls elems)).2).setStatic
      cls "$VALUES" (.heapRef 0)
    ∃ endSt,
      runJvmRes peBaseHooks 15 AlgorithmProto_values_prog (peInitState [] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.objArray cls elems) := by
  dsimp only; jvm_prove

theorem algorithmProto_valueOf_equiv (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/AlgorithmProto"
    let jhHit : JvmHeap PeExt :=
      ⟨#[.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)]],
       [(cls, name, .heapRef 0)]⟩
    (∃ endSt,
      runJvmRes peBaseHooks 15 AlgorithmProto_valueOf_prog
        (peInitState [(0, .str name)] jhHit) = some (.heapRef 0, endSt)) ∧
    runJvmRes peBaseHooks 15 AlgorithmProto_valueOf_prog
      (peInitState [(0, .str name)] {}) = none :=
  pe_valueOf_general AlgorithmProto_valueOf_prog
    "com/alexvanyo/composelife/preferences/proto/AlgorithmProto" name ord v rfl

theorem algorithmProto_getEntries_equiv (entriesVal : PeVal) :
    let cls := "com/alexvanyo/composelife/preferences/proto/AlgorithmProto"
    let jh0 := ({} : JvmHeap PeExt).setStatic cls "$ENTRIES" entriesVal
    ∃ endSt,
      runJvmRes peBaseHooks 10 AlgorithmProto_getEntries_prog (peInitState [] jh0) =
        some (entriesVal, endSt) := by
  dsimp only; jvm_prove

theorem algorithmProto__values_equiv (v0 v1 v2 v3 v4 v5 : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/AlgorithmProto"
    let jh0 := peEnumConstantsHeap cls
      [("ALGORITHM_UNKNOWN", v0), ("DEFAULT", v1), ("NAIVE", v2),
       ("HASHLIFE", v3), ("LEAN_HASHLIFE", v4), ("FLAT_LEAN_HASHLIFE", v5)]
    ∃ endSt,
      runJvmRes peBaseHooks 80 AlgorithmProto__values_prog (peInitState [] jh0) =
        some (.heapRef 6, endSt) ∧
      endSt.jvmHeap.get? 6 =
        some (.objArray cls #[.heapRef 0, .heapRef 1, .heapRef 2, .heapRef 3, .heapRef 4, .heapRef 5]) := by
  dsimp only; jvm_prove

theorem algorithmProto_companion_init_equiv :
    let compCls := "com/alexvanyo/composelife/preferences/proto/AlgorithmProto$Companion"
    let jh0 := (({} : JvmHeap PeExt).alloc (.instance compCls [])).2
    ∃ endSt,
      runJvmRes peBaseHooks 10 AlgorithmProto_Companion_init_prog
        (peInitState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem algorithmProto_companion_init_1_equiv (marker : PeVal) :
    let compCls := "com/alexvanyo/composelife/preferences/proto/AlgorithmProto$Companion"
    let jh0 := (({} : JvmHeap PeExt).alloc (.instance compCls [])).2
    ∃ endSt,
      runJvmRes peHooks1 10 AlgorithmProto_Companion_init_1_prog
        (peInitState [(0, .heapRef 0), (1, marker)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem algorithmProto_companion_fromValue_equiv (comp : PeVal) (v : UInt32) :
    let jh := peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/AlgorithmProto" peAlgorithmNames
    ∃ endSt,
      runJvmRes peBaseHooks 20 AlgorithmProto_Companion_fromValue_prog
        (peInitState [(0, comp), (1, .i32 v)] jh) =
        some (peFromValueRes 6 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  match hvn : v.toNat with
  | 0 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12] 14 2 15 _ "ALGORITHM_UNKNOWN" _ comp 0 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | 1 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12] 14 4 15 _ "DEFAULT" _ comp 1 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | 2 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12] 14 6 15 _ "NAIVE" _ comp 2 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | 3 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12] 14 8 15 _ "HASHLIFE" _ comp 3 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | 4 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12] 14 10 15 _ "LEAN_HASHLIFE" _ comp 4 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | 5 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12] 14 12 15 _ "FLAT_LEAN_HASHLIFE" _ comp 5 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | n + 6 =>
    have hge : 6 ≤ v.toNat := by omega
    have hres : peFromValueRes 6 v = .null := by unfold peFromValueRes; simp [Nat.not_lt.mpr hge]
    rw [hres]
    exact pe_tableswitch_default _ [2, 4, 6, 8, 10, 12] 14 comp v _ rfl rfl rfl rfl hge

theorem algorithmProto_fromValue_equiv (v : UInt32) :
    let jh := peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/AlgorithmProto" peAlgorithmNames
    ∃ endSt,
      runJvmRes peHooks1 20 AlgorithmProto_fromValue_prog (peInitState [(0, .i32 v)] jh) =
        some (peFromValueRes 6 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  obtain ⟨midSt, hMid, hHeap⟩ := algorithmProto_companion_fromValue_equiv (.heapRef 7) v
  have hComp : (peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/AlgorithmProto"
      peAlgorithmNames).get? 7 =
      some (.instance "com/alexvanyo/composelife/preferences/proto/AlgorithmProto$Companion" []) := rfl
  exact pe_fromValue_delegate AlgorithmProto_fromValue_prog _ _ _ _ 0 [(0, .i32 v)] 7 v _ _
    rfl (by simp [peInitState, initJvmState, setLocal]) rfl (fun locs => by
      generalize peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/AlgorithmProto"
        peAlgorithmNames = jh at hComp hMid hHeap ⊢
      change (match jh.get? 7 with
        | some (.instance c _) =>
          if c == "com/alexvanyo/composelife/preferences/proto/AlgorithmProto$Companion" then
            match runJvmRes peBaseHooks 20 AlgorithmProto_Companion_fromValue_prog
              (peInitState [(0, .heapRef 7), (1, .i32 v)] jh) with
            | some (retVal, endSt) => Sum.inl (some (JvmState.mk 3 [retVal] locs endSt.jvmHeap ()))
            | none => Sum.inr none
          else Sum.inr none
        | _ => Sum.inr none) = _
      rw [hComp, hMid]; dsimp only; rw [hHeap]; rfl)

theorem algorithmProto_adapter_init_equiv (kc syn : PeVal) (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/AlgorithmProto"
    let adapterCls := "com/alexvanyo/composelife/preferences/proto/AlgorithmProto$Companion$ADAPTER$1"
    let jh0 := ((({} : JvmHeap PeExt).alloc (.instance adapterCls [])).2.alloc
      (.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)])).2
    ∃ endSt,
      runJvmRes peBaseHooks 20 AlgorithmProto_Companion_ADAPTER_1_init_prog
        (peInitState [(0, .heapRef 0), (1, kc), (2, syn), (3, .heapRef 1)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "type" = some kc ∧
      endSt.jvmHeap.readField? (.heapRef 0) "syntax" = some syn ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultValue" = some (.heapRef 1) := by
  dsimp only; jvm_prove

theorem algorithmProto_adapter_fromValue_equiv (self : PeVal) (v : UInt32) :
    let jh := peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/AlgorithmProto" peAlgorithmNames
    ∃ endSt,
      runJvmRes peHooks1 20 AlgorithmProto_Companion_ADAPTER_1_fromValue_prog
        (peInitState [(0, self), (1, .i32 v)] jh) =
        some (peFromValueRes 6 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  obtain ⟨midSt, hMid, hHeap⟩ := algorithmProto_companion_fromValue_equiv (.heapRef 7) v
  have hComp : (peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/AlgorithmProto"
      peAlgorithmNames).get? 7 =
      some (.instance "com/alexvanyo/composelife/preferences/proto/AlgorithmProto$Companion" []) := rfl
  exact pe_fromValue_delegate AlgorithmProto_Companion_ADAPTER_1_fromValue_prog _ _ _ _ 1
    [(0, self), (1, .i32 v)] 7 v _ _ rfl (by simp [peInitState, initJvmState, setLocal]) rfl
    (fun locs => by
      generalize peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/AlgorithmProto"
        peAlgorithmNames = jh at hComp hMid hHeap ⊢
      change (match jh.get? 7 with
        | some (.instance c _) =>
          if c == "com/alexvanyo/composelife/preferences/proto/AlgorithmProto$Companion" then
            match runJvmRes peBaseHooks 20 AlgorithmProto_Companion_fromValue_prog
              (peInitState [(0, .heapRef 7), (1, .i32 v)] jh) with
            | some (retVal, endSt) => Sum.inl (some (JvmState.mk 3 [retVal] locs endSt.jvmHeap ()))
            | none => Sum.inr none
          else Sum.inr none
        | _ => Sum.inr none) = _
      rw [hComp, hMid]; dsimp only; rw [hHeap]; rfl)

theorem algorithmProto_adapter_fromValue_wireEnum_equiv (v : UInt32) :
    let jh := peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/AlgorithmProto" peAlgorithmNames
    ∃ endSt,
      runJvmRes peHooks 25 AlgorithmProto_Companion_ADAPTER_1_fromValue_1_prog
        (peInitState [(0, .heapRef 8), (1, .i32 v)] jh) =
        some (peFromValueRes 6 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  obtain ⟨midSt, hMid, hHeap⟩ := algorithmProto_adapter_fromValue_equiv (.heapRef 8) v
  have hAdp : (peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/AlgorithmProto"
      peAlgorithmNames).get? 8 =
      some (.instance "com/alexvanyo/composelife/preferences/proto/AlgorithmProto$Companion$ADAPTER$1"
        [("defaultValue", .heapRef 0), ("syntax", .ext .syntaxProto3),
         ("type", .ext (.kclass "com/alexvanyo/composelife/preferences/proto/AlgorithmProto"))]) := rfl
  have hCast := peEvalCheckCast_fromValueRes_wireEnum
    "com/alexvanyo/composelife/preferences/proto/AlgorithmProto" peAlgorithmNames rfl v
  exact pe_adapter_wireEnum_delegate AlgorithmProto_Companion_ADAPTER_1_fromValue_1_prog _ _ 8 v _ _
    rfl (fun locs => by
      generalize peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/AlgorithmProto"
        peAlgorithmNames = jh at hAdp hMid hHeap ⊢
      change (match jh.get? 8 with
        | some (.instance c _) =>
          if c == "com/alexvanyo/composelife/preferences/proto/AlgorithmProto$Companion$ADAPTER$1" then
            match runJvmRes peHooks1 20 AlgorithmProto_Companion_ADAPTER_1_fromValue_prog
              (peInitState [(0, .heapRef 8), (1, .i32 v)] jh) with
            | some (retVal, endSt) => Sum.inl (some (JvmState.mk 3 [retVal] locs endSt.jvmHeap ()))
            | none => Sum.inr none
          else Sum.inr none
        | _ => Sum.inr none) = _
      rw [hAdp, hMid]; dsimp only; rw [hHeap]; rfl) hCast

theorem algorithmProto_clinit_equiv :
    ∃ endSt,
      runJvmRes peHooks 200 AlgorithmProto_clinit_prog (peInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap =
        peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/AlgorithmProto" peAlgorithmNames := by
  jvm_prove

/-! ### `CurrentShapeTypeProto` (14 programs) -/

theorem currentShapeTypeProto_init_equiv (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto"
    let jh0 := (({} : JvmHeap PeExt).alloc (.instance cls [])).2
    ∃ endSt,
      runJvmRes peBaseHooks 20 CurrentShapeTypeProto_init_prog
        (peInitState [(0, .heapRef 0), (1, .str name), (2, .i32 ord), (3, .i32 v)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "value" = some (.i32 v) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "ordinal" = some (.i32 ord) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str name) := by
  dsimp only; jvm_prove

theorem currentShapeTypeProto_getValue_equiv (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto"
    let jh0 := (({} : JvmHeap PeExt).alloc
      (.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)])).2
    ∃ endSt,
      runJvmRes peBaseHooks 10 CurrentShapeTypeProto_getValue_prog
        (peInitState [(0, .heapRef 0)] jh0) = some (.i32 v, endSt) := by
  dsimp only; jvm_prove

theorem currentShapeTypeProto_values_equiv (elems : Array PeVal) :
    let cls := "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto"
    let jh0 := ((({} : JvmHeap PeExt).alloc (.objArray cls elems)).2).setStatic
      cls "$VALUES" (.heapRef 0)
    ∃ endSt,
      runJvmRes peBaseHooks 15 CurrentShapeTypeProto_values_prog (peInitState [] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.objArray cls elems) := by
  dsimp only; jvm_prove

theorem currentShapeTypeProto_valueOf_equiv (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto"
    let jhHit : JvmHeap PeExt :=
      ⟨#[.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)]],
       [(cls, name, .heapRef 0)]⟩
    (∃ endSt,
      runJvmRes peBaseHooks 15 CurrentShapeTypeProto_valueOf_prog
        (peInitState [(0, .str name)] jhHit) = some (.heapRef 0, endSt)) ∧
    runJvmRes peBaseHooks 15 CurrentShapeTypeProto_valueOf_prog
      (peInitState [(0, .str name)] {}) = none :=
  pe_valueOf_general CurrentShapeTypeProto_valueOf_prog
    "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto" name ord v rfl

theorem currentShapeTypeProto_getEntries_equiv (entriesVal : PeVal) :
    let cls := "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto"
    let jh0 := ({} : JvmHeap PeExt).setStatic cls "$ENTRIES" entriesVal
    ∃ endSt,
      runJvmRes peBaseHooks 10 CurrentShapeTypeProto_getEntries_prog (peInitState [] jh0) =
        some (entriesVal, endSt) := by
  dsimp only; jvm_prove

theorem currentShapeTypeProto__values_equiv (v0 v1 : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto"
    let jh0 := peEnumConstantsHeap cls
      [("CURRENT_SHAPE_TYPE_UNKNOWN", v0), ("ROUND_RECTANGLE", v1)]
    ∃ endSt,
      runJvmRes peBaseHooks 40 CurrentShapeTypeProto__values_prog (peInitState [] jh0) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.get? 2 = some (.objArray cls #[.heapRef 0, .heapRef 1]) := by
  dsimp only; jvm_prove

theorem currentShapeTypeProto_companion_init_equiv :
    let compCls := "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto$Companion"
    let jh0 := (({} : JvmHeap PeExt).alloc (.instance compCls [])).2
    ∃ endSt,
      runJvmRes peBaseHooks 10 CurrentShapeTypeProto_Companion_init_prog
        (peInitState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem currentShapeTypeProto_companion_init_1_equiv (marker : PeVal) :
    let compCls := "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto$Companion"
    let jh0 := (({} : JvmHeap PeExt).alloc (.instance compCls [])).2
    ∃ endSt,
      runJvmRes peHooks1 10 CurrentShapeTypeProto_Companion_init_1_prog
        (peInitState [(0, .heapRef 0), (1, marker)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem currentShapeTypeProto_companion_fromValue_equiv (comp : PeVal) (v : UInt32) :
    let jh := peEnumInitHeap
      "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto" peCurrentShapeTypeNames
    ∃ endSt,
      runJvmRes peBaseHooks 20 CurrentShapeTypeProto_Companion_fromValue_prog
        (peInitState [(0, comp), (1, .i32 v)] jh) =
        some (peFromValueRes 2 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  match hvn : v.toNat with
  | 0 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4] 6 2 7 _ "CURRENT_SHAPE_TYPE_UNKNOWN" _ comp 0 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | 1 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4] 6 4 7 _ "ROUND_RECTANGLE" _ comp 1 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | n + 2 =>
    have hge : 2 ≤ v.toNat := by omega
    have hres : peFromValueRes 2 v = .null := by unfold peFromValueRes; simp [Nat.not_lt.mpr hge]
    rw [hres]
    exact pe_tableswitch_default _ [2, 4] 6 comp v _ rfl rfl rfl rfl hge

theorem currentShapeTypeProto_fromValue_equiv (v : UInt32) :
    let jh := peEnumInitHeap
      "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto" peCurrentShapeTypeNames
    ∃ endSt,
      runJvmRes peHooks1 20 CurrentShapeTypeProto_fromValue_prog (peInitState [(0, .i32 v)] jh) =
        some (peFromValueRes 2 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  obtain ⟨midSt, hMid, hHeap⟩ := currentShapeTypeProto_companion_fromValue_equiv (.heapRef 3) v
  have hComp : (peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto"
      peCurrentShapeTypeNames).get? 3 =
      some (.instance "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto$Companion" []) := rfl
  exact pe_fromValue_delegate CurrentShapeTypeProto_fromValue_prog _ _ _ _ 0 [(0, .i32 v)] 3 v _ _
    rfl (by simp [peInitState, initJvmState, setLocal]) rfl (fun locs => by
      generalize peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto"
        peCurrentShapeTypeNames = jh at hComp hMid hHeap ⊢
      change (match jh.get? 3 with
        | some (.instance c _) =>
          if c == "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto$Companion" then
            match runJvmRes peBaseHooks 20 CurrentShapeTypeProto_Companion_fromValue_prog
              (peInitState [(0, .heapRef 3), (1, .i32 v)] jh) with
            | some (retVal, endSt) => Sum.inl (some (JvmState.mk 3 [retVal] locs endSt.jvmHeap ()))
            | none => Sum.inr none
          else Sum.inr none
        | _ => Sum.inr none) = _
      rw [hComp, hMid]; dsimp only; rw [hHeap]; rfl)

theorem currentShapeTypeProto_adapter_init_equiv (kc syn : PeVal) (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto"
    let adapterCls := "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto$Companion$ADAPTER$1"
    let jh0 := ((({} : JvmHeap PeExt).alloc (.instance adapterCls [])).2.alloc
      (.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)])).2
    ∃ endSt,
      runJvmRes peBaseHooks 20 CurrentShapeTypeProto_Companion_ADAPTER_1_init_prog
        (peInitState [(0, .heapRef 0), (1, kc), (2, syn), (3, .heapRef 1)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "type" = some kc ∧
      endSt.jvmHeap.readField? (.heapRef 0) "syntax" = some syn ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultValue" = some (.heapRef 1) := by
  dsimp only; jvm_prove

theorem currentShapeTypeProto_adapter_fromValue_equiv (self : PeVal) (v : UInt32) :
    let jh := peEnumInitHeap
      "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto" peCurrentShapeTypeNames
    ∃ endSt,
      runJvmRes peHooks1 20 CurrentShapeTypeProto_Companion_ADAPTER_1_fromValue_prog
        (peInitState [(0, self), (1, .i32 v)] jh) =
        some (peFromValueRes 2 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  obtain ⟨midSt, hMid, hHeap⟩ := currentShapeTypeProto_companion_fromValue_equiv (.heapRef 3) v
  have hComp : (peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto"
      peCurrentShapeTypeNames).get? 3 =
      some (.instance "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto$Companion" []) := rfl
  exact pe_fromValue_delegate CurrentShapeTypeProto_Companion_ADAPTER_1_fromValue_prog _ _ _ _ 1
    [(0, self), (1, .i32 v)] 3 v _ _ rfl (by simp [peInitState, initJvmState, setLocal]) rfl
    (fun locs => by
      generalize peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto"
        peCurrentShapeTypeNames = jh at hComp hMid hHeap ⊢
      change (match jh.get? 3 with
        | some (.instance c _) =>
          if c == "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto$Companion" then
            match runJvmRes peBaseHooks 20 CurrentShapeTypeProto_Companion_fromValue_prog
              (peInitState [(0, .heapRef 3), (1, .i32 v)] jh) with
            | some (retVal, endSt) => Sum.inl (some (JvmState.mk 3 [retVal] locs endSt.jvmHeap ()))
            | none => Sum.inr none
          else Sum.inr none
        | _ => Sum.inr none) = _
      rw [hComp, hMid]; dsimp only; rw [hHeap]; rfl)

theorem currentShapeTypeProto_adapter_fromValue_wireEnum_equiv (v : UInt32) :
    let jh := peEnumInitHeap
      "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto" peCurrentShapeTypeNames
    ∃ endSt,
      runJvmRes peHooks 25 CurrentShapeTypeProto_Companion_ADAPTER_1_fromValue_1_prog
        (peInitState [(0, .heapRef 4), (1, .i32 v)] jh) =
        some (peFromValueRes 2 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  obtain ⟨midSt, hMid, hHeap⟩ := currentShapeTypeProto_adapter_fromValue_equiv (.heapRef 4) v
  have hAdp : (peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto"
      peCurrentShapeTypeNames).get? 4 =
      some (.instance
        "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto$Companion$ADAPTER$1"
        [("defaultValue", .heapRef 0), ("syntax", .ext .syntaxProto3),
         ("type", .ext (.kclass "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto"))]) := rfl
  have hCast := peEvalCheckCast_fromValueRes_wireEnum
    "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto" peCurrentShapeTypeNames rfl v
  exact pe_adapter_wireEnum_delegate CurrentShapeTypeProto_Companion_ADAPTER_1_fromValue_1_prog _ _ 4 v _ _
    rfl (fun locs => by
      generalize peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto"
        peCurrentShapeTypeNames = jh at hAdp hMid hHeap ⊢
      change (match jh.get? 4 with
        | some (.instance c _) =>
          if c == "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto$Companion$ADAPTER$1" then
            match runJvmRes peHooks1 20 CurrentShapeTypeProto_Companion_ADAPTER_1_fromValue_prog
              (peInitState [(0, .heapRef 4), (1, .i32 v)] jh) with
            | some (retVal, endSt) => Sum.inl (some (JvmState.mk 3 [retVal] locs endSt.jvmHeap ()))
            | none => Sum.inr none
          else Sum.inr none
        | _ => Sum.inr none) = _
      rw [hAdp, hMid]; dsimp only; rw [hHeap]; rfl) hCast

theorem currentShapeTypeProto_clinit_equiv :
    ∃ endSt,
      runJvmRes peHooks 120 CurrentShapeTypeProto_clinit_prog (peInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap = peEnumInitHeap
        "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto" peCurrentShapeTypeNames := by
  jvm_prove

/-! ### `DarkThemeConfigProto` (14 programs) -/

theorem darkThemeConfigProto_init_equiv (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto"
    let jh0 := (({} : JvmHeap PeExt).alloc (.instance cls [])).2
    ∃ endSt,
      runJvmRes peBaseHooks 20 DarkThemeConfigProto_init_prog
        (peInitState [(0, .heapRef 0), (1, .str name), (2, .i32 ord), (3, .i32 v)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "value" = some (.i32 v) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "ordinal" = some (.i32 ord) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str name) := by
  dsimp only; jvm_prove

theorem darkThemeConfigProto_getValue_equiv (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto"
    let jh0 := (({} : JvmHeap PeExt).alloc
      (.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)])).2
    ∃ endSt,
      runJvmRes peBaseHooks 10 DarkThemeConfigProto_getValue_prog
        (peInitState [(0, .heapRef 0)] jh0) = some (.i32 v, endSt) := by
  dsimp only; jvm_prove

theorem darkThemeConfigProto_values_equiv (elems : Array PeVal) :
    let cls := "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto"
    let jh0 := ((({} : JvmHeap PeExt).alloc (.objArray cls elems)).2).setStatic
      cls "$VALUES" (.heapRef 0)
    ∃ endSt,
      runJvmRes peBaseHooks 15 DarkThemeConfigProto_values_prog (peInitState [] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.objArray cls elems) := by
  dsimp only; jvm_prove

theorem darkThemeConfigProto_valueOf_equiv (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto"
    let jhHit : JvmHeap PeExt :=
      ⟨#[.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)]],
       [(cls, name, .heapRef 0)]⟩
    (∃ endSt,
      runJvmRes peBaseHooks 15 DarkThemeConfigProto_valueOf_prog
        (peInitState [(0, .str name)] jhHit) = some (.heapRef 0, endSt)) ∧
    runJvmRes peBaseHooks 15 DarkThemeConfigProto_valueOf_prog
      (peInitState [(0, .str name)] {}) = none :=
  pe_valueOf_general DarkThemeConfigProto_valueOf_prog
    "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto" name ord v rfl

theorem darkThemeConfigProto_getEntries_equiv (entriesVal : PeVal) :
    let cls := "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto"
    let jh0 := ({} : JvmHeap PeExt).setStatic cls "$ENTRIES" entriesVal
    ∃ endSt,
      runJvmRes peBaseHooks 10 DarkThemeConfigProto_getEntries_prog (peInitState [] jh0) =
        some (entriesVal, endSt) := by
  dsimp only; jvm_prove

theorem darkThemeConfigProto__values_equiv (v0 v1 v2 v3 : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto"
    let jh0 := peEnumConstantsHeap cls
      [("DARK_THEME_UNKNOWN", v0), ("SYSTEM", v1), ("LIGHT", v2), ("DARK", v3)]
    ∃ endSt,
      runJvmRes peBaseHooks 60 DarkThemeConfigProto__values_prog (peInitState [] jh0) =
        some (.heapRef 4, endSt) ∧
      endSt.jvmHeap.get? 4 =
        some (.objArray cls #[.heapRef 0, .heapRef 1, .heapRef 2, .heapRef 3]) := by
  dsimp only; jvm_prove

theorem darkThemeConfigProto_companion_init_equiv :
    let compCls := "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto$Companion"
    let jh0 := (({} : JvmHeap PeExt).alloc (.instance compCls [])).2
    ∃ endSt,
      runJvmRes peBaseHooks 10 DarkThemeConfigProto_Companion_init_prog
        (peInitState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem darkThemeConfigProto_companion_init_1_equiv (marker : PeVal) :
    let compCls := "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto$Companion"
    let jh0 := (({} : JvmHeap PeExt).alloc (.instance compCls [])).2
    ∃ endSt,
      runJvmRes peHooks1 10 DarkThemeConfigProto_Companion_init_1_prog
        (peInitState [(0, .heapRef 0), (1, marker)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem darkThemeConfigProto_companion_fromValue_equiv (comp : PeVal) (v : UInt32) :
    let jh := peEnumInitHeap
      "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto" peDarkThemeConfigNames
    ∃ endSt,
      runJvmRes peBaseHooks 20 DarkThemeConfigProto_Companion_fromValue_prog
        (peInitState [(0, comp), (1, .i32 v)] jh) =
        some (peFromValueRes 4 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  match hvn : v.toNat with
  | 0 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8] 10 2 11 _ "DARK_THEME_UNKNOWN" _ comp 0 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | 1 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8] 10 4 11 _ "SYSTEM" _ comp 1 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | 2 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8] 10 6 11 _ "LIGHT" _ comp 2 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | 3 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8] 10 8 11 _ "DARK" _ comp 3 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | n + 4 =>
    have hge : 4 ≤ v.toNat := by omega
    have hres : peFromValueRes 4 v = .null := by unfold peFromValueRes; simp [Nat.not_lt.mpr hge]
    rw [hres]
    exact pe_tableswitch_default _ [2, 4, 6, 8] 10 comp v _ rfl rfl rfl rfl hge

theorem darkThemeConfigProto_fromValue_equiv (v : UInt32) :
    let jh := peEnumInitHeap
      "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto" peDarkThemeConfigNames
    ∃ endSt,
      runJvmRes peHooks1 20 DarkThemeConfigProto_fromValue_prog (peInitState [(0, .i32 v)] jh) =
        some (peFromValueRes 4 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  obtain ⟨midSt, hMid, hHeap⟩ := darkThemeConfigProto_companion_fromValue_equiv (.heapRef 5) v
  have hComp : (peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto"
      peDarkThemeConfigNames).get? 5 =
      some (.instance "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto$Companion" []) := rfl
  exact pe_fromValue_delegate DarkThemeConfigProto_fromValue_prog _ _ _ _ 0 [(0, .i32 v)] 5 v _ _
    rfl (by simp [peInitState, initJvmState, setLocal]) rfl (fun locs => by
      generalize peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto"
        peDarkThemeConfigNames = jh at hComp hMid hHeap ⊢
      change (match jh.get? 5 with
        | some (.instance c _) =>
          if c == "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto$Companion" then
            match runJvmRes peBaseHooks 20 DarkThemeConfigProto_Companion_fromValue_prog
              (peInitState [(0, .heapRef 5), (1, .i32 v)] jh) with
            | some (retVal, endSt) => Sum.inl (some (JvmState.mk 3 [retVal] locs endSt.jvmHeap ()))
            | none => Sum.inr none
          else Sum.inr none
        | _ => Sum.inr none) = _
      rw [hComp, hMid]; dsimp only; rw [hHeap]; rfl)

theorem darkThemeConfigProto_adapter_init_equiv (kc syn : PeVal) (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto"
    let adapterCls := "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto$Companion$ADAPTER$1"
    let jh0 := ((({} : JvmHeap PeExt).alloc (.instance adapterCls [])).2.alloc
      (.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)])).2
    ∃ endSt,
      runJvmRes peBaseHooks 20 DarkThemeConfigProto_Companion_ADAPTER_1_init_prog
        (peInitState [(0, .heapRef 0), (1, kc), (2, syn), (3, .heapRef 1)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "type" = some kc ∧
      endSt.jvmHeap.readField? (.heapRef 0) "syntax" = some syn ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultValue" = some (.heapRef 1) := by
  dsimp only; jvm_prove

theorem darkThemeConfigProto_adapter_fromValue_equiv (self : PeVal) (v : UInt32) :
    let jh := peEnumInitHeap
      "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto" peDarkThemeConfigNames
    ∃ endSt,
      runJvmRes peHooks1 20 DarkThemeConfigProto_Companion_ADAPTER_1_fromValue_prog
        (peInitState [(0, self), (1, .i32 v)] jh) =
        some (peFromValueRes 4 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  obtain ⟨midSt, hMid, hHeap⟩ := darkThemeConfigProto_companion_fromValue_equiv (.heapRef 5) v
  have hComp : (peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto"
      peDarkThemeConfigNames).get? 5 =
      some (.instance "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto$Companion" []) := rfl
  exact pe_fromValue_delegate DarkThemeConfigProto_Companion_ADAPTER_1_fromValue_prog _ _ _ _ 1
    [(0, self), (1, .i32 v)] 5 v _ _ rfl (by simp [peInitState, initJvmState, setLocal]) rfl
    (fun locs => by
      generalize peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto"
        peDarkThemeConfigNames = jh at hComp hMid hHeap ⊢
      change (match jh.get? 5 with
        | some (.instance c _) =>
          if c == "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto$Companion" then
            match runJvmRes peBaseHooks 20 DarkThemeConfigProto_Companion_fromValue_prog
              (peInitState [(0, .heapRef 5), (1, .i32 v)] jh) with
            | some (retVal, endSt) => Sum.inl (some (JvmState.mk 3 [retVal] locs endSt.jvmHeap ()))
            | none => Sum.inr none
          else Sum.inr none
        | _ => Sum.inr none) = _
      rw [hComp, hMid]; dsimp only; rw [hHeap]; rfl)

theorem darkThemeConfigProto_adapter_fromValue_wireEnum_equiv (v : UInt32) :
    let jh := peEnumInitHeap
      "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto" peDarkThemeConfigNames
    ∃ endSt,
      runJvmRes peHooks 25 DarkThemeConfigProto_Companion_ADAPTER_1_fromValue_1_prog
        (peInitState [(0, .heapRef 6), (1, .i32 v)] jh) =
        some (peFromValueRes 4 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  obtain ⟨midSt, hMid, hHeap⟩ := darkThemeConfigProto_adapter_fromValue_equiv (.heapRef 6) v
  have hAdp : (peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto"
      peDarkThemeConfigNames).get? 6 =
      some (.instance
        "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto$Companion$ADAPTER$1"
        [("defaultValue", .heapRef 0), ("syntax", .ext .syntaxProto3),
         ("type", .ext (.kclass "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto"))]) := rfl
  have hCast := peEvalCheckCast_fromValueRes_wireEnum
    "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto" peDarkThemeConfigNames rfl v
  exact pe_adapter_wireEnum_delegate DarkThemeConfigProto_Companion_ADAPTER_1_fromValue_1_prog _ _ 6 v _ _
    rfl (fun locs => by
      generalize peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto"
        peDarkThemeConfigNames = jh at hAdp hMid hHeap ⊢
      change (match jh.get? 6 with
        | some (.instance c _) =>
          if c == "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto$Companion$ADAPTER$1" then
            match runJvmRes peHooks1 20 DarkThemeConfigProto_Companion_ADAPTER_1_fromValue_prog
              (peInitState [(0, .heapRef 6), (1, .i32 v)] jh) with
            | some (retVal, endSt) => Sum.inl (some (JvmState.mk 3 [retVal] locs endSt.jvmHeap ()))
            | none => Sum.inr none
          else Sum.inr none
        | _ => Sum.inr none) = _
      rw [hAdp, hMid]; dsimp only; rw [hHeap]; rfl) hCast

theorem darkThemeConfigProto_clinit_equiv :
    ∃ endSt,
      runJvmRes peHooks 160 DarkThemeConfigProto_clinit_prog (peInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap = peEnumInitHeap
        "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto" peDarkThemeConfigNames := by
  jvm_prove

/-! ### `QuickAccessSettingProto` (14 programs) -/

theorem quickAccessSettingProto_init_equiv (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto"
    let jh0 := (({} : JvmHeap PeExt).alloc (.instance cls [])).2
    ∃ endSt,
      runJvmRes peBaseHooks 20 QuickAccessSettingProto_init_prog
        (peInitState [(0, .heapRef 0), (1, .str name), (2, .i32 ord), (3, .i32 v)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "value" = some (.i32 v) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "ordinal" = some (.i32 ord) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str name) := by
  dsimp only; jvm_prove

theorem quickAccessSettingProto_getValue_equiv (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto"
    let jh0 := (({} : JvmHeap PeExt).alloc
      (.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)])).2
    ∃ endSt,
      runJvmRes peBaseHooks 10 QuickAccessSettingProto_getValue_prog
        (peInitState [(0, .heapRef 0)] jh0) = some (.i32 v, endSt) := by
  dsimp only; jvm_prove

theorem quickAccessSettingProto_values_equiv (elems : Array PeVal) :
    let cls := "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto"
    let jh0 := ((({} : JvmHeap PeExt).alloc (.objArray cls elems)).2).setStatic
      cls "$VALUES" (.heapRef 0)
    ∃ endSt,
      runJvmRes peBaseHooks 15 QuickAccessSettingProto_values_prog (peInitState [] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.objArray cls elems) := by
  dsimp only; jvm_prove

theorem quickAccessSettingProto_valueOf_equiv (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto"
    let jhHit : JvmHeap PeExt :=
      ⟨#[.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)]],
       [(cls, name, .heapRef 0)]⟩
    (∃ endSt,
      runJvmRes peBaseHooks 15 QuickAccessSettingProto_valueOf_prog
        (peInitState [(0, .str name)] jhHit) = some (.heapRef 0, endSt)) ∧
    runJvmRes peBaseHooks 15 QuickAccessSettingProto_valueOf_prog
      (peInitState [(0, .str name)] {}) = none :=
  pe_valueOf_general QuickAccessSettingProto_valueOf_prog
    "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" name ord v rfl

theorem quickAccessSettingProto_getEntries_equiv (entriesVal : PeVal) :
    let cls := "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto"
    let jh0 := ({} : JvmHeap PeExt).setStatic cls "$ENTRIES" entriesVal
    ∃ endSt,
      runJvmRes peBaseHooks 10 QuickAccessSettingProto_getEntries_prog (peInitState [] jh0) =
        some (entriesVal, endSt) := by
  dsimp only; jvm_prove

theorem quickAccessSettingProto__values_equiv
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto"
    let jh0 := peEnumConstantsHeap cls
      [ ("SETTINGS_UNKNOWN", v0),
        ("ALGORITHM_IMPLEMENTATION", v1),
        ("DARK_THEME_CONFIG", v2),
        ("CELL_SHAPE_CONFIG", v3),
        ("DISABLE_AGSL", v4),
        ("DISABLE_OPENGL", v5),
        ("DO_NOT_KEEP_PROCESS", v6),
        ("ENABLE_CLIPBOARD_WATCHING", v7),
        ("CLIPBOARD_WATCHING_ONBOARDING_COMPLETED", v8),
        ("SYNCHRONIZE_PATTERN_COLLECTION_ON_METERED_NETWORK", v9),
        ("PATTERN_COLLECTIONS_SYNCHRONIZATION_PERIOD", v10),
        ("ENABLE_WINDOW_SHAPE_CLIPPING", v11),
        ("CELL_STATE_PRUNING_PERIOD", v12) ]
    ∃ endSt,
      runJvmRes peBaseHooks 100 QuickAccessSettingProto__values_prog (peInitState [] jh0) =
        some (.heapRef 13, endSt) ∧
      endSt.jvmHeap.get? 13 =
        some (.objArray cls
          #[.heapRef 0, .heapRef 1, .heapRef 2, .heapRef 3, .heapRef 4, .heapRef 5, .heapRef 6,
            .heapRef 7, .heapRef 8, .heapRef 9, .heapRef 10, .heapRef 11, .heapRef 12]) := by
  dsimp only; jvm_prove

theorem quickAccessSettingProto_companion_init_equiv :
    let compCls := "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto$Companion"
    let jh0 := (({} : JvmHeap PeExt).alloc (.instance compCls [])).2
    ∃ endSt,
      runJvmRes peBaseHooks 10 QuickAccessSettingProto_Companion_init_prog
        (peInitState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem quickAccessSettingProto_companion_init_1_equiv (marker : PeVal) :
    let compCls := "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto$Companion"
    let jh0 := (({} : JvmHeap PeExt).alloc (.instance compCls [])).2
    ∃ endSt,
      runJvmRes peHooks1 10 QuickAccessSettingProto_Companion_init_1_prog
        (peInitState [(0, .heapRef 0), (1, marker)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem quickAccessSettingProto_companion_fromValue_equiv (comp : PeVal) (v : UInt32) :
    let jh := peEnumInitHeap
      "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" peQuickAccessSettingNames
    ∃ endSt,
      runJvmRes peBaseHooks 20 QuickAccessSettingProto_Companion_fromValue_prog
        (peInitState [(0, comp), (1, .i32 v)] jh) =
        some (peFromValueRes 13 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  match hvn : v.toNat with
  | 0 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] 28 2 29
      _ "SETTINGS_UNKNOWN" _ comp 0 _ _ rfl rfl rfl rfl rfl rfl rfl
  | 1 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] 28 4 29
      _ "ALGORITHM_IMPLEMENTATION" _ comp 1 _ _ rfl rfl rfl rfl rfl rfl rfl
  | 2 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] 28 6 29
      _ "DARK_THEME_CONFIG" _ comp 2 _ _ rfl rfl rfl rfl rfl rfl rfl
  | 3 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] 28 8 29
      _ "CELL_SHAPE_CONFIG" _ comp 3 _ _ rfl rfl rfl rfl rfl rfl rfl
  | 4 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] 28 10 29
      _ "DISABLE_AGSL" _ comp 4 _ _ rfl rfl rfl rfl rfl rfl rfl
  | 5 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] 28 12 29
      _ "DISABLE_OPENGL" _ comp 5 _ _ rfl rfl rfl rfl rfl rfl rfl
  | 6 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] 28 14 29
      _ "DO_NOT_KEEP_PROCESS" _ comp 6 _ _ rfl rfl rfl rfl rfl rfl rfl
  | 7 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] 28 16 29
      _ "ENABLE_CLIPBOARD_WATCHING" _ comp 7 _ _ rfl rfl rfl rfl rfl rfl rfl
  | 8 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] 28 18 29
      _ "CLIPBOARD_WATCHING_ONBOARDING_COMPLETED" _ comp 8 _ _ rfl rfl rfl rfl rfl rfl rfl
  | 9 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] 28 20 29
      _ "SYNCHRONIZE_PATTERN_COLLECTION_ON_METERED_NETWORK" _ comp 9 _ _ rfl rfl rfl rfl rfl rfl rfl
  | 10 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] 28 22 29
      _ "PATTERN_COLLECTIONS_SYNCHRONIZATION_PERIOD" _ comp 10 _ _ rfl rfl rfl rfl rfl rfl rfl
  | 11 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] 28 24 29
      _ "ENABLE_WINDOW_SHAPE_CLIPPING" _ comp 11 _ _ rfl rfl rfl rfl rfl rfl rfl
  | 12 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] 28 26 29
      _ "CELL_STATE_PRUNING_PERIOD" _ comp 12 _ _ rfl rfl rfl rfl rfl rfl rfl
  | n + 13 =>
    have hge : 13 ≤ v.toNat := by omega
    have hres : peFromValueRes 13 v = .null := by unfold peFromValueRes; simp [Nat.not_lt.mpr hge]
    rw [hres]
    exact pe_tableswitch_default _ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] 28 comp v _
      rfl rfl rfl rfl hge

theorem quickAccessSettingProto_fromValue_equiv (v : UInt32) :
    let jh := peEnumInitHeap
      "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" peQuickAccessSettingNames
    ∃ endSt,
      runJvmRes peHooks1 20 QuickAccessSettingProto_fromValue_prog (peInitState [(0, .i32 v)] jh) =
        some (peFromValueRes 13 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  obtain ⟨midSt, hMid, hHeap⟩ := quickAccessSettingProto_companion_fromValue_equiv (.heapRef 14) v
  have hComp : (peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto"
      peQuickAccessSettingNames).get? 14 =
      some (.instance "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto$Companion" []) := rfl
  exact pe_fromValue_delegate QuickAccessSettingProto_fromValue_prog _ _ _ _ 0 [(0, .i32 v)] 14 v _ _
    rfl (by simp [peInitState, initJvmState, setLocal]) rfl (fun locs => by
      generalize peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto"
        peQuickAccessSettingNames = jh at hComp hMid hHeap ⊢
      change (match jh.get? 14 with
        | some (.instance c _) =>
          if c == "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto$Companion" then
            match runJvmRes peBaseHooks 20 QuickAccessSettingProto_Companion_fromValue_prog
              (peInitState [(0, .heapRef 14), (1, .i32 v)] jh) with
            | some (retVal, endSt) => Sum.inl (some (JvmState.mk 3 [retVal] locs endSt.jvmHeap ()))
            | none => Sum.inr none
          else Sum.inr none
        | _ => Sum.inr none) = _
      rw [hComp, hMid]; dsimp only; rw [hHeap]; rfl)

theorem quickAccessSettingProto_adapter_init_equiv (kc syn : PeVal) (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto"
    let adapterCls := "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto$Companion$ADAPTER$1"
    let jh0 := ((({} : JvmHeap PeExt).alloc (.instance adapterCls [])).2.alloc
      (.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)])).2
    ∃ endSt,
      runJvmRes peBaseHooks 20 QuickAccessSettingProto_Companion_ADAPTER_1_init_prog
        (peInitState [(0, .heapRef 0), (1, kc), (2, syn), (3, .heapRef 1)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "type" = some kc ∧
      endSt.jvmHeap.readField? (.heapRef 0) "syntax" = some syn ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultValue" = some (.heapRef 1) := by
  dsimp only; jvm_prove

theorem quickAccessSettingProto_adapter_fromValue_equiv (self : PeVal) (v : UInt32) :
    let jh := peEnumInitHeap
      "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" peQuickAccessSettingNames
    ∃ endSt,
      runJvmRes peHooks1 20 QuickAccessSettingProto_Companion_ADAPTER_1_fromValue_prog
        (peInitState [(0, self), (1, .i32 v)] jh) =
        some (peFromValueRes 13 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  obtain ⟨midSt, hMid, hHeap⟩ := quickAccessSettingProto_companion_fromValue_equiv (.heapRef 14) v
  have hComp : (peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto"
      peQuickAccessSettingNames).get? 14 =
      some (.instance "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto$Companion" []) := rfl
  exact pe_fromValue_delegate QuickAccessSettingProto_Companion_ADAPTER_1_fromValue_prog _ _ _ _ 1
    [(0, self), (1, .i32 v)] 14 v _ _ rfl (by simp [peInitState, initJvmState, setLocal]) rfl
    (fun locs => by
      generalize peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto"
        peQuickAccessSettingNames = jh at hComp hMid hHeap ⊢
      change (match jh.get? 14 with
        | some (.instance c _) =>
          if c == "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto$Companion" then
            match runJvmRes peBaseHooks 20 QuickAccessSettingProto_Companion_fromValue_prog
              (peInitState [(0, .heapRef 14), (1, .i32 v)] jh) with
            | some (retVal, endSt) => Sum.inl (some (JvmState.mk 3 [retVal] locs endSt.jvmHeap ()))
            | none => Sum.inr none
          else Sum.inr none
        | _ => Sum.inr none) = _
      rw [hComp, hMid]; dsimp only; rw [hHeap]; rfl)

theorem quickAccessSettingProto_adapter_fromValue_wireEnum_equiv (v : UInt32) :
    let jh := peEnumInitHeap
      "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" peQuickAccessSettingNames
    ∃ endSt,
      runJvmRes peHooks 25 QuickAccessSettingProto_Companion_ADAPTER_1_fromValue_1_prog
        (peInitState [(0, .heapRef 15), (1, .i32 v)] jh) =
        some (peFromValueRes 13 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  obtain ⟨midSt, hMid, hHeap⟩ := quickAccessSettingProto_adapter_fromValue_equiv (.heapRef 15) v
  have hAdp : (peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto"
      peQuickAccessSettingNames).get? 15 =
      some (.instance
        "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto$Companion$ADAPTER$1"
        [("defaultValue", .heapRef 0), ("syntax", .ext .syntaxProto3),
         ("type", .ext (.kclass "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto"))]) := rfl
  have hCast := peEvalCheckCast_fromValueRes_wireEnum
    "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" peQuickAccessSettingNames rfl v
  exact pe_adapter_wireEnum_delegate QuickAccessSettingProto_Companion_ADAPTER_1_fromValue_1_prog _ _ 15 v _ _
    rfl (fun locs => by
      generalize peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto"
        peQuickAccessSettingNames = jh at hAdp hMid hHeap ⊢
      change (match jh.get? 15 with
        | some (.instance c _) =>
          if c == "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto$Companion$ADAPTER$1" then
            match runJvmRes peHooks1 20 QuickAccessSettingProto_Companion_ADAPTER_1_fromValue_prog
              (peInitState [(0, .heapRef 15), (1, .i32 v)] jh) with
            | some (retVal, endSt) => Sum.inl (some (JvmState.mk 3 [retVal] locs endSt.jvmHeap ()))
            | none => Sum.inr none
          else Sum.inr none
        | _ => Sum.inr none) = _
      rw [hAdp, hMid]; dsimp only; rw [hHeap]; rfl) hCast

theorem quickAccessSettingProto_clinit_equiv :
    ∃ endSt,
      runJvmRes peHooks 300 QuickAccessSettingProto_clinit_prog (peInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap = peEnumInitHeap
        "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" peQuickAccessSettingNames := by
  jvm_prove

/-! ### `ToolConfigProto` (14 programs) -/

theorem toolConfigProto_init_equiv (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/ToolConfigProto"
    let jh0 := (({} : JvmHeap PeExt).alloc (.instance cls [])).2
    ∃ endSt,
      runJvmRes peBaseHooks 20 ToolConfigProto_init_prog
        (peInitState [(0, .heapRef 0), (1, .str name), (2, .i32 ord), (3, .i32 v)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "value" = some (.i32 v) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "ordinal" = some (.i32 ord) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str name) := by
  dsimp only; jvm_prove

theorem toolConfigProto_getValue_equiv (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/ToolConfigProto"
    let jh0 := (({} : JvmHeap PeExt).alloc
      (.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)])).2
    ∃ endSt,
      runJvmRes peBaseHooks 10 ToolConfigProto_getValue_prog
        (peInitState [(0, .heapRef 0)] jh0) = some (.i32 v, endSt) := by
  dsimp only; jvm_prove

theorem toolConfigProto_values_equiv (elems : Array PeVal) :
    let cls := "com/alexvanyo/composelife/preferences/proto/ToolConfigProto"
    let jh0 := ((({} : JvmHeap PeExt).alloc (.objArray cls elems)).2).setStatic
      cls "$VALUES" (.heapRef 0)
    ∃ endSt,
      runJvmRes peBaseHooks 15 ToolConfigProto_values_prog (peInitState [] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.objArray cls elems) := by
  dsimp only; jvm_prove

theorem toolConfigProto_valueOf_equiv (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/ToolConfigProto"
    let jhHit : JvmHeap PeExt :=
      ⟨#[.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)]],
       [(cls, name, .heapRef 0)]⟩
    (∃ endSt,
      runJvmRes peBaseHooks 15 ToolConfigProto_valueOf_prog
        (peInitState [(0, .str name)] jhHit) = some (.heapRef 0, endSt)) ∧
    runJvmRes peBaseHooks 15 ToolConfigProto_valueOf_prog
      (peInitState [(0, .str name)] {}) = none :=
  pe_valueOf_general ToolConfigProto_valueOf_prog
    "com/alexvanyo/composelife/preferences/proto/ToolConfigProto" name ord v rfl

theorem toolConfigProto_getEntries_equiv (entriesVal : PeVal) :
    let cls := "com/alexvanyo/composelife/preferences/proto/ToolConfigProto"
    let jh0 := ({} : JvmHeap PeExt).setStatic cls "$ENTRIES" entriesVal
    ∃ endSt,
      runJvmRes peBaseHooks 10 ToolConfigProto_getEntries_prog (peInitState [] jh0) =
        some (entriesVal, endSt) := by
  dsimp only; jvm_prove

theorem toolConfigProto__values_equiv (v0 v1 v2 v3 v4 v5 : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/ToolConfigProto"
    let jh0 := peEnumConstantsHeap cls
      [("TOOL_CONFIG_UNKNOWN", v0), ("PAN", v1), ("DRAW", v2),
       ("ERASE", v3), ("SELECT", v4), ("NONE", v5)]
    ∃ endSt,
      runJvmRes peBaseHooks 80 ToolConfigProto__values_prog (peInitState [] jh0) =
        some (.heapRef 6, endSt) ∧
      endSt.jvmHeap.get? 6 =
        some (.objArray cls #[.heapRef 0, .heapRef 1, .heapRef 2, .heapRef 3, .heapRef 4, .heapRef 5]) := by
  dsimp only; jvm_prove

theorem toolConfigProto_companion_init_equiv :
    let compCls := "com/alexvanyo/composelife/preferences/proto/ToolConfigProto$Companion"
    let jh0 := (({} : JvmHeap PeExt).alloc (.instance compCls [])).2
    ∃ endSt,
      runJvmRes peBaseHooks 10 ToolConfigProto_Companion_init_prog
        (peInitState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem toolConfigProto_companion_init_1_equiv (marker : PeVal) :
    let compCls := "com/alexvanyo/composelife/preferences/proto/ToolConfigProto$Companion"
    let jh0 := (({} : JvmHeap PeExt).alloc (.instance compCls [])).2
    ∃ endSt,
      runJvmRes peHooks1 10 ToolConfigProto_Companion_init_1_prog
        (peInitState [(0, .heapRef 0), (1, marker)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem toolConfigProto_companion_fromValue_equiv (comp : PeVal) (v : UInt32) :
    let jh := peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/ToolConfigProto" peToolConfigNames
    ∃ endSt,
      runJvmRes peBaseHooks 20 ToolConfigProto_Companion_fromValue_prog
        (peInitState [(0, comp), (1, .i32 v)] jh) =
        some (peFromValueRes 6 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  match hvn : v.toNat with
  | 0 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12] 14 2 15 _ "TOOL_CONFIG_UNKNOWN" _ comp 0 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | 1 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12] 14 4 15 _ "PAN" _ comp 1 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | 2 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12] 14 6 15 _ "DRAW" _ comp 2 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | 3 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12] 14 8 15 _ "ERASE" _ comp 3 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | 4 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12] 14 10 15 _ "SELECT" _ comp 4 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | 5 =>
    have hv := peUInt32_eq_of_toNat hvn; subst hv
    exact pe_tableswitch_hit _ [2, 4, 6, 8, 10, 12] 14 12 15 _ "NONE" _ comp 5 _ _
      rfl rfl rfl rfl rfl rfl rfl
  | n + 6 =>
    have hge : 6 ≤ v.toNat := by omega
    have hres : peFromValueRes 6 v = .null := by unfold peFromValueRes; simp [Nat.not_lt.mpr hge]
    rw [hres]
    exact pe_tableswitch_default _ [2, 4, 6, 8, 10, 12] 14 comp v _ rfl rfl rfl rfl hge

theorem toolConfigProto_fromValue_equiv (v : UInt32) :
    let jh := peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/ToolConfigProto" peToolConfigNames
    ∃ endSt,
      runJvmRes peHooks1 20 ToolConfigProto_fromValue_prog (peInitState [(0, .i32 v)] jh) =
        some (peFromValueRes 6 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  obtain ⟨midSt, hMid, hHeap⟩ := toolConfigProto_companion_fromValue_equiv (.heapRef 7) v
  have hComp : (peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/ToolConfigProto"
      peToolConfigNames).get? 7 =
      some (.instance "com/alexvanyo/composelife/preferences/proto/ToolConfigProto$Companion" []) := rfl
  exact pe_fromValue_delegate ToolConfigProto_fromValue_prog _ _ _ _ 0 [(0, .i32 v)] 7 v _ _
    rfl (by simp [peInitState, initJvmState, setLocal]) rfl (fun locs => by
      generalize peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/ToolConfigProto"
        peToolConfigNames = jh at hComp hMid hHeap ⊢
      change (match jh.get? 7 with
        | some (.instance c _) =>
          if c == "com/alexvanyo/composelife/preferences/proto/ToolConfigProto$Companion" then
            match runJvmRes peBaseHooks 20 ToolConfigProto_Companion_fromValue_prog
              (peInitState [(0, .heapRef 7), (1, .i32 v)] jh) with
            | some (retVal, endSt) => Sum.inl (some (JvmState.mk 3 [retVal] locs endSt.jvmHeap ()))
            | none => Sum.inr none
          else Sum.inr none
        | _ => Sum.inr none) = _
      rw [hComp, hMid]; dsimp only; rw [hHeap]; rfl)

theorem toolConfigProto_adapter_init_equiv (kc syn : PeVal) (name : String) (ord v : UInt32) :
    let cls := "com/alexvanyo/composelife/preferences/proto/ToolConfigProto"
    let adapterCls := "com/alexvanyo/composelife/preferences/proto/ToolConfigProto$Companion$ADAPTER$1"
    let jh0 := ((({} : JvmHeap PeExt).alloc (.instance adapterCls [])).2.alloc
      (.instance cls [("value", .i32 v), ("ordinal", .i32 ord), ("name", .str name)])).2
    ∃ endSt,
      runJvmRes peBaseHooks 20 ToolConfigProto_Companion_ADAPTER_1_init_prog
        (peInitState [(0, .heapRef 0), (1, kc), (2, syn), (3, .heapRef 1)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "type" = some kc ∧
      endSt.jvmHeap.readField? (.heapRef 0) "syntax" = some syn ∧
      endSt.jvmHeap.readField? (.heapRef 0) "defaultValue" = some (.heapRef 1) := by
  dsimp only; jvm_prove

theorem toolConfigProto_adapter_fromValue_equiv (self : PeVal) (v : UInt32) :
    let jh := peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/ToolConfigProto" peToolConfigNames
    ∃ endSt,
      runJvmRes peHooks1 20 ToolConfigProto_Companion_ADAPTER_1_fromValue_prog
        (peInitState [(0, self), (1, .i32 v)] jh) =
        some (peFromValueRes 6 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  obtain ⟨midSt, hMid, hHeap⟩ := toolConfigProto_companion_fromValue_equiv (.heapRef 7) v
  have hComp : (peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/ToolConfigProto"
      peToolConfigNames).get? 7 =
      some (.instance "com/alexvanyo/composelife/preferences/proto/ToolConfigProto$Companion" []) := rfl
  exact pe_fromValue_delegate ToolConfigProto_Companion_ADAPTER_1_fromValue_prog _ _ _ _ 1
    [(0, self), (1, .i32 v)] 7 v _ _ rfl (by simp [peInitState, initJvmState, setLocal]) rfl
    (fun locs => by
      generalize peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/ToolConfigProto"
        peToolConfigNames = jh at hComp hMid hHeap ⊢
      change (match jh.get? 7 with
        | some (.instance c _) =>
          if c == "com/alexvanyo/composelife/preferences/proto/ToolConfigProto$Companion" then
            match runJvmRes peBaseHooks 20 ToolConfigProto_Companion_fromValue_prog
              (peInitState [(0, .heapRef 7), (1, .i32 v)] jh) with
            | some (retVal, endSt) => Sum.inl (some (JvmState.mk 3 [retVal] locs endSt.jvmHeap ()))
            | none => Sum.inr none
          else Sum.inr none
        | _ => Sum.inr none) = _
      rw [hComp, hMid]; dsimp only; rw [hHeap]; rfl)

theorem toolConfigProto_adapter_fromValue_wireEnum_equiv (v : UInt32) :
    let jh := peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/ToolConfigProto" peToolConfigNames
    ∃ endSt,
      runJvmRes peHooks 25 ToolConfigProto_Companion_ADAPTER_1_fromValue_1_prog
        (peInitState [(0, .heapRef 8), (1, .i32 v)] jh) =
        some (peFromValueRes 6 v, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  obtain ⟨midSt, hMid, hHeap⟩ := toolConfigProto_adapter_fromValue_equiv (.heapRef 8) v
  have hAdp : (peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/ToolConfigProto"
      peToolConfigNames).get? 8 =
      some (.instance "com/alexvanyo/composelife/preferences/proto/ToolConfigProto$Companion$ADAPTER$1"
        [("defaultValue", .heapRef 0), ("syntax", .ext .syntaxProto3),
         ("type", .ext (.kclass "com/alexvanyo/composelife/preferences/proto/ToolConfigProto"))]) := rfl
  have hCast := peEvalCheckCast_fromValueRes_wireEnum
    "com/alexvanyo/composelife/preferences/proto/ToolConfigProto" peToolConfigNames rfl v
  exact pe_adapter_wireEnum_delegate ToolConfigProto_Companion_ADAPTER_1_fromValue_1_prog _ _ 8 v _ _
    rfl (fun locs => by
      generalize peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/ToolConfigProto"
        peToolConfigNames = jh at hAdp hMid hHeap ⊢
      change (match jh.get? 8 with
        | some (.instance c _) =>
          if c == "com/alexvanyo/composelife/preferences/proto/ToolConfigProto$Companion$ADAPTER$1" then
            match runJvmRes peHooks1 20 ToolConfigProto_Companion_ADAPTER_1_fromValue_prog
              (peInitState [(0, .heapRef 8), (1, .i32 v)] jh) with
            | some (retVal, endSt) => Sum.inl (some (JvmState.mk 3 [retVal] locs endSt.jvmHeap ()))
            | none => Sum.inr none
          else Sum.inr none
        | _ => Sum.inr none) = _
      rw [hAdp, hMid]; dsimp only; rw [hHeap]; rfl) hCast

theorem toolConfigProto_clinit_equiv :
    ∃ endSt,
      runJvmRes peHooks 200 ToolConfigProto_clinit_prog (peInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap =
        peEnumInitHeap "com/alexvanyo/composelife/preferences/proto/ToolConfigProto" peToolConfigNames := by
  jvm_prove

end PreferencesProto.KotlinJvmVerification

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

import Jvm.Tactics
import proofs.KotlinJvmEquiv.Common

namespace ParameterizedString.KotlinJvmVerification

open ParameterizedString.JvmVerification
open ParameterizedString.KotlinJvmBytecode

set_option maxRecDepth 4000

/-! ### Serializer Bridge Program Resolver & Hooks -/

/-- Program resolver mapping `$$serializer` bridge calls and `ParameterizedString$Companion.serializer`
to their lifted `*_prog` bodies. -/
def resolveSerializerProg : String → Option (List JvmInstr)
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString$Companion.get$cachedSerializer:()Lkotlinx/serialization/KSerializer;" =>
    some ParameterizedString_Companion_get_cachedSerializer_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString$BasicString$$serializer.serialize:(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString$BasicString;)V" =>
    some ParameterizedString_BasicString__serializer_serialize_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString$BasicString$$serializer.deserialize:(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString$BasicString;" =>
    some ParameterizedString_BasicString__serializer_deserialize_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$ParameterizedStringArg$$serializer.serialize:(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$ParameterizedStringArg;)V" =>
    some ParameterizedStringArgument_ParameterizedStringArg__serializer_serialize_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$ParameterizedStringArg$$serializer.deserialize:(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$ParameterizedStringArg;" =>
    some ParameterizedStringArgument_ParameterizedStringArg__serializer_deserialize_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$StringArg$$serializer.serialize:(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$StringArg;)V" =>
    some ParameterizedStringArgument_StringArg__serializer_serialize_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$StringArg$$serializer.deserialize:(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$StringArg;" =>
    some ParameterizedStringArgument_StringArg__serializer_deserialize_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$IntArg$$serializer.serialize:(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$IntArg;)V" =>
    some ParameterizedStringArgument_IntArg__serializer_serialize_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$IntArg$$serializer.deserialize:(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$IntArg;" =>
    some ParameterizedStringArgument_IntArg__serializer_deserialize_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$FloatArg$$serializer.serialize:(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$FloatArg;)V" =>
    some ParameterizedStringArgument_FloatArg__serializer_serialize_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$FloatArg$$serializer.deserialize:(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$FloatArg;" =>
    some ParameterizedStringArgument_FloatArg__serializer_deserialize_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$DoubleArg$$serializer.serialize:(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$DoubleArg;)V" =>
    some ParameterizedStringArgument_DoubleArg__serializer_serialize_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$DoubleArg$$serializer.deserialize:(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$DoubleArg;" =>
    some ParameterizedStringArgument_DoubleArg__serializer_deserialize_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$CharArg$$serializer.serialize:(Lkotlinx/serialization/encoding/Encoder;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$CharArg;)V" =>
    some ParameterizedStringArgument_CharArg__serializer_serialize_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$CharArg$$serializer.deserialize:(Lkotlinx/serialization/encoding/Decoder;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$CharArg;" =>
    some ParameterizedStringArgument_CharArg__serializer_deserialize_prog
  | _ => none

/-- Hooks for `$$serializer` bridge methods and `ParameterizedString$Companion.serializer`. -/
def psSerializerHooks (subFuel : Nat) : Jvm.JvmHooks PsExt PsHeap :=
  mkPsSerializerHooks resolveSerializerProg subFuel

/-! ### Reusable Fast-Execution Helpers for Serializers & Companions -/

theorem runWithHandlersFast_getstatic {hooks : Jvm.JvmHooks PsExt PsHeap}
    {f pc : Nat} {prog rest : List JvmInstr} {cls field desc : String} {st st' : PsState}
    (hs : Jvm.stepInstr hooks (.getstatic cls field desc) { st with pc := pc } = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResWithHandlersFast hooks [] (fun _ _ => none) (f + 1) prog pc
        (.getstatic cls field desc :: rest) st =
      Jvm.runJvmResWithHandlersFast hooks [] (fun _ _ => none) f prog (pc + 1) rest st' := by
  conv => lhs; unfold Jvm.runJvmResWithHandlersFast
  simp [Jvm.isBranchInstr, hs, hpc]

theorem runWithHandlersFast_invokestatic {hooks : Jvm.JvmHooks PsExt PsHeap}
    {f pc : Nat} {prog rest : List JvmInstr} {cls method desc : String} {st st' : PsState}
    (hs : Jvm.stepInstr hooks (.invokestatic cls method desc) { st with pc := pc } = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResWithHandlersFast hooks [] (fun _ _ => none) (f + 1) prog pc
        (.invokestatic cls method desc :: rest) st =
      Jvm.runJvmResWithHandlersFast hooks [] (fun _ _ => none) f prog (pc + 1) rest st' := by
  conv => lhs; unfold Jvm.runJvmResWithHandlersFast
  simp [Jvm.isBranchInstr, hs, hpc]

theorem runWithHandlersFast_invokespecial {hooks : Jvm.JvmHooks PsExt PsHeap}
    {f pc : Nat} {prog rest : List JvmInstr} {cls method desc : String} {st st' : PsState}
    (hs : Jvm.stepInstr hooks (.invokespecial cls method desc) { st with pc := pc } = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResWithHandlersFast hooks [] (fun _ _ => none) (f + 1) prog pc
        (.invokespecial cls method desc :: rest) st =
      Jvm.runJvmResWithHandlersFast hooks [] (fun _ _ => none) f prog (pc + 1) rest st' := by
  conv => lhs; unfold Jvm.runJvmResWithHandlersFast
  simp [Jvm.isBranchInstr, hs, hpc]

theorem runWithHandlersFast_tableswitch {hooks : Jvm.JvmHooks PsExt PsHeap}
    {f pc dflt tgt : Nat} {low : Int32} {targets : List Nat}
    {prog rest : List JvmInstr} {key : UInt32} {stk : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap} {pc0 : Nat}
    (htgt : Jvm.tableswitchTarget key low targets dflt = tgt) :
    Jvm.runJvmResWithHandlersFast hooks [] (fun _ _ => none) (f + 1) prog pc
        (.tableswitch low targets dflt :: rest) ⟨pc0, .i32 key :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResWithHandlersFast hooks [] (fun _ _ => none) f prog tgt (prog.drop tgt)
        ⟨tgt, stk, locs, jh, hp⟩ := by
  conv => lhs; unfold Jvm.runJvmResWithHandlersFast
  simp [Jvm.isBranchInstr, Jvm.dispatchBranch, htgt]

theorem runWithHandlersFast_athrow_uncaught {hooks : Jvm.JvmHooks PsExt PsHeap}
    {f pc pc0 exAddr : Nat} {prog rest : List JvmInstr} {stk : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap} {obj : Jvm.HeapObj PsExt}
    (hget : jh.get? exAddr = some obj) :
    Jvm.runJvmResWithHandlersFast hooks [] (fun _ _ => none) (f + 1) prog pc (.athrow :: rest)
        ⟨pc0, .heapRef exAddr :: stk, locs, jh, hp⟩ =
      some (.thrown (.heapRef exAddr), ⟨pc, .heapRef exAddr :: stk, locs, jh, hp⟩) := by
  conv => lhs; unfold Jvm.runJvmResWithHandlersFast
  simp [Jvm.dispatchException, Jvm.dispatchException.go, Jvm.isValidThrowableRef, hget]

theorem tableswitchTarget_basicString_unknown (badIdx : UInt32)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) (h1 : badIdx ≠ 1) :
    Jvm.tableswitchTarget badIdx (-1) [56, 59, 69] 86 = 86 := by
  unfold Jvm.tableswitchTarget
  have hlow : ((-1 : Int32).toInt) = -1 := by decide
  rw [hlow]
  have hne : ¬ (0 ≤ badIdx.toBitVec.toInt - (-1) ∧ badIdx.toBitVec.toInt - (-1) < ([56, 59, 69] : List Nat).length) := by
    intro ⟨hlo, hhi⟩
    simp only [List.length_cons, List.length_nil] at hhi
    have hcases : badIdx.toBitVec.toInt = -1 ∨ badIdx.toBitVec.toInt = 0 ∨ badIdx.toBitVec.toInt = 1 := by omega
    rcases hcases with hc | hc | hc
    · apply hneg; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toInt_eq; exact hc
    · apply h0; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toInt_eq; exact hc
    · apply h1; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toInt_eq; exact hc
  dsimp only
  exact ite_eq_right (fun h => absurd h hne)

theorem tableswitchTarget_singleField_unknown (t0 t1 dflt : Nat) (badIdx : UInt32)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) :
    Jvm.tableswitchTarget badIdx (-1) [t0, t1] dflt = dflt := by
  unfold Jvm.tableswitchTarget
  have hlow : ((-1 : Int32).toInt) = -1 := by decide
  rw [hlow]
  have hne : ¬ (0 ≤ badIdx.toBitVec.toInt - (-1) ∧ badIdx.toBitVec.toInt - (-1) < ([t0, t1] : List Nat).length) := by
    intro ⟨hlo, hhi⟩
    simp only [List.length_cons, List.length_nil] at hhi
    have hcases : badIdx.toBitVec.toInt = -1 ∨ badIdx.toBitVec.toInt = 0 := by omega
    rcases hcases with hc | hc
    · apply hneg; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toInt_eq; exact hc
    · apply h0; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toInt_eq; exact hc
  dsimp only
  exact ite_eq_right (fun h => absurd h hne)

theorem step_default_init_0 {pc addr : Nat} {cls : String} {fields : List (String × PsVal)}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hcls : (isPsSerializerCls cls || cls == clsParameterizedStringCompanion || isPsCompanionCls cls) = true)
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInstr psBaseHooks (.invokespecial cls "<init>" "()V")
        ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs, jh, hp⟩) := by
  simp only [isPsSerializerCls, isPsCompanionCls, Bool.or_eq_true, beq_iff_eq] at hcls
  rcases hcls with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
      ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
    (change (match jh.get? addr with
      | some (.instance objCls _) =>
        if objCls == _ then Sum.inl (some (⟨pc + 1, rest, locs, jh, hp⟩ : PsState))
        else Sum.inr none
      | _ => Sum.inr none) = _
     rw [hget]; rfl)

theorem step_pluginDesc_init {pc addr : Nat} {serialName : String} {serVal : PsVal} {cnt : UInt32}
    {fields : List (String × PsVal)} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hget : jh.get? addr = some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" fields)) :
    Jvm.stepInstr psBaseHooks
        (.invokespecial "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" "<init>"
          "(Ljava/lang/String;Lkotlinx/serialization/internal/GeneratedSerializer;I)V")
        ⟨pc, .i32 cnt :: serVal :: .str serialName :: .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("serialName", .str serialName), ("generatedSerializer", serVal), ("elementsCount", .i32 cnt)]),
        hp⟩) := by
  change (match jh.get? addr, some cnt with
    | some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" _), some c =>
      Sum.inl (some (⟨pc + 1, rest, locs,
        jh.set addr (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("serialName", .str serialName), ("generatedSerializer", serVal), ("elementsCount", .i32 c)]),
        hp⟩ : PsState))
    | _, _ => Sum.inr none) = _
  rw [hget]; rfl

theorem step_pluginDesc_addElement {pc addr : Nat} {elemName : String} {optBits : UInt32}
    {fields : List (String × PsVal)} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hget : jh.get? addr = some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" fields)) :
    Jvm.stepInstr psBaseHooks
        (.invokevirtual "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" "addElement"
          "(Ljava/lang/String;Z)V")
        ⟨pc, .i32 optBits :: .str elemName :: .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          (("elem:" ++ elemName, .bool (optBits != 0)) :: fields)),
        hp⟩) := by
  change (match jh.get? addr, some optBits with
    | some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" fs), some ob =>
      Sum.inl (some (⟨pc + 1, rest, locs,
        jh.set addr (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          (("elem:" ++ elemName, .bool (ob != 0)) :: fs)),
        hp⟩ : PsState))
    | _, _ => Sum.inr none) = _
  rw [hget]; rfl

theorem step_unknownFieldException_init {pc addr : Nat} {idx : UInt32}
    {fields : List (String × PsVal)} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hget : jh.get? addr = some (.instance "kotlinx/serialization/UnknownFieldException" fields)) :
    Jvm.stepInstr psBaseHooks
        (.invokespecial "kotlinx/serialization/UnknownFieldException" "<init>" "(I)V")
        ⟨pc, .i32 idx :: .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 idx)]),
        hp⟩) := by
  change (match jh.get? addr, some idx with
    | some (.instance "kotlinx/serialization/UnknownFieldException" _), some i =>
      Sum.inl (some (⟨pc + 1, rest, locs,
        jh.set addr (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 i)]),
        hp⟩ : PsState))
    | _, _ => Sum.inr none) = _
  rw [hget]; rfl

theorem step_writeSelf_data {pc valAddr : Nat} {cls desc descName : String} {encId : Nat}
    {fields : List (String × PsVal)} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hdata : isPsDataCls cls = true)
    (hget : jh.get? valAddr = some (.instance cls fields)) :
    Jvm.stepInstr psBaseHooks
        (.invokestatic cls "write$Self$ComposeLife_parameterized_string" desc)
        ⟨pc, .ext (.serialDescriptor descName) :: .ext (.compositeEncoder encId) :: .heapRef valAddr :: rest,
          locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs, jh,
        { hp with encodedElems := .writeSelf cls valAddr descName :: hp.encodedElems }⟩) := by
  simp only [isPsDataCls, Bool.or_eq_true, beq_iff_eq] at hdata
  rcases hdata with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
    (change (match jh.get? valAddr with
      | some (.instance objCls _) =>
        if objCls == _ then
          Sum.inl (some (⟨pc + 1, rest, locs, jh,
            { hp with encodedElems := .writeSelf _ valAddr descName :: hp.encodedElems }⟩ : PsState))
        else Sum.inr none
      | _ => Sum.inr none) = _
     rw [hget]; rfl)

theorem step_accessChildSerializers {pc : Nat} {cls : String} {v : PsVal}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hcls : (cls == clsBasicString || cls == clsParamStrArg) = true)
    (hstat : jh.getStatic? cls "$childSerializers" = some v) :
    Jvm.stepInstr psBaseHooks
        (.invokestatic cls "access$get$childSerializers$cp" "()[Lkotlin/Lazy;")
        ⟨pc, rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩) := by
  simp only [Bool.or_eq_true, beq_iff_eq] at hcls
  rcases hcls with rfl | rfl <;>
    (change (match jh.getStatic? _ "$childSerializers" with
      | some val => Sum.inl (some (⟨pc + 1, val :: rest, locs, jh, hp⟩ : PsState))
      | none => Sum.inr none) = _
     rw [hstat])

theorem step_bridge_serialize {resolveProg : String → Option (List JvmInstr)} {subFuel pc : Nat}
    {cls desc : String} {recv encVal valRef : PsVal} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    {prog : List JvmInstr} {retVal : PsVal} {endSt : PsState}
    (hser : isPsSerializerCls cls = true)
    (hres : resolveProg (cls ++ "." ++ "serialize" ++ ":" ++ desc) = some prog)
    (hrun : Jvm.runJvmRes psBaseHooks subFuel prog
      (initPsJvmState [(0, recv), (1, encVal), (2, valRef)] hp jh) = some (retVal, endSt)) :
    Jvm.stepInstr (mkPsSerializerHooks resolveProg subFuel) (.invokevirtual cls "serialize" desc)
        ⟨pc, valRef :: encVal :: recv :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  simp only [isPsSerializerCls, Bool.or_eq_true, beq_iff_eq] at hser
  rcases hser with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
    (change (match resolveProg (_ ++ "." ++ "serialize" ++ ":" ++ desc) with
      | some p =>
        match Jvm.runJvmRes psBaseHooks subFuel p
            (initPsJvmState [(0, recv), (1, encVal), (2, valRef)] hp jh) with
        | some (_, eSt) => Sum.inl (some (⟨pc + 1, rest, locs, eSt.jvmHeap, eSt.heap⟩ : PsState))
        | none => Sum.inr none
      | none => Sum.inr none) = _
     rw [hres]; dsimp only; rw [hrun])

theorem step_bridge_deserialize {resolveProg : String → Option (List JvmInstr)} {subFuel pc : Nat}
    {cls desc : String} {recv decVal : PsVal} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    {prog : List JvmInstr} {retVal : PsVal} {endSt : PsState}
    (hser : isPsSerializerCls cls = true)
    (hres : resolveProg (cls ++ "." ++ "deserialize" ++ ":" ++ desc) = some prog)
    (hrun : Jvm.runJvmRes psBaseHooks subFuel prog
      (initPsJvmState [(0, recv), (1, decVal)] hp jh) = some (retVal, endSt)) :
    Jvm.stepInstr (mkPsSerializerHooks resolveProg subFuel) (.invokevirtual cls "deserialize" desc)
        ⟨pc, decVal :: recv :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, retVal :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  simp only [isPsSerializerCls, Bool.or_eq_true, beq_iff_eq] at hser
  rcases hser with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
    (change (match resolveProg (_ ++ "." ++ "deserialize" ++ ":" ++ desc) with
      | some p =>
        match Jvm.runJvmRes psBaseHooks subFuel p
            (initPsJvmState [(0, recv), (1, decVal)] hp jh) with
        | some (rv, eSt) => Sum.inl (some (⟨pc + 1, rv :: rest, locs, eSt.jvmHeap, eSt.heap⟩ : PsState))
        | none => Sum.inr none
      | none => Sum.inr none) = _
     rw [hres]; dsimp only; rw [hrun])

/-! ### `ParameterizedStringArgument.<clinit>` (1 method) -/

theorem parameterizedStringArgument_clinit_equiv
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hclean : jh.getStatic?
      "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$Companion" "$$INSTANCE" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_clinit_prog
        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsParameterizedStringArg "Companion" =
        some (.ext (.companionObj clsParameterizedStringArg)) := by
  jvm_to_fast
  · dsimp only [ParameterizedStringArgument_clinit_prog]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_getstatic_resolve hclean rfl) rfl]
    jvm_auto_step
  · exact jvmHeap_getStatic_setStatic_same jh clsParameterizedStringArg "Companion"
      (.ext (.companionObj clsParameterizedStringArg))

/-! ### `ParameterizedString$Companion` (4 methods) -/

theorem parameterizedString_companion_init_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsParameterizedStringCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedString_Companion_init_prog
        (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap = jh := by
  jvm_auto_step
  · rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_object_init hobj) rfl]
    jvm_auto_step
  · rfl

theorem parameterizedString_companion_init_1_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsParameterizedStringCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedString_Companion_init_1_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .null)] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap = jh := by
  jvm_auto_step
  · rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_default_init_0 rfl hobj) rfl]
    jvm_auto_step
  · rfl

theorem parameterizedString_companion_getCachedSerializer_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedString_Companion_get_cachedSerializer_prog
        (initPsJvmState [(0, selfVal)] hp jh) =
        some (.ext (.serializerObj (hp.lazyVal clsParameterizedString)), endSt) ∧
      endSt.jvmHeap = jh := by
  jvm_auto_step
  rfl

theorem parameterizedString_companion_serializer_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    ∃ endSt,
      Jvm.runJvmRes (psSerializerHooks 10) 10 ParameterizedString_Companion_serializer_prog
        (initPsJvmState [(0, selfVal)] hp jh) =
        some (.ext (.serializerObj (hp.lazyVal clsParameterizedString)), endSt) ∧
      endSt.jvmHeap = jh := by
  jvm_auto_step
  rfl

/-! ### Data-Class `$Companion` Classes (7 × 3 = 21 methods) -/

theorem basicString_companion_init_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsBasicStringCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedString_BasicString_Companion_init_prog
        (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_object_init hobj) rfl]
  jvm_auto_step

theorem basicString_companion_init_1_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsBasicStringCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedString_BasicString_Companion_init_1_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .null)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_default_init_0 rfl hobj) rfl]
  jvm_auto_step

theorem basicString_companion_serializer_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hclean : jh.getStatic? clsBasicStringSerializer "INSTANCE" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedString_BasicString_Companion_serializer_prog
        (initPsJvmState [(0, selfVal)] hp jh) =
        some (.ext (.serializerSingleton clsBasicStringSerializer), endSt) := by
  jvm_to_fast
  dsimp only [ParameterizedString_BasicString_Companion_serializer_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_getstatic_resolve hclean rfl) rfl]
  jvm_auto_step

theorem paramStrArg_companion_init_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsParamStrArgCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_ParameterizedStringArg_Companion_init_prog
        (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_object_init hobj) rfl]
  jvm_auto_step

theorem paramStrArg_companion_init_1_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsParamStrArgCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_ParameterizedStringArg_Companion_init_1_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .null)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_default_init_0 rfl hobj) rfl]
  jvm_auto_step

theorem paramStrArg_companion_serializer_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hclean : jh.getStatic? clsParamStrArgSerializer "INSTANCE" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_ParameterizedStringArg_Companion_serializer_prog
        (initPsJvmState [(0, selfVal)] hp jh) =
        some (.ext (.serializerSingleton clsParamStrArgSerializer), endSt) := by
  jvm_to_fast
  dsimp only [ParameterizedStringArgument_ParameterizedStringArg_Companion_serializer_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_getstatic_resolve hclean rfl) rfl]
  jvm_auto_step

theorem stringArg_companion_init_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsStringArgCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_StringArg_Companion_init_prog
        (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_object_init hobj) rfl]
  jvm_auto_step

theorem stringArg_companion_init_1_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsStringArgCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_StringArg_Companion_init_1_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .null)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_default_init_0 rfl hobj) rfl]
  jvm_auto_step

theorem stringArg_companion_serializer_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hclean : jh.getStatic? clsStringArgSerializer "INSTANCE" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_StringArg_Companion_serializer_prog
        (initPsJvmState [(0, selfVal)] hp jh) =
        some (.ext (.serializerSingleton clsStringArgSerializer), endSt) := by
  jvm_to_fast
  dsimp only [ParameterizedStringArgument_StringArg_Companion_serializer_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_getstatic_resolve hclean rfl) rfl]
  jvm_auto_step

theorem intArg_companion_init_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsIntArgCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_IntArg_Companion_init_prog
        (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_object_init hobj) rfl]
  jvm_auto_step

theorem intArg_companion_init_1_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsIntArgCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_IntArg_Companion_init_1_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .null)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_default_init_0 rfl hobj) rfl]
  jvm_auto_step

theorem intArg_companion_serializer_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hclean : jh.getStatic? clsIntArgSerializer "INSTANCE" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_IntArg_Companion_serializer_prog
        (initPsJvmState [(0, selfVal)] hp jh) =
        some (.ext (.serializerSingleton clsIntArgSerializer), endSt) := by
  jvm_to_fast
  dsimp only [ParameterizedStringArgument_IntArg_Companion_serializer_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_getstatic_resolve hclean rfl) rfl]
  jvm_auto_step

theorem floatArg_companion_init_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsFloatArgCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_FloatArg_Companion_init_prog
        (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_object_init hobj) rfl]
  jvm_auto_step

theorem floatArg_companion_init_1_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsFloatArgCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_FloatArg_Companion_init_1_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .null)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_default_init_0 rfl hobj) rfl]
  jvm_auto_step

theorem floatArg_companion_serializer_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hclean : jh.getStatic? clsFloatArgSerializer "INSTANCE" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_FloatArg_Companion_serializer_prog
        (initPsJvmState [(0, selfVal)] hp jh) =
        some (.ext (.serializerSingleton clsFloatArgSerializer), endSt) := by
  jvm_to_fast
  dsimp only [ParameterizedStringArgument_FloatArg_Companion_serializer_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_getstatic_resolve hclean rfl) rfl]
  jvm_auto_step

theorem doubleArg_companion_init_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsDoubleArgCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_DoubleArg_Companion_init_prog
        (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_object_init hobj) rfl]
  jvm_auto_step

theorem doubleArg_companion_init_1_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsDoubleArgCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_DoubleArg_Companion_init_1_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .null)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_default_init_0 rfl hobj) rfl]
  jvm_auto_step

theorem doubleArg_companion_serializer_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hclean : jh.getStatic? clsDoubleArgSerializer "INSTANCE" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_DoubleArg_Companion_serializer_prog
        (initPsJvmState [(0, selfVal)] hp jh) =
        some (.ext (.serializerSingleton clsDoubleArgSerializer), endSt) := by
  jvm_to_fast
  dsimp only [ParameterizedStringArgument_DoubleArg_Companion_serializer_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_getstatic_resolve hclean rfl) rfl]
  jvm_auto_step

theorem charArg_companion_init_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsCharArgCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_CharArg_Companion_init_prog
        (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_object_init hobj) rfl]
  jvm_auto_step

theorem charArg_companion_init_1_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsCharArgCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_CharArg_Companion_init_1_prog
        (initPsJvmState [(0, .heapRef selfAddr), (1, .null)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_default_init_0 rfl hobj) rfl]
  jvm_auto_step

theorem charArg_companion_serializer_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hclean : jh.getStatic? clsCharArgSerializer "INSTANCE" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_CharArg_Companion_serializer_prog
        (initPsJvmState [(0, selfVal)] hp jh) =
        some (.ext (.serializerSingleton clsCharArgSerializer), endSt) := by
  jvm_to_fast
  dsimp only [ParameterizedStringArgument_CharArg_Companion_serializer_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_getstatic_resolve hclean rfl) rfl]
  jvm_auto_step

end ParameterizedString.KotlinJvmVerification

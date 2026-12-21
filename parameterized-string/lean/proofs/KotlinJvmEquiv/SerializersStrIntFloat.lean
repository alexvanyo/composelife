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
import proofs.KotlinJvmEquiv.SerializersCompanions

namespace ParameterizedString.KotlinJvmVerification

open ParameterizedString.JvmVerification
open ParameterizedString.KotlinJvmBytecode

set_option maxRecDepth 4000

/-! ### Reusable Serialization-Constructor Step Lemmas for `StringArg`, `IntArg`, `FloatArg` -/

theorem step_stringArg_serInit {pc addr : Nat} {valStr : String}
    {fields : List (String × PsVal)} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hget : jh.get? addr = some (.instance clsStringArg fields)) :
    Jvm.stepInstr psBaseHooks
        (.invokespecial clsStringArg "<init>"
          "(ILjava/lang/String;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V")
        ⟨pc, .null :: .str valStr :: .i32 1 :: .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance clsStringArg [("value", .str valStr)]), hp⟩) := by
  change (match jh.get? addr, some (1 : UInt32) with
    | some (.instance objCls _), some seen =>
      if objCls == clsStringArg && (1 &&& seen) == 1 then
        Sum.inl (some (⟨pc + 1, rest, locs,
          jh.set addr (.instance clsStringArg [("value", .str valStr)]), hp⟩ : PsState))
      else Sum.inr none
    | _, _ => Sum.inr none) = _
  rw [hget]; rfl

theorem step_intArg_serInit {pc addr : Nat} {iv : UInt32}
    {fields : List (String × PsVal)} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hget : jh.get? addr = some (.instance clsIntArg fields)) :
    Jvm.stepInstr psBaseHooks
        (.invokespecial clsIntArg "<init>"
          "(IILkotlinx/serialization/internal/SerializationConstructorMarker;)V")
        ⟨pc, .null :: .i32 iv :: .i32 1 :: .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance clsIntArg [("value", .i32 iv)]), hp⟩) := by
  change (match jh.get? addr, some (1 : UInt32), some iv with
    | some (.instance objCls _), some seen, some v =>
      if objCls == clsIntArg && (1 &&& seen) == 1 then
        Sum.inl (some (⟨pc + 1, rest, locs,
          jh.set addr (.instance clsIntArg [("value", .i32 v)]), hp⟩ : PsState))
      else Sum.inr none
    | _, _, _ => Sum.inr none) = _
  rw [hget]; rfl

theorem step_floatArg_serInit {pc addr : Nat} {fv : Float32}
    {fields : List (String × PsVal)} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hget : jh.get? addr = some (.instance clsFloatArg fields)) :
    Jvm.stepInstr psBaseHooks
        (.invokespecial clsFloatArg "<init>"
          "(IFLkotlinx/serialization/internal/SerializationConstructorMarker;)V")
        ⟨pc, .null :: .f32 fv :: .i32 1 :: .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance clsFloatArg [("value", .f32 fv)]), hp⟩) := by
  change (match jh.get? addr, some (1 : UInt32), some fv with
    | some (.instance objCls _), some seen, some v =>
      if objCls == clsFloatArg && (1 &&& seen) == 1 then
        Sum.inl (some (⟨pc + 1, rest, locs,
          jh.set addr (.instance clsFloatArg [("value", .f32 v)]), hp⟩ : PsState))
      else Sum.inr none
    | _, _, _ => Sum.inr none) = _
  rw [hget]; rfl

/-! ### `ParameterizedStringArgument$StringArg$$serializer` (9 methods) -/

theorem stringArgSerializer_init_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsStringArgSerializer fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_StringArg__serializer_init_prog
        (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_object_init hobj) rfl]
  jvm_auto_step

theorem stringArgSerializer_getDescriptor_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsStringArgSerializer "descriptor" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_StringArg__serializer_getDescriptor_prog
        (initPsJvmState [(0, selfVal)] hp jh) =
        some (.ext (.serialDescriptor clsStringArgSerializer), endSt) := by
  jvm_to_fast
  dsimp only [ParameterizedStringArgument_StringArg__serializer_getDescriptor_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_getstatic_resolve hdesc rfl) rfl]
  jvm_auto_step

theorem stringArgSerializer_typeParametersSerializers_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10
        ParameterizedStringArgument_StringArg__serializer_typeParametersSerializers_prog
        (initPsJvmState [(0, selfVal)] hp jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.objArray "kotlinx/serialization/KSerializer" #[]) := by
  jvm_auto_step
  exact Jvm.jvmHeap_get?_alloc_self jh _

theorem stringArgSerializer_childSerializers_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hser : jh.getStatic? "kotlinx/serialization/internal/StringSerializer" "INSTANCE" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 20 ParameterizedStringArgument_StringArg__serializer_childSerializers_prog
        (initPsJvmState [(0, selfVal)] hp jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.serializerObj "kotlinx/serialization/internal/StringSerializer")]) := by
  have hget0 : (jh.alloc (.objArray "kotlinx/serialization/KSerializer" (Array.replicate 1 .null))).2.get?
      jh.objects.size = some (.objArray "kotlinx/serialization/KSerializer" #[.null]) :=
    Jvm.jvmHeap_get?_alloc_self jh _
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 5; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_getstatic_resolve hser rfl) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (Jvm.stepInstr_aastore psBaseHooks rfl hget0 rfl (by simp)) rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hget0

theorem stringArgSerializer_serialize_equiv
    (selfVal : PsVal) (encId valAddr : Nat) (fields : List (String × PsVal))
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsStringArgSerializer "descriptor" = none)
    (hobj : jh.get? valAddr = some (.instance clsStringArg fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_StringArg__serializer_serialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId clsStringArgSerializer ::
        .writeSelf clsStringArg valAddr clsStringArgSerializer ::
        .beginStructure encId clsStringArgSerializer :: hp.encodedElems := by
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_getstatic_resolve hdesc rfl) rfl]
    jvm_auto_step 8; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_writeSelf_data rfl hobj) rfl]
    jvm_auto_step
  · rfl

theorem stringArgSerializer_serialize_1_equiv
    (selfVal : PsVal) (encId valAddr : Nat) (fields : List (String × PsVal))
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsStringArgSerializer "descriptor" = none)
    (hobj : jh.get? valAddr = some (.instance clsStringArg fields)) :
    ∃ endSt,
      Jvm.runJvmRes (psSerializerHooks 30) 15
        ParameterizedStringArgument_StringArg__serializer_serialize_1_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId clsStringArgSerializer ::
        .writeSelf clsStringArg valAddr clsStringArgSerializer ::
        .beginStructure encId clsStringArgSerializer :: hp.encodedElems := by
  have ⟨sEnd, hsRun, hsEnc⟩ := stringArgSerializer_serialize_equiv selfVal encId valAddr fields hp jh hdesc hobj
  refine ⟨⟨5, [], (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh).locals,
    sEnd.jvmHeap, sEnd.heap⟩, ?_, hsEnc⟩
  refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_
  dsimp only [ParameterizedStringArgument_StringArg__serializer_serialize_1_prog,
    initPsJvmState, Jvm.initJvmState, List.foldl, setLocal, psSerializerHooks]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp) rfl rfl]
  dsimp only [setLocal]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp)
    (step_checkcast_instance hobj rfl) rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp)
    (step_bridge_serialize (resolveProg := resolveSerializerProg) rfl rfl hsRun) rfl]
  rfl

theorem stringArgSerializer_deserialize_seq_equiv
    (selfVal : PsVal) (decId : Nat) (valStr : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsStringArgSerializer "descriptor" = none)
    (hseq : hp.decodeSeq = true)
    (hdec : hp.decodeStr 0 = valStr) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 60 ParameterizedStringArgument_StringArg__serializer_deserialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.instance clsStringArg [("value", .str valStr)]) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ clsStringArgSerializer) :: ("begin:" ++ clsStringArgSerializer) :: hp.decoderEvents := by
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_getstatic_resolve hdesc rfl) rfl]
    jvm_auto_step 14; dsimp only
    simp only [hseq]
    jvm_auto_step 19; dsimp only
    simp only [hdec]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_stringArg_serInit (Jvm.jvmHeap_get?_alloc_self jh _)) rfl]
    jvm_auto_step
  · exact ⟨Jvm.jvmHeap_get?_set_self (Jvm.jvmHeap_get?_alloc_self jh _), rfl⟩

theorem stringArgSerializer_deserialize_unknownField_throws
    (selfVal : PsVal) (decId : Nat) (badIdx : UInt32) (tail : List UInt32)
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsStringArgSerializer "descriptor" = none)
    (hseq : hp.decodeSeq = false)
    (hidx : hp.decodeIndices = badIdx :: tail)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers psBaseHooks [] (fun _ _ => none) 60
        ParameterizedStringArgument_StringArg__serializer_deserialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.thrown (.heapRef jh.objects.size), endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)]) := by
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    rw [runWithHandlersFast_getstatic (step_getstatic_resolve hdesc rfl) rfl]
    jvm_auto_step 14; dsimp only
    simp only [hseq, hidx]
    jvm_auto_step 8; simp only [setLocal, ↓reduceIte]
    rw [runWithHandlersFast_tableswitch (tableswitchTarget_singleField_unknown 36 39 49 badIdx hneg h0)]
    jvm_auto_step 3; simp only [setLocal, ↓reduceIte]
    have hgetEx := Jvm.jvmHeap_get?_alloc_self jh (.instance "kotlinx/serialization/UnknownFieldException" [])
    rw [runWithHandlersFast_invokespecial (step_unknownFieldException_init hgetEx) rfl]
    rw [runWithHandlersFast_athrow_uncaught (Jvm.jvmHeap_get?_set_self hgetEx)]
  · exact Jvm.jvmHeap_get?_set_self (Jvm.jvmHeap_get?_alloc_self jh _)

theorem stringArgSerializer_deserialize_1_equiv
    (selfVal : PsVal) (decId : Nat) (valStr : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsStringArgSerializer "descriptor" = none)
    (hseq : hp.decodeSeq = true)
    (hdec : hp.decodeStr 0 = valStr) :
    ∃ endSt,
      Jvm.runJvmRes (psSerializerHooks 60) 15
        ParameterizedStringArgument_StringArg__serializer_deserialize_1_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.instance clsStringArg [("value", .str valStr)]) := by
  have ⟨dEnd, hdRun, hdGet, _⟩ := stringArgSerializer_deserialize_seq_equiv selfVal decId valStr hp jh hdesc hseq hdec
  refine ⟨⟨3, [.heapRef jh.objects.size], (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh).locals,
    dEnd.jvmHeap, dEnd.heap⟩, ?_, hdGet⟩
  refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_
  dsimp only [ParameterizedStringArgument_StringArg__serializer_deserialize_1_prog,
    initPsJvmState, Jvm.initJvmState, List.foldl, setLocal, psSerializerHooks]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 60) rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 60) rfl (by simp) rfl rfl]
  dsimp only [setLocal]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 60) rfl (by simp)
    (step_bridge_deserialize (resolveProg := resolveSerializerProg) rfl rfl hdRun) rfl]
  rfl

theorem stringArgSerializer_clinit_equiv (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 40 ParameterizedStringArgument_StringArg__serializer_clinit_prog
        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsStringArgSerializer "INSTANCE" = some (.heapRef jh.objects.size) ∧
      endSt.jvmHeap.getStatic? clsStringArgSerializer "descriptor" = some (.heapRef (jh.objects.size + 1)) ∧
      endSt.jvmHeap.get? (jh.objects.size + 1) =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:value", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.StringArg"),
           ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 1)]) := by
  let jh1 := ((jh.alloc (.instance clsStringArgSerializer [])).2.setStatic
    clsStringArgSerializer "INSTANCE" (.heapRef jh.objects.size))
  have hgetSer := Jvm.jvmHeap_get?_alloc_self jh (.instance clsStringArgSerializer [])
  have hsz1 : jh1.objects.size = jh.objects.size + 1 := by simp [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic]
  have hgetSer2 : (jh1.alloc (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])).2.get?
      jh.objects.size = some (.instance clsStringArgSerializer []) := by
    have hlt : jh.objects.size < jh1.objects.size := by simp [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic]
    rw [Jvm.jvmHeap_get?_alloc_old _ _ hlt]; exact hgetSer
  have hgetDesc0 : (jh1.alloc (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])).2.get?
      (jh.objects.size + 1) = some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" []) := by
    simpa [hsz1] using Jvm.jvmHeap_get?_alloc_self jh1
      (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])
  have hgetDesc1 := Jvm.jvmHeap_get?_set_self
    (w := .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
      [("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.StringArg"),
       ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 1)]) hgetDesc0
  have hgetDesc2 := Jvm.jvmHeap_get?_set_self
    (w := .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
      [("elem:value", .bool false),
       ("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.StringArg"),
       ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 1)]) hgetDesc1
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_default_init_0 rfl hgetSer) rfl]
    jvm_auto_step 5; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_checkcast_instance hgetSer2 rfl) rfl]
    jvm_auto_step 1; dsimp only
    simp only [Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic, Array.size_push]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_pluginDesc_init hgetDesc0) rfl]
    jvm_auto_step 4; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_pluginDesc_addElement hgetDesc1) rfl]
    jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_checkcast_instance hgetDesc2 rfl) rfl]
    jvm_auto_step
  · refine ⟨?_, ?_, ?_⟩
    · rw [jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide)]
      simp only [jvmHeap_getStatic_set]
      exact jvmHeap_getStatic_setStatic_same _ _ _ _
    · exact jvmHeap_getStatic_setStatic_same _ _ _ _
    · dsimp only [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic] at hgetDesc2
      exact hgetDesc2

/-! ### `ParameterizedStringArgument$IntArg$$serializer` (9 methods) -/

theorem intArgSerializer_init_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsIntArgSerializer fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_IntArg__serializer_init_prog
        (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_object_init hobj) rfl]
  jvm_auto_step

theorem intArgSerializer_getDescriptor_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsIntArgSerializer "descriptor" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_IntArg__serializer_getDescriptor_prog
        (initPsJvmState [(0, selfVal)] hp jh) =
        some (.ext (.serialDescriptor clsIntArgSerializer), endSt) := by
  jvm_to_fast
  dsimp only [ParameterizedStringArgument_IntArg__serializer_getDescriptor_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_getstatic_resolve hdesc rfl) rfl]
  jvm_auto_step

theorem intArgSerializer_typeParametersSerializers_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10
        ParameterizedStringArgument_IntArg__serializer_typeParametersSerializers_prog
        (initPsJvmState [(0, selfVal)] hp jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.objArray "kotlinx/serialization/KSerializer" #[]) := by
  jvm_auto_step
  exact Jvm.jvmHeap_get?_alloc_self jh _

theorem intArgSerializer_childSerializers_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hser : jh.getStatic? "kotlinx/serialization/internal/IntSerializer" "INSTANCE" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 20 ParameterizedStringArgument_IntArg__serializer_childSerializers_prog
        (initPsJvmState [(0, selfVal)] hp jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.serializerObj "kotlinx/serialization/internal/IntSerializer")]) := by
  have hget0 : (jh.alloc (.objArray "kotlinx/serialization/KSerializer" (Array.replicate 1 .null))).2.get?
      jh.objects.size = some (.objArray "kotlinx/serialization/KSerializer" #[.null]) :=
    Jvm.jvmHeap_get?_alloc_self jh _
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 5; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_getstatic_resolve hser rfl) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (Jvm.stepInstr_aastore psBaseHooks rfl hget0 rfl (by simp)) rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hget0

theorem intArgSerializer_serialize_equiv
    (selfVal : PsVal) (encId valAddr : Nat) (fields : List (String × PsVal))
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsIntArgSerializer "descriptor" = none)
    (hobj : jh.get? valAddr = some (.instance clsIntArg fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_IntArg__serializer_serialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId clsIntArgSerializer ::
        .writeSelf clsIntArg valAddr clsIntArgSerializer ::
        .beginStructure encId clsIntArgSerializer :: hp.encodedElems := by
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_getstatic_resolve hdesc rfl) rfl]
    jvm_auto_step 8; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_writeSelf_data rfl hobj) rfl]
    jvm_auto_step
  · rfl

theorem intArgSerializer_serialize_1_equiv
    (selfVal : PsVal) (encId valAddr : Nat) (fields : List (String × PsVal))
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsIntArgSerializer "descriptor" = none)
    (hobj : jh.get? valAddr = some (.instance clsIntArg fields)) :
    ∃ endSt,
      Jvm.runJvmRes (psSerializerHooks 30) 15
        ParameterizedStringArgument_IntArg__serializer_serialize_1_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId clsIntArgSerializer ::
        .writeSelf clsIntArg valAddr clsIntArgSerializer ::
        .beginStructure encId clsIntArgSerializer :: hp.encodedElems := by
  have ⟨sEnd, hsRun, hsEnc⟩ := intArgSerializer_serialize_equiv selfVal encId valAddr fields hp jh hdesc hobj
  refine ⟨⟨5, [], (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh).locals,
    sEnd.jvmHeap, sEnd.heap⟩, ?_, hsEnc⟩
  refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_
  dsimp only [ParameterizedStringArgument_IntArg__serializer_serialize_1_prog,
    initPsJvmState, Jvm.initJvmState, List.foldl, setLocal, psSerializerHooks]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp) rfl rfl]
  dsimp only [setLocal]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp)
    (step_checkcast_instance hobj rfl) rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp)
    (step_bridge_serialize (resolveProg := resolveSerializerProg) rfl rfl hsRun) rfl]
  rfl

theorem intArgSerializer_deserialize_seq_equiv
    (selfVal : PsVal) (decId : Nat) (iv : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsIntArgSerializer "descriptor" = none)
    (hseq : hp.decodeSeq = true)
    (hdec : hp.decodeInt 0 = iv) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 60 ParameterizedStringArgument_IntArg__serializer_deserialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.instance clsIntArg [("value", .i32 iv)]) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ clsIntArgSerializer) :: ("begin:" ++ clsIntArgSerializer) :: hp.decoderEvents := by
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_getstatic_resolve hdesc rfl) rfl]
    jvm_auto_step 14; dsimp only
    simp only [hseq]
    jvm_auto_step 19; dsimp only
    simp only [hdec]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_intArg_serInit (Jvm.jvmHeap_get?_alloc_self jh _)) rfl]
    jvm_auto_step
  · exact ⟨Jvm.jvmHeap_get?_set_self (Jvm.jvmHeap_get?_alloc_self jh _), rfl⟩

theorem intArgSerializer_deserialize_unknownField_throws
    (selfVal : PsVal) (decId : Nat) (badIdx : UInt32) (tail : List UInt32)
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsIntArgSerializer "descriptor" = none)
    (hseq : hp.decodeSeq = false)
    (hidx : hp.decodeIndices = badIdx :: tail)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers psBaseHooks [] (fun _ _ => none) 60
        ParameterizedStringArgument_IntArg__serializer_deserialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.thrown (.heapRef jh.objects.size), endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)]) := by
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    rw [runWithHandlersFast_getstatic (step_getstatic_resolve hdesc rfl) rfl]
    jvm_auto_step 14; dsimp only
    simp only [hseq, hidx]
    jvm_auto_step 8; simp only [setLocal, ↓reduceIte]
    rw [runWithHandlersFast_tableswitch (tableswitchTarget_singleField_unknown 36 39 49 badIdx hneg h0)]
    jvm_auto_step 3; simp only [setLocal, ↓reduceIte]
    have hgetEx := Jvm.jvmHeap_get?_alloc_self jh (.instance "kotlinx/serialization/UnknownFieldException" [])
    rw [runWithHandlersFast_invokespecial (step_unknownFieldException_init hgetEx) rfl]
    rw [runWithHandlersFast_athrow_uncaught (Jvm.jvmHeap_get?_set_self hgetEx)]
  · exact Jvm.jvmHeap_get?_set_self (Jvm.jvmHeap_get?_alloc_self jh _)

theorem intArgSerializer_deserialize_1_equiv
    (selfVal : PsVal) (decId : Nat) (iv : UInt32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsIntArgSerializer "descriptor" = none)
    (hseq : hp.decodeSeq = true)
    (hdec : hp.decodeInt 0 = iv) :
    ∃ endSt,
      Jvm.runJvmRes (psSerializerHooks 60) 15
        ParameterizedStringArgument_IntArg__serializer_deserialize_1_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.instance clsIntArg [("value", .i32 iv)]) := by
  have ⟨dEnd, hdRun, hdGet, _⟩ := intArgSerializer_deserialize_seq_equiv selfVal decId iv hp jh hdesc hseq hdec
  refine ⟨⟨3, [.heapRef jh.objects.size], (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh).locals,
    dEnd.jvmHeap, dEnd.heap⟩, ?_, hdGet⟩
  refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_
  dsimp only [ParameterizedStringArgument_IntArg__serializer_deserialize_1_prog,
    initPsJvmState, Jvm.initJvmState, List.foldl, setLocal, psSerializerHooks]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 60) rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 60) rfl (by simp) rfl rfl]
  dsimp only [setLocal]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 60) rfl (by simp)
    (step_bridge_deserialize (resolveProg := resolveSerializerProg) rfl rfl hdRun) rfl]
  rfl

theorem intArgSerializer_clinit_equiv (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 40 ParameterizedStringArgument_IntArg__serializer_clinit_prog
        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsIntArgSerializer "INSTANCE" = some (.heapRef jh.objects.size) ∧
      endSt.jvmHeap.getStatic? clsIntArgSerializer "descriptor" = some (.heapRef (jh.objects.size + 1)) ∧
      endSt.jvmHeap.get? (jh.objects.size + 1) =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:value", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.IntArg"),
           ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 1)]) := by
  let jh1 := ((jh.alloc (.instance clsIntArgSerializer [])).2.setStatic
    clsIntArgSerializer "INSTANCE" (.heapRef jh.objects.size))
  have hgetSer := Jvm.jvmHeap_get?_alloc_self jh (.instance clsIntArgSerializer [])
  have hsz1 : jh1.objects.size = jh.objects.size + 1 := by simp [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic]
  have hgetSer2 : (jh1.alloc (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])).2.get?
      jh.objects.size = some (.instance clsIntArgSerializer []) := by
    have hlt : jh.objects.size < jh1.objects.size := by simp [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic]
    rw [Jvm.jvmHeap_get?_alloc_old _ _ hlt]; exact hgetSer
  have hgetDesc0 : (jh1.alloc (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])).2.get?
      (jh.objects.size + 1) = some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" []) := by
    simpa [hsz1] using Jvm.jvmHeap_get?_alloc_self jh1
      (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])
  have hgetDesc1 := Jvm.jvmHeap_get?_set_self
    (w := .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
      [("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.IntArg"),
       ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 1)]) hgetDesc0
  have hgetDesc2 := Jvm.jvmHeap_get?_set_self
    (w := .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
      [("elem:value", .bool false),
       ("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.IntArg"),
       ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 1)]) hgetDesc1
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_default_init_0 rfl hgetSer) rfl]
    jvm_auto_step 5; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_checkcast_instance hgetSer2 rfl) rfl]
    jvm_auto_step 1; dsimp only
    simp only [Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic, Array.size_push]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_pluginDesc_init hgetDesc0) rfl]
    jvm_auto_step 4; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_pluginDesc_addElement hgetDesc1) rfl]
    jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_checkcast_instance hgetDesc2 rfl) rfl]
    jvm_auto_step
  · refine ⟨?_, ?_, ?_⟩
    · rw [jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide)]
      simp only [jvmHeap_getStatic_set]
      exact jvmHeap_getStatic_setStatic_same _ _ _ _
    · exact jvmHeap_getStatic_setStatic_same _ _ _ _
    · dsimp only [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic] at hgetDesc2
      exact hgetDesc2

/-! ### `ParameterizedStringArgument$FloatArg$$serializer` (9 methods) -/

theorem floatArgSerializer_init_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsFloatArgSerializer fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_FloatArg__serializer_init_prog
        (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_object_init hobj) rfl]
  jvm_auto_step

theorem floatArgSerializer_getDescriptor_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsFloatArgSerializer "descriptor" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_FloatArg__serializer_getDescriptor_prog
        (initPsJvmState [(0, selfVal)] hp jh) =
        some (.ext (.serialDescriptor clsFloatArgSerializer), endSt) := by
  jvm_to_fast
  dsimp only [ParameterizedStringArgument_FloatArg__serializer_getDescriptor_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_getstatic_resolve hdesc rfl) rfl]
  jvm_auto_step

theorem floatArgSerializer_typeParametersSerializers_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10
        ParameterizedStringArgument_FloatArg__serializer_typeParametersSerializers_prog
        (initPsJvmState [(0, selfVal)] hp jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.objArray "kotlinx/serialization/KSerializer" #[]) := by
  jvm_auto_step
  exact Jvm.jvmHeap_get?_alloc_self jh _

theorem floatArgSerializer_childSerializers_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hser : jh.getStatic? "kotlinx/serialization/internal/FloatSerializer" "INSTANCE" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 20 ParameterizedStringArgument_FloatArg__serializer_childSerializers_prog
        (initPsJvmState [(0, selfVal)] hp jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.serializerObj "kotlinx/serialization/internal/FloatSerializer")]) := by
  have hget0 : (jh.alloc (.objArray "kotlinx/serialization/KSerializer" (Array.replicate 1 .null))).2.get?
      jh.objects.size = some (.objArray "kotlinx/serialization/KSerializer" #[.null]) :=
    Jvm.jvmHeap_get?_alloc_self jh _
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 5; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_getstatic_resolve hser rfl) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (Jvm.stepInstr_aastore psBaseHooks rfl hget0 rfl (by simp)) rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hget0

theorem floatArgSerializer_serialize_equiv
    (selfVal : PsVal) (encId valAddr : Nat) (fields : List (String × PsVal))
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsFloatArgSerializer "descriptor" = none)
    (hobj : jh.get? valAddr = some (.instance clsFloatArg fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_FloatArg__serializer_serialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId clsFloatArgSerializer ::
        .writeSelf clsFloatArg valAddr clsFloatArgSerializer ::
        .beginStructure encId clsFloatArgSerializer :: hp.encodedElems := by
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_getstatic_resolve hdesc rfl) rfl]
    jvm_auto_step 8; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_writeSelf_data rfl hobj) rfl]
    jvm_auto_step
  · rfl

theorem floatArgSerializer_serialize_1_equiv
    (selfVal : PsVal) (encId valAddr : Nat) (fields : List (String × PsVal))
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsFloatArgSerializer "descriptor" = none)
    (hobj : jh.get? valAddr = some (.instance clsFloatArg fields)) :
    ∃ endSt,
      Jvm.runJvmRes (psSerializerHooks 30) 15
        ParameterizedStringArgument_FloatArg__serializer_serialize_1_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId clsFloatArgSerializer ::
        .writeSelf clsFloatArg valAddr clsFloatArgSerializer ::
        .beginStructure encId clsFloatArgSerializer :: hp.encodedElems := by
  have ⟨sEnd, hsRun, hsEnc⟩ := floatArgSerializer_serialize_equiv selfVal encId valAddr fields hp jh hdesc hobj
  refine ⟨⟨5, [], (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh).locals,
    sEnd.jvmHeap, sEnd.heap⟩, ?_, hsEnc⟩
  refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_
  dsimp only [ParameterizedStringArgument_FloatArg__serializer_serialize_1_prog,
    initPsJvmState, Jvm.initJvmState, List.foldl, setLocal, psSerializerHooks]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp) rfl rfl]
  dsimp only [setLocal]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp)
    (step_checkcast_instance hobj rfl) rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp)
    (step_bridge_serialize (resolveProg := resolveSerializerProg) rfl rfl hsRun) rfl]
  rfl

theorem floatArgSerializer_deserialize_seq_equiv
    (selfVal : PsVal) (decId : Nat) (fv : Float32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsFloatArgSerializer "descriptor" = none)
    (hseq : hp.decodeSeq = true)
    (hdec : hp.decodeFloat 0 = fv) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 60 ParameterizedStringArgument_FloatArg__serializer_deserialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.instance clsFloatArg [("value", .f32 fv)]) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ clsFloatArgSerializer) :: ("begin:" ++ clsFloatArgSerializer) :: hp.decoderEvents := by
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_getstatic_resolve hdesc rfl) rfl]
    jvm_auto_step 14; dsimp only
    simp only [hseq]
    jvm_auto_step 19; dsimp only
    simp only [hdec]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_floatArg_serInit (Jvm.jvmHeap_get?_alloc_self jh _)) rfl]
    jvm_auto_step
  · exact ⟨Jvm.jvmHeap_get?_set_self (Jvm.jvmHeap_get?_alloc_self jh _), rfl⟩

theorem floatArgSerializer_deserialize_unknownField_throws
    (selfVal : PsVal) (decId : Nat) (badIdx : UInt32) (tail : List UInt32)
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsFloatArgSerializer "descriptor" = none)
    (hseq : hp.decodeSeq = false)
    (hidx : hp.decodeIndices = badIdx :: tail)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers psBaseHooks [] (fun _ _ => none) 60
        ParameterizedStringArgument_FloatArg__serializer_deserialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.thrown (.heapRef jh.objects.size), endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)]) := by
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    rw [runWithHandlersFast_getstatic (step_getstatic_resolve hdesc rfl) rfl]
    jvm_auto_step 14; dsimp only
    simp only [hseq, hidx]
    jvm_auto_step 8; simp only [setLocal, ↓reduceIte]
    rw [runWithHandlersFast_tableswitch (tableswitchTarget_singleField_unknown 36 39 49 badIdx hneg h0)]
    jvm_auto_step 3; simp only [setLocal, ↓reduceIte]
    have hgetEx := Jvm.jvmHeap_get?_alloc_self jh (.instance "kotlinx/serialization/UnknownFieldException" [])
    rw [runWithHandlersFast_invokespecial (step_unknownFieldException_init hgetEx) rfl]
    rw [runWithHandlersFast_athrow_uncaught (Jvm.jvmHeap_get?_set_self hgetEx)]
  · exact Jvm.jvmHeap_get?_set_self (Jvm.jvmHeap_get?_alloc_self jh _)

theorem floatArgSerializer_deserialize_1_equiv
    (selfVal : PsVal) (decId : Nat) (fv : Float32) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsFloatArgSerializer "descriptor" = none)
    (hseq : hp.decodeSeq = true)
    (hdec : hp.decodeFloat 0 = fv) :
    ∃ endSt,
      Jvm.runJvmRes (psSerializerHooks 60) 15
        ParameterizedStringArgument_FloatArg__serializer_deserialize_1_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.instance clsFloatArg [("value", .f32 fv)]) := by
  have ⟨dEnd, hdRun, hdGet, _⟩ := floatArgSerializer_deserialize_seq_equiv selfVal decId fv hp jh hdesc hseq hdec
  refine ⟨⟨3, [.heapRef jh.objects.size], (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh).locals,
    dEnd.jvmHeap, dEnd.heap⟩, ?_, hdGet⟩
  refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_
  dsimp only [ParameterizedStringArgument_FloatArg__serializer_deserialize_1_prog,
    initPsJvmState, Jvm.initJvmState, List.foldl, setLocal, psSerializerHooks]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 60) rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 60) rfl (by simp) rfl rfl]
  dsimp only [setLocal]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 60) rfl (by simp)
    (step_bridge_deserialize (resolveProg := resolveSerializerProg) rfl rfl hdRun) rfl]
  rfl

theorem floatArgSerializer_clinit_equiv (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 40 ParameterizedStringArgument_FloatArg__serializer_clinit_prog
        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsFloatArgSerializer "INSTANCE" = some (.heapRef jh.objects.size) ∧
      endSt.jvmHeap.getStatic? clsFloatArgSerializer "descriptor" = some (.heapRef (jh.objects.size + 1)) ∧
      endSt.jvmHeap.get? (jh.objects.size + 1) =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:value", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.FloatArg"),
           ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 1)]) := by
  let jh1 := ((jh.alloc (.instance clsFloatArgSerializer [])).2.setStatic
    clsFloatArgSerializer "INSTANCE" (.heapRef jh.objects.size))
  have hgetSer := Jvm.jvmHeap_get?_alloc_self jh (.instance clsFloatArgSerializer [])
  have hsz1 : jh1.objects.size = jh.objects.size + 1 := by simp [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic]
  have hgetSer2 : (jh1.alloc (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])).2.get?
      jh.objects.size = some (.instance clsFloatArgSerializer []) := by
    have hlt : jh.objects.size < jh1.objects.size := by simp [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic]
    rw [Jvm.jvmHeap_get?_alloc_old _ _ hlt]; exact hgetSer
  have hgetDesc0 : (jh1.alloc (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])).2.get?
      (jh.objects.size + 1) = some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" []) := by
    simpa [hsz1] using Jvm.jvmHeap_get?_alloc_self jh1
      (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])
  have hgetDesc1 := Jvm.jvmHeap_get?_set_self
    (w := .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
      [("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.FloatArg"),
       ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 1)]) hgetDesc0
  have hgetDesc2 := Jvm.jvmHeap_get?_set_self
    (w := .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
      [("elem:value", .bool false),
       ("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.FloatArg"),
       ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 1)]) hgetDesc1
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_default_init_0 rfl hgetSer) rfl]
    jvm_auto_step 5; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_checkcast_instance hgetSer2 rfl) rfl]
    jvm_auto_step 1; dsimp only
    simp only [Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic, Array.size_push]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_pluginDesc_init hgetDesc0) rfl]
    jvm_auto_step 4; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_pluginDesc_addElement hgetDesc1) rfl]
    jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_checkcast_instance hgetDesc2 rfl) rfl]
    jvm_auto_step
  · refine ⟨?_, ?_, ?_⟩
    · rw [jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide)]
      simp only [jvmHeap_getStatic_set]
      exact jvmHeap_getStatic_setStatic_same _ _ _ _
    · exact jvmHeap_getStatic_setStatic_same _ _ _ _
    · dsimp only [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic] at hgetDesc2
      exact hgetDesc2

end ParameterizedString.KotlinJvmVerification

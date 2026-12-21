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

/-! ### Reusable Serialization-Constructor Step Lemmas for `DoubleArg` & `CharArg` -/

theorem step_doubleArg_serInit {pc addr : Nat} {dv : Float}
    {fields : List (String × PsVal)} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hget : jh.get? addr = some (.instance clsDoubleArg fields)) :
    Jvm.stepInstr psBaseHooks
        (.invokespecial clsDoubleArg "<init>"
          "(IDLkotlinx/serialization/internal/SerializationConstructorMarker;)V")
        ⟨pc, .null :: .f64 dv :: .i32 1 :: .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance clsDoubleArg [("value", .f64 dv)]), hp⟩) := by
  change (match jh.get? addr, some (1 : UInt32), some dv with
    | some (.instance objCls _), some seen, some v =>
      if objCls == clsDoubleArg && (1 &&& seen) == 1 then
        Sum.inl (some (⟨pc + 1, rest, locs,
          jh.set addr (.instance clsDoubleArg [("value", .f64 v)]), hp⟩ : PsState))
      else Sum.inr none
    | _, _, _ => Sum.inr none) = _
  rw [hget]; rfl

theorem step_charArg_serInit {pc addr : Nat} {cv : UInt32}
    {fields : List (String × PsVal)} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hget : jh.get? addr = some (.instance clsCharArg fields)) :
    Jvm.stepInstr psBaseHooks
        (.invokespecial clsCharArg "<init>"
          "(ICLkotlinx/serialization/internal/SerializationConstructorMarker;)V")
        ⟨pc, .null :: .i32 cv :: .i32 1 :: .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance clsCharArg [("value", .i32 (cv &&& 0xFFFF))]), hp⟩) := by
  change (match jh.get? addr, some (1 : UInt32), some cv with
    | some (.instance objCls _), some seen, some v =>
      if objCls == clsCharArg && (1 &&& seen) == 1 then
        Sum.inl (some (⟨pc + 1, rest, locs,
          jh.set addr (.instance clsCharArg [("value", .i32 (v &&& 0xFFFF))]), hp⟩ : PsState))
      else Sum.inr none
    | _, _, _ => Sum.inr none) = _
  rw [hget]; rfl

/-! ### `ParameterizedStringArgument$DoubleArg$$serializer` (9 methods) -/

theorem doubleArgSerializer_init_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsDoubleArgSerializer fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_DoubleArg__serializer_init_prog
        (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_object_init hobj) rfl]
  jvm_auto_step

theorem doubleArgSerializer_getDescriptor_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsDoubleArgSerializer "descriptor" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_DoubleArg__serializer_getDescriptor_prog
        (initPsJvmState [(0, selfVal)] hp jh) =
        some (.ext (.serialDescriptor clsDoubleArgSerializer), endSt) := by
  jvm_to_fast
  dsimp only [ParameterizedStringArgument_DoubleArg__serializer_getDescriptor_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_getstatic_resolve hdesc rfl) rfl]
  jvm_auto_step

theorem doubleArgSerializer_typeParametersSerializers_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10
        ParameterizedStringArgument_DoubleArg__serializer_typeParametersSerializers_prog
        (initPsJvmState [(0, selfVal)] hp jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.objArray "kotlinx/serialization/KSerializer" #[]) := by
  jvm_auto_step
  exact Jvm.jvmHeap_get?_alloc_self jh _

theorem doubleArgSerializer_childSerializers_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hser : jh.getStatic? "kotlinx/serialization/internal/DoubleSerializer" "INSTANCE" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 20 ParameterizedStringArgument_DoubleArg__serializer_childSerializers_prog
        (initPsJvmState [(0, selfVal)] hp jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.serializerObj "kotlinx/serialization/internal/DoubleSerializer")]) := by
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

theorem doubleArgSerializer_serialize_equiv
    (selfVal : PsVal) (encId valAddr : Nat) (fields : List (String × PsVal))
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsDoubleArgSerializer "descriptor" = none)
    (hobj : jh.get? valAddr = some (.instance clsDoubleArg fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_DoubleArg__serializer_serialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId clsDoubleArgSerializer ::
        .writeSelf clsDoubleArg valAddr clsDoubleArgSerializer ::
        .beginStructure encId clsDoubleArgSerializer :: hp.encodedElems := by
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

theorem doubleArgSerializer_serialize_1_equiv
    (selfVal : PsVal) (encId valAddr : Nat) (fields : List (String × PsVal))
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsDoubleArgSerializer "descriptor" = none)
    (hobj : jh.get? valAddr = some (.instance clsDoubleArg fields)) :
    ∃ endSt,
      Jvm.runJvmRes (psSerializerHooks 30) 15
        ParameterizedStringArgument_DoubleArg__serializer_serialize_1_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId clsDoubleArgSerializer ::
        .writeSelf clsDoubleArg valAddr clsDoubleArgSerializer ::
        .beginStructure encId clsDoubleArgSerializer :: hp.encodedElems := by
  have ⟨sEnd, hsRun, hsEnc⟩ := doubleArgSerializer_serialize_equiv selfVal encId valAddr fields hp jh hdesc hobj
  refine ⟨⟨5, [], (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh).locals,
    sEnd.jvmHeap, sEnd.heap⟩, ?_, hsEnc⟩
  refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_
  dsimp only [ParameterizedStringArgument_DoubleArg__serializer_serialize_1_prog,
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

theorem doubleArgSerializer_deserialize_seq_equiv
    (selfVal : PsVal) (decId : Nat) (dv : Float) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsDoubleArgSerializer "descriptor" = none)
    (hseq : hp.decodeSeq = true)
    (hdec : hp.decodeDouble 0 = dv) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 60 ParameterizedStringArgument_DoubleArg__serializer_deserialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.instance clsDoubleArg [("value", .f64 dv)]) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ clsDoubleArgSerializer) :: ("begin:" ++ clsDoubleArgSerializer) :: hp.decoderEvents := by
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
      (step_doubleArg_serInit (Jvm.jvmHeap_get?_alloc_self jh _)) rfl]
    jvm_auto_step
  · exact ⟨Jvm.jvmHeap_get?_set_self (Jvm.jvmHeap_get?_alloc_self jh _), rfl⟩

theorem doubleArgSerializer_deserialize_unknownField_throws
    (selfVal : PsVal) (decId : Nat) (badIdx : UInt32) (tail : List UInt32)
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsDoubleArgSerializer "descriptor" = none)
    (hseq : hp.decodeSeq = false)
    (hidx : hp.decodeIndices = badIdx :: tail)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers psBaseHooks [] (fun _ _ => none) 60
        ParameterizedStringArgument_DoubleArg__serializer_deserialize_prog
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

theorem doubleArgSerializer_deserialize_1_equiv
    (selfVal : PsVal) (decId : Nat) (dv : Float) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsDoubleArgSerializer "descriptor" = none)
    (hseq : hp.decodeSeq = true)
    (hdec : hp.decodeDouble 0 = dv) :
    ∃ endSt,
      Jvm.runJvmRes (psSerializerHooks 60) 15
        ParameterizedStringArgument_DoubleArg__serializer_deserialize_1_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.instance clsDoubleArg [("value", .f64 dv)]) := by
  have ⟨dEnd, hdRun, hdGet, _⟩ := doubleArgSerializer_deserialize_seq_equiv selfVal decId dv hp jh hdesc hseq hdec
  refine ⟨⟨3, [.heapRef jh.objects.size], (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh).locals,
    dEnd.jvmHeap, dEnd.heap⟩, ?_, hdGet⟩
  refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_
  dsimp only [ParameterizedStringArgument_DoubleArg__serializer_deserialize_1_prog,
    initPsJvmState, Jvm.initJvmState, List.foldl, setLocal, psSerializerHooks]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 60) rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 60) rfl (by simp) rfl rfl]
  dsimp only [setLocal]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 60) rfl (by simp)
    (step_bridge_deserialize (resolveProg := resolveSerializerProg) rfl rfl hdRun) rfl]
  rfl

theorem doubleArgSerializer_clinit_equiv (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 40 ParameterizedStringArgument_DoubleArg__serializer_clinit_prog
        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsDoubleArgSerializer "INSTANCE" = some (.heapRef jh.objects.size) ∧
      endSt.jvmHeap.getStatic? clsDoubleArgSerializer "descriptor" = some (.heapRef (jh.objects.size + 1)) ∧
      endSt.jvmHeap.get? (jh.objects.size + 1) =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:value", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.DoubleArg"),
           ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 1)]) := by
  let jh1 := ((jh.alloc (.instance clsDoubleArgSerializer [])).2.setStatic
    clsDoubleArgSerializer "INSTANCE" (.heapRef jh.objects.size))
  have hgetSer := Jvm.jvmHeap_get?_alloc_self jh (.instance clsDoubleArgSerializer [])
  have hsz1 : jh1.objects.size = jh.objects.size + 1 := by simp [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic]
  have hgetSer2 : (jh1.alloc (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])).2.get?
      jh.objects.size = some (.instance clsDoubleArgSerializer []) := by
    have hlt : jh.objects.size < jh1.objects.size := by simp [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic]
    rw [Jvm.jvmHeap_get?_alloc_old _ _ hlt]; exact hgetSer
  have hgetDesc0 : (jh1.alloc (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])).2.get?
      (jh.objects.size + 1) = some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" []) := by
    simpa [hsz1] using Jvm.jvmHeap_get?_alloc_self jh1
      (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])
  have hgetDesc1 := Jvm.jvmHeap_get?_set_self
    (w := .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
      [("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.DoubleArg"),
       ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 1)]) hgetDesc0
  have hgetDesc2 := Jvm.jvmHeap_get?_set_self
    (w := .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
      [("elem:value", .bool false),
       ("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.DoubleArg"),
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

/-! ### `ParameterizedStringArgument$CharArg$$serializer` (9 methods) -/

theorem charArgSerializer_init_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsCharArgSerializer fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_CharArg__serializer_init_prog
        (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_object_init hobj) rfl]
  jvm_auto_step

theorem charArgSerializer_getDescriptor_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsCharArgSerializer "descriptor" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_CharArg__serializer_getDescriptor_prog
        (initPsJvmState [(0, selfVal)] hp jh) =
        some (.ext (.serialDescriptor clsCharArgSerializer), endSt) := by
  jvm_to_fast
  dsimp only [ParameterizedStringArgument_CharArg__serializer_getDescriptor_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_getstatic_resolve hdesc rfl) rfl]
  jvm_auto_step

theorem charArgSerializer_typeParametersSerializers_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10
        ParameterizedStringArgument_CharArg__serializer_typeParametersSerializers_prog
        (initPsJvmState [(0, selfVal)] hp jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.objArray "kotlinx/serialization/KSerializer" #[]) := by
  jvm_auto_step
  exact Jvm.jvmHeap_get?_alloc_self jh _

theorem charArgSerializer_childSerializers_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hser : jh.getStatic? "kotlinx/serialization/internal/CharSerializer" "INSTANCE" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 20 ParameterizedStringArgument_CharArg__serializer_childSerializers_prog
        (initPsJvmState [(0, selfVal)] hp jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.serializerObj "kotlinx/serialization/internal/CharSerializer")]) := by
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

theorem charArgSerializer_serialize_equiv
    (selfVal : PsVal) (encId valAddr : Nat) (fields : List (String × PsVal))
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsCharArgSerializer "descriptor" = none)
    (hobj : jh.get? valAddr = some (.instance clsCharArg fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_CharArg__serializer_serialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId clsCharArgSerializer ::
        .writeSelf clsCharArg valAddr clsCharArgSerializer ::
        .beginStructure encId clsCharArgSerializer :: hp.encodedElems := by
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

theorem charArgSerializer_serialize_1_equiv
    (selfVal : PsVal) (encId valAddr : Nat) (fields : List (String × PsVal))
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsCharArgSerializer "descriptor" = none)
    (hobj : jh.get? valAddr = some (.instance clsCharArg fields)) :
    ∃ endSt,
      Jvm.runJvmRes (psSerializerHooks 30) 15
        ParameterizedStringArgument_CharArg__serializer_serialize_1_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId clsCharArgSerializer ::
        .writeSelf clsCharArg valAddr clsCharArgSerializer ::
        .beginStructure encId clsCharArgSerializer :: hp.encodedElems := by
  have ⟨sEnd, hsRun, hsEnc⟩ := charArgSerializer_serialize_equiv selfVal encId valAddr fields hp jh hdesc hobj
  refine ⟨⟨5, [], (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh).locals,
    sEnd.jvmHeap, sEnd.heap⟩, ?_, hsEnc⟩
  refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_
  dsimp only [ParameterizedStringArgument_CharArg__serializer_serialize_1_prog,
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

theorem charArgSerializer_deserialize_seq_equiv
    (selfVal : PsVal) (decId : Nat) (cv : UInt16) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsCharArgSerializer "descriptor" = none)
    (hseq : hp.decodeSeq = true)
    (hdec : hp.decodeChar 0 = cv) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 60 ParameterizedStringArgument_CharArg__serializer_deserialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance clsCharArg [("value", .i32 (cv.toUInt32 &&& 0xFFFF))]) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ clsCharArgSerializer) :: ("begin:" ++ clsCharArgSerializer) :: hp.decoderEvents := by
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
      (step_charArg_serInit (Jvm.jvmHeap_get?_alloc_self jh _)) rfl]
    jvm_auto_step
  · exact ⟨Jvm.jvmHeap_get?_set_self (Jvm.jvmHeap_get?_alloc_self jh _), rfl⟩

theorem charArgSerializer_deserialize_unknownField_throws
    (selfVal : PsVal) (decId : Nat) (badIdx : UInt32) (tail : List UInt32)
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsCharArgSerializer "descriptor" = none)
    (hseq : hp.decodeSeq = false)
    (hidx : hp.decodeIndices = badIdx :: tail)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers psBaseHooks [] (fun _ _ => none) 60
        ParameterizedStringArgument_CharArg__serializer_deserialize_prog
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

theorem charArgSerializer_deserialize_1_equiv
    (selfVal : PsVal) (decId : Nat) (cv : UInt16) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsCharArgSerializer "descriptor" = none)
    (hseq : hp.decodeSeq = true)
    (hdec : hp.decodeChar 0 = cv) :
    ∃ endSt,
      Jvm.runJvmRes (psSerializerHooks 60) 15
        ParameterizedStringArgument_CharArg__serializer_deserialize_1_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance clsCharArg [("value", .i32 (cv.toUInt32 &&& 0xFFFF))]) := by
  have ⟨dEnd, hdRun, hdGet, _⟩ := charArgSerializer_deserialize_seq_equiv selfVal decId cv hp jh hdesc hseq hdec
  refine ⟨⟨3, [.heapRef jh.objects.size], (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh).locals,
    dEnd.jvmHeap, dEnd.heap⟩, ?_, hdGet⟩
  refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_
  dsimp only [ParameterizedStringArgument_CharArg__serializer_deserialize_1_prog,
    initPsJvmState, Jvm.initJvmState, List.foldl, setLocal, psSerializerHooks]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 60) rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 60) rfl (by simp) rfl rfl]
  dsimp only [setLocal]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 60) rfl (by simp)
    (step_bridge_deserialize (resolveProg := resolveSerializerProg) rfl rfl hdRun) rfl]
  rfl

theorem charArgSerializer_clinit_equiv (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 40 ParameterizedStringArgument_CharArg__serializer_clinit_prog
        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsCharArgSerializer "INSTANCE" = some (.heapRef jh.objects.size) ∧
      endSt.jvmHeap.getStatic? clsCharArgSerializer "descriptor" = some (.heapRef (jh.objects.size + 1)) ∧
      endSt.jvmHeap.get? (jh.objects.size + 1) =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:value", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.CharArg"),
           ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 1)]) := by
  let jh1 := ((jh.alloc (.instance clsCharArgSerializer [])).2.setStatic
    clsCharArgSerializer "INSTANCE" (.heapRef jh.objects.size))
  have hgetSer := Jvm.jvmHeap_get?_alloc_self jh (.instance clsCharArgSerializer [])
  have hsz1 : jh1.objects.size = jh.objects.size + 1 := by simp [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic]
  have hgetSer2 : (jh1.alloc (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])).2.get?
      jh.objects.size = some (.instance clsCharArgSerializer []) := by
    have hlt : jh.objects.size < jh1.objects.size := by simp [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic]
    rw [Jvm.jvmHeap_get?_alloc_old _ _ hlt]; exact hgetSer
  have hgetDesc0 : (jh1.alloc (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])).2.get?
      (jh.objects.size + 1) = some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" []) := by
    simpa [hsz1] using Jvm.jvmHeap_get?_alloc_self jh1
      (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])
  have hgetDesc1 := Jvm.jvmHeap_get?_set_self
    (w := .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
      [("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.CharArg"),
       ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 1)]) hgetDesc0
  have hgetDesc2 := Jvm.jvmHeap_get?_set_self
    (w := .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
      [("elem:value", .bool false),
       ("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.CharArg"),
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

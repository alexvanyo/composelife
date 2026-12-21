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

private theorem jvmHeap_get?_setStatic_eq {Ext : Type} (h : Jvm.JvmHeap Ext) (c f : String)
    (v : Jvm.JvmVal Ext) (a : Nat) :
    (h.setStatic c f v).get? a = h.get? a := rfl

private theorem jvmHeap_size_set {Ext : Type} (h : Jvm.JvmHeap Ext) (a : Nat)
    (v : Jvm.HeapObj Ext) :
    (h.set a v).objects.size = h.objects.size := by
  unfold Jvm.JvmHeap.set
  split <;> simp

private theorem jvmHeap_get?_set_of_lt {Ext : Type} (h : Jvm.JvmHeap Ext) (a : Nat)
    (v : Jvm.HeapObj Ext) (hlt : a < h.objects.size) :
    (h.set a v).get? a = some v := by
  simp [Jvm.JvmHeap.get?, Jvm.JvmHeap.set, hlt]

open ParameterizedString.JvmVerification
open ParameterizedString.KotlinJvmBytecode

set_option maxRecDepth 4000

/-! ### Reusable Heap & State Helpers for `BasicString$$serializer` & `ParameterizedStringArg$$serializer` -/

theorem step_basicString_serInit {pc addr listAddr : Nat} {valStr : String}
    {fields : List (String × PsVal)} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hget : jh.get? addr = some (.instance clsBasicString fields)) :
    Jvm.stepInstr psBaseHooks
        (.invokespecial clsBasicString "<init>"
          "(ILjava/lang/String;Ljava/util/List;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V")
        ⟨pc, .null :: .heapRef listAddr :: .str valStr :: .i32 3 :: .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance clsBasicString [("args", .heapRef listAddr), ("value", .str valStr)]), hp⟩) := by
  change (match jh.get? addr, some (3 : UInt32) with
    | some (.instance objCls _), some seen =>
      if objCls == clsBasicString && (3 &&& seen) == 3 then
        Sum.inl (some (⟨pc + 1, rest, locs,
          jh.set addr (.instance clsBasicString [("args", .heapRef listAddr), ("value", .str valStr)]), hp⟩ : PsState))
      else Sum.inr none
    | _, _ => Sum.inr none) = _
  rw [hget]; rfl

theorem step_paramStrArg_serInit {pc addr psAddr : Nat}
    {fields : List (String × PsVal)} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hget : jh.get? addr = some (.instance clsParamStrArg fields)) :
    Jvm.stepInstr psBaseHooks
        (.invokespecial clsParamStrArg "<init>"
          "(ILcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Lkotlinx/serialization/internal/SerializationConstructorMarker;)V")
        ⟨pc, .null :: .heapRef psAddr :: .i32 1 :: .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance clsParamStrArg [("value", .heapRef psAddr)]), hp⟩) := by
  change (match jh.get? addr, some (1 : UInt32) with
    | some (.instance objCls _), some seen =>
      if objCls == clsParamStrArg && (1 &&& seen) == 1 then
        Sum.inl (some (⟨pc + 1, rest, locs,
          jh.set addr (.instance clsParamStrArg [("value", .heapRef psAddr)]), hp⟩ : PsState))
      else Sum.inr none
    | _, _ => Sum.inr none) = _
  rw [hget]; rfl

/-! ### `ParameterizedString$BasicString$$serializer` (9 methods) -/

theorem basicStringSerializer_init_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsBasicStringSerializer fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedString_BasicString__serializer_init_prog
        (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_object_init hobj) rfl]
  jvm_auto_step

theorem basicStringSerializer_getDescriptor_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsBasicStringSerializer "descriptor" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedString_BasicString__serializer_getDescriptor_prog
        (initPsJvmState [(0, selfVal)] hp jh) =
        some (.ext (.serialDescriptor clsBasicStringSerializer), endSt) := by
  jvm_to_fast
  dsimp only [ParameterizedString_BasicString__serializer_getDescriptor_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_getstatic_resolve hdesc rfl) rfl]
  jvm_auto_step

theorem basicStringSerializer_typeParametersSerializers_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedString_BasicString__serializer_typeParametersSerializers_prog
        (initPsJvmState [(0, selfVal)] hp jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.objArray "kotlinx/serialization/KSerializer" #[]) := by
  jvm_auto_step
  exact Jvm.jvmHeap_get?_alloc_self jh _

theorem basicStringSerializer_childSerializers_equiv
    (selfVal : PsVal) (childArrAddr : Nat) (lazyTarget : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hcs : jh.getStatic? clsBasicString "$childSerializers" = some (.heapRef childArrAddr))
    (harr : jh.get? childArrAddr = some (.objArray "kotlin/Lazy" #[.null, .ext (.lazyObj "PUBLICATION" lazyTarget)]))
    (hstr : jh.getStatic? "kotlinx/serialization/internal/StringSerializer" "INSTANCE" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedString_BasicString__serializer_childSerializers_prog
        (initPsJvmState [(0, selfVal)] hp jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.serializerObj "kotlinx/serialization/internal/StringSerializer"),
            .ext (.serializerObj (hp.lazyVal lazyTarget))]) := by
  jvm_to_fast
  · dsimp only [ParameterizedString_BasicString__serializer_childSerializers_prog, initPsJvmState, Jvm.initJvmState]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_accessChildSerializers rfl hcs) rfl]
    jvm_auto_step 7; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_getstatic_resolve hstr rfl) rfl]
    have hget0 : (jh.alloc (.objArray "kotlinx/serialization/KSerializer" (Array.replicate 2 .null))).2.get?
        jh.objects.size = some (.objArray "kotlinx/serialization/KSerializer" #[.null, .null]) :=
      Jvm.jvmHeap_get?_alloc_self jh _
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (Jvm.stepInstr_aastore psBaseHooks rfl hget0 rfl (by decide)) rfl]
    jvm_auto_step 5; dsimp only
    have hltChild : childArrAddr < jh.objects.size := Jvm.jvmHeap_get?_some_lt harr
    have hgetChild : ((jh.alloc (.objArray "kotlinx/serialization/KSerializer" (Array.replicate 2 .null))).2.set
        jh.objects.size (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.serializerObj "kotlinx/serialization/internal/StringSerializer"), .null])).get? childArrAddr =
        some (.objArray "kotlin/Lazy" #[.null, .ext (.lazyObj "PUBLICATION" lazyTarget)]) := by
      rw [Jvm.jvmHeap_get?_set_ne _ _ (Nat.ne_of_lt hltChild), Jvm.jvmHeap_get?_alloc_old _ _ hltChild, harr]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (Jvm.stepInstr_aaload psBaseHooks hgetChild rfl (by simp)) rfl]
    jvm_auto_step 2; dsimp only
    have hget1 : ((jh.alloc (.objArray "kotlinx/serialization/KSerializer" (Array.replicate 2 .null))).2.set
        jh.objects.size (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.serializerObj "kotlinx/serialization/internal/StringSerializer"), .null])).get? jh.objects.size =
        some (.objArray "kotlinx/serialization/KSerializer"
          #[.ext (.serializerObj "kotlinx/serialization/internal/StringSerializer"), .null]) :=
      Jvm.jvmHeap_get?_set_self (Jvm.jvmHeap_get?_alloc_self jh _)
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (Jvm.stepInstr_aastore psBaseHooks rfl hget1 rfl (by simp)) rfl]
    jvm_auto_step
  · have hget1 := Jvm.jvmHeap_get?_set_self
      (w := .objArray "kotlinx/serialization/KSerializer"
        #[.ext (PsExt.serializerObj "kotlinx/serialization/internal/StringSerializer"), .null])
      (Jvm.jvmHeap_get?_alloc_self jh (.objArray "kotlinx/serialization/KSerializer" (Array.replicate 2 .null)))
    exact Jvm.jvmHeap_get?_set_self hget1

theorem basicStringSerializer_serialize_equiv
    (selfVal : PsVal) (encId valAddr : Nat) (fields : List (String × PsVal))
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsBasicStringSerializer "descriptor" = none)
    (hobj : jh.get? valAddr = some (.instance clsBasicString fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedString_BasicString__serializer_serialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId clsBasicStringSerializer ::
        .writeSelf clsBasicString valAddr clsBasicStringSerializer ::
        .beginStructure encId clsBasicStringSerializer :: hp.encodedElems := by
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

theorem basicStringSerializer_serialize_1_equiv
    (selfVal : PsVal) (encId valAddr : Nat) (fields : List (String × PsVal))
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsBasicStringSerializer "descriptor" = none)
    (hobj : jh.get? valAddr = some (.instance clsBasicString fields)) :
    ∃ endSt,
      Jvm.runJvmRes (psSerializerHooks 30) 15 ParameterizedString_BasicString__serializer_serialize_1_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId clsBasicStringSerializer ::
        .writeSelf clsBasicString valAddr clsBasicStringSerializer ::
        .beginStructure encId clsBasicStringSerializer :: hp.encodedElems := by
  have ⟨sEnd, hsRun, hsEnc⟩ := basicStringSerializer_serialize_equiv selfVal encId valAddr fields hp jh hdesc hobj
  refine ⟨⟨5, [], (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh).locals,
    sEnd.jvmHeap, sEnd.heap⟩, ?_, hsEnc⟩
  refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_
  dsimp only [ParameterizedString_BasicString__serializer_serialize_1_prog, initPsJvmState, Jvm.initJvmState,
    List.foldl, setLocal, psSerializerHooks]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp) rfl rfl]
  dsimp only [setLocal]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp)
    (step_checkcast_instance hobj rfl) rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 30) rfl (by simp)
    (step_bridge_serialize (resolveProg := resolveSerializerProg) rfl rfl hsRun) rfl]
  rfl

theorem basicStringSerializer_deserialize_seq_equiv
    (selfVal : PsVal) (decId childArrAddr listAddr : Nat) (listFields : List (String × PsVal))
    (valStr lazyTarget : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsBasicStringSerializer "descriptor" = none)
    (hcs : jh.getStatic? clsBasicString "$childSerializers" = some (.heapRef childArrAddr))
    (harr : jh.get? childArrAddr = some (.objArray "kotlin/Lazy" #[.null, .ext (.lazyObj "PUBLICATION" lazyTarget)]))
    (hlist : jh.get? listAddr = some (.instance "java/util/List" listFields))
    (hseq : hp.decodeSeq = true)
    (hdecStr : hp.decodeStr 0 = valStr)
    (hdecList : hp.decodeSerializable 1 (hp.lazyVal lazyTarget) = .heapRef listAddr) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 80 ParameterizedString_BasicString__serializer_deserialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance clsBasicString [("args", .heapRef listAddr), ("value", .str valStr)]) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ clsBasicStringSerializer) :: ("begin:" ++ clsBasicStringSerializer) :: hp.decoderEvents := by
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_getstatic_resolve hdesc rfl) rfl]
    jvm_auto_step 7; dsimp only
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_accessChildSerializers rfl hcs) rfl]
    jvm_auto_step 4; dsimp only
    simp only [hseq]
    jvm_auto_step 8; dsimp only
    jvm_auto_step 7; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (Jvm.stepInstr_aaload psBaseHooks harr rfl (by simp)) rfl]
    jvm_auto_step 4; dsimp only
    simp only [hdecList]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_checkcast_instance hlist rfl) rfl]
    jvm_auto_step 8; dsimp only
    jvm_auto_step 8; dsimp only
    simp only [hdecStr]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_basicString_serInit (Jvm.jvmHeap_get?_alloc_self jh _)) rfl]
    jvm_auto_step
  · exact ⟨Jvm.jvmHeap_get?_set_self (Jvm.jvmHeap_get?_alloc_self jh _), rfl⟩

theorem basicStringSerializer_deserialize_loop_equiv
    (selfVal : PsVal) (decId childArrAddr listAddr : Nat) (listFields : List (String × PsVal))
    (valStr lazyTarget : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsBasicStringSerializer "descriptor" = none)
    (hcs : jh.getStatic? clsBasicString "$childSerializers" = some (.heapRef childArrAddr))
    (harr : jh.get? childArrAddr = some (.objArray "kotlin/Lazy" #[.null, .ext (.lazyObj "PUBLICATION" lazyTarget)]))
    (hlist : jh.get? listAddr = some (.instance "java/util/List" listFields))
    (hseq : hp.decodeSeq = false)
    (hidx : hp.decodeIndices = [0, 1, 0xFFFFFFFF])
    (hdecStr : hp.decodeStr 0 = valStr)
    (hdecList : hp.decodeSerializable 1 (hp.lazyVal lazyTarget) = .heapRef listAddr) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 120 ParameterizedString_BasicString__serializer_deserialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance clsBasicString [("args", .heapRef listAddr), ("value", .str valStr)]) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ clsBasicStringSerializer) :: ("begin:" ++ clsBasicStringSerializer) :: hp.decoderEvents := by
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_getstatic_resolve hdesc rfl) rfl]
    jvm_auto_step 7; dsimp only
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_accessChildSerializers rfl hcs) rfl]
    jvm_auto_step 4; dsimp only
    simp only [hseq, hidx]
    jvm_auto_step 8; dsimp only
    jvm_auto_step 8; dsimp only
    jvm_auto_step 8; dsimp only
    jvm_step_n 1; dsimp only
    jvm_auto_step 8; dsimp only
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (Jvm.stepInstr_aaload psBaseHooks harr rfl (by simp)) rfl]
    jvm_auto_step 4; dsimp only
    simp only [hdecList]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_checkcast_instance hlist rfl) rfl]
    jvm_auto_step 6; dsimp only
    jvm_step_n 1; dsimp only
    jvm_auto_step 10; dsimp only
    jvm_step_n 1; dsimp only
    jvm_auto_step 8; dsimp only
    jvm_auto_step 6; dsimp only
    simp only [hdecStr]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_basicString_serInit (Jvm.jvmHeap_get?_alloc_self jh _)) rfl]
    jvm_auto_step
  · exact ⟨Jvm.jvmHeap_get?_set_self (Jvm.jvmHeap_get?_alloc_self jh _), rfl⟩

theorem basicStringSerializer_deserialize_unknownField_throws
    (selfVal : PsVal) (decId : Nat) (childVal : PsVal) (badIdx : UInt32) (tail : List UInt32)
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsBasicStringSerializer "descriptor" = none)
    (hcs : jh.getStatic? clsBasicString "$childSerializers" = some childVal)
    (hseq : hp.decodeSeq = false)
    (hidx : hp.decodeIndices = badIdx :: tail)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) (h1 : badIdx ≠ 1) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers psBaseHooks [] (fun _ _ => none) 60
        ParameterizedString_BasicString__serializer_deserialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.thrown (.heapRef jh.objects.size), endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)]) := by
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    rw [runWithHandlersFast_getstatic (step_getstatic_resolve hdesc rfl) rfl]
    jvm_auto_step 7; dsimp only
    jvm_auto_step 6; dsimp only
    rw [runWithHandlersFast_invokestatic (step_accessChildSerializers rfl hcs) rfl]
    jvm_auto_step 4; dsimp only
    simp only [hseq, hidx]
    jvm_auto_step 8; simp only [setLocal, ↓reduceIte]
    rw [runWithHandlersFast_tableswitch (tableswitchTarget_basicString_unknown badIdx hneg h0 h1)]
    jvm_auto_step 3; simp only [setLocal, ↓reduceIte]
    have hgetEx := Jvm.jvmHeap_get?_alloc_self jh (.instance "kotlinx/serialization/UnknownFieldException" [])
    rw [runWithHandlersFast_invokespecial (step_unknownFieldException_init hgetEx) rfl]
    rw [runWithHandlersFast_athrow_uncaught (Jvm.jvmHeap_get?_set_self hgetEx)]
  · exact Jvm.jvmHeap_get?_set_self (Jvm.jvmHeap_get?_alloc_self jh _)

theorem basicStringSerializer_deserialize_1_equiv
    (selfVal : PsVal) (decId childArrAddr listAddr : Nat) (listFields : List (String × PsVal))
    (valStr lazyTarget : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsBasicStringSerializer "descriptor" = none)
    (hcs : jh.getStatic? clsBasicString "$childSerializers" = some (.heapRef childArrAddr))
    (harr : jh.get? childArrAddr = some (.objArray "kotlin/Lazy" #[.null, .ext (.lazyObj "PUBLICATION" lazyTarget)]))
    (hlist : jh.get? listAddr = some (.instance "java/util/List" listFields))
    (hseq : hp.decodeSeq = true)
    (hdecStr : hp.decodeStr 0 = valStr)
    (hdecList : hp.decodeSerializable 1 (hp.lazyVal lazyTarget) = .heapRef listAddr) :
    ∃ endSt,
      Jvm.runJvmRes (psSerializerHooks 80) 15 ParameterizedString_BasicString__serializer_deserialize_1_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance clsBasicString [("args", .heapRef listAddr), ("value", .str valStr)]) := by
  have ⟨dEnd, hdRun, hdGet, _⟩ := basicStringSerializer_deserialize_seq_equiv selfVal decId childArrAddr listAddr
      listFields valStr lazyTarget hp jh hdesc hcs harr hlist hseq hdecStr hdecList
  refine ⟨⟨3, [.heapRef jh.objects.size], (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh).locals,
    dEnd.jvmHeap, dEnd.heap⟩, ?_, hdGet⟩
  refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_
  dsimp only [ParameterizedString_BasicString__serializer_deserialize_1_prog, initPsJvmState, Jvm.initJvmState,
    List.foldl, setLocal, psSerializerHooks]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 80) rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 80) rfl (by simp) rfl rfl]
  dsimp only [setLocal]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 80) rfl (by simp)
    (step_bridge_deserialize (resolveProg := resolveSerializerProg) rfl rfl hdRun) rfl]
  rfl

theorem basicStringSerializer_clinit_equiv
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 40 ParameterizedString_BasicString__serializer_clinit_prog
        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsBasicStringSerializer "INSTANCE" = some (.heapRef jh.objects.size) ∧
      endSt.jvmHeap.getStatic? clsBasicStringSerializer "descriptor" = some (.heapRef (jh.objects.size + 1)) ∧
      endSt.jvmHeap.get? (jh.objects.size + 1) =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:args", .bool false), ("elem:value", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedString.BasicString"),
           ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 2)]) := by
  let jh1 := ((jh.alloc (.instance clsBasicStringSerializer [])).2.setStatic
    clsBasicStringSerializer "INSTANCE" (.heapRef jh.objects.size))
  have hgetSer := Jvm.jvmHeap_get?_alloc_self jh (.instance clsBasicStringSerializer [])
  have hsz1 : jh1.objects.size = jh.objects.size + 1 := by simp [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic]
  have hgetSer2 : (jh1.alloc (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])).2.get?
      jh.objects.size = some (.instance clsBasicStringSerializer []) := by
    have hlt : jh.objects.size < jh1.objects.size := by simp [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic]
    rw [Jvm.jvmHeap_get?_alloc_old _ _ hlt]; exact hgetSer
  have hgetDesc0 : (jh1.alloc (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])).2.get?
      (jh.objects.size + 1) = some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" []) := by
    simpa [hsz1] using Jvm.jvmHeap_get?_alloc_self jh1
      (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])
  have hgetDesc1 := Jvm.jvmHeap_get?_set_self
    (w := .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
      [("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedString.BasicString"),
       ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 2)]) hgetDesc0
  have hgetDesc2 := Jvm.jvmHeap_get?_set_self
    (w := .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
      [("elem:value", .bool false),
       ("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedString.BasicString"),
       ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 2)]) hgetDesc1
  have hgetDesc3 := Jvm.jvmHeap_get?_set_self
    (w := .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
      [("elem:args", .bool false), ("elem:value", .bool false),
       ("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedString.BasicString"),
       ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 2)]) hgetDesc2
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_default_init_0 rfl hgetSer) rfl]
    jvm_auto_step 5; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_checkcast_instance hgetSer2 rfl) rfl]
    jvm_auto_step 1; dsimp only
    simp only [Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic, Array.size_push]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_pluginDesc_init hgetDesc0) rfl]
    jvm_auto_step 4; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_pluginDesc_addElement hgetDesc1) rfl]
    jvm_auto_step 3; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_pluginDesc_addElement hgetDesc2) rfl]
    jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_checkcast_instance hgetDesc3 rfl) rfl]
    jvm_auto_step
  · refine ⟨?_, ?_, ?_⟩
    · rw [jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide)]
      simp only [jvmHeap_getStatic_set]
      exact jvmHeap_getStatic_setStatic_same _ _ _ _
    · exact jvmHeap_getStatic_setStatic_same _ _ _ _
    · rw [jvmHeap_get?_setStatic_eq]
      apply jvmHeap_get?_set_of_lt
      simp only [jvmHeap_size_set, Jvm.JvmHeap.alloc, Array.size_push, hsz1]
      exact Nat.lt_succ_self _

/-! ### `ParameterizedStringArgument$ParameterizedStringArg$$serializer` (9 methods) -/

theorem paramStrArgSerializer_init_equiv
    (selfAddr : Nat) (fields : List (String × PsVal)) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hobj : jh.get? selfAddr = some (.instance clsParamStrArgSerializer fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_ParameterizedStringArg__serializer_init_prog
        (initPsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_auto_step
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_object_init hobj) rfl]
  jvm_auto_step

theorem paramStrArgSerializer_getDescriptor_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsParamStrArgSerializer "descriptor" = none) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedStringArgument_ParameterizedStringArg__serializer_getDescriptor_prog
        (initPsJvmState [(0, selfVal)] hp jh) =
        some (.ext (.serialDescriptor clsParamStrArgSerializer), endSt) := by
  jvm_to_fast
  dsimp only [ParameterizedStringArgument_ParameterizedStringArg__serializer_getDescriptor_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp) (step_getstatic_resolve hdesc rfl) rfl]
  jvm_auto_step

theorem paramStrArgSerializer_typeParametersSerializers_equiv
    (selfVal : PsVal) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10
        ParameterizedStringArgument_ParameterizedStringArg__serializer_typeParametersSerializers_prog
        (initPsJvmState [(0, selfVal)] hp jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.objArray "kotlinx/serialization/KSerializer" #[]) := by
  jvm_auto_step
  exact Jvm.jvmHeap_get?_alloc_self jh _

theorem paramStrArgSerializer_childSerializers_equiv
    (selfVal : PsVal) (childArrAddr : Nat) (lazyTarget : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hcs : jh.getStatic? clsParamStrArg "$childSerializers" = some (.heapRef childArrAddr))
    (harr : jh.get? childArrAddr = some (.objArray "kotlin/Lazy" #[.ext (.lazyObj "PUBLICATION" lazyTarget)])) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 25 ParameterizedStringArgument_ParameterizedStringArg__serializer_childSerializers_prog
        (initPsJvmState [(0, selfVal)] hp jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.objArray "kotlinx/serialization/KSerializer" #[.ext (.serializerObj (hp.lazyVal lazyTarget))]) := by
  jvm_to_fast
  · dsimp only [ParameterizedStringArgument_ParameterizedStringArg__serializer_childSerializers_prog,
      initPsJvmState, Jvm.initJvmState]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_accessChildSerializers rfl hcs) rfl]
    jvm_auto_step 8; dsimp only
    have hltChild : childArrAddr < jh.objects.size := Jvm.jvmHeap_get?_some_lt harr
    have hgetChild : (jh.alloc (.objArray "kotlinx/serialization/KSerializer" (Array.replicate 1 .null))).2.get?
        childArrAddr = some (.objArray "kotlin/Lazy" #[.ext (.lazyObj "PUBLICATION" lazyTarget)]) := by
      rw [Jvm.jvmHeap_get?_alloc_old _ _ hltChild, harr]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (Jvm.stepInstr_aaload psBaseHooks hgetChild rfl (by simp)) rfl]
    jvm_auto_step 2; dsimp only
    have hget0 : (jh.alloc (.objArray "kotlinx/serialization/KSerializer" (Array.replicate 1 .null))).2.get?
        jh.objects.size = some (.objArray "kotlinx/serialization/KSerializer" #[.null]) :=
      Jvm.jvmHeap_get?_alloc_self jh _
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (Jvm.stepInstr_aastore psBaseHooks rfl hget0 rfl (by simp)) rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self (Jvm.jvmHeap_get?_alloc_self jh _)

theorem paramStrArgSerializer_serialize_equiv
    (selfVal : PsVal) (encId valAddr : Nat) (fields : List (String × PsVal))
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsParamStrArgSerializer "descriptor" = none)
    (hobj : jh.get? valAddr = some (.instance clsParamStrArg fields)) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 30 ParameterizedStringArgument_ParameterizedStringArg__serializer_serialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId clsParamStrArgSerializer ::
        .writeSelf clsParamStrArg valAddr clsParamStrArgSerializer ::
        .beginStructure encId clsParamStrArgSerializer :: hp.encodedElems := by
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

theorem paramStrArgSerializer_serialize_1_equiv
    (selfVal : PsVal) (encId valAddr : Nat) (fields : List (String × PsVal))
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsParamStrArgSerializer "descriptor" = none)
    (hobj : jh.get? valAddr = some (.instance clsParamStrArg fields)) :
    ∃ endSt,
      Jvm.runJvmRes (psSerializerHooks 30) 15
        ParameterizedStringArgument_ParameterizedStringArg__serializer_serialize_1_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.encodedElems =
        .endStructure encId clsParamStrArgSerializer ::
        .writeSelf clsParamStrArg valAddr clsParamStrArgSerializer ::
        .beginStructure encId clsParamStrArgSerializer :: hp.encodedElems := by
  have ⟨sEnd, hsRun, hsEnc⟩ := paramStrArgSerializer_serialize_equiv selfVal encId valAddr fields hp jh hdesc hobj
  refine ⟨⟨5, [], (initPsJvmState [(0, selfVal), (1, .ext (.encoder encId)), (2, .heapRef valAddr)] hp jh).locals,
    sEnd.jvmHeap, sEnd.heap⟩, ?_, hsEnc⟩
  refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_
  dsimp only [ParameterizedStringArgument_ParameterizedStringArg__serializer_serialize_1_prog,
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

theorem paramStrArgSerializer_deserialize_seq_equiv
    (selfVal : PsVal) (decId childArrAddr psAddr : Nat) (psFields : List (String × PsVal))
    (lazyTarget : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsParamStrArgSerializer "descriptor" = none)
    (hcs : jh.getStatic? clsParamStrArg "$childSerializers" = some (.heapRef childArrAddr))
    (harr : jh.get? childArrAddr = some (.objArray "kotlin/Lazy" #[.ext (.lazyObj "PUBLICATION" lazyTarget)]))
    (hps : jh.get? psAddr = some (.instance clsBasicString psFields))
    (hseq : hp.decodeSeq = true)
    (hdecPs : hp.decodeSerializable 0 (hp.lazyVal lazyTarget) = .heapRef psAddr) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 70 ParameterizedStringArgument_ParameterizedStringArg__serializer_deserialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.instance clsParamStrArg [("value", .heapRef psAddr)]) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ clsParamStrArgSerializer) :: ("begin:" ++ clsParamStrArgSerializer) :: hp.decoderEvents := by
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_getstatic_resolve hdesc rfl) rfl]
    jvm_auto_step 6; dsimp only
    jvm_auto_step 5; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_accessChildSerializers rfl hcs) rfl]
    jvm_auto_step 4; dsimp only
    simp only [hseq]
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (Jvm.stepInstr_aaload psBaseHooks harr rfl (by simp)) rfl]
    jvm_auto_step 4; dsimp only
    simp only [hdecPs]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_checkcast_instance hps rfl) rfl]
    jvm_auto_step 8; dsimp only
    jvm_auto_step 8; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_paramStrArg_serInit (Jvm.jvmHeap_get?_alloc_self jh _)) rfl]
    jvm_auto_step
  · exact ⟨Jvm.jvmHeap_get?_set_self (Jvm.jvmHeap_get?_alloc_self jh _), rfl⟩

theorem paramStrArgSerializer_deserialize_loop_equiv
    (selfVal : PsVal) (decId childArrAddr psAddr : Nat) (psFields : List (String × PsVal))
    (lazyTarget : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsParamStrArgSerializer "descriptor" = none)
    (hcs : jh.getStatic? clsParamStrArg "$childSerializers" = some (.heapRef childArrAddr))
    (harr : jh.get? childArrAddr = some (.objArray "kotlin/Lazy" #[.ext (.lazyObj "PUBLICATION" lazyTarget)]))
    (hps : jh.get? psAddr = some (.instance clsBasicString psFields))
    (hseq : hp.decodeSeq = false)
    (hidx : hp.decodeIndices = [0, 0xFFFFFFFF])
    (hdecPs : hp.decodeSerializable 0 (hp.lazyVal lazyTarget) = .heapRef psAddr) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 90 ParameterizedStringArgument_ParameterizedStringArg__serializer_deserialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.instance clsParamStrArg [("value", .heapRef psAddr)]) ∧
      endSt.heap.decoderEvents =
        ("end:" ++ clsParamStrArgSerializer) :: ("begin:" ++ clsParamStrArgSerializer) :: hp.decoderEvents := by
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_getstatic_resolve hdesc rfl) rfl]
    jvm_auto_step 6; dsimp only
    jvm_auto_step 5; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_accessChildSerializers rfl hcs) rfl]
    jvm_auto_step 4; dsimp only
    simp only [hseq, hidx]
    jvm_auto_step 8; dsimp only
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (Jvm.stepInstr_aaload psBaseHooks harr rfl (by simp)) rfl]
    jvm_auto_step 4; dsimp only
    simp only [hdecPs]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_checkcast_instance hps rfl) rfl]
    jvm_auto_step 6; dsimp only
    jvm_step_n 1; dsimp only
    jvm_auto_step 10; dsimp only
    jvm_step_n 1; dsimp only
    jvm_auto_step 8; dsimp only
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_paramStrArg_serInit (Jvm.jvmHeap_get?_alloc_self jh _)) rfl]
    jvm_auto_step
  · exact ⟨Jvm.jvmHeap_get?_set_self (Jvm.jvmHeap_get?_alloc_self jh _), rfl⟩

theorem paramStrArgSerializer_deserialize_unknownField_throws
    (selfVal : PsVal) (decId : Nat) (childVal : PsVal) (badIdx : UInt32) (tail : List UInt32)
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsParamStrArgSerializer "descriptor" = none)
    (hcs : jh.getStatic? clsParamStrArg "$childSerializers" = some childVal)
    (hseq : hp.decodeSeq = false)
    (hidx : hp.decodeIndices = badIdx :: tail)
    (hneg : badIdx ≠ 0xFFFFFFFF) (h0 : badIdx ≠ 0) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers psBaseHooks [] (fun _ _ => none) 60
        ParameterizedStringArgument_ParameterizedStringArg__serializer_deserialize_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.thrown (.heapRef jh.objects.size), endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance "kotlinx/serialization/UnknownFieldException" [("index", .i32 badIdx)]) := by
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    rw [runWithHandlersFast_getstatic (step_getstatic_resolve hdesc rfl) rfl]
    jvm_auto_step 6; dsimp only
    jvm_auto_step 5; dsimp only
    rw [runWithHandlersFast_invokestatic (step_accessChildSerializers rfl hcs) rfl]
    jvm_auto_step 4; dsimp only
    simp only [hseq, hidx]
    jvm_auto_step 8; simp only [setLocal, ↓reduceIte]
    rw [runWithHandlersFast_tableswitch (tableswitchTarget_singleField_unknown 45 48 65 badIdx hneg h0)]
    jvm_auto_step 3; simp only [setLocal, ↓reduceIte]
    have hgetEx := Jvm.jvmHeap_get?_alloc_self jh (.instance "kotlinx/serialization/UnknownFieldException" [])
    rw [runWithHandlersFast_invokespecial (step_unknownFieldException_init hgetEx) rfl]
    rw [runWithHandlersFast_athrow_uncaught (Jvm.jvmHeap_get?_set_self hgetEx)]
  · exact Jvm.jvmHeap_get?_set_self (Jvm.jvmHeap_get?_alloc_self jh _)

theorem paramStrArgSerializer_deserialize_1_equiv
    (selfVal : PsVal) (decId childArrAddr psAddr : Nat) (psFields : List (String × PsVal))
    (lazyTarget : String) (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdesc : jh.getStatic? clsParamStrArgSerializer "descriptor" = none)
    (hcs : jh.getStatic? clsParamStrArg "$childSerializers" = some (.heapRef childArrAddr))
    (harr : jh.get? childArrAddr = some (.objArray "kotlin/Lazy" #[.ext (.lazyObj "PUBLICATION" lazyTarget)]))
    (hps : jh.get? psAddr = some (.instance clsBasicString psFields))
    (hseq : hp.decodeSeq = true)
    (hdecPs : hp.decodeSerializable 0 (hp.lazyVal lazyTarget) = .heapRef psAddr) :
    ∃ endSt,
      Jvm.runJvmRes (psSerializerHooks 70) 15
        ParameterizedStringArgument_ParameterizedStringArg__serializer_deserialize_1_prog
        (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.instance clsParamStrArg [("value", .heapRef psAddr)]) := by
  have ⟨dEnd, hdRun, hdGet, _⟩ := paramStrArgSerializer_deserialize_seq_equiv selfVal decId childArrAddr psAddr
      psFields lazyTarget hp jh hdesc hcs harr hps hseq hdecPs
  refine ⟨⟨3, [.heapRef jh.objects.size], (initPsJvmState [(0, selfVal), (1, .ext (.decoder decId))] hp jh).locals,
    dEnd.jvmHeap, dEnd.heap⟩, ?_, hdGet⟩
  refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_
  dsimp only [ParameterizedStringArgument_ParameterizedStringArg__serializer_deserialize_1_prog,
    initPsJvmState, Jvm.initJvmState, List.foldl, setLocal, psSerializerHooks]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 70) rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 70) rfl (by simp) rfl rfl]
  dsimp only [setLocal]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkPsSerializerHooks resolveSerializerProg 70) rfl (by simp)
    (step_bridge_deserialize (resolveProg := resolveSerializerProg) rfl rfl hdRun) rfl]
  rfl

theorem paramStrArgSerializer_clinit_equiv
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt) :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 40 ParameterizedStringArgument_ParameterizedStringArg__serializer_clinit_prog
        (initPsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsParamStrArgSerializer "INSTANCE" = some (.heapRef jh.objects.size) ∧
      endSt.jvmHeap.getStatic? clsParamStrArgSerializer "descriptor" = some (.heapRef (jh.objects.size + 1)) ∧
      endSt.jvmHeap.get? (jh.objects.size + 1) =
        some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
          [("elem:value", .bool false),
           ("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.ParameterizedStringArg"),
           ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 1)]) := by
  let jh1 := ((jh.alloc (.instance clsParamStrArgSerializer [])).2.setStatic
    clsParamStrArgSerializer "INSTANCE" (.heapRef jh.objects.size))
  have hgetSer := Jvm.jvmHeap_get?_alloc_self jh (.instance clsParamStrArgSerializer [])
  have hsz1 : jh1.objects.size = jh.objects.size + 1 := by simp [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic]
  have hgetSer2 : (jh1.alloc (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])).2.get?
      jh.objects.size = some (.instance clsParamStrArgSerializer []) := by
    have hlt : jh.objects.size < jh1.objects.size := by simp [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic]
    rw [Jvm.jvmHeap_get?_alloc_old _ _ hlt]; exact hgetSer
  have hgetDesc0 : (jh1.alloc (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])).2.get?
      (jh.objects.size + 1) = some (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" []) := by
    simpa [hsz1] using Jvm.jvmHeap_get?_alloc_self jh1
      (.instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" [])
  have hgetDesc1 := Jvm.jvmHeap_get?_set_self
    (w := .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
      [("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.ParameterizedStringArg"),
       ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 1)]) hgetDesc0
  have hgetDesc2 := Jvm.jvmHeap_get?_set_self
    (w := .instance "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
      [("elem:value", .bool false),
       ("serialName", .str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument.ParameterizedStringArg"),
       ("generatedSerializer", .heapRef jh.objects.size), ("elementsCount", .i32 1)]) hgetDesc1
  jvm_to_fast
  · dsimp only [initPsJvmState, Jvm.initJvmState]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_default_init_0 rfl hgetSer) rfl]
    jvm_auto_step 5; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_checkcast_instance hgetSer2 rfl) rfl]
    jvm_auto_step 1; dsimp only
    simp only [Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic, Array.size_push]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_pluginDesc_init hgetDesc0) rfl]
    jvm_auto_step 4; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_pluginDesc_addElement hgetDesc1) rfl]
    jvm_auto_step 1; dsimp only [setLocal]; simp only [↓reduceIte]
    rw [Jvm.runJvmResFast_step_of_stepInstr psBaseHooks rfl (by simp)
      (step_checkcast_instance hgetDesc2 rfl) rfl]
    jvm_auto_step
  · refine ⟨?_, ?_, ?_⟩
    · rw [jvmHeap_getStatic_setStatic_ne _ _ _ _ _ _ (by decide)]
      simp only [jvmHeap_getStatic_set]
      exact jvmHeap_getStatic_setStatic_same _ _ _ _
    · exact jvmHeap_getStatic_setStatic_same _ _ _ _
    · dsimp only [jh1, Jvm.JvmHeap.alloc, Jvm.JvmHeap.setStatic] at hgetDesc2
      exact hgetDesc2

end ParameterizedString.KotlinJvmVerification

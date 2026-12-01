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

import Jvm.Semantics
import JvmSemantics
import KotlinJvmBytecode
import models.SaversModel
import theorems.SaversModelTheorems

namespace Serialization.KotlinJvmVerification

open Serialization.JvmVerification
open Serialization.KotlinJvmBytecode
open Serialization.Model

set_option maxRecDepth 4000

def saversResolveProg : String → Option (List JvmInstr)
  | "com/alexvanyo/composelife/serialization/KSerializerSaverKt.saver:(Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;)Landroidx/compose/runtime/saveable/Saver;" =>
    some KSerializerSaverKt_saver_prog
  | _ => none

def saversHooks : Jvm.JvmHooks SerExt SerHeap :=
  mkSerHooks saversResolveProg 20

/-! ### `SealedEnumSaverKt` -/

theorem sealedEnumSaver_factory_equiv
    (seId : Nat) (hp : SerHeap) (jh : Jvm.JvmHeap SerExt) :
    Jvm.runJvm serBaseHooks 15 SealedEnumSaverKt_sealedEnumSaver_prog
      (initSerJvmState [(0, .ext (.sealedEnum seId))] hp jh) =
    some (.ext (.saver
      "REF_invokeStatic com/alexvanyo/composelife/serialization/SealedEnumSaverKt.sealedEnumSaver$lambda$0:(Lcom/livefront/sealedenum/SealedEnum;Landroidx/compose/runtime/saveable/SaverScope;Ljava/lang/Object;)Ljava/lang/Object;"
      "REF_invokeStatic com/alexvanyo/composelife/serialization/SealedEnumSaverKt.sealedEnumSaver$lambda$1:(Lcom/livefront/sealedenum/SealedEnum;Ljava/lang/Object;)Ljava/lang/Object;"
      [.obj seId]
      [.obj seId])) := by
  rfl

theorem sealedEnumSaver_save_equiv
    (seId : Nat) (x : SerPayload) (hp : SerHeap) (jh : Jvm.JvmHeap SerExt) :
    Jvm.runJvm serBaseHooks 15 SealedEnumSaverKt_sealedEnumSaver_lambda_0_prog
      (initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .ext .saverScope), (2, .ext (.payload x))] hp jh) =
    some (.boxedInt (hp.sealedOrdinal seId x)) := by
  rfl

private theorem runJvm_step_inl {Ext Heap : Type} {hooks : Jvm.JvmHooks Ext Heap}
    {fuel : Nat} {prog : List JvmInstr} {st st' : Jvm.JvmState Ext Heap} {instr : JvmInstr}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr st = .inl (some st')) :
    Jvm.runJvm hooks (fuel + 1) prog st = Jvm.runJvm hooks fuel prog st' := by
  cases instr <;> simp [Jvm.isBranchInstr] at hnobr <;>
    simp [Jvm.runJvm, hfetch, hstep]

private theorem runJvm_step_none {Ext Heap : Type} {hooks : Jvm.JvmHooks Ext Heap}
    {fuel : Nat} {prog : List JvmInstr} {st : Jvm.JvmState Ext Heap} {instr : JvmInstr}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr st = .inr none) :
    Jvm.runJvm hooks (fuel + 1) prog st = none := by
  cases instr <;> simp [Jvm.isBranchInstr] at hnobr <;>
    simp [Jvm.runJvm, hfetch, hstep]

theorem sealedEnumSaver_restore_equiv
    (seId : Nat) (ord : UInt32) (hp : SerHeap) (jh : Jvm.JvmHeap SerExt)
    (hnonneg : ord.toBitVec.slt 0#32 = false)
    (hlt : ord.toNat < hp.sealedLen seId) :
    Jvm.runJvm serBaseHooks 15 SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog
      (initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .boxedInt ord)] hp jh) =
    some (.ext (.payload (hp.sealedGet seId ord))) := by
  have hstep :
      Jvm.runJvm serBaseHooks 15 SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog
        (initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .boxedInt ord)] hp jh) =
      Jvm.runJvm serBaseHooks 7 SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog
        { initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .boxedInt ord)] hp jh with
          pc := 8, stack := [.i32 ord, .ext (.enumValuesList seId)] } := rfl
  rw [hstep]
  have hcond : (!ord.toBitVec.slt 0#32 && decide (ord.toNat < hp.sealedLen seId)) = true := by
    simp [hnonneg, hlt]
  have hget :
      Jvm.stepInstr serBaseHooks
        (.invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;")
        { initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .boxedInt ord)] hp jh with
          pc := 8, stack := [.i32 ord, .ext (.enumValuesList seId)] } =
      .inl (some { initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .boxedInt ord)] hp jh with
        pc := 9, stack := [.ext (.payload (hp.sealedGet seId ord))] }) := by
    change (if (!ord.toBitVec.slt 0#32 && decide (ord.toNat < hp.sealedLen seId)) = true then
        Sum.inl (some ({ initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .boxedInt ord)] hp jh with
          pc := 9, stack := [.ext (SerExt.payload (hp.sealedGet seId ord))] } : SerState))
      else Sum.inr none) = _
    rw [hcond]
    rfl
  rw [runJvm_step_inl (st' := { initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .boxedInt ord)] hp jh with
    pc := 9, stack := [.ext (.payload (hp.sealedGet seId ord))] }) rfl rfl hget]
  rfl

theorem sealedEnumSaver_restore_oob_traps
    (seId : Nat) (ord : UInt32) (hp : SerHeap) (jh : Jvm.JvmHeap SerExt)
    (hoob : ord.toBitVec.slt 0#32 = true ∨ hp.sealedLen seId ≤ ord.toNat) :
    Jvm.runJvm serBaseHooks 15 SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog
      (initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .boxedInt ord)] hp jh) =
    none := by
  have hstep :
      Jvm.runJvm serBaseHooks 15 SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog
        (initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .boxedInt ord)] hp jh) =
      Jvm.runJvm serBaseHooks 7 SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog
        { initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .boxedInt ord)] hp jh with
          pc := 8, stack := [.i32 ord, .ext (.enumValuesList seId)] } := rfl
  rw [hstep]
  have hcond : (!ord.toBitVec.slt 0#32 && decide (ord.toNat < hp.sealedLen seId)) = false := by
    rcases hoob with hneg | hge
    · simp [hneg]
    · have : ¬(ord.toNat < hp.sealedLen seId) := Nat.not_lt.mpr hge
      simp [this]
  have htrap :
      Jvm.stepInstr serBaseHooks
        (.invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;")
        { initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .boxedInt ord)] hp jh with
          pc := 8, stack := [.i32 ord, .ext (.enumValuesList seId)] } =
      .inr none := by
    change (if (!ord.toBitVec.slt 0#32 && decide (ord.toNat < hp.sealedLen seId)) = true then
        Sum.inl (some ({ initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .boxedInt ord)] hp jh with
          pc := 9, stack := [.ext (SerExt.payload (hp.sealedGet seId ord))] } : SerState))
      else Sum.inr none) = .inr none
    rw [hcond]
    rfl
  exact runJvm_step_none rfl rfl htrap

theorem sealedEnumSaver_bytecode_roundtrip
    (seId : Nat) (x : SerPayload) (hp : SerHeap) (jh : Jvm.JvmHeap SerExt)
    (hnonneg : (hp.sealedOrdinal seId x).toBitVec.slt 0#32 = false)
    (hlt : (hp.sealedOrdinal seId x).toNat < hp.sealedLen seId)
    (hinv : hp.sealedGet seId (hp.sealedOrdinal seId x) = x) :
    ∃ ord,
      Jvm.runJvm serBaseHooks 15 SealedEnumSaverKt_sealedEnumSaver_lambda_0_prog
        (initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .ext .saverScope), (2, .ext (.payload x))] hp jh) =
        some (.boxedInt ord) ∧
      Jvm.runJvm serBaseHooks 15 SealedEnumSaverKt_sealedEnumSaver_lambda_1_prog
        (initSerJvmState [(0, .ext (.sealedEnum seId)), (1, .boxedInt ord)] hp jh) =
        some (.ext (.payload x)) := by
  refine ⟨hp.sealedOrdinal seId x, rfl, ?_⟩
  rw [sealedEnumSaver_restore_equiv seId (hp.sealedOrdinal seId x) hp jh hnonneg hlt, hinv]

/-! ### `KSerializerSaverKt` -/

theorem kSerializerSaver_factory_equiv
    (serId cfgId : Nat) (descName : String) (hp : SerHeap) (jh : Jvm.JvmHeap SerExt) :
    Jvm.runJvm serBaseHooks 20 KSerializerSaverKt_saver_prog
      (initSerJvmState [(0, .ext (.surrogateSer serId descName)), (1, .ext (.savedStateConfig cfgId))] hp jh) =
    some (.ext (.saver
      "REF_invokeStatic com/alexvanyo/composelife/serialization/KSerializerSaverKt.saver$lambda$0:(Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;Landroidx/compose/runtime/saveable/SaverScope;Ljava/lang/Object;)Landroidx/savedstate/SavedState;"
      "REF_invokeStatic com/alexvanyo/composelife/serialization/KSerializerSaverKt.saver$lambda$1:(Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;Landroidx/savedstate/SavedState;)Ljava/lang/Object;"
      [.obj serId, .obj cfgId]
      [.obj serId, .obj cfgId])) := by
  rfl

theorem kSerializerSaver_default_equiv
    (serId cfgId : Nat) (descName : String) (mask : UInt32) (hp : SerHeap) :
    Jvm.runJvm saversHooks 15 KSerializerSaverKt_saver_default_prog
      (initSerJvmState [(0, .ext (.surrogateSer serId descName)), (1, .ext (.savedStateConfig cfgId)), (2, .i32 mask)] hp {}) =
    some (.ext (.saver
      "REF_invokeStatic com/alexvanyo/composelife/serialization/KSerializerSaverKt.saver$lambda$0:(Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;Landroidx/compose/runtime/saveable/SaverScope;Ljava/lang/Object;)Landroidx/savedstate/SavedState;"
      "REF_invokeStatic com/alexvanyo/composelife/serialization/KSerializerSaverKt.saver$lambda$1:(Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;Landroidx/savedstate/SavedState;)Ljava/lang/Object;"
      [.obj serId, .obj (resolveSavedStateConfig 0 cfgId mask)]
      [.obj serId, .obj (resolveSavedStateConfig 0 cfgId mask)])) := by
  have hstep :
      Jvm.runJvm saversHooks 15 KSerializerSaverKt_saver_default_prog
        (initSerJvmState [(0, .ext (.surrogateSer serId descName)), (1, .ext (.savedStateConfig cfgId)), (2, .i32 mask)] hp {}) =
      Jvm.runJvm saversHooks 12 KSerializerSaverKt_saver_default_prog
        { initSerJvmState [(0, .ext (.surrogateSer serId descName)), (1, .ext (.savedStateConfig cfgId)), (2, .i32 mask)] hp {} with
          pc := 3, stack := [.i32 (mask &&& 1)] } := rfl
  rw [hstep]
  have hbranch :
      Jvm.runJvm saversHooks 12 KSerializerSaverKt_saver_default_prog
        { initSerJvmState [(0, .ext (.surrogateSer serId descName)), (1, .ext (.savedStateConfig cfgId)), (2, .i32 mask)] hp {} with
          pc := 3, stack := [.i32 (mask &&& 1)] } =
      if (mask &&& 1 == 0) then
        Jvm.runJvm saversHooks 11 KSerializerSaverKt_saver_default_prog
          { initSerJvmState [(0, .ext (.surrogateSer serId descName)), (1, .ext (.savedStateConfig cfgId)), (2, .i32 mask)] hp {} with
            pc := 6 }
      else
        Jvm.runJvm saversHooks 11 KSerializerSaverKt_saver_default_prog
          { initSerJvmState [(0, .ext (.surrogateSer serId descName)), (1, .ext (.savedStateConfig cfgId)), (2, .i32 mask)] hp {} with
            pc := 4 } := by
    rw [Jvm.runJvm]
    dsimp only [KSerializerSaverKt_saver_default_prog, List.getElem?_cons_zero, List.getElem?_cons_succ]
    exact Jvm.defaultIteVal_eq_if (mask &&& 1 == 0)
      (Jvm.runJvm saversHooks 11 KSerializerSaverKt_saver_default_prog
        { initSerJvmState [(0, .ext (.surrogateSer serId descName)), (1, .ext (.savedStateConfig cfgId)), (2, .i32 mask)] hp {} with pc := 6 })
      (Jvm.runJvm saversHooks 11 KSerializerSaverKt_saver_default_prog
        { initSerJvmState [(0, .ext (.surrogateSer serId descName)), (1, .ext (.savedStateConfig cfgId)), (2, .i32 mask)] hp {} with pc := 4 })
  rw [hbranch]
  unfold resolveSavedStateConfig
  cases h : ((mask &&& 1) == 0)
  · simp [bne, h]; rfl
  · simp [bne, h]; rfl

theorem kSerializerSaver_save_equiv
    (serId cfgId : Nat) (descName : String) (x : SerPayload) (hp : SerHeap) (jh : Jvm.JvmHeap SerExt) :
    Jvm.runJvm serBaseHooks 15 KSerializerSaverKt_saver_lambda_0_prog
      (initSerJvmState
        [(0, .ext (.surrogateSer serId descName)), (1, .ext (.savedStateConfig cfgId)),
         (2, .ext .saverScope), (3, .ext (.payload x))] hp jh) =
    some (.ext (.savedState (saveWithSerializer (hp.encodeSavedState serId) cfgId x))) := by
  rfl

theorem kSerializerSaver_restore_equiv
    (serId cfgId : Nat) (descName : String) (sid : Nat) (hp : SerHeap) (jh : Jvm.JvmHeap SerExt) :
    Jvm.runJvm serBaseHooks 15 KSerializerSaverKt_saver_lambda_1_prog
      (initSerJvmState
        [(0, .ext (.surrogateSer serId descName)), (1, .ext (.savedStateConfig cfgId)),
         (2, .ext (.savedState sid))] hp jh) =
    some (.ext (.payload (restoreWithSerializer (hp.decodeSavedState serId) cfgId sid))) := by
  rfl

theorem kSerializerSaver_bytecode_roundtrip
    (serId cfgId : Nat) (descName : String) (x : SerPayload) (hp : SerHeap) (jh : Jvm.JvmHeap SerExt)
    (hinv : hp.decodeSavedState serId (hp.encodeSavedState serId x cfgId) cfgId = x) :
    ∃ sid,
      Jvm.runJvm serBaseHooks 15 KSerializerSaverKt_saver_lambda_0_prog
        (initSerJvmState
          [(0, .ext (.surrogateSer serId descName)), (1, .ext (.savedStateConfig cfgId)),
           (2, .ext .saverScope), (3, .ext (.payload x))] hp jh) =
        some (.ext (.savedState sid)) ∧
      Jvm.runJvm serBaseHooks 15 KSerializerSaverKt_saver_lambda_1_prog
        (initSerJvmState
          [(0, .ext (.surrogateSer serId descName)), (1, .ext (.savedStateConfig cfgId)),
           (2, .ext (.savedState sid))] hp jh) =
        some (.ext (.payload x)) := by
  refine ⟨hp.encodeSavedState serId x cfgId, rfl, ?_⟩
  rw [kSerializerSaver_restore_equiv]
  simp [restoreWithSerializer, hinv]

/-! ### `UuidSaverKt` -/

theorem uuidSaver_clinit_equiv (hp : SerHeap) :
    ∃ endSt,
      Jvm.runJvmRes serBaseHooks 15 UuidSaverKt_clinit_prog (initSerJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/serialization/UuidSaverKt" "uuidSaver" =
        some (.ext (.saver
          "REF_invokeStatic com/alexvanyo/composelife/serialization/UuidSaverKt.uuidSaver$lambda$0:(Landroidx/compose/runtime/saveable/SaverScope;Lkotlin/uuid/Uuid;)Ljava/lang/String;"
          "Uuid::parse"
          []
          [])) := by
  exact ⟨_, rfl, rfl⟩

theorem uuidSaver_getUuidSaver_equiv (sv : SerVal) (hp : SerHeap) :
    let jh : Jvm.JvmHeap SerExt :=
      { statics := [("com/alexvanyo/composelife/serialization/UuidSaverKt", "uuidSaver", sv)] }
    Jvm.runJvm serBaseHooks 5 UuidSaverKt_getUuidSaver_prog (initSerJvmState [] hp jh) = some sv := by
  rfl

theorem uuidSaver_save_equiv
    (s : String) (hp : SerHeap) (jh : Jvm.JvmHeap SerExt) :
    Jvm.runJvm serBaseHooks 15 UuidSaverKt_uuidSaver_lambda_0_prog
      (initSerJvmState [(0, .ext .saverScope), (1, .ext (.uuid s))] hp jh) =
    some (.str (saveUuid id s)) := by
  rfl

end Serialization.KotlinJvmVerification

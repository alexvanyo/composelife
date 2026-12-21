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
import proofs.KotlinJvmEquiv.Serializers

namespace Serialization.KotlinJvmVerification
open Serialization.JvmVerification
open Serialization.KotlinJvmBytecode

private def surrFactoryCls : String :=
  "com/alexvanyo/composelife/serialization/SurrogatingSerializerKt$SurrogatingSerializer$1"

/-- Hooks extending `serBaseHooks` for `SurrogatingSerializerKt` factory and `$default` bridge,
dispatching `SurrogatingSerializerKt$SurrogatingSerializer$1.<init>` to its lifted bytecode. -/
def mkSurrFactoryHooks (defaultSurrId : Nat) (defaultDescName : String) :
    Jvm.JvmHooks SerExt SerHeap :=
  { serBaseHooks with
    isSubtypeOf := fun subCls supCls =>
      match subCls, supCls with
      | "com/alexvanyo/composelife/serialization/SurrogatingSerializerKt$SurrogatingSerializer$1",
          "kotlinx/serialization/KSerializer" => true
      | _, _ => Jvm.defaultIsSubtypeOf subCls supCls
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/serialization/SurrogatingSerializerKt$SurrogatingSerializer$1",
          "<init>",
          "(Ljava/lang/String;Lkotlinx/serialization/KSerializer;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)V",
          toFn :: fromFn :: surrSer :: serialName :: .heapRef selfAddr :: rest =>
        match Jvm.runJvmRes serBaseHooks 30 SurrogatingSerializerKt_SurrogatingSerializer_1_init_prog
            (initSerJvmState
              [(0, .heapRef selfAddr), (1, serialName), (2, surrSer), (3, fromFn), (4, toFn)]
              st.heap st.jvmHeap) with
        | some (.unit, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | _ => .inr none
      | _, _, _, _ => serBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "kotlin/jvm/internal/Intrinsics", "needClassReification", "()V", rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "kotlin/jvm/internal/Intrinsics", "reifiedOperationMarker", "(ILjava/lang/String;)V",
          _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "kotlin/jvm/internal/MagicApiIntrinsics", "voidMagicApiCall", "(Ljava/lang/Object;)V",
          _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "kotlinx/serialization/SerializersKt", "serializer",
          "(Lkotlin/reflect/KType;)Lkotlinx/serialization/KSerializer;", _ :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.surrogateSer defaultSurrId defaultDescName) :: rest
        })
      | _, _, _, _ => serBaseHooks.stepInvokeStatic st cls method desc }

private theorem step_surrFactory_init {defaultSurrId : Nat} {defaultDescName : String}
    {pc selfAddr : Nat} {serialName descName : String} {surrId fromId toId : Nat}
    {rest : List SerVal} {locs : Nat → SerVal} {jh : Jvm.JvmHeap SerExt} {hp : SerHeap}
    {endSt : SerState}
    (hinit : Jvm.runJvmRes serBaseHooks 30 SurrogatingSerializerKt_SurrogatingSerializer_1_init_prog
      (initSerJvmState
        [(0, .heapRef selfAddr), (1, .str serialName),
         (2, .ext (.surrogateSer surrId descName)), (3, .ext (.fn1 fromId)), (4, .ext (.fn1 toId))]
        hp jh) = some (.unit, endSt)) :
    Jvm.stepInstr (mkSurrFactoryHooks defaultSurrId defaultDescName)
      (.invokespecial surrFactoryCls "<init>"
        "(Ljava/lang/String;Lkotlinx/serialization/KSerializer;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)V")
      ⟨pc, .ext (.fn1 toId) :: .ext (.fn1 fromId) :: .ext (.surrogateSer surrId descName) ::
        .str serialName :: .heapRef selfAddr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change (match Jvm.runJvmRes serBaseHooks 30 SurrogatingSerializerKt_SurrogatingSerializer_1_init_prog _ with
    | some (.unit, endSt) =>
      Sum.inl (some (⟨pc + 1, rest, locs, endSt.jvmHeap, endSt.heap⟩ : SerState))
    | _ => Sum.inr none) = _
  rw [hinit]

private theorem step_checkcast_kserializer {defaultSurrId : Nat} {defaultDescName : String}
    {pc addr : Nat} {fields : List (String × SerVal)}
    {rest : List SerVal} {locs : Nat → SerVal} {jh : Jvm.JvmHeap SerExt} {hp : SerHeap}
    (hget : jh.get? addr = some (.instance surrFactoryCls fields)) :
    Jvm.stepInstr (mkSurrFactoryHooks defaultSurrId defaultDescName)
      (.checkcast "kotlinx/serialization/KSerializer")
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef addr :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
  dsimp only
  rw [hget]
  rfl

theorem surrogatingSerializer_factory_equiv
    (serialName descName : String) (surrId fromId toId defSurrId : Nat) (defDescName : String)
    (hp : SerHeap) (jh : Jvm.JvmHeap SerExt) :
    ∃ endSt,
      Jvm.runJvmRes (mkSurrFactoryHooks defSurrId defDescName) 35
        SurrogatingSerializerKt_SurrogatingSerializer_prog
        (initSerJvmState
          [(0, .str serialName), (1, .ext (.fn1 toId)), (2, .ext (.fn1 fromId)),
           (3, .ext (.surrogateSer surrId descName))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance surrFactoryCls
          [("descriptor", .ext (.serialDescriptor serialName (some descName))),
           ("$convertToSurrogate", .ext (.fn1 toId)),
           ("$convertFromSurrogate", .ext (.fn1 fromId)),
           ("$surrogateSerializer", .ext (.surrogateSer surrId descName))]) := by
  obtain ⟨initEnd, hinitRun, hinitGet⟩ :=
    surrogatingSerializer_init_equiv serialName descName surrId fromId toId hp jh
  jvm_to_fast
  · dsimp only [initSerJvmState, Jvm.initJvmState]
    jvm_auto_step 21; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr (mkSurrFactoryHooks defSurrId defDescName) rfl (by simp)
      (step_surrFactory_init hinitRun) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr (mkSurrFactoryHooks defSurrId defDescName) rfl (by simp)
      (step_checkcast_kserializer hinitGet) rfl]
    jvm_auto_step
  · exact hinitGet

theorem surrogatingSerializer_default_explicit_equiv
    (serialName descName : String) (surrId fromId toId defSurrId : Nat) (defDescName : String)
    (mask : UInt32) (hmask : (mask &&& 8) = 0)
    (hp : SerHeap) (jh : Jvm.JvmHeap SerExt) :
    ∃ endSt,
      Jvm.runJvmRes (mkSurrFactoryHooks defSurrId defDescName) 45
        SurrogatingSerializerKt_SurrogatingSerializer_default_prog
        (initSerJvmState
          [(0, .str serialName), (1, .ext (.fn1 toId)), (2, .ext (.fn1 fromId)),
           (3, .ext (.surrogateSer surrId descName)), (4, .i32 mask)] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance surrFactoryCls
          [("descriptor", .ext (.serialDescriptor serialName (some descName))),
           ("$convertToSurrogate", .ext (.fn1 toId)),
           ("$convertFromSurrogate", .ext (.fn1 fromId)),
           ("$surrogateSerializer", .ext (.surrogateSer surrId descName))]) := by
  obtain ⟨initEnd, hinitRun, hinitGet⟩ :=
    surrogatingSerializer_init_equiv serialName descName surrId fromId toId hp jh
  jvm_to_fast
  · dsimp only [initSerJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    simp only [hmask]
    jvm_auto_step 22; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr (mkSurrFactoryHooks defSurrId defDescName) rfl (by simp)
      (step_surrFactory_init hinitRun) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr (mkSurrFactoryHooks defSurrId defDescName) rfl (by simp)
      (step_checkcast_kserializer hinitGet) rfl]
    jvm_auto_step
  · exact hinitGet

theorem surrogatingSerializer_default_resolved_equiv
    (serialName defDescName : String) (fromId toId defSurrId : Nat)
    (mask : UInt32) (hmask : (mask &&& 8) ≠ 0)
    (hp : SerHeap) (jh : Jvm.JvmHeap SerExt) :
    ∃ endSt,
      Jvm.runJvmRes (mkSurrFactoryHooks defSurrId defDescName) 55
        SurrogatingSerializerKt_SurrogatingSerializer_default_prog
        (initSerJvmState
          [(0, .str serialName), (1, .ext (.fn1 toId)), (2, .ext (.fn1 fromId)),
           (3, .null), (4, .i32 mask)] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance surrFactoryCls
          [("descriptor", .ext (.serialDescriptor serialName (some defDescName))),
           ("$convertToSurrogate", .ext (.fn1 toId)),
           ("$convertFromSurrogate", .ext (.fn1 fromId)),
           ("$surrogateSerializer", .ext (.surrogateSer defSurrId defDescName))]) := by
  obtain ⟨initEnd, hinitRun, hinitGet⟩ :=
    surrogatingSerializer_init_equiv serialName defDescName defSurrId fromId toId hp jh
  have hbeq : ((mask &&& 8) == 0) = false := beq_false_of_ne hmask
  haveI : Jvm.HasDefaultIsZero (mkSurrFactoryHooks defSurrId defDescName) := ⟨rfl⟩
  jvm_to_fast
  · dsimp only [initSerJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_at_branch_cons (mkSurrFactoryHooks defSurrId defDescName) _ _ _ _ _ _ rfl,
      Jvm.evalResBranchInstrCons_ifeq]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step 29; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr (mkSurrFactoryHooks defSurrId defDescName) rfl (by simp)
      (step_surrFactory_init hinitRun) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr (mkSurrFactoryHooks defSurrId defDescName) rfl (by simp)
      (step_checkcast_kserializer hinitGet) rfl]
    jvm_auto_step
  · exact hinitGet

end Serialization.KotlinJvmVerification

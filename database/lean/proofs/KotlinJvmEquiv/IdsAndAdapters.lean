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
import models.DatabaseModel
import theorems.DatabaseModelTheorems

namespace Database.KotlinJvmVerification
open Database.JvmVerification
open Database.KotlinJvmBytecode
open Database.Model

local instance : Jvm.HasDefaultIsZero dbBaseHooks := ⟨rfl⟩

/-- Hooks extending `dbBaseHooks` with 1-level dispatch for erased `ColumnAdapter` bridge calls. -/
def dbAdapterHooks : Jvm.JvmHooks DbExt DbHeap :=
  { dbBaseHooks with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/database/CellStateIdAdapter", "decode-jJQ4iw8", "(J)J",
          .i64 raw :: self :: rest =>
        match Jvm.runJvmRes dbBaseHooks 15 CellStateIdAdapter_decode_prog
            (initDbJvmState [(0, self), (1, .i64 raw)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/database/CellStateIdAdapter", "encode-yJf6jx8", "(J)Ljava/lang/Long;",
          .i64 raw :: self :: rest =>
        match Jvm.runJvmRes dbBaseHooks 15 CellStateIdAdapter_encode_prog
            (initDbJvmState [(0, self), (1, .i64 raw)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/database/PatternCollectionIdAdapter", "decode-0w9boFk", "(J)J",
          .i64 raw :: self :: rest =>
        match Jvm.runJvmRes dbBaseHooks 15 PatternCollectionIdAdapter_decode_prog
            (initDbJvmState [(0, self), (1, .i64 raw)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/database/PatternCollectionIdAdapter", "encode-0fSLjLI", "(J)Ljava/lang/Long;",
          .i64 raw :: self :: rest =>
        match Jvm.runJvmRes dbBaseHooks 15 PatternCollectionIdAdapter_encode_prog
            (initDbJvmState [(0, self), (1, .i64 raw)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/database/InstantAdapter", "decode", "(Ljava/lang/String;)Lkotlin/time/Instant;",
          s :: self :: rest =>
        match Jvm.runJvmRes dbBaseHooks 20 InstantAdapter_decode_prog
            (initDbJvmState [(0, self), (1, s)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/database/InstantAdapter", "encode", "(Lkotlin/time/Instant;)Ljava/lang/String;",
          inst :: self :: rest =>
        match Jvm.runJvmRes dbBaseHooks 20 InstantAdapter_encode_prog
            (initDbJvmState [(0, self), (1, inst)] st.heap st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _, _ => dbBaseHooks.stepInvokeVirtual st cls method desc }

theorem step_db_object_init {hooks : Jvm.JvmHooks DbExt DbHeap}
    (hspecial : ∀ st, hooks.stepInvokeSpecial st "java/lang/Object" "<init>" "()V" =
      dbBaseHooks.stepInvokeSpecial st "java/lang/Object" "<init>" "()V")
    {pc addr : Nat} {cls : String} {fields : List (String × DbVal)}
    {rest : List DbVal} {locs : Nat → DbVal} {jh : Jvm.JvmHeap DbExt} {hp : DbHeap}
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInstr hooks (.invokespecial "java/lang/Object" "<init>" "()V")
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeSpecialGeneric
  dsimp only
  rw [hspecial]
  change (match jh.get? addr with
    | some (.instance _ _) => Sum.inl (some (⟨pc + 1, rest, locs, jh, hp⟩ : DbState))
    | _ => Sum.inr none) = _
  rw [hget]

theorem step_db_getfield (hooks : Jvm.JvmHooks DbExt DbHeap)
    {pc addr : Nat} {cls field desc : String} {fields : List (String × DbVal)} {v : DbVal}
    {rest : List DbVal} {locs : Nat → DbVal} {jh : Jvm.JvmHeap DbExt} {hp : DbHeap}
    (hget : jh.get? addr = some (.instance cls fields))
    (hfind : (fields.find? (fun (f, _) => f == field)).map Prod.snd = some v) :
    Jvm.stepInstr hooks (.getfield cls field desc)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr
  dsimp only
  rw [hget]
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hfind]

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

theorem step_db_instanceof_self (hooks : Jvm.JvmHooks DbExt DbHeap)
    {pc addr : Nat} {cls : String} {fields : List (String × DbVal)}
    {rest : List DbVal} {locs : Nat → DbVal} {jh : Jvm.JvmHeap DbExt} {hp : DbHeap}
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInstr hooks (.instanceof cls)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 1 :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.evalInstanceOf?
  dsimp only
  rw [hget]
  simp [Jvm.HeapObj.matchesType]

theorem step_db_checkcast_self (hooks : Jvm.JvmHooks DbExt DbHeap)
    {pc addr : Nat} {cls : String} {fields : List (String × DbVal)}
    {rest : List DbVal} {locs : Nat → DbVal} {jh : Jvm.JvmHeap DbExt} {hp : DbHeap}
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInstr hooks (.checkcast cls)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef addr :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
  dsimp only
  rw [hget]
  simp [Jvm.HeapObj.matchesType]

theorem step_db_instanceof (hooks : Jvm.JvmHooks DbExt DbHeap)
    {pc addr : Nat} {objCls cls : String} {fields : List (String × DbVal)}
    {rest : List DbVal} {locs : Nat → DbVal} {jh : Jvm.JvmHeap DbExt} {hp : DbHeap} {b : Bool}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (cls == objCls || cls == "java/lang/Object" || hooks.isSubtypeOf objCls cls) = b) :
    Jvm.stepInstr hooks (.instanceof cls)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 (if b then 1 else 0) :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.evalInstanceOf?
  dsimp only
  rw [hget]
  dsimp only [Option.map, Jvm.HeapObj.matchesType]
  rw [hsub]

theorem step_db_checkcast (hooks : Jvm.JvmHooks DbExt DbHeap)
    {pc addr : Nat} {objCls cls : String} {fields : List (String × DbVal)}
    {rest : List DbVal} {locs : Nat → DbVal} {jh : Jvm.JvmHeap DbExt} {hp : DbHeap}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (cls == objCls || cls == "java/lang/Object" || hooks.isSubtypeOf objCls cls) = true) :
    Jvm.stepInstr hooks (.checkcast cls)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef addr :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
  dsimp only
  rw [hget]
  dsimp only [Jvm.HeapObj.matchesType]
  simp only [hsub, ↓reduceIte]

/-! ### `CellStateId` (11 methods) -/

theorem cellStateId_constructor_impl_equiv (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 CellStateId_constructor_impl_prog
        (initDbJvmState [(0, .i64 v)] hp jh) =
        some (.i64 (decodeCellStateId v).value, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, decodeCellStateId]; jvm_auto_step

theorem cellStateId_init_equiv (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsCellStateId [])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 CellStateId_init_prog
        (initDbJvmState [(0, .heapRef selfAddr), (1, .i64 v)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsCellStateId [("value", .i64 v)]) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance clsCellStateId [])).2
  have hget0 := Jvm.jvmHeap_get?_alloc_self jh (.instance clsCellStateId [])
  have hput := Jvm.stepInstr_putfield_instance (hooks := dbBaseHooks)
    (pc := 4) (cls := clsCellStateId) (field := "value") (desc := "J")
    (v := .i64 v) (rest := [])
    (locs := (initDbJvmState [(0, .heapRef selfAddr), (1, .i64 v)] hp jh0).locals)
    (hp := hp) hget0 (by decide)
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp)
      (step_db_object_init (fun _ => rfl) hget0) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hput rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hget0

theorem cellStateId_box_impl_equiv (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 CellStateId_box_impl_prog
        (initDbJvmState [(0, .i64 v)] hp jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.instance clsCellStateId [("value", .i64 v)]) := by
  have hget0 := Jvm.jvmHeap_get?_alloc_self jh (.instance clsCellStateId [])
  have hinit :
      Jvm.stepInstr dbBaseHooks (.invokespecial clsCellStateId "<init>" "(J)V")
        ⟨3, [.i64 v, .heapRef jh.objects.size, .heapRef jh.objects.size],
          (initDbJvmState [(0, .i64 v)] hp jh).locals,
          (jh.alloc (.instance clsCellStateId [])).2, hp⟩ =
        .inl (some ⟨4, [.heapRef jh.objects.size],
          (initDbJvmState [(0, .i64 v)] hp jh).locals,
          (jh.alloc (.instance clsCellStateId [])).2.set jh.objects.size
            (.instance clsCellStateId [("value", .i64 v)]), hp⟩) := by
    change (match (jh.alloc (.instance clsCellStateId [])).2.get? jh.objects.size with
      | some (.instance "com/alexvanyo/composelife/database/CellStateId" _) =>
        Sum.inl (some (⟨4, [.heapRef jh.objects.size],
          (initDbJvmState [(0, .i64 v)] hp jh).locals,
          (jh.alloc (.instance clsCellStateId [])).2.set jh.objects.size
            (.instance clsCellStateId [("value", .i64 v)]), hp⟩ : DbState))
      | _ => Sum.inr none) = _
    rw [hget0]; rfl
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hinit rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hget0

theorem cellStateId_unbox_impl_equiv
    (selfAddr : Nat) (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? selfAddr = some (.instance clsCellStateId [("value", .i64 v)])) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 CellStateId_unbox_impl_prog
        (initDbJvmState [(0, .heapRef selfAddr)] hp jh) = some (.i64 v, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) (step_db_getfield dbBaseHooks hget rfl) rfl]
  jvm_auto_step

theorem cellStateId_toString_impl_equiv (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 CellStateId_toString_impl_prog
        (initDbJvmState [(0, .i64 v)] hp jh) =
        some (.str ("CellStateId(value=" ++ Jvm.i64ToDecimalString v ++ ")"), endSt) := by
  have hcat : Jvm.stepInstr dbBaseHooks
      (.invokedynamic "makeConcatWithConstants" "CellStateId(value=\x01)" "(J)Ljava/lang/String;")
      ⟨1, [.i64 v], (initDbJvmState [(0, .i64 v)] hp jh).locals, jh, hp⟩ =
      .inl (some ⟨2, [.str ("CellStateId(value=" ++ Jvm.i64ToDecimalString v ++ ")")],
        (initDbJvmState [(0, .i64 v)] hp jh).locals, jh, hp⟩) := by
    have hev : Jvm.evalMakeConcatWithConstants "CellStateId(value=\x01)" "(J)Ljava/lang/String;" [.i64 v]
        (dbBaseHooks.formatConcatArgExt jh hp) = some ("CellStateId(value=" ++ Jvm.i64ToDecimalString v ++ ")", []) := by
      have hraw : Jvm.evalMakeConcatWithConstants "CellStateId(value=\x01)" "(J)Ljava/lang/String;" [.i64 v]
          (dbBaseHooks.formatConcatArgExt jh hp) =
          some (foldCharsAppend "CellStateId(value=".toList (Jvm.i64ToDecimalString v ++ foldCharsAppend ")".toList ""), []) := rfl
      rw [hraw, foldCharsAppend_eq, foldCharsAppend_eq]
      simp only [String.ofList_toList, String.append_empty, String.append_assoc]
    unfold Jvm.stepInstr
    simp only [beq_self_eq_true, ↓reduceIte, hev]
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hcat rfl]
  jvm_auto_step

theorem cellStateId_toString_equiv
    (selfAddr : Nat) (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? selfAddr = some (.instance clsCellStateId [("value", .i64 v)])) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 CellStateId_toString_prog
        (initDbJvmState [(0, .heapRef selfAddr)] hp jh) =
        some (.str ("CellStateId(value=" ++ Jvm.i64ToDecimalString v ++ ")"), endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) (step_db_getfield dbBaseHooks hget rfl) rfl]
  jvm_auto_step

theorem cellStateId_hashCode_impl_equiv (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 CellStateId_hashCode_impl_prog
        (initDbJvmState [(0, .i64 v)] hp jh) = some (.i32 (v ^^^ (v >>> 32)).toUInt32, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

theorem cellStateId_hashCode_equiv
    (selfAddr : Nat) (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? selfAddr = some (.instance clsCellStateId [("value", .i64 v)])) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 CellStateId_hashCode_prog
        (initDbJvmState [(0, .heapRef selfAddr)] hp jh) =
        some (.i32 (v ^^^ (v >>> 32)).toUInt32, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) (step_db_getfield dbBaseHooks hget rfl) rfl]
  jvm_auto_step

theorem cellStateId_equals_impl_equiv
    (v1 v2 : UInt64) (otherAddr : Nat) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? otherAddr = some (.instance clsCellStateId [("value", .i64 v2)])) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 25 CellStateId_equals_impl_prog
        (initDbJvmState [(0, .i64 v1), (2, .heapRef otherAddr)] hp jh) =
        some (.i32 (if v1 == v2 then 1 else 0), endSt) := by
  have hunbox :
      Jvm.stepInstr dbBaseHooks (.invokevirtual clsCellStateId "unbox-impl" "()J")
        ⟨7, [.heapRef otherAddr],
          (initDbJvmState [(0, .i64 v1), (2, .heapRef otherAddr)] hp jh).locals, jh, hp⟩ =
        .inl (some ⟨8, [.i64 v2],
          (initDbJvmState [(0, .i64 v1), (2, .heapRef otherAddr)] hp jh).locals, jh, hp⟩) := by
    change (match jh.get? otherAddr with
      | some (.instance "com/alexvanyo/composelife/database/CellStateId" fields) =>
        match (fields.find? (fun p : String × DbVal => p.1 == "value")).map Prod.snd with
        | some (.i64 v) => Sum.inl (some (⟨8, [.i64 v],
            (initDbJvmState [(0, .i64 v1), (2, .heapRef otherAddr)] hp jh).locals, jh, hp⟩ : DbState))
        | _ => Sum.inr none
      | _ => Sum.inr none) = _
    rw [hget]; rfl
  by_cases heq : v1 = v2
  · subst heq
    simp only [beq_self_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp)
      (step_db_instanceof_self dbBaseHooks hget) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp)
      (step_db_checkcast_self dbBaseHooks hget) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hunbox rfl]
    jvm_auto_step 4; dsimp only
    simp only [beq_self_eq_true, ↓reduceIte]
    jvm_auto_step
  · have hbeq : (v1 == v2) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp)
      (step_db_instanceof_self dbBaseHooks hget) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp)
      (step_db_checkcast_self dbBaseHooks hget) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hunbox rfl]
    jvm_auto_step 4; dsimp only
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : v1.toBitVec.slt v2.toBitVec
    · simp only [hlt, ↓reduceIte]; jvm_auto_step
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; jvm_auto_step

theorem cellStateId_equals_equiv
    (selfAddr otherAddr : Nat) (v1 v2 : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (h1 : jh.get? selfAddr = some (.instance clsCellStateId [("value", .i64 v1)]))
    (h2 : jh.get? otherAddr = some (.instance clsCellStateId [("value", .i64 v2)])) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 CellStateId_equals_prog
        (initDbJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] hp jh) =
        some (.i32 (if v1 == v2 then 1 else 0), endSt) := by
  have heqStep :
      Jvm.stepInstr dbBaseHooks (.invokestatic clsCellStateId "equals-impl" "(JLjava/lang/Object;)Z")
        ⟨3, [.heapRef otherAddr, .i64 v1],
          (initDbJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] hp jh).locals, jh, hp⟩ =
        .inl (some ⟨4, [.i32 (if v1 == v2 then 1 else 0)],
          (initDbJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] hp jh).locals, jh, hp⟩) := by
    change (match jh.get? otherAddr with
      | some (.instance "com/alexvanyo/composelife/database/CellStateId" fields) =>
        match (fields.find? (fun p : String × DbVal => p.1 == "value")).map Prod.snd with
        | some (.i64 ov) => Sum.inl (some (⟨4, [.i32 (if v1 == ov then 1 else 0)],
            (initDbJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] hp jh).locals, jh, hp⟩ : DbState))
        | _ => Sum.inr none
      | some _ => Sum.inl (some (⟨4, [.i32 0],
          (initDbJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] hp jh).locals, jh, hp⟩ : DbState))
      | none => Sum.inr none) = _
    rw [h2]; rfl
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) (step_db_getfield dbBaseHooks h1 rfl) rfl]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) heqStep rfl]
  jvm_auto_step

theorem cellStateId_equals_impl0_equiv (v1 v2 : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 CellStateId_equals_impl0_prog
        (initDbJvmState [(0, .i64 v1), (2, .i64 v2)] hp jh) =
        some (.i32 (if v1 == v2 then 1 else 0), endSt) := by
  by_cases heq : v1 = v2
  · subst heq
    simp only [beq_self_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    simp only [beq_self_eq_true, ↓reduceIte]
    jvm_auto_step
  · have hbeq : (v1 == v2) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : v1.toBitVec.slt v2.toBitVec
    · simp only [hlt, ↓reduceIte]; jvm_auto_step
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; jvm_auto_step

/-! ### `CellStateIdAdapter` (6 methods) -/

theorem cellStateIdAdapter_init_equiv
    (selfAddr : Nat) (fields : List (String × DbVal)) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? selfAddr = some (.instance clsCellStateIdAdapter fields)) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 CellStateIdAdapter_init_prog
        (initDbJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp)
    (step_db_object_init (fun _ => rfl) hget) rfl]
  jvm_auto_step

theorem cellStateIdAdapter_decode_equiv (selfVal : DbVal) (raw : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 CellStateIdAdapter_decode_prog
        (initDbJvmState [(0, selfVal), (1, .i64 raw)] hp jh) =
        some (.i64 (decodeCellStateId raw).value, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, decodeCellStateId]; jvm_auto_step

theorem cellStateIdAdapter_encode_equiv
    (selfVal : DbVal) (id : CellStateIdModel) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 CellStateIdAdapter_encode_prog
        (initDbJvmState [(0, selfVal), (1, .i64 id.value)] hp jh) =
        some (.boxedLong (encodeCellStateId id), endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, encodeCellStateId]; jvm_auto_step

theorem cellStateIdAdapter_decode_1_equiv (selfVal : DbVal) (raw : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbAdapterHooks 20 CellStateIdAdapter_decode_1_prog
        (initDbJvmState [(0, selfVal), (1, .boxedLong raw)] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance clsCellStateId [("value", .i64 (decodeCellStateId raw).value)]) := by
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState, decodeCellStateId]; jvm_auto_step
  · exact Jvm.jvmHeap_get?_alloc_self jh _

theorem cellStateIdAdapter_encode_1_equiv
    (selfVal : DbVal) (idAddr : Nat) (id : CellStateIdModel) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? idAddr = some (.instance clsCellStateId [("value", .i64 id.value)])) :
    ∃ endSt,
      Jvm.runJvmRes dbAdapterHooks 20 CellStateIdAdapter_encode_1_prog
        (initDbJvmState [(0, selfVal), (1, .heapRef idAddr)] hp jh) =
        some (.boxedLong (encodeCellStateId id), endSt) := by
  have hunbox :
      Jvm.stepInstr dbAdapterHooks (.invokevirtual clsCellStateId "unbox-impl" "()J")
        ⟨3, [.heapRef idAddr, selfVal],
          (initDbJvmState [(0, selfVal), (1, .heapRef idAddr)] hp jh).locals, jh, hp⟩ =
        .inl (some ⟨4, [.i64 id.value, selfVal],
          (initDbJvmState [(0, selfVal), (1, .heapRef idAddr)] hp jh).locals, jh, hp⟩) := by
    change (match jh.get? idAddr with
      | some (.instance "com/alexvanyo/composelife/database/CellStateId" fields) =>
        match (fields.find? (fun p : String × DbVal => p.1 == "value")).map Prod.snd with
        | some (.i64 v) => Sum.inl (some (⟨4, [.i64 v, selfVal],
            (initDbJvmState [(0, selfVal), (1, .heapRef idAddr)] hp jh).locals, jh, hp⟩ : DbState))
        | _ => Sum.inr none
      | _ => Sum.inr none) = _
    rw [hget]; rfl
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, encodeCellStateId]
  jvm_auto_step 2; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbAdapterHooks rfl (by simp)
    (step_db_checkcast_self dbAdapterHooks hget) rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr dbAdapterHooks rfl (by simp) hunbox rfl]
  jvm_auto_step

theorem cellStateIdAdapter_clinit_equiv (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 5 CellStateIdAdapter_clinit_prog
        (initDbJvmState [] hp jh) = some (.unit, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

/-! ### `PatternCollectionId` (12 methods) -/

theorem patternCollectionId_getValue_equiv
    (selfAddr : Nat) (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? selfAddr = some (.instance clsPatternCollectionId [("value", .i64 v)])) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 PatternCollectionId_getValue_prog
        (initDbJvmState [(0, .heapRef selfAddr)] hp jh) = some (.i64 v, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) (step_db_getfield dbBaseHooks hget rfl) rfl]
  jvm_auto_step

theorem patternCollectionId_constructor_impl_equiv (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 PatternCollectionId_constructor_impl_prog
        (initDbJvmState [(0, .i64 v)] hp jh) =
        some (.i64 (decodePatternCollectionId v).value, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, decodePatternCollectionId]; jvm_auto_step

theorem patternCollectionId_init_equiv (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsPatternCollectionId [])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 PatternCollectionId_init_prog
        (initDbJvmState [(0, .heapRef selfAddr), (1, .i64 v)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsPatternCollectionId [("value", .i64 v)]) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance clsPatternCollectionId [])).2
  have hget0 := Jvm.jvmHeap_get?_alloc_self jh (.instance clsPatternCollectionId [])
  have hput := Jvm.stepInstr_putfield_instance (hooks := dbBaseHooks)
    (pc := 4) (cls := clsPatternCollectionId) (field := "value") (desc := "J")
    (v := .i64 v) (rest := [])
    (locs := (initDbJvmState [(0, .heapRef selfAddr), (1, .i64 v)] hp jh0).locals)
    (hp := hp) hget0 (by decide)
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp)
      (step_db_object_init (fun _ => rfl) hget0) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hput rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hget0

theorem patternCollectionId_box_impl_equiv (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 PatternCollectionId_box_impl_prog
        (initDbJvmState [(0, .i64 v)] hp jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance clsPatternCollectionId [("value", .i64 v)]) := by
  have hget0 := Jvm.jvmHeap_get?_alloc_self jh (.instance clsPatternCollectionId [])
  have hinit :
      Jvm.stepInstr dbBaseHooks (.invokespecial clsPatternCollectionId "<init>" "(J)V")
        ⟨3, [.i64 v, .heapRef jh.objects.size, .heapRef jh.objects.size],
          (initDbJvmState [(0, .i64 v)] hp jh).locals,
          (jh.alloc (.instance clsPatternCollectionId [])).2, hp⟩ =
        .inl (some ⟨4, [.heapRef jh.objects.size],
          (initDbJvmState [(0, .i64 v)] hp jh).locals,
          (jh.alloc (.instance clsPatternCollectionId [])).2.set jh.objects.size
            (.instance clsPatternCollectionId [("value", .i64 v)]), hp⟩) := by
    change (match (jh.alloc (.instance clsPatternCollectionId [])).2.get? jh.objects.size with
      | some (.instance "com/alexvanyo/composelife/database/PatternCollectionId" _) =>
        Sum.inl (some (⟨4, [.heapRef jh.objects.size],
          (initDbJvmState [(0, .i64 v)] hp jh).locals,
          (jh.alloc (.instance clsPatternCollectionId [])).2.set jh.objects.size
            (.instance clsPatternCollectionId [("value", .i64 v)]), hp⟩ : DbState))
      | _ => Sum.inr none) = _
    rw [hget0]; rfl
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hinit rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hget0

theorem patternCollectionId_unbox_impl_equiv
    (selfAddr : Nat) (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? selfAddr = some (.instance clsPatternCollectionId [("value", .i64 v)])) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 PatternCollectionId_unbox_impl_prog
        (initDbJvmState [(0, .heapRef selfAddr)] hp jh) = some (.i64 v, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) (step_db_getfield dbBaseHooks hget rfl) rfl]
  jvm_auto_step

theorem patternCollectionId_toString_impl_equiv (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 PatternCollectionId_toString_impl_prog
        (initDbJvmState [(0, .i64 v)] hp jh) =
        some (.str ("PatternCollectionId(value=" ++ Jvm.i64ToDecimalString v ++ ")"), endSt) := by
  have hcat : Jvm.stepInstr dbBaseHooks
      (.invokedynamic "makeConcatWithConstants" "PatternCollectionId(value=\x01)" "(J)Ljava/lang/String;")
      ⟨1, [.i64 v], (initDbJvmState [(0, .i64 v)] hp jh).locals, jh, hp⟩ =
      .inl (some ⟨2, [.str ("PatternCollectionId(value=" ++ Jvm.i64ToDecimalString v ++ ")")],
        (initDbJvmState [(0, .i64 v)] hp jh).locals, jh, hp⟩) := by
    have hev : Jvm.evalMakeConcatWithConstants "PatternCollectionId(value=\x01)" "(J)Ljava/lang/String;" [.i64 v]
        (dbBaseHooks.formatConcatArgExt jh hp) =
        some ("PatternCollectionId(value=" ++ Jvm.i64ToDecimalString v ++ ")", []) := by
      have hraw : Jvm.evalMakeConcatWithConstants "PatternCollectionId(value=\x01)" "(J)Ljava/lang/String;" [.i64 v]
          (dbBaseHooks.formatConcatArgExt jh hp) =
          some (foldCharsAppend "PatternCollectionId(value=".toList
            (Jvm.i64ToDecimalString v ++ foldCharsAppend ")".toList ""), []) := rfl
      rw [hraw, foldCharsAppend_eq, foldCharsAppend_eq]
      simp only [String.ofList_toList, String.append_empty, String.append_assoc]
    unfold Jvm.stepInstr
    simp only [beq_self_eq_true, ↓reduceIte, hev]
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hcat rfl]
  jvm_auto_step

theorem patternCollectionId_toString_equiv
    (selfAddr : Nat) (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? selfAddr = some (.instance clsPatternCollectionId [("value", .i64 v)])) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 PatternCollectionId_toString_prog
        (initDbJvmState [(0, .heapRef selfAddr)] hp jh) =
        some (.str ("PatternCollectionId(value=" ++ Jvm.i64ToDecimalString v ++ ")"), endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) (step_db_getfield dbBaseHooks hget rfl) rfl]
  jvm_auto_step

theorem patternCollectionId_hashCode_impl_equiv (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 PatternCollectionId_hashCode_impl_prog
        (initDbJvmState [(0, .i64 v)] hp jh) = some (.i32 (v ^^^ (v >>> 32)).toUInt32, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

theorem patternCollectionId_hashCode_equiv
    (selfAddr : Nat) (v : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? selfAddr = some (.instance clsPatternCollectionId [("value", .i64 v)])) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 PatternCollectionId_hashCode_prog
        (initDbJvmState [(0, .heapRef selfAddr)] hp jh) =
        some (.i32 (v ^^^ (v >>> 32)).toUInt32, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) (step_db_getfield dbBaseHooks hget rfl) rfl]
  jvm_auto_step

theorem patternCollectionId_equals_impl_equiv
    (v1 v2 : UInt64) (otherAddr : Nat) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? otherAddr = some (.instance clsPatternCollectionId [("value", .i64 v2)])) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 25 PatternCollectionId_equals_impl_prog
        (initDbJvmState [(0, .i64 v1), (2, .heapRef otherAddr)] hp jh) =
        some (.i32 (if v1 == v2 then 1 else 0), endSt) := by
  have hunbox :
      Jvm.stepInstr dbBaseHooks (.invokevirtual clsPatternCollectionId "unbox-impl" "()J")
        ⟨7, [.heapRef otherAddr],
          (initDbJvmState [(0, .i64 v1), (2, .heapRef otherAddr)] hp jh).locals, jh, hp⟩ =
        .inl (some ⟨8, [.i64 v2],
          (initDbJvmState [(0, .i64 v1), (2, .heapRef otherAddr)] hp jh).locals, jh, hp⟩) := by
    change (match jh.get? otherAddr with
      | some (.instance "com/alexvanyo/composelife/database/PatternCollectionId" fields) =>
        match (fields.find? (fun p : String × DbVal => p.1 == "value")).map Prod.snd with
        | some (.i64 v) => Sum.inl (some (⟨8, [.i64 v],
            (initDbJvmState [(0, .i64 v1), (2, .heapRef otherAddr)] hp jh).locals, jh, hp⟩ : DbState))
        | _ => Sum.inr none
      | _ => Sum.inr none) = _
    rw [hget]; rfl
  by_cases heq : v1 = v2
  · subst heq
    simp only [beq_self_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp)
      (step_db_instanceof_self dbBaseHooks hget) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp)
      (step_db_checkcast_self dbBaseHooks hget) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hunbox rfl]
    jvm_auto_step 4; dsimp only
    simp only [beq_self_eq_true, ↓reduceIte]
    jvm_auto_step
  · have hbeq : (v1 == v2) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp)
      (step_db_instanceof_self dbBaseHooks hget) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp)
      (step_db_checkcast_self dbBaseHooks hget) rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hunbox rfl]
    jvm_auto_step 4; dsimp only
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : v1.toBitVec.slt v2.toBitVec
    · simp only [hlt, ↓reduceIte]; jvm_auto_step
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; jvm_auto_step

theorem patternCollectionId_equals_equiv
    (selfAddr otherAddr : Nat) (v1 v2 : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (h1 : jh.get? selfAddr = some (.instance clsPatternCollectionId [("value", .i64 v1)]))
    (h2 : jh.get? otherAddr = some (.instance clsPatternCollectionId [("value", .i64 v2)])) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 PatternCollectionId_equals_prog
        (initDbJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] hp jh) =
        some (.i32 (if v1 == v2 then 1 else 0), endSt) := by
  have heqStep :
      Jvm.stepInstr dbBaseHooks (.invokestatic clsPatternCollectionId "equals-impl" "(JLjava/lang/Object;)Z")
        ⟨3, [.heapRef otherAddr, .i64 v1],
          (initDbJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] hp jh).locals, jh, hp⟩ =
        .inl (some ⟨4, [.i32 (if v1 == v2 then 1 else 0)],
          (initDbJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] hp jh).locals, jh, hp⟩) := by
    change (match jh.get? otherAddr with
      | some (.instance "com/alexvanyo/composelife/database/PatternCollectionId" fields) =>
        match (fields.find? (fun p : String × DbVal => p.1 == "value")).map Prod.snd with
        | some (.i64 ov) => Sum.inl (some (⟨4, [.i32 (if v1 == ov then 1 else 0)],
            (initDbJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] hp jh).locals, jh, hp⟩ : DbState))
        | _ => Sum.inr none
      | some _ => Sum.inl (some (⟨4, [.i32 0],
          (initDbJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] hp jh).locals, jh, hp⟩ : DbState))
      | none => Sum.inr none) = _
    rw [h2]; rfl
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) (step_db_getfield dbBaseHooks h1 rfl) rfl]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) heqStep rfl]
  jvm_auto_step

theorem patternCollectionId_equals_impl0_equiv (v1 v2 : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 PatternCollectionId_equals_impl0_prog
        (initDbJvmState [(0, .i64 v1), (2, .i64 v2)] hp jh) =
        some (.i32 (if v1 == v2 then 1 else 0), endSt) := by
  by_cases heq : v1 = v2
  · subst heq
    simp only [beq_self_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    simp only [beq_self_eq_true, ↓reduceIte]
    jvm_auto_step
  · have hbeq : (v1 == v2) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 3; dsimp only
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : v1.toBitVec.slt v2.toBitVec
    · simp only [hlt, ↓reduceIte]; jvm_auto_step
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; jvm_auto_step

/-! ### `PatternCollectionIdAdapter` (6 methods) -/

theorem patternCollectionIdAdapter_init_equiv
    (selfAddr : Nat) (fields : List (String × DbVal)) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? selfAddr = some (.instance clsPatternCollectionIdAdapter fields)) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 PatternCollectionIdAdapter_init_prog
        (initDbJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp)
    (step_db_object_init (fun _ => rfl) hget) rfl]
  jvm_auto_step

theorem patternCollectionIdAdapter_decode_equiv (selfVal : DbVal) (raw : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 PatternCollectionIdAdapter_decode_prog
        (initDbJvmState [(0, selfVal), (1, .i64 raw)] hp jh) =
        some (.i64 (decodePatternCollectionId raw).value, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, decodePatternCollectionId]; jvm_auto_step

theorem patternCollectionIdAdapter_encode_equiv
    (selfVal : DbVal) (id : PatternCollectionIdModel) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 PatternCollectionIdAdapter_encode_prog
        (initDbJvmState [(0, selfVal), (1, .i64 id.value)] hp jh) =
        some (.boxedLong (encodePatternCollectionId id), endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, encodePatternCollectionId]; jvm_auto_step

theorem patternCollectionIdAdapter_decode_1_equiv (selfVal : DbVal) (raw : UInt64) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbAdapterHooks 20 PatternCollectionIdAdapter_decode_1_prog
        (initDbJvmState [(0, selfVal), (1, .boxedLong raw)] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance clsPatternCollectionId [("value", .i64 (decodePatternCollectionId raw).value)]) := by
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState, decodePatternCollectionId]; jvm_auto_step
  · exact Jvm.jvmHeap_get?_alloc_self jh _

theorem patternCollectionIdAdapter_encode_1_equiv
    (selfVal : DbVal) (idAddr : Nat) (id : PatternCollectionIdModel) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? idAddr = some (.instance clsPatternCollectionId [("value", .i64 id.value)])) :
    ∃ endSt,
      Jvm.runJvmRes dbAdapterHooks 20 PatternCollectionIdAdapter_encode_1_prog
        (initDbJvmState [(0, selfVal), (1, .heapRef idAddr)] hp jh) =
        some (.boxedLong (encodePatternCollectionId id), endSt) := by
  have hunbox :
      Jvm.stepInstr dbAdapterHooks (.invokevirtual clsPatternCollectionId "unbox-impl" "()J")
        ⟨3, [.heapRef idAddr, selfVal],
          (initDbJvmState [(0, selfVal), (1, .heapRef idAddr)] hp jh).locals, jh, hp⟩ =
        .inl (some ⟨4, [.i64 id.value, selfVal],
          (initDbJvmState [(0, selfVal), (1, .heapRef idAddr)] hp jh).locals, jh, hp⟩) := by
    change (match jh.get? idAddr with
      | some (.instance "com/alexvanyo/composelife/database/PatternCollectionId" fields) =>
        match (fields.find? (fun p : String × DbVal => p.1 == "value")).map Prod.snd with
        | some (.i64 v) => Sum.inl (some (⟨4, [.i64 v, selfVal],
            (initDbJvmState [(0, selfVal), (1, .heapRef idAddr)] hp jh).locals, jh, hp⟩ : DbState))
        | _ => Sum.inr none
      | _ => Sum.inr none) = _
    rw [hget]; rfl
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, encodePatternCollectionId]
  jvm_auto_step 2; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbAdapterHooks rfl (by simp)
    (step_db_checkcast_self dbAdapterHooks hget) rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr dbAdapterHooks rfl (by simp) hunbox rfl]
  jvm_auto_step

theorem patternCollectionIdAdapter_clinit_equiv (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 5 PatternCollectionIdAdapter_clinit_prog
        (initDbJvmState [] hp jh) = some (.unit, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

/-! ### `InstantAdapter` (6 methods) -/

theorem instantAdapter_init_equiv
    (selfAddr : Nat) (fields : List (String × DbVal)) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? selfAddr = some (.instance clsInstantAdapter fields)) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 InstantAdapter_init_prog
        (initDbJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp)
    (step_db_object_init (fun _ => rfl) hget) rfl]
  jvm_auto_step

theorem instantAdapter_decode_equiv
    (selfVal : DbVal) (s : String) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hclean : jh.getStatic? "kotlin/time/Instant" "Companion" = none) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 20 InstantAdapter_decode_prog
        (initDbJvmState [(0, selfVal), (1, .str s)] hp jh) =
        some (.ext (.instant (decodeInstant hp.parseInstant s)), endSt) := by
  have hstat :
      Jvm.stepInstr dbBaseHooks (.getstatic "kotlin/time/Instant" "Companion" "Lkotlin/time/Instant$Companion;")
        ⟨3, [], (initDbJvmState [(0, selfVal), (1, .str s)] hp jh).locals, jh, hp⟩ =
        .inl (some ⟨4, [.ext .instantCompanion],
          (initDbJvmState [(0, selfVal), (1, .str s)] hp jh).locals, jh, hp⟩) := by
    unfold Jvm.stepInstr; dsimp only; rw [hclean]; rfl
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, decodeInstant]
  jvm_auto_step 3; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hstat rfl]
  jvm_auto_step

theorem instantAdapter_encode_equiv
    (selfVal : DbVal) (iso : String) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 20 InstantAdapter_encode_prog
        (initDbJvmState [(0, selfVal), (1, .ext (.instant iso))] hp jh) =
        some (.str (encodeInstant hp.formatInstant iso), endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, encodeInstant]; jvm_auto_step

theorem instantAdapter_decode_1_equiv
    (selfVal : DbVal) (s : String) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hclean : jh.getStatic? "kotlin/time/Instant" "Companion" = none) :
    ∃ endSt,
      Jvm.runJvmRes dbAdapterHooks 20 InstantAdapter_decode_1_prog
        (initDbJvmState [(0, selfVal), (1, .str s)] hp jh) =
        some (.ext (.instant (decodeInstant hp.parseInstant s)), endSt) := by
  obtain ⟨decEnd, hdec⟩ := instantAdapter_decode_equiv selfVal s hp jh hclean
  have hcall :
      Jvm.stepInstr dbAdapterHooks
        (.invokevirtual clsInstantAdapter "decode" "(Ljava/lang/String;)Lkotlin/time/Instant;")
        ⟨3, [.str s, selfVal], (initDbJvmState [(0, selfVal), (1, .str s)] hp jh).locals, jh, hp⟩ =
        .inl (some ⟨4, [.ext (.instant (decodeInstant hp.parseInstant s))],
          (initDbJvmState [(0, selfVal), (1, .str s)] hp jh).locals, decEnd.jvmHeap, decEnd.heap⟩) := by
    change (match Jvm.runJvmRes dbBaseHooks 20 InstantAdapter_decode_prog
        (initDbJvmState [(0, selfVal), (1, .str s)] hp jh) with
      | some (retVal, endSt) => Sum.inl (some (⟨4, [retVal],
          (initDbJvmState [(0, selfVal), (1, .str s)] hp jh).locals, endSt.jvmHeap, endSt.heap⟩ : DbState))
      | none => Sum.inr none) = _
    rw [hdec]
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 3; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbAdapterHooks rfl (by simp) hcall rfl]
  jvm_auto_step

theorem instantAdapter_encode_1_equiv
    (selfVal : DbVal) (iso : String) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbAdapterHooks 20 InstantAdapter_encode_1_prog
        (initDbJvmState [(0, selfVal), (1, .ext (.instant iso))] hp jh) =
        some (.str (encodeInstant hp.formatInstant iso), endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, encodeInstant]; jvm_auto_step

theorem instantAdapter_clinit_equiv (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 5 InstantAdapter_clinit_prog
        (initDbJvmState [] hp jh) = some (.unit, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

/-! ### `CellState$Adapter` (4 methods) & `PatternCollection$Adapter` (5 methods) -/

theorem cellState_adapter_init_equiv
    (idAd pcAd : Nat) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsCellStateAdapter [])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 25 CellState_Adapter_init_prog
        (initDbJvmState
          [(0, .heapRef selfAddr), (1, .ext (.columnAdapter idAd)), (2, .ext (.columnAdapter pcAd))]
          hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsCellStateAdapter
        [("patternCollectionIdAdapter", .ext (.columnAdapter pcAd)),
         ("idAdapter", .ext (.columnAdapter idAd))]) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance clsCellStateAdapter [])).2
  let locs0 := (initDbJvmState
    [(0, .heapRef selfAddr), (1, .ext (.columnAdapter idAd)), (2, .ext (.columnAdapter pcAd))] hp jh0).locals
  have hget0 := Jvm.jvmHeap_get?_alloc_self jh (.instance clsCellStateAdapter [])
  have hput1 := Jvm.stepInstr_putfield_instance (hooks := dbBaseHooks)
    (pc := 10) (cls := clsCellStateAdapter) (field := "idAdapter") (desc := "Lapp/cash/sqldelight/ColumnAdapter;")
    (v := .ext (.columnAdapter idAd)) (rest := []) (locs := locs0) (hp := hp) hget0 (by decide)
  have hget1 := Jvm.jvmHeap_get?_set_self
    (w := .instance clsCellStateAdapter [("idAdapter", .ext (.columnAdapter idAd))]) hget0
  have hput2 := Jvm.stepInstr_putfield_instance (hooks := dbBaseHooks)
    (pc := 13) (cls := clsCellStateAdapter) (field := "patternCollectionIdAdapter")
    (desc := "Lapp/cash/sqldelight/ColumnAdapter;")
    (v := .ext (.columnAdapter pcAd)) (rest := []) (locs := locs0) (hp := hp) hget1 (by decide)
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 7; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp)
      (step_db_object_init (fun _ => rfl) hget0) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hput1 rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hput2 rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hget1

theorem cellState_adapter_getIdAdapter_equiv
    (selfAddr : Nat) (idAd : DbVal) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? selfAddr = some (.instance clsCellStateAdapter [("idAdapter", idAd)])) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 CellState_Adapter_getIdAdapter_prog
        (initDbJvmState [(0, .heapRef selfAddr)] hp jh) = some (idAd, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) (step_db_getfield dbBaseHooks hget rfl) rfl]
  jvm_auto_step

theorem cellState_adapter_getPatternCollectionIdAdapter_equiv
    (selfAddr : Nat) (pcAd : DbVal) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? selfAddr = some (.instance clsCellStateAdapter [("patternCollectionIdAdapter", pcAd)])) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 CellState_Adapter_getPatternCollectionIdAdapter_prog
        (initDbJvmState [(0, .heapRef selfAddr)] hp jh) = some (pcAd, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) (step_db_getfield dbBaseHooks hget rfl) rfl]
  jvm_auto_step

theorem cellState_adapter_clinit_equiv (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 5 CellState_Adapter_clinit_prog
        (initDbJvmState [] hp jh) = some (.unit, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

theorem patternCollection_adapter_init_equiv
    (idAd okAd errAd : Nat) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsPatternCollectionAdapter [])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 30 PatternCollection_Adapter_init_prog
        (initDbJvmState
          [(0, .heapRef selfAddr), (1, .ext (.columnAdapter idAd)),
           (2, .ext (.columnAdapter okAd)), (3, .ext (.columnAdapter errAd))]
          hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsPatternCollectionAdapter
        [("lastUnsuccessfulSynchronizationTimestampAdapter", .ext (.columnAdapter errAd)),
         ("lastSuccessfulSynchronizationTimestampAdapter", .ext (.columnAdapter okAd)),
         ("idAdapter", .ext (.columnAdapter idAd))]) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance clsPatternCollectionAdapter [])).2
  let locs0 := (initDbJvmState
    [(0, .heapRef selfAddr), (1, .ext (.columnAdapter idAd)),
     (2, .ext (.columnAdapter okAd)), (3, .ext (.columnAdapter errAd))] hp jh0).locals
  have hget0 := Jvm.jvmHeap_get?_alloc_self jh (.instance clsPatternCollectionAdapter [])
  have hput1 := Jvm.stepInstr_putfield_instance (hooks := dbBaseHooks)
    (pc := 13) (cls := clsPatternCollectionAdapter) (field := "idAdapter")
    (desc := "Lapp/cash/sqldelight/ColumnAdapter;")
    (v := .ext (.columnAdapter idAd)) (rest := []) (locs := locs0) (hp := hp) hget0 (by decide)
  have hget1 := Jvm.jvmHeap_get?_set_self
    (w := .instance clsPatternCollectionAdapter [("idAdapter", .ext (.columnAdapter idAd))]) hget0
  have hput2 := Jvm.stepInstr_putfield_instance (hooks := dbBaseHooks)
    (pc := 16) (cls := clsPatternCollectionAdapter)
    (field := "lastSuccessfulSynchronizationTimestampAdapter")
    (desc := "Lapp/cash/sqldelight/ColumnAdapter;")
    (v := .ext (.columnAdapter okAd)) (rest := []) (locs := locs0) (hp := hp) hget1 (by decide)
  have hget2 := Jvm.jvmHeap_get?_set_self
    (w := .instance clsPatternCollectionAdapter
      [("lastSuccessfulSynchronizationTimestampAdapter", .ext (.columnAdapter okAd)),
       ("idAdapter", .ext (.columnAdapter idAd))]) hget1
  have hput3 := Jvm.stepInstr_putfield_instance (hooks := dbBaseHooks)
    (pc := 19) (cls := clsPatternCollectionAdapter)
    (field := "lastUnsuccessfulSynchronizationTimestampAdapter")
    (desc := "Lapp/cash/sqldelight/ColumnAdapter;")
    (v := .ext (.columnAdapter errAd)) (rest := []) (locs := locs0) (hp := hp) hget2 (by decide)
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 10; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp)
      (step_db_object_init (fun _ => rfl) hget0) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hput1 rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hput2 rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hput3 rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hget2

theorem patternCollection_adapter_getIdAdapter_equiv
    (selfAddr : Nat) (idAd : DbVal) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? selfAddr = some (.instance clsPatternCollectionAdapter [("idAdapter", idAd)])) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 PatternCollection_Adapter_getIdAdapter_prog
        (initDbJvmState [(0, .heapRef selfAddr)] hp jh) = some (idAd, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) (step_db_getfield dbBaseHooks hget rfl) rfl]
  jvm_auto_step

theorem patternCollection_adapter_getLastSuccessfulSyncAdapter_equiv
    (selfAddr : Nat) (okAd : DbVal) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? selfAddr = some (.instance clsPatternCollectionAdapter
      [("lastSuccessfulSynchronizationTimestampAdapter", okAd)])) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 PatternCollection_Adapter_getLastSuccessfulSynchronizationTimestampAdapter_prog
        (initDbJvmState [(0, .heapRef selfAddr)] hp jh) = some (okAd, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) (step_db_getfield dbBaseHooks hget rfl) rfl]
  jvm_auto_step

theorem patternCollection_adapter_getLastUnsuccessfulSyncAdapter_equiv
    (selfAddr : Nat) (errAd : DbVal) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hget : jh.get? selfAddr = some (.instance clsPatternCollectionAdapter
      [("lastUnsuccessfulSynchronizationTimestampAdapter", errAd)])) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 PatternCollection_Adapter_getLastUnsuccessfulSynchronizationTimestampAdapter_prog
        (initDbJvmState [(0, .heapRef selfAddr)] hp jh) = some (errAd, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) (step_db_getfield dbBaseHooks hget rfl) rfl]
  jvm_auto_step

theorem patternCollection_adapter_clinit_equiv (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 5 PatternCollection_Adapter_clinit_prog
        (initDbJvmState [] hp jh) = some (.unit, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

end Database.KotlinJvmVerification

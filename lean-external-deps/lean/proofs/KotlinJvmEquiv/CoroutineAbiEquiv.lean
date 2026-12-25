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
import Jvm.Tactics
import KotlinJvmBytecode

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open Jvm

/-!
# Kotlin Coroutines JVM ABI (`Boxing` & `SpillingKt`) Bytecode Equivalence

Proves symbolic JVM bytecode equivalence for all 9 lifted coroutine ABI methods:
- `kotlin/coroutines/jvm/internal/Boxing` (8 methods: `boxBoolean`, `boxByte`, `boxShort`,
  `boxInt`, `boxLong`, `boxFloat`, `boxDouble`, `boxChar`)
- `kotlin/coroutines/jvm/internal/SpillingKt` (1 method: `nullOutSpilledVariable`)
-/

/-- Private extension domain for coroutine ABI (`Boxing` / `SpillingKt`) JVM verification. -/
inductive CoroAbiExt where
  | empty
  deriving DecidableEq, Repr, Inhabited

/-- Signed 8-bit narrowing matching JVM `(B)` byte parameter representation. -/
def coroAbiSignExtend8 (v : UInt32) : UInt32 :=
  UInt32.ofBitVec ((v.toBitVec.setWidth 8).signExtend 32)

/-- Signed 16-bit narrowing matching JVM `(S)` short parameter representation. -/
def coroAbiSignExtend16 (v : UInt32) : UInt32 :=
  UInt32.ofBitVec ((v.toBitVec.setWidth 16).signExtend 32)

/-- Unsigned 16-bit narrowing matching JVM `(C)` char parameter representation. -/
def coroAbiZeroExtend16 (v : UInt32) : UInt32 :=
  v &&& 0xFFFF

/-- Initial JVM state helper for coroutine ABI bytecode execution. -/
def coroAbiInitState (slots : List (Nat × JvmVal CoroAbiExt))
    (jvmHeap : JvmHeap CoroAbiExt := {}) : JvmState CoroAbiExt Unit :=
  initJvmState slots (.i32 0) () jvmHeap

/-- Read the boxed `"value"` field of a heap-allocated `cls` wrapper object. -/
def coroAbiReadBoxedField? (jh : JvmHeap CoroAbiExt) (cls : String) (v : JvmVal CoroAbiExt) :
    Option (JvmVal CoroAbiExt) :=
  match v with
  | .heapRef addr =>
    match jh.objects.toList[addr]? with
    | some (.instance objCls fields) =>
      if objCls == cls then
        (fields.find? (fun (f, _) => f == "value")).map Prod.snd
      else none
    | _ => none
  | _ => none

/-- Self-contained JVM hooks for `kotlin.coroutines.jvm.internal.Boxing` and `SpillingKt`. -/
def coroAbiHooks : JvmHooks CoroAbiExt Unit where
  isSubtypeOf subCls supCls :=
    match subCls, supCls with
    | "java/lang/Short", "java/lang/Number" => true
    | "java/lang/Short", "java/io/Serializable" => true
    | "java/lang/Short", "java/lang/Comparable" => true
    | "java/lang/Float", "java/lang/Number" => true
    | "java/lang/Float", "java/io/Serializable" => true
    | "java/lang/Float", "java/lang/Comparable" => true
    | "java/lang/Double", "java/lang/Number" => true
    | "java/lang/Double", "java/io/Serializable" => true
    | "java/lang/Double", "java/lang/Comparable" => true
    | "java/lang/Character", "java/io/Serializable" => true
    | "java/lang/Character", "java/lang/Comparable" => true
    | _, _ => defaultIsSubtypeOf subCls supCls
  stepNewClass st cls :=
    match cls with
    | "java/lang/Short" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance "java/lang/Short" [("value", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "java/lang/Integer" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance "java/lang/Integer" [("value", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "java/lang/Long" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance "java/lang/Long" [("value", .i64 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "java/lang/Float" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance "java/lang/Float" [("value", .f32 (Float32.ofBits 0))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "java/lang/Double" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance "java/lang/Double" [("value", .f64 (Float.ofBits 0))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "java/lang/Character" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance "java/lang/Character" [("value", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | _ => .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Short", "<init>", "(S)V", v :: .heapRef addr :: rest =>
      match v.asI32? with
      | some x =>
        let h' := st.jvmHeap.writeField addr "value" (.i32 (coroAbiSignExtend16 x))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "java/lang/Integer", "<init>", "(I)V", v :: .heapRef addr :: rest =>
      match v.asI32? with
      | some x =>
        let h' := st.jvmHeap.writeField addr "value" (.i32 x)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "java/lang/Long", "<init>", "(J)V", v :: .heapRef addr :: rest =>
      match v.asI64? with
      | some x =>
        let h' := st.jvmHeap.writeField addr "value" (.i64 x)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "java/lang/Float", "<init>", "(F)V", v :: .heapRef addr :: rest =>
      match v.asF32? with
      | some f =>
        let h' := st.jvmHeap.writeField addr "value" (.f32 f)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "java/lang/Double", "<init>", "(D)V", v :: .heapRef addr :: rest =>
      match v.asF64? with
      | some d =>
        let h' := st.jvmHeap.writeField addr "value" (.f64 d)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "java/lang/Character", "<init>", "(C)V", v :: .heapRef addr :: rest =>
      match v.asI32? with
      | some c =>
        let h' := st.jvmHeap.writeField addr "value" (.i32 (coroAbiZeroExtend16 c))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Byte", "valueOf", "(B)Ljava/lang/Byte;", v :: rest =>
      match v.asI32? with
      | some b =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedByte (coroAbiSignExtend8 b) :: rest })
      | none => .inr none
    | _, _, _, _ => .inr none

local instance : HasDefaultIsZero coroAbiHooks := ⟨rfl⟩

/-! ### `kotlin.coroutines.jvm.internal.Boxing` (8 methods) -/

theorem boxing_boxBoolean_equiv (x : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes coroAbiHooks 10 Boxing_boxBoolean_prog
        (coroAbiInitState [(0, .i32 x)]) =
        some (.boxedBool (x != 0), endSt) := by
  jvm_prove

theorem boxing_boxBoolean_bool_equiv (b : Bool) :
    ∃ endSt,
      Jvm.runJvmRes coroAbiHooks 10 Boxing_boxBoolean_prog
        (coroAbiInitState [(0, .bool b)]) =
        some (.boxedBool b, endSt) := by
  cases b <;> jvm_prove

theorem boxing_boxByte_equiv (b : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes coroAbiHooks 10 Boxing_boxByte_prog
        (coroAbiInitState [(0, .i32 b)]) =
        some (.boxedByte (coroAbiSignExtend8 b), endSt) := by
  jvm_prove

theorem boxing_boxShort_equiv (s : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes coroAbiHooks 10 Boxing_boxShort_prog
        (coroAbiInitState [(0, .i32 s)]) =
        some (.heapRef 0, endSt) ∧
      coroAbiReadBoxedField? endSt.jvmHeap "java/lang/Short" (.heapRef 0) =
        some (.i32 (coroAbiSignExtend16 s)) := by
  jvm_prove

theorem boxing_boxInt_equiv (n : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes coroAbiHooks 10 Boxing_boxInt_prog
        (coroAbiInitState [(0, .i32 n)]) =
        some (.heapRef 0, endSt) ∧
      coroAbiReadBoxedField? endSt.jvmHeap "java/lang/Integer" (.heapRef 0) =
        some (.i32 n) := by
  jvm_prove

theorem boxing_boxLong_equiv (n : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes coroAbiHooks 10 Boxing_boxLong_prog
        (coroAbiInitState [(0, .i64 n)]) =
        some (.heapRef 0, endSt) ∧
      coroAbiReadBoxedField? endSt.jvmHeap "java/lang/Long" (.heapRef 0) =
        some (.i64 n) := by
  jvm_prove

theorem boxing_boxFloat_equiv (f : Float32) :
    ∃ endSt,
      Jvm.runJvmRes coroAbiHooks 10 Boxing_boxFloat_prog
        (coroAbiInitState [(0, .f32 f)]) =
        some (.heapRef 0, endSt) ∧
      coroAbiReadBoxedField? endSt.jvmHeap "java/lang/Float" (.heapRef 0) =
        some (.f32 f) := by
  jvm_prove

theorem boxing_boxDouble_equiv (d : Float) :
    ∃ endSt,
      Jvm.runJvmRes coroAbiHooks 10 Boxing_boxDouble_prog
        (coroAbiInitState [(0, .f64 d)]) =
        some (.heapRef 0, endSt) ∧
      coroAbiReadBoxedField? endSt.jvmHeap "java/lang/Double" (.heapRef 0) =
        some (.f64 d) := by
  jvm_prove

theorem boxing_boxChar_equiv (c : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes coroAbiHooks 10 Boxing_boxChar_prog
        (coroAbiInitState [(0, .i32 c)]) =
        some (.heapRef 0, endSt) ∧
      coroAbiReadBoxedField? endSt.jvmHeap "java/lang/Character" (.heapRef 0) =
        some (.i32 (coroAbiZeroExtend16 c)) := by
  jvm_prove

/-! ### `kotlin.coroutines.jvm.internal.SpillingKt` (1 method) -/

theorem spillingKt_nullOutSpilledVariable_equiv (v : JvmVal CoroAbiExt) :
    ∃ endSt,
      Jvm.runJvmRes coroAbiHooks 10 SpillingKt_nullOutSpilledVariable_prog
        (coroAbiInitState [(0, v)]) =
        some (.null, endSt) := by
  jvm_prove

end ExternalDeps.KotlinJvmVerification

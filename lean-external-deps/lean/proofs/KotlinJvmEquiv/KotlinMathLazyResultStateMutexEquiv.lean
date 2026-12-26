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

import JvmSemantics
import KotlinJvmBytecode

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open Jvm

/-!
# Kotlin Math, Lazy, Result, Exceptions, StateObjectImpl, and MutexKt JVM Bytecode Equivalence

Proves symbolic JVM bytecode equivalence for all 167 lifted methods (and 3 companion exception
handler tables) in Wave 8A Slice 2:
- `kotlin/math/MathKt` & `kotlin/math/MathKt__MathJVMKt` (1 + 109 = 110 methods)
- `kotlin/InitializedLazyImpl` (4 methods)
- `kotlin/LazyKt` & `kotlin/LazyKt__LazyJVMKt` (1 + 4 = 5 methods)
- `kotlin/SafePublicationLazyImpl` (8 methods)
- `kotlin/Result` & `kotlin/Result$Failure` (17 + 4 = 21 methods)
- `kotlin/KotlinNothingValueException` (4 methods)
- `kotlin/NotImplementedError` (3 methods)
- `androidx/compose/runtime/snapshots/StateObjectImpl` (4 methods, including lock-free CAS retry loop)
- `kotlinx/coroutines/sync/MutexKt` (8 methods, 3 with companion `*_handlers` exception tables)
-/

/-! ## Polymorphic zero-`whnf` fast-stepping helpers -/

private theorem fast_step_invokestatic {Ext Heap : Type} {hooks : JvmHooks Ext Heap}
    {f pc : Nat} {prog rest : List JvmInstr} {cls method desc : String} {st st' : JvmState Ext Heap}
    (hstep : Jvm.stepInstr hooks (.invokestatic cls method desc) { st with pc := pc } = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.invokestatic cls method desc :: rest) st =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest st' := by
  simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte, hstep, hpc]

private theorem fast_step_invokevirtual {Ext Heap : Type} {hooks : JvmHooks Ext Heap}
    {f pc : Nat} {prog rest : List JvmInstr} {cls method desc : String} {st st' : JvmState Ext Heap}
    (hstep : Jvm.stepInstr hooks (.invokevirtual cls method desc) { st with pc := pc } = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.invokevirtual cls method desc :: rest) st =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest st' := by
  simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte, hstep, hpc]

private theorem fast_step_ifeq_true {Ext Heap : Type} {hooks : JvmHooks Ext Heap}
    {f pc target : Nat} {prog rest : List JvmInstr} {st : JvmState Ext Heap}
    {v : JvmVal Ext} {stkRest : List (JvmVal Ext)}
    (hstk : st.stack = v :: stkRest)
    (hz : hooks.isZero? v = some true) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.ifeq target :: rest) st =
      Jvm.runJvmResFast hooks f prog target (prog.drop target) { st with pc := target, stack := stkRest } := by
  simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, hstk, hz, ↓reduceIte]

private theorem fast_step_ifeq_false {Ext Heap : Type} {hooks : JvmHooks Ext Heap}
    {f pc target : Nat} {prog rest : List JvmInstr} {st : JvmState Ext Heap}
    {v : JvmVal Ext} {stkRest : List (JvmVal Ext)}
    (hstk : st.stack = v :: stkRest)
    (hz : hooks.isZero? v = some false) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.ifeq target :: rest) st =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest { st with pc := pc + 1, stack := stkRest } := by
  simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, hstk, hz,
    Bool.false_eq_true, ↓reduceIte]

/-! ## Part 1: `kotlin.math.MathKt` & `MathKt__MathJVMKt` (110 methods) -/

/-- Exact IEEE-754 `kotlin/math/Constants.LN2` (`ln 2`). -/
abbrev mathConstLN2 : Float := Float.ofBits 0x3fe62e42fefa39ef

/-- Exact IEEE-754 `kotlin/math/Constants.taylor_2_bound` (`sqrt(2^-52) = 2^-26`). -/
abbrev mathConstTaylor2Bound : Float := Float.ofBits 0x3e50000000000000

/-- Exact IEEE-754 `kotlin/math/Constants.taylor_n_bound` (`sqrt(2^-26) = 2^-13`). -/
abbrev mathConstTaylorNBound : Float := Float.ofBits 0x3f20000000000000

/-- Exact IEEE-754 `kotlin/math/Constants.upper_taylor_2_bound` (`1 / 2^-26 = 2^26`). -/
abbrev mathConstUpperTaylor2Bound : Float := Float.ofBits 0x4190000000000000

/-- Exact IEEE-754 `kotlin/math/Constants.upper_taylor_n_bound` (`1 / 2^-13 = 2^13`). -/
abbrev mathConstUpperTaylorNBound : Float := Float.ofBits 0x40c0000000000000

/-- Canonical double NaN (`0x7ff8000000000000`). -/
abbrev mathDoubleNaN : Float := Float.ofBits 9221120237041090560

/-- Canonical float NaN (`0x7fc00000`). -/
abbrev mathFloatNaN : Float32 := Float32.ofBits 2143289344

/-- Double `-∞` (`0xfff0000000000000`). -/
abbrev mathDoubleNegInf : Float := Float.ofBits 18442240474082181120

/-- Double `Int.MAX_VALUE` (`2147483647.0`). -/
abbrev mathDoubleIntMax : Float := Float.ofBits 4746794007244308480

/-- Double `Int.MIN_VALUE` (`-2147483648.0`). -/
abbrev mathDoubleIntMin : Float := Float.ofBits 13970166044103278592

/-- Double `2.0` (`0x4000000000000000`). -/
abbrev mathDoubleTwoBits : Float := Float.ofBits 4611686018427387904

/-- Exact `java.lang.Math.abs(double)` (clears IEEE-754 sign bit). -/
abbrev mathAbsF64 (d : Float) : Float :=
  Float.ofBits (d.toBits &&& 0x7FFFFFFFFFFFFFFF)

/-- Exact `java.lang.Math.min(double, double)` (propagates NaN, prefers `-0.0`). -/
def mathMinF64 (a b : Float) : Float :=
  if a.isNaN then a
  else if b.isNaN then b
  else if a == 0.0 && b == 0.0 && b.toBits == 0x8000000000000000 then b
  else if a <= b then a
  else b

/-- Exact `java.lang.Math.max(double, double)` (propagates NaN, prefers `+0.0`). -/
def mathMaxF64 (a b : Float) : Float :=
  if a.isNaN then a
  else if b.isNaN then b
  else if a == 0.0 && b == 0.0 && a.toBits == 0x8000000000000000 then b
  else if a >= b then a
  else b

/-- Exact `java.lang.Math.signum(double)`. -/
def mathSignumF64 (d : Float) : Float :=
  if d.isNaN || d == 0.0 then d else if d < 0.0 then -1.0 else 1.0

/-- Exact `java.lang.Math.signum(float)` matching `Jvm.stepInvokeStaticGeneric`. -/
abbrev mathSignumF32 (f : Float32) : Float32 :=
  if f.isNaN || f == 0.0 then f else if f < 0.0 then (-1.0 : Float32) else (1.0 : Float32)

/-- Exact `java.lang.Math.copySign(double, double)`. -/
def mathCopySignF64 (mag sign : Float) : Float :=
  Float.ofBits ((mag.toBits &&& 0x7FFFFFFFFFFFFFFF) ||| (sign.toBits &&& 0x8000000000000000))

/-- Exact `java.lang.Math.copySign(float, float)`. -/
def mathCopySignF32 (mag sign : Float32) : Float32 :=
  Float32.ofBits ((mag.toBits &&& 0x7FFFFFFF) ||| (sign.toBits &&& 0x80000000))

/-- Exact `java.lang.Math.ulp(double)`. -/
def mathUlpF64 (d : Float) : Float :=
  if d.isNaN then d
  else if d.isInf then Float.ofBits 0x7FF0000000000000
  else
    let exp := (d.toBits >>> 52) &&& 0x7FF
    if exp <= 52 then Float.ofBits 1
    else Float.ofBits ((exp - 52) <<< 52)

/-- Exact `java.lang.Math.ulp(float)`. -/
def mathUlpF32 (f : Float32) : Float32 :=
  if f.isNaN then f
  else if f.isInf then Float32.ofBits 0x7F800000
  else
    let exp := (f.toBits >>> 23) &&& 0xFF
    if exp <= 23 then Float32.ofBits 1
    else Float32.ofBits ((exp - 23) <<< 23)

/-- Exact `java.lang.Math.nextUp(double)`. -/
def mathNextUpF64 (d : Float) : Float :=
  if d.isNaN || d.toBits == 0x7FF0000000000000 then d
  else if d == 0.0 then Float.ofBits 1
  else if d > 0.0 then Float.ofBits (d.toBits + 1)
  else Float.ofBits (d.toBits - 1)

/-- Exact `java.lang.Math.nextUp(float)`. -/
def mathNextUpF32 (f : Float32) : Float32 :=
  if f.isNaN || f.toBits == 0x7F800000 then f
  else if f == 0.0 then Float32.ofBits 1
  else if f > 0.0 then Float32.ofBits (f.toBits + 1)
  else Float32.ofBits (f.toBits - 1)

/-- Exact `java.lang.Math.nextAfter(double, double)`. -/
def mathNextAfterF64 (start dir : Float) : Float :=
  if start.isNaN || dir.isNaN then start + dir
  else if start == dir then dir
  else if start == 0.0 then
    if dir > 0.0 then Float.ofBits 1 else Float.ofBits 0x8000000000000001
  else if (start < dir) == (start > 0.0) then Float.ofBits (start.toBits + 1)
  else Float.ofBits (start.toBits - 1)

/-- Exact `java.lang.Math.nextAfter(float, double)`. -/
def mathNextAfterF32 (start : Float32) (dir : Float) : Float32 :=
  if start.isNaN || dir.isNaN then start + dir.toFloat32
  else if start.toFloat == dir then dir.toFloat32
  else if start == 0.0 then
    if dir > 0.0 then Float32.ofBits 1 else Float32.ofBits 0x80000001
  else if (start.toFloat < dir) == (start > 0.0) then Float32.ofBits (start.toBits + 1)
  else Float32.ofBits (start.toBits - 1)

/-- Pure model of `java.lang.Math.expm1(double)`. -/
def mathExpm1F64 (x : Float) : Float := Float.exp x - 1.0

/-- Pure model of `java.lang.Math.log1p(double)`. -/
def mathLog1pF64 (x : Float) : Float := Float.log (1.0 + x)

/-- Pure model of `java.lang.Math.hypot(double, double)`. -/
def mathHypotF64 (x y : Float) : Float := Float.sqrt (x * x + y * y)

/-- Pure model of `java.lang.Math.IEEEremainder(double, double)`. -/
abbrev mathIeeeRemF64 (x y : Float) : Float := Jvm.drem64 x y

/-- Pure model of `java.lang.Math.rint(double)` (round-to-nearest integer as double). -/
def mathRintF64 (x : Float) : Float := Float.round x

/-- Pure model of `java.lang.Math.round(double)J`. -/
abbrev mathRoundF64 (d : Float) : UInt64 :=
  if d.isNaN then 0 else Jvm.floatToI64 (d + 0.5).floor

/-- Pure model of `java.lang.Math.round(float)I`. -/
abbrev lrsmMathRoundF32 (f : Float32) : UInt32 :=
  if f.isNaN then 0 else Jvm.floatToI32 (f.toFloat + 0.5).floor

/-- Pure `java.lang.Integer.signum(int)`. -/
def mathIntSignum (n : UInt32) : UInt32 :=
  if n == 0 then 0 else if n.toBitVec.slt 0#32 then 4294967295 else 1

/-- Pure `java.lang.Long.signum(long)`. -/
def mathLongSignum (n : UInt64) : UInt32 :=
  if n == 0 then 0 else if n.toBitVec.slt 0#64 then 4294967295 else 1

/-- Pure signed `java.lang.Math.abs(int)`. -/
abbrev mathAbsI32 (n : UInt32) : UInt32 :=
  if n.toBitVec.slt 0#32 then -n else n

/-- Pure signed `java.lang.Math.min(int, int)`. -/
abbrev mathMinI32 (a b : UInt32) : UInt32 :=
  if a.toBitVec.slt b.toBitVec then a else b

/-- Pure signed `java.lang.Math.max(int, int)`. -/
abbrev mathMaxI32 (a b : UInt32) : UInt32 :=
  if a.toBitVec.slt b.toBitVec then b else a

/-- Pure signed `java.lang.Math.abs(long)`. -/
abbrev mathAbsI64 (n : UInt64) : UInt64 :=
  if n.toBitVec.slt 0#64 then -n else n

/-- Pure signed `java.lang.Math.min(long, long)`. -/
def mathMinI64 (a b : UInt64) : UInt64 :=
  if a.toBitVec.slt b.toBitVec then a else b

/-- Pure signed `java.lang.Math.max(long, long)`. -/
def mathMaxI64 (a b : UInt64) : UInt64 :=
  if a.toBitVec.slt b.toBitVec then b else a

/-- Pure `MathKt.asinh(double)` specification matching the lifted piecewise Taylor/log algorithm. -/
abbrev mathAsinhSpec (x : Float) : Float :=
  if mathConstTaylorNBound < x ∨ (x == mathConstTaylorNBound) = true then
    if mathConstUpperTaylorNBound < x then
      if mathConstUpperTaylor2Bound < x then
        Float.log x + mathConstLN2
      else
        Float.log (x * Jvm.i32ToFloat 2 + Jvm.i32ToFloat 1 / (x * Jvm.i32ToFloat 2))
    else
      Float.log (x + Float.sqrt (x * x + Jvm.i32ToFloat 1))
  else if x < -mathConstTaylorNBound ∨ (x == -mathConstTaylorNBound) = true then
    -(Float.asinh (-x))
  else
    let ax := mathAbsF64 x
    if mathConstTaylor2Bound < ax ∨ (ax == mathConstTaylor2Bound) = true then
      x - x * x * x / Jvm.i32ToFloat 6
    else
      x

/-- Pure `MathKt.acosh(double)` specification matching the lifted piecewise Taylor/log algorithm. -/
abbrev mathAcoshSpec (x : Float) : Float :=
  if x < 1.0 then
    mathDoubleNaN
  else if mathConstUpperTaylor2Bound < x then
    Float.log x + mathConstLN2
  else
    let xm1 := x - Jvm.i32ToFloat 1
    if mathConstTaylorNBound < xm1 ∨ (xm1 == mathConstTaylorNBound) = true then
      Float.log (x + Float.sqrt (x * x - Jvm.i32ToFloat 1))
    else
      let y := Float.sqrt xm1
      let r :=
        if mathConstTaylor2Bound < y ∨ (y == mathConstTaylor2Bound) = true then
          y - y * y * y / Jvm.i32ToFloat 12
        else
          y
      Float.sqrt mathDoubleTwoBits * r

/-- Pure `MathKt.atanh(double)` specification matching the lifted piecewise Taylor/log algorithm. -/
abbrev mathAtanhSpec (x : Float) : Float :=
  let ax := mathAbsF64 x
  if ax < mathConstTaylorNBound then
    if mathConstTaylor2Bound < ax then
      x + x * x * x / Jvm.i32ToFloat 3
    else
      x
  else
    Float.log ((Jvm.i32ToFloat 1 + x) / (Jvm.i32ToFloat 1 - x)) / Jvm.i32ToFloat 2

/-- Pure `MathKt.log(double, double)` specification. -/
abbrev mathLogF64Spec (x base : Float) : Float :=
  if base < 0.0 ∨ (base == 0.0) = true ∨ (¬(base < 1.0) ∧ (base == 1.0) = true) then
    mathDoubleNaN
  else
    Float.log x / Float.log base

/-- Pure `MathKt.log(float, float)` specification. -/
abbrev mathLogF32Spec (x base : Float32) : Float32 :=
  if base < Float32.ofBits 0 ∨ (base == Float32.ofBits 0) = true ∨
      (¬(base < Float32.ofBits 1065353216) ∧ (base == Float32.ofBits 1065353216) = true) then
    mathFloatNaN
  else
    (Float.log x.toFloat / Float.log base.toFloat).toFloat32

/-- Pure `MathKt.truncate(double)` specification. -/
abbrev mathTruncateF64Spec (x : Float) : Float :=
  if x.isNaN || x.isInf then x
  else if (0.0 : Float) < x then x.floor
  else Float.ceil x

/-- Pure `MathKt.truncate(float)` specification. -/
abbrev mathTruncateF32Spec (x : Float32) : Float32 :=
  if x.isNaN || x.isInf then x
  else if Float32.ofBits 0 < x then x.toFloat.floor.toFloat32
  else (Float.ceil x.toFloat).toFloat32

/-- Pure `MathKt.roundToInt(double)` specification for non-NaN inputs. -/
abbrev mathRoundToIntF64Spec (x : Float) : UInt32 :=
  if mathDoubleIntMax < x then 2147483647
  else if x < mathDoubleIntMin then 2147483648
  else (mathRoundF64 x).toUInt32

/-- Initial JVM state builder for `kotlin.math` verification. -/
abbrev mathInitState (slots : List (Nat × JvmVal Unit))
    (jvmHeap : JvmHeap Unit := {}) : JvmState Unit Unit :=
  initJvmState slots (.i32 0) () jvmHeap

/-- Self-contained, lightweight JVM hooks for `kotlin.math.MathKt` and `MathKt__MathJVMKt`. -/
def mathHooks : JvmHooks Unit Unit where
  resolveStatic _st cls field desc :=
    match cls, field, desc with
    | "kotlin/math/Constants", "LN2", "D" => some (.f64 mathConstLN2)
    | "kotlin/math/Constants", "taylor_2_bound", "D" => some (.f64 mathConstTaylor2Bound)
    | "kotlin/math/Constants", "taylor_n_bound", "D" => some (.f64 mathConstTaylorNBound)
    | "kotlin/math/Constants", "upper_taylor_2_bound", "D" => some (.f64 mathConstUpperTaylor2Bound)
    | "kotlin/math/Constants", "upper_taylor_n_bound", "D" => some (.f64 mathConstUpperTaylorNBound)
    | _, _, _ => none
  stepNewClass st cls :=
    match cls with
    | "java/lang/IllegalArgumentException" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("detailMessage", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | _ => .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  stepInvokeSpecial st cls method desc :=
    match method, cls, desc, st.stack with
    | "<init>", "kotlin/math/MathKt__MathJVMKt", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "<init>", "kotlin/math/MathKt__MathHKt", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "<init>", "java/lang/IllegalArgumentException", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "detailMessage" (.str msg)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match method, desc, cls, st.stack with
    | "sin", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.sin x) :: rest })
    | "cos", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.cos x) :: rest })
    | "tan", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.tan x) :: rest })
    | "asin", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.asin x) :: rest })
    | "acos", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.acos x) :: rest })
    | "atan", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.atan x) :: rest })
    | "atan2", "(DD)D", "java/lang/Math", .f64 x :: .f64 y :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.atan2 y x) :: rest })
    | "sinh", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.sinh x) :: rest })
    | "cosh", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.cosh x) :: rest })
    | "tanh", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.tanh x) :: rest })
    | "asinh", "(D)D", "kotlin/math/MathKt", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.asinh x) :: rest })
    | "acosh", "(D)D", "kotlin/math/MathKt", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.acosh x) :: rest })
    | "atanh", "(D)D", "kotlin/math/MathKt", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.atanh x) :: rest })
    | "hypot", "(DD)D", "java/lang/Math", .f64 y :: .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (mathHypotF64 x y) :: rest })
    | "cbrt", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.cbrt x) :: rest })
    | "exp", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.exp x) :: rest })
    | "expm1", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (mathExpm1F64 x) :: rest })
    | "log", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.log x) :: rest })
    | "log10", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.log10 x) :: rest })
    | "log1p", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (mathLog1pF64 x) :: rest })
    | "ceil", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.ceil x) :: rest })
    | "rint", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (mathRintF64 x) :: rest })
    | "pow", "(DD)D", "java/lang/Math", .f64 y :: .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.pow x y) :: rest })
    | "IEEEremainder", "(DD)D", "java/lang/Math", .f64 y :: .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (mathIeeeRemF64 x y) :: rest })
    | "abs", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (mathAbsF64 x) :: rest })
    | "signum", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (mathSignumF64 x) :: rest })
    | "min", "(DD)D", "java/lang/Math", .f64 b :: .f64 a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (mathMinF64 a b) :: rest })
    | "max", "(DD)D", "java/lang/Math", .f64 b :: .f64 a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (mathMaxF64 a b) :: rest })
    | "min", "(JJ)J", "java/lang/Math", .i64 b :: .i64 a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (mathMinI64 a b) :: rest })
    | "max", "(JJ)J", "java/lang/Math", .i64 b :: .i64 a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (mathMaxI64 a b) :: rest })
    | "copySign", "(DD)D", "java/lang/Math", .f64 s :: .f64 m :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (mathCopySignF64 m s) :: rest })
    | "copySign", "(FF)F", "java/lang/Math", .f32 s :: .f32 m :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 (mathCopySignF32 m s) :: rest })
    | "ulp", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (mathUlpF64 x) :: rest })
    | "ulp", "(F)F", "java/lang/Math", .f32 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 (mathUlpF32 x) :: rest })
    | "nextUp", "(D)D", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (mathNextUpF64 x) :: rest })
    | "nextUp", "(F)F", "java/lang/Math", .f32 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 (mathNextUpF32 x) :: rest })
    | "nextAfter", "(DD)D", "java/lang/Math", .f64 dir :: .f64 s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (mathNextAfterF64 s dir) :: rest })
    | "nextAfter", "(FD)F", "java/lang/Math", .f64 dir :: .f32 s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 (mathNextAfterF32 s dir) :: rest })
    | "round", "(D)J", "java/lang/Math", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (mathRoundF64 x) :: rest })
    | "round", "(F)I", "java/lang/Math", .f32 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (lrsmMathRoundF32 x) :: rest })
    | "roundToLong", "(D)J", "kotlin/math/MathKt", .f64 x :: rest =>
      if x.isNaN then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := .i64 (mathRoundF64 x) :: rest })
    | "isInfinite", "(D)Z", "java/lang/Double", .f64 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if x.isInf then 1 else 0) :: rest })
    | "isInfinite", "(F)Z", "java/lang/Float", .f32 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if x.isInf then 1 else 0) :: rest })
    | "signum", "(I)I", "java/lang/Integer", .i32 n :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (mathIntSignum n) :: rest })
    | "signum", "(J)I", "java/lang/Long", .i64 n :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (mathLongSignum n) :: rest })
    | _, _, _, _ => .inr none

local instance : HasDefaultIsZero mathHooks := ⟨rfl⟩

/-! ### 1.1 `MathKt` / `MathKt__MathJVMKt` constructors & metadata annotations (12 progs) -/

theorem mathKt_ctors_and_annotations_equiv :
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt_init_prog (mathInitState [(0, .heapRef 0)]) =
      some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_init_prog (mathInitState [(0, .heapRef 0)]) =
      some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 4 MathKt__MathJVMKt_getAbsoluteValue_annotations_prog
      (mathInitState []) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 4 MathKt__MathJVMKt_getSign_annotations_prog
      (mathInitState []) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 4 MathKt__MathJVMKt_getUlp_annotations_prog
      (mathInitState []) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 4 MathKt__MathJVMKt_getAbsoluteValue_annotations_1_prog
      (mathInitState []) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 4 MathKt__MathJVMKt_getSign_annotations_1_prog
      (mathInitState []) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 4 MathKt__MathJVMKt_getUlp_annotations_1_prog
      (mathInitState []) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 4 MathKt__MathJVMKt_getAbsoluteValue_annotations_2_prog
      (mathInitState []) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 4 MathKt__MathJVMKt_getSign_annotations_2_prog
      (mathInitState []) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 4 MathKt__MathJVMKt_getAbsoluteValue_annotations_3_prog
      (mathInitState []) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 4 MathKt__MathJVMKt_getSign_annotations_3_prog
      (mathInitState []) = some (.unit, endSt)) := by
  jvm_prove

/-! ### 1.2 Trigonometric wrappers (Double & Float, 14 progs) -/

theorem mathKt_trig_double_equiv (x y : Float) :
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_sin_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (Float.sin x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_cos_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (Float.cos x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_tan_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (Float.tan x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_asin_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (Float.asin x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_acos_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (Float.acos x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_atan_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (Float.atan x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_atan2_prog
      (mathInitState [(0, .f64 y), (2, .f64 x)]) = some (.f64 (Float.atan2 y x), endSt)) := by
  jvm_prove

theorem mathKt_trig_float_equiv (x y : Float32) :
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_sin_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (Float.sin x.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_cos_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (Float.cos x.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_tan_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (Float.tan x.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_asin_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (Float.asin x.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_acos_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (Float.acos x.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_atan_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (Float.atan x.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 10 MathKt__MathJVMKt_atan2_1_prog
      (mathInitState [(0, .f32 y), (1, .f32 x)]) =
      some (.f32 (Float.atan2 y.toFloat x.toFloat).toFloat32, endSt)) := by
  jvm_prove

/-! ### 1.3 Hyperbolic & inverse hyperbolic functions (12 progs) -/

theorem mathKt_hyperbolic_basic_equiv (d : Float) (f : Float32) :
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_sinh_prog
      (mathInitState [(0, .f64 d)]) = some (.f64 (Float.sinh d), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_cosh_prog
      (mathInitState [(0, .f64 d)]) = some (.f64 (Float.cosh d), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_tanh_prog
      (mathInitState [(0, .f64 d)]) = some (.f64 (Float.tanh d), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_sinh_1_prog
      (mathInitState [(0, .f32 f)]) = some (.f32 (Float.sinh f.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_cosh_1_prog
      (mathInitState [(0, .f32 f)]) = some (.f32 (Float.cosh f.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_tanh_1_prog
      (mathInitState [(0, .f32 f)]) = some (.f32 (Float.tanh f.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_asinh_1_prog
      (mathInitState [(0, .f32 f)]) = some (.f32 (Float.asinh f.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_acosh_1_prog
      (mathInitState [(0, .f32 f)]) = some (.f32 (Float.acosh f.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_atanh_1_prog
      (mathInitState [(0, .f32 f)]) = some (.f32 (Float.atanh f.toFloat).toFloat32, endSt)) := by
  jvm_prove

theorem mathKt_asinh_equiv (x : Float) :
    ∃ endSt,
      Jvm.runJvmRes mathHooks 40 MathKt__MathJVMKt_asinh_prog
        (mathInitState [(0, .f64 x)]) =
        some (.f64 (mathAsinhSpec x), endSt) := by
  refine Jvm.runJvmRes_exists_of_fast mathHooks 40 MathKt__MathJVMKt_asinh_prog _ _ rfl ?_
  dsimp only [mathAsinhSpec]
  let locs := (mathInitState [(0, .f64 x)]).locals
  have h0_4 : ∀ f,
      Jvm.runJvmResFast mathHooks (f + 4) MathKt__MathJVMKt_asinh_prog 0 MathKt__MathJVMKt_asinh_prog
        (mathInitState [(0, .f64 x)]) =
      Jvm.runJvmResFast mathHooks f MathKt__MathJVMKt_asinh_prog 4
        (MathKt__MathJVMKt_asinh_prog.drop 4)
        ⟨4, [.i32 (if mathConstTaylorNBound < x then 1
                   else if (x == mathConstTaylorNBound) = true then 0 else 4294967295)],
         locs, {}, ()⟩ := by intro f; jvm_rfl
  rw [h0_4 36]
  have step_ge_tn : ∀ (v : UInt32), (v = 1 ∨ v = 0) →
      (Jvm.runJvmResFast mathHooks 36 MathKt__MathJVMKt_asinh_prog 4
        (MathKt__MathJVMKt_asinh_prog.drop 4) ⟨4, [.i32 v], locs, {}, ()⟩).map Prod.fst =
      some (.f64 (if mathConstUpperTaylorNBound < x then
        if mathConstUpperTaylor2Bound < x then Float.log x + mathConstLN2
        else Float.log (x * Jvm.i32ToFloat 2 + Jvm.i32ToFloat 1 / (x * Jvm.i32ToFloat 2))
      else Float.log (x + Float.sqrt (x * x + Jvm.i32ToFloat 1)))) := by
    intro v hv
    have h4_8 : ∀ f,
        Jvm.runJvmResFast mathHooks (f + 4) MathKt__MathJVMKt_asinh_prog 4
          (MathKt__MathJVMKt_asinh_prog.drop 4) ⟨4, [.i32 v], locs, {}, ()⟩ =
        Jvm.runJvmResFast mathHooks f MathKt__MathJVMKt_asinh_prog 8
          (MathKt__MathJVMKt_asinh_prog.drop 8)
          ⟨8, [.i32 (if mathConstUpperTaylorNBound < x then 1
                     else if (x == mathConstUpperTaylorNBound) = true then 0 else 4294967295)],
           locs, {}, ()⟩ := by
      intro f; rcases hv with rfl | rfl <;> jvm_rfl
    rw [h4_8 32]
    by_cases h2 : mathConstUpperTaylorNBound < x
    · simp only [h2, ↓reduceIte]
      have h8_12 : ∀ f,
          Jvm.runJvmResFast mathHooks (f + 4) MathKt__MathJVMKt_asinh_prog 8
            (MathKt__MathJVMKt_asinh_prog.drop 8) ⟨8, [.i32 1], locs, {}, ()⟩ =
          Jvm.runJvmResFast mathHooks f MathKt__MathJVMKt_asinh_prog 12
            (MathKt__MathJVMKt_asinh_prog.drop 12)
            ⟨12, [.i32 (if mathConstUpperTaylor2Bound < x then 1
                        else if (x == mathConstUpperTaylor2Bound) = true then 0 else 4294967295)],
             locs, {}, ()⟩ := by intro f; jvm_rfl
      rw [h8_12 28]
      by_cases h3 : mathConstUpperTaylor2Bound < x
      · simp only [h3, ↓reduceIte]; jvm_rfl
      · by_cases h3e : (x == mathConstUpperTaylor2Bound) = true
        · simp only [h3, h3e, ↓reduceIte]; jvm_rfl
        · simp only [h3, h3e, Bool.false_eq_true, ↓reduceIte]; jvm_rfl
    · by_cases h2e : (x == mathConstUpperTaylorNBound) = true
      · simp only [h2, h2e, ↓reduceIte]; jvm_rfl
      · simp only [h2, h2e, Bool.false_eq_true, ↓reduceIte]; jvm_rfl
  by_cases h1 : mathConstTaylorNBound < x
  · simp only [h1, true_or, ↓reduceIte]
    exact step_ge_tn 1 (Or.inl rfl)
  · by_cases h1e : (x == mathConstTaylorNBound) = true
    · simp only [h1, h1e, or_true, ↓reduceIte]
      exact step_ge_tn 0 (Or.inr rfl)
    · simp only [h1, h1e, Bool.false_eq_true, or_self, ↓reduceIte]
      have h4_47 : ∀ f,
          Jvm.runJvmResFast mathHooks (f + 5) MathKt__MathJVMKt_asinh_prog 4
            (MathKt__MathJVMKt_asinh_prog.drop 4) ⟨4, [.i32 4294967295], locs, {}, ()⟩ =
          Jvm.runJvmResFast mathHooks f MathKt__MathJVMKt_asinh_prog 47
            (MathKt__MathJVMKt_asinh_prog.drop 47)
            ⟨47, [.i32 (if x < -mathConstTaylorNBound then 4294967295
                        else if (x == -mathConstTaylorNBound) = true then 0 else 1)],
             locs, {}, ()⟩ := by intro f; jvm_rfl
      rw [h4_47 31]
      by_cases h4 : x < -mathConstTaylorNBound
      · simp only [h4, true_or, ↓reduceIte]; jvm_rfl
      · by_cases h4e : (x == -mathConstTaylorNBound) = true
        · simp only [h4, h4e, or_true, ↓reduceIte]; jvm_rfl
        · simp only [h4, h4e, Bool.false_eq_true, or_self, ↓reduceIte]
          have h47_59 : ∀ f,
              Jvm.runJvmResFast mathHooks (f + 7) MathKt__MathJVMKt_asinh_prog 47
                (MathKt__MathJVMKt_asinh_prog.drop 47) ⟨47, [.i32 1], locs, {}, ()⟩ =
              Jvm.runJvmResFast mathHooks f MathKt__MathJVMKt_asinh_prog 59
                (MathKt__MathJVMKt_asinh_prog.drop 59)
                ⟨59, [.i32 (if mathConstTaylor2Bound < mathAbsF64 x then 1
                            else if (mathAbsF64 x == mathConstTaylor2Bound) = true then 0
                            else 4294967295)],
                 setLocal locs 2 (.f64 x), {}, ()⟩ := by intro f; jvm_rfl
          rw [h47_59 24]
          by_cases h5 : mathConstTaylor2Bound < mathAbsF64 x
          · simp only [h5, true_or, ↓reduceIte]; jvm_rfl
          · by_cases h5e : (mathAbsF64 x == mathConstTaylor2Bound) = true
            · simp only [h5, h5e, or_true, ↓reduceIte]; jvm_rfl
            · simp only [h5, h5e, Bool.false_eq_true, or_self, ↓reduceIte]; jvm_rfl

theorem mathKt_acosh_equiv (x : Float) :
    ∃ endSt,
      Jvm.runJvmRes mathHooks 50 MathKt__MathJVMKt_acosh_prog
        (mathInitState [(0, .f64 x)]) =
        some (.f64 (mathAcoshSpec x), endSt) := by
  refine Jvm.runJvmRes_exists_of_fast mathHooks 50 MathKt__MathJVMKt_acosh_prog _ _ rfl ?_
  dsimp only [mathAcoshSpec]
  let locs := (mathInitState [(0, .f64 x)]).locals
  have h0_4 : ∀ f,
      Jvm.runJvmResFast mathHooks (f + 4) MathKt__MathJVMKt_acosh_prog 0 MathKt__MathJVMKt_acosh_prog
        (mathInitState [(0, .f64 x)]) =
      Jvm.runJvmResFast mathHooks f MathKt__MathJVMKt_acosh_prog 4
        (MathKt__MathJVMKt_acosh_prog.drop 4)
        ⟨4, [.i32 (if x < 1.0 then 4294967295 else if (x == 1.0) = true then 0 else 1)],
         locs, {}, ()⟩ := by intro f; jvm_rfl
  rw [h0_4 46]
  by_cases h1 : x < 1.0
  · simp only [h1, ↓reduceIte]; jvm_rfl
  · have h4_10 : ∀ f (v : UInt32), (v = 0 ∨ v = 1) →
        Jvm.runJvmResFast mathHooks (f + 4) MathKt__MathJVMKt_acosh_prog 4
          (MathKt__MathJVMKt_acosh_prog.drop 4) ⟨4, [.i32 v], locs, {}, ()⟩ =
        Jvm.runJvmResFast mathHooks f MathKt__MathJVMKt_acosh_prog 10
          (MathKt__MathJVMKt_acosh_prog.drop 10)
          ⟨10, [.i32 (if mathConstUpperTaylor2Bound < x then 1
                      else if (x == mathConstUpperTaylor2Bound) = true then 0 else 4294967295)],
           locs, {}, ()⟩ := by
      intro f v hv; rcases hv with rfl | rfl <;> jvm_rfl
    have h10_rest :
        (Jvm.runJvmResFast mathHooks 42 MathKt__MathJVMKt_acosh_prog 10
          (MathKt__MathJVMKt_acosh_prog.drop 10)
          ⟨10, [.i32 (if mathConstUpperTaylor2Bound < x then 1
                      else if (x == mathConstUpperTaylor2Bound) = true then 0 else 4294967295)],
           locs, {}, ()⟩).map Prod.fst =
        some (.f64 (if mathConstUpperTaylor2Bound < x then Float.log x + mathConstLN2
          else
            let xm1 := x - Jvm.i32ToFloat 1
            if mathConstTaylorNBound < xm1 ∨ (xm1 == mathConstTaylorNBound) = true then
              Float.log (x + Float.sqrt (x * x - Jvm.i32ToFloat 1))
            else
              let y := Float.sqrt xm1
              let r :=
                if mathConstTaylor2Bound < y ∨ (y == mathConstTaylor2Bound) = true then
                  y - y * y * y / Jvm.i32ToFloat 12
                else y
              Float.sqrt mathDoubleTwoBits * r)) := by
      by_cases h2 : mathConstUpperTaylor2Bound < x
      · simp only [h2, ↓reduceIte]; jvm_rfl
      · have h10_22 : ∀ f (v : UInt32), (v = 0 ∨ v = 4294967295) →
            Jvm.runJvmResFast mathHooks (f + 7) MathKt__MathJVMKt_acosh_prog 10
              (MathKt__MathJVMKt_acosh_prog.drop 10) ⟨10, [.i32 v], locs, {}, ()⟩ =
            Jvm.runJvmResFast mathHooks f MathKt__MathJVMKt_acosh_prog 22
              (MathKt__MathJVMKt_acosh_prog.drop 22)
              ⟨22, [.i32 (if mathConstTaylorNBound < x - Jvm.i32ToFloat 1 then 1
                          else if (x - Jvm.i32ToFloat 1 == mathConstTaylorNBound) = true then 0
                          else 4294967295)],
               locs, {}, ()⟩ := by
          intro f v hv; rcases hv with rfl | rfl <;> jvm_rfl
        have h22_rest :
            (Jvm.runJvmResFast mathHooks 35 MathKt__MathJVMKt_acosh_prog 22
              (MathKt__MathJVMKt_acosh_prog.drop 22)
              ⟨22, [.i32 (if mathConstTaylorNBound < x - Jvm.i32ToFloat 1 then 1
                          else if (x - Jvm.i32ToFloat 1 == mathConstTaylorNBound) = true then 0
                          else 4294967295)],
               locs, {}, ()⟩).map Prod.fst =
            some (.f64 (let xm1 := x - Jvm.i32ToFloat 1
              if mathConstTaylorNBound < xm1 ∨ (xm1 == mathConstTaylorNBound) = true then
                Float.log (x + Float.sqrt (x * x - Jvm.i32ToFloat 1))
              else
                let y := Float.sqrt xm1
                let r :=
                  if mathConstTaylor2Bound < y ∨ (y == mathConstTaylor2Bound) = true then
                    y - y * y * y / Jvm.i32ToFloat 12
                  else y
                Float.sqrt mathDoubleTwoBits * r)) := by
          dsimp only
          by_cases h3 : mathConstTaylorNBound < x - Jvm.i32ToFloat 1
          · simp only [h3, true_or, ↓reduceIte]; jvm_rfl
          · by_cases h3e : (x - Jvm.i32ToFloat 1 == mathConstTaylorNBound) = true
            · simp only [h3, h3e, or_true, ↓reduceIte]; jvm_rfl
            · simp only [h3, h3e, Bool.false_eq_true, or_self, ↓reduceIte]
              have h22_45 : ∀ f,
                  Jvm.runJvmResFast mathHooks (f + 12) MathKt__MathJVMKt_acosh_prog 22
                    (MathKt__MathJVMKt_acosh_prog.drop 22) ⟨22, [.i32 4294967295], locs, {}, ()⟩ =
                  Jvm.runJvmResFast mathHooks f MathKt__MathJVMKt_acosh_prog 45
                    (MathKt__MathJVMKt_acosh_prog.drop 45)
                    ⟨45, [.i32 (if mathConstTaylor2Bound < Float.sqrt (x - Jvm.i32ToFloat 1) then 1
                                else if (Float.sqrt (x - Jvm.i32ToFloat 1) == mathConstTaylor2Bound) = true then 0
                                else 4294967295)],
                     setLocal (setLocal locs 2 (.f64 (Float.sqrt (x - Jvm.i32ToFloat 1)))) 4
                       (.f64 (Float.sqrt (x - Jvm.i32ToFloat 1))),
                     {}, ()⟩ := by intro f; jvm_rfl
              rw [h22_45 23]
              by_cases h4 : mathConstTaylor2Bound < Float.sqrt (x - Jvm.i32ToFloat 1)
              · simp only [h4, true_or, ↓reduceIte]; jvm_rfl
              · by_cases h4e : (Float.sqrt (x - Jvm.i32ToFloat 1) == mathConstTaylor2Bound) = true
                · simp only [h4, h4e, or_true, ↓reduceIte]; jvm_rfl
                · simp only [h4, h4e, Bool.false_eq_true, or_self, ↓reduceIte]; jvm_rfl
        by_cases h2e : (x == mathConstUpperTaylor2Bound) = true
        · simp only [h2, h2e, ↓reduceIte]; rw [h10_22 35 0 (Or.inl rfl)]; exact h22_rest
        · simp only [h2, h2e, Bool.false_eq_true, ↓reduceIte]; rw [h10_22 35 4294967295 (Or.inr rfl)]; exact h22_rest
    by_cases h1e : (x == 1.0) = true
    · simp only [h1, h1e, ↓reduceIte]; rw [h4_10 42 0 (Or.inl rfl)]; exact h10_rest
    · simp only [h1, h1e, Bool.false_eq_true, ↓reduceIte]; rw [h4_10 42 1 (Or.inr rfl)]; exact h10_rest

theorem mathKt_atanh_equiv (x : Float) :
    ∃ endSt,
      Jvm.runJvmRes mathHooks 35 MathKt__MathJVMKt_atanh_prog
        (mathInitState [(0, .f64 x)]) =
        some (.f64 (mathAtanhSpec x), endSt) := by
  refine Jvm.runJvmRes_exists_of_fast mathHooks 35 MathKt__MathJVMKt_atanh_prog _ _ rfl ?_
  dsimp only [mathAtanhSpec]
  let locs := (mathInitState [(0, .f64 x)]).locals
  have h0_4 : ∀ f,
      Jvm.runJvmResFast mathHooks (f + 4) MathKt__MathJVMKt_atanh_prog 0 MathKt__MathJVMKt_atanh_prog
        (mathInitState [(0, .f64 x)]) =
      Jvm.runJvmResFast mathHooks f MathKt__MathJVMKt_atanh_prog 4
        (MathKt__MathJVMKt_atanh_prog.drop 4)
        ⟨4, [.i32 (if mathAbsF64 x < mathConstTaylorNBound then 4294967295
                   else if (mathAbsF64 x == mathConstTaylorNBound) = true then 0 else 1)],
         locs, {}, ()⟩ := by intro f; jvm_rfl
  rw [h0_4 31]
  by_cases h1 : mathAbsF64 x < mathConstTaylorNBound
  · simp only [h1, ↓reduceIte]
    have h4_11 : ∀ f,
        Jvm.runJvmResFast mathHooks (f + 7) MathKt__MathJVMKt_atanh_prog 4
          (MathKt__MathJVMKt_atanh_prog.drop 4) ⟨4, [.i32 4294967295], locs, {}, ()⟩ =
        Jvm.runJvmResFast mathHooks f MathKt__MathJVMKt_atanh_prog 11
          (MathKt__MathJVMKt_atanh_prog.drop 11)
          ⟨11, [.i32 (if mathConstTaylor2Bound < mathAbsF64 x then 1
                      else if (mathAbsF64 x == mathConstTaylor2Bound) = true then 0
                      else 4294967295)],
           setLocal locs 2 (.f64 x), {}, ()⟩ := by intro f; jvm_rfl
    rw [h4_11 24]
    by_cases h2 : mathConstTaylor2Bound < mathAbsF64 x
    · simp only [h2, ↓reduceIte]; jvm_rfl
    · by_cases h2e : (mathAbsF64 x == mathConstTaylor2Bound) = true
      · simp only [h2, h2e, ↓reduceIte]; jvm_rfl
      · simp only [h2, h2e, Bool.false_eq_true, ↓reduceIte]; jvm_rfl
  · by_cases h1e : (mathAbsF64 x == mathConstTaylorNBound) = true
    · simp only [h1, h1e, ↓reduceIte]; jvm_rfl
    · simp only [h1, h1e, Bool.false_eq_true, ↓reduceIte]; jvm_rfl

/-! ### 1.4 Exponential, root, and logarithmic functions (20 progs) -/

theorem mathKt_exp_log_double_equiv (x y : Float) :
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_hypot_prog
      (mathInitState [(0, .f64 x), (2, .f64 y)]) = some (.f64 (mathHypotF64 x y), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_sqrt_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (Float.sqrt x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_cbrt_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (Float.cbrt x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_exp_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (Float.exp x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_expm1_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (mathExpm1F64 x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_ln_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (Float.log x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_log10_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (Float.log10 x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_log2_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (Float.log x / mathConstLN2), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_ln1p_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (mathLog1pF64 x), endSt)) := by
  jvm_prove

theorem mathKt_exp_log_float_equiv (x y : Float32) :
    (∃ endSt, Jvm.runJvmRes mathHooks 10 MathKt__MathJVMKt_hypot_1_prog
      (mathInitState [(0, .f32 x), (1, .f32 y)]) =
      some (.f32 (mathHypotF64 x.toFloat y.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_sqrt_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (Float.sqrt x.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_cbrt_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (Float.cbrt x.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_exp_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (Float.exp x.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_expm1_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (mathExpm1F64 x.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_ln_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (Float.log x.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_log10_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (Float.log10 x.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 10 MathKt__MathJVMKt_log2_1_prog
      (mathInitState [(0, .f32 x)]) =
      some (.f32 (Float.log x.toFloat / mathConstLN2).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_ln1p_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (mathLog1pF64 x.toFloat).toFloat32, endSt)) := by
  jvm_prove

theorem mathKt_log_double_equiv (x base : Float) :
    ∃ endSt,
      Jvm.runJvmRes mathHooks 25 MathKt__MathJVMKt_log_prog
        (mathInitState [(0, .f64 x), (2, .f64 base)]) =
        some (.f64 (mathLogF64Spec x base), endSt) := by
  refine Jvm.runJvmRes_exists_of_fast mathHooks 25 MathKt__MathJVMKt_log_prog _ _ rfl ?_
  dsimp only [mathLogF64Spec]
  jvm_step_to 3
  by_cases h1 : base < 0.0
  · simp only [h1, true_or, ↓reduceIte]; jvm_rfl
  · by_cases h1e : (base == 0.0) = true
    · simp only [h1, h1e, true_or, or_true, ↓reduceIte]; jvm_rfl
    · simp only [h1, h1e, false_or, ↓reduceIte]
      jvm_step_to 7
      by_cases h2 : base < 1.0
      · simp only [h2, not_true_eq_false, false_and, ↓reduceIte]; jvm_rfl
      · by_cases h2e : (base == 1.0) = true
        · simp only [h2, h2e, not_false_eq_true, and_self, ↓reduceIte]; jvm_rfl
        · simp only [h2, h2e, not_false_eq_true, ↓reduceIte]; jvm_rfl

theorem mathKt_log_float_equiv (x base : Float32) :
    ∃ endSt,
      Jvm.runJvmRes mathHooks 30 MathKt__MathJVMKt_log_1_prog
        (mathInitState [(0, .f32 x), (1, .f32 base)]) =
        some (.f32 (mathLogF32Spec x base), endSt) := by
  refine Jvm.runJvmRes_exists_of_fast mathHooks 30 MathKt__MathJVMKt_log_1_prog _ _ rfl ?_
  dsimp only [mathLogF32Spec]
  jvm_step_to 3
  by_cases h1 : base < Float32.ofBits 0
  · simp only [h1, true_or, ↓reduceIte]; jvm_rfl
  · by_cases h1e : (base == Float32.ofBits 0) = true
    · simp only [h1, h1e, true_or, or_true, ↓reduceIte]; jvm_rfl
    · simp only [h1, h1e, false_or, ↓reduceIte]
      jvm_step_to 7
      by_cases h2 : base < Float32.ofBits 1065353216
      · simp only [h2, not_true_eq_false, false_and, ↓reduceIte]; jvm_rfl
      · by_cases h2e : (base == Float32.ofBits 1065353216) = true
        · simp only [h2, h2e, not_false_eq_true, and_self, ↓reduceIte]; jvm_rfl
        · simp only [h2, h2e, not_false_eq_true, ↓reduceIte]; jvm_rfl

/-! ### 1.5 Powers & IEEE remainder (6 progs) -/

theorem mathKt_pow_rem_equiv (dx dy : Float) (fx fy : Float32) (n : UInt32) :
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_pow_prog
      (mathInitState [(0, .f64 dx), (2, .f64 dy)]) = some (.f64 (Float.pow dx dy), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_pow_1_prog
      (mathInitState [(0, .f64 dx), (2, .i32 n)]) =
      some (.f64 (Float.pow dx (Jvm.i32ToFloat n)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 10 MathKt__MathJVMKt_pow_2_prog
      (mathInitState [(0, .f32 fx), (1, .f32 fy)]) =
      some (.f32 (Float.pow fx.toFloat fy.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 10 MathKt__MathJVMKt_pow_3_prog
      (mathInitState [(0, .f32 fx), (1, .i32 n)]) =
      some (.f32 (Float.pow fx.toFloat (Jvm.i32ToFloat n)).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_IEEErem_prog
      (mathInitState [(0, .f64 dx), (2, .f64 dy)]) = some (.f64 (mathIeeeRemF64 dx dy), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 10 MathKt__MathJVMKt_IEEErem_1_prog
      (mathInitState [(0, .f32 fx), (1, .f32 fy)]) =
      some (.f32 (mathIeeeRemF64 fx.toFloat fy.toFloat).toFloat32, endSt)) := by
  jvm_prove

/-! ### 1.6 Rounding, truncation, and `roundToInt` / `roundToLong` (12 progs) -/

theorem mathKt_rounding_basic_equiv (d : Float) (f : Float32) (hf : f.toFloat.isNaN = false) :
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_ceil_prog
      (mathInitState [(0, .f64 d)]) = some (.f64 (Float.ceil d), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_floor_prog
      (mathInitState [(0, .f64 d)]) = some (.f64 d.floor, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_round_prog
      (mathInitState [(0, .f64 d)]) = some (.f64 (mathRintF64 d), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_ceil_1_prog
      (mathInitState [(0, .f32 f)]) = some (.f32 (Float.ceil f.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_floor_1_prog
      (mathInitState [(0, .f32 f)]) = some (.f32 f.toFloat.floor.toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_round_1_prog
      (mathInitState [(0, .f32 f)]) = some (.f32 (mathRintF64 f.toFloat).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_roundToLong_1_prog
      (mathInitState [(0, .f32 f)]) = some (.i64 (mathRoundF64 f.toFloat), endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · refine Jvm.runJvmRes_exists_of_fast mathHooks 8 MathKt__MathJVMKt_roundToLong_1_prog _ _ rfl ?_
    let locs := (mathInitState [(0, .f32 f)]).locals
    have h0_2 : ∀ g,
        Jvm.runJvmResFast mathHooks (g + 2) MathKt__MathJVMKt_roundToLong_1_prog 0
          MathKt__MathJVMKt_roundToLong_1_prog (mathInitState [(0, .f32 f)]) =
        Jvm.runJvmResFast mathHooks g MathKt__MathJVMKt_roundToLong_1_prog 2
          (MathKt__MathJVMKt_roundToLong_1_prog.drop 2) ⟨2, [.f64 f.toFloat], locs, {}, ()⟩ := by
      intro g; jvm_rfl
    rw [h0_2 6]
    change (Jvm.runJvmResFast mathHooks 6 MathKt__MathJVMKt_roundToLong_1_prog 2
      (.invokestatic "kotlin/math/MathKt" "roundToLong" "(D)J" ::
        MathKt__MathJVMKt_roundToLong_1_prog.drop 3) ⟨2, [.f64 f.toFloat], locs, {}, ()⟩).map
      Prod.fst = _
    let st3 : JvmState Unit Unit := ⟨3, [.i64 (mathRoundF64 f.toFloat)], locs, {}, ()⟩
    have hstep :
        Jvm.stepInstr mathHooks (.invokestatic "kotlin/math/MathKt" "roundToLong" "(D)J")
          ⟨2, [.f64 f.toFloat], locs, {}, ()⟩ = .inl (some st3) := by
      change (if f.toFloat.isNaN then Sum.inr none else Sum.inl (some st3)) = _
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
    rw [fast_step_invokestatic hstep rfl]
    jvm_rfl

theorem mathKt_truncate_double_equiv (x : Float) :
    ∃ endSt,
      Jvm.runJvmRes mathHooks 25 MathKt__MathJVMKt_truncate_prog
        (mathInitState [(0, .f64 x)]) =
        some (.f64 (mathTruncateF64Spec x), endSt) := by
  refine Jvm.runJvmRes_exists_of_fast mathHooks 25 MathKt__MathJVMKt_truncate_prog _ _ rfl ?_
  dsimp only [mathTruncateF64Spec]
  jvm_step_to 3
  cases hnan : x.isNaN
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    jvm_step_to 6
    cases hinf : x.isInf
    · simp only [Bool.false_eq_true, ↓reduceIte]
      jvm_step_to 12
      by_cases hgt : (0.0 : Float) < x
      · simp only [hgt, ↓reduceIte]; jvm_rfl
      · by_cases heq : (x == 0.0) = true <;>
        · simp only [hgt, heq, ↓reduceIte]; jvm_rfl
    · simp only [↓reduceIte]; jvm_rfl
  · simp only [Bool.true_or, ↓reduceIte]; jvm_rfl

theorem mathKt_truncate_float_equiv (x : Float32) :
    ∃ endSt,
      Jvm.runJvmRes mathHooks 30 MathKt__MathJVMKt_truncate_1_prog
        (mathInitState [(0, .f32 x)]) =
        some (.f32 (mathTruncateF32Spec x), endSt) := by
  refine Jvm.runJvmRes_exists_of_fast mathHooks 30 MathKt__MathJVMKt_truncate_1_prog _ _ rfl ?_
  dsimp only [mathTruncateF32Spec]
  jvm_step_to 3
  cases hnan : x.isNaN
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    jvm_step_to 6
    cases hinf : x.isInf
    · simp only [Bool.false_eq_true, ↓reduceIte]
      jvm_step_to 12
      by_cases hgt : Float32.ofBits 0 < x
      · simp only [hgt, ↓reduceIte]; jvm_rfl
      · by_cases heq : (x == Float32.ofBits 0) = true <;>
        · simp only [hgt, heq, ↓reduceIte]; jvm_rfl
    · simp only [↓reduceIte]; jvm_rfl
  · simp only [Bool.true_or, ↓reduceIte]; jvm_rfl

theorem mathKt_roundToInt_double_equiv (x : Float) (hnan : x.isNaN = false) :
    ∃ endSt,
      Jvm.runJvmRes mathHooks 25 MathKt__MathJVMKt_roundToInt_prog
        (mathInitState [(0, .f64 x)]) =
        some (.i32 (mathRoundToIntF64Spec x), endSt) := by
  refine Jvm.runJvmRes_exists_of_fast mathHooks 25 MathKt__MathJVMKt_roundToInt_prog _ _ rfl ?_
  dsimp only [mathRoundToIntF64Spec]
  jvm_step_to 3
  simp only [hnan, Bool.false_eq_true, ↓reduceIte]
  jvm_step_to 12
  by_cases hhi : mathDoubleIntMax < x
  · simp only [hhi, ↓reduceIte]; jvm_rfl
  · by_cases hhie : (x == mathDoubleIntMax) = true <;>
    · simp only [hhi, hhie, ↓reduceIte]
      jvm_step_to 18
      by_cases hlo : x < mathDoubleIntMin
      · simp only [hlo, ↓reduceIte]; jvm_rfl
      · by_cases hloe : (x == mathDoubleIntMin) = true <;>
        · simp only [hlo, hloe, ↓reduceIte]; jvm_rfl

theorem mathKt_roundToInt_double_nan_throws (x : Float) (hnan : x.isNaN = true) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers mathHooks [] (fun _ _ => none) 15
        MathKt__MathJVMKt_roundToInt_prog (mathInitState [(0, .f64 x)]) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "detailMessage" =
        some (.str "Cannot round NaN value.") := by
  refine Jvm.runJvmResWithHandlers_exists_of_proj mathHooks [] (fun _ _ => none) 15
    MathKt__MathJVMKt_roundToInt_prog _ (.thrown (.heapRef 0))
    (fun s => s.jvmHeap.readField? (.heapRef 0) "detailMessage")
    (some (.str "Cannot round NaN value.")) rfl ?_
  jvm_step_to 3
  simp only [hnan, ↓reduceIte]
  jvm_rfl

theorem mathKt_roundToLong_double_equiv (x : Float) (hnan : x.isNaN = false) :
    ∃ endSt,
      Jvm.runJvmRes mathHooks 15 MathKt__MathJVMKt_roundToLong_prog
        (mathInitState [(0, .f64 x)]) =
        some (.i64 (mathRoundF64 x), endSt) := by
  refine Jvm.runJvmRes_exists_of_fast mathHooks 15 MathKt__MathJVMKt_roundToLong_prog _ _ rfl ?_
  jvm_step_to 2
  simp only [hnan, Bool.false_eq_true, ↓reduceIte]
  jvm_rfl

theorem mathKt_roundToLong_double_nan_throws (x : Float) (hnan : x.isNaN = true) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers mathHooks [] (fun _ _ => none) 15
        MathKt__MathJVMKt_roundToLong_prog (mathInitState [(0, .f64 x)]) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "detailMessage" =
        some (.str "Cannot round NaN value.") := by
  refine Jvm.runJvmResWithHandlers_exists_of_proj mathHooks [] (fun _ _ => none) 15
    MathKt__MathJVMKt_roundToLong_prog _ (.thrown (.heapRef 0))
    (fun s => s.jvmHeap.readField? (.heapRef 0) "detailMessage")
    (some (.str "Cannot round NaN value.")) rfl ?_
  jvm_step_to 2
  simp only [hnan, ↓reduceIte]
  jvm_rfl

theorem mathKt_roundToInt_float_equiv (x : Float32) (hnan : x.isNaN = false) :
    ∃ endSt,
      Jvm.runJvmRes mathHooks 15 MathKt__MathJVMKt_roundToInt_1_prog
        (mathInitState [(0, .f32 x)]) =
        some (.i32 (lrsmMathRoundF32 x), endSt) := by
  refine Jvm.runJvmRes_exists_of_fast mathHooks 15 MathKt__MathJVMKt_roundToInt_1_prog _ _ rfl ?_
  jvm_step_to 2
  simp only [hnan, Bool.false_eq_true, ↓reduceIte]
  jvm_rfl

theorem mathKt_roundToInt_float_nan_throws (x : Float32) (hnan : x.isNaN = true) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers mathHooks [] (fun _ _ => none) 15
        MathKt__MathJVMKt_roundToInt_1_prog (mathInitState [(0, .f32 x)]) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "detailMessage" =
        some (.str "Cannot round NaN value.") := by
  refine Jvm.runJvmResWithHandlers_exists_of_proj mathHooks [] (fun _ _ => none) 15
    MathKt__MathJVMKt_roundToInt_1_prog _ (.thrown (.heapRef 0))
    (fun s => s.jvmHeap.readField? (.heapRef 0) "detailMessage")
    (some (.str "Cannot round NaN value.")) rfl ?_
  jvm_step_to 2
  simp only [hnan, ↓reduceIte]
  jvm_rfl

/-! ### 1.7 Abs, sign, min, max, copySign, ulp, nextUp/Down/Towards (Double & Float, 24 progs) -/

theorem mathKt_abs_sign_minmax_double_equiv (x y : Float) (s : UInt32) :
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_abs_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (mathAbsF64 x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_sign_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (mathSignumF64 x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_min_prog
      (mathInitState [(0, .f64 x), (2, .f64 y)]) = some (.f64 (mathMinF64 x y), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_max_prog
      (mathInitState [(0, .f64 x), (2, .f64 y)]) = some (.f64 (mathMaxF64 x y), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_getAbsoluteValue_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (mathAbsF64 x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_getSign_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (mathSignumF64 x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_withSign_prog
      (mathInitState [(0, .f64 x), (2, .f64 y)]) = some (.f64 (mathCopySignF64 x y), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_withSign_1_prog
      (mathInitState [(0, .f64 x), (2, .i32 s)]) =
      some (.f64 (mathCopySignF64 x (Jvm.i32ToFloat s)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_getUlp_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (mathUlpF64 x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_nextUp_prog
      (mathInitState [(0, .f64 x)]) = some (.f64 (mathNextUpF64 x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_nextDown_prog
      (mathInitState [(0, .f64 x)]) =
      some (.f64 (mathNextAfterF64 x mathDoubleNegInf), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_nextTowards_prog
      (mathInitState [(0, .f64 x), (2, .f64 y)]) =
      some (.f64 (mathNextAfterF64 x y), endSt)) := by
  jvm_prove

theorem mathKt_abs_sign_minmax_float_equiv (x y : Float32) (s : UInt32) :
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_abs_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (Jvm.mathAbsF32 x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_sign_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (mathSignumF32 x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_min_1_prog
      (mathInitState [(0, .f32 x), (1, .f32 y)]) = some (.f32 (Jvm.mathMinF32 x y), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_max_1_prog
      (mathInitState [(0, .f32 x), (1, .f32 y)]) = some (.f32 (Jvm.mathMaxF32 x y), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_getAbsoluteValue_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (Jvm.mathAbsF32 x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_getSign_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (mathSignumF32 x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_withSign_2_prog
      (mathInitState [(0, .f32 x), (1, .f32 y)]) = some (.f32 (mathCopySignF32 x y), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_withSign_3_prog
      (mathInitState [(0, .f32 x), (1, .i32 s)]) =
      some (.f32 (mathCopySignF32 x (Jvm.i32ToFloat32 s)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_getUlp_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (mathUlpF32 x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_nextUp_1_prog
      (mathInitState [(0, .f32 x)]) = some (.f32 (mathNextUpF32 x), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_nextDown_1_prog
      (mathInitState [(0, .f32 x)]) =
      some (.f32 (mathNextAfterF32 x mathDoubleNegInf), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_nextTowards_1_prog
      (mathInitState [(0, .f32 x), (1, .f32 y)]) =
      some (.f32 (mathNextAfterF32 x y.toFloat), endSt)) := by
  jvm_prove

/-! ### 1.8 Int & Long math wrappers (10 progs) -/

theorem mathKt_int_long_equiv (a b : UInt32) (la lb : UInt64) :
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_abs_2_prog
      (mathInitState [(0, .i32 a)]) = some (.i32 (mathAbsI32 a), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_min_2_prog
      (mathInitState [(0, .i32 a), (1, .i32 b)]) = some (.i32 (mathMinI32 a b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_max_2_prog
      (mathInitState [(0, .i32 a), (1, .i32 b)]) = some (.i32 (mathMaxI32 a b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_getAbsoluteValue_2_prog
      (mathInitState [(0, .i32 a)]) = some (.i32 (mathAbsI32 a), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_getSign_2_prog
      (mathInitState [(0, .i32 a)]) = some (.i32 (mathIntSignum a), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_abs_3_prog
      (mathInitState [(0, .i64 la)]) = some (.i64 (mathAbsI64 la), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_min_3_prog
      (mathInitState [(0, .i64 la), (2, .i64 lb)]) = some (.i64 (mathMinI64 la lb), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 8 MathKt__MathJVMKt_max_3_prog
      (mathInitState [(0, .i64 la), (2, .i64 lb)]) = some (.i64 (mathMaxI64 la lb), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_getAbsoluteValue_3_prog
      (mathInitState [(0, .i64 la)]) = some (.i64 (mathAbsI64 la), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes mathHooks 6 MathKt__MathJVMKt_getSign_3_prog
      (mathInitState [(0, .i64 la)]) = some (.i32 (mathLongSignum la), endSt)) := by
  jvm_prove


/-! ## Part 2: Lazy, Result, Exceptions, StateObjectImpl, and MutexKt (57 progs + 3 handlers) -/

/-- Symbolic non-null JVM object carrying arbitrary identity, `hashCode`, and `toString` text. -/
structure LrsmObj where
  id : Nat
  hash : UInt32
  str : String
  deriving Repr, Inhabited

/-- Kotlin `LazyThreadSafetyMode` enum values. -/
inductive LrsmLazyMode where
  | synchronized
  | publication
  | none
  deriving Repr, Inhabited

/-- Enum ordinal matching `kotlin.LazyThreadSafetyMode`. -/
def LrsmLazyMode.ordinal : LrsmLazyMode → UInt32
  | .synchronized => 0
  | .publication => 1
  | .none => 2

/-- Mutex lock/unlock audit event for verifying `MutexKt.withLock` acquire/release pairing. -/
inductive LrsmMutexEvent where
  | locked (mutexId : Nat) (owner : Option Nat)
  | unlocked (mutexId : Nat) (owner : Option Nat)
  deriving Repr, Inhabited

/-- Compact extension domain for Lazy, Result, Exceptions, StateObjectImpl, and MutexKt. -/
inductive LrsmExt where
  | obj (id : Nat) (hash : UInt32) (str : String)
  | throwable (id : Nat) (hash : UInt32) (str : String)
  | fn0 (fnId : Nat)
  | lazyMode (ord : UInt32)
  | uninitializedValue
  | fieldUpdater (ownerCls fieldTypeCls fieldName : String)
  | coroutineSuspended
  | kotlinUnit
  | mutex (id : Nat)
  | continuation (id : Nat)
  deriving Repr, Inhabited

/-- Fast non-derived structural equality on `LrsmExt` (reflexive on every constructor). -/
def beqLrsmExt : LrsmExt → LrsmExt → Bool
  | .obj a _ _, .obj b _ _ => a == b
  | .throwable a _ _, .throwable b _ _ => a == b
  | .fn0 a, .fn0 b => a == b
  | .lazyMode a, .lazyMode b => a == b
  | .uninitializedValue, .uninitializedValue => true
  | .fieldUpdater o1 t1 f1, .fieldUpdater o2 t2 f2 => o1 == o2 && t1 == t2 && f1 == f2
  | .coroutineSuspended, .coroutineSuspended => true
  | .kotlinUnit, .kotlinUnit => true
  | .mutex a, .mutex b => a == b
  | .continuation a, .continuation b => a == b
  | _, _ => false

/-- Runtime environment modeling callbacks, atomic contention, and mutex lock/unlock traces. -/
structure LrsmEnv where
  fn0Result : Nat → JvmVal LrsmExt := fun _ => .null
  lazyCasRaceVal : Option (JvmVal LrsmExt) := none
  atomicInterference : List UInt32 := []
  atomicStable : UInt32 := 8
  mutexLockSuspends : Bool := false
  mutexEvents : List LrsmMutexEvent := []
  deriving Inhabited

/-- Lift a nullable symbolic `LrsmObj` into `JvmVal LrsmExt`. -/
def lrsmOptVal : Option LrsmObj → JvmVal LrsmExt
  | none => .null
  | some o => .ext (.obj o.id o.hash o.str)

/-- Pure `String.valueOf(Object)` specification for `Option LrsmObj`. -/
def lrsmOptStr : Option LrsmObj → String
  | none => "null"
  | some o => o.str

/-- Pure `Any?.hashCode()` specification for `Option LrsmObj`. -/
def lrsmOptHash : Option LrsmObj → UInt32
  | none => 0
  | some o => o.hash

/-- Pure `Intrinsics.areEqual` specification for `Option LrsmObj`. -/
def lrsmOptEq : Option LrsmObj → Option LrsmObj → Bool
  | none, none => true
  | some a, some b => a.id == b.id
  | _, _ => false

/-- Extract an optional owner identifier from a `JvmVal LrsmExt` for mutex event tracing. -/
def lrsmOwnerId : JvmVal LrsmExt → Option Nat
  | .ext (.obj id _ _) => some id
  | _ => none

/-- Pure `String.valueOf(Object)` conversion for modeled values. -/
def lrsmValToString? (jh : JvmHeap LrsmExt) : JvmVal LrsmExt → Option String
  | .null => some "null"
  | .str s => some s
  | .ext (.obj _ _ s) => some s
  | .ext (.throwable _ _ s) => some s
  | .ext .uninitializedValue => some "kotlin.UNINITIALIZED_VALUE"
  | .ext .kotlinUnit => some "kotlin.Unit"
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance "kotlin/Result$Failure" fields) =>
      match (fields.find? (fun (f, _) => f == "exception")).map Prod.snd with
      | some (.ext (.throwable _ _ s)) => some ("Failure(" ++ s ++ ")")
      | _ => none
    | _ => none
  | _ => none

/-- Pure `Object.hashCode()` for non-null modeled values. -/
def lrsmValHashCode? (jh : JvmHeap LrsmExt) : JvmVal LrsmExt → Option UInt32
  | .ext (.obj _ h _) => some h
  | .ext (.throwable _ h _) => some h
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance "kotlin/Result$Failure" fields) =>
      match (fields.find? (fun (f, _) => f == "exception")).map Prod.snd with
      | some (.ext (.throwable _ h _)) => some h
      | _ => none
    | _ => none
  | _ => none

/-- Check whether `v` is a heap-allocated `kotlin/Result$Failure` instance and extract `exception`. -/
def lrsmReadFailureEx? (jh : JvmHeap LrsmExt) : JvmVal LrsmExt → Option (JvmVal LrsmExt)
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance "kotlin/Result$Failure" fields) =>
      (fields.find? (fun (f, _) => f == "exception")).map Prod.snd
    | _ => none
  | _ => none

/-- Check whether `v` is a heap-allocated `kotlin/Result` instance and extract `value`. -/
def lrsmReadResultVal? (jh : JvmHeap LrsmExt) : JvmVal LrsmExt → Option (JvmVal LrsmExt)
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance "kotlin/Result" fields) =>
      (fields.find? (fun (f, _) => f == "value")).map Prod.snd
    | _ => none
  | _ => none

/-- Initial JVM state builder for Lazy/Result/State/Mutex verification. -/
abbrev lrsmInitState (slots : List (Nat × JvmVal LrsmExt))
    (jvmHeap : JvmHeap LrsmExt := {})
    (env : LrsmEnv := {}) : JvmState LrsmExt LrsmEnv :=
  initJvmState slots (.i32 0) env jvmHeap

/-- Self-contained JVM hooks for Lazy, Result, Exceptions, StateObjectImpl, and MutexKt. -/
def lrsmHooks : JvmHooks LrsmExt LrsmEnv where
  beqExt := beqLrsmExt
  beqRefExt := fun a b => some (beqLrsmExt a b)
  extDisjointFromHeap := fun _ => true
  isSubtypeOf subCls supCls :=
    match subCls, supCls with
    | "kotlin/SynchronizedLazyImpl", "kotlin/Lazy" => true
    | "kotlin/SafePublicationLazyImpl", "kotlin/Lazy" => true
    | "kotlin/UnsafeLazyImpl", "kotlin/Lazy" => true
    | "kotlin/InitializedLazyImpl", "kotlin/Lazy" => true
    | "kotlinx/coroutines/sync/MutexImpl", "kotlinx/coroutines/sync/Mutex" => true
    | "kotlin/Result$Failure", "java/io/Serializable" => true
    | "kotlin/KotlinNothingValueException", "java/lang/RuntimeException" => true
    | "kotlin/KotlinNothingValueException", "java/lang/Throwable" => true
    | "kotlin/NotImplementedError", "java/lang/Error" => true
    | "kotlin/NotImplementedError", "java/lang/Throwable" => true
    | "java/io/InvalidObjectException", "java/lang/Throwable" => true
    | "java/lang/IllegalStateException", "java/lang/Throwable" => true
    | "kotlin/NoWhenBranchMatchedException", "java/lang/Throwable" => true
    | _, _ => defaultIsSubtypeOf subCls supCls
  checkInstanceOf cls v :=
    match cls, v with
    | "kotlin/jvm/functions/Function0", .ext (.fn0 _) => true
    | "kotlinx/coroutines/sync/Mutex", .ext (.mutex _) => true
    | "java/lang/Throwable", .ext (.throwable _ _ _) => true
    | "java/lang/Object", .ext _ => true
    | _, _ => defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "kotlin/jvm/functions/Function0", .ext (.fn0 _) => some v
    | "kotlinx/coroutines/sync/Mutex", .ext (.mutex _) => some v
    | "java/lang/Throwable", .ext (.throwable _ _ _) => some v
    | "java/lang/Object", .ext _ => some v
    | _, _ => defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field desc :=
    match field, cls, desc with
    | "INSTANCE", "kotlin/UNINITIALIZED_VALUE", "Lkotlin/UNINITIALIZED_VALUE;" =>
      some (.ext .uninitializedValue)
    | "valueUpdater", "kotlin/SafePublicationLazyImpl",
        "Ljava/util/concurrent/atomic/AtomicReferenceFieldUpdater;" =>
      some (.ext (.fieldUpdater "kotlin/SafePublicationLazyImpl" "java/lang/Object" "_value"))
    | "$stable", "androidx/compose/runtime/internal/AtomicInt", "I" =>
      some (.i32 st.heap.atomicStable)
    | "$EnumSwitchMapping$0", "kotlin/LazyKt__LazyJVMKt$WhenMappings", "[I" =>
      some (.heapRef 0)
    | _, _, _ => none
  stepNewClass st cls :=
    match cls with
    | "kotlin/InitializedLazyImpl" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("value", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/SynchronizedLazyImpl" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("initializer", .null), ("lock", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/SafePublicationLazyImpl" =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance cls [("initializer", .null), ("_value", .null), ("final", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/SafePublicationLazyImpl$Companion" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/UnsafeLazyImpl" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("initializer", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/NoWhenBranchMatchedException" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/Result" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("value", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/Result$Companion" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/Result$Failure" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("exception", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "java/io/InvalidObjectException" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("detailMessage", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "java/lang/IllegalStateException" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("detailMessage", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/runtime/internal/AtomicInt" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("value", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlinx/coroutines/sync/MutexImpl" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("locked", .bool false)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlinx/coroutines/internal/Symbol" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("symbol", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlinx/coroutines/sync/MutexKt$withLock$1" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [
        ("completion", .null), ("result", .null), ("label", .i32 0),
        ("L$0", .null), ("L$1", .null), ("L$2", .null), ("I$0", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | _ => .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/LazyKt__LazyKt", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/NoWhenBranchMatchedException", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/Result$Companion", "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _ :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/SafePublicationLazyImpl$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _ :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/InitializedLazyImpl", "<init>", "(Ljava/lang/Object;)V",
        v :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "value" v
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "kotlin/SynchronizedLazyImpl", "<init>",
        "(Lkotlin/jvm/functions/Function0;Ljava/lang/Object;)V",
        lock :: fn :: .heapRef addr :: rest =>
      let h' := (st.jvmHeap.writeField addr "initializer" fn).writeField addr "lock" lock
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "kotlin/SynchronizedLazyImpl", "<init>",
        "(Lkotlin/jvm/functions/Function0;Ljava/lang/Object;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _ :: .i32 mask :: lock :: fn :: .heapRef addr :: rest =>
      let actualLock := if (mask &&& 2) != 0 then .null else lock
      let h' := (st.jvmHeap.writeField addr "initializer" fn).writeField addr "lock" actualLock
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "kotlin/SafePublicationLazyImpl", "<init>", "(Lkotlin/jvm/functions/Function0;)V",
        fn :: .heapRef addr :: rest =>
      let h' := ((st.jvmHeap.writeField addr "initializer" fn).writeField addr "_value"
        (.ext .uninitializedValue)).writeField addr "final" (.ext .uninitializedValue)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "kotlin/UnsafeLazyImpl", "<init>", "(Lkotlin/jvm/functions/Function0;)V",
        fn :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "initializer" fn
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "kotlin/Result", "<init>", "(Ljava/lang/Object;)V",
        v :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "value" v
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "java/lang/RuntimeException", "<init>", "()V", .heapRef addr :: rest =>
      let h' := (st.jvmHeap.writeField addr "detailMessage" .null).writeField addr "cause" .null
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "java/lang/RuntimeException", "<init>", "(Ljava/lang/String;)V",
        msg :: .heapRef addr :: rest =>
      let h' := (st.jvmHeap.writeField addr "detailMessage" msg).writeField addr "cause" .null
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "java/lang/RuntimeException", "<init>", "(Ljava/lang/String;Ljava/lang/Throwable;)V",
        cause :: msg :: .heapRef addr :: rest =>
      let h' := (st.jvmHeap.writeField addr "detailMessage" msg).writeField addr "cause" cause
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "java/lang/RuntimeException", "<init>", "(Ljava/lang/Throwable;)V",
        cause :: .heapRef addr :: rest =>
      let h' := (st.jvmHeap.writeField addr "detailMessage" .null).writeField addr "cause" cause
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "java/lang/Error", "<init>", "(Ljava/lang/String;)V",
        msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "detailMessage" msg
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "kotlin/NotImplementedError", "<init>", "(Ljava/lang/String;)V",
        msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "detailMessage" msg
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "java/io/InvalidObjectException", "<init>", "(Ljava/lang/String;)V",
        msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "detailMessage" msg
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
        msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "detailMessage" msg
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "kotlin/NotImplementedError", "<init>",
        "(Ljava/lang/String;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _ :: .i32 mask :: msg :: .heapRef addr :: rest =>
      let actualMsg := if (mask &&& 1) != 0 then .str "An operation is not implemented." else msg
      let h' := st.jvmHeap.writeField addr "detailMessage" actualMsg
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "androidx/compose/runtime/internal/AtomicInt", "<init>", "(I)V",
        .i32 v :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "value" (.i32 v)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "kotlinx/coroutines/sync/MutexImpl", "<init>", "(Z)V",
        .i32 b :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "locked" (.bool (b != 0))
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "kotlinx/coroutines/internal/Symbol", "<init>", "(Ljava/lang/String;)V",
        .str sym :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "symbol" (.str sym)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "kotlinx/coroutines/sync/MutexKt$withLock$1", "<init>", "(Lkotlin/coroutines/Continuation;)V",
        comp :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "completion" comp
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match method, cls, desc, st.stack with
    | "append", "java/lang/StringBuilder", "(Ljava/lang/Object;)Ljava/lang/StringBuilder;",
        arg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, lrsmValToString? st.jvmHeap arg with
      | some (.stringBuilder buf), some s =>
        let h' := st.jvmHeap.setFast addr (.stringBuilder (buf ++ s))
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "getValue", "kotlin/InitializedLazyImpl", "()Ljava/lang/Object;",
        .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "ordinal", "kotlin/LazyThreadSafetyMode", "()I", .ext (.lazyMode ord) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 ord :: rest })
    | "isInitialized", "kotlin/SafePublicationLazyImpl", "()Z", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "_value" with
      | some (.ext .uninitializedValue) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | some _ =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
      | none => .inr none
    | "getValue", "kotlin/SafePublicationLazyImpl", "()Ljava/lang/Object;",
        .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "_value" with
      | some (.ext .uninitializedValue) =>
        match st.jvmHeap.readField? (.heapRef addr) "initializer" with
        | some (.ext (.fn0 fnId)) =>
          let v := st.heap.fn0Result fnId
          let h' := (st.jvmHeap.writeField addr "_value" v).writeField addr "initializer" .null
          .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := h' })
        | _ => .inl (some { st with pc := st.pc + 1, stack := .ext .uninitializedValue :: rest })
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "compareAndSet", "java/util/concurrent/atomic/AtomicReferenceFieldUpdater",
        "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Z",
        update :: expect :: .heapRef addr :: .ext (.fieldUpdater _ _ fname) :: rest =>
      match st.heap.lazyCasRaceVal with
      | some winnerVal =>
        let h' := st.jvmHeap.writeField addr fname winnerVal
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest, jvmHeap := h' })
      | none =>
        match st.jvmHeap.readField? (.heapRef addr) fname with
        | some cur =>
          match JvmVal.refEq? (fun a b => some (beqLrsmExt a b)) cur expect (fun _ => true) with
          | some true =>
            let h' := st.jvmHeap.writeField addr fname update
            .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := h' })
          | some false =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
          | none => .inr none
        | none => .inr none
    | "hashCode", "java/lang/Object", "()I", recv :: rest =>
      match lrsmValHashCode? st.jvmHeap recv with
      | some h => .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | none => .inr none
    | "hashCode", "java/lang/Throwable", "()I", recv :: rest =>
      match lrsmValHashCode? st.jvmHeap recv with
      | some h => .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | none => .inr none
    | "toString", "kotlin/Result$Failure", "()Ljava/lang/String;", .heapRef addr :: rest =>
      match lrsmValToString? st.jvmHeap (.heapRef addr) with
      | some s => .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
      | none => .inr none
    | "unbox-impl", "kotlin/Result", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match lrsmReadResultVal? st.jvmHeap (.heapRef addr) with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "get", "androidx/compose/runtime/internal/AtomicInt", "()I", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "value" with
      | some (.i32 v) => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
      | _ => .inr none
    | "compareAndSet", "androidx/compose/runtime/internal/AtomicInt", "(II)Z",
        .i32 update :: .i32 expect :: .heapRef addr :: rest =>
      match st.heap.atomicInterference with
      | w :: more =>
        let h' := st.jvmHeap.writeField addr "value" (.i32 w)
        let env' := { st.heap with atomicInterference := more }
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest, jvmHeap := h', heap := env' })
      | [] =>
        match st.jvmHeap.readField? (.heapRef addr) "value" with
        | some (.i32 cur) =>
          if cur == expect then
            let h' := st.jvmHeap.writeField addr "value" (.i32 update)
            .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := h' })
          else
            .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
        | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match method, cls, desc, st.stack with
    | "invoke", "kotlin/jvm/functions/Function0", "()Ljava/lang/Object;",
        .ext (.fn0 fnId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.fn0Result fnId :: rest })
    | "lock", "kotlinx/coroutines/sync/Mutex",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: owner :: .ext (.mutex mid) :: rest =>
      if st.heap.mutexLockSuspends then
        .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
      else
        let env' := { st.heap with
          mutexEvents := st.heap.mutexEvents ++ [.locked mid (lrsmOwnerId owner)] }
        .inl (some { st with pc := st.pc + 1, stack := .ext .kotlinUnit :: rest, heap := env' })
    | "unlock", "kotlinx/coroutines/sync/Mutex", "(Ljava/lang/Object;)V",
        owner :: .ext (.mutex mid) :: rest =>
      let env' := { st.heap with
        mutexEvents := st.heap.mutexEvents ++ [.unlocked mid (lrsmOwnerId owner)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := env' })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match method, cls, desc, st.stack with
    | "valueOf", "java/lang/String", "(Ljava/lang/Object;)Ljava/lang/String;", v :: rest =>
      match lrsmValToString? st.jvmHeap v with
      | some s => .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
      | none => .inr none
    | "newUpdater", "java/util/concurrent/atomic/AtomicReferenceFieldUpdater",
        "(Ljava/lang/Class;Ljava/lang/Class;Ljava/lang/String;)Ljava/util/concurrent/atomic/AtomicReferenceFieldUpdater;",
        .str fname :: .classRef ftCls :: .classRef oCls :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fieldUpdater oCls ftCls fname) :: rest })
    | "isFailure-impl", "kotlin/Result", "(Ljava/lang/Object;)Z", v :: rest =>
      let b := (lrsmReadFailureEx? st.jvmHeap v).isSome
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
    | "toString-impl", "kotlin/Result", "(Ljava/lang/Object;)Ljava/lang/String;", v :: rest =>
      match lrsmReadFailureEx? st.jvmHeap v with
      | some (.ext (.throwable _ _ s)) =>
        .inl (some { st with pc := st.pc + 1, stack := .str ("Failure(" ++ s ++ ")") :: rest })
      | some _ => .inr none
      | none =>
        match lrsmValToString? st.jvmHeap v with
        | some s =>
          .inl (some { st with pc := st.pc + 1, stack := .str ("Success(" ++ s ++ ")") :: rest })
        | none => .inr none
    | "hashCode-impl", "kotlin/Result", "(Ljava/lang/Object;)I", v :: rest =>
      match v with
      | .null => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | _ =>
        match lrsmValHashCode? st.jvmHeap v with
        | some h => .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
        | none => .inr none
    | "equals-impl", "kotlin/Result", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
        other :: v :: rest =>
      match lrsmReadResultVal? st.jvmHeap other with
      | none => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | some ov =>
        let eq :=
          match lrsmReadFailureEx? st.jvmHeap v, lrsmReadFailureEx? st.jvmHeap ov with
          | some e1, some e2 => JvmVal.beqVal beqLrsmExt e1 e2
          | none, none => JvmVal.beqVal beqLrsmExt v ov
          | _, _ => false
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
    | "areEqual", "kotlin/jvm/internal/Intrinsics", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
        b :: a :: rest =>
      let eq :=
        match lrsmReadFailureEx? st.jvmHeap a, lrsmReadFailureEx? st.jvmHeap b with
        | some e1, some e2 => JvmVal.beqVal beqLrsmExt e1 e2
        | none, none => JvmVal.beqVal beqLrsmExt a b
        | _, _ => false
      .inl (some { st with pc := st.pc + 1, stack := .bool eq :: rest })
    | "constructor-impl", "androidx/compose/runtime/snapshots/ReaderKind", "(I)I",
        .i32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | "Mutex", "kotlinx/coroutines/sync/MutexKt", "(Z)Lkotlinx/coroutines/sync/Mutex;",
        .i32 locked :: rest =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance "kotlinx/coroutines/sync/MutexImpl" [("locked", .bool (locked != 0))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "getCOROUTINE_SUSPENDED", "kotlin/coroutines/intrinsics/IntrinsicsKt", "()Ljava/lang/Object;",
        rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
    | "throwOnFailure", "kotlin/ResultKt", "(Ljava/lang/Object;)V", v :: rest =>
      if (lrsmReadFailureEx? st.jvmHeap v).isSome then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | "mark", "kotlin/jvm/internal/InlineMarker", "(I)V", .i32 _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "finallyStart", "kotlin/jvm/internal/InlineMarker", "(I)V", .i32 _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "finallyEnd", "kotlin/jvm/internal/InlineMarker", "(I)V", .i32 _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none

local instance : HasDefaultIsZero lrsmHooks := ⟨rfl⟩

/-- Helper heap containing a single pre-allocated instance at address 0. -/
def lrsmSingleHeap (cls : String) (fields : List (String × JvmVal LrsmExt)) : JvmHeap LrsmExt :=
  { objects := #[.instance cls fields] }

/-! ### 2.1 `kotlin.InitializedLazyImpl` (4 progs) -/

theorem initializedLazyImpl_init_equiv (v : Option LrsmObj) :
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 10 InitializedLazyImpl_init_prog
        (lrsmInitState [(0, .heapRef 0), (1, lrsmOptVal v)]
          (lrsmSingleHeap "kotlin/InitializedLazyImpl" [("value", .null)])) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "value" = some (lrsmOptVal v) := by
  jvm_prove

theorem initializedLazyImpl_getValue_equiv (v : Option LrsmObj) :
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 6 InitializedLazyImpl_getValue_prog
        (lrsmInitState [(0, .heapRef 0)]
          (lrsmSingleHeap "kotlin/InitializedLazyImpl" [("value", lrsmOptVal v)])) =
        some (lrsmOptVal v, endSt) := by
  jvm_prove

theorem initializedLazyImpl_isInitialized_equiv :
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 4 InitializedLazyImpl_isInitialized_prog
        (lrsmInitState [(0, .heapRef 0)]) =
        some (.i32 1, endSt) := by
  jvm_prove

theorem initializedLazyImpl_toString_equiv (v : Option LrsmObj) :
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 8 InitializedLazyImpl_toString_prog
        (lrsmInitState [(0, .heapRef 0)]
          (lrsmSingleHeap "kotlin/InitializedLazyImpl" [("value", lrsmOptVal v)])) =
        some (.str (lrsmOptStr v), endSt) := by
  cases v <;> jvm_prove

/-! ### 2.2 `kotlin.LazyKt` & `kotlin.LazyKt__LazyJVMKt` (5 progs) -/

theorem lazyKt_ctors_equiv :
    (∃ endSt, Jvm.runJvmRes lrsmHooks 6 LazyKt_init_prog
      (lrsmInitState [(0, .heapRef 0)]) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 6 LazyKt__LazyJVMKt_init_prog
      (lrsmInitState [(0, .heapRef 0)]) = some (.unit, endSt)) := by
  jvm_prove

theorem lazyKt_lazy_default_equiv (fnId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 16 LazyKt__LazyJVMKt_lazy_prog
        (lrsmInitState [(0, .ext (.fn0 fnId))]) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "initializer" = some (.ext (.fn0 fnId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lock" = some .null := by
  jvm_prove

theorem lazyKt_lazy_withMode_equiv (mode : LrsmLazyMode) (fnId : Nat) :
    let mappingHeap : JvmHeap LrsmExt := { objects := #[.intArray #[1, 2, 3]] }
    let expectedCls : String :=
      match mode with
      | .synchronized => "kotlin/SynchronizedLazyImpl"
      | .publication => "kotlin/SafePublicationLazyImpl"
      | .none => "kotlin/UnsafeLazyImpl"
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 30 LazyKt__LazyJVMKt_lazy_1_prog
        (lrsmInitState [(0, .ext (.lazyMode mode.ordinal)), (1, .ext (.fn0 fnId))] mappingHeap) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.checkInstanceOf expectedCls 1 lrsmHooks.isSubtypeOf = true ∧
      endSt.jvmHeap.readField? (.heapRef 1) "initializer" = some (.ext (.fn0 fnId)) := by
  cases mode <;> jvm_prove

theorem lazyKt_lazy_withMode_invalid_throws (fnId : Nat) :
    let mappingHeap : JvmHeap LrsmExt := { objects := #[.intArray #[1, 2, 3, 0]] }
    ∃ endSt,
      Jvm.runJvmResWithHandlers lrsmHooks [] (fun _ _ => none) 30
        LazyKt__LazyJVMKt_lazy_1_prog
        (lrsmInitState [(0, .ext (.lazyMode 3)), (1, .ext (.fn0 fnId))] mappingHeap) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.checkInstanceOf "kotlin/NoWhenBranchMatchedException" 1 lrsmHooks.isSubtypeOf =
        true := by
  jvm_prove

theorem lazyKt_lazy_withLock_equiv (lock : Option LrsmObj) (fnId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 16 LazyKt__LazyJVMKt_lazy_2_prog
        (lrsmInitState [(0, lrsmOptVal lock), (1, .ext (.fn0 fnId))]) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "initializer" = some (.ext (.fn0 fnId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lock" = some (lrsmOptVal lock) := by
  jvm_prove

/-! ### 2.3 `kotlin.SafePublicationLazyImpl` (8 progs) -/

theorem safePublicationLazyImpl_init_equiv (fnId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 20 SafePublicationLazyImpl_init_prog
        (lrsmInitState [(0, .heapRef 0), (1, .ext (.fn0 fnId))]
          (lrsmSingleHeap "kotlin/SafePublicationLazyImpl"
            [("initializer", .null), ("_value", .null), ("final", .null)])) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "initializer" = some (.ext (.fn0 fnId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "_value" = some (.ext .uninitializedValue) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "final" = some (.ext .uninitializedValue) := by
  jvm_prove

theorem safePublicationLazyImpl_getFinal_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 4 SafePublicationLazyImpl_getFinal_annotations_prog
        (lrsmInitState []) = some (.unit, endSt) := by
  jvm_prove

theorem safePublicationLazyImpl_getValue_cached_equiv (v : Option LrsmObj) :
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 15 SafePublicationLazyImpl_getValue_prog
        (lrsmInitState [(0, .heapRef 0)]
          (lrsmSingleHeap "kotlin/SafePublicationLazyImpl"
            [("initializer", .null), ("_value", lrsmOptVal v), ("final", .ext .uninitializedValue)])) =
        some (lrsmOptVal v, endSt) := by
  cases v <;> jvm_prove

theorem safePublicationLazyImpl_getValue_init_casWin_equiv (fnId : Nat) (v : Option LrsmObj) :
    let env : LrsmEnv := { fn0Result := fun _ => lrsmOptVal v, lazyCasRaceVal := none }
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 35 SafePublicationLazyImpl_getValue_prog
        (lrsmInitState [(0, .heapRef 0)]
          (lrsmSingleHeap "kotlin/SafePublicationLazyImpl"
            [("initializer", .ext (.fn0 fnId)), ("_value", .ext .uninitializedValue),
             ("final", .ext .uninitializedValue)])
          env) =
        some (lrsmOptVal v, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "_value" = some (lrsmOptVal v) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "initializer" = some .null := by
  jvm_prove

theorem safePublicationLazyImpl_getValue_init_casLose_equiv
    (fnId : Nat) (v winner : Option LrsmObj) :
    let env : LrsmEnv :=
      { fn0Result := fun _ => lrsmOptVal v, lazyCasRaceVal := some (lrsmOptVal winner) }
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 35 SafePublicationLazyImpl_getValue_prog
        (lrsmInitState [(0, .heapRef 0)]
          (lrsmSingleHeap "kotlin/SafePublicationLazyImpl"
            [("initializer", .ext (.fn0 fnId)), ("_value", .ext .uninitializedValue),
             ("final", .ext .uninitializedValue)])
          env) =
        some (lrsmOptVal winner, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "_value" = some (lrsmOptVal winner) := by
  jvm_prove

theorem safePublicationLazyImpl_getValue_nullInit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 20 SafePublicationLazyImpl_getValue_prog
        (lrsmInitState [(0, .heapRef 0)]
          (lrsmSingleHeap "kotlin/SafePublicationLazyImpl"
            [("initializer", .null), ("_value", .ext .uninitializedValue),
             ("final", .ext .uninitializedValue)])) =
        some (.ext .uninitializedValue, endSt) := by
  jvm_prove

theorem safePublicationLazyImpl_isInitialized_equiv (initialized : Bool) (v : Option LrsmObj) :
    let curVal := if initialized then lrsmOptVal v else .ext .uninitializedValue
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 12 SafePublicationLazyImpl_isInitialized_prog
        (lrsmInitState [(0, .heapRef 0)]
          (lrsmSingleHeap "kotlin/SafePublicationLazyImpl"
            [("initializer", .null), ("_value", curVal), ("final", .ext .uninitializedValue)])) =
        some (.i32 (if initialized then 1 else 0), endSt) := by
  cases initialized <;> cases v <;> jvm_prove

theorem safePublicationLazyImpl_toString_equiv (initialized : Bool) (v : Option LrsmObj) :
    let curVal := if initialized then lrsmOptVal v else .ext .uninitializedValue
    let expected := if initialized then lrsmOptStr v else "Lazy value not initialized yet."
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 15 SafePublicationLazyImpl_toString_prog
        (lrsmInitState [(0, .heapRef 0)]
          (lrsmSingleHeap "kotlin/SafePublicationLazyImpl"
            [("initializer", .null), ("_value", curVal), ("final", .ext .uninitializedValue)])) =
        some (.str expected, endSt) := by
  cases initialized <;> cases v <;> jvm_prove

theorem safePublicationLazyImpl_writeReplace_equiv (v : Option LrsmObj) :
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 12 SafePublicationLazyImpl_writeReplace_prog
        (lrsmInitState [(0, .heapRef 0)]
          (lrsmSingleHeap "kotlin/SafePublicationLazyImpl"
            [("initializer", .null), ("_value", lrsmOptVal v),
             ("final", .ext .uninitializedValue)])) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some (lrsmOptVal v) := by
  cases v <;> jvm_prove

theorem safePublicationLazyImpl_readObject_throws :
    ∃ endSt,
      Jvm.runJvmResWithHandlers lrsmHooks [] (fun _ _ => none) 10
        SafePublicationLazyImpl_readObject_prog
        (lrsmInitState [(0, .heapRef 0), (1, .null)]) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "detailMessage" =
        some (.str "Deserialization is supported via proxy only") := by
  jvm_prove

theorem safePublicationLazyImpl_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 20 SafePublicationLazyImpl_clinit_prog
        (lrsmInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "kotlin/SafePublicationLazyImpl" "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? "kotlin/SafePublicationLazyImpl" "valueUpdater" =
        some (.ext (.fieldUpdater "kotlin/SafePublicationLazyImpl" "java/lang/Object" "_value")) := by
  jvm_prove

/-! ### 2.4 `kotlin.Result` (17 progs) & `kotlin.Result$Failure` (4 progs) -/

theorem result_metadata_ctor_box_unbox_clinit_equiv (v : Option LrsmObj) :
    (∃ endSt, Jvm.runJvmRes lrsmHooks 4 Result_getValue_annotations_prog
      (lrsmInitState []) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 4 Result_constructor_impl_prog
      (lrsmInitState [(0, lrsmOptVal v)]) = some (lrsmOptVal v, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 10 Result_init_prog
      (lrsmInitState [(0, .heapRef 0), (1, lrsmOptVal v)]
        (lrsmSingleHeap "kotlin/Result" [("value", .null)])) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "value" = some (lrsmOptVal v)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 10 Result_box_impl_prog
      (lrsmInitState [(0, lrsmOptVal v)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "value" = some (lrsmOptVal v)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 6 Result_unbox_impl_prog
      (lrsmInitState [(0, .heapRef 0)]
        (lrsmSingleHeap "kotlin/Result" [("value", lrsmOptVal v)])) =
      some (lrsmOptVal v, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 12 Result_clinit_prog
      (lrsmInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "kotlin/Result" "Companion" = some (.heapRef 0)) := by
  jvm_prove

theorem result_success_queries_equiv (v : Option LrsmObj) :
    (∃ endSt, Jvm.runJvmRes lrsmHooks 12 Result_isSuccess_impl_prog
      (lrsmInitState [(0, lrsmOptVal v)]) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 8 Result_isFailure_impl_prog
      (lrsmInitState [(0, lrsmOptVal v)]) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 14 Result_getOrNull_impl_prog
      (lrsmInitState [(0, lrsmOptVal v)]) = some (lrsmOptVal v, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 14 Result_exceptionOrNull_impl_prog
      (lrsmInitState [(0, lrsmOptVal v)]) = some (.null, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 25 Result_toString_impl_prog
      (lrsmInitState [(0, lrsmOptVal v)]) =
      some (.str ("Success(" ++ lrsmOptStr v ++ ")"), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 10 Result_toString_prog
      (lrsmInitState [(0, .heapRef 0)]
        (lrsmSingleHeap "kotlin/Result" [("value", lrsmOptVal v)])) =
      some (.str ("Success(" ++ lrsmOptStr v ++ ")"), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 12 Result_hashCode_impl_prog
      (lrsmInitState [(0, lrsmOptVal v)]) = some (.i32 (lrsmOptHash v), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 10 Result_hashCode_prog
      (lrsmInitState [(0, .heapRef 0)]
        (lrsmSingleHeap "kotlin/Result" [("value", lrsmOptVal v)])) =
      some (.i32 (lrsmOptHash v), endSt)) := by
  cases v <;> jvm_prove

theorem result_failure_queries_equiv (exId : Nat) (exHash : UInt32) (exStr : String) :
    let exVal : JvmVal LrsmExt := .ext (.throwable exId exHash exStr)
    let failHeap : JvmHeap LrsmExt :=
      { objects := #[.instance "kotlin/Result$Failure" [("exception", exVal)],
                     .instance "kotlin/Result" [("value", .heapRef 0)]] }
    (∃ endSt, Jvm.runJvmRes lrsmHooks 12 Result_isSuccess_impl_prog
      (lrsmInitState [(0, .heapRef 0)] failHeap) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 8 Result_isFailure_impl_prog
      (lrsmInitState [(0, .heapRef 0)] failHeap) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 14 Result_getOrNull_impl_prog
      (lrsmInitState [(0, .heapRef 0)] failHeap) = some (.null, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 14 Result_exceptionOrNull_impl_prog
      (lrsmInitState [(0, .heapRef 0)] failHeap) = some (exVal, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 16 Result_toString_impl_prog
      (lrsmInitState [(0, .heapRef 0)] failHeap) =
      some (.str ("Failure(" ++ exStr ++ ")"), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 10 Result_toString_prog
      (lrsmInitState [(0, .heapRef 1)] failHeap) =
      some (.str ("Failure(" ++ exStr ++ ")"), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 12 Result_hashCode_impl_prog
      (lrsmInitState [(0, .heapRef 0)] failHeap) = some (.i32 exHash, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 10 Result_hashCode_prog
      (lrsmInitState [(0, .heapRef 1)] failHeap) = some (.i32 exHash, endSt)) := by
  jvm_prove

theorem result_equals_equiv (a b : Option LrsmObj) :
    let pairHeap : JvmHeap LrsmExt :=
      { objects := #[.instance "kotlin/Result" [("value", lrsmOptVal a)],
                     .instance "kotlin/Result" [("value", lrsmOptVal b)]] }
    let eqInt : UInt32 := if lrsmOptEq a b then 1 else 0
    (∃ endSt, Jvm.runJvmRes lrsmHooks 20 Result_equals_impl_prog
      (lrsmInitState [(0, lrsmOptVal a), (1, .heapRef 1)] pairHeap) =
      some (.i32 eqInt, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 12 Result_equals_impl_prog
      (lrsmInitState [(0, lrsmOptVal a), (1, lrsmOptVal b)]) =
      some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 10 Result_equals_prog
      (lrsmInitState [(0, .heapRef 0), (1, .heapRef 1)] pairHeap) =
      some (.i32 eqInt, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 8 Result_equals_impl0_prog
      (lrsmInitState [(0, lrsmOptVal a), (1, lrsmOptVal b)]) =
      some (.bool (lrsmOptEq a b), endSt)) := by
  cases a <;> cases b
  · jvm_prove
  · rename_i ob
    dsimp only [lrsmOptVal, lrsmOptEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Jvm.runJvmRes_exists_of_fast lrsmHooks 20 Result_equals_impl_prog _ _ rfl ?_
      let pairHeap : JvmHeap LrsmExt :=
        { objects := #[.instance "kotlin/Result" [("value", .null)],
                       .instance "kotlin/Result" [("value", .ext (.obj ob.id ob.hash ob.str))]] }
      let locs := (lrsmInitState [(0, .null), (1, .heapRef 1)] pairHeap).locals
      have h0_10 : ∀ f,
          Jvm.runJvmResFast lrsmHooks (f + 8) Result_equals_impl_prog 0 Result_equals_impl_prog
            (lrsmInitState [(0, .null), (1, .heapRef 1)] pairHeap) =
          Jvm.runJvmResFast lrsmHooks f Result_equals_impl_prog 10
            (Result_equals_impl_prog.drop 10)
            ⟨10, [.ext (.obj ob.id ob.hash ob.str), .null], locs, pairHeap, {}⟩ := by intro f; jvm_rfl
      change (Jvm.runJvmResFast lrsmHooks 20 Result_equals_impl_prog 0 Result_equals_impl_prog
        (lrsmInitState [(0, .null), (1, .heapRef 1)] pairHeap)).map Prod.fst = _
      rw [h0_10 12]
      change (Jvm.runJvmResFast lrsmHooks 12 Result_equals_impl_prog 10
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
          "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Result_equals_impl_prog.drop 11) _).map
        Prod.fst = _
      let st11 : JvmState LrsmExt LrsmEnv := ⟨11, [.bool false], locs, pairHeap, {}⟩
      have hstep :
          Jvm.stepInstr lrsmHooks
            (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
              "(Ljava/lang/Object;Ljava/lang/Object;)Z")
            ⟨10, [.ext (.obj ob.id ob.hash ob.str), .null], locs, pairHeap, {}⟩ = .inl (some st11) := by
        change (if (ob.id == ob.id) = true then Sum.inl (some st11) else Sum.inl (some st11)) = _
        simp only [beq_self_eq_true, ↓reduceIte]
      rw [fast_step_invokestatic hstep rfl]
      jvm_rfl
    · jvm_prove
    · jvm_prove
    · refine Jvm.runJvmRes_exists_of_fast lrsmHooks 8 Result_equals_impl0_prog _ _ rfl ?_
      let locs := (lrsmInitState [(0, .null), (1, .ext (.obj ob.id ob.hash ob.str))]).locals
      have h0_2 : ∀ f,
          Jvm.runJvmResFast lrsmHooks (f + 2) Result_equals_impl0_prog 0 Result_equals_impl0_prog
            (lrsmInitState [(0, .null), (1, .ext (.obj ob.id ob.hash ob.str))]) =
          Jvm.runJvmResFast lrsmHooks f Result_equals_impl0_prog 2
            (Result_equals_impl0_prog.drop 2)
            ⟨2, [.ext (.obj ob.id ob.hash ob.str), .null], locs, {}, {}⟩ := by intro f; jvm_rfl
      rw [h0_2 6]
      change (Jvm.runJvmResFast lrsmHooks 6 Result_equals_impl0_prog 2
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
          "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Result_equals_impl0_prog.drop 3) _).map
        Prod.fst = _
      let st3 : JvmState LrsmExt LrsmEnv := ⟨3, [.bool false], locs, {}, {}⟩
      have hstep :
          Jvm.stepInstr lrsmHooks
            (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
              "(Ljava/lang/Object;Ljava/lang/Object;)Z")
            ⟨2, [.ext (.obj ob.id ob.hash ob.str), .null], locs, {}, {}⟩ = .inl (some st3) := by
        change (if (ob.id == ob.id) = true then Sum.inl (some st3) else Sum.inl (some st3)) = _
        simp only [beq_self_eq_true, ↓reduceIte]
      rw [fast_step_invokestatic hstep rfl]
      jvm_rfl
  · rename_i oa
    dsimp only [lrsmOptVal, lrsmOptEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Jvm.runJvmRes_exists_of_fast lrsmHooks 20 Result_equals_impl_prog _ _ rfl ?_
      let pairHeap : JvmHeap LrsmExt :=
        { objects := #[.instance "kotlin/Result" [("value", .ext (.obj oa.id oa.hash oa.str))],
                       .instance "kotlin/Result" [("value", .null)]] }
      let locs := (lrsmInitState [(0, .ext (.obj oa.id oa.hash oa.str)), (1, .heapRef 1)] pairHeap).locals
      have h0_10 : ∀ f,
          Jvm.runJvmResFast lrsmHooks (f + 8) Result_equals_impl_prog 0 Result_equals_impl_prog
            (lrsmInitState [(0, .ext (.obj oa.id oa.hash oa.str)), (1, .heapRef 1)] pairHeap) =
          Jvm.runJvmResFast lrsmHooks f Result_equals_impl_prog 10
            (Result_equals_impl_prog.drop 10)
            ⟨10, [.null, .ext (.obj oa.id oa.hash oa.str)], locs, pairHeap, {}⟩ := by intro f; jvm_rfl
      change (Jvm.runJvmResFast lrsmHooks 20 Result_equals_impl_prog 0 Result_equals_impl_prog
        (lrsmInitState [(0, .ext (.obj oa.id oa.hash oa.str)), (1, .heapRef 1)] pairHeap)).map
        Prod.fst = _
      rw [h0_10 12]
      change (Jvm.runJvmResFast lrsmHooks 12 Result_equals_impl_prog 10
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
          "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Result_equals_impl_prog.drop 11) _).map
        Prod.fst = _
      let st11 : JvmState LrsmExt LrsmEnv := ⟨11, [.bool false], locs, pairHeap, {}⟩
      have hstep :
          Jvm.stepInstr lrsmHooks
            (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
              "(Ljava/lang/Object;Ljava/lang/Object;)Z")
            ⟨10, [.null, .ext (.obj oa.id oa.hash oa.str)], locs, pairHeap, {}⟩ = .inl (some st11) := by
        change (if ((oa.id == oa.id) && true) = true then Sum.inl (some st11) else Sum.inl (some st11)) = _
        simp only [beq_self_eq_true, Bool.and_true, ↓reduceIte]
      rw [fast_step_invokestatic hstep rfl]
      jvm_rfl
    · jvm_prove
    · jvm_prove
    · refine Jvm.runJvmRes_exists_of_fast lrsmHooks 8 Result_equals_impl0_prog _ _ rfl ?_
      let locs := (lrsmInitState [(0, .ext (.obj oa.id oa.hash oa.str)), (1, .null)]).locals
      have h0_2 : ∀ f,
          Jvm.runJvmResFast lrsmHooks (f + 2) Result_equals_impl0_prog 0 Result_equals_impl0_prog
            (lrsmInitState [(0, .ext (.obj oa.id oa.hash oa.str)), (1, .null)]) =
          Jvm.runJvmResFast lrsmHooks f Result_equals_impl0_prog 2
            (Result_equals_impl0_prog.drop 2)
            ⟨2, [.null, .ext (.obj oa.id oa.hash oa.str)], locs, {}, {}⟩ := by intro f; jvm_rfl
      rw [h0_2 6]
      change (Jvm.runJvmResFast lrsmHooks 6 Result_equals_impl0_prog 2
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
          "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Result_equals_impl0_prog.drop 3) _).map
        Prod.fst = _
      let st3 : JvmState LrsmExt LrsmEnv := ⟨3, [.bool false], locs, {}, {}⟩
      have hstep :
          Jvm.stepInstr lrsmHooks
            (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
              "(Ljava/lang/Object;Ljava/lang/Object;)Z")
            ⟨2, [.null, .ext (.obj oa.id oa.hash oa.str)], locs, {}, {}⟩ = .inl (some st3) := by
        change (if ((oa.id == oa.id) && true) = true then Sum.inl (some st3) else Sum.inl (some st3)) = _
        simp only [beq_self_eq_true, Bool.and_true, ↓reduceIte]
      rw [fast_step_invokestatic hstep rfl]
      jvm_rfl
  · rename_i oa ob
    let pairHeap : JvmHeap LrsmExt :=
      { objects := #[.instance "kotlin/Result" [("value", lrsmOptVal (some oa))],
                     .instance "kotlin/Result" [("value", lrsmOptVal (some ob))]] }
    have heq_case : ∀ (b : Bool), (oa.id == ob.id) = b →
        (∃ endSt, Jvm.runJvmRes lrsmHooks 20 Result_equals_impl_prog
          (lrsmInitState [(0, lrsmOptVal (some oa)), (1, .heapRef 1)] pairHeap) =
          some (.i32 (if b then 1 else 0), endSt)) ∧
        (∃ endSt, Jvm.runJvmRes lrsmHooks 12 Result_equals_impl_prog
          (lrsmInitState [(0, lrsmOptVal (some oa)), (1, lrsmOptVal (some ob))]) =
          some (.i32 0, endSt)) ∧
        (∃ endSt, Jvm.runJvmRes lrsmHooks 10 Result_equals_prog
          (lrsmInitState [(0, .heapRef 0), (1, .heapRef 1)] pairHeap) =
          some (.i32 (if b then 1 else 0), endSt)) ∧
        (∃ endSt, Jvm.runJvmRes lrsmHooks 8 Result_equals_impl0_prog
          (lrsmInitState [(0, lrsmOptVal (some oa)), (1, lrsmOptVal (some ob))]) =
          some (.bool b, endSt)) := by
      intro b hb
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine Jvm.runJvmRes_exists_of_fast lrsmHooks 20 Result_equals_impl_prog _ _ rfl ?_
        let locs := (lrsmInitState [(0, lrsmOptVal (some oa)), (1, .heapRef 1)] pairHeap).locals
        have h0_10 : ∀ f,
            Jvm.runJvmResFast lrsmHooks (f + 8) Result_equals_impl_prog 0 Result_equals_impl_prog
              (lrsmInitState [(0, lrsmOptVal (some oa)), (1, .heapRef 1)] pairHeap) =
            Jvm.runJvmResFast lrsmHooks f Result_equals_impl_prog 10
              (Result_equals_impl_prog.drop 10)
              ⟨10, [lrsmOptVal (some ob), lrsmOptVal (some oa)], locs, pairHeap, {}⟩ := by
          intro f; jvm_rfl
        rw [h0_10 12]
        change (Jvm.runJvmResFast lrsmHooks 12 Result_equals_impl_prog 10
          (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
            "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Result_equals_impl_prog.drop 11) _).map
          Prod.fst = _
        let st11 : JvmState LrsmExt LrsmEnv := ⟨11, [.bool b], locs, pairHeap, {}⟩
        let st11Raw : JvmState LrsmExt LrsmEnv := ⟨11, [.bool (oa.id == ob.id)], locs, pairHeap, {}⟩
        have hstep :
            Jvm.stepInstr lrsmHooks
              (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
                "(Ljava/lang/Object;Ljava/lang/Object;)Z")
              ⟨10, [lrsmOptVal (some ob), lrsmOptVal (some oa)], locs, pairHeap, {}⟩ =
            .inl (some st11) := by
          change (if ((oa.id == oa.id) && (ob.id == ob.id)) = true then
            Sum.inl (some st11Raw) else Sum.inl (some st11Raw)) = _
          simp only [st11Raw, st11, beq_self_eq_true, Bool.and_self, hb, ↓reduceIte]
        rw [fast_step_invokestatic hstep rfl]
        cases b <;> jvm_rfl
      · jvm_prove
      · refine Jvm.runJvmRes_exists_of_fast lrsmHooks 10 Result_equals_prog _ _ rfl ?_
        have h0_4 : ∀ f,
            Jvm.runJvmResFast lrsmHooks (f + 4) Result_equals_prog 0 Result_equals_prog
              (lrsmInitState [(0, .heapRef 0), (1, .heapRef 1)] pairHeap) =
            Jvm.runJvmResFast lrsmHooks f Result_equals_prog 4
              (Result_equals_prog.drop 4)
              ⟨4, [.i32 (if (oa.id == ob.id) = true then 1 else 0)],
               (lrsmInitState [(0, .heapRef 0), (1, .heapRef 1)] pairHeap).locals,
               pairHeap, {}⟩ := by intro f; jvm_rfl
        rw [h0_4 6, hb]; cases b <;> jvm_rfl
      · refine Jvm.runJvmRes_exists_of_fast lrsmHooks 8 Result_equals_impl0_prog _ _ rfl ?_
        let locs := (lrsmInitState [(0, lrsmOptVal (some oa)), (1, lrsmOptVal (some ob))]).locals
        have h0_2 : ∀ f,
            Jvm.runJvmResFast lrsmHooks (f + 2) Result_equals_impl0_prog 0 Result_equals_impl0_prog
              (lrsmInitState [(0, lrsmOptVal (some oa)), (1, lrsmOptVal (some ob))]) =
            Jvm.runJvmResFast lrsmHooks f Result_equals_impl0_prog 2
              (Result_equals_impl0_prog.drop 2)
              ⟨2, [lrsmOptVal (some ob), lrsmOptVal (some oa)], locs, {}, {}⟩ := by
          intro f; jvm_rfl
        rw [h0_2 6]
        change (Jvm.runJvmResFast lrsmHooks 6 Result_equals_impl0_prog 2
          (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
            "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Result_equals_impl0_prog.drop 3) _).map
          Prod.fst = _
        let st3 : JvmState LrsmExt LrsmEnv := ⟨3, [.bool b], locs, {}, {}⟩
        let st3Raw : JvmState LrsmExt LrsmEnv := ⟨3, [.bool (oa.id == ob.id)], locs, {}, {}⟩
        have hstep :
            Jvm.stepInstr lrsmHooks
              (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
                "(Ljava/lang/Object;Ljava/lang/Object;)Z")
              ⟨2, [lrsmOptVal (some ob), lrsmOptVal (some oa)], locs, {}, {}⟩ =
            .inl (some st3) := by
          change (if ((oa.id == oa.id) && (ob.id == ob.id)) = true then
            Sum.inl (some st3Raw) else Sum.inl (some st3Raw)) = _
          simp only [st3Raw, st3, beq_self_eq_true, Bool.and_self, hb, ↓reduceIte]
        rw [fast_step_invokestatic hstep rfl]
        jvm_rfl
    exact heq_case (oa.id == ob.id) rfl

theorem result_failure_equiv (id1 id2 : Nat) (h1 h2 : UInt32) (s1 s2 : String) :
    let ex1 : JvmVal LrsmExt := .ext (.throwable id1 h1 s1)
    let ex2 : JvmVal LrsmExt := .ext (.throwable id2 h2 s2)
    let failHeap : JvmHeap LrsmExt :=
      { objects := #[.instance "kotlin/Result$Failure" [("exception", ex1)],
                     .instance "kotlin/Result$Failure" [("exception", ex2)]] }
    (∃ endSt, Jvm.runJvmRes lrsmHooks 12 Result_Failure_init_prog
      (lrsmInitState [(0, .heapRef 0), (1, ex1)]
        (lrsmSingleHeap "kotlin/Result$Failure" [("exception", .null)])) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "exception" = some ex1) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 20 Result_Failure_equals_prog
      (lrsmInitState [(0, .heapRef 0), (1, .heapRef 1)] failHeap) =
      some (.i32 (if id1 == id2 then 1 else 0), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 12 Result_Failure_equals_prog
      (lrsmInitState [(0, .heapRef 0), (1, .null)] failHeap) =
      some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 8 Result_Failure_hashCode_prog
      (lrsmInitState [(0, .heapRef 0)] failHeap) = some (.i32 h1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 20 Result_Failure_toString_prog
      (lrsmInitState [(0, .heapRef 0)] failHeap) =
      some (.str ("Failure(" ++ s1 ++ ")"), endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · refine Jvm.runJvmRes_exists_of_fast lrsmHooks 20 Result_Failure_equals_prog _ _ rfl ?_
    let ex1 : JvmVal LrsmExt := .ext (.throwable id1 h1 s1)
    let ex2 : JvmVal LrsmExt := .ext (.throwable id2 h2 s2)
    let failHeap : JvmHeap LrsmExt :=
      { objects := #[.instance "kotlin/Result$Failure" [("exception", ex1)],
                     .instance "kotlin/Result$Failure" [("exception", ex2)]] }
    let locs := (lrsmInitState [(0, .heapRef 0), (1, .heapRef 1)] failHeap).locals
    have h0_8 : ∀ f,
        Jvm.runJvmResFast lrsmHooks (f + 8) Result_Failure_equals_prog 0 Result_Failure_equals_prog
          (lrsmInitState [(0, .heapRef 0), (1, .heapRef 1)] failHeap) =
        Jvm.runJvmResFast lrsmHooks f Result_Failure_equals_prog 8
          (Result_Failure_equals_prog.drop 8)
          ⟨8, [ex2, ex1], locs, failHeap, {}⟩ := by intro f; jvm_rfl
    rw [h0_8 12]
    change (Jvm.runJvmResFast lrsmHooks 12 Result_Failure_equals_prog 8
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
        "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Result_Failure_equals_prog.drop 9) _).map
      Prod.fst = _
    let st9 : JvmState LrsmExt LrsmEnv := ⟨9, [.bool (id1 == id2)], locs, failHeap, {}⟩
    have hstep :
        Jvm.stepInstr lrsmHooks
          (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
            "(Ljava/lang/Object;Ljava/lang/Object;)Z")
          ⟨8, [ex2, ex1], locs, failHeap, {}⟩ = .inl (some st9) := by
      change (if ((id1 == id1) && (id2 == id2)) = true then
        Sum.inl (some st9) else Sum.inl (some st9)) = _
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rw [fast_step_invokestatic hstep rfl]
    dsimp only [st9]
    cases h : (id1 == id2) <;> jvm_rfl
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-! ### 2.5 `kotlin.KotlinNothingValueException` (4 progs) & `kotlin.NotImplementedError` (3 progs) -/

theorem kotlinNothingValueException_inits_equiv
    (msg : String) (exId : Nat) (exHash : UInt32) (exStr : String) :
    let exVal : JvmVal LrsmExt := .ext (.throwable exId exHash exStr)
    let emptyExHeap := lrsmSingleHeap "kotlin/KotlinNothingValueException"
      [("detailMessage", .null), ("cause", .null)]
    (∃ endSt, Jvm.runJvmRes lrsmHooks 8 KotlinNothingValueException_init_prog
      (lrsmInitState [(0, .heapRef 0)] emptyExHeap) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "detailMessage" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cause" = some .null) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 8 KotlinNothingValueException_init_1_prog
      (lrsmInitState [(0, .heapRef 0), (1, .str msg)] emptyExHeap) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "detailMessage" = some (.str msg) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cause" = some .null) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 8 KotlinNothingValueException_init_2_prog
      (lrsmInitState [(0, .heapRef 0), (1, .str msg), (2, exVal)] emptyExHeap) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "detailMessage" = some (.str msg) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cause" = some exVal) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 8 KotlinNothingValueException_init_3_prog
      (lrsmInitState [(0, .heapRef 0), (1, exVal)] emptyExHeap) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "detailMessage" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cause" = some exVal) := by
  jvm_prove

theorem notImplementedError_inits_equiv (msg : String) (useDefault : Bool) :
    let errHeap := lrsmSingleHeap "kotlin/NotImplementedError" [("detailMessage", .null)]
    let mask : UInt32 := if useDefault then 1 else 0
    let expectedMsg : String := if useDefault then "An operation is not implemented." else msg
    (∃ endSt, Jvm.runJvmRes lrsmHooks 10 NotImplementedError_init_prog
      (lrsmInitState [(0, .heapRef 0), (1, .str msg)] errHeap) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "detailMessage" = some (.str msg)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 14 NotImplementedError_init_1_prog
      (lrsmInitState [(0, .heapRef 0), (1, .str msg), (2, .i32 mask), (3, .null)] errHeap) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "detailMessage" = some (.str expectedMsg)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 10 NotImplementedError_init_2_prog
      (lrsmInitState [(0, .heapRef 0)] errHeap) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "detailMessage" =
      some (.str "An operation is not implemented.")) := by
  cases useDefault <;> jvm_prove

/-! ### 2.6 `androidx.compose.runtime.snapshots.StateObjectImpl` (4 progs, incl. lock-free CAS loop) -/

/-- Pure specification of `StateObjectImpl.recordReadIn` under an arbitrary finite sequence of
concurrent `AtomicInt.compareAndSet` interferences. -/
def stateRecordReadInModel (cur reader : UInt32) : List UInt32 → UInt32
  | [] => if (cur &&& reader) == 0 then cur ||| reader else cur
  | w :: rest => if (cur &&& reader) == 0 then stateRecordReadInModel w reader rest else cur

/-- Functional correctness invariant: whenever `reader ≠ 0`, `stateRecordReadInModel` always ends
with at least one bit of `reader` recorded. -/
theorem stateRecordReadInModel_records_bit (cur reader : UInt32) (interference : List UInt32)
    (hr : reader ≠ 0) :
    (stateRecordReadInModel cur reader interference &&& reader) ≠ 0 := by
  induction interference generalizing cur with
  | nil =>
    dsimp [stateRecordReadInModel]
    split
    · intro h
      have hsub : ((cur ||| reader) &&& reader) = reader := by
        apply UInt32.toBitVec_inj.mp
        apply BitVec.eq_of_getLsbD_eq
        intro i
        simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
        cases reader.toBitVec.getLsbD i <;> simp
      exact hr (hsub ▸ h)
    · rename_i hne
      intro h
      exact hne (beq_iff_eq.mpr h)
  | cons w rest ih =>
    dsimp [stateRecordReadInModel]
    split
    · exact ih w
    · rename_i hne
      intro h
      exact hne (beq_iff_eq.mpr h)

theorem stateObjectImpl_init_clinit_equiv (stable : UInt32) :
    let initHeap := lrsmSingleHeap "androidx/compose/runtime/snapshots/StateObjectImpl"
      [("readerKind", .null)]
    (∃ endSt, Jvm.runJvmRes lrsmHooks 14 StateObjectImpl_init_prog
      (lrsmInitState [(0, .heapRef 0)] initHeap) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "readerKind" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.i32 0)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 6 StateObjectImpl_clinit_prog
      (lrsmInitState [] {} { atomicStable := stable }) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/runtime/snapshots/StateObjectImpl" "$stable" =
      some (.i32 stable)) := by
  jvm_prove

/-- Build a heap with a `StateObjectImpl` at address 0 referencing an `AtomicInt` at address 1. -/
def stateObjectHeap (atomicVal : UInt32) : JvmHeap LrsmExt :=
  { objects := #[
      .instance "androidx/compose/runtime/snapshots/StateObjectImpl" [("readerKind", .heapRef 1)],
      .instance "androidx/compose/runtime/internal/AtomicInt" [("value", .i32 atomicVal)]
    ] }

theorem stateObjectImpl_isReadIn_equiv (cur reader : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks 25
        StateObjectImpl_isReadIn_h_f27i8_androidx_compose_runtime_runtime_prog
        (lrsmInitState [(0, .heapRef 0), (1, .i32 reader)] (stateObjectHeap cur)) =
        some (.i32 (if (cur &&& reader) == 0 then 0 else 1), endSt) := by
  refine Jvm.runJvmRes_exists_of_fast lrsmHooks 25
    StateObjectImpl_isReadIn_h_f27i8_androidx_compose_runtime_runtime_prog _ _ rfl ?_
  let locs12 :=
    setLocal
      (setLocal
        (setLocal (lrsmInitState [(0, .heapRef 0), (1, .i32 reader)] (stateObjectHeap cur)).locals
          2 (.i32 cur))
        3 (.i32 reader))
      4 (.i32 0)
  have h0_12 : ∀ f,
      Jvm.runJvmResFast lrsmHooks (f + 12)
        StateObjectImpl_isReadIn_h_f27i8_androidx_compose_runtime_runtime_prog 0
        StateObjectImpl_isReadIn_h_f27i8_androidx_compose_runtime_runtime_prog
        (lrsmInitState [(0, .heapRef 0), (1, .i32 reader)] (stateObjectHeap cur)) =
      Jvm.runJvmResFast lrsmHooks f
        StateObjectImpl_isReadIn_h_f27i8_androidx_compose_runtime_runtime_prog 12
        (StateObjectImpl_isReadIn_h_f27i8_androidx_compose_runtime_runtime_prog.drop 12)
        ⟨12, [.i32 (cur &&& reader)], locs12, stateObjectHeap cur, {}⟩ := by intro f; jvm_rfl
  rw [h0_12 13]
  cases h : ((cur &&& reader) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change (Jvm.runJvmResFast lrsmHooks 13
      StateObjectImpl_isReadIn_h_f27i8_androidx_compose_runtime_runtime_prog 12
      (.ifeq 15 :: StateObjectImpl_isReadIn_h_f27i8_androidx_compose_runtime_runtime_prog.drop 13)
      ⟨12, [.i32 (cur &&& reader)], locs12, stateObjectHeap cur, {}⟩).map Prod.fst = _
    have hz : lrsmHooks.isZero? (.i32 (cur &&& reader)) = some false := by
      change some ((cur &&& reader) == 0) = some false; rw [h]
    rw [fast_step_ifeq_false rfl hz]
    jvm_rfl
  · simp only [↓reduceIte]
    change (Jvm.runJvmResFast lrsmHooks 13
      StateObjectImpl_isReadIn_h_f27i8_androidx_compose_runtime_runtime_prog 12
      (.ifeq 15 :: StateObjectImpl_isReadIn_h_f27i8_androidx_compose_runtime_runtime_prog.drop 13)
      ⟨12, [.i32 (cur &&& reader)], locs12, stateObjectHeap cur, {}⟩).map Prod.fst = _
    have hz : lrsmHooks.isZero? (.i32 (cur &&& reader)) = some true := by
      change some ((cur &&& reader) == 0) = some true; rw [h]
    rw [fast_step_ifeq_true rfl hz]
    jvm_rfl

/-- Concrete local-variable table shape preserved across every iteration of
`StateObjectImpl.recordReadIn`. -/
def stateRecordLocals (reader v2 v3 v4 v5 v6 : UInt32) : Nat → JvmVal LrsmExt :=
  fun i =>
    match i with
    | 0 => .heapRef 0
    | 1 => .i32 reader
    | 2 => .i32 v2
    | 3 => .i32 v3
    | 4 => .i32 v4
    | 5 => .i32 v5
    | 6 => .i32 v6
    | _ => .i32 0

private theorem stateObjectImpl_recordReadIn_step0_14
    (f : Nat) (cur reader v2 v3 v4 v5 v6 : UInt32) (env : LrsmEnv) :
    Jvm.runJvmResFast lrsmHooks (f + 14)
      StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog 0
      StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog
      ⟨0, [], stateRecordLocals reader v2 v3 v4 v5 v6, stateObjectHeap cur, env⟩ =
    Jvm.runJvmResFast lrsmHooks f
      StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog 14
      (StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog.drop 14)
      ⟨14, [.i32 (cur &&& reader)],
        setLocal
          (setLocal
            (setLocal
              (setLocal (stateRecordLocals reader v2 v3 v4 v5 v6) 2 (.i32 cur))
              3 (.i32 cur))
            4 (.i32 reader))
          5 (.i32 0),
        stateObjectHeap cur, env⟩ := by
  jvm_rfl

private theorem stateObjectImpl_recordReadIn_alreadySet
    (f : Nat) (cur reader : UInt32) (locs : Nat → JvmVal LrsmExt) (env : LrsmEnv)
    (hbit : ((cur &&& reader) == 0) = false) :
    Jvm.runJvmResFast lrsmHooks (f + 5)
      StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog 14
      (StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog.drop 14)
      ⟨14, [.i32 (cur &&& reader)], locs, stateObjectHeap cur, env⟩ =
    some (.unit, ⟨19, [], locs, stateObjectHeap cur, env⟩) := by
  change Jvm.runJvmResFast lrsmHooks (f + 5) _ 14
    (.ifeq 17 :: StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog.drop 15) _ = _
  have hz : lrsmHooks.isZero? (.i32 (cur &&& reader)) = some false := by
    change some ((cur &&& reader) == 0) = some false; rw [hbit]
  rw [fast_step_ifeq_false rfl hz]
  jvm_rfl

private theorem stateObjectImpl_recordReadIn_casWin
    (f : Nat) (cur reader v2 v3 v4 v5 v6 : UInt32)
    (hbit : ((cur &&& reader) == 0) = true) :
    let locs14 :=
      setLocal
        (setLocal
          (setLocal
            (setLocal (stateRecordLocals reader v2 v3 v4 v5 v6) 2 (.i32 cur))
            3 (.i32 cur))
          4 (.i32 reader))
        5 (.i32 0)
    (Jvm.runJvmResFast lrsmHooks (f + 21)
      StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog 14
      (StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog.drop 14)
      ⟨14, [.i32 (cur &&& reader)], locs14, stateObjectHeap cur, { atomicInterference := [] }⟩).map
        (fun p => (p.1, p.2.jvmHeap.readField? (.heapRef 1) "value")) =
    some (.unit, some (.i32 (cur ||| reader))) := by
  dsimp only
  change (Jvm.runJvmResFast lrsmHooks (f + 21) _ 14
    (.ifeq 17 :: StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog.drop 15) _).map _ = _
  have hz : lrsmHooks.isZero? (.i32 (cur &&& reader)) = some true := by
    change some ((cur &&& reader) == 0) = some true; rw [hbit]
  rw [fast_step_ifeq_true rfl hz]
  let locs35 :=
    setLocal
      (setLocal
        (setLocal
          (setLocal
            (setLocal (setLocal (setLocal (setLocal (stateRecordLocals reader v2 v3 v4 v5 v6)
              2 (.i32 cur)) 3 (.i32 cur)) 4 (.i32 reader)) 5 (.i32 0))
            4 (.i32 cur))
          5 (.i32 reader))
        6 (.i32 0))
      3 (.i32 (cur ||| reader))
  have h17_35 : ∀ g,
      Jvm.runJvmResFast lrsmHooks (g + 17)
        StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog 17
        (StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog.drop 17)
        ⟨17, [],
          setLocal (setLocal (setLocal (setLocal (stateRecordLocals reader v2 v3 v4 v5 v6) 2 (.i32 cur))
            3 (.i32 cur)) 4 (.i32 reader)) 5 (.i32 0),
          stateObjectHeap cur, { atomicInterference := [] }⟩ =
      Jvm.runJvmResFast lrsmHooks g
        StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog 35
        (StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog.drop 35)
        ⟨35, [.i32 (cur ||| reader), .i32 cur, .heapRef 1], locs35,
          stateObjectHeap cur, { atomicInterference := [] }⟩ := by
    intro g; jvm_rfl
  rw [h17_35 (f + 3)]
  change (Jvm.runJvmResFast lrsmHooks (f + 3) _ 35
    (.invokevirtual "androidx/compose/runtime/internal/AtomicInt" "compareAndSet" "(II)Z" ::
      StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog.drop 36) _).map _ = _
  let st36Ok : JvmState LrsmExt LrsmEnv :=
    ⟨36, [.i32 1], locs35, (stateObjectHeap cur).writeField 1 "value" (.i32 (cur ||| reader)),
      { atomicInterference := [] }⟩
  let st36Fail : JvmState LrsmExt LrsmEnv :=
    ⟨36, [.i32 0], locs35, stateObjectHeap cur, { atomicInterference := [] }⟩
  have hcas :
      Jvm.stepInstr lrsmHooks
        (.invokevirtual "androidx/compose/runtime/internal/AtomicInt" "compareAndSet" "(II)Z")
        ⟨35, [.i32 (cur ||| reader), .i32 cur, .heapRef 1], locs35,
          stateObjectHeap cur, { atomicInterference := [] }⟩ = .inl (some st36Ok) := by
    change (if cur == cur then Sum.inl (some st36Ok) else Sum.inl (some st36Fail)) = _
    simp only [beq_self_eq_true, ↓reduceIte]
  rw [fast_step_invokevirtual hcas rfl]
  jvm_rfl

private theorem stateObjectImpl_recordReadIn_casFail
    (f : Nat) (cur reader v2 v3 v4 v5 v6 w : UInt32) (rest : List UInt32)
    (hbit : ((cur &&& reader) == 0) = true) :
    let locs14 :=
      setLocal
        (setLocal
          (setLocal
            (setLocal (stateRecordLocals reader v2 v3 v4 v5 v6) 2 (.i32 cur))
            3 (.i32 cur))
          4 (.i32 reader))
        5 (.i32 0)
    Jvm.runJvmResFast lrsmHooks (f + 20)
      StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog 14
      (StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog.drop 14)
      ⟨14, [.i32 (cur &&& reader)], locs14, stateObjectHeap cur,
        { atomicInterference := w :: rest }⟩ =
    Jvm.runJvmResFast lrsmHooks f
      StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog 0
      StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog
      ⟨0, [], stateRecordLocals reader cur (cur ||| reader) cur reader 0,
        stateObjectHeap w, { atomicInterference := rest }⟩ := by
  dsimp only
  change Jvm.runJvmResFast lrsmHooks (f + 20) _ 14
    (.ifeq 17 :: StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog.drop 15) _ = _
  have hz : lrsmHooks.isZero? (.i32 (cur &&& reader)) = some true := by
    change some ((cur &&& reader) == 0) = some true; rw [hbit]
  rw [fast_step_ifeq_true rfl hz]
  have h17_0 :
      Jvm.runJvmResFast lrsmHooks (f + 19)
        StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog 17
        (StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog.drop 17)
        ⟨17, [],
          setLocal (setLocal (setLocal (setLocal (stateRecordLocals reader v2 v3 v4 v5 v6) 2 (.i32 cur))
            3 (.i32 cur)) 4 (.i32 reader)) 5 (.i32 0),
          stateObjectHeap cur, { atomicInterference := w :: rest }⟩ =
      Jvm.runJvmResFast lrsmHooks f
        StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog 0
        StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog
        ⟨0, [],
          setLocal
            (setLocal
              (setLocal
                (setLocal
                  (setLocal (setLocal (setLocal (setLocal (stateRecordLocals reader v2 v3 v4 v5 v6)
                    2 (.i32 cur)) 3 (.i32 cur)) 4 (.i32 reader)) 5 (.i32 0))
                  4 (.i32 cur))
                5 (.i32 reader))
              6 (.i32 0))
            3 (.i32 (cur ||| reader)),
          stateObjectHeap w, { atomicInterference := rest }⟩ := by
    jvm_rfl
  rw [h17_0]
  congr 1
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | n + 7 => rfl

/-- Fast-executor loop invariant for `StateObjectImpl.recordReadIn` across arbitrary finite CAS
contention traces `interference : List UInt32`. -/
private theorem stateObjectImpl_recordReadIn_fast_loop
    (interference : List UInt32) (cur reader v2 v3 v4 v5 v6 : UInt32) (extraFuel : Nat) :
    (Jvm.runJvmResFast lrsmHooks (40 * (interference.length + 1) + extraFuel)
      StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog 0
      StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog
      ⟨0, [], stateRecordLocals reader v2 v3 v4 v5 v6, stateObjectHeap cur,
        { atomicInterference := interference }⟩).map
        (fun p => (p.1, p.2.jvmHeap.readField? (.heapRef 1) "value")) =
      some (.unit, some (.i32 (stateRecordReadInModel cur reader interference))) := by
  induction interference generalizing cur v2 v3 v4 v5 v6 extraFuel with
  | nil =>
    have hf : 40 * (([] : List UInt32).length + 1) + extraFuel = (extraFuel + 26) + 14 := by
      dsimp only [List.length]; omega
    rw [hf, stateObjectImpl_recordReadIn_step0_14]
    dsimp [stateRecordReadInModel]
    cases hbit : ((cur &&& reader) == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hf2 : extraFuel + 26 = (extraFuel + 21) + 5 := by omega
      rw [hf2, stateObjectImpl_recordReadIn_alreadySet _ _ _ _ _ hbit]
      rfl
    · simp only [↓reduceIte]
      have hf2 : extraFuel + 26 = (extraFuel + 5) + 21 := by omega
      rw [hf2]
      exact stateObjectImpl_recordReadIn_casWin (extraFuel + 5) cur reader v2 v3 v4 v5 v6 hbit
  | cons w rest ih =>
    let remFuel := 40 * (rest.length + 1) + extraFuel
    have hf : 40 * ((w :: rest).length + 1) + extraFuel = (remFuel + 26) + 14 := by
      dsimp only [remFuel, List.length]; omega
    rw [hf, stateObjectImpl_recordReadIn_step0_14]
    dsimp [stateRecordReadInModel]
    cases hbit : ((cur &&& reader) == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hf2 : remFuel + 26 = (remFuel + 21) + 5 := by omega
      rw [hf2, stateObjectImpl_recordReadIn_alreadySet _ _ _ _ _ hbit]
      rfl
    · simp only [↓reduceIte]
      have hf2 : remFuel + 26 = (remFuel + 6) + 20 := by omega
      rw [hf2, stateObjectImpl_recordReadIn_casFail (remFuel + 6) cur reader v2 v3 v4 v5 v6 w rest hbit]
      have hf3 : remFuel + 6 = 40 * (rest.length + 1) + (extraFuel + 6) := by
        dsimp [remFuel]; omega
      rw [hf3]
      exact ih w cur (cur ||| reader) cur reader 0 (extraFuel + 6)

theorem stateObjectImpl_recordReadIn_equiv
    (cur reader : UInt32) (interference : List UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lrsmHooks (40 * (interference.length + 1))
        StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog
        (lrsmInitState [(0, .heapRef 0), (1, .i32 reader)]
          (stateObjectHeap cur) { atomicInterference := interference }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" =
        some (.i32 (stateRecordReadInModel cur reader interference)) := by
  refine Jvm.runJvmRes_exists_of_proj lrsmHooks (40 * (interference.length + 1))
    StateObjectImpl_recordReadIn_h_f27i8_androidx_compose_runtime_runtime_prog _ (.unit)
    (fun s => s.jvmHeap.readField? (.heapRef 1) "value")
    (some (.i32 (stateRecordReadInModel cur reader interference))) rfl ?_
  have hLocs :
      (lrsmInitState [(0, .heapRef 0), (1, .i32 reader)]
        (stateObjectHeap cur) { atomicInterference := interference }).locals =
      stateRecordLocals reader 0 0 0 0 0 := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | n + 7 => rfl
  have hSt :
      lrsmInitState [(0, .heapRef 0), (1, .i32 reader)]
        (stateObjectHeap cur) { atomicInterference := interference } =
      ⟨0, [], stateRecordLocals reader 0 0 0 0 0, stateObjectHeap cur,
        { atomicInterference := interference }⟩ := by
    dsimp only [lrsmInitState, initJvmState]
    congr 1
  rw [hSt]
  have h := stateObjectImpl_recordReadIn_fast_loop interference cur reader 0 0 0 0 0 0
  simpa only [Nat.add_zero] using h

/-! ### 2.7 `kotlinx.coroutines.sync.MutexKt` (8 progs, 3 with companion `*_handlers`) -/

theorem mutexKt_factory_and_symbols_equiv (locked : Bool) (useDefault : Bool) :
    let lockedInt : UInt32 := if locked then 1 else 0
    let mask : UInt32 := if useDefault then 1 else 0
    let expectedDefaultLocked : Bool := if useDefault then false else locked
    let symHeap : JvmHeap LrsmExt :=
      (({} : JvmHeap LrsmExt).setStatic "kotlinx/coroutines/sync/MutexKt" "NO_OWNER" (.heapRef 0))
        |>.setStatic "kotlinx/coroutines/sync/MutexKt" "ON_LOCK_ALREADY_LOCKED_BY_OWNER" (.heapRef 1)
    (∃ endSt, Jvm.runJvmRes lrsmHooks 10 MutexKt_Mutex_prog
      (lrsmInitState [(0, .i32 lockedInt)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "locked" = some (.bool locked)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 14 MutexKt_Mutex_default_prog
      (lrsmInitState [(0, .i32 lockedInt), (1, .i32 mask), (2, .null)]) =
      some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "locked" = some (.bool expectedDefaultLocked)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 6 MutexKt_access_getNO_OWNER_p_prog
      (lrsmInitState [] symHeap) = some (.heapRef 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 6 MutexKt_access_getON_LOCK_ALREADY_LOCKED_BY_OWNER_p_prog
      (lrsmInitState [] symHeap) = some (.heapRef 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes lrsmHooks 18 MutexKt_clinit_prog
      (lrsmInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "kotlinx/coroutines/sync/MutexKt" "NO_OWNER" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "symbol" = some (.str "NO_OWNER") ∧
      endSt.jvmHeap.getStatic? "kotlinx/coroutines/sync/MutexKt" "ON_LOCK_ALREADY_LOCKED_BY_OWNER" =
        some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "symbol" = some (.str "ALREADY_LOCKED_BY_OWNER")) := by
  cases locked <;> cases useDefault <;> jvm_prove

/-- Throw hook simulating an exception `ex` raised during `Function0.invoke()` inside `withLock`. -/
def lrsmActionThrowHook (ex : JvmVal LrsmExt) : JvmThrowHook LrsmExt LrsmEnv :=
  fun st instr =>
    match instr with
    | .invokeinterface "kotlin/jvm/functions/Function0" "invoke" "()Ljava/lang/Object;" =>
      some (ex, st.jvmHeap, st.heap)
    | _ => none

/-- Normal return of `MutexKt.withLock$$forInline`: acquires lock, invokes action, unlocks in
`finally`, and returns the action's result. -/
theorem mutexKt_withLock_forInline_normal_equiv
    (mid fnId contId : Nat) (owner retVal : Option LrsmObj) :
    let env : LrsmEnv := { fn0Result := fun _ => lrsmOptVal retVal }
    let oid := owner.map LrsmObj.id
    ∃ endSt,
      Jvm.runJvmResWithHandlers lrsmHooks MutexKt_withLock__forInline_handlers
        (fun _ _ => none) 40 MutexKt_withLock__forInline_prog
        (lrsmInitState
          [(0, .ext (.mutex mid)), (1, lrsmOptVal owner),
           (2, .ext (.fn0 fnId)), (3, .ext (.continuation contId))] {} env) =
        some (.returned (lrsmOptVal retVal), endSt) ∧
      endSt.heap.mutexEvents = [.locked mid oid, .unlocked mid oid] := by
  cases owner <;> jvm_prove

/-- Exception `finally` path of `MutexKt.withLock$$forInline`: if `action.invoke()` throws `ex`,
the exception table catches it, unlocks the mutex in `finally`, and rethrows `ex`. -/
theorem mutexKt_withLock_forInline_throw_finally_equiv
    (mid fnId contId exId : Nat) (exHash : UInt32) (exStr : String) (owner : Option LrsmObj) :
    let ex : JvmVal LrsmExt := .ext (.throwable exId exHash exStr)
    let oid := owner.map LrsmObj.id
    ∃ endSt,
      Jvm.runJvmResWithHandlers lrsmHooks MutexKt_withLock__forInline_handlers
        (lrsmActionThrowHook ex) 40 MutexKt_withLock__forInline_prog
        (lrsmInitState
          [(0, .ext (.mutex mid)), (1, lrsmOptVal owner),
           (2, .ext (.fn0 fnId)), (3, .ext (.continuation contId))]) =
        some (.thrown ex, endSt) ∧
      endSt.heap.mutexEvents = [.locked mid oid, .unlocked mid oid] := by
  cases owner <;> jvm_prove

/-- Normal return of `MutexKt.withLock$default`: defaults `owner` to `null` when `(mask & 1) ≠ 0`,
acquires lock, invokes action, unlocks in `finally`, and returns the action's result. -/
theorem mutexKt_withLock_default_normal_equiv
    (mid fnId contId : Nat) (owner retVal : Option LrsmObj) (useDefaultOwner : Bool) :
    let env : LrsmEnv := { fn0Result := fun _ => lrsmOptVal retVal }
    let mask : UInt32 := if useDefaultOwner then 1 else 0
    let actualOid := if useDefaultOwner then none else owner.map LrsmObj.id
    ∃ endSt,
      Jvm.runJvmResWithHandlers lrsmHooks MutexKt_withLock_default_handlers
        (fun _ _ => none) 45 MutexKt_withLock_default_prog
        (lrsmInitState
          [(0, .ext (.mutex mid)), (1, lrsmOptVal owner), (2, .ext (.fn0 fnId)),
           (3, .ext (.continuation contId)), (4, .i32 mask), (5, .null)] {} env) =
        some (.returned (lrsmOptVal retVal), endSt) ∧
      endSt.heap.mutexEvents = [.locked mid actualOid, .unlocked mid actualOid] := by
  cases useDefaultOwner <;> cases owner <;> jvm_prove

/-- Exception `finally` path of `MutexKt.withLock$default`: unlocks with the resolved `owner` and
rethrows `ex`. -/
theorem mutexKt_withLock_default_throw_finally_equiv
    (mid fnId contId exId : Nat) (exHash : UInt32) (exStr : String)
    (owner : Option LrsmObj) (useDefaultOwner : Bool) :
    let ex : JvmVal LrsmExt := .ext (.throwable exId exHash exStr)
    let mask : UInt32 := if useDefaultOwner then 1 else 0
    let actualOid := if useDefaultOwner then none else owner.map LrsmObj.id
    ∃ endSt,
      Jvm.runJvmResWithHandlers lrsmHooks MutexKt_withLock_default_handlers
        (lrsmActionThrowHook ex) 45 MutexKt_withLock_default_prog
        (lrsmInitState
          [(0, .ext (.mutex mid)), (1, lrsmOptVal owner), (2, .ext (.fn0 fnId)),
           (3, .ext (.continuation contId)), (4, .i32 mask), (5, .null)]) =
        some (.thrown ex, endSt) ∧
      endSt.heap.mutexEvents = [.locked mid actualOid, .unlocked mid actualOid] := by
  cases useDefaultOwner <;> cases owner <;> jvm_prove

/-- Synchronous normal return of `MutexKt.withLock`: creates continuation frame, acquires lock
without suspending, runs `action()`, unlocks in `finally`, and returns the action's result. -/
theorem mutexKt_withLock_sync_normal_equiv
    (mid fnId contId : Nat) (owner retVal : Option LrsmObj) :
    let env : LrsmEnv :=
      { fn0Result := fun _ => lrsmOptVal retVal, mutexLockSuspends := false }
    let oid := owner.map LrsmObj.id
    ∃ endSt,
      Jvm.runJvmResWithHandlers lrsmHooks MutexKt_withLock_handlers
        (fun _ _ => none) 80 MutexKt_withLock_prog
        (lrsmInitState
          [(0, .ext (.mutex mid)), (1, lrsmOptVal owner),
           (2, .ext (.fn0 fnId)), (3, .ext (.continuation contId))] {} env) =
        some (.returned (lrsmOptVal retVal), endSt) ∧
      endSt.heap.mutexEvents = [.locked mid oid, .unlocked mid oid] := by
  cases owner <;> jvm_prove

/-- Synchronous exception `finally` path of `MutexKt.withLock`: when `action()` throws `ex`, the
companion handler table routes to the `finally` block, unlocks the mutex, and rethrows `ex`. -/
theorem mutexKt_withLock_sync_throw_finally_equiv
    (mid fnId contId exId : Nat) (exHash : UInt32) (exStr : String) (owner : Option LrsmObj) :
    let ex : JvmVal LrsmExt := .ext (.throwable exId exHash exStr)
    let env : LrsmEnv := { mutexLockSuspends := false }
    let oid := owner.map LrsmObj.id
    ∃ endSt,
      Jvm.runJvmResWithHandlers lrsmHooks MutexKt_withLock_handlers
        (lrsmActionThrowHook ex) 80 MutexKt_withLock_prog
        (lrsmInitState
          [(0, .ext (.mutex mid)), (1, lrsmOptVal owner),
           (2, .ext (.fn0 fnId)), (3, .ext (.continuation contId))] {} env) =
        some (.thrown ex, endSt) ∧
      endSt.heap.mutexEvents = [.locked mid oid, .unlocked mid oid] := by
  cases owner <;> jvm_prove

/-- Suspension path of `MutexKt.withLock`: when `mutex.lock` returns `COROUTINE_SUSPENDED`, saves
`L$0`/`L$1`/`L$2`/`label = 1` in the `MutexKt$withLock$1` continuation and returns
`COROUTINE_SUSPENDED`. -/
theorem mutexKt_withLock_suspend_equiv
    (mid fnId contId : Nat) (owner : Option LrsmObj) :
    let env : LrsmEnv := { mutexLockSuspends := true }
    ∃ endSt,
      Jvm.runJvmResWithHandlers lrsmHooks MutexKt_withLock_handlers
        (fun _ _ => none) 80 MutexKt_withLock_prog
        (lrsmInitState
          [(0, .ext (.mutex mid)), (1, lrsmOptVal owner),
           (2, .ext (.fn0 fnId)), (3, .ext (.continuation contId))] {} env) =
        some (.returned (.ext .coroutineSuspended), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$0" = some (.ext (.mutex mid)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$1" = some (lrsmOptVal owner) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$2" = some (.ext (.fn0 fnId)) := by
  jvm_prove

/-- Resumption normal path of `MutexKt.withLock` (`label = 0x80000001`): restores spilled locals,
invokes `action()`, unlocks mutex in `finally`, and returns the result. -/
theorem mutexKt_withLock_resume_normal_equiv
    (mid fnId contId : Nat) (owner retVal : Option LrsmObj) :
    let env : LrsmEnv := { fn0Result := fun _ => lrsmOptVal retVal }
    let oid := owner.map LrsmObj.id
    let resumeHeap := lrsmSingleHeap "kotlinx/coroutines/sync/MutexKt$withLock$1" [
      ("completion", .ext (.continuation contId)),
      ("result", .ext .kotlinUnit),
      ("label", .i32 2147483649),
      ("L$0", .ext (.mutex mid)),
      ("L$1", lrsmOptVal owner),
      ("L$2", .ext (.fn0 fnId)),
      ("I$0", .i32 0)]
    ∃ endSt,
      Jvm.runJvmResWithHandlers lrsmHooks MutexKt_withLock_handlers
        (fun _ _ => none) 80 MutexKt_withLock_prog
        (lrsmInitState [(0, .null), (1, .null), (2, .null), (3, .heapRef 0)] resumeHeap env) =
        some (.returned (lrsmOptVal retVal), endSt) ∧
      endSt.heap.mutexEvents = [.unlocked mid oid] := by
  cases owner <;> jvm_prove

/-- Resumption exception `finally` path of `MutexKt.withLock` (`label = 0x80000001`): when
`action()` throws `ex` after resumption, unlocks mutex in `finally` and rethrows `ex`. -/
theorem mutexKt_withLock_resume_throw_finally_equiv
    (mid fnId contId exId : Nat) (exHash : UInt32) (exStr : String) (owner : Option LrsmObj) :
    let ex : JvmVal LrsmExt := .ext (.throwable exId exHash exStr)
    let oid := owner.map LrsmObj.id
    let resumeHeap := lrsmSingleHeap "kotlinx/coroutines/sync/MutexKt$withLock$1" [
      ("completion", .ext (.continuation contId)),
      ("result", .ext .kotlinUnit),
      ("label", .i32 2147483649),
      ("L$0", .ext (.mutex mid)),
      ("L$1", lrsmOptVal owner),
      ("L$2", .ext (.fn0 fnId)),
      ("I$0", .i32 0)]
    ∃ endSt,
      Jvm.runJvmResWithHandlers lrsmHooks MutexKt_withLock_handlers
        (lrsmActionThrowHook ex) 80 MutexKt_withLock_prog
        (lrsmInitState [(0, .null), (1, .null), (2, .null), (3, .heapRef 0)] resumeHeap) =
        some (.thrown ex, endSt) ∧
      endSt.heap.mutexEvents = [.unlocked mid oid] := by
  cases owner <;> jvm_prove

/-- Invalid coroutine state (`label = 0x80000002`) in `MutexKt.withLock` throws
`IllegalStateException("call to 'resume' before 'invoke' with coroutine")`. -/
theorem mutexKt_withLock_invalidLabel_throws (contId : Nat) :
    let badHeap := lrsmSingleHeap "kotlinx/coroutines/sync/MutexKt$withLock$1" [
      ("completion", .ext (.continuation contId)),
      ("result", .ext .kotlinUnit),
      ("label", .i32 2147483650),
      ("L$0", .null), ("L$1", .null), ("L$2", .null), ("I$0", .i32 0)]
    ∃ endSt,
      Jvm.runJvmResWithHandlers lrsmHooks MutexKt_withLock_handlers
        (fun _ _ => none) 50 MutexKt_withLock_prog
        (lrsmInitState [(0, .null), (1, .null), (2, .null), (3, .heapRef 0)] badHeap) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "detailMessage" =
        some (.str "call to 'resume' before 'invoke' with coroutine") := by
  jvm_prove

end ExternalDeps.KotlinJvmVerification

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

import Jvm.Proofs
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.JvmVerification
open ExternalDeps.KotlinJvmBytecode

/-!
# Kotlin Unsigned & Comparisons JVM Bytecode Equivalence

Proves symbolic JVM bytecode equivalence for all 185 lifted methods in Wave 8A Slice 3:
- `kotlin/UInt` (67 methods)
- `kotlin/ULong` (67 methods)
- `kotlin/UnsignedKt` (20 methods)
- `kotlin/comparisons/ComparisonsKt` & `ComparisonsKt__ComparisonsKt` (31 methods)
-/

/-! ### Pure Mathematical Specifications -/

/-- Unsigned 32-bit comparison returning JVM `compare` tri-state (`-1`, `0`, `1`). -/
def uintCompareSpec (a b : UInt32) : UInt32 :=
  if a == b then 0 else if a < b then 4294967295 else 1

/-- Unsigned 64-bit comparison returning JVM `compare` tri-state (`-1`, `0`, `1`). -/
def ulongCompareSpec (a b : UInt64) : UInt32 :=
  if a == b then 0 else if a < b then 4294967295 else 1

/-- Signed 64-bit comparison returning JVM `compare` tri-state (`-1`, `0`, `1`). -/
def longCompareSpec (a b : UInt64) : UInt32 :=
  if a == b then 0 else if a.toBitVec.slt b.toBitVec then 4294967295 else 1

/-- Kotlin `UnsignedKt.uintToDouble(Int): Double` formula. -/
def uintToDoubleSpec (a : UInt32) : Float :=
  Jvm.i32ToFloat (a &&& 2147483647) +
    Jvm.i32ToFloat ((a >>> ((31 : UInt32) &&& 31)) <<< ((30 : UInt32) &&& 31)) * Jvm.i32ToFloat 2

/-- Kotlin `UnsignedKt.ulongToDouble(Long): Double` formula. -/
def ulongToDoubleSpec (a : UInt64) : Float :=
  Jvm.i64ToFloat (a >>> ((11 : UInt32) &&& 63).toUInt64) * Jvm.i32ToFloat 2048 +
    Jvm.i64ToFloat (a &&& 2047)

/-- IEEE-754 double constants used by Kotlin `doubleToUInt` and `doubleToULong`. -/
def dblUIntMax : Float := Float.ofBits 4751297606873776128
def dblIntMax : Float := Float.ofBits 4746794007244308480
def dblULongMax : Float := Float.ofBits 4895412794951729152
def dblLongSignBit : Float := Float.ofBits 4890909195324358656

/-- Kotlin `UnsignedKt.doubleToUInt(Double): UInt` specification. -/
def doubleToUIntSpec (d : Float) : UInt32 :=
  if d.isNaN then 0
  else if !(0#32).slt (if d < 0.0 then (4294967295 : UInt32) else if d == 0.0 then 0 else 1).toBitVec then 0
  else if !(if dblUIntMax < d then (1 : UInt32) else if d == dblUIntMax then 0 else 4294967295).toBitVec.slt 0#32 then
    4294967295
  else if !(0#32).slt (if d < dblIntMax then (4294967295 : UInt32) else if d == dblIntMax then 0 else 1).toBitVec then
    Jvm.floatToI32 d
  else
    Jvm.floatToI32 (d - Jvm.i32ToFloat 2147483647) + 2147483647

/-- Kotlin `UnsignedKt.doubleToULong(Double): ULong` specification. -/
def doubleToULongSpec (d : Float) : UInt64 :=
  if d.isNaN then 0
  else if !(0#32).slt (if d < 0.0 then (4294967295 : UInt32) else if d == 0.0 then 0 else 1).toBitVec then 0
  else if !(if dblULongMax < d then (1 : UInt32) else if d == dblULongMax then 0 else 4294967295).toBitVec.slt 0#32 then
    18446744073709551615
  else if !(0#32).sle
      (if d < dblLongSignBit then (4294967295 : UInt32) else if d == dblLongSignBit then 0 else 1).toBitVec then
    Jvm.floatToI64 d
  else
    Jvm.floatToI64 (d - dblLongSignBit) + 9223372036854775808

/-- Single radix digit (`0`-`9`, `a`-`z`) for `java.lang.Long.toString(long, int)`. -/
def radixDigitChar (d : Nat) : Char :=
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- Base-`radix` natural number formatting for `radix ≥ 2`. -/
def natToRadixStringAux (radix : Nat) (hr : 2 ≤ radix) : Nat → String
  | n =>
    if h : n < radix then
      String.singleton (radixDigitChar n)
    else
      have : n / radix < n := Nat.div_lt_self (by omega) (by omega)
      natToRadixStringAux radix hr (n / radix) ++ String.singleton (radixDigitChar (n % radix))

/-- Unsigned 64-bit radix formatting (`UnsignedKt.ulongToString(v, radix)`). -/
def ulongToRadixString (v : UInt64) (radix : UInt32) : String :=
  if h : 2 ≤ radix.toNat then natToRadixStringAux radix.toNat h v.toNat else ""

/-- Signed 64-bit radix formatting (`java.lang.Long.toString(v, radix)`). -/
def longToRadixString (v : UInt64) (radix : UInt32) : String :=
  if h : 2 ≤ radix.toNat then
    if v.toBitVec.slt 0#64 then
      "-" ++ natToRadixStringAux radix.toNat h (2 ^ 64 - v.toNat)
    else
      natToRadixStringAux radix.toNat h v.toNat
  else ""

/-- Narrowing `i2b` semantics (`Int -> Byte -> Int`). -/
def jvmI2B (v : UInt32) : UInt32 :=
  UInt32.ofBitVec ((v.toBitVec.setWidth 8).signExtend 32)

/-- Narrowing `i2s` semantics (`Int -> Short -> Int`). -/
def jvmI2S (v : UInt32) : UInt32 :=
  UInt32.ofBitVec ((v.toBitVec.setWidth 16).signExtend 32)

/-! ### Domain Extension, Environment, and JVM Hooks -/

/-- Domain extension values for Unsigned & Comparisons JVM verification. -/
inductive UacExt where
  | naturalOrder
  | reverseOrder
  | comparable (id : Nat)
  | comparator (id : Nat)
  | fn1 (id : Nat)
  | fn2 (id : Nat)
  | obj (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Structural equality on `UacExt`. -/
def uacBeqExt : UacExt → UacExt → Bool
  | .naturalOrder, .naturalOrder => true
  | .reverseOrder, .reverseOrder => true
  | .comparable a, .comparable b => a == b
  | .comparator a, .comparator b => a == b
  | .fn1 a, .fn1 b => a == b
  | .fn2 a, .fn2 b => a == b
  | .obj a, .obj b => a == b
  | _, _ => false

/-- Lift a nullable comparable ID into `JvmVal UacExt`. -/
def uacComparableOptVal : Option Nat → Jvm.JvmVal UacExt
  | none => .null
  | some id => .ext (.comparable id)

/-- Lift a nullable arbitrary object ID into `JvmVal UacExt`. -/
def uacObjOptVal : Option Nat → Jvm.JvmVal UacExt
  | none => .null
  | some id => .ext (.obj id)

/-- Callback semantics environment for `Comparable`, `Comparator`, and `Function1`. -/
structure UacEnv where
  compareToFn : Nat → Nat → UInt32 := fun _ _ => 0
  comparatorFn : Nat → Jvm.JvmVal UacExt → Jvm.JvmVal UacExt → UInt32 := fun _ _ _ => 0
  selectorFn : Nat → Jvm.JvmVal UacExt → Jvm.JvmVal UacExt := fun _ _ => .null

/-- Pure Kotlin `compareValues(a, b)` specification on nullable `Comparable` IDs. -/
def compareValuesOptSpec (cmp : Nat → Nat → UInt32) : Option Nat → Option Nat → UInt32
  | none, none => 0
  | none, some _ => 4294967295
  | some _, none => 1
  | some a, some b => cmp a b

/-- Pure `compareValues` on `JvmVal UacExt`. -/
def compareValuesValSpec (env : UacEnv) (a b : Jvm.JvmVal UacExt) : Option UInt32 :=
  match a, b with
  | .null, .null => some 0
  | .null, .ext (.comparable _) => some 4294967295
  | .ext (.comparable _), .null => some 1
  | .ext (.comparable ca), .ext (.comparable cb) => some (env.compareToFn ca cb)
  | _, _ => none

/-- Pure `compareValuesBy` over a list of `Function1` selector IDs. -/
def compareValuesByIdsSpec (cmp : Nat → Nat → UInt32)
    (sel : Nat → Jvm.JvmVal UacExt → Option Nat)
    (a b : Jvm.JvmVal UacExt) : List Nat → UInt32
  | [] => 0
  | fid :: rest =>
    let d := compareValuesOptSpec cmp (sel fid a) (sel fid b)
    if d != 0 then d else compareValuesByIdsSpec cmp sel a b rest

/-- Pure `compareValuesBy` over a list of `JvmVal UacExt` selectors (for static-call hook). -/
def compareValuesByValsSpec (env : UacEnv) (a b : Jvm.JvmVal UacExt) :
    List (Jvm.JvmVal UacExt) → Option UInt32
  | [] => some 0
  | .ext (.fn1 fid) :: rest =>
    match compareValuesValSpec env (env.selectorFn fid a) (env.selectorFn fid b) with
    | some d => if d != 0 then some d else compareValuesByValsSpec env a b rest
    | none => none
  | _ :: _ => none

private def uacIsInstance (h : Jvm.JvmHeap UacExt) (cls : String) (v : Jvm.JvmVal UacExt) : Bool :=
  match v with
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance objCls _) => objCls == cls
    | _ => false
  | _ => false

private def uacReadUIntData (h : Jvm.JvmHeap UacExt) (v : Jvm.JvmVal UacExt) : Option UInt32 :=
  match v with
  | .boxedUInt x => some x
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance "kotlin/UInt" fields) =>
      match (fields.find? (fun (f, _) => f == "data")).map Prod.snd with
      | some (.i32 x) => some x
      | _ => none
    | _ => none
  | _ => none

private def uacReadULongData (h : Jvm.JvmHeap UacExt) (v : Jvm.JvmVal UacExt) : Option UInt64 :=
  match v with
  | .boxedULong x => some x
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance "kotlin/ULong" fields) =>
      match (fields.find? (fun (f, _) => f == "data")).map Prod.snd with
      | some (.i64 x) => some x
      | _ => none
    | _ => none
  | _ => none

private def uacEqualsUIntVal (h : Jvm.JvmHeap UacExt) (a : UInt32) (other : Jvm.JvmVal UacExt) :
    Option UInt32 :=
  match other with
  | .null => some 0
  | .boxedUInt b => some (if a == b then 1 else 0)
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance "kotlin/UInt" fields) =>
      match (fields.find? (fun (f, _) => f == "data")).map Prod.snd with
      | some (.i32 b) => some (if a == b then 1 else 0)
      | _ => none
    | some _ => some 0
    | none => none
  | .ext _ | .str _ | .boxedInt _ | .boxedLong _ | .boxedBool _ | .boxedByte _
  | .boxedUByte _ | .boxedULong _ | .pair _ _ | .classRef _ | .strArr _ => some 0
  | _ => none

private def uacEqualsULongVal (h : Jvm.JvmHeap UacExt) (a : UInt64) (other : Jvm.JvmVal UacExt) :
    Option UInt32 :=
  match other with
  | .null => some 0
  | .boxedULong b => some (if a == b then 1 else 0)
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance "kotlin/ULong" fields) =>
      match (fields.find? (fun (f, _) => f == "data")).map Prod.snd with
      | some (.i64 b) => some (if a == b then 1 else 0)
      | _ => none
    | some _ => some 0
    | none => none
  | .ext _ | .str _ | .boxedInt _ | .boxedLong _ | .boxedBool _ | .boxedByte _
  | .boxedUByte _ | .boxedUInt _ | .pair _ _ | .classRef _ | .strArr _ => some 0
  | _ => none

/-- Initial JVM state builder for Unsigned & Comparisons verification. -/
def uacInitState (slots : List (Nat × Jvm.JvmVal UacExt))
    (jvmHeap : Jvm.JvmHeap UacExt := {})
    (env : UacEnv := {}) : Jvm.JvmState UacExt UacEnv :=
  Jvm.initJvmState slots (.i32 0) env jvmHeap

private def uacCheckInstanceOfExt (cls : String) (v : Jvm.JvmVal UacExt) : Bool :=
  match v with
  | .ext .naturalOrder =>
    cls == "java/lang/Object" || cls == "java/util/Comparator" ||
      cls == "kotlin/comparisons/NaturalOrderComparator"
  | .ext .reverseOrder =>
    cls == "java/lang/Object" || cls == "java/util/Comparator" ||
      cls == "kotlin/comparisons/ReverseOrderComparator"
  | .ext (.comparable _) =>
    cls == "java/lang/Object" || cls == "java/lang/Comparable"
  | .ext (.comparator _) =>
    cls == "java/lang/Object" || cls == "java/util/Comparator"
  | .ext (.fn1 _) =>
    cls == "java/lang/Object" || cls == "kotlin/jvm/functions/Function1"
  | .ext (.fn2 _) =>
    cls == "java/lang/Object" || cls == "kotlin/jvm/functions/Function2"
  | .ext (.obj _) =>
    cls == "java/lang/Object"
  | .boxedUInt _ =>
    cls == "java/lang/Object" || cls == "kotlin/UInt" || cls == "java/lang/Comparable"
  | .boxedULong _ =>
    cls == "java/lang/Object" || cls == "kotlin/ULong" || cls == "java/lang/Comparable"
  | _ => false

/-- Self-contained JVM hooks for `UInt`, `ULong`, `UnsignedKt`, and `ComparisonsKt`. -/
def uacHooks : Jvm.JvmHooks UacExt UacEnv where
  beqExt := uacBeqExt
  isSubtypeOf subCls supCls :=
    match subCls, supCls with
    | "kotlin/UInt", "java/lang/Comparable" => true
    | "kotlin/ULong", "java/lang/Comparable" => true
    | "kotlin/comparisons/ComparisonsKt", "kotlin/comparisons/ComparisonsKt___ComparisonsKt" => true
    | "kotlin/comparisons/ComparisonsKt___ComparisonsKt",
        "kotlin/comparisons/ComparisonsKt__ComparisonsKt" => true
    | "kotlin/comparisons/ComparisonsKt",
        "kotlin/comparisons/ComparisonsKt__ComparisonsKt" => true
    | "kotlin/comparisons/ReversedComparator", "java/util/Comparator" => true
    | "kotlin/comparisons/CompareByLambda", "java/util/Comparator" => true
    | "kotlin/comparisons/ThenLambda", "java/util/Comparator" => true
    | "kotlin/comparisons/ThenDescendingLambda", "java/util/Comparator" => true
    | "kotlin/comparisons/NullsFirstLambda", "java/util/Comparator" => true
    | "kotlin/comparisons/NullsLastLambda", "java/util/Comparator" => true
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$compareBy$2", "java/util/Comparator" => true
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$compareBy$3", "java/util/Comparator" => true
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$compareByDescending$1",
        "java/util/Comparator" => true
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$compareByDescending$2",
        "java/util/Comparator" => true
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$thenBy$1", "java/util/Comparator" => true
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$thenBy$2", "java/util/Comparator" => true
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$thenByDescending$1",
        "java/util/Comparator" => true
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$thenByDescending$2",
        "java/util/Comparator" => true
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$thenComparator$1",
        "java/util/Comparator" => true
    | "java/lang/IllegalArgumentException", "java/lang/RuntimeException" => true
    | "java/lang/IllegalArgumentException", "java/lang/Exception" => true
    | "java/lang/IllegalArgumentException", "java/lang/Throwable" => true
    | "java/lang/RuntimeException", "java/lang/Exception" => true
    | "java/lang/RuntimeException", "java/lang/Throwable" => true
    | "java/lang/Exception", "java/lang/Throwable" => true
    | _, _ => Jvm.defaultIsSubtypeOf subCls supCls
  checkInstanceOf cls v := uacCheckInstanceOfExt cls v
  checkCast cls v := if uacCheckInstanceOfExt cls v then some v else none
  resolveStatic _st cls field desc :=
    match cls, field, desc with
    | "kotlin/comparisons/NaturalOrderComparator", "INSTANCE",
        "Lkotlin/comparisons/NaturalOrderComparator;" => some (.ext .naturalOrder)
    | "kotlin/comparisons/ReverseOrderComparator", "INSTANCE",
        "Lkotlin/comparisons/ReverseOrderComparator;" => some (.ext .reverseOrder)
    | _, _, _ => none
  stepNewClass st cls :=
    match cls with
    | "kotlin/UInt" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("data", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/UInt$Companion" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/ULong" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("data", .i64 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/ULong$Companion" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/ranges/UIntRange" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("first", .i32 0), ("last", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/ranges/ULongRange" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("first", .i64 0), ("last", .i64 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "java/lang/IllegalArgumentException" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("detailMessage", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/comparisons/ReversedComparator" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("comparator", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$compareBy$2"
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$compareByDescending$1" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("$selector", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$compareBy$3"
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$compareByDescending$2" =>
      let (addr, h') :=
        st.jvmHeap.allocFast (.instance cls [("$comparator", .null), ("$selector", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$thenBy$1" =>
      let (addr, h') :=
        st.jvmHeap.allocFast (.instance cls [("$this_thenBy", .null), ("$selector", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$thenBy$2" =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance cls [("$this_thenBy", .null), ("$comparator", .null), ("$selector", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$thenByDescending$1" =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance cls [("$this_thenByDescending", .null), ("$selector", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$thenByDescending$2" =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance cls [("$this_thenByDescending", .null), ("$comparator", .null), ("$selector", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$thenComparator$1" =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance cls [("$this_thenComparator", .null), ("$comparison", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | _ => .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  stepInvokeSpecial st cls method desc :=
    match cls with
    | "kotlin/UInt" =>
      match method, desc, st.stack with
      | "<init>", "(I)V", v :: .heapRef addr :: rest =>
        match v.asI32? with
        | some x =>
          if uacIsInstance st.jvmHeap "kotlin/UInt" (.heapRef addr) then
            let h' := st.jvmHeap.setFast addr (.instance "kotlin/UInt" [("data", .i32 x)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | none => .inr none
      | _, _, _ => .inr none
    | "kotlin/UInt$Companion" =>
      match method, desc, st.stack with
      | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
          _marker :: .heapRef addr :: rest =>
        if uacIsInstance st.jvmHeap "kotlin/UInt$Companion" (.heapRef addr) then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _, _, _ => .inr none
    | "kotlin/ULong" =>
      match method, desc, st.stack with
      | "<init>", "(J)V", v :: .heapRef addr :: rest =>
        match v.asI64? with
        | some x =>
          if uacIsInstance st.jvmHeap "kotlin/ULong" (.heapRef addr) then
            let h' := st.jvmHeap.setFast addr (.instance "kotlin/ULong" [("data", .i64 x)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | none => .inr none
      | _, _, _ => .inr none
    | "kotlin/ULong$Companion" =>
      match method, desc, st.stack with
      | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
          _marker :: .heapRef addr :: rest =>
        if uacIsInstance st.jvmHeap "kotlin/ULong$Companion" (.heapRef addr) then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _, _, _ => .inr none
    | "kotlin/ranges/UIntRange" =>
      match method, desc, st.stack with
      | "<init>", "(IILkotlin/jvm/internal/DefaultConstructorMarker;)V",
          _marker :: lastV :: firstV :: .heapRef addr :: rest =>
        match firstV.asI32?, lastV.asI32? with
        | some f, some l =>
          if uacIsInstance st.jvmHeap "kotlin/ranges/UIntRange" (.heapRef addr) then
            let h' := st.jvmHeap.setFast addr
              (.instance "kotlin/ranges/UIntRange" [("first", .i32 f), ("last", .i32 l)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _ => .inr none
      | _, _, _ => .inr none
    | "kotlin/ranges/ULongRange" =>
      match method, desc, st.stack with
      | "<init>", "(JJLkotlin/jvm/internal/DefaultConstructorMarker;)V",
          _marker :: lastV :: firstV :: .heapRef addr :: rest =>
        match firstV.asI64?, lastV.asI64? with
        | some f, some l =>
          if uacIsInstance st.jvmHeap "kotlin/ranges/ULongRange" (.heapRef addr) then
            let h' := st.jvmHeap.setFast addr
              (.instance "kotlin/ranges/ULongRange" [("first", .i64 f), ("last", .i64 l)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _ => .inr none
      | _, _, _ => .inr none
    | "java/lang/IllegalArgumentException" =>
      match method, desc, st.stack with
      | "<init>", "(Ljava/lang/String;)V", msg :: .heapRef addr :: rest =>
        if uacIsInstance st.jvmHeap "java/lang/IllegalArgumentException" (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr
            (.instance "java/lang/IllegalArgumentException" [("detailMessage", msg)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _, _, _ => .inr none
    | "kotlin/comparisons/ComparisonsKt___ComparisonsKt" =>
      match method, desc, st.stack with
      | "<init>", "()V", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "kotlin/comparisons/ReversedComparator" =>
      match method, desc, st.stack with
      | "<init>", "(Ljava/util/Comparator;)V", cmp :: .heapRef addr :: rest =>
        if uacIsInstance st.jvmHeap "kotlin/comparisons/ReversedComparator" (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr
            (.instance "kotlin/comparisons/ReversedComparator" [("comparator", cmp)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _, _, _ => .inr none
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$compareBy$2"
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$compareByDescending$1" =>
      match method, desc, st.stack with
      | "<init>", "(Lkotlin/jvm/functions/Function1;)V", sel :: .heapRef addr :: rest =>
        if uacIsInstance st.jvmHeap cls (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr (.instance cls [("$selector", sel)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _, _, _ => .inr none
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$compareBy$3"
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$compareByDescending$2" =>
      match method, desc, st.stack with
      | "<init>", "(Ljava/util/Comparator;Lkotlin/jvm/functions/Function1;)V",
          sel :: cmp :: .heapRef addr :: rest =>
        if uacIsInstance st.jvmHeap cls (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr (.instance cls [("$comparator", cmp), ("$selector", sel)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _, _, _ => .inr none
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$thenBy$1" =>
      match method, desc, st.stack with
      | "<init>", "(Ljava/util/Comparator;Lkotlin/jvm/functions/Function1;)V",
          sel :: base :: .heapRef addr :: rest =>
        if uacIsInstance st.jvmHeap cls (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr (.instance cls [("$this_thenBy", base), ("$selector", sel)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _, _, _ => .inr none
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$thenBy$2" =>
      match method, desc, st.stack with
      | "<init>", "(Ljava/util/Comparator;Ljava/util/Comparator;Lkotlin/jvm/functions/Function1;)V",
          sel :: cmp :: base :: .heapRef addr :: rest =>
        if uacIsInstance st.jvmHeap cls (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr
            (.instance cls [("$this_thenBy", base), ("$comparator", cmp), ("$selector", sel)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _, _, _ => .inr none
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$thenByDescending$1" =>
      match method, desc, st.stack with
      | "<init>", "(Ljava/util/Comparator;Lkotlin/jvm/functions/Function1;)V",
          sel :: base :: .heapRef addr :: rest =>
        if uacIsInstance st.jvmHeap cls (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr
            (.instance cls [("$this_thenByDescending", base), ("$selector", sel)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _, _, _ => .inr none
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$thenByDescending$2" =>
      match method, desc, st.stack with
      | "<init>", "(Ljava/util/Comparator;Ljava/util/Comparator;Lkotlin/jvm/functions/Function1;)V",
          sel :: cmp :: base :: .heapRef addr :: rest =>
        if uacIsInstance st.jvmHeap cls (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr
            (.instance cls [("$this_thenByDescending", base), ("$comparator", cmp), ("$selector", sel)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _, _, _ => .inr none
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt$thenComparator$1" =>
      match method, desc, st.stack with
      | "<init>", "(Ljava/util/Comparator;Lkotlin/jvm/functions/Function2;)V",
          cmpFn :: base :: .heapRef addr :: rest =>
        if uacIsInstance st.jvmHeap cls (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr
            (.instance cls [("$this_thenComparator", base), ("$comparison", cmpFn)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls with
    | "kotlin/UInt" =>
      match method, desc, st.stack with
      | "unbox-impl", "()I", recv :: rest =>
        match uacReadUIntData st.jvmHeap recv with
        | some x => .inl (some { st with pc := st.pc + 1, stack := .i32 x :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | "kotlin/ULong" =>
      match method, desc, st.stack with
      | "unbox-impl", "()J", recv :: rest =>
        match uacReadULongData st.jvmHeap recv with
        | some x => .inl (some { st with pc := st.pc + 1, stack := .i64 x :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | "kotlin/comparisons/ReversedComparator" =>
      match method, desc, st.stack with
      | "getComparator", "()Ljava/util/Comparator;", .heapRef addr :: rest =>
        match st.jvmHeap.objects.toList[addr]? with
        | some (.instance "kotlin/comparisons/ReversedComparator" fields) =>
          match (fields.find? (fun (f, _) => f == "comparator")).map Prod.snd with
          | some cmp => .inl (some { st with pc := st.pc + 1, stack := cmp :: rest })
          | none => .inr none
        | _ => .inr none
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls with
    | "java/lang/Long" =>
      match method, desc, st.stack with
      | "divideUnsigned", "(JJ)J", b :: a :: rest =>
        match a.asI64?, b.asI64? with
        | some va, some vb =>
          if vb == 0 then .inr none
          else .inl (some { st with pc := st.pc + 1, stack := .i64 (va / vb) :: rest })
        | _, _ => .inr none
      | "remainderUnsigned", "(JJ)J", b :: a :: rest =>
        match a.asI64?, b.asI64? with
        | some va, some vb =>
          if vb == 0 then .inr none
          else .inl (some { st with pc := st.pc + 1, stack := .i64 (va % vb) :: rest })
        | _, _ => .inr none
      | "toString", "(JI)Ljava/lang/String;", r :: v :: rest =>
        match v.asI64?, r.asI32? with
        | some vv, some vr =>
          if 2 ≤ vr.toNat && vr.toNat ≤ 36 then
            .inl (some { st with pc := st.pc + 1, stack := .str (longToRadixString vv vr) :: rest })
          else .inr none
        | _, _ => .inr none
      | _, _, _ => .inr none
    | "java/lang/String" =>
      match method, desc, st.stack with
      | "valueOf", "(J)Ljava/lang/String;", v :: rest =>
        match v.asI64? with
        | some vv => .inl (some { st with pc := st.pc + 1, stack := .str (Jvm.i64ToDecimalString vv) :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | "kotlin/UShort" =>
      match method, desc, st.stack with
      | "constructor-impl", "(S)S", v :: rest =>
        match v.asI32? with
        | some x => .inl (some { st with pc := st.pc + 1, stack := .i32 x :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | "kotlin/UInt" =>
      match method, desc, st.stack with
      | "equals-impl", "(ILjava/lang/Object;)Z", other :: a :: rest =>
        match a.asI32? with
        | some va =>
          match uacEqualsUIntVal st.jvmHeap va other with
          | some res => .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
          | none => .inr none
        | none => .inr none
      | "hashCode-impl", "(I)I", a :: rest =>
        match a.asI32? with
        | some va => .inl (some { st with pc := st.pc + 1, stack := .i32 va :: rest })
        | none => .inr none
      | "toString-impl", "(I)Ljava/lang/String;", a :: rest =>
        match a.asI32? with
        | some va =>
          .inl (some { st with pc := st.pc + 1, stack := .str (Jvm.i64ToDecimalString va.toUInt64) :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | "kotlin/ULong" =>
      match method, desc, st.stack with
      | "equals-impl", "(JLjava/lang/Object;)Z", other :: a :: rest =>
        match a.asI64? with
        | some va =>
          match uacEqualsULongVal st.jvmHeap va other with
          | some res => .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
          | none => .inr none
        | none => .inr none
      | "hashCode-impl", "(J)I", a :: rest =>
        match a.asI64? with
        | some va =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (va ^^^ (va >>> 32)).toUInt32 :: rest })
        | none => .inr none
      | "toString-impl", "(J)Ljava/lang/String;", a :: rest =>
        match a.asI64? with
        | some va =>
          .inl (some { st with pc := st.pc + 1, stack := .str (ulongToRadixString va 10) :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | "kotlin/UnsignedKt" =>
      match method, desc, st.stack with
      | "uintCompare", "(II)I", b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some va, some vb =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (uintCompareSpec va vb) :: rest })
        | _, _ => .inr none
      | "ulongCompare", "(JJ)I", b :: a :: rest =>
        match a.asI64?, b.asI64? with
        | some va, some vb =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (ulongCompareSpec va vb) :: rest })
        | _, _ => .inr none
      | "uintDivide-J1ME1BU", "(II)I", b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some va, some vb =>
          if vb == 0 then .inr none
          else .inl (some { st with pc := st.pc + 1, stack := .i32 (va / vb) :: rest })
        | _, _ => .inr none
      | "uintRemainder-J1ME1BU", "(II)I", b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some va, some vb =>
          if vb == 0 then .inr none
          else .inl (some { st with pc := st.pc + 1, stack := .i32 (va % vb) :: rest })
        | _, _ => .inr none
      | "ulongDivide-eb3DHEI", "(JJ)J", b :: a :: rest =>
        match a.asI64?, b.asI64? with
        | some va, some vb =>
          if vb == 0 then .inr none
          else .inl (some { st with pc := st.pc + 1, stack := .i64 (va / vb) :: rest })
        | _, _ => .inr none
      | "ulongRemainder-eb3DHEI", "(JJ)J", b :: a :: rest =>
        match a.asI64?, b.asI64? with
        | some va, some vb =>
          if vb == 0 then .inr none
          else .inl (some { st with pc := st.pc + 1, stack := .i64 (va % vb) :: rest })
        | _, _ => .inr none
      | "uintToDouble", "(I)D", a :: rest =>
        match a.asI32? with
        | some va => .inl (some { st with pc := st.pc + 1, stack := .f64 (uintToDoubleSpec va) :: rest })
        | none => .inr none
      | "ulongToDouble", "(J)D", a :: rest =>
        match a.asI64? with
        | some va => .inl (some { st with pc := st.pc + 1, stack := .f64 (ulongToDoubleSpec va) :: rest })
        | none => .inr none
      | "doubleToUInt", "(D)I", a :: rest =>
        match a.asF64? with
        | some va => .inl (some { st with pc := st.pc + 1, stack := .i32 (doubleToUIntSpec va) :: rest })
        | none => .inr none
      | "doubleToULong", "(D)J", a :: rest =>
        match a.asF64? with
        | some va => .inl (some { st with pc := st.pc + 1, stack := .i64 (doubleToULongSpec va) :: rest })
        | none => .inr none
      | "ulongToString", "(JI)Ljava/lang/String;", r :: v :: rest =>
        match v.asI64?, r.asI32? with
        | some vv, some vr =>
          if 2 ≤ vr.toNat && vr.toNat ≤ 36 then
            .inl (some { st with pc := st.pc + 1, stack := .str (ulongToRadixString vv vr) :: rest })
          else .inr none
        | _, _ => .inr none
      | _, _, _ => .inr none
    | "kotlin/jvm/internal/Intrinsics" =>
      match method, desc, st.stack with
      | "compare", "(JJ)I", b :: a :: rest =>
        match a.asI64?, b.asI64? with
        | some va, some vb =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (longCompareSpec va vb) :: rest })
        | _, _ => .inr none
      | _, _, _ => .inr none
    | "kotlin/ranges/URangesKt" =>
      match method, desc, st.stack with
      | "until-J1ME1BU", "(II)Lkotlin/ranges/UIntRange;", b :: a :: rest =>
        match a.asI32?, b.asI32? with
        | some va, some vb =>
          let (f, l) : UInt32 × UInt32 := if vb == 0 then (1, 0) else (va, vb - 1)
          let (addr, h') := st.jvmHeap.allocFast
            (.instance "kotlin/ranges/UIntRange" [("first", .i32 f), ("last", .i32 l)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        | _, _ => .inr none
      | "until-eb3DHEI", "(JJ)Lkotlin/ranges/ULongRange;", b :: a :: rest =>
        match a.asI64?, b.asI64? with
        | some va, some vb =>
          let (f, l) : UInt64 × UInt64 := if vb == 0 then (1, 0) else (va, vb - 1)
          let (addr, h') := st.jvmHeap.allocFast
            (.instance "kotlin/ranges/ULongRange" [("first", .i64 f), ("last", .i64 l)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        | _, _ => .inr none
      | _, _, _ => .inr none
    | "kotlin/text/CharsKt" =>
      match method, desc, st.stack with
      | "checkRadix", "(I)I", r :: rest =>
        match r.asI32? with
        | some vr =>
          if 2 ≤ vr.toNat && vr.toNat ≤ 36 then
            .inl (some { st with pc := st.pc + 1, stack := .i32 vr :: rest })
          else .inr none
        | none => .inr none
      | _, _, _ => .inr none
    | "kotlin/comparisons/ComparisonsKt" =>
      match method, desc, st.stack with
      | "compareValues", "(Ljava/lang/Comparable;Ljava/lang/Comparable;)I", b :: a :: rest =>
        match compareValuesValSpec st.heap a b with
        | some res => .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
        | none => .inr none
      | "naturalOrder", "()Ljava/util/Comparator;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .naturalOrder :: rest })
      | "nullsFirst", "(Ljava/util/Comparator;)Ljava/util/Comparator;", cmp :: rest =>
        if cmp.isNull then .inr none
        else
          let (addr, h') := st.jvmHeap.allocFast
            (.instance "kotlin/comparisons/NullsFirstLambda" [("comparator", cmp)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | "nullsLast", "(Ljava/util/Comparator;)Ljava/util/Comparator;", cmp :: rest =>
        if cmp.isNull then .inr none
        else
          let (addr, h') := st.jvmHeap.allocFast
            (.instance "kotlin/comparisons/NullsLastLambda" [("comparator", cmp)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _, _ => .inr none
    | "kotlin/comparisons/ComparisonsKt__ComparisonsKt" =>
      match method, desc, st.stack with
      | "compareValuesByImpl$ComparisonsKt__ComparisonsKt",
          "(Ljava/lang/Object;Ljava/lang/Object;[Lkotlin/jvm/functions/Function1;)I",
          .heapRef arrAddr :: b :: a :: rest =>
        match st.jvmHeap.get? arrAddr with
        | some (.objArray _ elems) =>
          match compareValuesByValsSpec st.heap a b elems.toList with
          | some res => .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
          | none => .inr none
        | _ => .inr none
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Comparable", "compareTo", "(Ljava/lang/Object;)I",
        .ext (.comparable b) :: .ext (.comparable a) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.compareToFn a b) :: rest })
    | "java/util/Comparator", "compare", "(Ljava/lang/Object;Ljava/lang/Object;)I",
        b :: a :: .ext (.comparator cid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.comparatorFn cid a b) :: rest })
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        arg :: .ext (.fn1 fid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.selectorFn fid arg :: rest })
    | _, _, _, _ => .inr none
  stepInvokeDynamic st bsmKind bsmArg desc :=
    match bsmKind, bsmArg, desc, st.stack with
    | "LambdaMetafactory",
        "REF_invokeStatic kotlin/comparisons/ComparisonsKt__ComparisonsKt.compareBy$lambda$0$ComparisonsKt__ComparisonsKt:([Lkotlin/jvm/functions/Function1;Ljava/lang/Object;Ljava/lang/Object;)I",
        "([Lkotlin/jvm/functions/Function1;)Ljava/util/Comparator;",
        sels :: rest =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance "kotlin/comparisons/CompareByLambda" [("selectors", sels)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "LambdaMetafactory",
        "REF_invokeStatic kotlin/comparisons/ComparisonsKt__ComparisonsKt.then$lambda$0$ComparisonsKt__ComparisonsKt:(Ljava/util/Comparator;Ljava/util/Comparator;Ljava/lang/Object;Ljava/lang/Object;)I",
        "(Ljava/util/Comparator;Ljava/util/Comparator;)Ljava/util/Comparator;",
        c2 :: c1 :: rest =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance "kotlin/comparisons/ThenLambda" [("first", c1), ("second", c2)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "LambdaMetafactory",
        "REF_invokeStatic kotlin/comparisons/ComparisonsKt__ComparisonsKt.thenDescending$lambda$0$ComparisonsKt__ComparisonsKt:(Ljava/util/Comparator;Ljava/util/Comparator;Ljava/lang/Object;Ljava/lang/Object;)I",
        "(Ljava/util/Comparator;Ljava/util/Comparator;)Ljava/util/Comparator;",
        c2 :: c1 :: rest =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance "kotlin/comparisons/ThenDescendingLambda" [("first", c1), ("second", c2)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "LambdaMetafactory",
        "REF_invokeStatic kotlin/comparisons/ComparisonsKt__ComparisonsKt.nullsFirst$lambda$0$ComparisonsKt__ComparisonsKt:(Ljava/util/Comparator;Ljava/lang/Object;Ljava/lang/Object;)I",
        "(Ljava/util/Comparator;)Ljava/util/Comparator;",
        cmp :: rest =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance "kotlin/comparisons/NullsFirstLambda" [("comparator", cmp)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "LambdaMetafactory",
        "REF_invokeStatic kotlin/comparisons/ComparisonsKt__ComparisonsKt.nullsLast$lambda$0$ComparisonsKt__ComparisonsKt:(Ljava/util/Comparator;Ljava/lang/Object;Ljava/lang/Object;)I",
        "(Ljava/util/Comparator;)Ljava/util/Comparator;",
        cmp :: rest =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance "kotlin/comparisons/NullsLastLambda" [("comparator", cmp)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _, _ => .inr none

private instance : Jvm.HasDefaultIsZero uacHooks := ⟨rfl⟩

/-! ### Bitvector, Arithmetic, and Radix Helper Lemmas -/

private theorem uac_sext32_and_255 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) &&& 255 = (a &&& 255).toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  change (BitVec.signExtend 64 a.toBitVec &&& 255#64) = BitVec.setWidth 64 (a.toBitVec &&& 255#32)
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  by_cases hi : i < 64
  · rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
    by_cases h8 : i < 8
    · have h32 : i < 32 := by omega
      have ht64 : (255 % 2 ^ 64).testBit i = true := by
        have : 255 % 2 ^ 64 = 2 ^ 8 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h8
      have ht32 : (255#32 : BitVec 32).getLsbD i = true := by
        rw [BitVec.getLsbD_eq_getElem h32, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
        have : 255 % 2 ^ 32 = 2 ^ 8 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h8
      simp [hi, h32, ht64, ht32]
    · have ht64 : (255 % 2 ^ 64).testBit i = false := by
        have : 255 % 2 ^ 64 = 2 ^ 8 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false h8
      have ht32 : (255#32 : BitVec 32).getLsbD i = false := by
        by_cases h32 : i < 32
        · rw [BitVec.getLsbD_eq_getElem h32, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
          have : 255 % 2 ^ 32 = 2 ^ 8 - 1 := rfl
          rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false h8
        · exact BitVec.getLsbD_of_ge _ i (by omega)
      simp [hi, ht64, ht32]
  · simp [hi]

private theorem uac_sext32_and_65535 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) &&& 65535 = (a &&& 65535).toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  change (BitVec.signExtend 64 a.toBitVec &&& 65535#64) = BitVec.setWidth 64 (a.toBitVec &&& 65535#32)
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  by_cases hi : i < 64
  · rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
    by_cases h16 : i < 16
    · have h32 : i < 32 := by omega
      have ht64 : (65535 % 2 ^ 64).testBit i = true := by
        have : 65535 % 2 ^ 64 = 2 ^ 16 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h16
      have ht32 : (65535#32 : BitVec 32).getLsbD i = true := by
        rw [BitVec.getLsbD_eq_getElem h32, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
        have : 65535 % 2 ^ 32 = 2 ^ 16 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h16
      simp [hi, h32, ht64, ht32]
    · have ht64 : (65535 % 2 ^ 64).testBit i = false := by
        have : 65535 % 2 ^ 64 = 2 ^ 16 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false h16
      have ht32 : (65535#32 : BitVec 32).getLsbD i = false := by
        by_cases h32 : i < 32
        · rw [BitVec.getLsbD_eq_getElem h32, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
          have : 65535 % 2 ^ 32 = 2 ^ 16 - 1 := rfl
          rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false h16
        · exact BitVec.getLsbD_of_ge _ i (by omega)
      simp [hi, ht64, ht32]
  · simp [hi]

private theorem uac_sext32_small (r : UInt32) (hr : r.toNat < 2 ^ 31) :
    UInt64.ofBitVec (BitVec.signExtend 64 r.toBitVec) = r.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  change BitVec.signExtend 64 r.toBitVec = BitVec.setWidth 64 r.toBitVec
  have hmsb : r.toBitVec.msb = false := by
    rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]
    change ¬ (2 ^ 31 ≤ r.toNat); omega
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  by_cases hi : i < 64
  · by_cases h32 : i < 32
    · simp [hi, h32]
    · have hf : r.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
      simp [hi, h32, hmsb, hf]
  · simp [hi]

private theorem uac_u32_sub1 (a : UInt32) : a + 4294967295 = a - 1 := by
  apply UInt32.eq_of_toBitVec_eq
  have h : (4294967295 : UInt32) = (-1 : UInt32) := by decide
  rw [h]
  simp [BitVec.sub_eq_add_neg]

private theorem uac_u64_sub1 (a : UInt64) : a + 18446744073709551615 = a - 1 := by
  apply UInt64.eq_of_toBitVec_eq
  have h : (18446744073709551615 : UInt64) = (-1 : UInt64) := by decide
  rw [h]
  simp [BitVec.sub_eq_add_neg]

private theorem uac_u32_xor_allOnes (a : UInt32) : a ^^^ 4294967295 = ~~~a := by
  apply UInt32.eq_of_toBitVec_eq
  have h : (4294967295 : UInt32).toBitVec = BitVec.allOnes 32 := by decide
  rw [UInt32.toBitVec_xor, h]; exact BitVec.xor_allOnes

private theorem uac_u64_xor_allOnes (a : UInt64) : a ^^^ 18446744073709551615 = ~~~a := by
  apply UInt64.eq_of_toBitVec_eq
  have h : (18446744073709551615 : UInt64).toBitVec = BitVec.allOnes 64 := by decide
  rw [UInt64.toBitVec_xor, h]; exact BitVec.xor_allOnes

private theorem uac_nat_xor_high_bit (w : Nat) (hw : 0 < w) (n : Nat) (hn : n < 2 ^ w) :
    n ^^^ 2 ^ (w - 1) = (n + 2 ^ (w - 1)) % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < w - 1
  · have ht1 : (2 ^ (w - 1)).testBit i = false := by
      rw [Nat.testBit_two_pow, decide_eq_false_iff_not]; omega
    have hmod : ((n + 2 ^ (w - 1)) % 2 ^ w).testBit i = (n + 2 ^ (w - 1)).testBit i := by
      rw [Nat.testBit_mod_two_pow]; simp [show i < w by omega]
    rw [ht1, Bool.xor_false, hmod]
    have hdiv : 2 ^ (w - 1) = 2 ^ (w - 1 - i) * 2 ^ i := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hlow : (n + 2 ^ (w - 1)) / 2 ^ i = n / 2 ^ i + 2 ^ (w - 1 - i) := by
      rw [hdiv, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hlow]
    have heven : 2 ^ (w - 1 - i) % 2 = 0 := by
      rw [show w - 1 - i = (w - 2 - i) + 1 by omega, Nat.pow_succ]
      omega
    simp [Nat.add_mod, heven]
  · by_cases hiw : i = w - 1
    · subst hiw
      rw [Nat.testBit_two_pow_self]
      have hmod : ((n + 2 ^ (w - 1)) % 2 ^ w).testBit (w - 1) = (n + 2 ^ (w - 1)).testBit (w - 1) := by
        rw [Nat.testBit_mod_two_pow]; simp [show w - 1 < w by omega]
      rw [hmod]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : (n + 2 ^ (w - 1)) / 2 ^ (w - 1) = n / 2 ^ (w - 1) + 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos _)]
      rw [hdiv]
      cases hq : n / 2 ^ (w - 1) % 2 with
      | zero => simp [Nat.add_mod, hq]
      | succ k =>
        have hk : k = 0 := by omega
        subst hk; simp [Nat.add_mod, hq]
    · have hgt : w ≤ i := by omega
      have hpow : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hgt
      have hhalf : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
      have hn0 : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn hpow)
      have h20 : (2 ^ (w - 1)).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hhalf hpow)
      have hm0 : ((n + 2 ^ (w - 1)) % 2 ^ w).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) hpow)
      rw [hn0, h20, hm0]; rfl

private theorem uac_u32_xor_sign_toInt (x : UInt32) :
    (x ^^^ 2147483648).toBitVec.toInt = (x.toNat : Int) - 2 ^ 31 := by
  have hnat : (x ^^^ 2147483648).toBitVec.toNat = (x.toNat + 2 ^ 31) % 2 ^ 32 := by
    have h1 : (x ^^^ 2147483648).toBitVec.toNat = x.toNat ^^^ 2 ^ 31 := by
      rw [UInt32.toBitVec_xor, BitVec.toNat_xor]; rfl
    rw [h1]
    exact uac_nat_xor_high_bit 32 (by decide) x.toNat x.toBitVec.isLt
  rw [BitVec.toInt_eq_toNat_cond, hnat]
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  by_cases h : x.toNat < 2 ^ 31 <;> split <;> omega

private theorem uac_u64_xor_sign_toInt (x : UInt64) :
    (x ^^^ 9223372036854775808).toBitVec.toInt = (x.toNat : Int) - 2 ^ 63 := by
  have hnat : (x ^^^ 9223372036854775808).toBitVec.toNat = (x.toNat + 2 ^ 63) % 2 ^ 64 := by
    have h1 : (x ^^^ 9223372036854775808).toBitVec.toNat = x.toNat ^^^ 2 ^ 63 := by
      rw [UInt64.toBitVec_xor, BitVec.toNat_xor]; rfl
    rw [h1]
    exact uac_nat_xor_high_bit 64 (by decide) x.toNat x.toBitVec.isLt
  rw [BitVec.toInt_eq_toNat_cond, hnat]
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  by_cases h : x.toNat < 2 ^ 63 <;> split <;> omega

private theorem uac_uintCompare_xor_eq (a b : UInt32) :
    (if (a ^^^ 2147483648) == (b ^^^ 2147483648) then (0 : UInt32)
     else if (a ^^^ 2147483648).toBitVec.slt (b ^^^ 2147483648).toBitVec then 4294967295 else 1) =
    uintCompareSpec a b := by
  unfold uintCompareSpec
  have heq : ((a ^^^ 2147483648) == (b ^^^ 2147483648)) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      have h2 := congrArg (fun z => z.toBitVec.toInt) h
      rw [uac_u32_xor_sign_toInt, uac_u32_xor_sign_toInt] at h2
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change a.toNat = b.toNat; omega
    · intro h; subst h; rfl
  have hslt : (a ^^^ 2147483648).toBitVec.slt (b ^^^ 2147483648).toBitVec = decide (a < b) := by
    rw [BitVec.slt_eq_decide, uac_u32_xor_sign_toInt, uac_u32_xor_sign_toInt]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, UInt32.lt_iff_toNat_lt]
    omega
  rw [heq, hslt]
  by_cases h1 : a == b <;> by_cases h2 : a < b <;> simp [h1, h2]

private theorem uac_ulongCompare_xor_eq (a b : UInt64) :
    longCompareSpec (a ^^^ 9223372036854775808) (b ^^^ 9223372036854775808) =
    ulongCompareSpec a b := by
  unfold longCompareSpec ulongCompareSpec
  have heq : ((a ^^^ 9223372036854775808) == (b ^^^ 9223372036854775808)) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      have h2 := congrArg (fun z => z.toBitVec.toInt) h
      rw [uac_u64_xor_sign_toInt, uac_u64_xor_sign_toInt] at h2
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change a.toNat = b.toNat; omega
    · intro h; subst h; rfl
  have hslt : (a ^^^ 9223372036854775808).toBitVec.slt (b ^^^ 9223372036854775808).toBitVec =
      decide (a < b) := by
    rw [BitVec.slt_eq_decide, uac_u64_xor_sign_toInt, uac_u64_xor_sign_toInt]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
    omega
  rw [heq, hslt]
  by_cases h1 : a == b <;> by_cases h2 : a < b <;> simp [h1, h2]

private theorem uac_u64_slt_zero_iff (x : UInt64) :
    x.toBitVec.slt 0#64 = true ↔ 2 ^ 63 ≤ x.toNat := by
  rw [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond]
  have h0 : (0#64 : BitVec 64).toInt = 0 := by decide
  rw [h0]
  have hx : x.toBitVec.toNat < 2 ^ 64 := x.toBitVec.isLt
  change (if 2 * x.toBitVec.toNat < 2 ^ 64 then (x.toBitVec.toNat : Int)
      else (x.toBitVec.toNat : Int) - 2 ^ 64) < 0 ↔ 2 ^ 63 ≤ x.toBitVec.toNat
  split <;> omega

private theorem uac_u64_msb_false_of_lt {x : UInt64} (hx : x.toNat < 2 ^ 63) :
    x.toBitVec.msb = false := by
  rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]
  change ¬ (2 ^ 63 ≤ x.toNat); omega

private theorem uac_u64_sdiv_eq_div {x y : UInt64} (hx : x.toNat < 2 ^ 63) (hy : y.toNat < 2 ^ 63) :
    UInt64.ofBitVec (x.toBitVec.sdiv y.toBitVec) = x / y := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 : (UInt64.ofBitVec (x.toBitVec.sdiv y.toBitVec)).toBitVec = x.toBitVec.sdiv y.toBitVec := rfl
  rw [h1, BitVec.sdiv_eq, uac_u64_msb_false_of_lt hx, uac_u64_msb_false_of_lt hy]
  rfl

private theorem uac_u64_srem_eq_mod {x y : UInt64} (hx : x.toNat < 2 ^ 63) (hy : y.toNat < 2 ^ 63) :
    UInt64.ofBitVec (x.toBitVec.srem y.toBitVec) = x % y := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 : (UInt64.ofBitVec (x.toBitVec.srem y.toBitVec)).toBitVec = x.toBitVec.srem y.toBitVec := rfl
  rw [h1, BitVec.srem, uac_u64_msb_false_of_lt hx, uac_u64_msb_false_of_lt hy]
  rfl

private theorem uac_u32_toUInt64_div (a b : UInt32) :
    (a.toUInt64 / b.toUInt64).toUInt32 = a / b := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have h1 : (a.toUInt64 / b.toUInt64).toUInt32.toNat = (a.toNat / b.toNat) % 2 ^ 32 := by
    simp [UInt64.toNat_div, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
  have h2 : (a / b).toNat = a.toNat / b.toNat := UInt32.toNat_div a b
  have hlt : a.toNat / b.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.toBitVec.isLt
  have hmod : (a.toNat / b.toNat) % 2 ^ 32 = a.toNat / b.toNat := Nat.mod_eq_of_lt hlt
  change (a.toUInt64 / b.toUInt64).toUInt32.toNat = (a / b).toNat
  omega

private theorem uac_u32_toUInt64_mod (a b : UInt32) :
    (a.toUInt64 % b.toUInt64).toUInt32 = a % b := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have h1 : (a.toUInt64 % b.toUInt64).toUInt32.toNat = (a.toNat % b.toNat) % 2 ^ 32 := by
    simp [UInt64.toNat_mod, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
  have h2 : (a % b).toNat = a.toNat % b.toNat := UInt32.toNat_mod a b
  have hlt : a.toNat % b.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.toBitVec.isLt
  have hmod : (a.toNat % b.toNat) % 2 ^ 32 = a.toNat % b.toNat := Nat.mod_eq_of_lt hlt
  change (a.toUInt64 % b.toUInt64).toUInt32.toNat = (a % b).toNat
  omega

private theorem uac_u64_div_halving_arith {a b : UInt64}
    (ha : 2 ^ 63 ≤ a.toNat) (hb0 : 0 < b.toNat) (hb : b.toNat < 2 ^ 63) :
    let q : UInt64 := ((a >>> ((1 : UInt32) &&& 63).toUInt64) / b) <<< ((1 : UInt32) &&& 63).toUInt64
    let r : UInt64 := a - q * b
    (q + (if r < b then 0 else 1) = a / b) ∧
    (r - (if r < b then 0 else b) = a % b) := by
  intro q r
  have ha_lt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hsh1 : (a >>> ((1 : UInt32) &&& 63).toUInt64).toNat = a.toNat / 2 := by
    change (a >>> 1).toNat = a.toNat / 2
    rw [UInt64.toNat_shiftRight]
    have : (1 : UInt64).toNat % 64 = 1 := by decide
    rw [this]; simp [Nat.shiftRight_eq_div_pow]
  have hq1_nat : ((a >>> ((1 : UInt32) &&& 63).toUInt64) / b).toNat = (a.toNat / 2) / b.toNat := by
    rw [UInt64.toNat_div, hsh1]
  have hq1_le : (a.toNat / 2) / b.toNat ≤ a.toNat / 2 := Nat.div_le_self _ _
  have hq_nat : q.toNat = 2 * ((a.toNat / 2) / b.toNat) := by
    dsimp only [q]
    change (((a >>> ((1 : UInt32) &&& 63).toUInt64) / b) <<< 1).toNat = _
    rw [UInt64.toNat_shiftLeft, hq1_nat]
    have : (1 : UInt64).toNat % 64 = 1 := by decide
    rw [this, Nat.shiftLeft_eq]
    have hlt64 : (a.toNat / 2) / b.toNat * 2 ^ 1 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64]; omega
  have hmul_le : q.toNat * b.toNat ≤ a.toNat := by
    rw [hq_nat, Nat.mul_assoc]
    have h1 : ((a.toNat / 2) / b.toNat) * b.toNat ≤ a.toNat / 2 := Nat.div_mul_le_self _ _
    omega
  have hqb_nat : (q * b).toNat = q.toNat * b.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hqb_le_a : q * b ≤ a := UInt64.le_iff_toNat_le.mpr (by rw [hqb_nat]; exact hmul_le)
  have hr_nat : r.toNat = a.toNat - q.toNat * b.toNat := by
    dsimp only [r]
    rw [UInt64.toNat_sub_of_le a (q * b) hqb_le_a, hqb_nat]
  have hr_lt_2b : r.toNat < 2 * b.toNat := by
    rw [hr_nat, hq_nat, Nat.mul_assoc]
    have h1 : a.toNat / 2 = b.toNat * ((a.toNat / 2) / b.toNat) + (a.toNat / 2) % b.toNat :=
      (Nat.div_add_mod _ _).symm
    have h2 : (a.toNat / 2) % b.toNat < b.toNat := Nat.mod_lt _ hb0
    have h3 : (a.toNat / 2) / b.toNat * b.toNat = b.toNat * ((a.toNat / 2) / b.toNat) := Nat.mul_comm _ _
    omega
  by_cases hlt : r < b
  · have hlt' : r.toNat < b.toNat := UInt64.lt_iff_toNat_lt.mp hlt
    simp only [hlt, ↓reduceIte]
    have hq_eq : a.toNat / b.toNat = q.toNat := by
      have ha_eq : a.toNat = q.toNat * b.toNat + r.toNat := by omega
      rw [ha_eq, Nat.mul_comm q.toNat b.toNat, Nat.mul_add_div hb0, Nat.div_eq_of_lt hlt']; omega
    have hr_eq : a.toNat % b.toNat = r.toNat := by
      have ha_eq : a.toNat = q.toNat * b.toNat + r.toNat := by omega
      rw [ha_eq, Nat.mul_comm q.toNat b.toNat, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt']
    constructor
    · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (q + 0).toNat = (a / b).toNat
      rw [UInt64.add_zero, UInt64.toNat_div, hq_eq]
    · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (r - 0).toNat = (a % b).toNat
      rw [UInt64.sub_zero, UInt64.toNat_mod, hr_eq]
  · have hge' : b.toNat ≤ r.toNat := Nat.le_of_not_lt (fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h))
    simp only [hlt, ↓reduceIte]
    have hq_eq : a.toNat / b.toNat = q.toNat + 1 := by
      have ha_eq : a.toNat = (q.toNat + 1) * b.toNat + (r.toNat - b.toNat) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [ha_eq, Nat.mul_comm (q.toNat + 1) b.toNat, Nat.mul_add_div hb0,
        Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hr_eq : a.toNat % b.toNat = r.toNat - b.toNat := by
      have ha_eq : a.toNat = (q.toNat + 1) * b.toNat + (r.toNat - b.toNat) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [ha_eq, Nat.mul_comm (q.toNat + 1) b.toNat, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    constructor
    · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (q + 1).toNat = (a / b).toNat
      rw [UInt64.toNat_add, UInt64.toNat_div, hq_eq]
      have hlt64 : q.toNat + 1 < 2 ^ 64 := by
        have : q.toNat + 1 ≤ a.toNat := by rw [← hq_eq]; exact Nat.div_le_self _ _
        omega
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt hlt64]
    · apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (r - b).toNat = (a % b).toNat
      rw [UInt64.toNat_sub_of_le r b (UInt64.le_iff_toNat_le.mpr hge'), UInt64.toNat_mod, hr_eq]

private theorem uac_ulongToRadixString_split (v : UInt64) (radix : UInt32)
    (hv : 2 ^ 63 ≤ v.toNat) (hr2 : 2 ≤ radix.toNat) (hr36 : radix.toNat ≤ 36) :
    longToRadixString (v / radix.toUInt64) radix ++ longToRadixString (v % radix.toUInt64) radix =
      ulongToRadixString v radix := by
  have hrb : radix.toUInt64.toNat = radix.toNat := UInt32.toNat_toUInt64 radix
  have hq_nat : (v / radix.toUInt64).toNat = v.toNat / radix.toNat := by
    rw [UInt64.toNat_div, hrb]
  have hr_nat : (v % radix.toUInt64).toNat = v.toNat % radix.toNat := by
    rw [UInt64.toNat_mod, hrb]
  have hq_lt : (v / radix.toUInt64).toNat < 2 ^ 63 := by
    rw [hq_nat]
    have hvlt : v.toNat < 2 ^ 64 := v.toBitVec.isLt
    have hle : v.toNat / radix.toNat ≤ v.toNat / 2 := Nat.div_le_div_left hr2 (by decide)
    omega
  have hr_lt_r : (v % radix.toUInt64).toNat < radix.toNat := by
    rw [hr_nat]; exact Nat.mod_lt _ (by omega)
  have hr_lt : (v % radix.toUInt64).toNat < 2 ^ 63 := by omega
  have hq_nneg : (v / radix.toUInt64).toBitVec.slt 0#64 = false := by
    cases h : (v / radix.toUInt64).toBitVec.slt 0#64
    · rfl
    · exfalso; have := (uac_u64_slt_zero_iff _).mp h; omega
  have hr_nneg : (v % radix.toUInt64).toBitVec.slt 0#64 = false := by
    cases h : (v % radix.toUInt64).toBitVec.slt 0#64
    · rfl
    · exfalso; have := (uac_u64_slt_zero_iff _).mp h; omega
  unfold longToRadixString ulongToRadixString
  simp only [hr2, ↓reduceDIte, hq_nneg, hr_nneg, Bool.false_eq_true, ↓reduceIte, hq_nat, hr_nat]
  have hrhs : natToRadixStringAux radix.toNat hr2 v.toNat =
      natToRadixStringAux radix.toNat hr2 (v.toNat / radix.toNat) ++
        String.singleton (radixDigitChar (v.toNat % radix.toNat)) := by
    rw [natToRadixStringAux]
    have hnotlt : ¬ (v.toNat < radix.toNat) := by omega
    simp only [hnotlt, ↓reduceDIte]
  have hrem : natToRadixStringAux radix.toNat hr2 (v.toNat % radix.toNat) =
      String.singleton (radixDigitChar (v.toNat % radix.toNat)) := by
    rw [natToRadixStringAux]
    have hmodlt : v.toNat % radix.toNat < radix.toNat := Nat.mod_lt _ (by omega)
    simp only [hmodlt, ↓reduceDIte]
  rw [hrhs, hrem]

/-! ### Generic Fast-Execution Step Lemmas for `uacHooks` -/

private theorem uac_runJvmResFast_ifge_branch {f pc target : Nat} {prog rest : List JvmInstr}
    {v : UInt32} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (h : (0#32).sle v.toBitVec = true) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc (.ifge target :: rest)
        ⟨pc, .i32 v :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons uacHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem uac_runJvmResFast_ifge_fallthrough {f pc target : Nat} {prog rest : List JvmInstr}
    {v : UInt32} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (h : (0#32).sle v.toBitVec = false) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc (.ifge target :: rest)
        ⟨pc, .i32 v :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons uacHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem uac_runJvmResFast_ifgt_branch {f pc target : Nat} {prog rest : List JvmInstr}
    {v : UInt32} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (h : (0#32).slt v.toBitVec = true) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc (.ifgt target :: rest)
        ⟨pc, .i32 v :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons uacHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem uac_runJvmResFast_ifgt_fallthrough {f pc target : Nat} {prog rest : List JvmInstr}
    {v : UInt32} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (h : (0#32).slt v.toBitVec = false) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc (.ifgt target :: rest)
        ⟨pc, .i32 v :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons uacHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem uac_runJvmResFast_if_icmpge_branch {f pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (h : b.toBitVec.sle a.toBitVec = true) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons uacHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem uac_runJvmResFast_if_icmpge_fallthrough {f pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (h : b.toBitVec.sle a.toBitVec = false) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons uacHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem uac_runJvmResFast_int_divU {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (hb : (b == 0) = false) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc
        (.invokestatic "java/lang/Integer" "divideUnsigned" "(II)I" :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (a / b) :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (by simp)
    (by
      change (if (b == 0) = true then Sum.inr none
        else Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i32 (a / b) :: srest) locs jh hp))) = _
      simp [hb]) rfl

private theorem uac_runJvmResFast_int_remU {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (hb : (b == 0) = false) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc
        (.invokestatic "java/lang/Integer" "remainderUnsigned" "(II)I" :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (a % b) :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (by simp)
    (by
      change (if (b == 0) = true then Sum.inr none
        else Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i32 (a % b) :: srest) locs jh hp))) = _
      simp [hb]) rfl

private theorem uac_runJvmResFast_uint_div {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (hb : (b == 0) = false) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc
        (.invokestatic "kotlin/UnsignedKt" "uintDivide-J1ME1BU" "(II)I" :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (a / b) :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (by simp)
    (by
      change (if (b == 0) = true then Sum.inr none
        else Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i32 (a / b) :: srest) locs jh hp))) = _
      simp [hb]) rfl

private theorem uac_runJvmResFast_uint_rem {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (hb : (b == 0) = false) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc
        (.invokestatic "kotlin/UnsignedKt" "uintRemainder-J1ME1BU" "(II)I" :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (a % b) :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (by simp)
    (by
      change (if (b == 0) = true then Sum.inr none
        else Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i32 (a % b) :: srest) locs jh hp))) = _
      simp [hb]) rfl

private theorem uac_runJvmResFast_long_divU {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt64} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (hb : (b == 0) = false) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc
        (.invokestatic "java/lang/Long" "divideUnsigned" "(JJ)J" :: rest)
        ⟨pc, .i64 b :: .i64 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 (a / b) :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (by simp)
    (by
      change (if (b == 0) = true then Sum.inr none
        else Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i64 (a / b) :: srest) locs jh hp))) = _
      simp [hb]) rfl

private theorem uac_runJvmResFast_long_remU {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt64} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (hb : (b == 0) = false) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc
        (.invokestatic "java/lang/Long" "remainderUnsigned" "(JJ)J" :: rest)
        ⟨pc, .i64 b :: .i64 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 (a % b) :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (by simp)
    (by
      change (if (b == 0) = true then Sum.inr none
        else Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i64 (a % b) :: srest) locs jh hp))) = _
      simp [hb]) rfl

private theorem uac_runJvmResFast_ulong_div {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt64} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (hb : (b == 0) = false) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc
        (.invokestatic "kotlin/UnsignedKt" "ulongDivide-eb3DHEI" "(JJ)J" :: rest)
        ⟨pc, .i64 b :: .i64 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 (a / b) :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (by simp)
    (by
      change (if (b == 0) = true then Sum.inr none
        else Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i64 (a / b) :: srest) locs jh hp))) = _
      simp [hb]) rfl

private theorem uac_runJvmResFast_ulong_rem {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt64} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (hb : (b == 0) = false) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc
        (.invokestatic "kotlin/UnsignedKt" "ulongRemainder-eb3DHEI" "(JJ)J" :: rest)
        ⟨pc, .i64 b :: .i64 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 (a % b) :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (by simp)
    (by
      change (if (b == 0) = true then Sum.inr none
        else Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i64 (a % b) :: srest) locs jh hp))) = _
      simp [hb]) rfl

private theorem uac_runJvmResFast_ldiv {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt64} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (hb : (b == 0) = false) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc (.ldiv :: rest)
        ⟨pc, .i64 b :: .i64 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 (UInt64.ofBitVec (a.toBitVec.sdiv b.toBitVec)) :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (by simp)
    (by
      change (match Jvm.jvmI64Div a b with
        | some res => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i64 res :: srest) locs jh hp))
        | none => Sum.inr none) = _
      simp [Jvm.jvmI64Div, hb]) rfl

private theorem uac_runJvmResFast_lrem {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt64} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (hb : (b == 0) = false) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc (.lrem :: rest)
        ⟨pc, .i64 b :: .i64 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 (UInt64.ofBitVec (a.toBitVec.srem b.toBitVec)) :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (by simp)
    (by
      change (match Jvm.jvmI64Rem a b with
        | some res => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i64 res :: srest) locs jh hp))
        | none => Sum.inr none) = _
      simp [Jvm.jvmI64Rem, hb]) rfl

private theorem uac_runJvmResFast_checkRadix {f pc : Nat} {prog rest : List JvmInstr}
    {r : UInt32} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (hr2 : 2 ≤ r.toNat) (hr36 : r.toNat ≤ 36) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc
        (.invokestatic "kotlin/text/CharsKt" "checkRadix" "(I)I" :: rest)
        ⟨pc, .i32 r :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 r :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (by simp)
    (by
      change (if (decide (2 ≤ r.toNat) && decide (r.toNat ≤ 36)) = true then
        Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i32 r :: srest) locs jh hp)) else Sum.inr none) = _
      simp [hr2, hr36]) rfl

private theorem uac_runJvmResFast_longToStringRadix {f pc : Nat} {prog rest : List JvmInstr}
    {v : UInt64} {r : UInt32} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (hr2 : 2 ≤ r.toNat) (hr36 : r.toNat ≤ 36) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc
        (.invokestatic "java/lang/Long" "toString" "(JI)Ljava/lang/String;" :: rest)
        ⟨pc, .i32 r :: .i64 v :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog (pc + 1) rest
        ⟨pc + 1, .str (longToRadixString v r) :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (by simp)
    (by
      change (if (decide (2 ≤ r.toNat) && decide (r.toNat ≤ 36)) = true then
        Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.str (longToRadixString v r) :: srest) locs jh hp))
        else Sum.inr none) = _
      simp [hr2, hr36]) rfl

private theorem uac_runJvmResFast_ulongToString {f pc : Nat} {prog rest : List JvmInstr}
    {v : UInt64} {r : UInt32} {srest : List (Jvm.JvmVal UacExt)} {locs : Nat → Jvm.JvmVal UacExt}
    {jh : Jvm.JvmHeap UacExt} {hp : UacEnv} (hr2 : 2 ≤ r.toNat) (hr36 : r.toNat ≤ 36) :
    Jvm.runJvmResFast uacHooks (f + 1) prog pc
        (.invokestatic "kotlin/UnsignedKt" "ulongToString" "(JI)Ljava/lang/String;" :: rest)
        ⟨pc, .i32 r :: .i64 v :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uacHooks f prog (pc + 1) rest
        ⟨pc + 1, .str (ulongToRadixString v r) :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (by simp)
    (by
      change (if (decide (2 ≤ r.toNat) && decide (r.toNat ≤ 36)) = true then
        Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.str (ulongToRadixString v r) :: srest) locs jh hp))
        else Sum.inr none) = _
      simp [hr2, hr36]) rfl

private theorem uac_beq_zero_false_u32 {x : UInt32} (hx : x ≠ 0) : (x == 0) = false :=
  Jvm.beq_false_of_ne' hx

private theorem uac_beq_zero_false_u64 {x : UInt64} (hx : x ≠ 0) : (x == 0) = false :=
  Jvm.beq_false_of_ne' hx

private theorem uac_toUInt64_ne_zero {x : UInt32} (hx : x ≠ 0) : x.toUInt64 ≠ 0 := by
  intro h
  apply hx
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have h1 := congrArg UInt64.toNat h
  rw [UInt32.toNat_toUInt64] at h1
  exact h1

/-! ### Part 1: `kotlin/UInt` (67 methods) -/

/-- `UInt` annotations, constructor, `constructor-impl`, `box-impl`, `unbox-impl`, and `<clinit>` (6 methods). -/
theorem uint_annotations_ctor_box_unbox_clinit_equiv (a : UInt32) :
    (∃ endSt, Jvm.runJvmRes uacHooks 5 UInt_getData_annotations_prog (uacInitState []) =
      some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 15 UInt_init_prog
          (uacInitState [(0, .heapRef 0), (1, .i32 a)] { objects := #[.instance "kotlin/UInt" [("data", .i32 0)]] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "data" = some (.i32 a)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 5 UInt_constructor_impl_prog (uacInitState [(0, .i32 a)]) =
      some (.i32 a, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_box_impl_prog (uacInitState [(0, .i32 a)]) =
      some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "data" = some (.i32 a)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 10 UInt_unbox_impl_prog
          (uacInitState [(0, .heapRef 0)] { objects := #[.instance "kotlin/UInt" [("data", .i32 a)]] }) =
        some (.i32 a, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_clinit_prog (uacInitState []) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "kotlin/UInt" "Companion" = some (.heapRef 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- All 6 `UInt.compareTo` overloads (`UByte`, `UShort`, `UInt` impl, `UInt` virtual, `ULong`, bridge `Object`). -/
theorem uint_compareTo_equiv (a b : UInt32) (c : UInt64) :
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_compareTo_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (uintCompareSpec a (b &&& 255)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_compareTo_1_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (uintCompareSpec a (b &&& 65535)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_compareTo_2_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (uintCompareSpec a b), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 15 UInt_compareTo_3_prog
          (uacInitState [(0, .heapRef 0), (1, .i32 b)] { objects := #[.instance "kotlin/UInt" [("data", .i32 a)]] }) =
        some (.i32 (uintCompareSpec a b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 UInt_compareTo_4_prog (uacInitState [(0, .i32 a), (1, .i64 c)]) =
      some (.i32 (ulongCompareSpec a.toUInt64 c), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 20 UInt_compareTo_5_prog
          (uacInitState [(0, .heapRef 0), (1, .heapRef 1)]
            { objects := #[.instance "kotlin/UInt" [("data", .i32 a)], .instance "kotlin/UInt" [("data", .i32 b)]] }) =
        some (.i32 (uintCompareSpec a b), endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold uintCompareSpec; jvm_prove
  · unfold uintCompareSpec; jvm_prove
  · jvm_prove
  · jvm_prove
  · unfold ulongCompareSpec; jvm_prove
  · jvm_prove

/-- All 14 `UInt` wrapping arithmetic methods (`plus`, `minus`, `times` across 4 types + `inc`, `dec`). -/
theorem uint_plus_minus_times_inc_dec_equiv (a b : UInt32) (c : UInt64) :
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_plus_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (a + (b &&& 255)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_plus_1_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (a + (b &&& 65535)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_plus_2_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (a + b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 UInt_plus_3_prog (uacInitState [(0, .i32 a), (1, .i64 c)]) =
      some (.i64 (a.toUInt64 + c), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_minus_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (a - (b &&& 255)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_minus_1_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (a - (b &&& 65535)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_minus_2_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (a - b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 UInt_minus_3_prog (uacInitState [(0, .i32 a), (1, .i64 c)]) =
      some (.i64 (a.toUInt64 - c), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_times_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (a * (b &&& 255)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_times_1_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (a * (b &&& 65535)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_times_2_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (a * b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 UInt_times_3_prog (uacInitState [(0, .i32 a), (1, .i64 c)]) =
      some (.i64 (a.toUInt64 * c), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_inc_prog (uacInitState [(0, .i32 a)]) =
      some (.i32 (a + 1), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_dec_prog (uacInitState [(0, .i32 a)]) =
      some (.i32 (a - 1), endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · rw [← uac_u32_sub1 a]; jvm_prove

/-- All 8 `UInt` unsigned division methods (`div` and `floorDiv` across `UByte`, `UShort`, `UInt`, `ULong`). -/
theorem uint_div_floorDiv_equiv (a b8 b16 b32 : UInt32) (b64 : UInt64)
    (hb8 : (b8 &&& 255) ≠ 0) (hb16 : (b16 &&& 65535) ≠ 0) (hb32 : b32 ≠ 0) (hb64 : b64 ≠ 0) :
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_div_prog (uacInitState [(0, .i32 a), (1, .i32 b8)]) =
      some (.i32 (a / (b8 &&& 255)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_div_1_prog (uacInitState [(0, .i32 a), (1, .i32 b16)]) =
      some (.i32 (a / (b16 &&& 65535)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_div_2_prog (uacInitState [(0, .i32 a), (1, .i32 b32)]) =
      some (.i32 (a / b32), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 UInt_div_3_prog (uacInitState [(0, .i32 a), (1, .i64 b64)]) =
      some (.i64 (a.toUInt64 / b64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_floorDiv_prog (uacInitState [(0, .i32 a), (1, .i32 b8)]) =
      some (.i32 (a / (b8 &&& 255)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_floorDiv_1_prog (uacInitState [(0, .i32 a), (1, .i32 b16)]) =
      some (.i32 (a / (b16 &&& 65535)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_floorDiv_2_prog (uacInitState [(0, .i32 a), (1, .i32 b32)]) =
      some (.i32 (a / b32), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 UInt_floorDiv_3_prog (uacInitState [(0, .i32 a), (1, .i64 b64)]) =
      some (.i64 (a.toUInt64 / b64), endSt)) := by
  have h8 := uac_beq_zero_false_u32 hb8
  have h16 := uac_beq_zero_false_u32 hb16
  have h32 := uac_beq_zero_false_u32 hb32
  have h64 := uac_beq_zero_false_u64 hb64
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_int_divU h8]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_int_divU h16]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_uint_div h32]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_divU h64]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_int_divU h8]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_int_divU h16]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_int_divU h32]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_divU h64]; jvm_auto_step

/-- All 8 `UInt` unsigned remainder/mod methods (`rem` and `mod` across `UByte`, `UShort`, `UInt`, `ULong`). -/
theorem uint_rem_mod_equiv (a b8 b16 b32 : UInt32) (b64 : UInt64)
    (hb8 : (b8 &&& 255) ≠ 0) (hb16 : (b16 &&& 65535) ≠ 0) (hb32 : b32 ≠ 0) (hb64 : b64 ≠ 0) :
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_rem_prog (uacInitState [(0, .i32 a), (1, .i32 b8)]) =
      some (.i32 (a % (b8 &&& 255)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_rem_1_prog (uacInitState [(0, .i32 a), (1, .i32 b16)]) =
      some (.i32 (a % (b16 &&& 65535)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_rem_2_prog (uacInitState [(0, .i32 a), (1, .i32 b32)]) =
      some (.i32 (a % b32), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 UInt_rem_3_prog (uacInitState [(0, .i32 a), (1, .i64 b64)]) =
      some (.i64 (a.toUInt64 % b64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_mod_prog (uacInitState [(0, .i32 a), (1, .i32 b8)]) =
      some (.i32 (jvmI2B (a % (b8 &&& 255))), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_mod_1_prog (uacInitState [(0, .i32 a), (1, .i32 b16)]) =
      some (.i32 (jvmI2S (a % (b16 &&& 65535))), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_mod_2_prog (uacInitState [(0, .i32 a), (1, .i32 b32)]) =
      some (.i32 (a % b32), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 UInt_mod_3_prog (uacInitState [(0, .i32 a), (1, .i64 b64)]) =
      some (.i64 (a.toUInt64 % b64), endSt)) := by
  have h8 := uac_beq_zero_false_u32 hb8
  have h16 := uac_beq_zero_false_u32 hb16
  have h32 := uac_beq_zero_false_u32 hb32
  have h64 := uac_beq_zero_false_u64 hb64
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_int_remU h8]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_int_remU h16]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_uint_rem h32]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_remU h64]; jvm_auto_step
  · unfold jvmI2B
    jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_int_remU h8]; jvm_auto_step
  · unfold jvmI2S
    jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_int_remU h16]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_int_remU h32]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_remU h64]; jvm_auto_step

/-- All 6 `UInt` bitwise and shift methods (`shl`, `shr`, `and`, `or`, `xor`, `inv`). -/
theorem uint_bitwise_shifts_equiv (a b : UInt32) :
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_shl_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (a <<< (b &&& 31)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_shr_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (a >>> (b &&& 31)), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_and_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (a &&& b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_or_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (a ||| b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_xor_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (a ^^^ b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_inv_prog (uacInitState [(0, .i32 a)]) =
      some (.i32 (~~~a), endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · rw [← uac_u32_xor_allOnes a]; jvm_prove

/-- `UInt.rangeTo` and `UInt.rangeUntil` (2 methods). -/
theorem uint_ranges_equiv (a b : UInt32) :
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_rangeTo_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "first" = some (.i32 a) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "last" = some (.i32 b)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_rangeUntil_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "first" = some (.i32 (if b == 0 then 1 else a)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "last" = some (.i32 (if b == 0 then 0 else b - 1))) := by
  refine ⟨?_, ?_⟩
  · jvm_prove
  · cases hb : (b == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      rw [hb]; constructor <;> rfl
    · have hb0 : b = 0 := beq_iff_eq.mp hb
      subst hb0; jvm_prove

/-- All 10 `UInt` primitive/unsigned/floating-point conversion methods. -/
theorem uint_conversions_equiv (a : UInt32) :
    (∃ endSt, Jvm.runJvmRes uacHooks 10 UInt_toByte_impl_prog (uacInitState [(0, .i32 a)]) =
      some (.i32 (jvmI2B a), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 10 UInt_toShort_impl_prog (uacInitState [(0, .i32 a)]) =
      some (.i32 (jvmI2S a), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 10 UInt_toInt_impl_prog (uacInitState [(0, .i32 a)]) =
      some (.i32 a, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_toLong_impl_prog (uacInitState [(0, .i32 a)]) =
      some (.i64 a.toUInt64, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 10 UInt_toUByte_prog (uacInitState [(0, .i32 a)]) =
      some (.i32 (jvmI2B a), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 10 UInt_toUShort_prog (uacInitState [(0, .i32 a)]) =
      some (.i32 (jvmI2S a), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 10 UInt_toUInt_prog (uacInitState [(0, .i32 a)]) =
      some (.i32 a, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_toULong_prog (uacInitState [(0, .i32 a)]) =
      some (.i64 a.toUInt64, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_toFloat_impl_prog (uacInitState [(0, .i32 a)]) =
      some (.f32 (uintToDoubleSpec a).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_toDouble_impl_prog (uacInitState [(0, .i32 a)]) =
      some (.f64 (uintToDoubleSpec a), endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold jvmI2B; jvm_prove
  · unfold jvmI2S; jvm_prove
  · jvm_prove
  · jvm_prove
  · unfold jvmI2B; jvm_prove
  · unfold jvmI2S; jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- `UInt.toString-impl`, `UInt.toString`, `UInt.hashCode-impl`, and `UInt.hashCode` (4 methods). -/
theorem uint_toString_hashCode_equiv (a : UInt32) :
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_toString_impl_prog (uacInitState [(0, .i32 a)]) =
      some (.str (Jvm.i64ToDecimalString a.toUInt64), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 15 UInt_toString_prog
          (uacInitState [(0, .heapRef 0)] { objects := #[.instance "kotlin/UInt" [("data", .i32 a)]] }) =
        some (.str (Jvm.i64ToDecimalString a.toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 10 UInt_hashCode_impl_prog (uacInitState [(0, .i32 a)]) =
      some (.i32 a, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 15 UInt_hashCode_prog
          (uacInitState [(0, .heapRef 0)] { objects := #[.instance "kotlin/UInt" [("data", .i32 a)]] }) =
        some (.i32 a, endSt)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- `UInt.equals-impl` (for both `UInt` and `null`/non-`UInt`), `UInt.equals`, and `UInt.equals-impl0` (3 methods). -/
theorem uint_equals_equiv (a b : UInt32) :
    (∃ endSt,
      Jvm.runJvmRes uacHooks 30 UInt_equals_impl_prog
          (uacInitState [(0, .i32 a), (1, .heapRef 0)] { objects := #[.instance "kotlin/UInt" [("data", .i32 b)]] }) =
        some (.i32 (if a == b then 1 else 0), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UInt_equals_impl_prog (uacInitState [(0, .i32 a), (1, .null)]) =
      some (.i32 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 15 UInt_equals_prog
          (uacInitState [(0, .heapRef 0), (1, .heapRef 1)]
            { objects := #[.instance "kotlin/UInt" [("data", .i32 a)], .instance "kotlin/UInt" [("data", .i32 b)]] }) =
        some (.i32 (if a == b then 1 else 0), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 UInt_equals_impl0_prog
        (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (if a == b then 1 else 0), endSt)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hab : (a == b) <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have hne : a ≠ b := fun h => by subst h; simp at hab
      jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [Jvm.runJvmResFast_if_icmpeq_fallthrough uacHooks hne]
      jvm_auto_step
    · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [Jvm.runJvmResFast_if_icmpeq_branch uacHooks (beq_iff_eq.mp hab)]
      dsimp only [UInt_equals_impl_prog, List.drop]
      jvm_auto_step
  · jvm_prove
  · jvm_prove
  · cases hab : (a == b) <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have hne : a ≠ b := fun h => by subst h; simp at hab
      jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [Jvm.runJvmResFast_if_icmpne_branch uacHooks hne]
      dsimp only [UInt_equals_impl0_prog, List.drop]
      jvm_auto_step
    · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [Jvm.runJvmResFast_if_icmpne_fallthrough uacHooks (beq_iff_eq.mp hab)]
      jvm_auto_step

/-! ### Part 2: `kotlin/ULong` (67 methods) -/

/-- `ULong` annotations, constructor, `constructor-impl`, `box-impl`, `unbox-impl`, and `<clinit>` (6 methods). -/
theorem ulong_annotations_ctor_box_unbox_clinit_equiv (a : UInt64) :
    (∃ endSt, Jvm.runJvmRes uacHooks 5 ULong_getData_annotations_prog (uacInitState []) =
      some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 15 ULong_init_prog
          (uacInitState [(0, .heapRef 0), (1, .i64 a)] { objects := #[.instance "kotlin/ULong" [("data", .i64 0)]] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "data" = some (.i64 a)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 5 ULong_constructor_impl_prog (uacInitState [(0, .i64 a)]) =
      some (.i64 a, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_box_impl_prog (uacInitState [(0, .i64 a)]) =
      some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "data" = some (.i64 a)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 10 ULong_unbox_impl_prog
          (uacInitState [(0, .heapRef 0)] { objects := #[.instance "kotlin/ULong" [("data", .i64 a)]] }) =
        some (.i64 a, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_clinit_prog (uacInitState []) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "kotlin/ULong" "Companion" = some (.heapRef 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- All 6 `ULong.compareTo` overloads (`UByte`, `UShort`, `UInt`, `ULong` impl, `ULong` virtual, bridge `Object`). -/
theorem ulong_compareTo_equiv (a b : UInt64) (c : UInt32) :
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_compareTo_prog (uacInitState [(0, .i64 a), (2, .i32 c)]) =
      some (.i32 (ulongCompareSpec a (c &&& 255).toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_compareTo_1_prog (uacInitState [(0, .i64 a), (2, .i32 c)]) =
      some (.i32 (ulongCompareSpec a (c &&& 65535).toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_compareTo_2_prog (uacInitState [(0, .i64 a), (2, .i32 c)]) =
      some (.i32 (ulongCompareSpec a c.toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_compareTo_3_prog (uacInitState [(0, .i64 a), (2, .i64 b)]) =
      some (.i32 (ulongCompareSpec a b), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 15 ULong_compareTo_4_prog
          (uacInitState [(0, .heapRef 0), (1, .i64 b)] { objects := #[.instance "kotlin/ULong" [("data", .i64 a)]] }) =
        some (.i32 (ulongCompareSpec a b), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 20 ULong_compareTo_5_prog
          (uacInitState [(0, .heapRef 0), (1, .heapRef 1)]
            { objects := #[.instance "kotlin/ULong" [("data", .i64 a)], .instance "kotlin/ULong" [("data", .i64 b)]] }) =
        some (.i32 (ulongCompareSpec a b), endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← uac_sext32_and_255 c]; unfold ulongCompareSpec; jvm_prove
  · rw [← uac_sext32_and_65535 c]; unfold ulongCompareSpec; jvm_prove
  · unfold ulongCompareSpec; jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- All 14 `ULong` wrapping arithmetic methods (`plus`, `minus`, `times` across 4 types + `inc`, `dec`). -/
theorem ulong_plus_minus_times_inc_dec_equiv (a b : UInt64) (c : UInt32) :
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_plus_prog (uacInitState [(0, .i64 a), (2, .i32 c)]) =
      some (.i64 (a + (c &&& 255).toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_plus_1_prog (uacInitState [(0, .i64 a), (2, .i32 c)]) =
      some (.i64 (a + (c &&& 65535).toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_plus_2_prog (uacInitState [(0, .i64 a), (2, .i32 c)]) =
      some (.i64 (a + c.toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_plus_3_prog (uacInitState [(0, .i64 a), (2, .i64 b)]) =
      some (.i64 (a + b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_minus_prog (uacInitState [(0, .i64 a), (2, .i32 c)]) =
      some (.i64 (a - (c &&& 255).toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_minus_1_prog (uacInitState [(0, .i64 a), (2, .i32 c)]) =
      some (.i64 (a - (c &&& 65535).toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_minus_2_prog (uacInitState [(0, .i64 a), (2, .i32 c)]) =
      some (.i64 (a - c.toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_minus_3_prog (uacInitState [(0, .i64 a), (2, .i64 b)]) =
      some (.i64 (a - b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_times_prog (uacInitState [(0, .i64 a), (2, .i32 c)]) =
      some (.i64 (a * (c &&& 255).toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_times_1_prog (uacInitState [(0, .i64 a), (2, .i32 c)]) =
      some (.i64 (a * (c &&& 65535).toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_times_2_prog (uacInitState [(0, .i64 a), (2, .i32 c)]) =
      some (.i64 (a * c.toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_times_3_prog (uacInitState [(0, .i64 a), (2, .i64 b)]) =
      some (.i64 (a * b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_inc_prog (uacInitState [(0, .i64 a)]) =
      some (.i64 (a + 1), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_dec_prog (uacInitState [(0, .i64 a)]) =
      some (.i64 (a - 1), endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← uac_sext32_and_255 c]; jvm_prove
  · rw [← uac_sext32_and_65535 c]; jvm_prove
  · jvm_prove
  · jvm_prove
  · rw [← uac_sext32_and_255 c]; jvm_prove
  · rw [← uac_sext32_and_65535 c]; jvm_prove
  · jvm_prove
  · jvm_prove
  · rw [← uac_sext32_and_255 c]; jvm_prove
  · rw [← uac_sext32_and_65535 c]; jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · rw [← uac_u64_sub1 a]; jvm_prove

/-- All 8 `ULong` unsigned division methods (`div` and `floorDiv` across `UByte`, `UShort`, `UInt`, `ULong`). -/
theorem ulong_div_floorDiv_equiv (a b64 : UInt64) (b8 b16 b32 : UInt32)
    (hb8 : (b8 &&& 255) ≠ 0) (hb16 : (b16 &&& 65535) ≠ 0) (hb32 : b32 ≠ 0) (hb64 : b64 ≠ 0) :
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_div_prog (uacInitState [(0, .i64 a), (2, .i32 b8)]) =
      some (.i64 (a / (b8 &&& 255).toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_div_1_prog (uacInitState [(0, .i64 a), (2, .i32 b16)]) =
      some (.i64 (a / (b16 &&& 65535).toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_div_2_prog (uacInitState [(0, .i64 a), (2, .i32 b32)]) =
      some (.i64 (a / b32.toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_div_3_prog (uacInitState [(0, .i64 a), (2, .i64 b64)]) =
      some (.i64 (a / b64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_floorDiv_prog (uacInitState [(0, .i64 a), (2, .i32 b8)]) =
      some (.i64 (a / (b8 &&& 255).toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_floorDiv_1_prog (uacInitState [(0, .i64 a), (2, .i32 b16)]) =
      some (.i64 (a / (b16 &&& 65535).toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_floorDiv_2_prog (uacInitState [(0, .i64 a), (2, .i32 b32)]) =
      some (.i64 (a / b32.toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_floorDiv_3_prog (uacInitState [(0, .i64 a), (2, .i64 b64)]) =
      some (.i64 (a / b64), endSt)) := by
  have h8 : (UInt64.ofBitVec (BitVec.signExtend 64 b8.toBitVec) &&& 255 == 0) = false := by
    rw [uac_sext32_and_255]; exact uac_beq_zero_false_u64 (uac_toUInt64_ne_zero hb8)
  have h16 : (UInt64.ofBitVec (BitVec.signExtend 64 b16.toBitVec) &&& 65535 == 0) = false := by
    rw [uac_sext32_and_65535]; exact uac_beq_zero_false_u64 (uac_toUInt64_ne_zero hb16)
  have h32 : (b32.toUInt64 == 0) = false := uac_beq_zero_false_u64 (uac_toUInt64_ne_zero hb32)
  have h64 := uac_beq_zero_false_u64 hb64
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← uac_sext32_and_255 b8]
    jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_divU h8]; jvm_auto_step
  · rw [← uac_sext32_and_65535 b16]
    jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_divU h16]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_divU h32]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_ulong_div h64]; jvm_auto_step
  · rw [← uac_sext32_and_255 b8]
    jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_divU h8]; jvm_auto_step
  · rw [← uac_sext32_and_65535 b16]
    jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_divU h16]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_divU h32]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_divU h64]; jvm_auto_step

/-- All 8 `ULong` unsigned remainder/mod methods (`rem` and `mod` across `UByte`, `UShort`, `UInt`, `ULong`). -/
theorem ulong_rem_mod_equiv (a b64 : UInt64) (b8 b16 b32 : UInt32)
    (hb8 : (b8 &&& 255) ≠ 0) (hb16 : (b16 &&& 65535) ≠ 0) (hb32 : b32 ≠ 0) (hb64 : b64 ≠ 0) :
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_rem_prog (uacInitState [(0, .i64 a), (2, .i32 b8)]) =
      some (.i64 (a % (b8 &&& 255).toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_rem_1_prog (uacInitState [(0, .i64 a), (2, .i32 b16)]) =
      some (.i64 (a % (b16 &&& 65535).toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_rem_2_prog (uacInitState [(0, .i64 a), (2, .i32 b32)]) =
      some (.i64 (a % b32.toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_rem_3_prog (uacInitState [(0, .i64 a), (2, .i64 b64)]) =
      some (.i64 (a % b64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_mod_prog (uacInitState [(0, .i64 a), (2, .i32 b8)]) =
      some (.i32 (jvmI2B (a % (b8 &&& 255).toUInt64).toUInt32), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_mod_1_prog (uacInitState [(0, .i64 a), (2, .i32 b16)]) =
      some (.i32 (jvmI2S (a % (b16 &&& 65535).toUInt64).toUInt32), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_mod_2_prog (uacInitState [(0, .i64 a), (2, .i32 b32)]) =
      some (.i32 (a % b32.toUInt64).toUInt32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_mod_3_prog (uacInitState [(0, .i64 a), (2, .i64 b64)]) =
      some (.i64 (a % b64), endSt)) := by
  have h8 : (UInt64.ofBitVec (BitVec.signExtend 64 b8.toBitVec) &&& 255 == 0) = false := by
    rw [uac_sext32_and_255]; exact uac_beq_zero_false_u64 (uac_toUInt64_ne_zero hb8)
  have h16 : (UInt64.ofBitVec (BitVec.signExtend 64 b16.toBitVec) &&& 65535 == 0) = false := by
    rw [uac_sext32_and_65535]; exact uac_beq_zero_false_u64 (uac_toUInt64_ne_zero hb16)
  have h32 : (b32.toUInt64 == 0) = false := uac_beq_zero_false_u64 (uac_toUInt64_ne_zero hb32)
  have h64 := uac_beq_zero_false_u64 hb64
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← uac_sext32_and_255 b8]
    jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_remU h8]; jvm_auto_step
  · rw [← uac_sext32_and_65535 b16]
    jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_remU h16]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_remU h32]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_ulong_rem h64]; jvm_auto_step
  · rw [← uac_sext32_and_255 b8]; unfold jvmI2B
    jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_remU h8]; jvm_auto_step
  · rw [← uac_sext32_and_65535 b16]; unfold jvmI2S
    jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_remU h16]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_remU h32]; jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [uac_runJvmResFast_long_remU h64]; jvm_auto_step

/-- All 6 `ULong` bitwise and shift methods (`shl`, `shr`, `and`, `or`, `xor`, `inv`). -/
theorem ulong_bitwise_shifts_equiv (a b : UInt64) (s : UInt32) :
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_shl_prog (uacInitState [(0, .i64 a), (2, .i32 s)]) =
      some (.i64 (a <<< (s &&& 63).toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_shr_prog (uacInitState [(0, .i64 a), (2, .i32 s)]) =
      some (.i64 (a >>> (s &&& 63).toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_and_prog (uacInitState [(0, .i64 a), (2, .i64 b)]) =
      some (.i64 (a &&& b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_or_prog (uacInitState [(0, .i64 a), (2, .i64 b)]) =
      some (.i64 (a ||| b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_xor_prog (uacInitState [(0, .i64 a), (2, .i64 b)]) =
      some (.i64 (a ^^^ b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_inv_prog (uacInitState [(0, .i64 a)]) =
      some (.i64 (~~~a), endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · rw [← uac_u64_xor_allOnes a]; jvm_prove

/-- `ULong.rangeTo` and `ULong.rangeUntil` (2 methods). -/
theorem ulong_ranges_equiv (a b : UInt64) :
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_rangeTo_prog (uacInitState [(0, .i64 a), (2, .i64 b)]) =
      some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "first" = some (.i64 a) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "last" = some (.i64 b)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_rangeUntil_prog (uacInitState [(0, .i64 a), (2, .i64 b)]) =
      some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "first" = some (.i64 (if b == 0 then 1 else a)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "last" = some (.i64 (if b == 0 then 0 else b - 1))) := by
  refine ⟨?_, ?_⟩
  · jvm_prove
  · cases hb : (b == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      rw [hb]; constructor <;> rfl
    · have hb0 : b = 0 := beq_iff_eq.mp hb
      subst hb0; jvm_prove

/-- All 10 `ULong` primitive/unsigned/floating-point conversion methods. -/
theorem ulong_conversions_equiv (a : UInt64) :
    (∃ endSt, Jvm.runJvmRes uacHooks 10 ULong_toByte_impl_prog (uacInitState [(0, .i64 a)]) =
      some (.i32 (jvmI2B a.toUInt32), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 10 ULong_toShort_impl_prog (uacInitState [(0, .i64 a)]) =
      some (.i32 (jvmI2S a.toUInt32), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 10 ULong_toInt_impl_prog (uacInitState [(0, .i64 a)]) =
      some (.i32 a.toUInt32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 10 ULong_toLong_impl_prog (uacInitState [(0, .i64 a)]) =
      some (.i64 a, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_toUByte_prog (uacInitState [(0, .i64 a)]) =
      some (.i32 (jvmI2B a.toUInt32), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_toUShort_prog (uacInitState [(0, .i64 a)]) =
      some (.i32 (jvmI2S a.toUInt32), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_toUInt_prog (uacInitState [(0, .i64 a)]) =
      some (.i32 a.toUInt32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 10 ULong_toULong_prog (uacInitState [(0, .i64 a)]) =
      some (.i64 a, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_toFloat_impl_prog (uacInitState [(0, .i64 a)]) =
      some (.f32 (ulongToDoubleSpec a).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_toDouble_impl_prog (uacInitState [(0, .i64 a)]) =
      some (.f64 (ulongToDoubleSpec a), endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold jvmI2B; jvm_prove
  · unfold jvmI2S; jvm_prove
  · jvm_prove
  · jvm_prove
  · unfold jvmI2B; jvm_prove
  · unfold jvmI2S; jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- `ULong.toString-impl`, `ULong.toString`, `ULong.hashCode-impl`, and `ULong.hashCode` (4 methods). -/
theorem ulong_toString_hashCode_equiv (a : UInt64) :
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_toString_impl_prog (uacInitState [(0, .i64 a)]) =
      some (.str (ulongToRadixString a 10), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 15 ULong_toString_prog
          (uacInitState [(0, .heapRef 0)] { objects := #[.instance "kotlin/ULong" [("data", .i64 a)]] }) =
        some (.str (ulongToRadixString a 10), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 10 ULong_hashCode_impl_prog (uacInitState [(0, .i64 a)]) =
      some (.i32 (a ^^^ (a >>> 32)).toUInt32, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 15 ULong_hashCode_prog
          (uacInitState [(0, .heapRef 0)] { objects := #[.instance "kotlin/ULong" [("data", .i64 a)]] }) =
        some (.i32 (a ^^^ (a >>> 32)).toUInt32, endSt)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove

/-- `ULong.equals-impl` (for `ULong` and `null`), `ULong.equals`, and `ULong.equals-impl0` (3 methods). -/
theorem ulong_equals_equiv (a b : UInt64) :
    (∃ endSt,
      Jvm.runJvmRes uacHooks 30 ULong_equals_impl_prog
          (uacInitState [(0, .i64 a), (2, .heapRef 0)] { objects := #[.instance "kotlin/ULong" [("data", .i64 b)]] }) =
        some (.i32 (if a == b then 1 else 0), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ULong_equals_impl_prog (uacInitState [(0, .i64 a), (2, .null)]) =
      some (.i32 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 15 ULong_equals_prog
          (uacInitState [(0, .heapRef 0), (1, .heapRef 1)]
            { objects := #[.instance "kotlin/ULong" [("data", .i64 a)], .instance "kotlin/ULong" [("data", .i64 b)]] }) =
        some (.i32 (if a == b then 1 else 0), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ULong_equals_impl0_prog
        (uacInitState [(0, .i64 a), (2, .i64 b)]) =
      some (.i32 (if a == b then 1 else 0), endSt)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hab : (a == b) <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have hlcmp : ((if a == b then (0 : UInt32) else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) == 0) = false := by
        cases a.toBitVec.slt b.toBitVec <;> simp [hab]
      jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough uacHooks hlcmp]
      jvm_auto_step
    · have hlcmp : (if a == b then (0 : UInt32) else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) = 0 := by
        simp [hab]
      jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch uacHooks hlcmp]
      dsimp only [ULong_equals_impl_prog, List.drop]
      jvm_auto_step
  · jvm_prove
  · jvm_prove
  · cases hab : (a == b) <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have hlcmp : ((if a == b then (0 : UInt32) else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) == 0) = false := by
        cases a.toBitVec.slt b.toBitVec <;> simp [hab]
      jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifne_branch uacHooks hlcmp]
      dsimp only [ULong_equals_impl0_prog, List.drop]
      jvm_auto_step
    · have hlcmp : (if a == b then (0 : UInt32) else if a.toBitVec.slt b.toBitVec then 4294967295 else 1) = 0 := by
        simp [hab]
      jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifne_fallthrough uacHooks hlcmp]
      jvm_auto_step

/-! ### Part 3: `kotlin/UnsignedKt` (20 methods) -/

/-- `UnsignedKt.uintCompare` and `UnsignedKt.ulongCompare` implement unsigned comparison via sign-bit XOR. -/
theorem unsignedKt_uintCompare_ulongCompare_equiv (a b : UInt32) (x y : UInt64) :
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UnsignedKt_uintCompare_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (uintCompareSpec a b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UnsignedKt_ulongCompare_prog (uacInitState [(0, .i64 x), (2, .i64 y)]) =
      some (.i32 (ulongCompareSpec x y), endSt)) := by
  refine ⟨?_, ?_⟩
  · rw [← uac_uintCompare_xor_eq a b]; jvm_prove
  · rw [← uac_ulongCompare_xor_eq x y]; jvm_prove

/-- `UnsignedKt.uintDivide` and `UnsignedKt.uintRemainder` widen to non-negative `Long` and compute `a / b`, `a % b`. -/
theorem unsignedKt_uintDivide_uintRemainder_equiv (a b : UInt32) (hb : b ≠ 0) :
    (∃ endSt, Jvm.runJvmRes uacHooks 20 UnsignedKt_uintDivide_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (a / b), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 UnsignedKt_uintRemainder_prog (uacInitState [(0, .i32 a), (1, .i32 b)]) =
      some (.i32 (a % b), endSt)) := by
  have hb64 : (b.toUInt64 == 0) = false := uac_beq_zero_false_u64 (uac_toUInt64_ne_zero hb)
  have ha_lt : a.toUInt64.toNat < 2 ^ 63 := by
    rw [UInt32.toNat_toUInt64]; exact Nat.lt_trans a.toBitVec.isLt (by decide)
  have hb_lt : b.toUInt64.toNat < 2 ^ 63 := by
    rw [UInt32.toNat_toUInt64]; exact Nat.lt_trans b.toBitVec.isLt (by decide)
  have hdiv : (UInt64.ofBitVec (a.toUInt64.toBitVec.sdiv b.toUInt64.toBitVec)).toUInt32 = a / b := by
    rw [uac_u64_sdiv_eq_div ha_lt hb_lt, uac_u32_toUInt64_div]
  have hrem : (UInt64.ofBitVec (a.toUInt64.toBitVec.srem b.toUInt64.toBitVec)).toUInt32 = a % b := by
    rw [uac_u64_srem_eq_mod ha_lt hb_lt, uac_u32_toUInt64_mod]
  refine ⟨?_, ?_⟩
  · rw [← hdiv]
    jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; rw [uac_runJvmResFast_ldiv hb64]; jvm_auto_step
  · rw [← hrem]
    jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; rw [uac_runJvmResFast_lrem hb64]; jvm_auto_step

/-- `UnsignedKt.ulongDivide(a, b)` computes exact unsigned 64-bit quotient `a / b` across all 3 algorithm branches. -/
theorem unsignedKt_ulongDivide_equiv (a b : UInt64) (hb : b ≠ 0) :
    ∃ endSt, Jvm.runJvmRes uacHooks 80 UnsignedKt_ulongDivide_prog
        (uacInitState [(0, .i64 a), (2, .i64 b)]) =
      some (.i64 (a / b), endSt) := by
  have hb0_f : (b == 0) = false := uac_beq_zero_false_u64 hb
  have hb_pos : 0 < b.toNat := by
    cases h : b.toNat with
    | zero => exfalso; apply hb; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h
    | succ _ => omega
  cases hbslt : b.toBitVec.slt (0 : UInt64).toBitVec
  · -- Case 2: 0 < b < 2^63
    have hb_lt : b.toNat < 2 ^ 63 :=
      Nat.lt_of_not_ge fun hge => by
        have h := (uac_u64_slt_zero_iff b).mpr hge
        rw [show (0#64 : BitVec 64) = (0 : UInt64).toBitVec from rfl, hbslt] at h
        exact Bool.noConfusion h
    have hge_b : (0#32).sle (if b == 0 then (0 : UInt32) else if b.toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1).toBitVec = true := by
      simp only [hb0_f, hbslt, Bool.false_eq_true, ↓reduceIte]; decide
    cases haslt : a.toBitVec.slt (0 : UInt64).toBitVec
    · -- Subcase 2a: 0 ≤ a < 2^63 -> direct signed ldiv
      have ha_lt : a.toNat < 2 ^ 63 :=
        Nat.lt_of_not_ge fun hge => by
          have h := (uac_u64_slt_zero_iff a).mpr hge
          rw [show (0#64 : BitVec 64) = (0 : UInt64).toBitVec from rfl, haslt] at h
          exact Bool.noConfusion h
      have hlt_a : (if a == 0 then (0 : UInt32) else if a.toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1).toBitVec.slt 0#32 = false := by
        split
        · decide
        · simp only [haslt, Bool.false_eq_true, ↓reduceIte]; decide
      rw [← uac_u64_sdiv_eq_div ha_lt hb_lt]
      jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      rw [uac_runJvmResFast_ifge_branch hge_b]
      dsimp only [UnsignedKt_ulongDivide_prog, List.drop]
      jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [Jvm.runJvmResFast_iflt_fallthrough uacHooks hlt_a]
      jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [uac_runJvmResFast_ldiv hb0_f]
      jvm_auto_step
    · -- Subcase 2b: a ≥ 2^63 -> halving quotient + 1-step unsigned correction
      have ha_ge : 2 ^ 63 ≤ a.toNat := (uac_u64_slt_zero_iff a).mp haslt
      have ha0_f : (a == 0) = false := by
        apply uac_beq_zero_false_u64; intro h; subst h; simp at ha_ge
      have hlt_a : (if a == 0 then (0 : UInt32) else if a.toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1).toBitVec.slt 0#32 = true := by
        simp only [ha0_f, haslt, Bool.false_eq_true, ↓reduceIte]; decide
      have ha_half_lt : (a >>> ((1 : UInt32) &&& 63).toUInt64).toNat < 2 ^ 63 := by
        change (a >>> 1).toNat < 2 ^ 63
        rw [UInt64.toNat_shiftRight]
        have : (1 : UInt64).toNat % 64 = 1 := by decide
        rw [this]; simp [Nat.shiftRight_eq_div_pow]
        have ha_lt64 : a.toNat < 2 ^ 64 := a.toBitVec.isLt; omega
      have hsdiv_eq : UInt64.ofBitVec ((a >>> ((1 : UInt32) &&& 63).toUInt64).toBitVec.sdiv b.toBitVec) =
          (a >>> ((1 : UInt32) &&& 63).toUInt64) / b := uac_u64_sdiv_eq_div ha_half_lt hb_lt
      let q : UInt64 := ((a >>> ((1 : UInt32) &&& 63).toUInt64) / b) <<< ((1 : UInt32) &&& 63).toUInt64
      let r : UInt64 := a - q * b
      have harith : q + (if r < b then 0 else 1) = a / b := (uac_u64_div_halving_arith ha_ge hb_pos hb_lt).1
      rw [← harith]
      by_cases hrb : r < b
      · have hcmp : (if r == b then (0 : UInt32) else if r < b then 4294967295 else 1).toBitVec.slt 0#32 = true := by
          have hne : (r == b) = false :=
            Jvm.beq_false_of_ne' (fun h => by rw [h] at hrb; exact Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp hrb))
          simp [hne, hrb]
        simp only [hrb, ↓reduceIte]
        jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
        jvm_auto_step
        rw [uac_runJvmResFast_ifge_branch hge_b]
        dsimp only [UnsignedKt_ulongDivide_prog, List.drop]
        jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
        rw [Jvm.runJvmResFast_iflt_branch uacHooks hlt_a]
        dsimp only [UnsignedKt_ulongDivide_prog, List.drop]
        jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
        rw [uac_runJvmResFast_ldiv hb0_f, hsdiv_eq]
        jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
        rw [Jvm.runJvmResFast_iflt_branch uacHooks hcmp]
        dsimp only [UnsignedKt_ulongDivide_prog, List.drop]
        jvm_auto_step
      · have hcmp : (if r == b then (0 : UInt32) else if r < b then 4294967295 else 1).toBitVec.slt 0#32 = false := by
          split <;> decide
        simp only [hrb, ↓reduceIte]
        jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
        jvm_auto_step
        rw [uac_runJvmResFast_ifge_branch hge_b]
        dsimp only [UnsignedKt_ulongDivide_prog, List.drop]
        jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
        rw [Jvm.runJvmResFast_iflt_branch uacHooks hlt_a]
        dsimp only [UnsignedKt_ulongDivide_prog, List.drop]
        jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
        rw [uac_runJvmResFast_ldiv hb0_f, hsdiv_eq]
        jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
        rw [Jvm.runJvmResFast_iflt_fallthrough uacHooks hcmp]
        jvm_auto_step
  · -- Case 1: b ≥ 2^63 -> quotient is 0 if a < b else 1
    have hb_ge : 2 ^ 63 ≤ b.toNat := (uac_u64_slt_zero_iff b).mp hbslt
    have hge_b : (0#32).sle (if b == 0 then (0 : UInt32) else if b.toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1).toBitVec = false := by
      simp only [hb0_f, hbslt, Bool.false_eq_true, ↓reduceIte]; decide
    by_cases hab : a < b
    · have hdiv0 : a / b = 0 := by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (a / b).toNat = 0
        rw [UInt64.toNat_div, Nat.div_eq_of_lt (UInt64.lt_iff_toNat_lt.mp hab)]
      have hge_ab : (0#32).sle (if a == b then (0 : UInt32) else if a < b then 4294967295 else 1).toBitVec = false := by
        have hne : (a == b) = false := Jvm.beq_false_of_ne'
          (fun h => by subst h; exact Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp hab))
        simp [hne, hab]
      rw [hdiv0]
      jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      rw [uac_runJvmResFast_ifge_fallthrough hge_b]
      jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [uac_runJvmResFast_ifge_fallthrough hge_ab]
      jvm_auto_step
    · have hdiv1 : a / b = 1 := by
        have hle : b.toNat ≤ a.toNat := Nat.le_of_not_lt (fun h => hab (UInt64.lt_iff_toNat_lt.mpr h))
        have ha_lt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (a / b).toNat = 1
        rw [UInt64.toNat_div]
        have h1 : a.toNat = 1 * b.toNat + (a.toNat - b.toNat) := by omega
        rw [h1, Nat.mul_comm 1 b.toNat, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hge_ab : (0#32).sle (if a == b then (0 : UInt32) else if a < b then 4294967295 else 1).toBitVec = true := by
        split <;> decide
      rw [hdiv1]
      jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      rw [uac_runJvmResFast_ifge_fallthrough hge_b]
      jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [uac_runJvmResFast_ifge_branch hge_ab]
      dsimp only [UnsignedKt_ulongDivide_prog, List.drop]
      jvm_auto_step

/-- `UnsignedKt.ulongRemainder(a, b)` computes exact unsigned 64-bit remainder `a % b` across all 3 algorithm branches. -/
theorem unsignedKt_ulongRemainder_equiv (a b : UInt64) (hb : b ≠ 0) :
    ∃ endSt, Jvm.runJvmRes uacHooks 80 UnsignedKt_ulongRemainder_prog
        (uacInitState [(0, .i64 a), (2, .i64 b)]) =
      some (.i64 (a % b), endSt) := by
  have hb0_f : (b == 0) = false := uac_beq_zero_false_u64 hb
  have hb_pos : 0 < b.toNat := by
    cases h : b.toNat with
    | zero => exfalso; apply hb; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h
    | succ _ => omega
  cases hbslt : b.toBitVec.slt (0 : UInt64).toBitVec
  · -- Case 2: 0 < b < 2^63
    have hb_lt : b.toNat < 2 ^ 63 :=
      Nat.lt_of_not_ge fun hge => by
        have h := (uac_u64_slt_zero_iff b).mpr hge
        rw [show (0#64 : BitVec 64) = (0 : UInt64).toBitVec from rfl, hbslt] at h
        exact Bool.noConfusion h
    have hge_b : (0#32).sle (if b == 0 then (0 : UInt32) else if b.toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1).toBitVec = true := by
      simp only [hb0_f, hbslt, Bool.false_eq_true, ↓reduceIte]; decide
    cases haslt : a.toBitVec.slt (0 : UInt64).toBitVec
    · -- Subcase 2a: 0 ≤ a < 2^63 -> direct signed lrem
      have ha_lt : a.toNat < 2 ^ 63 :=
        Nat.lt_of_not_ge fun hge => by
          have h := (uac_u64_slt_zero_iff a).mpr hge
          rw [show (0#64 : BitVec 64) = (0 : UInt64).toBitVec from rfl, haslt] at h
          exact Bool.noConfusion h
      have hlt_a : (if a == 0 then (0 : UInt32) else if a.toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1).toBitVec.slt 0#32 = false := by
        split
        · decide
        · simp only [haslt, Bool.false_eq_true, ↓reduceIte]; decide
      rw [← uac_u64_srem_eq_mod ha_lt hb_lt]
      jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      rw [uac_runJvmResFast_ifge_branch hge_b]
      dsimp only [UnsignedKt_ulongRemainder_prog, List.drop]
      jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [Jvm.runJvmResFast_iflt_fallthrough uacHooks hlt_a]
      jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [uac_runJvmResFast_lrem hb0_f]
      jvm_auto_step
    · -- Subcase 2b: a ≥ 2^63 -> halving remainder + 1-step unsigned subtraction
      have ha_ge : 2 ^ 63 ≤ a.toNat := (uac_u64_slt_zero_iff a).mp haslt
      have ha0_f : (a == 0) = false := by
        apply uac_beq_zero_false_u64; intro h; subst h; simp at ha_ge
      have hlt_a : (if a == 0 then (0 : UInt32) else if a.toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1).toBitVec.slt 0#32 = true := by
        simp only [ha0_f, haslt, Bool.false_eq_true, ↓reduceIte]; decide
      have ha_half_lt : (a >>> ((1 : UInt32) &&& 63).toUInt64).toNat < 2 ^ 63 := by
        change (a >>> 1).toNat < 2 ^ 63
        rw [UInt64.toNat_shiftRight]
        have : (1 : UInt64).toNat % 64 = 1 := by decide
        rw [this]; simp [Nat.shiftRight_eq_div_pow]
        have ha_lt64 : a.toNat < 2 ^ 64 := a.toBitVec.isLt; omega
      have hsdiv_eq : UInt64.ofBitVec ((a >>> ((1 : UInt32) &&& 63).toUInt64).toBitVec.sdiv b.toBitVec) =
          (a >>> ((1 : UInt32) &&& 63).toUInt64) / b := uac_u64_sdiv_eq_div ha_half_lt hb_lt
      let q : UInt64 := ((a >>> ((1 : UInt32) &&& 63).toUInt64) / b) <<< ((1 : UInt32) &&& 63).toUInt64
      let r : UInt64 := a - q * b
      have harith : r - (if r < b then 0 else b) = a % b := (uac_u64_div_halving_arith ha_ge hb_pos hb_lt).2
      rw [← harith]
      by_cases hrb : r < b
      · have hcmp : (if r == b then (0 : UInt32) else if r < b then 4294967295 else 1).toBitVec.slt 0#32 = true := by
          have hne : (r == b) = false := Jvm.beq_false_of_ne'
            (fun h => by rw [h] at hrb; exact Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp hrb))
          simp [hne, hrb]
        simp only [hrb, ↓reduceIte]
        jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
        jvm_auto_step
        rw [uac_runJvmResFast_ifge_branch hge_b]
        dsimp only [UnsignedKt_ulongRemainder_prog, List.drop]
        jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
        rw [Jvm.runJvmResFast_iflt_branch uacHooks hlt_a]
        dsimp only [UnsignedKt_ulongRemainder_prog, List.drop]
        jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
        rw [uac_runJvmResFast_ldiv hb0_f, hsdiv_eq]
        jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
        rw [Jvm.runJvmResFast_iflt_branch uacHooks hcmp]
        dsimp only [UnsignedKt_ulongRemainder_prog, List.drop]
        jvm_auto_step
      · have hcmp : (if r == b then (0 : UInt32) else if r < b then 4294967295 else 1).toBitVec.slt 0#32 = false := by
          split <;> decide
        simp only [hrb, ↓reduceIte]
        jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
        jvm_auto_step
        rw [uac_runJvmResFast_ifge_branch hge_b]
        dsimp only [UnsignedKt_ulongRemainder_prog, List.drop]
        jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
        rw [Jvm.runJvmResFast_iflt_branch uacHooks hlt_a]
        dsimp only [UnsignedKt_ulongRemainder_prog, List.drop]
        jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
        rw [uac_runJvmResFast_ldiv hb0_f, hsdiv_eq]
        jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
        rw [Jvm.runJvmResFast_iflt_fallthrough uacHooks hcmp]
        jvm_auto_step
  · -- Case 1: b ≥ 2^63 -> remainder is a if a < b else a - b
    have hb_ge : 2 ^ 63 ≤ b.toNat := (uac_u64_slt_zero_iff b).mp hbslt
    have hge_b : (0#32).sle (if b == 0 then (0 : UInt32) else if b.toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1).toBitVec = false := by
      simp only [hb0_f, hbslt, Bool.false_eq_true, ↓reduceIte]; decide
    by_cases hab : a < b
    · have hrem_a : a % b = a := by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (a % b).toNat = a.toNat
        rw [UInt64.toNat_mod, Nat.mod_eq_of_lt (UInt64.lt_iff_toNat_lt.mp hab)]
      have hge_ab : (0#32).sle (if a == b then (0 : UInt32) else if a < b then 4294967295 else 1).toBitVec = false := by
        have hne : (a == b) = false := Jvm.beq_false_of_ne'
          (fun h => by subst h; exact Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp hab))
        simp [hne, hab]
      rw [hrem_a]
      jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      rw [uac_runJvmResFast_ifge_fallthrough hge_b]
      jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [uac_runJvmResFast_ifge_fallthrough hge_ab]
      jvm_auto_step
    · have hrem_sub : a % b = a - b := by
        have hle : b.toNat ≤ a.toNat := Nat.le_of_not_lt (fun h => hab (UInt64.lt_iff_toNat_lt.mpr h))
        have ha_lt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (a % b).toNat = (a - b).toNat
        rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr hle)]
        have h1 : a.toNat = 1 * b.toNat + (a.toNat - b.toNat) := by omega
        rw [h1, Nat.mul_comm 1 b.toNat, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
      have hge_ab : (0#32).sle (if a == b then (0 : UInt32) else if a < b then 4294967295 else 1).toBitVec = true := by
        split <;> decide
      rw [hrem_sub]
      jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      rw [uac_runJvmResFast_ifge_fallthrough hge_b]
      jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [uac_runJvmResFast_ifge_branch hge_ab]
      dsimp only [UnsignedKt_ulongRemainder_prog, List.drop]
      jvm_auto_step

/-- Straight-line `UnsignedKt` conversion helpers (8 methods). -/
theorem unsignedKt_conversions_simple_equiv (a : UInt32) (x : UInt64) (f : Float32) :
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UnsignedKt_uintToULong_prog (uacInitState [(0, .i32 a)]) =
      some (.i64 a.toUInt64, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UnsignedKt_uintToLong_prog (uacInitState [(0, .i32 a)]) =
      some (.i64 a.toUInt64, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UnsignedKt_uintToFloat_prog (uacInitState [(0, .i32 a)]) =
      some (.f32 (uintToDoubleSpec a).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UnsignedKt_floatToUInt_prog (uacInitState [(0, .f32 f)]) =
      some (.i32 (doubleToUIntSpec f.toFloat), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 25 UnsignedKt_uintToDouble_prog (uacInitState [(0, .i32 a)]) =
      some (.f64 (uintToDoubleSpec a), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UnsignedKt_ulongToFloat_prog (uacInitState [(0, .i64 x)]) =
      some (.f32 (ulongToDoubleSpec x).toFloat32, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UnsignedKt_floatToULong_prog (uacInitState [(0, .f32 f)]) =
      some (.i64 (doubleToULongSpec f.toFloat), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 25 UnsignedKt_ulongToDouble_prog (uacInitState [(0, .i64 x)]) =
      some (.f64 (ulongToDoubleSpec x), endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · unfold uintToDoubleSpec; jvm_prove
  · jvm_prove
  · jvm_prove
  · unfold ulongToDoubleSpec; jvm_prove

/-- `UnsignedKt.doubleToUInt(Double): UInt` handles NaN, `≤ 0`, `≥ UInt.MAX`, `≤ Int.MAX`, and `(Int.MAX, UInt.MAX)`. -/
theorem unsignedKt_doubleToUInt_equiv (d : Float) :
    ∃ endSt, Jvm.runJvmRes uacHooks 50 UnsignedKt_doubleToUInt_prog (uacInitState [(0, .f64 d)]) =
      some (.i32 (doubleToUIntSpec d), endSt) := by
  unfold doubleToUIntSpec dblUIntMax dblIntMax
  cases hnan : d.isNaN
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h0 : (0#32).slt (if d < 0.0 then (4294967295 : UInt32) else if d == 0.0 then 0 else 1).toBitVec
    · simp only [Bool.not_false, ↓reduceIte]
      jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      have hnan0 : (if d.isNaN = true then (1 : UInt32) else 0) = 0 := by simp [hnan]
      rw [Jvm.runJvmResFast_ifeq_branch uacHooks hnan0]
      dsimp only [UnsignedKt_doubleToUInt_prog, List.drop]
      jvm_auto_step
      rw [uac_runJvmResFast_ifgt_fallthrough h0]
      jvm_auto_step
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hmax : (if Float.ofBits 4751297606873776128 < d then (1 : UInt32)
          else if d == Float.ofBits 4751297606873776128 then 0 else 4294967295).toBitVec.slt 0#32
      · simp only [Bool.not_false, ↓reduceIte]
        jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
        jvm_auto_step
        have hnan0 : (if d.isNaN = true then (1 : UInt32) else 0) = 0 := by simp [hnan]
        rw [Jvm.runJvmResFast_ifeq_branch uacHooks hnan0]
        dsimp only [UnsignedKt_doubleToUInt_prog, List.drop]
        jvm_auto_step
        rw [uac_runJvmResFast_ifgt_branch h0]
        dsimp only [UnsignedKt_doubleToUInt_prog, List.drop]
        jvm_auto_step
        rw [Jvm.runJvmResFast_iflt_fallthrough uacHooks hmax]
        jvm_auto_step
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hint : (0#32).slt (if d < Float.ofBits 4746794007244308480 then (4294967295 : UInt32)
            else if d == Float.ofBits 4746794007244308480 then 0 else 1).toBitVec
        · simp only [Bool.not_false, ↓reduceIte]
          jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
          jvm_auto_step
          have hnan0 : (if d.isNaN = true then (1 : UInt32) else 0) = 0 := by simp [hnan]
          rw [Jvm.runJvmResFast_ifeq_branch uacHooks hnan0]
          dsimp only [UnsignedKt_doubleToUInt_prog, List.drop]
          jvm_auto_step
          rw [uac_runJvmResFast_ifgt_branch h0]
          dsimp only [UnsignedKt_doubleToUInt_prog, List.drop]
          jvm_auto_step
          rw [Jvm.runJvmResFast_iflt_branch uacHooks hmax]
          dsimp only [UnsignedKt_doubleToUInt_prog, List.drop]
          jvm_auto_step
          rw [uac_runJvmResFast_ifgt_fallthrough hint]
          jvm_auto_step
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
          jvm_auto_step
          have hnan0 : (if d.isNaN = true then (1 : UInt32) else 0) = 0 := by simp [hnan]
          rw [Jvm.runJvmResFast_ifeq_branch uacHooks hnan0]
          dsimp only [UnsignedKt_doubleToUInt_prog, List.drop]
          jvm_auto_step
          rw [uac_runJvmResFast_ifgt_branch h0]
          dsimp only [UnsignedKt_doubleToUInt_prog, List.drop]
          jvm_auto_step
          rw [Jvm.runJvmResFast_iflt_branch uacHooks hmax]
          dsimp only [UnsignedKt_doubleToUInt_prog, List.drop]
          jvm_auto_step
          rw [uac_runJvmResFast_ifgt_branch hint]
          dsimp only [UnsignedKt_doubleToUInt_prog, List.drop]
          jvm_auto_step
  · simp only [↓reduceIte]
    jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
    have hnan1 : ((if d.isNaN = true then (1 : UInt32) else 0) == 0) = false := by simp [hnan]
    rw [Jvm.runJvmResFast_ifeq_fallthrough uacHooks hnan1]
    jvm_auto_step

/-- `UnsignedKt.doubleToULong(Double): ULong` handles NaN, `≤ 0`, `≥ 2^64`, `< 2^63`, and `[2^63, 2^64)`. -/
theorem unsignedKt_doubleToULong_equiv (d : Float) :
    ∃ endSt, Jvm.runJvmRes uacHooks 50 UnsignedKt_doubleToULong_prog (uacInitState [(0, .f64 d)]) =
      some (.i64 (doubleToULongSpec d), endSt) := by
  unfold doubleToULongSpec dblULongMax dblLongSignBit
  cases hnan : d.isNaN
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h0 : (0#32).slt (if d < 0.0 then (4294967295 : UInt32) else if d == 0.0 then 0 else 1).toBitVec
    · simp only [Bool.not_false, ↓reduceIte]
      jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      have hnan0 : (if d.isNaN = true then (1 : UInt32) else 0) = 0 := by simp [hnan]
      rw [Jvm.runJvmResFast_ifeq_branch uacHooks hnan0]
      dsimp only [UnsignedKt_doubleToULong_prog, List.drop]
      jvm_auto_step
      rw [uac_runJvmResFast_ifgt_fallthrough h0]
      jvm_auto_step
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hmax : (if Float.ofBits 4895412794951729152 < d then (1 : UInt32)
          else if d == Float.ofBits 4895412794951729152 then 0 else 4294967295).toBitVec.slt 0#32
      · simp only [Bool.not_false, ↓reduceIte]
        jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
        jvm_auto_step
        have hnan0 : (if d.isNaN = true then (1 : UInt32) else 0) = 0 := by simp [hnan]
        rw [Jvm.runJvmResFast_ifeq_branch uacHooks hnan0]
        dsimp only [UnsignedKt_doubleToULong_prog, List.drop]
        jvm_auto_step
        rw [uac_runJvmResFast_ifgt_branch h0]
        dsimp only [UnsignedKt_doubleToULong_prog, List.drop]
        jvm_auto_step
        rw [Jvm.runJvmResFast_iflt_fallthrough uacHooks hmax]
        jvm_auto_step
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hsign : (0#32).sle (if d < Float.ofBits 4890909195324358656 then (4294967295 : UInt32)
            else if d == Float.ofBits 4890909195324358656 then 0 else 1).toBitVec
        · simp only [Bool.not_false, ↓reduceIte]
          jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
          jvm_auto_step
          have hnan0 : (if d.isNaN = true then (1 : UInt32) else 0) = 0 := by simp [hnan]
          rw [Jvm.runJvmResFast_ifeq_branch uacHooks hnan0]
          dsimp only [UnsignedKt_doubleToULong_prog, List.drop]
          jvm_auto_step
          rw [uac_runJvmResFast_ifgt_branch h0]
          dsimp only [UnsignedKt_doubleToULong_prog, List.drop]
          jvm_auto_step
          rw [Jvm.runJvmResFast_iflt_branch uacHooks hmax]
          dsimp only [UnsignedKt_doubleToULong_prog, List.drop]
          jvm_auto_step
          rw [uac_runJvmResFast_ifge_fallthrough hsign]
          jvm_auto_step
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
          jvm_auto_step
          have hnan0 : (if d.isNaN = true then (1 : UInt32) else 0) = 0 := by simp [hnan]
          rw [Jvm.runJvmResFast_ifeq_branch uacHooks hnan0]
          dsimp only [UnsignedKt_doubleToULong_prog, List.drop]
          jvm_auto_step
          rw [uac_runJvmResFast_ifgt_branch h0]
          dsimp only [UnsignedKt_doubleToULong_prog, List.drop]
          jvm_auto_step
          rw [Jvm.runJvmResFast_iflt_branch uacHooks hmax]
          dsimp only [UnsignedKt_doubleToULong_prog, List.drop]
          jvm_auto_step
          rw [uac_runJvmResFast_ifge_branch hsign]
          dsimp only [UnsignedKt_doubleToULong_prog, List.drop]
          jvm_auto_step
  · simp only [↓reduceIte]
    jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
    have hnan1 : ((if d.isNaN = true then (1 : UInt32) else 0) == 0) = false := by simp [hnan]
    rw [Jvm.runJvmResFast_ifeq_fallthrough uacHooks hnan1]
    jvm_auto_step

/-- `UnsignedKt.uintToString`, `uintToString(base)`, and `ulongToString` wrapper methods (3 methods). -/
theorem unsignedKt_toString_wrappers_equiv (a radix : UInt32) (x : UInt64)
    (hr2 : 2 ≤ radix.toNat) (hr36 : radix.toNat ≤ 36) :
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UnsignedKt_uintToString_prog (uacInitState [(0, .i32 a)]) =
      some (.str (Jvm.i64ToDecimalString a.toUInt64), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UnsignedKt_uintToString_1_prog
        (uacInitState [(0, .i32 a), (1, .i32 radix)]) =
      some (.str (ulongToRadixString a.toUInt64 radix), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 UnsignedKt_ulongToString_prog (uacInitState [(0, .i64 x)]) =
      some (.str (ulongToRadixString x 10), endSt)) := by
  refine ⟨?_, ?_, ?_⟩
  · jvm_prove
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
    rw [uac_runJvmResFast_ulongToString hr2 hr36]
    jvm_auto_step
  · jvm_prove

/-- `UnsignedKt.ulongToString(v, base)` formats arbitrary `ULong` in any valid radix `2 ≤ base ≤ 36`. -/
theorem unsignedKt_ulongToString_radix_equiv (v : UInt64) (radix : UInt32)
    (hr2 : 2 ≤ radix.toNat) (hr36 : radix.toNat ≤ 36) :
    ∃ endSt, Jvm.runJvmRes uacHooks 80 UnsignedKt_ulongToString_1_prog
        (uacInitState [(0, .i64 v), (2, .i32 radix)]) =
      some (.str (ulongToRadixString v radix), endSt) := by
  have hr_small : radix.toNat < 2 ^ 31 := by omega
  have hsext : UInt64.ofBitVec (BitVec.signExtend 64 radix.toBitVec) = radix.toUInt64 :=
    uac_sext32_small radix hr_small
  have hb_pos : 0 < radix.toUInt64.toNat := by rw [UInt32.toNat_toUInt64]; omega
  have hb_lt : radix.toUInt64.toNat < 2 ^ 63 := by rw [UInt32.toNat_toUInt64]; omega
  have hb_ne0 : (radix.toUInt64 == 0) = false := by
    apply uac_beq_zero_false_u64; intro h
    have h1 := congrArg UInt64.toNat h
    rw [UInt32.toNat_toUInt64] at h1; change radix.toNat = 0 at h1; omega
  cases hvslt : v.toBitVec.slt (0 : UInt64).toBitVec
  · -- Non-negative path (v < 2^63)
    have hlt_v : (if v == 0 then (0 : UInt32) else if v.toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1).toBitVec.slt 0#32 = false := by
      split
      · decide
      · simp only [hvslt, Bool.false_eq_true, ↓reduceIte]; decide
    have hstr : longToRadixString v radix = ulongToRadixString v radix := by
      unfold longToRadixString ulongToRadixString
      have hv0' : v.toBitVec.slt 0#64 = false := hvslt
      simp [hv0']
    rw [← hstr]
    jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
    rw [Jvm.runJvmResFast_iflt_fallthrough uacHooks hlt_v]
    jvm_auto_step; dsimp only; simp +decide only [Jvm.setLocal, ↓reduceIte]
    rw [uac_runJvmResFast_checkRadix hr2 hr36, uac_runJvmResFast_longToStringRadix hr2 hr36]
    jvm_auto_step
  · -- High-bit-set path (v ≥ 2^63): divide by base via halving, adjust if rem ≥ base, concatenate
    have hv_ge : 2 ^ 63 ≤ v.toNat := (uac_u64_slt_zero_iff v).mp hvslt
    have hv0_f : (v == 0) = false := by
      apply uac_beq_zero_false_u64; intro h; subst h; simp at hv_ge
    have hlt_v : (if v == 0 then (0 : UInt32) else if v.toBitVec.slt (0 : UInt64).toBitVec then 4294967295 else 1).toBitVec.slt 0#32 = true := by
      simp only [hv0_f, hvslt, Bool.false_eq_true, ↓reduceIte]; decide
    have hv_half_lt : (v >>> ((1 : UInt32) &&& 63).toUInt64).toNat < 2 ^ 63 := by
      change (v >>> 1).toNat < 2 ^ 63
      rw [UInt64.toNat_shiftRight]
      have : (1 : UInt64).toNat % 64 = 1 := by decide
      rw [this]; simp [Nat.shiftRight_eq_div_pow]
      have hv_lt64 : v.toNat < 2 ^ 64 := v.toBitVec.isLt; omega
    have hsdiv_eq : UInt64.ofBitVec ((v >>> ((1 : UInt32) &&& 63).toUInt64).toBitVec.sdiv radix.toUInt64.toBitVec) =
        (v >>> ((1 : UInt32) &&& 63).toUInt64) / radix.toUInt64 := uac_u64_sdiv_eq_div hv_half_lt hb_lt
    let q : UInt64 := ((v >>> ((1 : UInt32) &&& 63).toUInt64) / radix.toUInt64) <<< ((1 : UInt32) &&& 63).toUInt64
    let r : UInt64 := v - q * radix.toUInt64
    have harith := uac_u64_div_halving_arith hv_ge hb_pos hb_lt
    have hr_lt_2b : r.toNat < 2 * radix.toUInt64.toNat := by
      have hr_mod : (r - (if r < radix.toUInt64 then 0 else radix.toUInt64)) = v % radix.toUInt64 := harith.2
      by_cases hrb : r < radix.toUInt64
      · have := UInt64.lt_iff_toNat_lt.mp hrb; omega
      · have hge : radix.toUInt64.toNat ≤ r.toNat :=
          Nat.le_of_not_lt (fun h => hrb (UInt64.lt_iff_toNat_lt.mpr h))
        simp only [hrb, ↓reduceIte] at hr_mod
        have h1 := congrArg UInt64.toNat hr_mod
        rw [UInt64.toNat_sub_of_le r radix.toUInt64 (UInt64.le_iff_toNat_le.mpr hge), UInt64.toNat_mod] at h1
        have h2 : v.toNat % radix.toUInt64.toNat < radix.toUInt64.toNat := Nat.mod_lt _ hb_pos
        omega
    have hr_lt_sign : r.toNat < 2 ^ 63 := by
      have hrb_nat : radix.toUInt64.toNat = radix.toNat := UInt32.toNat_toUInt64 radix
      omega
    have hslt_iff : r.toBitVec.slt radix.toUInt64.toBitVec = decide (r < radix.toUInt64) := by
      rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
      have h1 : 2 * r.toBitVec.toNat < 2 ^ 64 := by change 2 * r.toNat < 2 ^ 64; omega
      have h2 : 2 * radix.toUInt64.toBitVec.toNat < 2 ^ 64 := by
        change 2 * radix.toUInt64.toNat < 2 ^ 64; omega
      simp only [h1, h2, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
      change (r.toNat : Int) < (radix.toUInt64.toNat : Int) ↔ r.toNat < radix.toUInt64.toNat
      omega
    rw [← uac_ulongToRadixString_split v radix hv_ge hr2 hr36]
    by_cases hrb : r < radix.toUInt64
    · have hq_eq : q = v / radix.toUInt64 := by
        have h : q + (if r < radix.toUInt64 then 0 else 1) = v / radix.toUInt64 := harith.1
        simp only [hrb, ↓reduceIte, UInt64.add_zero] at h; exact h
      have hr_eq : r = v % radix.toUInt64 := by
        have h : r - (if r < radix.toUInt64 then 0 else radix.toUInt64) = v % radix.toUInt64 := harith.2
        simp only [hrb, ↓reduceIte, UInt64.sub_zero] at h; exact h
      have hcmp : (if r == radix.toUInt64 then (0 : UInt32)
          else if r.toBitVec.slt radix.toUInt64.toBitVec then 4294967295 else 1).toBitVec.slt 0#32 = true := by
        have hne : (r == radix.toUInt64) = false := Jvm.beq_false_of_ne'
          (fun h => by rw [h] at hrb; exact Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp hrb))
        simp only [hne, hslt_iff, decide_eq_true hrb, Bool.false_eq_true, ↓reduceIte]; decide
      rw [← hq_eq, ← hr_eq]
      have hcmp' : (if v - q * UInt64.ofBitVec (BitVec.signExtend 64 radix.toBitVec) ==
            UInt64.ofBitVec (BitVec.signExtend 64 radix.toBitVec) then (0 : UInt32)
          else if (v - q * UInt64.ofBitVec (BitVec.signExtend 64 radix.toBitVec)).toBitVec.slt
            (UInt64.ofBitVec (BitVec.signExtend 64 radix.toBitVec)).toBitVec then 4294967295 else 1).toBitVec.slt 0#32 = true := by
        rw [hsext]; exact hcmp
      dsimp only [q] at hcmp'
      jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      rw [Jvm.runJvmResFast_iflt_branch uacHooks hlt_v]
      dsimp only [UnsignedKt_ulongToString_1_prog, List.drop]
      jvm_auto_step; dsimp only
      rw [hsext, uac_runJvmResFast_ldiv hb_ne0, hsdiv_eq]
      jvm_auto_step; dsimp only
      rw [Jvm.runJvmResFast_iflt_branch uacHooks hcmp']
      dsimp only [UnsignedKt_ulongToString_1_prog, List.drop]
      jvm_auto_step; dsimp only; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [hsext]
      rw [uac_runJvmResFast_checkRadix hr2 hr36, uac_runJvmResFast_longToStringRadix hr2 hr36]
      jvm_auto_step; dsimp only; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [uac_runJvmResFast_checkRadix hr2 hr36, uac_runJvmResFast_longToStringRadix hr2 hr36]
      jvm_auto_step
    · have hq_eq : q + 1 = v / radix.toUInt64 := by
        have h : q + (if r < radix.toUInt64 then 0 else 1) = v / radix.toUInt64 := harith.1
        simp only [hrb, ↓reduceIte] at h; exact h
      have hr_eq : r - radix.toUInt64 = v % radix.toUInt64 := by
        have h : r - (if r < radix.toUInt64 then 0 else radix.toUInt64) = v % radix.toUInt64 := harith.2
        simp only [hrb, ↓reduceIte] at h; exact h
      have hcmp : (if r == radix.toUInt64 then (0 : UInt32)
          else if r.toBitVec.slt radix.toUInt64.toBitVec then 4294967295 else 1).toBitVec.slt 0#32 = false := by
        split
        · decide
        · simp only [hslt_iff, decide_eq_false hrb, Bool.false_eq_true, ↓reduceIte]; decide
      rw [← hq_eq, ← hr_eq]
      have hcmp' : (if v - q * UInt64.ofBitVec (BitVec.signExtend 64 radix.toBitVec) ==
            UInt64.ofBitVec (BitVec.signExtend 64 radix.toBitVec) then (0 : UInt32)
          else if (v - q * UInt64.ofBitVec (BitVec.signExtend 64 radix.toBitVec)).toBitVec.slt
            (UInt64.ofBitVec (BitVec.signExtend 64 radix.toBitVec)).toBitVec then 4294967295 else 1).toBitVec.slt 0#32 = false := by
        rw [hsext]; exact hcmp
      dsimp only [q] at hcmp'
      jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      rw [Jvm.runJvmResFast_iflt_branch uacHooks hlt_v]
      dsimp only [UnsignedKt_ulongToString_1_prog, List.drop]
      jvm_auto_step; dsimp only
      rw [hsext, uac_runJvmResFast_ldiv hb_ne0, hsdiv_eq]
      jvm_auto_step; dsimp only
      rw [Jvm.runJvmResFast_iflt_fallthrough uacHooks hcmp']
      jvm_auto_step; dsimp only; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [hsext]
      rw [uac_runJvmResFast_checkRadix hr2 hr36, uac_runJvmResFast_longToStringRadix hr2 hr36]
      jvm_auto_step; dsimp only; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [uac_runJvmResFast_checkRadix hr2 hr36, uac_runJvmResFast_longToStringRadix hr2 hr36]
      jvm_auto_step

/-! ### Part 4: `kotlin/comparisons/ComparisonsKt` & `ComparisonsKt__ComparisonsKt` (31 methods) -/

/-- Constructors `ComparisonsKt.<init>` and `ComparisonsKt__ComparisonsKt.<init>` (2 methods). -/
theorem comparisonsKt_init_equiv :
    (∃ endSt,
      Jvm.runJvmRes uacHooks 10 ComparisonsKt_init_prog
          (uacInitState [(0, .heapRef 0)] { objects := #[.instance "kotlin/comparisons/ComparisonsKt" []] }) =
        some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 10 ComparisonsKt__ComparisonsKt_init_prog
          (uacInitState [(0, .heapRef 0)]
            { objects := #[.instance "kotlin/comparisons/ComparisonsKt__ComparisonsKt" []] }) =
        some (.unit, endSt)) := by
  refine ⟨?_, ?_⟩ <;> jvm_prove

/-- `ComparisonsKt__ComparisonsKt.compareValues(a, b)` handles all 4 null/non-null combinations. -/
theorem comparisonsKt_compareValues_equiv (cmp : Nat → Nat → UInt32) (a b : Option Nat) :
    let env : UacEnv := { compareToFn := cmp }
    ∃ endSt, Jvm.runJvmRes uacHooks 25 ComparisonsKt__ComparisonsKt_compareValues_prog
        (uacInitState [(0, uacComparableOptVal a), (1, uacComparableOptVal b)] {} env) =
      some (.i32 (compareValuesOptSpec cmp a b), endSt) := by
  intro env
  cases a <;> cases b <;> jvm_prove

/-- Single-selector `compareValuesBy(a, b, selector)` and `compareValuesBy(a, b, comparator, selector)` (2 methods). -/
theorem comparisonsKt_compareValuesBy_single_equiv
    (cmp : Nat → Nat → UInt32) (compFn : Nat → Jvm.JvmVal UacExt → Jvm.JvmVal UacExt → UInt32)
    (selOpt : Nat → Jvm.JvmVal UacExt → Option Nat)
    (selVal : Nat → Jvm.JvmVal UacExt → Jvm.JvmVal UacExt)
    (a b : Jvm.JvmVal UacExt) (fid cid : Nat) :
    (∃ endSt,
      Jvm.runJvmRes uacHooks 25 ComparisonsKt__ComparisonsKt_compareValuesBy_1_prog
          (uacInitState [(0, a), (1, b), (2, .ext (.fn1 fid))] {}
            { compareToFn := cmp, selectorFn := fun f x => uacComparableOptVal (selOpt f x) }) =
        some (.i32 (compareValuesOptSpec cmp (selOpt fid a) (selOpt fid b)), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 25 ComparisonsKt__ComparisonsKt_compareValuesBy_2_prog
          (uacInitState [(0, a), (1, b), (2, .ext (.comparator cid)), (3, .ext (.fn1 fid))] {}
            { comparatorFn := compFn, selectorFn := selVal }) =
        some (.i32 (compFn cid (selVal fid a) (selVal fid b)), endSt)) := by
  refine ⟨?_, ?_⟩
  · cases h1 : selOpt fid a <;> cases h2 : selOpt fid b <;>
    · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step
      simp +decide only [Jvm.setLocal, ↓reduceIte, h1]
      jvm_auto_step
      simp +decide only [Jvm.setLocal, ↓reduceIte, h2]
      jvm_auto_step
  · jvm_prove

/-- Helper: `compareValuesByValsSpec` agrees with `compareValuesByIdsSpec` when selectors return `uacComparableOptVal`. -/
private theorem uac_compareValuesByVals_eq_ids
    (cmp : Nat → Nat → UInt32) (compFn : Nat → Jvm.JvmVal UacExt → Jvm.JvmVal UacExt → UInt32)
    (sel : Nat → Jvm.JvmVal UacExt → Option Nat)
    (a b : Jvm.JvmVal UacExt) (fids : List Nat) :
    let env : UacEnv :=
      { compareToFn := cmp, comparatorFn := compFn, selectorFn := fun f x => uacComparableOptVal (sel f x) }
    compareValuesByValsSpec env a b (fids.map fun fid => .ext (.fn1 fid)) =
      some (compareValuesByIdsSpec cmp sel a b fids) := by
  intro env
  induction fids with
  | nil => rfl
  | cons fid rest ih =>
    simp only [List.map_cons, compareValuesByValsSpec, compareValuesByIdsSpec]
    have hcv : compareValuesValSpec env (uacComparableOptVal (sel fid a)) (uacComparableOptVal (sel fid b)) =
        some (compareValuesOptSpec cmp (sel fid a) (sel fid b)) := by
      cases sel fid a <;> cases sel fid b <;> rfl
    change (match compareValuesValSpec env (uacComparableOptVal (sel fid a)) (uacComparableOptVal (sel fid b)) with
      | some d => if d != 0 then some d else compareValuesByValsSpec env a b (rest.map fun fid => .ext (.fn1 fid))
      | none => none) = _
    rw [hcv, ih]
    dsimp only
    split <;> rfl

/-- Loop invariant for `ComparisonsKt__ComparisonsKt.compareValuesByImpl` over arbitrary selector arrays. -/
private theorem comparisonsKt_compareValuesByImpl_loop
    (cmp : Nat → Nat → UInt32) (sel : Nat → Jvm.JvmVal UacExt → Option Nat)
    (a b : Jvm.JvmVal UacExt) (fids : List Nat) (hsz : fids.length < 2 ^ 31) :
    let env : UacEnv := { compareToFn := cmp, selectorFn := fun f x => uacComparableOptVal (sel f x) }
    let elems : Array (Jvm.JvmVal UacExt) := (fids.map fun fid => .ext (.fn1 fid)).toArray
    let h0 : Jvm.JvmHeap UacExt := { objects := #[.objArray "kotlin/jvm/functions/Function1" elems] }
    ∀ (rem : Nat) (i : Nat) (locs : Nat → Jvm.JvmVal UacExt),
      i + rem = fids.length →
      locs 0 = a → locs 1 = b → locs 2 = .heapRef 0 →
      locs 3 = .i32 (UInt32.ofNat i) → locs 4 = .i32 (UInt32.ofNat fids.length) →
      ∃ endSt,
        Jvm.runJvmResFast uacHooks (25 * rem + 10)
          ComparisonsKt__ComparisonsKt_compareValuesByImpl_ComparisonsKt__ComparisonsKt_prog
          5 (ComparisonsKt__ComparisonsKt_compareValuesByImpl_ComparisonsKt__ComparisonsKt_prog.drop 5)
          ⟨5, [], locs, h0, env⟩ =
        some (.i32 (compareValuesByIdsSpec cmp sel a b (fids.drop i)), endSt) := by
  intro env elems h0 rem
  let prog := ComparisonsKt__ComparisonsKt_compareValuesByImpl_ComparisonsKt__ComparisonsKt_prog
  induction rem with
  | zero =>
    intro i locs hi h0l h1l h2l h3l h4l
    have hieq : i = fids.length := by omega
    subst hieq
    have hdrop : fids.drop fids.length = [] := List.drop_length
    rw [hdrop]; simp only [compareValuesByIdsSpec]
    have hge : (UInt32.ofNat fids.length).toBitVec.sle (UInt32.ofNat fids.length).toBitVec = true := by
      simp [BitVec.sle_eq_decide]
    change ∃ endSt, Jvm.runJvmResFast uacHooks 10 prog 5 (prog.drop 5) ⟨5, [], locs, h0, env⟩ = _
    have s5 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 9) (pc := 5) (prog := prog)
      (instr := .iload 3) (rest := prog.drop 6)
      (st := ⟨5, [], locs, h0, env⟩) (st' := ⟨6, [.i32 (UInt32.ofNat fids.length)], locs, h0, env⟩)
      rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr]; rw [h3l]) rfl
    have s6 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 8) (pc := 6) (prog := prog)
      (instr := .iload 4) (rest := prog.drop 7)
      (st := ⟨6, [.i32 (UInt32.ofNat fids.length)], locs, h0, env⟩)
      (st' := ⟨7, [.i32 (UInt32.ofNat fids.length), .i32 (UInt32.ofNat fids.length)], locs, h0, env⟩)
      rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr]; rw [h4l]) rfl
    have hs57 : Jvm.runJvmResFast uacHooks 10 prog 5 (prog.drop 5) ⟨5, [], locs, h0, env⟩ =
        Jvm.runJvmResFast uacHooks 8 prog 7 (.if_icmpge 32 :: prog.drop 8)
          ⟨7, [.i32 (UInt32.ofNat fids.length), .i32 (UInt32.ofNat fids.length)], locs, h0, env⟩ :=
      s5.trans s6
    rw [hs57, uac_runJvmResFast_if_icmpge_branch hge]
    exact ⟨_, rfl⟩
  | succ rem ih =>
    intro i locs hi h0l h1l h2l h3l h4l
    have hilt : i < fids.length := by omega
    have hi31 : i < 2 ^ 31 := by omega
    have hdrop : fids.drop i = fids[i] :: fids.drop (i + 1) := List.drop_eq_getElem_cons hilt
    rw [hdrop]; simp only [compareValuesByIdsSpec]
    have hge : (UInt32.ofNat fids.length).toBitVec.sle (UInt32.ofNat i).toBitVec = false := by
      rw [BitVec.sle_eq_decide]
      have h1 : (UInt32.ofNat i).toBitVec.toInt = (i : Int) := by
        rw [Jvm.u32_toInt_eq_toNat (by rw [Jvm.ui32_ofNat_toNat_of_lt _ hi31]; exact hi31),
          Jvm.ui32_ofNat_toNat_of_lt _ hi31]
      have h2 : (UInt32.ofNat fids.length).toBitVec.toInt = (fids.length : Int) := by
        rw [Jvm.u32_toInt_eq_toNat (by rw [Jvm.ui32_ofNat_toNat_of_lt _ hsz]; exact hsz),
          Jvm.ui32_ofNat_toNat_of_lt _ hsz]
      rw [h1, h2]; simp only [decide_eq_false (show ¬ ((fids.length : Int) ≤ (i : Int)) by omega)]
    have hslt0 : (UInt32.ofNat i).toBitVec.slt 0#32 = false := Jvm.ui32_slt_zero_of_lt i hi31
    have hidx_nat : (UInt32.ofNat i).toNat = i := Jvm.ui32_ofNat_toNat_of_lt i hi31
    have hel_sz : elems.size = fids.length := by simp [elems]
    have hidx_lt : (UInt32.ofNat i).toNat < elems.size := by omega
    have hel_get : elems[(UInt32.ofNat i).toNat] = .ext (.fn1 fids[i]) := by
      simp [elems, hidx_nat]
    have hget0 : h0.get? 0 = some (.objArray "kotlin/jvm/functions/Function1" elems) := rfl
    let fid := fids[i]
    let va := uacComparableOptVal (sel fid a)
    let vb := uacComparableOptVal (sel fid b)
    let diff := compareValuesOptSpec cmp (sel fid a) (sel fid b)
    have hcast_a : Jvm.evalCheckCast uacHooks h0 "java/lang/Comparable" va = some va := by
      dsimp only [va]; cases sel fid a <;> rfl
    have hcast_b : Jvm.evalCheckCast uacHooks h0 "java/lang/Comparable" vb = some vb := by
      dsimp only [vb]; cases sel fid b <;> rfl
    have hcv : compareValuesValSpec env va vb = some diff := by
      dsimp only [va, vb, diff]; cases sel fid a <;> cases sel fid b <;> rfl
    let locs5 := Jvm.setLocal locs 5 (.ext (.fn1 fid))
    let locs6 := Jvm.setLocal locs5 6 va
    let locs7 := Jvm.setLocal locs6 7 vb
    let locs8 := Jvm.setLocal locs7 8 (.i32 diff)
    have hstep_to_27 :
        Jvm.runJvmResFast uacHooks (25 * (rem + 1) + 10) prog 5 (prog.drop 5) ⟨5, [], locs, h0, env⟩ =
        Jvm.runJvmResFast uacHooks (25 * rem + 13) prog 27 (.ifeq 30 :: prog.drop 28)
          ⟨27, [.i32 diff], locs8, h0, env⟩ := by
      have hf : 25 * (rem + 1) + 10 = (25 * rem + 34) + 1 := by omega
      rw [hf]
      have s5 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 34) (pc := 5) (prog := prog)
        (instr := .iload 3) (rest := prog.drop 6)
        (st := ⟨5, [], locs, h0, env⟩) (st' := ⟨6, [.i32 (UInt32.ofNat i)], locs, h0, env⟩)
        rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr]; rw [h3l]) rfl
      have s6 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 33) (pc := 6) (prog := prog)
        (instr := .iload 4) (rest := .if_icmpge 32 :: prog.drop 8)
        (st := ⟨6, [.i32 (UInt32.ofNat i)], locs, h0, env⟩)
        (st' := ⟨7, [.i32 (UInt32.ofNat fids.length), .i32 (UInt32.ofNat i)], locs, h0, env⟩)
        rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr]; rw [h4l]) rfl
      have s7 : Jvm.runJvmResFast uacHooks (25 * rem + 33) prog 7 (.if_icmpge 32 :: prog.drop 8)
          ⟨7, [.i32 (UInt32.ofNat fids.length), .i32 (UInt32.ofNat i)], locs, h0, env⟩ =
          Jvm.runJvmResFast uacHooks (25 * rem + 32) prog 8 (prog.drop 8) ⟨8, [], locs, h0, env⟩ :=
        uac_runJvmResFast_if_icmpge_fallthrough (f := 25 * rem + 32) hge
      have s8 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 31) (pc := 8) (prog := prog)
        (instr := .aload 2) (rest := prog.drop 9)
        (st := ⟨8, [], locs, h0, env⟩) (st' := ⟨9, [.heapRef 0], locs, h0, env⟩)
        rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr]; rw [h2l]) rfl
      have s9 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 30) (pc := 9) (prog := prog)
        (instr := .iload 3) (rest := prog.drop 10)
        (st := ⟨9, [.heapRef 0], locs, h0, env⟩) (st' := ⟨10, [.i32 (UInt32.ofNat i), .heapRef 0], locs, h0, env⟩)
        rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr]; rw [h3l]) rfl
      have s10 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 29) (pc := 10) (prog := prog)
        (instr := .aaload) (rest := prog.drop 11)
        (st := ⟨10, [.i32 (UInt32.ofNat i), .heapRef 0], locs, h0, env⟩) (st' := ⟨11, [.ext (.fn1 fid)], locs, h0, env⟩)
        rfl (fun h => by cases h.1) (by rw [Jvm.stepInstr_aaload uacHooks hget0 hslt0 hidx_lt, hel_get]) rfl
      have s11 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 28) (pc := 11) (prog := prog)
        (instr := .astore 5) (rest := prog.drop 12)
        (st := ⟨11, [.ext (.fn1 fid)], locs, h0, env⟩) (st' := ⟨12, [], locs5, h0, env⟩)
        rfl (fun h => by cases h.1) rfl rfl
      have s12 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 27) (pc := 12) (prog := prog)
        (instr := .aload 5) (rest := prog.drop 13)
        (st := ⟨12, [], locs5, h0, env⟩) (st' := ⟨13, [.ext (.fn1 fid)], locs5, h0, env⟩)
        rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr, locs5]; simp +decide only [Jvm.setLocal, ↓reduceIte]) rfl
      have s13 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 26) (pc := 13) (prog := prog)
        (instr := .aload 0) (rest := prog.drop 14)
        (st := ⟨13, [.ext (.fn1 fid)], locs5, h0, env⟩) (st' := ⟨14, [a, .ext (.fn1 fid)], locs5, h0, env⟩)
        rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr, locs5]; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [h0l]) rfl
      have s14 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 25) (pc := 14) (prog := prog)
        (instr := .invokeinterface "kotlin/jvm/functions/Function1" "invoke" "(Ljava/lang/Object;)Ljava/lang/Object;")
        (rest := prog.drop 15)
        (st := ⟨14, [a, .ext (.fn1 fid)], locs5, h0, env⟩) (st' := ⟨15, [va], locs5, h0, env⟩)
        rfl (fun h => by cases h.1) rfl rfl
      have s15 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 24) (pc := 15) (prog := prog)
        (instr := .checkcast "java/lang/Comparable") (rest := prog.drop 16)
        (st := ⟨15, [va], locs5, h0, env⟩) (st' := ⟨16, [va], locs5, h0, env⟩)
        rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr]; rw [hcast_a]) rfl
      have s16 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 23) (pc := 16) (prog := prog)
        (instr := .astore 6) (rest := prog.drop 17)
        (st := ⟨16, [va], locs5, h0, env⟩) (st' := ⟨17, [], locs6, h0, env⟩)
        rfl (fun h => by cases h.1) rfl rfl
      have s17 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 22) (pc := 17) (prog := prog)
        (instr := .aload 5) (rest := prog.drop 18)
        (st := ⟨17, [], locs6, h0, env⟩) (st' := ⟨18, [.ext (.fn1 fid)], locs6, h0, env⟩)
        rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr, locs6, locs5]; simp +decide only [Jvm.setLocal, ↓reduceIte]) rfl
      have s18 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 21) (pc := 18) (prog := prog)
        (instr := .aload 1) (rest := prog.drop 19)
        (st := ⟨18, [.ext (.fn1 fid)], locs6, h0, env⟩) (st' := ⟨19, [b, .ext (.fn1 fid)], locs6, h0, env⟩)
        rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr, locs6, locs5]; simp +decide only [Jvm.setLocal, ↓reduceIte]; rw [h1l]) rfl
      have s19 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 20) (pc := 19) (prog := prog)
        (instr := .invokeinterface "kotlin/jvm/functions/Function1" "invoke" "(Ljava/lang/Object;)Ljava/lang/Object;")
        (rest := prog.drop 20)
        (st := ⟨19, [b, .ext (.fn1 fid)], locs6, h0, env⟩) (st' := ⟨20, [vb], locs6, h0, env⟩)
        rfl (fun h => by cases h.1) rfl rfl
      have s20 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 19) (pc := 20) (prog := prog)
        (instr := .checkcast "java/lang/Comparable") (rest := prog.drop 21)
        (st := ⟨20, [vb], locs6, h0, env⟩) (st' := ⟨21, [vb], locs6, h0, env⟩)
        rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr]; rw [hcast_b]) rfl
      have s21 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 18) (pc := 21) (prog := prog)
        (instr := .astore 7) (rest := prog.drop 22)
        (st := ⟨21, [vb], locs6, h0, env⟩) (st' := ⟨22, [], locs7, h0, env⟩)
        rfl (fun h => by cases h.1) rfl rfl
      have s22 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 17) (pc := 22) (prog := prog)
        (instr := .aload 6) (rest := prog.drop 23)
        (st := ⟨22, [], locs7, h0, env⟩) (st' := ⟨23, [va], locs7, h0, env⟩)
        rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr, locs7, locs6]; simp +decide only [Jvm.setLocal, ↓reduceIte]) rfl
      have s23 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 16) (pc := 23) (prog := prog)
        (instr := .aload 7) (rest := prog.drop 24)
        (st := ⟨23, [va], locs7, h0, env⟩) (st' := ⟨24, [vb, va], locs7, h0, env⟩)
        rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr, locs7]; simp +decide only [Jvm.setLocal, ↓reduceIte]) rfl
      have s24 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 15) (pc := 24) (prog := prog)
        (instr := .invokestatic "kotlin/comparisons/ComparisonsKt" "compareValues"
          "(Ljava/lang/Comparable;Ljava/lang/Comparable;)I")
        (rest := prog.drop 25)
        (st := ⟨24, [vb, va], locs7, h0, env⟩) (st' := ⟨25, [.i32 diff], locs7, h0, env⟩)
        rfl (fun h => by cases h.1)
        (by
          change (match compareValuesValSpec env va vb with
            | some res => Sum.inl (some (Jvm.JvmState.mk 25 [.i32 res] locs7 h0 env))
            | none => Sum.inr none) = _
          rw [hcv]) rfl
      have s25 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 14) (pc := 25) (prog := prog)
        (instr := .istore 8) (rest := prog.drop 26)
        (st := ⟨25, [.i32 diff], locs7, h0, env⟩) (st' := ⟨26, [], locs8, h0, env⟩)
        rfl (fun h => by cases h.1) rfl rfl
      have s26 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 13) (pc := 26) (prog := prog)
        (instr := .iload 8) (rest := .ifeq 30 :: prog.drop 28)
        (st := ⟨26, [], locs8, h0, env⟩) (st' := ⟨27, [.i32 diff], locs8, h0, env⟩)
        rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr, locs8]; simp +decide only [Jvm.setLocal, ↓reduceIte]) rfl
      exact s5.trans (s6.trans (s7.trans (s8.trans (s9.trans (s10.trans (s11.trans (s12.trans (s13.trans
        (s14.trans (s15.trans (s16.trans (s17.trans (s18.trans (s19.trans (s20.trans (s21.trans (s22.trans
          (s23.trans (s24.trans (s25.trans s26))))))))))))))))))))
    change ∃ endSt, Jvm.runJvmResFast uacHooks (25 * (rem + 1) + 10) prog 5 (prog.drop 5) ⟨5, [], locs, h0, env⟩ =
      some (.i32 (if diff != 0 then diff else compareValuesByIdsSpec cmp sel a b (fids.drop (i + 1))), endSt)
    rw [hstep_to_27]
    cases hd0 : (diff == 0)
    · -- diff ≠ 0: early return diff
      have hne : (diff != 0) = true := by unfold bne; rw [hd0]; rfl
      simp only [hne, ↓reduceIte]
      have hf27 : 25 * rem + 13 = (25 * rem + 12) + 1 := by omega
      rw [hf27, Jvm.runJvmResFast_ifeq_fallthrough uacHooks hd0]
      have s28 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 11) (pc := 28) (prog := prog)
        (instr := .iload 8) (rest := prog.drop 29)
        (st := ⟨28, [], locs8, h0, env⟩) (st' := ⟨29, [.i32 diff], locs8, h0, env⟩)
        rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr, locs8]; simp +decide only [Jvm.setLocal, ↓reduceIte]) rfl
      change ∃ endSt, Jvm.runJvmResFast uacHooks (25 * rem + 11 + 1) prog 28 (.iload 8 :: prog.drop 29)
        ⟨28, [], locs8, h0, env⟩ = _
      rw [s28]
      exact ⟨_, rfl⟩
    · -- diff == 0: increment i and loop to PC 5
      have hne : (diff != 0) = false := by unfold bne; rw [hd0]; rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hdeq : diff = 0 := beq_iff_eq.mp hd0
      have hf27 : 25 * rem + 13 = (25 * rem + 12) + 1 := by omega
      rw [hf27, Jvm.runJvmResFast_ifeq_branch uacHooks hdeq]
      let locsNext := Jvm.setLocal locs8 3 (.i32 (UInt32.ofNat (i + 1)))
      have hadd1 : UInt32.ofNat i + (1 : Int32).toUInt32 = UInt32.ofNat (i + 1) := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt32.ofNat i + 1).toNat = (UInt32.ofNat (i + 1)).toNat
        rw [Jvm.ui32_toNat_add_1, hidx_nat, Jvm.ui32_ofNat_toNat_of_lt (i + 1) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have s30 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * rem + 11) (pc := 30) (prog := prog)
        (instr := .iinc 3 1) (rest := .goto 5 :: prog.drop 32)
        (st := ⟨30, [], locs8, h0, env⟩) (st' := ⟨31, [], locsNext, h0, env⟩)
        rfl (fun h => by cases h.1)
        (by
          dsimp only [Jvm.stepInstr, locs8, locs7, locs6, locs5]
          simp +decide only [Jvm.setLocal, ↓reduceIte]
          rw [h3l]; dsimp only [Jvm.JvmVal.asI32?]; rw [hadd1]) rfl
      change ∃ endSt, Jvm.runJvmResFast uacHooks (25 * rem + 11 + 1) prog 30 (.iinc 3 1 :: .goto 5 :: prog.drop 32)
        ⟨30, [], locs8, h0, env⟩ = _
      rw [s30]
      have hf31 : 25 * rem + 11 = (25 * rem + 10) + 1 := by omega
      rw [hf31, Jvm.runJvmResFast_goto uacHooks]
      exact ih (i + 1) locsNext (by omega)
        (by dsimp only [locsNext, locs8, locs7, locs6, locs5]; simp +decide only [Jvm.setLocal, ↓reduceIte]; exact h0l)
        (by dsimp only [locsNext, locs8, locs7, locs6, locs5]; simp +decide only [Jvm.setLocal, ↓reduceIte]; exact h1l)
        (by dsimp only [locsNext, locs8, locs7, locs6, locs5]; simp +decide only [Jvm.setLocal, ↓reduceIte]; exact h2l)
        (by dsimp only [locsNext]; simp +decide only [Jvm.setLocal, ↓reduceIte])
        (by dsimp only [locsNext, locs8, locs7, locs6, locs5]; simp +decide only [Jvm.setLocal, ↓reduceIte]; exact h4l)

/-- `ComparisonsKt__ComparisonsKt.compareValuesByImpl` iterates over arbitrary selector arrays of any length `< 2^31`. -/
theorem comparisonsKt_compareValuesByImpl_equiv
    (cmp : Nat → Nat → UInt32) (sel : Nat → Jvm.JvmVal UacExt → Option Nat)
    (a b : Jvm.JvmVal UacExt) (fids : List Nat) (hsz : fids.length < 2 ^ 31) :
    let env : UacEnv := { compareToFn := cmp, selectorFn := fun f x => uacComparableOptVal (sel f x) }
    let elems : Array (Jvm.JvmVal UacExt) := (fids.map fun fid => .ext (.fn1 fid)).toArray
    let h0 : Jvm.JvmHeap UacExt := { objects := #[.objArray "kotlin/jvm/functions/Function1" elems] }
    ∃ endSt,
      Jvm.runJvmRes uacHooks (25 * fids.length + 15)
          ComparisonsKt__ComparisonsKt_compareValuesByImpl_ComparisonsKt__ComparisonsKt_prog
          (uacInitState [(0, a), (1, b), (2, .heapRef 0)] h0 env) =
        some (.i32 (compareValuesByIdsSpec cmp sel a b fids), endSt) := by
  intro env elems h0
  let prog := ComparisonsKt__ComparisonsKt_compareValuesByImpl_ComparisonsKt__ComparisonsKt_prog
  let locs0 := (uacInitState [(0, a), (1, b), (2, .heapRef 0)] h0 env).locals
  let locs3 := Jvm.setLocal locs0 3 (.i32 0)
  let locs4 := Jvm.setLocal locs3 4 (.i32 (UInt32.ofNat fids.length))
  have hel_sz : elems.size = fids.length := by simp [elems]
  have hpre :
      Jvm.runJvmResFast uacHooks (25 * fids.length + 15) prog 0 prog
        (uacInitState [(0, a), (1, b), (2, .heapRef 0)] h0 env) =
      Jvm.runJvmResFast uacHooks (25 * fids.length + 10) prog 5 (prog.drop 5)
        ⟨5, [], locs4, h0, env⟩ := by
    have s0 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * fids.length + 14) (pc := 0) (prog := prog)
      (instr := .iconst 0) (rest := prog.drop 1)
      (st := uacInitState [(0, a), (1, b), (2, .heapRef 0)] h0 env) (st' := ⟨1, [.i32 0], locs0, h0, env⟩)
      rfl (fun h => by cases h.1) rfl rfl
    have s1 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * fids.length + 13) (pc := 1) (prog := prog)
      (instr := .istore 3) (rest := prog.drop 2)
      (st := ⟨1, [.i32 0], locs0, h0, env⟩) (st' := ⟨2, [], locs3, h0, env⟩)
      rfl (fun h => by cases h.1) rfl rfl
    have s2 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * fids.length + 12) (pc := 2) (prog := prog)
      (instr := .aload 2) (rest := prog.drop 3)
      (st := ⟨2, [], locs3, h0, env⟩) (st' := ⟨3, [.heapRef 0], locs3, h0, env⟩)
      rfl (fun h => by cases h.1)
      (by dsimp only [Jvm.stepInstr, locs3, locs0, uacInitState, Jvm.initJvmState, List.foldl]
          simp +decide only [Jvm.setLocal, ↓reduceIte]) rfl
    have s3 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * fids.length + 11) (pc := 3) (prog := prog)
      (instr := .arraylength) (rest := prog.drop 4)
      (st := ⟨3, [.heapRef 0], locs3, h0, env⟩) (st' := ⟨4, [.i32 (UInt32.ofNat fids.length)], locs3, h0, env⟩)
      rfl (fun h => by cases h.1)
      (by change Sum.inl (some (Jvm.JvmState.mk 4 [.i32 (UInt32.ofNat elems.size)] locs3 h0 env)) = _; rw [hel_sz]) rfl
    have s4 := Jvm.runJvmResFast_step_of_stepInstr uacHooks (f := 25 * fids.length + 10) (pc := 4) (prog := prog)
      (instr := .istore 4) (rest := prog.drop 5)
      (st := ⟨4, [.i32 (UInt32.ofNat fids.length)], locs3, h0, env⟩) (st' := ⟨5, [], locs4, h0, env⟩)
      rfl (fun h => by cases h.1) rfl rfl
    exact s0.trans (s1.trans (s2.trans (s3.trans s4)))
  have hloop := comparisonsKt_compareValuesByImpl_loop cmp sel a b fids hsz fids.length 0 locs4
    (by omega)
    (by dsimp only [locs4, locs3, locs0, uacInitState, Jvm.initJvmState, List.foldl]; simp +decide only [Jvm.setLocal, ↓reduceIte])
    (by dsimp only [locs4, locs3, locs0, uacInitState, Jvm.initJvmState, List.foldl]; simp +decide only [Jvm.setLocal, ↓reduceIte])
    (by dsimp only [locs4, locs3, locs0, uacInitState, Jvm.initJvmState, List.foldl]; simp +decide only [Jvm.setLocal, ↓reduceIte])
    (by dsimp only [locs4, locs3]; simp +decide only [Jvm.setLocal, ↓reduceIte]; rfl)
    (by dsimp only [locs4]; simp +decide only [Jvm.setLocal, ↓reduceIte])
  rcases hloop with ⟨endSt, hEnd⟩
  refine ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 uacHooks _ _ _ _ rfl ?_⟩
  change Jvm.runJvmResFast uacHooks (25 * fids.length + 15) prog 0 prog
    (uacInitState [(0, a), (1, b), (2, .heapRef 0)] h0 env) = _
  rw [hpre]
  exact hEnd

set_option maxRecDepth 2048 in
/-- Vararg `compareValuesBy(a, b, selectors)` and `compareBy(selectors)` on non-empty selector arrays (2 methods). -/
theorem comparisonsKt_vararg_nonempty_equiv
    (cmp : Nat → Nat → UInt32) (sel : Nat → Jvm.JvmVal UacExt → Option Nat)
    (a b : Jvm.JvmVal UacExt) (headFid : Nat) (tailFids : List Nat)
    (hsz : (headFid :: tailFids).length < 2 ^ 31) :
    let fids := headFid :: tailFids
    let env : UacEnv := { compareToFn := cmp, selectorFn := fun f x => uacComparableOptVal (sel f x) }
    let elems : Array (Jvm.JvmVal UacExt) := (fids.map fun fid => .ext (.fn1 fid)).toArray
    let h0 : Jvm.JvmHeap UacExt := { objects := #[.objArray "kotlin/jvm/functions/Function1" elems] }
    (∃ endSt,
      Jvm.runJvmRes uacHooks 30 ComparisonsKt__ComparisonsKt_compareValuesBy_prog
          (uacInitState [(0, a), (1, b), (2, .heapRef 0)] h0 env) =
        some (.i32 (compareValuesByIdsSpec cmp sel a b fids), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 30 ComparisonsKt__ComparisonsKt_compareBy_prog
          (uacInitState [(0, .heapRef 0)] h0 env) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "selectors" = some (.heapRef 0)) := by
  intro fids env elems h0
  have hlen : elems.size = fids.length := by simp [elems]
  have hpos : 0 < fids.length := by simp [fids]
  have hle_false : (UInt32.ofNat elems.size).toBitVec.sle 0#32 = false := by
    rw [hlen, BitVec.sle_eq_decide]
    have h1 : (UInt32.ofNat fids.length).toBitVec.toInt = (fids.length : Int) := by
      rw [Jvm.u32_toInt_eq_toNat (by rw [Jvm.ui32_ofNat_toNat_of_lt _ hsz]; exact hsz),
        Jvm.ui32_ofNat_toNat_of_lt _ hsz]
    have h0i : (0#32 : BitVec 32).toInt = 0 := by decide
    rw [h1, h0i]; simp only [decide_eq_false (show ¬ ((fids.length : Int) ≤ 0) by omega)]
  have hvals : compareValuesByValsSpec env a b elems.toList =
      some (compareValuesByIdsSpec cmp sel a b fids) := by
    have hel : elems.toList = fids.map fun fid => .ext (.fn1 fid) := by simp [elems]
    rw [hel]; exact uac_compareValuesByVals_eq_ids cmp (fun _ _ _ => 0) sel a b fids
  refine ⟨?_, ?_⟩
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
    rw [Jvm.runJvmResFast_ifle_fallthrough uacHooks hle_false]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
    have hst : Jvm.stepInstr uacHooks
        (.invokestatic "kotlin/comparisons/ComparisonsKt__ComparisonsKt"
          "compareValuesByImpl$ComparisonsKt__ComparisonsKt"
          "(Ljava/lang/Object;Ljava/lang/Object;[Lkotlin/jvm/functions/Function1;)I")
        ⟨21, [.heapRef 0, b, a],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 a) 1 b) 2 (.heapRef 0), h0, env⟩ =
        .inl (some ⟨22, [.i32 (compareValuesByIdsSpec cmp sel a b fids)],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 a) 1 b) 2 (.heapRef 0), h0, env⟩) := by
      change (match h0.get? 0 with
        | some (.objArray _ es) =>
          match compareValuesByValsSpec env a b es.toList with
          | some res => Sum.inl (some (Jvm.JvmState.mk 22 [.i32 res]
              (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 a) 1 b) 2 (.heapRef 0)) h0 env))
          | none => Sum.inr none
        | _ => Sum.inr none) = _
      have hget : h0.get? 0 = some (.objArray "kotlin/jvm/functions/Function1" elems) := rfl
      rw [hget]; dsimp only; rw [hvals]
    rw [Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (fun h => by cases h.1) hst rfl]
    jvm_auto_step
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
    rw [Jvm.runJvmResFast_ifle_fallthrough uacHooks hle_false]
    have h2 : Jvm.runJvmResFast uacHooks 24 ComparisonsKt__ComparisonsKt_compareBy_prog 6
        (ComparisonsKt__ComparisonsKt_compareBy_prog.drop 6)
        ⟨6, [], Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 0), h0, env⟩ =
        some (.heapRef 1,
          ⟨20, [.heapRef 1], Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 0),
            { objects := #[.objArray "kotlin/jvm/functions/Function1" elems,
                .instance "kotlin/comparisons/CompareByLambda" [("selectors", .heapRef 0)]] }, env⟩) :=
      id (Eq.refl _)
    exact h2
    rfl

/-- Vararg `compareValuesBy` and `compareBy` throw `IllegalArgumentException("Failed requirement.")` on empty selectors. -/
theorem comparisonsKt_vararg_empty_throws (a b : Jvm.JvmVal UacExt) :
    let h0 : Jvm.JvmHeap UacExt :=
      { objects := #[.objArray "kotlin/jvm/functions/Function1" #[]] }
    (∃ endSt,
      Jvm.runJvmResWithHandlers uacHooks [] (fun _ _ => none) 30
          ComparisonsKt__ComparisonsKt_compareValuesBy_prog
          (uacInitState [(0, a), (1, b), (2, .heapRef 0)] h0) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "detailMessage" = some (.str "Failed requirement.")) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers uacHooks [] (fun _ _ => none) 30
          ComparisonsKt__ComparisonsKt_compareBy_prog
          (uacInitState [(0, .heapRef 0)] h0) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "detailMessage" = some (.str "Failed requirement.")) := by
  intro h0
  refine ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- All 9 anonymous `Comparator` factory methods (`compareBy`, `compareByDescending`, `thenBy`, `thenByDescending`, `thenComparator`). -/
theorem comparisonsKt_comparator_factories_equiv (baseId cmpId selId fn2Id : Nat) :
    let base : Jvm.JvmVal UacExt := .ext (.comparator baseId)
    let cmp : Jvm.JvmVal UacExt := .ext (.comparator cmpId)
    let sel : Jvm.JvmVal UacExt := .ext (.fn1 selId)
    let fn2 : Jvm.JvmVal UacExt := .ext (.fn2 fn2Id)
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ComparisonsKt__ComparisonsKt_compareBy_1_prog
        (uacInitState [(0, sel)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$selector" = some sel) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ComparisonsKt__ComparisonsKt_compareBy_2_prog
        (uacInitState [(0, cmp), (1, sel)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$comparator" = some cmp ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$selector" = some sel) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ComparisonsKt__ComparisonsKt_compareByDescending_prog
        (uacInitState [(0, sel)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$selector" = some sel) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ComparisonsKt__ComparisonsKt_compareByDescending_1_prog
        (uacInitState [(0, cmp), (1, sel)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$comparator" = some cmp ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$selector" = some sel) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ComparisonsKt__ComparisonsKt_thenBy_prog
        (uacInitState [(0, base), (1, sel)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_thenBy" = some base ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$selector" = some sel) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 25 ComparisonsKt__ComparisonsKt_thenBy_1_prog
        (uacInitState [(0, base), (1, cmp), (2, sel)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_thenBy" = some base ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$comparator" = some cmp ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$selector" = some sel) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ComparisonsKt__ComparisonsKt_thenByDescending_prog
        (uacInitState [(0, base), (1, sel)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_thenByDescending" = some base ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$selector" = some sel) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 25 ComparisonsKt__ComparisonsKt_thenByDescending_1_prog
        (uacInitState [(0, base), (1, cmp), (2, sel)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_thenByDescending" = some base ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$comparator" = some cmp ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$selector" = some sel) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ComparisonsKt__ComparisonsKt_thenComparator_prog
        (uacInitState [(0, base), (1, fn2)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_thenComparator" = some base ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$comparison" = some fn2) := by
  intro base cmp sel fn2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Comparator combinators (`then`, `thenDescending`, `nullsFirst` x2, `nullsLast` x2) and singletons (`naturalOrder`, `reverseOrder`) (8 methods). -/
theorem comparisonsKt_combinators_orders_equiv (c1Id c2Id : Nat) :
    let c1 : Jvm.JvmVal UacExt := .ext (.comparator c1Id)
    let c2 : Jvm.JvmVal UacExt := .ext (.comparator c2Id)
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ComparisonsKt__ComparisonsKt_then_prog
        (uacInitState [(0, c1), (1, c2)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "first" = some c1 ∧
      endSt.jvmHeap.readField? (.heapRef 0) "second" = some c2) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 20 ComparisonsKt__ComparisonsKt_thenDescending_prog
        (uacInitState [(0, c1), (1, c2)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "first" = some c1 ∧
      endSt.jvmHeap.readField? (.heapRef 0) "second" = some c2) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ComparisonsKt__ComparisonsKt_nullsFirst_prog
        (uacInitState [(0, c1)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "comparator" = some c1) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ComparisonsKt__ComparisonsKt_nullsFirst_1_prog
        (uacInitState []) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "comparator" = some (.ext .naturalOrder)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ComparisonsKt__ComparisonsKt_nullsLast_prog
        (uacInitState [(0, c1)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "comparator" = some c1) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ComparisonsKt__ComparisonsKt_nullsLast_1_prog
        (uacInitState []) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "comparator" = some (.ext .naturalOrder)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ComparisonsKt__ComparisonsKt_naturalOrder_prog
        (uacInitState []) = some (.ext .naturalOrder, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 15 ComparisonsKt__ComparisonsKt_reverseOrder_prog
        (uacInitState []) = some (.ext .reverseOrder, endSt)) := by
  intro c1 c2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- `ComparisonsKt__ComparisonsKt.reversed(Comparator)` unwraps `ReversedComparator`, swaps `NaturalOrder`/`ReverseOrder`, or wraps general comparators. -/
theorem comparisonsKt_reversed_equiv (cid : Nat) :
    let cmp : Jvm.JvmVal UacExt := .ext (.comparator cid)
    (∃ endSt,
      Jvm.runJvmRes uacHooks 30 ComparisonsKt__ComparisonsKt_reversed_prog
          (uacInitState [(0, .heapRef 0)]
            { objects := #[.instance "kotlin/comparisons/ReversedComparator" [("comparator", cmp)]] }) =
        some (cmp, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 35 ComparisonsKt__ComparisonsKt_reversed_prog
        (uacInitState [(0, .ext .naturalOrder)]) =
      some (.ext .reverseOrder, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 45 ComparisonsKt__ComparisonsKt_reversed_prog
        (uacInitState [(0, .ext .reverseOrder)]) =
      some (.ext .naturalOrder, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes uacHooks 50 ComparisonsKt__ComparisonsKt_reversed_prog
        (uacInitState [(0, cmp)]) =
      some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "comparator" = some cmp) := by
  intro cmp
  refine ⟨?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · have hcm : cmp.equalsModeled {} (fun e => uacHooks.beqExt e e) = true := by
      change (cid == cid) = true; exact beq_self_eq_true cid
    jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
    rw [Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (fun h => by cases h.1)
      (Jvm.stepInstr_areEqual uacHooks hcm rfl) rfl]
    jvm_auto_step
    rw [Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (fun h => by cases h.1)
      (Jvm.stepInstr_areEqual uacHooks hcm rfl) rfl]
    jvm_auto_step
    rfl

/-- All 5 `ComparisonsKt__ComparisonsKt` lambda bodies (`compareBy`, `then`, `thenDescending`, `nullsFirst`, `nullsLast`). -/
theorem comparisonsKt_lambdas_equiv
    (cmp : Nat → Nat → UInt32)
    (compFn : Nat → Jvm.JvmVal UacExt → Jvm.JvmVal UacExt → UInt32)
    (sel : Nat → Jvm.JvmVal UacExt → Option Nat)
    (c1Id c2Id : Nat) (a b : Jvm.JvmVal UacExt) (oa ob : Option Nat) (fids : List Nat) :
    let env : UacEnv :=
      { compareToFn := cmp
        comparatorFn := compFn
        selectorFn := fun f x => uacComparableOptVal (sel f x) }
    let elems : Array (Jvm.JvmVal UacExt) := (fids.map fun fid => .ext (.fn1 fid)).toArray
    let h0 : Jvm.JvmHeap UacExt := { objects := #[.objArray "kotlin/jvm/functions/Function1" elems] }
    (∃ endSt,
      Jvm.runJvmRes uacHooks 20
          ComparisonsKt__ComparisonsKt_compareBy_lambda_0_ComparisonsKt__ComparisonsKt_prog
          (uacInitState [(0, .heapRef 0), (1, a), (2, b)] h0 env) =
        some (.i32 (compareValuesByIdsSpec cmp sel a b fids), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 25
          ComparisonsKt__ComparisonsKt_then_lambda_0_ComparisonsKt__ComparisonsKt_prog
          (uacInitState [(0, .ext (.comparator c1Id)), (1, .ext (.comparator c2Id)), (2, a), (3, b)] {} env) =
        some (.i32 (if compFn c1Id a b == 0 then compFn c2Id a b else compFn c1Id a b), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 25
          ComparisonsKt__ComparisonsKt_thenDescending_lambda_0_ComparisonsKt__ComparisonsKt_prog
          (uacInitState [(0, .ext (.comparator c1Id)), (1, .ext (.comparator c2Id)), (2, a), (3, b)] {} env) =
        some (.i32 (if compFn c1Id a b == 0 then compFn c2Id b a else compFn c1Id a b), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 25
          ComparisonsKt__ComparisonsKt_nullsFirst_lambda_0_ComparisonsKt__ComparisonsKt_prog
          (uacInitState [(0, .ext (.comparator c1Id)), (1, uacObjOptVal oa), (2, uacObjOptVal ob)] {} env) =
        some (.i32 (match oa, ob with
          | none, none => 0
          | none, some _ => 4294967295
          | some _, none => 1
          | some x, some y => compFn c1Id (.ext (.obj x)) (.ext (.obj y))), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes uacHooks 25
          ComparisonsKt__ComparisonsKt_nullsLast_lambda_0_ComparisonsKt__ComparisonsKt_prog
          (uacInitState [(0, .ext (.comparator c1Id)), (1, uacObjOptVal oa), (2, uacObjOptVal ob)] {} env) =
        some (.i32 (match oa, ob with
          | none, none => 0
          | none, some _ => 1
          | some _, none => 4294967295
          | some x, some y => compFn c1Id (.ext (.obj x)) (.ext (.obj y))), endSt)) := by
  intro env elems h0
  have hvals : compareValuesByValsSpec env a b elems.toList =
      some (compareValuesByIdsSpec cmp sel a b fids) := by
    have hel : elems.toList = fids.map fun fid => .ext (.fn1 fid) := by simp [elems]
    rw [hel]; exact uac_compareValuesByVals_eq_ids cmp compFn sel a b fids
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
    have hst : Jvm.stepInstr uacHooks
        (.invokestatic "kotlin/comparisons/ComparisonsKt__ComparisonsKt"
          "compareValuesByImpl$ComparisonsKt__ComparisonsKt"
          "(Ljava/lang/Object;Ljava/lang/Object;[Lkotlin/jvm/functions/Function1;)I")
        ⟨3, [.heapRef 0, b, a],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 0)) 1 a) 2 b, h0, env⟩ =
        .inl (some ⟨4, [.i32 (compareValuesByIdsSpec cmp sel a b fids)],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 0)) 1 a) 2 b, h0, env⟩) := by
      change (match h0.get? 0 with
        | some (.objArray _ es) =>
          match compareValuesByValsSpec env a b es.toList with
          | some res => Sum.inl (some (Jvm.JvmState.mk 4 [.i32 res]
              (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 0)) 1 a) 2 b) h0 env))
          | none => Sum.inr none
        | _ => Sum.inr none) = _
      have hget : h0.get? 0 = some (.objArray "kotlin/jvm/functions/Function1" elems) := rfl
      rw [hget]; dsimp only; rw [hvals]
    rw [Jvm.runJvmResFast_step_of_stepInstr uacHooks rfl (fun h => by cases h.1) hst rfl]
    jvm_auto_step
  · cases hr : (compFn c1Id a b == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [Jvm.runJvmResFast_ifeq_fallthrough uacHooks hr]
      jvm_auto_step
    · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [Jvm.runJvmResFast_ifeq_branch uacHooks (beq_iff_eq.mp hr)]
      dsimp only [ComparisonsKt__ComparisonsKt_then_lambda_0_ComparisonsKt__ComparisonsKt_prog, List.drop]
      jvm_auto_step
  · cases hr : (compFn c1Id a b == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [Jvm.runJvmResFast_ifeq_fallthrough uacHooks hr]
      jvm_auto_step
    · jvm_to_fast; dsimp only [uacInitState, Jvm.initJvmState, List.foldl]
      jvm_auto_step; simp +decide only [Jvm.setLocal, ↓reduceIte]
      rw [Jvm.runJvmResFast_ifeq_branch uacHooks (beq_iff_eq.mp hr)]
      dsimp only [ComparisonsKt__ComparisonsKt_thenDescending_lambda_0_ComparisonsKt__ComparisonsKt_prog, List.drop]
      jvm_auto_step
  · cases oa <;> cases ob <;> jvm_prove
  · cases oa <;> cases ob <;> jvm_prove

end ExternalDeps.KotlinJvmVerification

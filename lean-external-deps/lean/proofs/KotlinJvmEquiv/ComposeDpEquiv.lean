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
open ExternalDeps.KotlinJvmBytecode

/-- Private extension domain for self-contained Compose `Dp` / `DpOffset` JVM verification. -/
inductive CdpExt where
  | empty
  deriving DecidableEq, Repr, Inhabited

/-- Initial JVM state helper for Compose `Dp` / `DpOffset` bytecode execution. -/
def cdpInitState (slots : List (Nat × Jvm.JvmVal CdpExt))
    (jvmHeap : Jvm.JvmHeap CdpExt := {}) : Jvm.JvmState CdpExt Unit :=
  Jvm.initJvmState slots (.i32 0) () jvmHeap

/-- Heap containing a single boxed `androidx/compose/ui/unit/Dp` instance at address `0`. -/
def cdpDpHeap (v : Float32) : Jvm.JvmHeap CdpExt :=
  { objects := #[.instance "androidx/compose/ui/unit/Dp" [("value", .f32 v)]] }

/-- Heap containing two boxed `androidx/compose/ui/unit/Dp` instances at addresses `0` and `1`. -/
def cdpTwoDpHeap (a b : Float32) : Jvm.JvmHeap CdpExt :=
  { objects := #[
      .instance "androidx/compose/ui/unit/Dp" [("value", .f32 a)],
      .instance "androidx/compose/ui/unit/Dp" [("value", .f32 b)]
    ] }

/-- Heap containing a boxed `Dp` at address `0` and a plain `java/lang/Object` at address `1`. -/
def cdpDpAndObjHeap (v : Float32) : Jvm.JvmHeap CdpExt :=
  { objects := #[
      .instance "androidx/compose/ui/unit/Dp" [("value", .f32 v)],
      .instance "java/lang/Object" []
    ] }

/-- Heap containing a single boxed `androidx/compose/ui/unit/DpOffset` instance at address `0`. -/
def cdpDpOffsetHeap (p : UInt64) : Jvm.JvmHeap CdpExt :=
  { objects := #[.instance "androidx/compose/ui/unit/DpOffset" [("packedValue", .i64 p)]] }

/-- Heap containing two boxed `androidx/compose/ui/unit/DpOffset` instances at addresses `0` and `1`. -/
def cdpTwoDpOffsetHeap (a b : UInt64) : Jvm.JvmHeap CdpExt :=
  { objects := #[
      .instance "androidx/compose/ui/unit/DpOffset" [("packedValue", .i64 a)],
      .instance "androidx/compose/ui/unit/DpOffset" [("packedValue", .i64 b)]
    ] }

/-- Heap containing a boxed `DpOffset` at address `0` and a plain `java/lang/Object` at address `1`. -/
def cdpDpOffsetAndObjHeap (p : UInt64) : Jvm.JvmHeap CdpExt :=
  { objects := #[
      .instance "androidx/compose/ui/unit/DpOffset" [("packedValue", .i64 p)],
      .instance "java/lang/Object" []
    ] }

/-- Heap containing a single plain `java/lang/Object` instance at address `0`. -/
def cdpPlainObjHeap : Jvm.JvmHeap CdpExt :=
  { objects := #[.instance "java/lang/Object" []] }

/-- Exact model of `java.lang.Float.floatToIntBits` (collapses all NaNs to `0x7fc00000`). -/
def cdpFloatToIntBits (f : Float32) : UInt32 :=
  if f.isNaN then (0x7fc00000 : UInt32) else f.toBits

/-- Exact model of `java.lang.Float.compare(float, float)`. -/
def cdpFloatCompare (a b : Float32) : UInt32 :=
  if a < b then (4294967295 : UInt32)
  else if a > b then 1
  else
    let ba := cdpFloatToIntBits a
    let bb := cdpFloatToIntBits b
    if ba == bb then 0
    else if ba.toBitVec.slt bb.toBitVec then (4294967295 : UInt32)
    else 1

/-- Compose `Dp.compareTo-0680j_4`: returns `0` if either operand is `NaN`, else `Float.compare`. -/
def cdpDpCompare (a b : Float32) : UInt32 :=
  if a.isNaN || b.isNaN then 0 else cdpFloatCompare a b

/-- Compose `Dp.toString-impl` parameterized by `Float.toString` formatting. -/
def cdpDpToString (formatF32 : Float32 → String) (v : Float32) : String :=
  if v.isNaN then "Dp.Unspecified" else formatF32 v ++ ".dp"

/-- Pack two `Float32` `Dp` values into Compose's 64-bit `DpOffset` payload. -/
def cdpPackDpOffset (x y : Float32) : UInt64 :=
  (x.toBits.toUInt64 <<< 32) ||| y.toBits.toUInt64

/-- Unpack the X component of a `DpOffset` payload (matches `DpOffset.getX-D9Ej5fM` with `+ 0f`). -/
def cdpUnpackDpOffsetX (p : UInt64) : Float32 :=
  Float32.ofBits (p >>> 32).toUInt32 + Float32.ofBits 0

/-- Unpack the Y component of a `DpOffset` payload (matches `DpOffset.getY-D9Ej5fM` with `+ 0f`). -/
def cdpUnpackDpOffsetY (p : UInt64) : Float32 :=
  Float32.ofBits p.toUInt32 + Float32.ofBits 0

/-- Bit representation of `DpOffset.Unspecified` (`0x7fc00000_7fc00000`). -/
def cdpDpOffsetUnspecifiedBits : UInt64 := 9205357640488583168

/-- Compose `DpOffset.toString-impl` parameterized by `Float.toString` formatting. -/
def cdpDpOffsetToString (formatF32 : Float32 → String) (p : UInt64) : String :=
  if p == cdpDpOffsetUnspecifiedBits then "DpOffset.Unspecified"
  else "(" ++ cdpDpToString formatF32 (cdpUnpackDpOffsetX p) ++ ", " ++
    cdpDpToString formatF32 (cdpUnpackDpOffsetY p) ++ ")"

/-- Read the `value : F` field from a heap-allocated `androidx/compose/ui/unit/Dp`. -/
def cdpReadDpValue? (jh : Jvm.JvmHeap CdpExt) (v : Jvm.JvmVal CdpExt) : Option Float32 :=
  match v with
  | .heapRef addr =>
    match jh.objects.toList[addr]? with
    | some (.instance "androidx/compose/ui/unit/Dp" fields) =>
      match (fields.find? (fun (f, _) => f == "value")).map Prod.snd with
      | some (.f32 f) => some f
      | _ => none
    | _ => none
  | _ => none

/-- Read the `packedValue : J` field from a heap-allocated `androidx/compose/ui/unit/DpOffset`. -/
def cdpReadDpOffsetPacked? (jh : Jvm.JvmHeap CdpExt) (v : Jvm.JvmVal CdpExt) : Option UInt64 :=
  match v with
  | .heapRef addr =>
    match jh.objects.toList[addr]? with
    | some (.instance "androidx/compose/ui/unit/DpOffset" fields) =>
      match (fields.find? (fun (f, _) => f == "packedValue")).map Prod.snd with
      | some (.i64 p) => some p
      | _ => none
    | _ => none
  | _ => none

/-- Self-contained JVM hooks for Compose `Dp` and `DpOffset` bytecode execution. -/
def mkCdpHooks (formatF32 : Float32 → String := toString) : Jvm.JvmHooks CdpExt Unit where
  stepNewClass st cls :=
    match cls with
    | "androidx/compose/ui/unit/Dp" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance "androidx/compose/ui/unit/Dp" [("value", .f32 (Float32.ofBits 0))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/unit/Dp$Companion" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance "androidx/compose/ui/unit/Dp$Companion" [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/unit/DpOffset" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance "androidx/compose/ui/unit/DpOffset" [("packedValue", .i64 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/unit/DpOffset$Companion" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance "androidx/compose/ui/unit/DpOffset$Companion" [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | _ => .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", obj :: rest =>
      if obj.isNull then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/ui/unit/Dp", "<init>", "(F)V", v :: .heapRef addr :: rest =>
      match v.asF32? with
      | some f =>
        let h' := st.jvmHeap.writeField addr "value" (.f32 f)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "androidx/compose/ui/unit/Dp$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/ui/unit/DpOffset", "<init>", "(J)V", v :: .heapRef addr :: rest =>
      match v.asI64? with
      | some p =>
        let h' := st.jvmHeap.writeField addr "packedValue" (.i64 p)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "androidx/compose/ui/unit/DpOffset$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: .heapRef _addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/unit/Dp", "unbox-impl", "()F", obj :: rest =>
      match cdpReadDpValue? st.jvmHeap obj with
      | some f => .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Dp", "compareTo-0680j_4", "(F)I", other :: obj :: rest =>
      match cdpReadDpValue? st.jvmHeap obj, other.asF32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i32 (cdpDpCompare va vb) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/unit/DpOffset", "unbox-impl", "()J", obj :: rest =>
      match cdpReadDpOffsetPacked? st.jvmHeap obj with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Float", "isNaN", "(F)Z", a :: rest =>
      match a.asF32? with
      | some f => .inl (some { st with pc := st.pc + 1, stack := .i32 (if f.isNaN then 1 else 0) :: rest })
      | none => .inr none
    | "java/lang/Float", "compare", "(FF)I", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i32 (cdpFloatCompare va vb) :: rest })
      | _, _ => .inr none
    | "java/lang/Float", "hashCode", "(F)I", a :: rest =>
      match a.asF32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i32 (cdpFloatToIntBits va) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Dp", "constructor-impl", "(F)F", a :: rest =>
      match a.asF32? with
      | some f => .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Dp", "compareTo-0680j_4", "(FF)I", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .i32 (cdpDpCompare va vb) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/unit/Dp", "toString-impl", "(F)Ljava/lang/String;", a :: rest =>
      match a.asF32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .str (cdpDpToString formatF32 va) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Dp", "hashCode-impl", "(F)I", a :: rest =>
      match a.asF32? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i32 (cdpFloatToIntBits va) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Dp", "equals-impl", "(FLjava/lang/Object;)Z", other :: a :: rest =>
      match a.asF32? with
      | some va =>
        let eq := match cdpReadDpValue? st.jvmHeap other with
          | some vb => cdpFloatCompare va vb == 0
          | none => false
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/DpOffset", "constructor-impl", "(J)J", a :: rest =>
      match a.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/DpOffset", "getX-D9Ej5fM", "(J)F", a :: rest =>
      match a.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .f32 (cdpUnpackDpOffsetX p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/DpOffset", "getY-D9Ej5fM", "(J)F", a :: rest =>
      match a.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .f32 (cdpUnpackDpOffsetY p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/DpOffset", "copy-tPigGR8", "(JFF)J", y :: x :: _self :: rest =>
      match x.asF32?, y.asF32? with
      | some vx, some vy => .inl (some { st with pc := st.pc + 1, stack := .i64 (cdpPackDpOffset vx vy) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/unit/DpOffset", "toString-impl", "(J)Ljava/lang/String;", a :: rest =>
      match a.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .str (cdpDpOffsetToString formatF32 p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/DpOffset", "hashCode-impl", "(J)I", a :: rest =>
      match a.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i32 (p ^^^ (p >>> 32)).toUInt32 :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/DpOffset", "equals-impl", "(JLjava/lang/Object;)Z", other :: a :: rest =>
      match a.asI64? with
      | some pa =>
        let eq := match cdpReadDpOffsetPacked? st.jvmHeap other with
          | some pb => pa == pb
          | none => false
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
      | none => .inr none
    | _, _, _, _ => .inr none
  formatConcatArgExt _ _ v :=
    match v with
    | .f32 f => some (formatF32 f)
    | _ => none

abbrev cdpHooks : Jvm.JvmHooks CdpExt Unit := mkCdpHooks

local instance (formatF32 : Float32 → String) : Jvm.HasDefaultIsZero (mkCdpHooks formatF32) := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero cdpHooks := ⟨rfl⟩

/-! ### Bit-vector packing/unpacking helper lemmas -/

private theorem cdp_signExtend_u32_shl32 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64 =
      a.toUInt64 <<< 32 := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 : (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64).toBitVec =
      BitVec.signExtend 64 a.toBitVec <<< (32 : Nat) := by rfl
  have h2 : (a.toUInt64 <<< 32).toBitVec = BitVec.setWidth 64 a.toBitVec <<< (32 : Nat) := by rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp [BitVec.getElem_shiftLeft, hlt]
  · have hlt2 : i - 32 < 32 := by omega
    simp [BitVec.getElem_shiftLeft, BitVec.getElem_signExtend, BitVec.getElem_setWidth, hlt, hlt2]

private theorem cdp_signExtend_u32_and_low32 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) &&& 4294967295 = a.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 : (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) &&& 4294967295).toBitVec =
      BitVec.signExtend 64 a.toBitVec &&& BitVec.setWidth 64 (BitVec.allOnes 32) := by rfl
  have h2 : a.toUInt64.toBitVec = BitVec.setWidth 64 a.toBitVec := by rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp only [BitVec.getElem_and, BitVec.getElem_signExtend, BitVec.getElem_setWidth,
      BitVec.getLsbD_eq_getElem hlt, BitVec.getElem_allOnes, hlt, ↓reduceDIte, Bool.and_true]
  · have hge : 32 ≤ i := Nat.le_of_not_lt hlt
    simp only [BitVec.getElem_and, BitVec.getElem_signExtend, BitVec.getElem_setWidth,
      BitVec.getLsbD_allOnes, hlt, ↓reduceDIte, decide_false, Bool.and_false]
    exact (BitVec.getLsbD_of_ge a.toBitVec i hge).symm

private theorem cdp_lshr32_toUInt32 (p : UInt64) :
    (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 =
      (p >>> 32).toUInt32 := by
  change (UInt64.ofBitVec (p.toBitVec.sshiftRight 32)).toUInt32 = (p >>> 32).toUInt32
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((p.toBitVec.sshiftRight 32).setWidth 32).getLsbD i = ((p.toBitVec >>> 32).setWidth 32).getLsbD i
  have hle : ¬ (64 ≤ i) := by omega
  have hadd : 32 + i < 64 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight,
    hi, hle, hadd, decide_true, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]

private theorem cdp_and_low32_toUInt32 (p : UInt64) :
    (p &&& 4294967295).toUInt32 = p.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((p.toBitVec &&& 4294967295#64).setWidth 32).getLsbD i = (p.toBitVec.setWidth 32).getLsbD i
  have hmask : (4294967295#64).getLsbD i = true := by
    have hi64 : i < 64 := by omega
    rw [BitVec.getLsbD_ofNat, show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.testBit_two_pow_sub_one]
    simp [hi, hi64]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, hmask, decide_true, Bool.and_true, Bool.true_and]

private theorem cdp_pack_eq (x y : Float32) :
    (UInt64.ofBitVec (BitVec.signExtend 64 x.toBits.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
      (UInt64.ofBitVec (BitVec.signExtend 64 y.toBits.toBitVec) &&& 4294967295) =
    cdpPackDpOffset x y := by
  rw [cdp_signExtend_u32_shl32, cdp_signExtend_u32_and_low32]
  rfl

/-! ### `androidx.compose.ui.unit.Dp` (24 methods) -/

theorem dp_getValue_equiv (v : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 10 Dp_getValue_prog
        (cdpInitState [(0, .heapRef 0)] (cdpDpHeap v)) =
        some (.f32 v, endSt) := by
  jvm_prove

theorem dp_plus_equiv (a b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 20 Dp_plus_prog
        (cdpInitState [(0, .f32 a), (1, .f32 b)]) =
        some (.f32 ((a + b) + Float32.ofBits 0), endSt) := by
  jvm_prove

theorem dp_minus_equiv (a b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 20 Dp_minus_prog
        (cdpInitState [(0, .f32 a), (1, .f32 b)]) =
        some (.f32 ((a - b) + Float32.ofBits 0), endSt) := by
  jvm_prove

theorem dp_unaryMinus_equiv (a : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 20 Dp_unaryMinus_prog
        (cdpInitState [(0, .f32 a)]) =
        some (.f32 ((-a) + Float32.ofBits 0), endSt) := by
  jvm_prove

theorem dp_div_equiv (a b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 20 Dp_div_prog
        (cdpInitState [(0, .f32 a), (1, .f32 b)]) =
        some (.f32 ((a / b) + Float32.ofBits 0), endSt) := by
  jvm_prove

theorem dp_div_1_equiv (a : Float32) (b : Int32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 20 Dp_div_1_prog
        (cdpInitState [(0, .f32 a), (1, .i32 b.toUInt32)]) =
        some (.f32 ((a / Jvm.i32ToFloat32 b.toUInt32) + Float32.ofBits 0), endSt) := by
  jvm_prove

theorem dp_div_2_equiv (a b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 20 Dp_div_2_prog
        (cdpInitState [(0, .f32 a), (1, .f32 b)]) =
        some (.f32 (a / b), endSt) := by
  jvm_prove

theorem dp_times_equiv (a b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 20 Dp_times_prog
        (cdpInitState [(0, .f32 a), (1, .f32 b)]) =
        some (.f32 ((a * b) + Float32.ofBits 0), endSt) := by
  jvm_prove

theorem dp_times_1_equiv (a : Float32) (b : Int32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 20 Dp_times_1_prog
        (cdpInitState [(0, .f32 a), (1, .i32 b.toUInt32)]) =
        some (.f32 ((a * Jvm.i32ToFloat32 b.toUInt32) + Float32.ofBits 0), endSt) := by
  jvm_prove

theorem dp_compareTo_equiv (a b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 25 Dp_compareTo_prog
        (cdpInitState [(0, .f32 a), (1, .f32 b)]) =
        some (.i32 (cdpDpCompare a b), endSt) := by
  unfold cdpDpCompare
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · jvm_to_fast
      dsimp only [cdpInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [ha]
      jvm_auto_step
      simp only [hb]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [cdpInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [ha]
      jvm_auto_step
      simp only [hb]
      jvm_auto_step
  · jvm_to_fast
    dsimp only [cdpInitState, Jvm.initJvmState]
    jvm_auto_step
    simp only [ha]
    jvm_auto_step

theorem dp_compareTo_1_equiv (a b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 Dp_compareTo_1_prog
        (cdpInitState [(0, .heapRef 0), (1, .f32 b)] (cdpDpHeap a)) =
        some (.i32 (cdpDpCompare a b), endSt) := by
  jvm_prove

theorem dp_toString_impl_equiv (formatF32 : Float32 → String) (v : Float32) :
    ∃ endSt,
      Jvm.runJvmRes (mkCdpHooks formatF32) 25 Dp_toString_impl_prog
        (cdpInitState [(0, .f32 v)]) =
        some (.str (cdpDpToString formatF32 v), endSt) := by
  unfold cdpDpToString
  cases hv : v.isNaN
  · jvm_to_fast
    dsimp only [cdpInitState, Jvm.initJvmState]
    jvm_auto_step
    simp only [hv]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [cdpInitState, Jvm.initJvmState]
    jvm_auto_step
    simp only [hv]
    jvm_auto_step

theorem dp_toString_equiv (formatF32 : Float32 → String) (v : Float32) :
    ∃ endSt,
      Jvm.runJvmRes (mkCdpHooks formatF32) 15 Dp_toString_prog
        (cdpInitState [(0, .heapRef 0)] (cdpDpHeap v)) =
        some (.str (cdpDpToString formatF32 v), endSt) := by
  jvm_prove

theorem dp_hashCode_impl_equiv (v : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 10 Dp_hashCode_impl_prog
        (cdpInitState [(0, .f32 v)]) =
        some (.i32 (cdpFloatToIntBits v), endSt) := by
  jvm_prove

theorem dp_hashCode_equiv (v : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 Dp_hashCode_prog
        (cdpInitState [(0, .heapRef 0)] (cdpDpHeap v)) =
        some (.i32 (cdpFloatToIntBits v), endSt) := by
  jvm_prove

theorem dp_equals_impl_boxed_equiv (a b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 25 Dp_equals_impl_prog
        (cdpInitState [(0, .f32 a), (1, .heapRef 0)] (cdpDpHeap b)) =
        some (.i32 (if cdpFloatCompare a b == 0 then 1 else 0), endSt) := by
  cases hc : (cdpFloatCompare a b == 0)
  · jvm_to_fast
    dsimp only [cdpInitState, Jvm.initJvmState]
    jvm_auto_step
    rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := cdpHooks) (h := hc)]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [cdpInitState, Jvm.initJvmState]
    jvm_auto_step
    rw [Jvm.runJvmResFast_ifeq_branch (hooks := cdpHooks) (h := beq_iff_eq.mp hc)]
    dsimp only [Dp_equals_impl_prog, List.drop]
    jvm_auto_step

theorem dp_equals_impl_null_equiv (a : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 Dp_equals_impl_prog
        (cdpInitState [(0, .f32 a), (1, .null)]) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem dp_equals_impl_other_equiv (a : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 Dp_equals_impl_prog
        (cdpInitState [(0, .f32 a), (1, .heapRef 0)] cdpPlainObjHeap) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem dp_equals_boxed_equiv (a b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 Dp_equals_prog
        (cdpInitState [(0, .heapRef 0), (1, .heapRef 1)] (cdpTwoDpHeap a b)) =
        some (.i32 (if cdpFloatCompare a b == 0 then 1 else 0), endSt) := by
  jvm_prove

theorem dp_equals_null_equiv (a : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 Dp_equals_prog
        (cdpInitState [(0, .heapRef 0), (1, .null)] (cdpDpHeap a)) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem dp_equals_other_equiv (a : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 Dp_equals_prog
        (cdpInitState [(0, .heapRef 0), (1, .heapRef 1)] (cdpDpAndObjHeap a)) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem dp_init_equiv (v : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 Dp_init_prog
        (cdpInitState [(0, .heapRef 0), (1, .f32 v)] (cdpDpHeap (Float32.ofBits 0))) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "value" = some (.f32 v) := by
  jvm_prove

theorem dp_constructor_impl_equiv (v : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 10 Dp_constructor_impl_prog
        (cdpInitState [(0, .f32 v)]) =
        some (.f32 v, endSt) := by
  jvm_prove

theorem dp_box_impl_equiv (v : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 Dp_box_impl_prog
        (cdpInitState [(0, .f32 v)]) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "value" = some (.f32 v) := by
  jvm_prove

theorem dp_unbox_impl_equiv (v : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 10 Dp_unbox_impl_prog
        (cdpInitState [(0, .heapRef 0)] (cdpDpHeap v)) =
        some (.f32 v, endSt) := by
  jvm_prove

theorem dp_equals_impl0_equiv (a b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 Dp_equals_impl0_prog
        (cdpInitState [(0, .f32 a), (1, .f32 b)]) =
        some (.i32 (if cdpFloatCompare a b == 0 then 1 else 0), endSt) := by
  cases hc : (cdpFloatCompare a b == 0)
  · jvm_to_fast
    dsimp only [cdpInitState, Jvm.initJvmState]
    jvm_auto_step
    rw [Jvm.runJvmResFast_ifne_branch (hooks := cdpHooks) (h := hc)]
    dsimp only [Dp_equals_impl0_prog, List.drop]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [cdpInitState, Jvm.initJvmState]
    jvm_auto_step
    rw [Jvm.runJvmResFast_ifne_fallthrough (hooks := cdpHooks) (h := beq_iff_eq.mp hc)]
    jvm_auto_step

theorem dp_compareTo_2_equiv (a b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 Dp_compareTo_2_prog
        (cdpInitState [(0, .heapRef 0), (1, .heapRef 1)] (cdpTwoDpHeap a b)) =
        some (.i32 (cdpDpCompare a b), endSt) := by
  jvm_prove

theorem dp_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 Dp_clinit_prog (cdpInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/unit/Dp" "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance "androidx/compose/ui/unit/Dp$Companion" []) := by
  jvm_prove

/-! ### `androidx.compose.ui.unit.DpOffset` (21 methods) -/

theorem dpOffset_getPackedValue_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 10 DpOffset_getPackedValue_prog
        (cdpInitState [(0, .heapRef 0)] (cdpDpOffsetHeap p)) =
        some (.i64 p, endSt) := by
  jvm_prove

theorem dpOffset_getX_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 35 DpOffset_getX_prog
        (cdpInitState [(0, .i64 p)]) =
        some (.f32 (cdpUnpackDpOffsetX p), endSt) := by
  unfold cdpUnpackDpOffsetX
  rw [← cdp_lshr32_toUInt32 p]
  jvm_prove

theorem dpOffset_getX_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 5 DpOffset_getX_D9Ej5fM_annotations_prog
        (cdpInitState []) =
        some (.unit, endSt) := by
  jvm_prove

theorem dpOffset_getY_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 35 DpOffset_getY_prog
        (cdpInitState [(0, .i64 p)]) =
        some (.f32 (cdpUnpackDpOffsetY p), endSt) := by
  unfold cdpUnpackDpOffsetY
  rw [← cdp_and_low32_toUInt32 p]
  jvm_prove

theorem dpOffset_getY_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 5 DpOffset_getY_D9Ej5fM_annotations_prog
        (cdpInitState []) =
        some (.unit, endSt) := by
  jvm_prove

theorem dpOffset_copy_equiv (self : UInt64) (x y : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 35 DpOffset_copy_prog
        (cdpInitState [(0, .i64 self), (2, .f32 x), (3, .f32 y)]) =
        some (.i64 (cdpPackDpOffset x y), endSt) := by
  rw [← cdp_pack_eq x y]
  jvm_prove

theorem dpOffset_copy_default_equiv (self : UInt64) (x y : Float32) (mask : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 30 DpOffset_copy_tPigGR8_default_prog
        (cdpInitState [(0, .i64 self), (2, .f32 x), (3, .f32 y), (4, .i32 mask)]) =
        some (.i64 (cdpPackDpOffset
          (if (mask &&& 1) == 0 then x else cdpUnpackDpOffsetX self)
          (if (mask &&& 2) == 0 then y else cdpUnpackDpOffsetY self)), endSt) := by
  cases h1 : ((mask &&& 1) == 0)
  · cases h2 : ((mask &&& 2) == 0)
    · jvm_to_fast
      dsimp only [cdpInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := cdpHooks) (h := h1)]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := cdpHooks) (h := h2)]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [cdpInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := cdpHooks) (h := h1)]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := cdpHooks) (h := beq_iff_eq.mp h2)]
      dsimp only [DpOffset_copy_tPigGR8_default_prog, List.drop]
      jvm_auto_step
  · cases h2 : ((mask &&& 2) == 0)
    · jvm_to_fast
      dsimp only [cdpInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := cdpHooks) (h := beq_iff_eq.mp h1)]
      dsimp only [DpOffset_copy_tPigGR8_default_prog, List.drop]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_fallthrough (hooks := cdpHooks) (h := h2)]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [cdpInitState, Jvm.initJvmState]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := cdpHooks) (h := beq_iff_eq.mp h1)]
      dsimp only [DpOffset_copy_tPigGR8_default_prog, List.drop]
      jvm_auto_step
      rw [Jvm.runJvmResFast_ifeq_branch (hooks := cdpHooks) (h := beq_iff_eq.mp h2)]
      dsimp only [DpOffset_copy_tPigGR8_default_prog, List.drop]
      jvm_auto_step

theorem dpOffset_minus_equiv (a b : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 70 DpOffset_minus_prog
        (cdpInitState [(0, .i64 a), (2, .i64 b)]) =
        some (.i64 (cdpPackDpOffset
          ((cdpUnpackDpOffsetX a - cdpUnpackDpOffsetX b) + Float32.ofBits 0)
          ((cdpUnpackDpOffsetY a - cdpUnpackDpOffsetY b) + Float32.ofBits 0)), endSt) := by
  rw [← cdp_pack_eq]
  jvm_prove

theorem dpOffset_plus_equiv (a b : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 70 DpOffset_plus_prog
        (cdpInitState [(0, .i64 a), (2, .i64 b)]) =
        some (.i64 (cdpPackDpOffset
          ((cdpUnpackDpOffsetX a + cdpUnpackDpOffsetX b) + Float32.ofBits 0)
          ((cdpUnpackDpOffsetY a + cdpUnpackDpOffsetY b) + Float32.ofBits 0)), endSt) := by
  rw [← cdp_pack_eq]
  jvm_prove

private theorem cdp_concat_pair_str (sx sy : String) :
    String.singleton '(' ++
      (sx ++ (String.singleton ',' ++ (String.singleton ' ' ++ (sy ++ (String.singleton ')' ++ ""))))) =
      "(" ++ sx ++ ", " ++ sy ++ ")" := by
  have h1 : String.singleton '(' = "(" := rfl
  have h2 : String.singleton ',' = "," := rfl
  have h3 : String.singleton ' ' = " " := rfl
  have h4 : String.singleton ')' = ")" := rfl
  rw [h1, h2, h3, h4, String.append_empty]
  simp only [String.append_assoc]
  rfl

theorem dpOffset_toString_impl_equiv (formatF32 : Float32 → String) (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes (mkCdpHooks formatF32) 35 DpOffset_toString_impl_prog
        (cdpInitState [(0, .i64 p)]) =
        some (.str (cdpDpOffsetToString formatF32 p), endSt) := by
  unfold cdpDpOffsetToString cdpDpOffsetUnspecifiedBits
  cases heq : (p == (9205357640488583168 : UInt64))
  · cases hslt : p.toBitVec.slt (9205357640488583168 : UInt64).toBitVec
    · jvm_to_fast
      dsimp only [cdpInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
      have hstr := cdp_concat_pair_str
        (cdpDpToString formatF32 (cdpUnpackDpOffsetX p))
        (cdpDpToString formatF32 (cdpUnpackDpOffsetY p))
      exact congrArg (fun s => some (Jvm.JvmVal.str s, _)) hstr
    · jvm_to_fast
      dsimp only [cdpInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
      have hstr := cdp_concat_pair_str
        (cdpDpToString formatF32 (cdpUnpackDpOffsetX p))
        (cdpDpToString formatF32 (cdpUnpackDpOffsetY p))
      exact congrArg (fun s => some (Jvm.JvmVal.str s, _)) hstr
  · jvm_to_fast
    dsimp only [cdpInitState, Jvm.initJvmState]
    jvm_auto_step
    simp only [heq]
    jvm_auto_step

theorem dpOffset_toString_equiv (formatF32 : Float32 → String) (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes (mkCdpHooks formatF32) 15 DpOffset_toString_prog
        (cdpInitState [(0, .heapRef 0)] (cdpDpOffsetHeap p)) =
        some (.str (cdpDpOffsetToString formatF32 p), endSt) := by
  jvm_prove

theorem dpOffset_hashCode_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 10 DpOffset_hashCode_impl_prog
        (cdpInitState [(0, .i64 p)]) =
        some (.i32 (p ^^^ (p >>> 32)).toUInt32, endSt) := by
  jvm_prove

theorem dpOffset_hashCode_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 DpOffset_hashCode_prog
        (cdpInitState [(0, .heapRef 0)] (cdpDpOffsetHeap p)) =
        some (.i32 (p ^^^ (p >>> 32)).toUInt32, endSt) := by
  jvm_prove

theorem dpOffset_equals_impl_boxed_equiv (a b : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 25 DpOffset_equals_impl_prog
        (cdpInitState [(0, .i64 a), (2, .heapRef 0)] (cdpDpOffsetHeap b)) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  cases heq : (a == b)
  · cases hslt : a.toBitVec.slt b.toBitVec
    · jvm_to_fast
      dsimp only [cdpInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [cdpInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
  · jvm_to_fast
    dsimp only [cdpInitState, Jvm.initJvmState]
    jvm_auto_step
    simp only [heq]
    jvm_auto_step

theorem dpOffset_equals_impl_null_equiv (a : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 DpOffset_equals_impl_prog
        (cdpInitState [(0, .i64 a), (2, .null)]) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem dpOffset_equals_impl_other_equiv (a : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 DpOffset_equals_impl_prog
        (cdpInitState [(0, .i64 a), (2, .heapRef 0)] cdpPlainObjHeap) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem dpOffset_equals_boxed_equiv (a b : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 DpOffset_equals_prog
        (cdpInitState [(0, .heapRef 0), (1, .heapRef 1)] (cdpTwoDpOffsetHeap a b)) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  jvm_prove

theorem dpOffset_equals_null_equiv (a : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 DpOffset_equals_prog
        (cdpInitState [(0, .heapRef 0), (1, .null)] (cdpDpOffsetHeap a)) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem dpOffset_equals_other_equiv (a : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 DpOffset_equals_prog
        (cdpInitState [(0, .heapRef 0), (1, .heapRef 1)] (cdpDpOffsetAndObjHeap a)) =
        some (.i32 0, endSt) := by
  jvm_prove

theorem dpOffset_init_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 DpOffset_init_prog
        (cdpInitState [(0, .heapRef 0), (1, .i64 p)] (cdpDpOffsetHeap 0)) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "packedValue" = some (.i64 p) := by
  jvm_prove

theorem dpOffset_constructor_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 10 DpOffset_constructor_impl_prog
        (cdpInitState [(0, .i64 p)]) =
        some (.i64 p, endSt) := by
  jvm_prove

theorem dpOffset_box_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 DpOffset_box_impl_prog
        (cdpInitState [(0, .i64 p)]) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "packedValue" = some (.i64 p) := by
  jvm_prove

theorem dpOffset_unbox_impl_equiv (p : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 10 DpOffset_unbox_impl_prog
        (cdpInitState [(0, .heapRef 0)] (cdpDpOffsetHeap p)) =
        some (.i64 p, endSt) := by
  jvm_prove

theorem dpOffset_equals_impl0_equiv (a b : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 DpOffset_equals_impl0_prog
        (cdpInitState [(0, .i64 a), (2, .i64 b)]) =
        some (.i32 (if a == b then 1 else 0), endSt) := by
  cases heq : (a == b)
  · cases hslt : a.toBitVec.slt b.toBitVec
    · jvm_to_fast
      dsimp only [cdpInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
    · jvm_to_fast
      dsimp only [cdpInitState, Jvm.initJvmState]
      jvm_auto_step
      simp only [heq, hslt]
      jvm_auto_step
  · jvm_to_fast
    dsimp only [cdpInitState, Jvm.initJvmState]
    jvm_auto_step
    simp only [heq]
    jvm_auto_step

theorem dpOffset_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cdpHooks 15 DpOffset_clinit_prog (cdpInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/unit/DpOffset" "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance "androidx/compose/ui/unit/DpOffset$Companion" []) := by
  jvm_prove

end ExternalDeps.KotlinJvmVerification

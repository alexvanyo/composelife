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

/-- Self-contained JVM extension values for Compose `Offset` / `Rect` / `Function0` verification. -/
inductive CgmExt where
  | boxedOffset (v : UInt64)
  | offsetFn0 (v : UInt64)
  | rect (left top right bottom : Float32)
  deriving Repr, Inhabited

def beqCgmExt : CgmExt → CgmExt → Bool
  | .boxedOffset a, .boxedOffset b => a == b
  | .offsetFn0 a, .offsetFn0 b => a == b
  | .rect l1 t1 r1 b1, .rect l2 t2 r2 b2 =>
    l1.toBits == l2.toBits && t1.toBits == t2.toBits &&
      r1.toBits == r2.toBits && b1.toBits == b2.toBits
  | _, _ => false

abbrev CgmVal := Jvm.JvmVal CgmExt
abbrev CgmState := Jvm.JvmState CgmExt Unit

def initCgmState (slots : List (Nat × CgmVal))
    (jvmHeap : Jvm.JvmHeap CgmExt := {}) : CgmState :=
  Jvm.initJvmState slots (.i32 0) () jvmHeap

def cgmIsNonHeapRef : CgmVal → Bool
  | .null | .str _ | .boxedInt _ | .boxedLong _ | .boxedBool _ | .boxedByte _
  | .boxedUInt _ | .boxedULong _ | .boxedUByte _ | .pair _ _ | .ext _ | .allocRef _ => true
  | _ => false

/-! ### Pure specification models -/

def cgmPackOffset (x y : Float32) : UInt64 :=
  (x.toBits.toUInt64 <<< 32) ||| y.toBits.toUInt64

def cgmUnpackOffsetX (packed : UInt64) : Float32 :=
  Float32.ofBits (packed >>> 32).toUInt32

def cgmUnpackOffsetY (packed : UInt64) : Float32 :=
  Float32.ofBits packed.toUInt32

def cgmFloatLerp (start stop fraction : Float32) : Float32 :=
  (Jvm.i32ToFloat32 1 - fraction) * start + fraction * stop

def cgmOffsetIsFinite (packed : UInt64) : Bool :=
  (((packed >>> 32).toUInt32 &&& 0x7F800000) != 0x7F800000) &&
    ((packed.toUInt32 &&& 0x7F800000) != 0x7F800000)

def cgmOffsetIsSpecified (packed : UInt64) : Bool :=
  (packed &&& 9223372034707292159) != 9205357640488583168

def cgmOffsetIsUnspecified (packed : UInt64) : Bool :=
  (packed &&& 9223372034707292159) == 9205357640488583168

def cgmJavaMathMinF32 (a b : Float32) : Float32 :=
  if a.isNaN then a
  else if a == 0.0 && b == 0.0 && b.toBits == 0x80000000 then b
  else if a ≤ b then a else b

def cgmJavaMathMaxF32 (a b : Float32) : Float32 :=
  if a.isNaN then a
  else if a == 0.0 && b == 0.0 && a.toBits == 0x80000000 then b
  else if a ≥ b then a else b

def cgmJavaMathAbsF32 (a : Float32) : Float32 :=
  Float32.ofBits (a.toBits &&& 0x7FFFFFFF)

def cgmJavaMathRound (d : Float) : UInt64 :=
  if d.isNaN then 0 else Jvm.floatToI64 (d + 0.5).floor

def cgmFastIsFiniteF32 (f : Float32) : Bool :=
  (f.toBits &&& 2147483647) < 2139095040

def cgmFastIsFiniteF64 (d : Float) : Bool :=
  (d.toBits &&& 9223372036854775807) < 9218868437227405312

def cgmFastCbrt (x : Float32) : Float32 :=
  let v : UInt64 := UInt64.ofBitVec (x.toBits.toBitVec.signExtend 64) &&& 8589934591
  let estBits : UInt32 := 709952852 + (UInt64.ofBitVec (v.toBitVec.sdiv 3#64)).toUInt32
  let e0 : Float32 := Float32.ofBits estBits
  let third : Float32 := Float32.ofBits 1051372203
  let e1 : Float32 := e0 - (e0 - x / (e0 * e0)) * third
  e1 - (e1 - x / (e1 * e1)) * third

def cgmNormalizedAngleSin (angle : Float32) : Float32 :=
  let t : Float32 := angle - (angle + Float32.ofBits 1056964608).toFloat.floor.toFloat32
  let abs2t : Float32 := Float32.ofBits 1073741824 * cgmJavaMathAbsF32 t
  let u : Float32 := Float32.ofBits 1065353216 - abs2t
  ((Float32.ofBits 1090519040 * t) * u) / (Float32.ofBits 1067450368 - abs2t * u)

def cgmNormalizedAngleCos (angle : Float32) : Float32 :=
  cgmNormalizedAngleSin (angle + Float32.ofBits 1048576000)

def cgmEqualsIncludingNaN (a b : Float32) : Bool :=
  (a.isNaN && b.isNaN) || (!(a < b) && (a == b))

/-! ### Self-contained JVM hooks -/

def cgmHooks : Jvm.JvmHooks CgmExt Unit where
  beqExt := beqCgmExt
  checkInstanceOf cls v :=
    match cls, v with
    | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => true
    | "java/lang/Object", .ext (.boxedOffset _) => true
    | "androidx/compose/ui/geometry/Rect", .ext (.rect _ _ _ _) => true
    | "java/lang/Object", .ext (.rect _ _ _ _) => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => some v
    | "java/lang/Object", .ext (.boxedOffset _) => some v
    | "androidx/compose/ui/geometry/Rect", .ext (.rect _ _ _ _) => some v
    | "java/lang/Object", .ext (.rect _ _ _ _) => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/geometry/Rect", "<init>", "(FFFF)V",
        b :: r :: t :: l :: .allocRef "androidx/compose/ui/geometry/Rect" ::
          .allocRef "androidx/compose/ui/geometry/Rect" :: rest =>
      match l.asF32?, t.asF32?, r.asF32?, b.asF32? with
      | some vl, some vt, some vr, some vb =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.rect vl vt vr vb) :: rest })
      | _, _, _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/geometry/Offset", "unbox-impl", "()J",
        .ext (.boxedOffset v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "androidx/compose/ui/geometry/Rect", "getLeft", "()F",
        .ext (.rect l _ _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 l :: rest })
    | "androidx/compose/ui/geometry/Rect", "getTop", "()F",
        .ext (.rect _ t _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 t :: rest })
    | "androidx/compose/ui/geometry/Rect", "getRight", "()F",
        .ext (.rect _ _ r _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 r :: rest })
    | "androidx/compose/ui/geometry/Rect", "getBottom", "()F",
        .ext (.rect _ _ _ b) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 b :: rest })
    | "kotlin/Triple", "getFirst", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.objects.toList[addr]? with
      | some (.instance "kotlin/Triple" fields) =>
        match (fields.find? (fun (f, _) => f == "first")).map Prod.snd with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | "kotlin/Triple", "getSecond", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.objects.toList[addr]? with
      | some (.instance "kotlin/Triple" fields) =>
        match (fields.find? (fun (f, _) => f == "second")).map Prod.snd with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | "kotlin/Triple", "getThird", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.objects.toList[addr]? with
      | some (.instance "kotlin/Triple" fields) =>
        match (fields.find? (fun (f, _) => f == "third")).map Prod.snd with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/jvm/functions/Function0", "invoke", "()Ljava/lang/Object;",
        .ext (.offsetFn0 v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset v) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/geometry/Offset", "constructor-impl", "(J)J", .i64 p :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
    | "androidx/compose/ui/util/MathHelpersKt", "lerp", "(FFF)F", f :: b :: a :: rest =>
      match a.asF32?, b.asF32?, f.asF32? with
      | some va, some vb, some vf =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (cgmFloatLerp va vb vf) :: rest })
      | _, _, _ => .inr none
    | "java/lang/Float", "isNaN", "(F)Z", a :: rest =>
      match a.asF32? with
      | some va =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if va.isNaN then 1 else 0) :: rest })
      | none => .inr none
    | "java/lang/Double", "doubleToRawLongBits", "(D)J", a :: rest =>
      match a.asF64? with
      | some va => .inl (some { st with pc := st.pc + 1, stack := .i64 va.toBits :: rest })
      | none => .inr none
    | "java/lang/Math", "min", "(FF)F", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (cgmJavaMathMinF32 va vb) :: rest })
      | _, _ => .inr none
    | "java/lang/Math", "max", "(FF)F", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (cgmJavaMathMaxF32 va vb) :: rest })
      | _, _ => .inr none
    | "java/lang/Math", "abs", "(F)F", a :: rest =>
      match a.asF32? with
      | some va =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (cgmJavaMathAbsF32 va) :: rest })
      | none => .inr none
    | "java/lang/Math", "round", "(D)J", a :: rest =>
      match a.asF64? with
      | some va =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (cgmJavaMathRound va) :: rest })
      | none => .inr none
    | "kotlin/math/MathKt", "roundToLong", "(D)J", a :: rest =>
      match a.asF64? with
      | some va =>
        if va.isNaN then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := .i64 (cgmJavaMathRound va) :: rest })
      | none => .inr none
    | _, _, _, _ => .inr none

private theorem cgmHooks_iteZero? (v : CgmVal) (t e : Option CgmVal) :
    cgmHooks.iteZero? v t e =
      match cgmHooks.isZero? v with | some true => t | some false => e | none => none := by
  dsimp [cgmHooks, Jvm.JvmHooks.iteZero?, Jvm.JvmHooks.isZero?]
  cases hv : Jvm.JvmVal.asI32? v with
  | none => rfl
  | some x => by_cases hx : (x == 0) = true <;> simp [Jvm.defaultIteVal, hx] <;> split <;> rfl

private theorem cgmHooks_iteNonZero? (v : CgmVal) (t e : Option CgmVal) :
    cgmHooks.iteNonZero? v t e =
      match cgmHooks.isZero? v with | some true => e | some false => t | none => none := by
  dsimp [cgmHooks, Jvm.JvmHooks.iteNonZero?, Jvm.JvmHooks.isZero?]
  cases hv : Jvm.JvmVal.asI32? v with
  | none => rfl
  | some x => by_cases hx : (x == 0) = true <;> simp [Jvm.defaultIteVal, hx] <;> split <;> rfl

private theorem cgm_isArrayElemCompat_obj (jh : Jvm.JvmHeap CgmExt) (v : CgmVal)
    (hv : cgmIsNonHeapRef v = true) :
    Jvm.isArrayElemCompat cgmHooks jh "java/lang/Object" v = true := by
  cases v <;> simp [cgmIsNonHeapRef, Jvm.isArrayElemCompat, Jvm.JvmVal.isRef] at hv ⊢

private theorem cgm_runFast_aastore_obj {f1 pc addr : Nat} {prog rest : List Jvm.JvmInstr}
    {idx : UInt32} {v : CgmVal} {srest : List CgmVal} {locs : Nat → CgmVal}
    {jh : Jvm.JvmHeap CgmExt} {elems : Array CgmVal}
    (hget : jh.get? addr = some (.objArray "java/lang/Object" elems))
    (hnonneg : idx.toBitVec.slt 0#32 = false)
    (hlt : idx.toNat < elems.size)
    (hv : cgmIsNonHeapRef v = true) :
    Jvm.runJvmResFast cgmHooks (f1 + 1) prog pc (.aastore :: rest)
        ⟨pc, v :: .i32 idx :: .heapRef addr :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cgmHooks f1 prog (pc + 1) rest
        ⟨pc + 1, srest, locs,
          jh.set addr (.objArray "java/lang/Object" (elems.set idx.toNat v hlt)), ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cgmHooks rfl (by simp)
    (Jvm.stepInstr_aastore cgmHooks (cgm_isArrayElemCompat_obj jh v hv) hget hnonneg hlt) rfl

/-! ### Bit-level & comparison helper lemmas -/

private theorem cgm_sext_u32_shl32 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64 =
      a.toUInt64 <<< 32 := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 :
      (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<<
          ((32 : UInt32) &&& 63).toUInt64).toBitVec =
        BitVec.signExtend 64 a.toBitVec <<< (32 : Nat) := rfl
  have h2 : (a.toUInt64 <<< 32).toBitVec = BitVec.setWidth 64 a.toBitVec <<< (32 : Nat) := rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp [BitVec.getElem_shiftLeft, hlt]
  · have hlt2 : i - 32 < 32 := by omega
    simp [BitVec.getElem_shiftLeft, BitVec.getElem_signExtend, BitVec.getElem_setWidth, hlt, hlt2]

private theorem cgm_sext_u32_and_low32 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) &&& 4294967295 = a.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 :
      (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) &&& 4294967295).toBitVec =
        BitVec.signExtend 64 a.toBitVec &&& BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
  have h2 : a.toUInt64.toBitVec = BitVec.setWidth 64 a.toBitVec := rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp only [BitVec.getElem_and, BitVec.getElem_signExtend, BitVec.getElem_setWidth,
      BitVec.getLsbD_eq_getElem hlt, BitVec.getElem_allOnes, hlt, ↓reduceDIte, Bool.and_true]
  · have hge : 32 ≤ i := Nat.le_of_not_lt hlt
    simp only [BitVec.getElem_and, BitVec.getElem_signExtend, BitVec.getElem_setWidth,
      BitVec.getLsbD_allOnes, hlt, ↓reduceDIte, decide_false, Bool.and_false]
    exact (BitVec.getLsbD_of_ge a.toBitVec i hge).symm

private theorem cgm_lshr32_toUInt32 (p : UInt64) :
    (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 =
      (p >>> 32).toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((p.toBitVec.sshiftRight 32).setWidth 32).getLsbD i =
    ((p.toBitVec >>> 32).setWidth 32).getLsbD i
  have hle : ¬(64 ≤ i) := by omega
  have hadd : 32 + i < 64 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight,
    hi, hle, hadd, decide_true, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]

private theorem cgm_and_low32_toUInt32 (p : UInt64) :
    (p &&& 4294967295).toUInt32 = p.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((p.toBitVec &&& 4294967295#64).setWidth 32).getLsbD i = (p.toBitVec.setWidth 32).getLsbD i
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  have hmask : (4294967295#64).getLsbD i = true := by
    rw [BitVec.getLsbD_ofNat, show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl,
      Nat.testBit_two_pow_sub_one]
    have hi64 : i < 64 := by omega
    simp [hi, hi64]
  simp only [hi, hmask, decide_true, Bool.true_and, Bool.and_true]

private theorem cgm_packOffset_eq (x y : Float32) :
    (UInt64.ofBitVec (BitVec.signExtend 64 x.toBits.toBitVec) <<<
        ((32 : UInt32) &&& 63).toUInt64) |||
      (UInt64.ofBitVec (BitVec.signExtend 64 y.toBits.toBitVec) &&& 4294967295) =
      cgmPackOffset x y := by
  rw [cgm_sext_u32_shl32, cgm_sext_u32_and_low32]; rfl

private theorem cgm_lcmp_eq_zero (a b : UInt64) :
    ((if (a == b) = true then (0 : UInt32)
      else if a.toBitVec.slt b.toBitVec = true then 4294967295 else 1) == 0) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · by_cases hlt : a.toBitVec.slt b.toBitVec <;> simp [h, hlt]

private theorem cgm_lcmp_sge_zero (a b : UInt64) :
    (0#32).sle (if (a == b) = true then (0 : UInt32)
      else if a.toBitVec.slt b.toBitVec = true then 4294967295 else 1).toBitVec =
      !(a.toBitVec.slt b.toBitVec) := by
  by_cases h : a = b
  · subst h; simp [BitVec.slt]
  · by_cases hlt : a.toBitVec.slt b.toBitVec <;> simp [h, hlt]

private theorem cgm_lcmp_sle_zero (a b : UInt64) :
    (if (a == b) = true then (0 : UInt32)
      else if a.toBitVec.slt b.toBitVec = true then 4294967295 else 1).toBitVec.sle 0#32 =
      !(b.toBitVec.slt a.toBitVec) := by
  by_cases h : a = b
  · subst h; simp [BitVec.slt]
  · have hne : a.toBitVec.toInt ≠ b.toBitVec.toInt := fun hint =>
      h (UInt64.eq_of_toBitVec_eq (BitVec.toInt_inj.mp hint))
    by_cases hlt : a.toBitVec.slt b.toBitVec
    · have hltI : a.toBitVec.toInt < b.toBitVec.toInt := by simpa [BitVec.slt] using hlt
      have hnot : b.toBitVec.slt a.toBitVec = false := by
        simp [BitVec.slt]; omega
      simp [h, hlt, hnot]
    · have hgeI : ¬(a.toBitVec.toInt < b.toBitVec.toInt) := by simpa [BitVec.slt] using hlt
      have hgt : b.toBitVec.slt a.toBitVec = true := by
        simp [BitVec.slt]; omega
      simp [h, hlt, hgt]

private theorem cgm_fcmpg_sge0 (a b : Float32) :
    (0#32).sle (if a < b then (4294967295 : UInt32) else if a == b then 0 else 1).toBitVec =
      !(a < b) := by
  by_cases hlt : a < b <;> by_cases heq : (a == b) = true <;> simp [hlt, heq]

private theorem cgm_fcmpl_sle0 (a b : Float32) :
    (if b < a then (1 : UInt32) else if a == b then 0 else 4294967295).toBitVec.sle 0#32 =
      !(b < a) := by
  by_cases hlt : b < a <;> by_cases heq : (a == b) = true <;> simp [hlt, heq]

private theorem cgm_dcmpg_sge0 (a b : Float) :
    (0#32).sle (if a < b then (4294967295 : UInt32) else if a == b then 0 else 1).toBitVec =
      !(a < b) := by
  by_cases hlt : a < b <;> by_cases heq : (a == b) = true <;> simp [hlt, heq]

private theorem cgm_dcmpl_sle0 (a b : Float) :
    (if b < a then (1 : UInt32) else if a == b then 0 else 4294967295).toBitVec.sle 0#32 =
      !(b < a) := by
  by_cases hlt : b < a <;> by_cases heq : (a == b) = true <;> simp [hlt, heq]

private theorem cgm_int32_sle_iff (a b : Int32) :
    b.toUInt32.toBitVec.sle a.toUInt32.toBitVec = !decide (a < b) := by
  rw [BitVec.sle]
  by_cases h : a < b
  · have hlt : a.toBitVec.toInt < b.toBitVec.toInt := Int32.lt_iff_toInt_lt.mp h
    have hnot : ¬(b.toBitVec.toInt ≤ a.toBitVec.toInt) := by omega
    simp only [h, decide_true, Bool.not_true]
    exact decide_eq_false hnot
  · have hge : ¬(a.toBitVec.toInt < b.toBitVec.toInt) := fun hlt => h (Int32.lt_iff_toInt_lt.mpr hlt)
    have hle : b.toBitVec.toInt ≤ a.toBitVec.toInt := by omega
    simp only [h, decide_false, Bool.not_false]
    exact decide_eq_true hle

private theorem cgm_int64_slt_iff (a b : Int64) :
    a.toUInt64.toBitVec.slt b.toUInt64.toBitVec = decide (a < b) := by
  rw [BitVec.slt]
  exact decide_eq_decide.mpr Int64.lt_iff_toInt_lt.symm

private theorem cgm_u32_mask_lt_iff_sle (bits : UInt32) :
    (2139095040#32).sle (bits &&& 2147483647).toBitVec =
      !decide ((bits &&& 2147483647) < 2139095040) := by
  have hlt231 : (bits &&& 2147483647).toNat < 2 ^ 31 := by
    change (bits.toNat &&& (2 ^ 31 - 1)) < 2 ^ 31
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt bits.toNat (by omega)
  have htoInt : (bits &&& 2147483647).toBitVec.toInt = ((bits &&& 2147483647).toNat : Int) := by
    rw [BitVec.toInt]
    have h2 : 2 * (bits &&& 2147483647).toBitVec.toNat < 2 ^ 32 := by
      change 2 * (bits &&& 2147483647).toNat < 2 ^ 32; omega
    simp only [h2, ↓reduceIte]; rfl
  have h2139 : (2139095040#32).toInt = (2139095040 : Int) := by decide
  rw [BitVec.sle, htoInt, h2139]
  have hiff : (bits &&& 2147483647) < 2139095040 ↔ (bits &&& 2147483647).toNat < 2139095040 :=
    UInt32.lt_iff_toNat_lt
  by_cases h : (bits &&& 2147483647) < 2139095040
  · have hlt := hiff.mp h
    simp only [h, decide_true, Bool.not_true]
    exact decide_eq_false (by omega)
  · have hge : ¬((bits &&& 2147483647).toNat < 2139095040) := fun hlt => h (hiff.mpr hlt)
    simp only [h, decide_false, Bool.not_false]
    exact decide_eq_true (by omega)

private theorem cgm_u64_mask_lt_iff_slt (bits : UInt64) :
    (bits &&& 9223372036854775807).toBitVec.slt (9218868437227405312 : UInt64).toBitVec =
      decide ((bits &&& 9223372036854775807) < 9218868437227405312) := by
  have hlt263 : (bits &&& 9223372036854775807).toNat < 2 ^ 63 := by
    change (bits.toNat &&& (2 ^ 63 - 1)) < 2 ^ 63
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt bits.toNat (by omega)
  have htoInt :
      (bits &&& 9223372036854775807).toBitVec.toInt =
        ((bits &&& 9223372036854775807).toNat : Int) := by
    rw [BitVec.toInt]
    have h2 : 2 * (bits &&& 9223372036854775807).toBitVec.toNat < 2 ^ 64 := by
      change 2 * (bits &&& 9223372036854775807).toNat < 2 ^ 64; omega
    simp only [h2, ↓reduceIte]; rfl
  have hconstInt : (9218868437227405312 : UInt64).toBitVec.toInt = (9218868437227405312 : Int) := by
    rw [BitVec.toInt]
    have h2 : 2 * (9218868437227405312 : UInt64).toBitVec.toNat < 2 ^ 64 := by
      change 2 * 9218868437227405312 < 2 ^ 64; omega
    simp only [h2, ↓reduceIte]; rfl
  rw [BitVec.slt, htoInt, hconstInt]
  have hiff :
      (bits &&& 9223372036854775807) < 9218868437227405312 ↔
        (bits &&& 9223372036854775807).toNat < 9218868437227405312 :=
    UInt64.lt_iff_toNat_lt
  by_cases h : (bits &&& 9223372036854775807) < 9218868437227405312
  · have hlt := hiff.mp h
    simp only [h, decide_true]
    exact decide_eq_true (by omega)
  · have hge : ¬((bits &&& 9223372036854775807).toNat < 9218868437227405312) :=
      fun hlt => h (hiff.mpr hlt)
    simp only [h, decide_false]
    exact decide_eq_false (by omega)

private theorem cgm_u32_expXor_lt_231 (x : UInt32) :
    ((x &&& 0x7F800000) ^^^ 0x7F800000).toNat < 2 ^ 31 := by
  have hb31 : (((x &&& 0x7F800000) ^^^ 0x7F800000).toNat).testBit 31 = false := by
    change (((x.toNat &&& 0x7F800000) ^^^ 0x7F800000)).testBit 31 = false
    rw [Nat.testBit_xor, Nat.testBit_and]
    have h0 : (0x7F800000 : Nat).testBit 31 = false := by decide
    simp [h0]
  have hlt32 : ((x &&& 0x7F800000) ^^^ 0x7F800000).toNat < 2 ^ 32 :=
    ((x &&& 0x7F800000) ^^^ 0x7F800000).toBitVec.isLt
  rw [Nat.testBit_eq_decide_div_mod_eq] at hb31
  have hne1 : (((x &&& 0x7F800000) ^^^ 0x7F800000).toNat / 2 ^ 31) % 2 ≠ 1 :=
    of_decide_eq_false hb31
  omega

private theorem cgm_or_shift32_eq_add (a b : Nat) (hb : b < 2 ^ 32) :
    (a * 2 ^ 32) ||| b = a * 2 ^ 32 + b := by
  have h : ∀ k a b, b < 2 ^ k → (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
    intro k
    induction k with
    | zero =>
      intro a b hb
      have hb0 : b = 0 := by omega
      subst hb0
      simp
    | succ k ih =>
      intro a b hb
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or]
      cases i with
      | zero =>
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        have heven : (a * 2 ^ (k + 1)) % 2 = 0 := by
          rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
        have hsum : (a * 2 ^ (k + 1) + b) % 2 = b % 2 := by
          rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
        simp [heven, hsum]
      | succ j =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have h1 : (a * 2 ^ (k + 1)) / 2 = a * 2 ^ k := by
          rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
        have h2 : (a * 2 ^ (k + 1) + b) / 2 = a * 2 ^ k + b / 2 := by
          rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
        have hb' : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hb; omega
        rw [h1, h2, ← Nat.testBit_or, ih a (b / 2) hb']
  exact h 32 a b hb

private theorem cgm_offsetIsFinite_bit_equiv (packed : UInt64) :
    (((((packed &&& (9187343241974906880 : UInt64)) ^^^ (9187343241974906880 : UInt64)) -
        (4294967297 : UInt64)) &&& (9223372039002259456 : UInt64)) == 0) =
      cgmOffsetIsFinite packed := by
  let hi : UInt32 := (packed >>> 32).toUInt32
  let lo : UInt32 := packed.toUInt32
  let vHi : UInt32 := (hi &&& 0x7F800000) ^^^ 0x7F800000
  let vLo : UInt32 := (lo &&& 0x7F800000) ^^^ 0x7F800000
  have hvEq :
      ((packed &&& (9187343241974906880 : UInt64)) ^^^ (9187343241974906880 : UInt64)).toNat =
        vHi.toNat * 2 ^ 32 + vLo.toNat := by
    have hbv :
        ((packed &&& (9187343241974906880 : UInt64)) ^^^ (9187343241974906880 : UInt64)) =
          (vHi.toUInt64 <<< 32) ||| vLo.toUInt64 := by
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi64
      have hm : (9187343241974906880#64).getLsbD i =
          if i < 32 then (0x7F800000#32).getLsbD i else (0x7F800000#32).getLsbD (i - 32) := by
        have hmaskEq : (9187343241974906880#64) =
            ((0x7F800000#32).setWidth 64 <<< 32) ||| (0x7F800000#32).setWidth 64 := rfl
        rw [hmaskEq, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
        have hsub64 : i - 32 < 64 := by omega
        by_cases h32 : i < 32
        · simp only [h32, hi64, decide_true, Bool.not_true, Bool.false_and, Bool.true_and,
            Bool.false_or, ↓reduceIte]
        · have hge : 32 ≤ i := by omega
          have hlow : (0x7F800000#32).getLsbD i = false := BitVec.getLsbD_of_ge _ _ hge
          simp only [h32, hi64, hsub64, hlow, decide_true, decide_false,
            Bool.not_false, Bool.true_and, Bool.and_false, Bool.or_false, ↓reduceIte]
      by_cases h32 : i < 32
      · have hlo : lo.toBitVec.getLsbD i = packed.toBitVec.getLsbD i := by
          change (packed.toBitVec.setWidth 32).getLsbD i = packed.toBitVec.getLsbD i
          rw [BitVec.getLsbD_setWidth]; simp only [h32, decide_true, Bool.true_and]
        change ((packed.toBitVec &&& 9187343241974906880#64) ^^^ 9187343241974906880#64).getLsbD i =
          ((vHi.toBitVec.setWidth 64 <<< 32) ||| vLo.toBitVec.setWidth 64).getLsbD i
        rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
        have hvLoBit : vLo.toBitVec.getLsbD i =
            ((lo.toBitVec.getLsbD i && (0x7F800000#32).getLsbD i) ^^ (0x7F800000#32).getLsbD i) := by
          change ((lo.toBitVec &&& 0x7F800000#32) ^^^ 0x7F800000#32).getLsbD i = _
          rw [BitVec.getLsbD_xor, BitVec.getLsbD_and]
        simp only [hm, h32, hi64, hvLoBit, hlo, decide_true,
          Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or, ↓reduceIte]
      · have hsub : i - 32 < 32 := by omega
        have hsub64 : i - 32 < 64 := by omega
        have hge : 32 ≤ i := by omega
        have hhi : hi.toBitVec.getLsbD (i - 32) = packed.toBitVec.getLsbD i := by
          change ((packed.toBitVec >>> 32).setWidth 32).getLsbD (i - 32) = packed.toBitVec.getLsbD i
          rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
          have hadd : 32 + (i - 32) = i := by omega
          simp only [hsub, hadd, decide_true, Bool.true_and]
        have hvLoZero : vLo.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ _ hge
        have hvHiBit : vHi.toBitVec.getLsbD (i - 32) =
            ((hi.toBitVec.getLsbD (i - 32) && (0x7F800000#32).getLsbD (i - 32)) ^^
              (0x7F800000#32).getLsbD (i - 32)) := by
          change ((hi.toBitVec &&& 0x7F800000#32) ^^^ 0x7F800000#32).getLsbD (i - 32) = _
          rw [BitVec.getLsbD_xor, BitVec.getLsbD_and]
        change ((packed.toBitVec &&& 9187343241974906880#64) ^^^ 9187343241974906880#64).getLsbD i =
          ((vHi.toBitVec.setWidth 64 <<< 32) ||| vLo.toBitVec.setWidth 64).getLsbD i
        rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
        simp only [hm, h32, hsub64, hi64, hvHiBit, hhi, hvLoZero, decide_true, decide_false,
          Bool.not_false, Bool.true_and, Bool.and_false, Bool.or_false, ↓reduceIte]
    rw [hbv]
    have hvHi32 : vHi.toNat < 2 ^ 32 := vHi.toBitVec.isLt
    have hvLo32 : vLo.toNat < 2 ^ 32 := vLo.toBitVec.isLt
    have hshl : (vHi.toUInt64 <<< 32).toNat = vHi.toNat * 2 ^ 32 := by
      change (vHi.toNat <<< (32 % 64)) % 2 ^ 64 = vHi.toNat * 2 ^ 32
      have h32m : 32 % 64 = 32 := rfl
      rw [h32m, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    change (vHi.toUInt64 <<< 32).toNat ||| vLo.toNat = vHi.toNat * 2 ^ 32 + vLo.toNat
    rw [hshl]
    exact cgm_or_shift32_eq_add vHi.toNat vLo.toNat hvLo32
  have hvHiBound : vHi.toNat < 2 ^ 31 := cgm_u32_expXor_lt_231 hi
  have hvLoBound : vLo.toNat < 2 ^ 31 := cgm_u32_expXor_lt_231 lo
  have hvHiZero : (vHi.toNat == 0) = ((hi &&& 0x7F800000) == 0x7F800000) := by
    have hiff : vHi = 0 ↔ (hi &&& 0x7F800000) = 0x7F800000 := by
      constructor
      · intro h
        have h2 : ((hi &&& 0x7F800000) ^^^ 0x7F800000) ^^^ 0x7F800000 = 0 ^^^ 0x7F800000 :=
          congrArg (· ^^^ 0x7F800000) h
        have hcancel : ∀ a b : UInt32, (a ^^^ b) ^^^ b = a := fun a b => by
          apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [BitVec.getLsbD_xor]
        rw [hcancel] at h2; simpa using h2
      · intro h; simp [vHi, h]
    by_cases h : (hi &&& 0x7F800000) = 0x7F800000
    · have hv0 : vHi = 0 := hiff.mpr h
      simp [hv0, h]
    · have hvne : vHi ≠ 0 := fun hz => h (hiff.mp hz)
      have hvneNat : vHi.toNat ≠ 0 := fun hz =>
        hvne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
      simp [beq_false_of_ne hvneNat, beq_false_of_ne h]
  have hvLoZero : (vLo.toNat == 0) = ((lo &&& 0x7F800000) == 0x7F800000) := by
    have hiff : vLo = 0 ↔ (lo &&& 0x7F800000) = 0x7F800000 := by
      constructor
      · intro h
        have h2 : ((lo &&& 0x7F800000) ^^^ 0x7F800000) ^^^ 0x7F800000 = 0 ^^^ 0x7F800000 :=
          congrArg (· ^^^ 0x7F800000) h
        have hcancel : ∀ a b : UInt32, (a ^^^ b) ^^^ b = a := fun a b => by
          apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [BitVec.getLsbD_xor]
        rw [hcancel] at h2; simpa using h2
      · intro h; simp [vLo, h]
    by_cases h : (lo &&& 0x7F800000) = 0x7F800000
    · have hv0 : vLo = 0 := hiff.mpr h
      simp [hv0, h]
    · have hvne : vLo ≠ 0 := fun hz => h (hiff.mp hz)
      have hvneNat : vLo.toNat ≠ 0 := fun hz =>
        hvne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
      simp [beq_false_of_ne hvneNat, beq_false_of_ne h]
  let d : UInt64 :=
    ((packed &&& (9187343241974906880 : UInt64)) ^^^ (9187343241974906880 : UInt64)) -
      (4294967297 : UInt64)
  have hmaskZero : (d &&& (9223372039002259456 : UInt64) == 0) =
      (!(d.toNat.testBit 31) && !(d.toNat.testBit 63)) := by
    have hmBits : ∀ k, (9223372039002259456 : UInt64).toBitVec.getLsbD k =
        (decide (k = 63) || decide (k = 31)) := by
      intro k
      have hmEq : (9223372039002259456 : UInt64).toBitVec = ((1#64 <<< 63) ||| (1#64 <<< 31)) := rfl
      rw [hmEq, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
      by_cases h63 : k = 63
      · subst h63; decide
      · by_cases h31 : k = 31
        · subst h31; decide
        · have h1 : ∀ n : Nat, n ≠ 0 → (1#64).getLsbD n = false := fun n hn => by
            rw [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
            have hpow : 1 < 2 ^ n := Nat.one_lt_two_pow hn
            have hdiv : 1 / 2 ^ n = 0 := Nat.div_eq_of_lt hpow
            rw [hdiv]; simp
          by_cases hk64 : k < 64
          · by_cases hk31 : k < 31
            · simp [h63, h31, hk64, hk31, show ¬(63 ≤ k) by omega]
            · by_cases hk63 : k < 63
              · have hne0 : k - 31 ≠ 0 := by omega
                simp [h63, h31, hk64, show ¬(63 ≤ k) by omega, show ¬(k < 31) by omega, h1 _ hne0]
              · omega
          · simp [h63, h31, hk64]
    have hiff : d &&& (9223372039002259456 : UInt64) = 0 ↔
        d.toNat.testBit 31 = false ∧ d.toNat.testBit 63 = false := by
      constructor
      · intro h
        have hbv := congrArg UInt64.toBitVec h
        have h31 := congrArg (fun x : BitVec 64 => x.getLsbD 31) hbv
        have h63 := congrArg (fun x : BitVec 64 => x.getLsbD 63) hbv
        rw [UInt64.toBitVec_and, BitVec.getLsbD_and, hmBits, UInt64.toBitVec_zero,
          BitVec.getLsbD_zero] at h31 h63
        simp only [decide_true, Bool.or_true, Bool.true_or, Bool.and_true] at h31 h63
        exact ⟨h31, h63⟩
      · rintro ⟨h31, h63⟩
        apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        rw [UInt64.toBitVec_and, BitVec.getLsbD_and, hmBits, UInt64.toBitVec_zero,
          BitVec.getLsbD_zero]
        by_cases hk31 : k = 31
        · subst hk31; change (d.toNat.testBit 31 && _) = false; simp [h31]
        · by_cases hk63 : k = 63
          · subst hk63; change (d.toNat.testBit 63 && _) = false; simp [h63]
          · simp [hk31, hk63]
    by_cases h : d &&& (9223372039002259456 : UInt64) = 0
    · obtain ⟨h31, h63⟩ := hiff.mp h; simp [h, h31, h63]
    · cases h31 : d.toNat.testBit 31 <;> cases h63 : d.toNat.testBit 63 <;> simp [h]
      exact absurd (hiff.mpr ⟨h31, h63⟩) h
  change (d &&& (9223372039002259456 : UInt64) == 0) = cgmOffsetIsFinite packed
  rw [hmaskZero]
  unfold cgmOffsetIsFinite
  change (!(d.toNat.testBit 31) && !(d.toNat.testBit 63)) =
    (!(hi &&& 0x7F800000 == 0x7F800000) && !(lo &&& 0x7F800000 == 0x7F800000))
  rw [← hvHiZero, ← hvLoZero]
  have hdNat : d.toNat =
      (2 ^ 64 - 4294967297 + (vHi.toNat * 2 ^ 32 + vLo.toNat)) % 2 ^ 64 := by
    have hsub : ∀ x y : UInt64, (x - y).toNat = (2 ^ 64 - y.toNat + x.toNat) % 2 ^ 64 :=
      fun x y => BitVec.toNat_sub x.toBitVec y.toBitVec
    rw [hsub _ _, hvEq]; rfl
  by_cases hhi0 : vHi.toNat = 0
  · by_cases hlo0 : vLo.toNat = 0
    · have hd : d.toNat = 2 ^ 64 - 4294967297 := by rw [hdNat, hhi0, hlo0]
      have hb63 : d.toNat.testBit 63 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hd]; exact decide_eq_true (by omega)
      simp [hhi0, hb63]
    · have hd : d.toNat = (2 ^ 32 - 1) * 2 ^ 32 + (vLo.toNat - 1) := by
        rw [hdNat, hhi0]; omega
      have hb63 : d.toNat.testBit 63 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hd]; exact decide_eq_true (by omega)
      simp [hhi0, hb63]
  · by_cases hlo0 : vLo.toNat = 0
    · have hb31 : d.toNat.testBit 31 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hdNat, hlo0]
        by_cases h1 : vHi.toNat = 1
        · rw [h1]; exact decide_eq_true (by omega)
        · exact decide_eq_true (by omega)
      simp [hlo0, hb31]
    · have hd : d.toNat = (vHi.toNat - 1) * 2 ^ 32 + (vLo.toNat - 1) := by
        rw [hdNat]; omega
      have hb31 : d.toNat.testBit 31 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hd]; exact decide_eq_false (by omega)
      have hb63 : d.toNat.testBit 63 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hd]; exact decide_eq_false (by omega)
      simp [hhi0, hlo0, hb31, hb63]

/-! ## 1. `OffsetKt` (9 methods) -/

theorem offsetKt_Offset_equiv (x y : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 35 OffsetKt_Offset_prog
        (initCgmState [(0, .f32 x), (1, .f32 y)]) =
        some (.i64 (cgmPackOffset x y), endSt) := by
  rw [← cgm_packOffset_eq]
  jvm_prove

theorem offsetKt_lerp_equiv (start stop : UInt64) (fraction : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 90 OffsetKt_lerp_prog
        (initCgmState [(0, .i64 start), (2, .i64 stop), (4, .f32 fraction)]) =
        some (.i64 (cgmPackOffset
          (cgmFloatLerp (cgmUnpackOffsetX start) (cgmUnpackOffsetX stop) fraction)
          (cgmFloatLerp (cgmUnpackOffsetY start) (cgmUnpackOffsetY stop) fraction)), endSt) := by
  have hres :
      (UInt64.ofBitVec
          (BitVec.signExtend 64
            (cgmFloatLerp
              (Float32.ofBits (UInt64.ofBitVec (start.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32)
              (Float32.ofBits (UInt64.ofBitVec (stop.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32)
              fraction).toBits.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
        (UInt64.ofBitVec
          (BitVec.signExtend 64
            (cgmFloatLerp
              (Float32.ofBits (start &&& 4294967295).toUInt32)
              (Float32.ofBits (stop &&& 4294967295).toUInt32)
              fraction).toBits.toBitVec) &&& 4294967295) =
      cgmPackOffset
        (cgmFloatLerp (cgmUnpackOffsetX start) (cgmUnpackOffsetX stop) fraction)
        (cgmFloatLerp (cgmUnpackOffsetY start) (cgmUnpackOffsetY stop) fraction) := by
    rw [cgm_lshr32_toUInt32, cgm_lshr32_toUInt32, cgm_and_low32_toUInt32, cgm_and_low32_toUInt32,
      cgm_packOffset_eq]
    rfl
  rw [← hres]
  jvm_prove

theorem offsetKt_isFinite_equiv (packed : UInt64) :
    Jvm.runJvm cgmHooks 30 OffsetKt_isFinite_prog
      (initCgmState [(0, .i64 packed)]) =
      some (.i32 (if cgmOffsetIsFinite packed then 1 else 0)) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    30 OffsetKt_isFinite_prog _ _ rfl ?_
  let d : UInt64 :=
    (((packed &&& 9187343241974906880) ^^^ 9187343241974906880) - 4294967297) &&&
      9223372039002259456
  have hfast :
      Jvm.runJvmValFast cgmHooks 30 OffsetKt_isFinite_prog 0 OffsetKt_isFinite_prog
        (initCgmState [(0, .i64 packed)]) =
      if ((if (d == 0) = true then (0 : UInt32)
           else if d.toBitVec.slt (0 : UInt64).toBitVec = true then 4294967295 else 1) == 0) = true
      then some (.i32 1) else some (.i32 0) := by
    jvm_rfl
  rw [hfast, cgm_lcmp_eq_zero, cgm_offsetIsFinite_bit_equiv]
  cases cgmOffsetIsFinite packed <;> rfl

theorem offsetKt_isFinite_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 5 OffsetKt_isFinite_k_4lQ0M_annotations_prog
        (initCgmState []) = some (.unit, endSt) := by
  jvm_prove

theorem offsetKt_isSpecified_equiv (packed : UInt64) :
    Jvm.runJvm cgmHooks 20 OffsetKt_isSpecified_prog
      (initCgmState [(0, .i64 packed)]) =
      some (.i32 (if cgmOffsetIsSpecified packed then 1 else 0)) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    20 OffsetKt_isSpecified_prog _ _ rfl ?_
  let m : UInt64 := packed &&& 9223372034707292159
  have hfast :
      Jvm.runJvmValFast cgmHooks 20 OffsetKt_isSpecified_prog 0 OffsetKt_isSpecified_prog
        (initCgmState [(0, .i64 packed)]) =
      if ((if (m == 9205357640488583168) = true then (0 : UInt32)
           else if m.toBitVec.slt (9205357640488583168 : UInt64).toBitVec = true then 4294967295 else 1) == 0) = true
      then some (.i32 0) else some (.i32 1) := by
    jvm_rfl
  rw [hfast, cgm_lcmp_eq_zero]
  unfold cgmOffsetIsSpecified
  by_cases h : (packed &&& 9223372034707292159) = 9205357640488583168 <;> simp [m, h]

theorem offsetKt_isSpecified_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 5 OffsetKt_isSpecified_k_4lQ0M_annotations_prog
        (initCgmState []) = some (.unit, endSt) := by
  jvm_prove

theorem offsetKt_isUnspecified_equiv (packed : UInt64) :
    Jvm.runJvm cgmHooks 20 OffsetKt_isUnspecified_prog
      (initCgmState [(0, .i64 packed)]) =
      some (.i32 (if cgmOffsetIsUnspecified packed then 1 else 0)) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    20 OffsetKt_isUnspecified_prog _ _ rfl ?_
  let m : UInt64 := packed &&& 9223372034707292159
  have hfast :
      Jvm.runJvmValFast cgmHooks 20 OffsetKt_isUnspecified_prog 0 OffsetKt_isUnspecified_prog
        (initCgmState [(0, .i64 packed)]) =
      if ((if (m == 9205357640488583168) = true then (0 : UInt32)
           else if m.toBitVec.slt (9205357640488583168 : UInt64).toBitVec = true then 4294967295 else 1) == 0) = true
      then some (.i32 1) else some (.i32 0) := by
    jvm_rfl
  rw [hfast, cgm_lcmp_eq_zero]
  unfold cgmOffsetIsUnspecified
  cases (m == 9205357640488583168) <;> rfl

theorem offsetKt_isUnspecified_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 5 OffsetKt_isUnspecified_k_4lQ0M_annotations_prog
        (initCgmState []) = some (.unit, endSt) := by
  jvm_prove

theorem offsetKt_takeOrElse_equiv (packed fallback : UInt64) :
    Jvm.runJvm cgmHooks 35 OffsetKt_takeOrElse_prog
      (initCgmState [(0, .i64 packed), (2, .ext (.offsetFn0 fallback))]) =
      some (.i64 (if cgmOffsetIsSpecified packed then packed else fallback)) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    35 OffsetKt_takeOrElse_prog _ _ rfl ?_
  let m : UInt64 := packed &&& 9223372034707292159
  have hfast :
      Jvm.runJvmValFast cgmHooks 35 OffsetKt_takeOrElse_prog 0 OffsetKt_takeOrElse_prog
        (initCgmState [(0, .i64 packed), (2, .ext (.offsetFn0 fallback))]) =
      if ((if (m == 9205357640488583168) = true then (0 : UInt32)
           else if m.toBitVec.slt (9205357640488583168 : UInt64).toBitVec = true then 4294967295 else 1) == 0) = true
      then some (.i64 fallback) else some (.i64 packed) := by
    jvm_rfl
  rw [hfast, cgm_lcmp_eq_zero]
  unfold cgmOffsetIsSpecified
  by_cases h : (packed &&& 9223372034707292159) = 9205357640488583168 <;> simp [m, h]

/-! ## 2. `RectKt` (4 methods) -/

theorem rectKt_Rect_offsetSize_equiv (offset size : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 140 RectKt_Rect_prog
        (initCgmState [(0, .i64 offset), (2, .i64 size)]) =
        some (.ext (.rect
          (cgmUnpackOffsetX offset)
          (cgmUnpackOffsetY offset)
          (cgmUnpackOffsetX offset + cgmUnpackOffsetX size)
          (cgmUnpackOffsetY offset + cgmUnpackOffsetY size)), endSt) := by
  have hres :
      CgmExt.rect
        (Float32.ofBits (UInt64.ofBitVec (offset.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32)
        (Float32.ofBits (offset &&& 4294967295).toUInt32)
        (Float32.ofBits (UInt64.ofBitVec (offset.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 +
          Float32.ofBits (UInt64.ofBitVec (size.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32)
        (Float32.ofBits (offset &&& 4294967295).toUInt32 +
          Float32.ofBits (size &&& 4294967295).toUInt32) =
      CgmExt.rect
        (cgmUnpackOffsetX offset)
        (cgmUnpackOffsetY offset)
        (cgmUnpackOffsetX offset + cgmUnpackOffsetX size)
        (cgmUnpackOffsetY offset + cgmUnpackOffsetY size) := by
    rw [cgm_lshr32_toUInt32, cgm_lshr32_toUInt32, cgm_and_low32_toUInt32, cgm_and_low32_toUInt32]
    rfl
  rw [← hres]
  jvm_prove

theorem rectKt_Rect_topLeftBottomRight_equiv (topLeft bottomRight : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 100 RectKt_Rect_1_prog
        (initCgmState [(0, .i64 topLeft), (2, .i64 bottomRight)]) =
        some (.ext (.rect
          (cgmUnpackOffsetX topLeft)
          (cgmUnpackOffsetY topLeft)
          (cgmUnpackOffsetX bottomRight)
          (cgmUnpackOffsetY bottomRight)), endSt) := by
  have hres :
      CgmExt.rect
        (Float32.ofBits (UInt64.ofBitVec (topLeft.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32)
        (Float32.ofBits (topLeft &&& 4294967295).toUInt32)
        (Float32.ofBits (UInt64.ofBitVec (bottomRight.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32)
        (Float32.ofBits (bottomRight &&& 4294967295).toUInt32) =
      CgmExt.rect
        (cgmUnpackOffsetX topLeft)
        (cgmUnpackOffsetY topLeft)
        (cgmUnpackOffsetX bottomRight)
        (cgmUnpackOffsetY bottomRight) := by
    rw [cgm_lshr32_toUInt32, cgm_lshr32_toUInt32, cgm_and_low32_toUInt32, cgm_and_low32_toUInt32]
    rfl
  rw [← hres]
  jvm_prove

theorem rectKt_Rect_centerRadius_equiv (center : UInt64) (radius : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 110 RectKt_Rect_2_prog
        (initCgmState [(0, .i64 center), (2, .f32 radius)]) =
        some (.ext (.rect
          (cgmUnpackOffsetX center - radius)
          (cgmUnpackOffsetY center - radius)
          (cgmUnpackOffsetX center + radius)
          (cgmUnpackOffsetY center + radius)), endSt) := by
  have hres :
      CgmExt.rect
        (Float32.ofBits (UInt64.ofBitVec (center.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 - radius)
        (Float32.ofBits (center &&& 4294967295).toUInt32 - radius)
        (Float32.ofBits (UInt64.ofBitVec (center.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 + radius)
        (Float32.ofBits (center &&& 4294967295).toUInt32 + radius) =
      CgmExt.rect
        (cgmUnpackOffsetX center - radius)
        (cgmUnpackOffsetY center - radius)
        (cgmUnpackOffsetX center + radius)
        (cgmUnpackOffsetY center + radius) := by
    rw [cgm_lshr32_toUInt32, cgm_and_low32_toUInt32]
    rfl
  rw [← hres]
  jvm_prove

theorem rectKt_lerp_equiv (l1 t1 r1 b1 l2 t2 r2 b2 fraction : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 40 RectKt_lerp_prog
        (initCgmState
          [(0, .ext (.rect l1 t1 r1 b1)), (1, .ext (.rect l2 t2 r2 b2)), (2, .f32 fraction)]) =
        some (.ext (.rect
          (cgmFloatLerp l1 l2 fraction)
          (cgmFloatLerp t1 t2 fraction)
          (cgmFloatLerp r1 r2 fraction)
          (cgmFloatLerp b1 b2 fraction)), endSt) := by
  jvm_prove

/-! ## 3. `MathHelpersKt` (23 methods) -/

theorem mathHelpersKt_lerp_float_equiv (start stop fraction : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 20 MathHelpersKt_lerp_prog
        (initCgmState [(0, .f32 start), (1, .f32 stop), (2, .f32 fraction)]) =
        some (.f32 (cgmFloatLerp start stop fraction), endSt) := by
  jvm_prove

theorem mathHelpersKt_lerp_int_equiv (start stop : Int32) (fraction : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 25 MathHelpersKt_lerp_1_prog
        (initCgmState [(0, .i32 start.toUInt32), (1, .i32 stop.toUInt32), (2, .f32 fraction)]) =
        some (.i32 (start.toUInt32 +
          (cgmJavaMathRound (Jvm.i32ToFloat (stop.toUInt32 - start.toUInt32) * fraction.toFloat)).toUInt32),
          endSt) := by
  jvm_prove

theorem mathHelpersKt_lerp_long_equiv (start stop : Int64) (fraction : Float32)
    (hNotNaN : (Jvm.i64ToFloat (stop.toUInt64 - start.toUInt64) * fraction.toFloat).isNaN = false) :
    Jvm.runJvm cgmHooks 20 MathHelpersKt_lerp_2_prog
      (initCgmState [(0, .i64 start.toUInt64), (2, .i64 stop.toUInt64), (4, .f32 fraction)]) =
      some (.i64 (start.toUInt64 +
        cgmJavaMathRound (Jvm.i64ToFloat (stop.toUInt64 - start.toUInt64) * fraction.toFloat))) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    20 MathHelpersKt_lerp_2_prog _ _ rfl ?_
  let prod : Float := Jvm.i64ToFloat (stop.toUInt64 - start.toUInt64) * fraction.toFloat
  let locs : Nat → CgmVal :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0)
      0 (.i64 start.toUInt64)) 2 (.i64 stop.toUInt64)) 4 (.f32 fraction)
  have h0_8 : ∀ f,
      Jvm.runJvmValFast cgmHooks (f + 8) MathHelpersKt_lerp_2_prog 0 MathHelpersKt_lerp_2_prog
        (initCgmState [(0, .i64 start.toUInt64), (2, .i64 stop.toUInt64), (4, .f32 fraction)]) =
      Jvm.runJvmValFast cgmHooks f MathHelpersKt_lerp_2_prog 8 (MathHelpersKt_lerp_2_prog.drop 8)
        ⟨8, [.f64 prod, .i64 start.toUInt64], locs, {}, ()⟩ := by
    intro f; jvm_rfl
  rw [h0_8 12]
  change Jvm.runJvmValFast cgmHooks 12 MathHelpersKt_lerp_2_prog 8
    [.invokestatic "kotlin/math/MathKt" "roundToLong" "(D)J", .ladd, .lreturn] _ = _
  have hstep8 :
      Jvm.stepInvokeStaticGeneric cgmHooks
        ⟨8, [.f64 prod, .i64 start.toUInt64], locs, {}, ()⟩
        "kotlin/math/MathKt" "roundToLong" "(D)J" =
      .inl (some ⟨9, [.i64 (cgmJavaMathRound prod), .i64 start.toUInt64], locs, {}, ()⟩) := by
    have hfall :
        Jvm.stepInvokeStaticGeneric cgmHooks
          ⟨8, [.f64 prod, .i64 start.toUInt64], locs, {}, ()⟩
          "kotlin/math/MathKt" "roundToLong" "(D)J" =
        if prod.isNaN = true then .inr none
        else .inl (some ⟨9, [.i64 (cgmJavaMathRound prod), .i64 start.toUInt64], locs, {}, ()⟩) := by
      jvm_rfl
    rw [hfall, hNotNaN]; rfl
  rw [Jvm.runJvmValFast_invokestatic_step cgmHooks hstep8]
  jvm_rfl

theorem mathHelpersKt_fastMinOf_equiv (a b c d : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 20 MathHelpersKt_fastMinOf_prog
        (initCgmState [(0, .f32 a), (1, .f32 b), (2, .f32 c), (3, .f32 d)]) =
        some (.f32 (cgmJavaMathMinF32 a (cgmJavaMathMinF32 b (cgmJavaMathMinF32 c d))), endSt) := by
  jvm_prove

theorem mathHelpersKt_fastMaxOf_equiv (a b c d : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 20 MathHelpersKt_fastMaxOf_prog
        (initCgmState [(0, .f32 a), (1, .f32 b), (2, .f32 c), (3, .f32 d)]) =
        some (.f32 (cgmJavaMathMaxF32 a (cgmJavaMathMaxF32 b (cgmJavaMathMaxF32 c d))), endSt) := by
  jvm_prove

theorem mathHelpersKt_fastCoerceIn_float_equiv (v lo hi : Float32) :
    Jvm.runJvm cgmHooks 40 MathHelpersKt_fastCoerceIn_prog
      (initCgmState [(0, .f32 v), (1, .f32 lo), (2, .f32 hi)]) =
      some (.f32 (let mid := if v < lo then lo else v; if hi < mid then hi else mid)) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    40 MathHelpersKt_fastCoerceIn_prog _ _ rfl ?_
  have hfast :
      Jvm.runJvmValFast cgmHooks 40 MathHelpersKt_fastCoerceIn_prog 0 MathHelpersKt_fastCoerceIn_prog
        (initCgmState [(0, .f32 v), (1, .f32 lo), (2, .f32 hi)]) =
      if (0#32).sle (if v < lo then (4294967295 : UInt32) else if v == lo then 0 else 1).toBitVec = true then
        if (if hi < v then (1 : UInt32) else if v == hi then 0 else 4294967295).toBitVec.sle 0#32 = true
        then some (.f32 v) else some (.f32 hi)
      else
        if (if hi < lo then (1 : UInt32) else if lo == hi then 0 else 4294967295).toBitVec.sle 0#32 = true
        then some (.f32 lo) else some (.f32 hi) := by
    jvm_rfl
  rw [hfast, cgm_fcmpg_sge0, cgm_fcmpl_sle0, cgm_fcmpl_sle0]
  by_cases h1 : v < lo
  · by_cases h2 : hi < lo <;> simp [h1, h2]
  · by_cases h2 : hi < v <;> simp [h1, h2]

theorem mathHelpersKt_fastCoerceAtLeast_float_equiv (v lo : Float32) :
    Jvm.runJvm cgmHooks 20 MathHelpersKt_fastCoerceAtLeast_prog
      (initCgmState [(0, .f32 v), (1, .f32 lo)]) =
      some (.f32 (if v < lo then lo else v)) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    20 MathHelpersKt_fastCoerceAtLeast_prog _ _ rfl ?_
  have hfast :
      Jvm.runJvmValFast cgmHooks 20 MathHelpersKt_fastCoerceAtLeast_prog 0 MathHelpersKt_fastCoerceAtLeast_prog
        (initCgmState [(0, .f32 v), (1, .f32 lo)]) =
      if (0#32).sle (if v < lo then (4294967295 : UInt32) else if v == lo then 0 else 1).toBitVec = true
      then some (.f32 v) else some (.f32 lo) := by
    jvm_rfl
  rw [hfast, cgm_fcmpg_sge0]
  by_cases h : v < lo <;> simp [h]

theorem mathHelpersKt_fastCoerceAtMost_float_equiv (v hi : Float32) :
    Jvm.runJvm cgmHooks 20 MathHelpersKt_fastCoerceAtMost_prog
      (initCgmState [(0, .f32 v), (1, .f32 hi)]) =
      some (.f32 (if hi < v then hi else v)) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    20 MathHelpersKt_fastCoerceAtMost_prog _ _ rfl ?_
  have hfast :
      Jvm.runJvmValFast cgmHooks 20 MathHelpersKt_fastCoerceAtMost_prog 0 MathHelpersKt_fastCoerceAtMost_prog
        (initCgmState [(0, .f32 v), (1, .f32 hi)]) =
      if (if hi < v then (1 : UInt32) else if v == hi then 0 else 4294967295).toBitVec.sle 0#32 = true
      then some (.f32 v) else some (.f32 hi) := by
    jvm_rfl
  rw [hfast, cgm_fcmpl_sle0]
  by_cases h : hi < v <;> simp [h]

theorem mathHelpersKt_fastCoerceIn_double_equiv (v lo hi : Float) :
    Jvm.runJvm cgmHooks 40 MathHelpersKt_fastCoerceIn_1_prog
      (initCgmState [(0, .f64 v), (2, .f64 lo), (4, .f64 hi)]) =
      some (.f64 (let mid := if v < lo then lo else v; if hi < mid then hi else mid)) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    40 MathHelpersKt_fastCoerceIn_1_prog _ _ rfl ?_
  have hfast :
      Jvm.runJvmValFast cgmHooks 40 MathHelpersKt_fastCoerceIn_1_prog 0 MathHelpersKt_fastCoerceIn_1_prog
        (initCgmState [(0, .f64 v), (2, .f64 lo), (4, .f64 hi)]) =
      if (0#32).sle (if v < lo then (4294967295 : UInt32) else if v == lo then 0 else 1).toBitVec = true then
        if (if hi < v then (1 : UInt32) else if v == hi then 0 else 4294967295).toBitVec.sle 0#32 = true
        then some (.f64 v) else some (.f64 hi)
      else
        if (if hi < lo then (1 : UInt32) else if lo == hi then 0 else 4294967295).toBitVec.sle 0#32 = true
        then some (.f64 lo) else some (.f64 hi) := by
    jvm_rfl
  rw [hfast, cgm_dcmpg_sge0, cgm_dcmpl_sle0, cgm_dcmpl_sle0]
  by_cases h1 : v < lo
  · by_cases h2 : hi < lo <;> simp [h1, h2]
  · by_cases h2 : hi < v <;> simp [h1, h2]

theorem mathHelpersKt_fastCoerceAtLeast_double_equiv (v lo : Float) :
    Jvm.runJvm cgmHooks 20 MathHelpersKt_fastCoerceAtLeast_1_prog
      (initCgmState [(0, .f64 v), (2, .f64 lo)]) =
      some (.f64 (if v < lo then lo else v)) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    20 MathHelpersKt_fastCoerceAtLeast_1_prog _ _ rfl ?_
  have hfast :
      Jvm.runJvmValFast cgmHooks 20 MathHelpersKt_fastCoerceAtLeast_1_prog 0 MathHelpersKt_fastCoerceAtLeast_1_prog
        (initCgmState [(0, .f64 v), (2, .f64 lo)]) =
      if (0#32).sle (if v < lo then (4294967295 : UInt32) else if v == lo then 0 else 1).toBitVec = true
      then some (.f64 v) else some (.f64 lo) := by
    jvm_rfl
  rw [hfast, cgm_dcmpg_sge0]
  by_cases h : v < lo <;> simp [h]

theorem mathHelpersKt_fastCoerceAtMost_double_equiv (v hi : Float) :
    Jvm.runJvm cgmHooks 20 MathHelpersKt_fastCoerceAtMost_1_prog
      (initCgmState [(0, .f64 v), (2, .f64 hi)]) =
      some (.f64 (if hi < v then hi else v)) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    20 MathHelpersKt_fastCoerceAtMost_1_prog _ _ rfl ?_
  have hfast :
      Jvm.runJvmValFast cgmHooks 20 MathHelpersKt_fastCoerceAtMost_1_prog 0 MathHelpersKt_fastCoerceAtMost_1_prog
        (initCgmState [(0, .f64 v), (2, .f64 hi)]) =
      if (if hi < v then (1 : UInt32) else if v == hi then 0 else 4294967295).toBitVec.sle 0#32 = true
      then some (.f64 v) else some (.f64 hi) := by
    jvm_rfl
  rw [hfast, cgm_dcmpl_sle0]
  by_cases h : hi < v <;> simp [h]

theorem mathHelpersKt_fastCoerceIn_int_equiv (v lo hi : Int32) :
    Jvm.runJvm cgmHooks 40 MathHelpersKt_fastCoerceIn_2_prog
      (initCgmState [(0, .i32 v.toUInt32), (1, .i32 lo.toUInt32), (2, .i32 hi.toUInt32)]) =
      some (.i32 (let mid := if v < lo then lo else v; if hi < mid then hi else mid).toUInt32) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    40 MathHelpersKt_fastCoerceIn_2_prog _ _ rfl ?_
  let locsBase : Nat → CgmVal :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (fun _ => .i32 0) 0 (.i32 v.toUInt32)) 1 (.i32 lo.toUInt32))
      2 (.i32 hi.toUInt32)) 3 (.i32 0)) 4 (.i32 v.toUInt32)) 5 (.i32 lo.toUInt32)) 6 (.i32 0)
  have h0_10 : ∀ f,
      Jvm.runJvmValFast cgmHooks (f + 10) MathHelpersKt_fastCoerceIn_2_prog 0 MathHelpersKt_fastCoerceIn_2_prog
        (initCgmState [(0, .i32 v.toUInt32), (1, .i32 lo.toUInt32), (2, .i32 hi.toUInt32)]) =
      Jvm.runJvmValFast cgmHooks f MathHelpersKt_fastCoerceIn_2_prog 10
        (MathHelpersKt_fastCoerceIn_2_prog.drop 10)
        ⟨10, [.i32 lo.toUInt32, .i32 v.toUInt32], locsBase, {}, ()⟩ := by
    intro f; jvm_rfl
  have h10 : ∀ f,
      Jvm.runJvmValFast cgmHooks (f + 1) MathHelpersKt_fastCoerceIn_2_prog 10
        (MathHelpersKt_fastCoerceIn_2_prog.drop 10)
        ⟨10, [.i32 lo.toUInt32, .i32 v.toUInt32], locsBase, {}, ()⟩ =
      if lo.toUInt32.toBitVec.sle v.toUInt32.toBitVec = true then
        Jvm.runJvmValFast cgmHooks f MathHelpersKt_fastCoerceIn_2_prog 13
          (MathHelpersKt_fastCoerceIn_2_prog.drop 13) ⟨13, [], locsBase, {}, ()⟩
      else
        Jvm.runJvmValFast cgmHooks f MathHelpersKt_fastCoerceIn_2_prog 11
          (MathHelpersKt_fastCoerceIn_2_prog.drop 11) ⟨11, [], locsBase, {}, ()⟩ := by
    intro f; jvm_rfl
  have h13 :
      Jvm.runJvmValFast cgmHooks 29 MathHelpersKt_fastCoerceIn_2_prog 13
        (MathHelpersKt_fastCoerceIn_2_prog.drop 13) ⟨13, [], locsBase, {}, ()⟩ =
      if v.toUInt32.toBitVec.sle hi.toUInt32.toBitVec = true
      then some (.i32 v.toUInt32) else some (.i32 hi.toUInt32) := by
    jvm_rfl
  have h11 :
      Jvm.runJvmValFast cgmHooks 29 MathHelpersKt_fastCoerceIn_2_prog 11
        (MathHelpersKt_fastCoerceIn_2_prog.drop 11) ⟨11, [], locsBase, {}, ()⟩ =
      if lo.toUInt32.toBitVec.sle hi.toUInt32.toBitVec = true
      then some (.i32 lo.toUInt32) else some (.i32 hi.toUInt32) := by
    jvm_rfl
  rw [h0_10 30, h10 29, h13, h11, cgm_int32_sle_iff, cgm_int32_sle_iff, cgm_int32_sle_iff]
  by_cases h1 : v < lo
  · by_cases h2 : hi < lo <;> simp [h1, h2]
  · by_cases h2 : hi < v <;> simp [h1, h2]

theorem mathHelpersKt_fastCoerceAtLeast_int_equiv (v lo : Int32) :
    Jvm.runJvm cgmHooks 20 MathHelpersKt_fastCoerceAtLeast_2_prog
      (initCgmState [(0, .i32 v.toUInt32), (1, .i32 lo.toUInt32)]) =
      some (.i32 (if v < lo then lo else v).toUInt32) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    20 MathHelpersKt_fastCoerceAtLeast_2_prog _ _ rfl ?_
  have hfast :
      Jvm.runJvmValFast cgmHooks 20 MathHelpersKt_fastCoerceAtLeast_2_prog 0 MathHelpersKt_fastCoerceAtLeast_2_prog
        (initCgmState [(0, .i32 v.toUInt32), (1, .i32 lo.toUInt32)]) =
      if lo.toUInt32.toBitVec.sle v.toUInt32.toBitVec = true
      then some (.i32 v.toUInt32) else some (.i32 lo.toUInt32) := by
    jvm_rfl
  rw [hfast, cgm_int32_sle_iff]
  by_cases h : v < lo <;> simp [h]

theorem mathHelpersKt_fastCoerceAtMost_int_equiv (v hi : Int32) :
    Jvm.runJvm cgmHooks 20 MathHelpersKt_fastCoerceAtMost_2_prog
      (initCgmState [(0, .i32 v.toUInt32), (1, .i32 hi.toUInt32)]) =
      some (.i32 (if hi < v then hi else v).toUInt32) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    20 MathHelpersKt_fastCoerceAtMost_2_prog _ _ rfl ?_
  have hfast :
      Jvm.runJvmValFast cgmHooks 20 MathHelpersKt_fastCoerceAtMost_2_prog 0 MathHelpersKt_fastCoerceAtMost_2_prog
        (initCgmState [(0, .i32 v.toUInt32), (1, .i32 hi.toUInt32)]) =
      if v.toUInt32.toBitVec.sle hi.toUInt32.toBitVec = true
      then some (.i32 v.toUInt32) else some (.i32 hi.toUInt32) := by
    jvm_rfl
  rw [hfast, cgm_int32_sle_iff]
  by_cases h : hi < v <;> simp [h]

theorem mathHelpersKt_fastCoerceIn_long_equiv (v lo hi : Int64) :
    Jvm.runJvm cgmHooks 40 MathHelpersKt_fastCoerceIn_3_prog
      (initCgmState [(0, .i64 v.toUInt64), (2, .i64 lo.toUInt64), (4, .i64 hi.toUInt64)]) =
      some (.i64 (let mid := if v < lo then lo else v; if hi < mid then hi else mid).toUInt64) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    40 MathHelpersKt_fastCoerceIn_3_prog _ _ rfl ?_
  let locsBase : Nat → CgmVal :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (fun _ => .i32 0) 0 (.i64 v.toUInt64)) 2 (.i64 lo.toUInt64))
      4 (.i64 hi.toUInt64)) 6 (.i32 0)) 7 (.i64 v.toUInt64)) 9 (.i64 lo.toUInt64)) 11 (.i32 0)
  let cmp1 : UInt32 :=
    if (v.toUInt64 == lo.toUInt64) = true then 0
    else if v.toUInt64.toBitVec.slt lo.toUInt64.toBitVec = true then 4294967295 else 1
  have h0_11 : ∀ f,
      Jvm.runJvmValFast cgmHooks (f + 11) MathHelpersKt_fastCoerceIn_3_prog 0 MathHelpersKt_fastCoerceIn_3_prog
        (initCgmState [(0, .i64 v.toUInt64), (2, .i64 lo.toUInt64), (4, .i64 hi.toUInt64)]) =
      Jvm.runJvmValFast cgmHooks f MathHelpersKt_fastCoerceIn_3_prog 11
        (MathHelpersKt_fastCoerceIn_3_prog.drop 11) ⟨11, [.i32 cmp1], locsBase, {}, ()⟩ := by
    intro f; jvm_rfl
  have h11 : ∀ f,
      Jvm.runJvmValFast cgmHooks (f + 1) MathHelpersKt_fastCoerceIn_3_prog 11
        (MathHelpersKt_fastCoerceIn_3_prog.drop 11) ⟨11, [.i32 cmp1], locsBase, {}, ()⟩ =
      if (0#32).sle cmp1.toBitVec = true then
        Jvm.runJvmValFast cgmHooks f MathHelpersKt_fastCoerceIn_3_prog 14
          (MathHelpersKt_fastCoerceIn_3_prog.drop 14) ⟨14, [], locsBase, {}, ()⟩
      else
        Jvm.runJvmValFast cgmHooks f MathHelpersKt_fastCoerceIn_3_prog 12
          (MathHelpersKt_fastCoerceIn_3_prog.drop 12) ⟨12, [], locsBase, {}, ()⟩ := by
    intro f; jvm_rfl
  have h14 :
      Jvm.runJvmValFast cgmHooks 28 MathHelpersKt_fastCoerceIn_3_prog 14
        (MathHelpersKt_fastCoerceIn_3_prog.drop 14) ⟨14, [], locsBase, {}, ()⟩ =
      if (if (v.toUInt64 == hi.toUInt64) = true then (0 : UInt32)
          else if v.toUInt64.toBitVec.slt hi.toUInt64.toBitVec = true then 4294967295 else 1).toBitVec.sle 0#32 = true
      then some (.i64 v.toUInt64) else some (.i64 hi.toUInt64) := by
    jvm_rfl
  have h12 :
      Jvm.runJvmValFast cgmHooks 28 MathHelpersKt_fastCoerceIn_3_prog 12
        (MathHelpersKt_fastCoerceIn_3_prog.drop 12) ⟨12, [], locsBase, {}, ()⟩ =
      if (if (lo.toUInt64 == hi.toUInt64) = true then (0 : UInt32)
          else if lo.toUInt64.toBitVec.slt hi.toUInt64.toBitVec = true then 4294967295 else 1).toBitVec.sle 0#32 = true
      then some (.i64 lo.toUInt64) else some (.i64 hi.toUInt64) := by
    jvm_rfl
  rw [h0_11 29, h11 28, h14, h12]
  dsimp only [cmp1]
  rw [cgm_lcmp_sge_zero, cgm_lcmp_sle_zero, cgm_lcmp_sle_zero,
    cgm_int64_slt_iff, cgm_int64_slt_iff, cgm_int64_slt_iff]
  by_cases h1 : v < lo
  · by_cases h2 : hi < lo <;> simp [h1, h2]
  · by_cases h2 : hi < v <;> simp [h1, h2]

theorem mathHelpersKt_fastCoerceAtLeast_long_equiv (v lo : Int64) :
    Jvm.runJvm cgmHooks 20 MathHelpersKt_fastCoerceAtLeast_3_prog
      (initCgmState [(0, .i64 v.toUInt64), (2, .i64 lo.toUInt64)]) =
      some (.i64 (if v < lo then lo else v).toUInt64) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    20 MathHelpersKt_fastCoerceAtLeast_3_prog _ _ rfl ?_
  have hfast :
      Jvm.runJvmValFast cgmHooks 20 MathHelpersKt_fastCoerceAtLeast_3_prog 0 MathHelpersKt_fastCoerceAtLeast_3_prog
        (initCgmState [(0, .i64 v.toUInt64), (2, .i64 lo.toUInt64)]) =
      if (0#32).sle (if (v.toUInt64 == lo.toUInt64) = true then (0 : UInt32)
          else if v.toUInt64.toBitVec.slt lo.toUInt64.toBitVec = true then 4294967295 else 1).toBitVec = true
      then some (.i64 v.toUInt64) else some (.i64 lo.toUInt64) := by
    jvm_rfl
  rw [hfast, cgm_lcmp_sge_zero, cgm_int64_slt_iff]
  by_cases h : v < lo <;> simp [h]

theorem mathHelpersKt_fastCoerceAtMost_long_equiv (v hi : Int64) :
    Jvm.runJvm cgmHooks 20 MathHelpersKt_fastCoerceAtMost_3_prog
      (initCgmState [(0, .i64 v.toUInt64), (2, .i64 hi.toUInt64)]) =
      some (.i64 (if hi < v then hi else v).toUInt64) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    20 MathHelpersKt_fastCoerceAtMost_3_prog _ _ rfl ?_
  have hfast :
      Jvm.runJvmValFast cgmHooks 20 MathHelpersKt_fastCoerceAtMost_3_prog 0 MathHelpersKt_fastCoerceAtMost_3_prog
        (initCgmState [(0, .i64 v.toUInt64), (2, .i64 hi.toUInt64)]) =
      if (if (v.toUInt64 == hi.toUInt64) = true then (0 : UInt32)
          else if v.toUInt64.toBitVec.slt hi.toUInt64.toBitVec = true then 4294967295 else 1).toBitVec.sle 0#32 = true
      then some (.i64 v.toUInt64) else some (.i64 hi.toUInt64) := by
    jvm_rfl
  rw [hfast, cgm_lcmp_sle_zero, cgm_int64_slt_iff]
  by_cases h : hi < v <;> simp [h]

theorem mathHelpersKt_fastIsFinite_float_equiv (f : Float32) :
    Jvm.runJvm cgmHooks 20 MathHelpersKt_fastIsFinite_prog
      (initCgmState [(0, .f32 f)]) =
      some (.i32 (if cgmFastIsFiniteF32 f then 1 else 0)) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    20 MathHelpersKt_fastIsFinite_prog _ _ rfl ?_
  have hfast :
      Jvm.runJvmValFast cgmHooks 20 MathHelpersKt_fastIsFinite_prog 0 MathHelpersKt_fastIsFinite_prog
        (initCgmState [(0, .f32 f)]) =
      if (2139095040#32).sle (f.toBits &&& 2147483647).toBitVec = true
      then some (.i32 0) else some (.i32 1) := by
    jvm_rfl
  rw [hfast, cgm_u32_mask_lt_iff_sle]
  unfold cgmFastIsFiniteF32
  by_cases h : (f.toBits &&& 2147483647) < 2139095040 <;> simp [h]

theorem mathHelpersKt_fastIsFinite_double_equiv (d : Float) :
    Jvm.runJvm cgmHooks 20 MathHelpersKt_fastIsFinite_1_prog
      (initCgmState [(0, .f64 d)]) =
      some (.i32 (if cgmFastIsFiniteF64 d then 1 else 0)) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    20 MathHelpersKt_fastIsFinite_1_prog _ _ rfl ?_
  let m : UInt64 := d.toBits &&& 9223372036854775807
  have hfast :
      Jvm.runJvmValFast cgmHooks 20 MathHelpersKt_fastIsFinite_1_prog 0 MathHelpersKt_fastIsFinite_1_prog
        (initCgmState [(0, .f64 d)]) =
      if (0#32).sle (if (m == 9218868437227405312) = true then (0 : UInt32)
          else if m.toBitVec.slt (9218868437227405312 : UInt64).toBitVec = true then 4294967295 else 1).toBitVec = true
      then some (.i32 0) else some (.i32 1) := by
    jvm_rfl
  rw [hfast, cgm_lcmp_sge_zero, cgm_u64_mask_lt_iff_slt]
  unfold cgmFastIsFiniteF64
  by_cases h : (d.toBits &&& 9223372036854775807) < 9218868437227405312 <;> simp [h]

theorem mathHelpersKt_fastCbrt_equiv (x : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 60 MathHelpersKt_fastCbrt_prog
        (initCgmState [(0, .f32 x)]) =
        some (.f32 (cgmFastCbrt x), endSt) := by
  jvm_prove

theorem mathHelpersKt_fastCbrt_concrete_8 :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 60 MathHelpersKt_fastCbrt_prog
        (initCgmState [(0, .f32 (8.0 : Float32))]) =
        some (.f32 (cgmFastCbrt (8.0 : Float32)), endSt) := by
  jvm_prove

theorem mathHelpersKt_normalizedAngleSin_equiv (angle : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 45 MathHelpersKt_normalizedAngleSin_prog
        (initCgmState [(0, .f32 angle)]) =
        some (.f32 (cgmNormalizedAngleSin angle), endSt) := by
  jvm_prove

theorem mathHelpersKt_normalizedAngleCos_equiv (angle : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 50 MathHelpersKt_normalizedAngleCos_prog
        (initCgmState [(0, .f32 angle)]) =
        some (.f32 (cgmNormalizedAngleCos angle), endSt) := by
  jvm_prove

theorem mathHelpersKt_equalsIncludingNaN_equiv (a b : Float32) :
    Jvm.runJvm cgmHooks 30 MathHelpersKt_equalsIncludingNaN_prog
      (initCgmState [(0, .f32 a), (1, .f32 b)]) =
      some (.i32 (if cgmEqualsIncludingNaN a b then 1 else 0)) := by
  refine Jvm.runJvm_of_runJvmValFast0 cgmHooks cgmHooks_iteZero? cgmHooks_iteNonZero?
    30 MathHelpersKt_equalsIncludingNaN_prog _ _ rfl ?_
  let fcmpBranch : Option CgmVal :=
    if ((if a < b then (4294967295 : UInt32) else if a == b then 0 else 1) == 0) = true
    then some (.i32 1) else some (.i32 0)
  have hfast :
      Jvm.runJvmValFast cgmHooks 30 MathHelpersKt_equalsIncludingNaN_prog 0 MathHelpersKt_equalsIncludingNaN_prog
        (initCgmState [(0, .f32 a), (1, .f32 b)]) =
      if ((if a.isNaN = true then (1 : UInt32) else 0) == 0) = true then fcmpBranch
      else if ((if b.isNaN = true then (1 : UInt32) else 0) == 0) = true then fcmpBranch
      else some (.i32 1) := by
    jvm_rfl
  rw [hfast]
  unfold cgmEqualsIncludingNaN
  cases ha : a.isNaN <;> cases hb : b.isNaN
  · simp only [fcmpBranch, Bool.false_and, Bool.false_or]
    by_cases hlt : a < b <;> by_cases heq : (a == b) = true <;> simp [hlt, heq]
  · simp only [fcmpBranch, Bool.false_and, Bool.false_or]
    by_cases hlt : a < b <;> by_cases heq : (a == b) = true <;> simp [hlt, heq]
  · have h10 : ((1 : UInt32) == 0) = false := rfl
    simp only [fcmpBranch, Bool.true_and, Bool.false_or, h10, Bool.false_eq_true,
      beq_self_eq_true, ↓reduceIte]
    by_cases hlt : a < b <;> by_cases heq : (a == b) = true <;> simp [hlt, heq]
  · have h10 : ((1 : UInt32) == 0) = false := rfl
    simp only [Bool.true_and, Bool.true_or, h10, Bool.false_eq_true, ↓reduceIte]

/-! ## 4. `TuplesKt` (3 methods) -/

theorem tuplesKt_to_equiv (a b : CgmVal) :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 15 TuplesKt_to_prog
        (initCgmState [(0, a), (1, b)]) =
        some (.pair a b, endSt) := by
  jvm_prove

theorem tuplesKt_toList_pair_equiv (a b : CgmVal)
    (ha : cgmIsNonHeapRef a = true) (hb : cgmIsNonHeapRef b = true) :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 30 TuplesKt_toList_prog
        (initCgmState [(0, .pair a b)]) =
        some (.heapRef 1, endSt) ∧
      Jvm.extractListArray? endSt.jvmHeap 1 = some #[a, b] := by
  refine Jvm.runJvmRes_exists_of_proj cgmHooks 30 TuplesKt_toList_prog _ (.heapRef 1)
    (fun s => Jvm.extractListArray? s.jvmHeap 1) (some #[a, b]) rfl ?_
  let locs1 : Nat → CgmVal :=
    Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.pair a b)) 1 (.heapRef 0)
  let h1 : Jvm.JvmHeap CgmExt :=
    (({} : Jvm.JvmHeap CgmExt).alloc (.objArray "java/lang/Object" (Array.replicate 2 .null))).2
  let arr1 : Array CgmVal := (Array.replicate 2 .null).set 0 a (by decide)
  let h2 : Jvm.JvmHeap CgmExt := h1.set 0 (.objArray "java/lang/Object" arr1)
  have h0_10 : ∀ f,
      Jvm.runJvmResFast cgmHooks (f + 10) TuplesKt_toList_prog 0 TuplesKt_toList_prog
        (initCgmState [(0, .pair a b)]) =
      Jvm.runJvmResFast cgmHooks f TuplesKt_toList_prog 10 (TuplesKt_toList_prog.drop 10)
        ⟨10, [a, .i32 0, .heapRef 0], locs1, h1, ()⟩ := by
    intro f; jvm_rfl
  rw [h0_10 20]
  change (Jvm.runJvmResFast cgmHooks 20 TuplesKt_toList_prog 10
    (.aastore :: TuplesKt_toList_prog.drop 11) _).map _ = _
  rw [cgm_runFast_aastore_obj (elems := Array.replicate 2 .null) rfl rfl (by decide) ha]
  have h11_15 : ∀ f,
      Jvm.runJvmResFast cgmHooks (f + 4) TuplesKt_toList_prog 11 (TuplesKt_toList_prog.drop 11)
        ⟨11, [], locs1, h2, ()⟩ =
      Jvm.runJvmResFast cgmHooks f TuplesKt_toList_prog 15 (TuplesKt_toList_prog.drop 15)
        ⟨15, [b, .i32 1, .heapRef 0], locs1, h2, ()⟩ := by
    intro f; jvm_rfl
  change (Jvm.runJvmResFast cgmHooks 19 TuplesKt_toList_prog 11 (TuplesKt_toList_prog.drop 11)
    ⟨11, [], locs1, h2, ()⟩).map _ = _
  rw [h11_15 15]
  change (Jvm.runJvmResFast cgmHooks 15 TuplesKt_toList_prog 15
    (.aastore :: TuplesKt_toList_prog.drop 16) _).map _ = _
  rw [cgm_runFast_aastore_obj (elems := arr1) rfl rfl (by simp [arr1]) hb]
  jvm_rfl

theorem tuplesKt_toList_pair_str_equiv (a b : String) :
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 30 TuplesKt_toList_prog
        (initCgmState [(0, .pair (.str a) (.str b))]) =
        some (.heapRef 1, endSt) ∧
      Jvm.extractListArray? endSt.jvmHeap 1 = some #[.str a, .str b] := by
  jvm_prove

theorem tuplesKt_toList_triple_equiv (a b c : CgmVal)
    (ha : cgmIsNonHeapRef a = true)
    (hb : cgmIsNonHeapRef b = true)
    (hc : cgmIsNonHeapRef c = true) :
    let (addr, h0) := ({} : Jvm.JvmHeap CgmExt).alloc
      (.instance "kotlin/Triple" [("first", a), ("second", b), ("third", c)])
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 40 TuplesKt_toList_1_prog
        (initCgmState [(0, .heapRef addr)] h0) =
        some (.heapRef 2, endSt) ∧
      Jvm.extractListArray? endSt.jvmHeap 2 = some #[a, b, c] := by
  dsimp only
  refine Jvm.runJvmRes_exists_of_proj cgmHooks 40 TuplesKt_toList_1_prog _ (.heapRef 2)
    (fun s => Jvm.extractListArray? s.jvmHeap 2) (some #[a, b, c]) rfl ?_
  let h0 : Jvm.JvmHeap CgmExt :=
    (({} : Jvm.JvmHeap CgmExt).alloc
      (.instance "kotlin/Triple" [("first", a), ("second", b), ("third", c)])).2
  let locs1 : Nat → CgmVal :=
    Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 0)) 1 (.heapRef 1)
  let h1 : Jvm.JvmHeap CgmExt :=
    (h0.alloc (.objArray "java/lang/Object" (Array.replicate 3 .null))).2
  let arr1 : Array CgmVal := (Array.replicate 3 .null).set 0 a (by decide)
  let h2 : Jvm.JvmHeap CgmExt := h1.set 1 (.objArray "java/lang/Object" arr1)
  let arr2 : Array CgmVal := arr1.set 1 b (by simp [arr1])
  let h3 : Jvm.JvmHeap CgmExt := h2.set 1 (.objArray "java/lang/Object" arr2)
  change (Jvm.runJvmResFast cgmHooks 40 TuplesKt_toList_1_prog 0 TuplesKt_toList_1_prog
    (initCgmState [(0, .heapRef 0)] h0)).map _ = _
  have h0_10 : ∀ f,
      Jvm.runJvmResFast cgmHooks (f + 10) TuplesKt_toList_1_prog 0 TuplesKt_toList_1_prog
        (initCgmState [(0, .heapRef 0)] h0) =
      Jvm.runJvmResFast cgmHooks f TuplesKt_toList_1_prog 10 (TuplesKt_toList_1_prog.drop 10)
        ⟨10, [a, .i32 0, .heapRef 1], locs1, h1, ()⟩ := by
    intro f; jvm_rfl
  rw [h0_10 30]
  change (Jvm.runJvmResFast cgmHooks 30 TuplesKt_toList_1_prog 10
    (.aastore :: TuplesKt_toList_1_prog.drop 11) _).map _ = _
  rw [cgm_runFast_aastore_obj (elems := Array.replicate 3 .null) rfl rfl (by decide) ha]
  have h11_15 : ∀ f,
      Jvm.runJvmResFast cgmHooks (f + 4) TuplesKt_toList_1_prog 11 (TuplesKt_toList_1_prog.drop 11)
        ⟨11, [], locs1, h2, ()⟩ =
      Jvm.runJvmResFast cgmHooks f TuplesKt_toList_1_prog 15 (TuplesKt_toList_1_prog.drop 15)
        ⟨15, [b, .i32 1, .heapRef 1], locs1, h2, ()⟩ := by
    intro f; jvm_rfl
  change (Jvm.runJvmResFast cgmHooks 29 TuplesKt_toList_1_prog 11 (TuplesKt_toList_1_prog.drop 11)
    ⟨11, [], locs1, h2, ()⟩).map _ = _
  rw [h11_15 25]
  change (Jvm.runJvmResFast cgmHooks 25 TuplesKt_toList_1_prog 15
    (.aastore :: TuplesKt_toList_1_prog.drop 16) _).map _ = _
  rw [cgm_runFast_aastore_obj (elems := arr1) rfl rfl (by simp [arr1]) hb]
  have h16_20 : ∀ f,
      Jvm.runJvmResFast cgmHooks (f + 4) TuplesKt_toList_1_prog 16 (TuplesKt_toList_1_prog.drop 16)
        ⟨16, [], locs1, h3, ()⟩ =
      Jvm.runJvmResFast cgmHooks f TuplesKt_toList_1_prog 20 (TuplesKt_toList_1_prog.drop 20)
        ⟨20, [c, .i32 2, .heapRef 1], locs1, h3, ()⟩ := by
    intro f; jvm_rfl
  change (Jvm.runJvmResFast cgmHooks 24 TuplesKt_toList_1_prog 16 (TuplesKt_toList_1_prog.drop 16)
    ⟨16, [], locs1, h3, ()⟩).map _ = _
  rw [h16_20 20]
  change (Jvm.runJvmResFast cgmHooks 20 TuplesKt_toList_1_prog 20
    (.aastore :: TuplesKt_toList_1_prog.drop 21) _).map _ = _
  rw [cgm_runFast_aastore_obj (elems := arr2) rfl rfl (by simp [arr2, arr1]) hc]
  jvm_rfl

theorem tuplesKt_toList_triple_str_equiv (a b c : String) :
    let (addr, h0) := ({} : Jvm.JvmHeap CgmExt).alloc
      (.instance "kotlin/Triple" [("first", .str a), ("second", .str b), ("third", .str c)])
    ∃ endSt,
      Jvm.runJvmRes cgmHooks 40 TuplesKt_toList_1_prog
        (initCgmState [(0, .heapRef addr)] h0) =
        some (.heapRef 2, endSt) ∧
      Jvm.extractListArray? endSt.jvmHeap 2 = some #[.str a, .str b, .str c] := by
  dsimp only
  jvm_prove

end ExternalDeps.KotlinJvmVerification
